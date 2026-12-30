import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.MonomialResidue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.CauchyFormula
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsExponential
noncomputable section
open Filter Topology Function Matrix
namespace ArtinSoluble.L.Vec
open C.Rec Loc
local notation:10000 n "!" => Nat.factorial n
namespace Res
open Symbol Disc
variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] {D : Disc p I X} {ρ ρ' : I → ℝ}
  [DecidableEq I] {V : Type} [TopologicalSpace V]

def cst : ℂ_[p] →+* D.hol := (Pi.constRingHom X ℂ_[p]).codRestrict D.hol ReciprocityFractions.cmem

def at' (x : X) : D.hol →+* ℂ_[p] := (Pi.evalRingHom _ x).comp D.hol.subtype

@[simp] theorem at_cst (x : X) (c : ℂ_[p]) : at' (D := D) x (cst c) = c := rfl
theorem at_ext {f g : D.hol} (h : ∀ x, at' x f = at' x g) : f = g := Subtype.ext (funext h)

theorem isLog {W L : D.hol} (h : ∀ x, ‖at' x W - 1‖ < 1) (hL : ∀ x, P.padicLogarithm (at' x W) = at' x L) {ζ : ℂ_[p]} (h1 : ‖ζ - 1‖ < 1)
    (h0 : P.padicLogarithm ζ = 0) : IsLog W (cst ζ) L := fun B _ _ π hn => by
  have z := (FExp.near_div h1 h1).1
  obtain ⟨t, ht, m, hm⟩ : ∃ t : D.hol, (∀ x, t.1 x = at' x W / ζ - 1) ∧ IsNilpotent (π t) :=
    ⟨cst ζ⁻¹ * (W - cst ζ), fun x => by change ζ⁻¹ * (at' x W - ζ) = _; field_simp, by rw [map_mul, map_sub]; exact nil_mul hn _⟩
  obtain ⟨U, hU, H, hH, -, lg, e⟩ := FExp.exp_log t.2 (fun x => ht x ▸ (FExp.near_div (h x) h1).2.1) m
  have eL : L = ⟨U, hU⟩ * t := at_ext fun x => Eq.trans (by
    rw [ht, add_sub_cancel, (FExp.near_div (h x) h1).2.2, h0, hL, sub_zero]) (lg x)
  have eW : W = cst ζ * (t ^ m * ⟨H, hH⟩ + ∑ n ∈ .range m, cst ((n ! : ℚ)⁻¹ : ℚ) * L ^ n) := at_ext fun x => by
    rw [show at' x W = ζ * (1 + t.1) x by simp [ht]; field_simp, e, eL]
    simp only [map_mul, map_add, map_sum, map_pow, at_cst]
    simp [at']
  have nL : π L ^ m = 0 := by rw [eL, map_mul, mul_pow, hm, mul_zero]
  have q (a : ℚ) : π (cst a) = algebraMap ℚ B a := RingHom.congr_fun (RingHom.ext_rat (π.comp (cst.comp (Rat.castHom _))) _) a
  refine ⟨⟨m, nL⟩, ?_⟩
  rw [IsNilpotent.exp_eq_sum nL, eW]
  simp only [map_mul, map_add, map_sum, map_pow, hm, q, zero_mul, zero_add, Algebra.smul_def]

variable {F : I → D.hol} {v : V → X}

theorem mem_span {g : D.hol} (h : g.1 ∈ D.ideal fun i => (F i).1) : g ∈ Ideal.span (Set.range F) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨c, Subtype.ext (by rw [← hc]; push_cast; rfl)⟩

theorem exists_point {S : Set V} (ok : D.FractionHypotheses (fun i => (F i).1) v (S.indicator 1) 1 1) {B : Type} [CommRing B] [IsLocalRing B]
    (π : D.hol →+* B) (hF : ∀ i, π (F i) = 0) (hu : ∀ w, (∀ a ∈ S, at' (v a) w ≠ 0) → IsUnit (π w)) :
    ∃ a ∈ S, (∀ w, at' (v a) w ≠ 0 → IsUnit (π w)) ∧
      (∀ e : D.hol, D.IsStep (fun i => (F i).1) e → π e = π (cst (at' (v a) e))) ∧
      ∀ W L : D.hol, (∀ x, ‖at' x W - 1‖ < 1) → (∀ x, P.padicLogarithm (at' x W) = at' x L) → at' (v a) L = 0 → IsNilpotent (π L) →
        IsNilpotent (π W - π (cst (at' (v a) W))) := by
  classical
  obtain ⟨a, ha, h⟩ : ∃ a ∈ S, ∀ w, at' (v a) w ≠ 0 → IsUnit (π w) := by
    by_contra! h
    have cS : IsCompact S := ok.compact.of_isClosed_subset (by simpa [Set.indicator_apply] using ok.smooth.isClosed_fiber 1)
      fun a ha => subset_tsupport _ (by simpa)
    have cl (w : D.hol) : IsClopen {a | 1 ≤ ‖at' (v a) w‖} := by
      convert ((IsUltrametricDist.isClopen_ball (0 : ℂ_[p]) 1).preimage (ReciprocityFractions.cont ok.zeros w.2)).compl
      ext; simp [at']
    obtain ⟨w, h1, h2⟩ : ∃ w, π w ∈ IsLocalRing.maximalIdeal B ∧ ∀ a ∈ S, a ∈ S → 1 ≤ ‖at' (v a) w‖ := by
      refine cS.induction_on (p := fun T => ∃ w, π w ∈ IsLocalRing.maximalIdeal B ∧ ∀ a ∈ T, a ∈ S → 1 ≤ ‖at' (v a) w‖)
        ⟨0, by simp⟩ (fun _ _ l ⟨w, h, k⟩ => ⟨w, h, fun a ha => k a (l ha)⟩) (fun T T' ⟨w, h, k⟩ ⟨w', h', k'⟩ => ?_) fun a ha => ?_
      · obtain ⟨e, he, ev⟩ := ok.zeros.exists_step ((LocallyConstant.charFn ℂ_[p] (cl w)).isLocallyConstant.mul ok.smooth) ok.compact.mul_left
        refine ⟨⟨e, he.mem⟩ * (w - w') + w', ?_, fun a ha hS => ?_⟩
        · rw [map_add, map_mul, map_sub]; exact add_mem (Ideal.mul_mem_left _ _ (sub_mem h h')) h'
        rw [map_add, map_mul, show at' (v a) ⟨e, he.mem⟩ = _ from congrFun ev a]
        by_cases l : 1 ≤ ‖at' (v a) w‖
        · simp [LocallyConstant.coe_charFn, l, hS]
        · simpa [LocallyConstant.coe_charFn, l] using k' a (ha.resolve_left fun h => l (k a h hS)) hS
      · obtain ⟨w, h0, h1⟩ := h a ha
        exact ⟨_, mem_nhdsWithin_of_mem_nhds ((cl (cst (at' (v a) w)⁻¹ * w)).2.mem_nhds (by simp [h0])), cst (at' (v a) w)⁻¹ * w,
          by rw [map_mul]; exact Ideal.mul_mem_left _ _ h1, fun _ h _ => h⟩
    exact h1 (hu w fun a ha => norm_pos_iff.1 (one_pos.trans_le (h2 a ha ha)))
  refine ⟨a, ha, h, fun e he => ?_, fun W L hW hL h0 hn => ?_⟩
  · obtain ⟨s, hs, k⟩ := ReciprocityFractions.IsSeparableRootModulo.erase he.sep e.2 (at' (v a) e)
    have := (Ideal.span_le (I := RingHom.ker π)).2 (Set.range_subset_iff.2 hF)
      (mem_span (g := (∏ c ∈ s, (e - cst c)) * (e - cst (at' (v a) e))) (by push_cast; exact k))
    rwa [RingHom.mem_ker, map_mul, (h _ (by simpa [Finset.prod_eq_zero_iff, sub_eq_zero])).mul_right_eq_zero, map_sub, sub_eq_zero] at this
  · have k x := FExp.near_div (hW x) (hW (v a))
    have z := (k (v a)).1
    obtain ⟨t, ht⟩ : ∃ t : D.hol, ∀ x, t.1 x = at' x W / at' (v a) W - 1 := ⟨W * cst (at' (v a) W)⁻¹ - 1, fun x => by rw [div_eq_mul_inv]; rfl⟩
    obtain ⟨U, hU, -, -, U1, lg, -⟩ := FExp.exp_log t.2 (fun x => ht x ▸ (k x).2.1) 0
    have eL : L = ⟨U, hU⟩ * t := at_ext fun x => Eq.trans (by rw [ht, add_sub_cancel, (k x).2.2, hL, hL, h0, sub_zero]) (lg x)
    rw [eL, map_mul, (h ⟨U, hU⟩ (ne_zero_of_eq_one (U1 _ (by simp [ht, z])))).isNilpotent_unit_mul_of_commute_iff (.all _ _)] at hn
    rw [← map_sub, show W - cst (at' (v a) W) = cst (at' (v a) W) * t from at_ext fun x => by
      rw [map_mul, map_sub, at_cst, show at' x t = _ from ht x]; field_simp, map_mul]
    exact nil_mul hn _

variable (D ρ V) in
structure Setting where
  ρ' : I → ℝ
  rad : IsRad ρ
  rad' : IsRad ρ'
  lt : ∀ i, ρ i < ρ' i
  f : I → D.hol
  v : V → X
  ok : D.FractionHypotheses (fun i => (f i).1) v ((v ⁻¹' box D ρ').indicator 1) 1 1
  gap : ∀ a, v a ∈ box D ρ' → ∀ i, ‖D.T (v a) i 1‖ < ρ i
  W : I → D.hol
  W₀ : D.hol
  A : Matrix I I D.hol
  k₀ : I → ℂ_[p]
  near : ∀ i x, ‖at' x (W i) - 1‖ < 1
  near₀ : ∀ x, ‖at' x W₀ - 1‖ < 1
  log : ∀ i x, P.padicLogarithm (at' x (W i)) = at' x ((A *ᵥ f) i)
  log₀ : ∀ x, P.padicLogarithm (at' x W₀) = at' x (-(cst ∘ k₀ ⬝ᵥ A *ᵥ f))
  z : I → ℂ_[p]
  s : ℝ
  pos : 0 < s
  det : ∃ ε > 0, ∀ x ∈ box D ρ', (∀ i, ‖at' x (W i) - z i‖ ≤ s) → ε ≤ ‖at' x A.det‖

namespace Setting
variable (S : Setting D ρ V)

structure Near (ζ : I → ℂ_[p]) : Prop where
  one : ∀ i, ‖ζ i - 1‖ < 1
  log : ∀ i, P.padicLogarithm (ζ i) = 0
  le : ∀ i, ‖ζ i - S.z i‖ ≤ S.s

def Ψ (h : (I → ℂ_[p]) → ℂ_[p]) : V → ℂ_[p] :=
  (fun a => at' (S.v a) S.W₀ * h fun i => at' (S.v a) (S.W i)) * (S.v ⁻¹' box D S.ρ').indicator 1

@[simp] theorem at_f (i a) : at' (S.v a) (S.f i) = 0 := S.ok.zeros.zero i a
@[simp] theorem at_log (i a) : at' (S.v a) ((S.A *ᵥ S.f) i) = 0 := by simp [mulVec, dotProduct]

theorem smooth (h) : IsLocallyConstant (S.Ψ h) := by
  refine .mul (.mul (FExp.locConst (ReciprocityFractions.cont S.ok.zeros S.W₀.2) (fun _ => S.near₀ _) fun a => (S.log₀ _).trans (by simp [dotProduct]))
    (.comp (f := fun a i => at' (S.v a) (S.W i)) ?_ h)) S.ok.smooth
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => (eventually_all.2 fun i => ?_).mono fun _ => funext
  exact (FExp.locConst (ReciprocityFractions.cont S.ok.zeros (S.W i).2) (fun _ => S.near i _) fun a => (S.log i _).trans (by simp)).eventually_eq a

theorem det_ne {h} (hh : ∀ ζ, h ζ ≠ 0 → S.Near ζ) (n : ℕ) (a) (ha : S.Ψ h a ≠ 0) : (S.A.det ^ n).1 (S.v a) ≠ 0 := by
  obtain ⟨ε, h0, k⟩ := S.det
  exact pow_ne_zero n (norm_pos_iff.1 (h0.trans_le (k (S.v a) (Set.mem_of_indicator_ne_zero (s := S.v ⁻¹' _) (right_ne_zero_of_mul ha))
    (hh _ (right_ne_zero_of_mul (left_ne_zero_of_mul ha))).le)))

theorem fractionHypotheses_pow (r : I →₀ ℕ) : D.FractionHypotheses (fun i => (S.f i ^ (r i + 1)).1) S.v ((S.v ⁻¹' box D S.ρ').indicator 1) 1 1 :=
  { S.ok with zeros := S.ok.zeros.pow (k := fun i => r i + 1) fun _ => Nat.succ_ne_zero _ }

theorem isCut {H : Type} [CommRing H] (φ : H →+* BanachLaurentSeries ℂ_[p] ρ) (θ : D.hol →+* H) (inj : Injective φ)
    (surj : ∀ x, (∀ k, x ∈ BanachLaurentSeries.reg ℂ_[p] ρ k) → ∃ h, φ h = x) (hθ : ∀ g, φ (θ g) = ofFun D ρ g) {ζ} (hζ : S.Near ζ) {r : I →₀ ℕ}
    {e : D.hol} (he : D.IsStep (fun i => (S.f i ^ (r i + 1)).1) e) (ev : e.1 ∘ S.v = S.Ψ (Finsupp.single ζ 1)) :
    IsCut (θ ∘ S.W) (θ ∘ cst ∘ ζ) (θ ∘ S.f) (θ ∘ cst ∘ S.k₀) (S.A.map θ) (θ S.W₀) (θ e) r := by
  have bez (w : D.hol) (u : I → D.hol) (h : ∃ a : Option I → BanachLaurentSeries ℂ_[p] ρ, (∀ i k, a i ∈ BanachLaurentSeries.reg ℂ_[p] ρ k) ∧
      ∑ i, a i * ofFun D ρ (i.elim w.1 fun i => (u i).1) = 1) : ∃ d, 1 - d * θ w ∈ Ideal.span (Set.range fun i => θ (u i)) := by
    obtain ⟨a, ha, e⟩ := h
    choose b hb using fun i => surj _ (ha i)
    refine ⟨b none, Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => b i, inj ?_⟩⟩
    simpa [hb, hθ, eq_sub_iff_add_eq'] using e
  refine ⟨fun i => ((FExp.near_div (hζ.one i) (hζ.one i)).1.isUnit.map cst).map θ, fun i B _ _ π => ?_, ?_, fun B _ _ _ π hF => ?_⟩
  · rw [← θ.map_mulVec]; exact isLog (S.near i) (S.log i) (hζ.one i) (hζ.log i) B (π.comp θ)
  · obtain ⟨ε, h0, k⟩ := S.det
    have := bez S.A.det (fun i => S.W i - cst (ζ i)) <| exists_bezout S.rad S.rad' S.lt
      (by rintro (_ | i) <;> exact Subtype.prop _) (lt_min h0 S.pos) fun x hx => by
        by_contra! h
        refine (k x hx fun i => ?_).not_gt (lt_min_iff.1 (h none)).1
        rw [← sub_add_sub_cancel _ (ζ i)]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (lt_min_iff.1 (h (some i))).2.le (hζ.le i))
    simp only [map_sub, θ.map_det] at this
    exact this
  obtain ⟨a, ha, h1, h2, h3⟩ := exists_point (S.fractionHypotheses_pow r) (π.comp θ) (fun i => by simpa using hF i) fun w hw => by
    obtain ⟨d, hd⟩ := bez w _ (exists_bezout_zeros S.rad S.rad' S.lt (S.fractionHypotheses_pow r).zeros w.2 hw)
    have := (Ideal.span_le (I := RingHom.ker π)).2 (Set.range_subset_iff.2 fun i => by simpa using hF i) hd
    rw [RingHom.sub_mem_ker_iff, map_one, map_mul] at this
    exact .of_mul_eq_one_right _ this.symm
  have nL (i) : IsNilpotent (π.comp θ ((S.A *ᵥ S.f) i)) := by rw [RingHom.map_mulVec]; exact nil_dot (fun i => ⟨_, hF i⟩) _
  rw [show π (θ e) = _ from h2 e he, show at' (S.v a) e = _ from congrFun ev a, Ψ, Pi.mul_apply, Set.indicator_of_mem ha]
  by_cases k : ζ = fun i => at' (S.v a) (S.W i)
  · subst k
    refine .inr ⟨fun i => h3 _ _ (S.near i) (S.log i) (by simp) (nL i), ?_⟩
    have n : IsNilpotent (π.comp θ (cst ∘ S.k₀ ⬝ᵥ S.A *ᵥ S.f)) := by rw [RingHom.map_dotProduct]; exact nil_dot nL _
    have z : at' (S.v a) (-(cst ∘ S.k₀ ⬝ᵥ S.A *ᵥ S.f)) = 0 := by simp [dotProduct]
    have := (isLog S.near₀ S.log₀ (S.near₀ (S.v a)) ((S.log₀ _).trans z) B _ (h3 _ _ S.near₀ S.log₀ z (by rw [map_neg]; exact n.neg))).2
    rw [show π (θ S.W₀) = _ from this, show π (θ ∘ cst ∘ S.k₀ ⬝ᵥ S.A.map θ *ᵥ θ ∘ S.f) = π.comp θ (cst ∘ S.k₀ ⬝ᵥ S.A *ᵥ S.f) by
      simp [dotProduct, mulVec], map_neg, mul_assoc _ (IsNilpotent.exp _), n.exp_neg_mul_exp_self]
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 k
    exact .inl ⟨by simp [k], i, (congrArg IsUnit ((π.comp θ).map_sub (S.W i) (cst (ζ i)))).mp (h1 _ (sub_ne_zero.2 hi.symm))⟩

variable {C : ℝ} {κ : (I →₀ ℕ) → Pole p I → ℂ_[p]} {T : Type} [Fintype T] {g : T → X → ℂ_[p]} {G : T → D.hol} {n : ℕ}
  {Pt : T → MvPolynomial I ℂ_[p]} {Q : MvPolynomial I ℂ_[p]}

theorem map_mahler {A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (z : I → A) (𝔣 m) : j (mahlerCoefficient z 𝔣 m) = mahlerCoefficient (j ∘ z) (j ∘ 𝔣) m := by
  have this (P) : j (pair 𝔣 P) = pair (j ∘ 𝔣) (P.map j) := by
    induction P using MvPolynomial.induction_on' <;> simp_all [pair_monomial]
  simp [mahlerCoefficient, this]

theorem map_mon {A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (z : I → A) (m) : j (Res.mon z m) = Res.mon (j ∘ z) m := by
  simp [Res.mon]

variable (hκ : IsKernel D ρ (fun i => (S.W i - cst (S.z i)).1) (S.W₀ * ∏ i, S.W i).1 C κ) (hC : 0 ≤ C) (hsC : S.s * C < 1)
  (hg : ∀ t x, (S.A.det ^ n).1 x ≠ 0 → g t x * (S.A.det ^ n).1 x = (G t).1 x)
  (hQ : ∀ (k : I →₀ ℕ) x, at' x S.A.det ^ n * Q.eval (fun i => (k i : ℂ_[p])) =
    ∑ t, at' x (G t) * at' x S.A.det * (Pt t).eval ((S.k₀ + fun i => (k i : ℂ_[p])) ᵥ* S.A.map (at' x)))
include hκ hC hsC hg hQ

set_option maxHeartbeats 1000000 in
theorem residue_one {ζ} (hζ : S.Near ζ) (a : Pole p I) :
    HasSum (fun m => mahlerCoefficient S.z (fun k => Res.mon ζ k * Q.eval fun i => (k i : ℂ_[p])) m * κ m a)
      (∑ t, D.dfrac (fun i => (S.f i).1) S.v (S.Ψ (Finsupp.single ζ 1)) (g t) (Pt t) a) := by
  obtain ⟨H, _, φ, θ, inj, hφ, surj, hθ⟩ : ∃ (H : Type) (_ : CommRing H) (φ : H →+* BanachLaurentSeries ℂ_[p] ρ) (θ : D.hol →+* H), Injective φ ∧
      (∀ h k, φ h ∈ BanachLaurentSeries.reg ℂ_[p] ρ k) ∧ (∀ x, (∀ k, x ∈ BanachLaurentSeries.reg ℂ_[p] ρ k) → ∃ h, φ h = x) ∧ ∀ g, φ (θ g) = ofFun D ρ g := by
    obtain ⟨Φ, h⟩ := S.rad.exists_ofFun D
    exact ⟨(⨅ k, BanachLaurentSeries.reg ℂ_[p] ρ k : Subring _), inferInstance, Subring.subtype _,
      Φ.codRestrict _ fun g => Subring.mem_iInf.2 (h g ▸ S.rad.ofFun_mem g.2), Subtype.val_injective, fun h => Subring.mem_iInf.1 h.2,
      fun x hx => ⟨⟨x, Subring.mem_iInf.2 hx⟩, rfl⟩, h⟩
  have : Algebra ℚ H := (θ.comp (cst.comp (Rat.castHom _))).toAlgebra
  have hcst (c) : φ (θ (cst c)) = BanachLaurentSeries.const ρ c := (hθ _).trans (S.rad.ofFun_const c)
  obtain ⟨c, hc, hn, hκ⟩ := hκ
  simp only [← hθ, map_sub θ] at hc hκ
  have jet := jet_residue φ hφ (W := θ ∘ S.W) (ζ := θ ∘ cst ∘ ζ) (z := θ ∘ cst ∘ S.z) (fun k x hx => by
    obtain ⟨y, h1, -, h2⟩ := BanachLaurentSeries.exists_inv (g := 1 - x.1) (by simpa using hx)
    exact .of_mul_eq_one_right ⟨y, h2 k (1 - x).2⟩ (Subtype.ext h1)) hc S.pos
    (fun i => by simpa only [Function.comp_apply, ← map_sub, hcst, BanachLaurentSeries.norm_const] using hζ.le i) hC hsC hn
  have step (r : I →₀ ℕ) := (S.fractionHypotheses_pow r).zeros.exists_step (S.smooth (Finsupp.single ζ 1)) S.ok.compact.mul_left
  obtain ⟨d, hd⟩ : ∃ d, 1 - d * θ S.A.det ∈ Ideal.span (Set.range (θ ∘ S.W - θ ∘ cst ∘ ζ)) := by
    obtain ⟨e, he, ev⟩ := step 0
    rw [θ.map_det]; exact (S.isCut φ θ inj surj hθ hζ (e := ⟨e, he.mem⟩) he ev).det
  let N := triv (BanachLaurentSeries.reg ℂ_[p] ρ)
  have mN (h) {Z} (k : Z ∈ N) : φ h * Z ∈ N := mul_mem_triv (hφ h) k
  let Tor : AddSubgroup (BanachLaurentSeries ℂ_[p] ρ) :=
    { carrier := {Z | ∀ᶠ l in atTop, φ ((1 - d * θ S.A.det) ^ l) * Z ∈ N}
      zero_mem' := by simp
      add_mem' h k := (Eventually.and h k).mono fun _ h => by rw [_root_.mul_add]; exact add_mem h.1 h.2
      neg_mem' := by simp }
  have mT (h) {Z} (k : Z ∈ Tor) : φ h * Z ∈ Tor := Eventually.mono k fun _ k => by rw [mul_left_comm]; exact mN h k
  have tor {Z} (h : ∀ i, (θ ∘ S.W) i - (θ ∘ cst ∘ ζ) i ∈ (ann φ hφ Z).radical) : Z ∈ Tor := by
    obtain ⟨l, hl⟩ := (Ideal.span_le (I := (ann φ hφ Z).radical)).2 (Set.range_subset_iff.2 h) hd
    exact (eventually_ge_atTop l).mono fun _ => (ann φ hφ Z).pow_mem_of_pow_mem hl
  let PB (𝔣 : (I →₀ ℕ) → H) (Z) := HasSum (fun m => φ (mahlerCoefficient (θ ∘ cst ∘ S.z) 𝔣 m) * kap c m) Z
  have pb_add {𝔣 𝔤 𝔥 Z Z'} (h : PB 𝔣 Z) (k : PB 𝔤 Z') (e : ∀ k, 𝔥 k = 𝔣 k + 𝔤 k) : PB 𝔥 (Z + Z') :=
    (h.add k).congr_fun fun m => by simp [show 𝔥 = 𝔣 + 𝔤 from funext e, mahlerCoefficient, _root_.add_mul]
  have pb_mul (b) {𝔣 𝔥 Z} (h : PB 𝔣 Z) (e : ∀ k, 𝔥 k = b * 𝔣 k) : PB 𝔥 (φ b * Z) :=
    (h.mul_left _).congr_fun fun m => by simp [show 𝔥 = b • 𝔣 from funext e, mahlerCoefficient, mul_assoc]
  obtain ⟨Z, hZ, tZ⟩ : ∃ Z, PB (θ ∘ cst ∘ fun k => Res.mon ζ k * Q.eval fun i => (k i : ℂ_[p])) Z ∧ Z ∈ Tor := by
    clear hQ
    induction Q using MvPolynomial.induction_on' with
    | add P Q h k =>
      obtain ⟨⟨Z, h, h'⟩, Z', k, k'⟩ := And.intro h k
      exact ⟨_, pb_add h k (by simp [_root_.mul_add]), add_mem h' k'⟩
    | monomial r b =>
      obtain ⟨Z, h, k, -⟩ := jet 0 1 r
      exact ⟨_, pb_mul (θ (cst b)) h fun k => by simp [MvPolynomial.eval_monomial, Res.mon]; ring, mT _ (tor k)⟩
  have main (t) (P : MvPolynomial I ℂ_[p]) : ∃ Z Z', PB (fun k => θ (G t * S.A.det * cst (Res.mon ζ k) *
      P.eval₂ cst ((cst ∘ S.k₀ + fun i => (k i : D.hol)) ᵥ* S.A))) Z ∧ Z' ∈ Tor ∧
      φ (θ (S.W₀ * ∏ i, S.W i)) * Z - φ (θ (S.A.det ^ n)) * Z' ∈ N ∧
      BanachLaurentSeries.pp a Z' = D.dfrac (fun i => (S.f i).1) S.v (S.Ψ (Finsupp.single ζ 1)) (g t) P a := by
    induction P using MvPolynomial.induction_on' with
    | add P Q h k =>
      obtain ⟨⟨Z, Z', h1, h2, h3, h4⟩, Y, Y', k1, k2, k3, k4⟩ := And.intro h k
      exact ⟨_, _, pb_add h1 k1 (by simp [_root_.mul_add]), add_mem h2 k2, by convert add_mem h3 k3 using 1; ring, by simp [h4, k4]⟩
    | monomial r b =>
      obtain ⟨Z, h, k, l⟩ := jet (θ ∘ cst ∘ S.k₀) (S.A.map θ) r
      obtain ⟨e, he, ev⟩ := step r
      lift e to D.hol using he.mem
      have ok := S.fractionHypotheses_pow r
      obtain ⟨c', hc', cau⟩ := cauchy S.rad S.rad' S.lt ok S.gap
      simp only [← hθ, map_pow θ] at hc'
      replace l := l _ _ _ c' (S.isCut φ θ inj surj hθ hζ he ev) hc'
      have ne := S.det_ne (h := Finsupp.single ζ 1) (fun ξ h => (Finsupp.single_apply_ne_zero.1 h).1 ▸ hζ) n
      obtain ⟨y, hy, ey⟩ := ok.zeros.exists_inverse he (S.A.det ^ n).2 fun a h => ne a (ev ▸ h)
      lift y to D.hol using hy
      refine ⟨_, φ (θ (cst b * G t * y)) * (φ ((∏ i, ((r i)! : H)) * θ e) * c'.det), pb_mul (θ (cst b * G t * S.A.det)) h fun k => ?_, mT _ ?_, ?_, ?_⟩
      · simp [MvPolynomial.eval₂_monomial, Res.mon, vecMul, dotProduct]; ring
      · have : _ ∈ Tor := Eventually.of_forall fun _ => mN _ l
        rw [← sub_sub_cancel (φ _ * Z) (_ * c'.det)]
        exact sub_mem (mT _ (tor k)) this
      · have : φ (θ (e * (y * S.A.det ^ n - 1))) * c'.det ∈ N := (Ideal.span_le (I := (ann φ hφ c'.det).comap θ)).2
          (Set.range_subset_iff.2 fun i => by simpa [mem_ann] using hc'.mul_det i) (mem_span (g := e * (y * S.A.det ^ n - 1)) ey)
        convert mN (θ (cst b * G t)) (sub_mem l (mN (∏ i, ((r i)! : H)) this)) using 1
        simp only [show (S.A.map θ).det = θ S.A.det from (θ.map_det _).symm, map_mul, RingHom.map_sub, map_one, map_prod, Function.comp_apply]; ring
      · have o1 : D.FractionHypotheses _ S.v _ (G t * y).1 1 := { ok with num := Subtype.prop _ }
        have o2 : D.FractionHypotheses _ S.v (S.Ψ (Finsupp.single ζ 1)) (G t).1 (S.A.det ^ n).1 :=
          ⟨ok.zeros, S.smooth _, S.ok.compact.mul_left, Subtype.prop _, Subtype.prop _, ne⟩
        have o3 : D.FractionHypotheses _ S.v (S.Ψ (Finsupp.single ζ 1)) (G t * y).1 1 := { o2 with num := Subtype.prop _, den := one_mem _, ne := by simp }
        obtain ⟨s, hs⟩ := he.sep
        rw [show φ (θ (cst b * G t * y)) * (φ ((∏ i, ((r i)! : H)) * θ e) * c'.det) =
          φ (θ (cst (b * ∏ i, ((r i)! : ℂ_[p])))) * (φ (θ (e * (G t * y))) * c'.det) by simp only [map_mul, map_prod, map_natCast]; ring,
          hcst, BanachLaurentSeries.coeff_const_mul, hθ, cau _ (Subtype.prop _), dfrac_monomial, Subring.coe_mul, ← o1.mul_frac e.2, o1.mul_frac_of_sep e.2 s hs,
          show (fun a => e.1 (S.v a) * (S.v ⁻¹' box D S.ρ').indicator 1 a) = S.Ψ (Finsupp.single ζ 1) from funext fun a => by
            rw [show e.1 (S.v a) = _ from congrFun ev a]; by_cases h : a ∈ S.v ⁻¹' box D S.ρ' <;> simp [Ψ, h],
          (ReciprocityFractions.res o3 (G t * y).2 he ev (by simp)).unique (ReciprocityFractions.res o2 (G t * y).2 he ev (ReciprocityFractions.ofEq (ReciprocityFractions.lmul (G t).2 ey) (by push_cast; ring))),
          ← o2.rationalFractionSymbol_eq (hg t)]
        rfl
  choose Y Y' h1 h2 h3 h4 using fun t => main t (Pt t)
  have e1 : ∑ t, Y t = φ (θ (S.A.det ^ n)) * Z := by
    refine (hasSum_sum fun t _ => h1 t).unique ?_
    simp only [← Finset.sum_mul, ← map_sum, mahlerCoefficient, ← LinearMap.sum_apply]
    refine pb_mul _ hZ fun k => ?_
    simp only [Finset.sum_apply, Function.comp_apply, ← map_sum, ← map_mul]
    refine congrArg θ (at_ext fun x => ?_)
    simp only [map_sum, map_mul, map_pow, at_cst, MvPolynomial.eval₂_comp_left]
    rw [mul_left_comm, hQ, Finset.mul_sum, show at' x ∘ ((cst ∘ S.k₀ + fun i => (k i : D.hol)) ᵥ* S.A) =
      (S.k₀ + fun i => (k i : ℂ_[p])) ᵥ* S.A.map (at' x) by ext; simp [vecMul, dotProduct], show (at' x).comp (cst (D := D)) = .id _ from rfl]
    exact Finset.sum_congr rfl fun t _ => by rw [MvPolynomial.eval₂_id]; ring
  have e2 : φ (θ (S.W₀ * ∏ i, S.W i)) * Z - ∑ t, Y' t ∈ N := by
    obtain ⟨l, hl⟩ := Eventually.exists (sub_mem (mT (θ (S.W₀ * ∏ i, S.W i)) tZ) (sum_mem (t := .univ) fun t _ => h2 t))
    have h := sum_mem (t := .univ) fun t _ => h3 t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, mul_left_comm, ← _root_.mul_sub] at h
    obtain ⟨u, w, e⟩ := IsCoprime.pow (m := l) (n := n) (x := 1 - d * θ S.A.det) (y := θ S.A.det) ⟨1, d, by ring⟩
    have := add_mem (mN u hl) (mN w h)
    rwa [← mul_assoc, ← mul_assoc, ← _root_.add_mul, ← map_mul, ← map_mul, ← map_add, map_pow θ, e, map_one, _root_.one_mul] at this
  have e3 := pp_eq_zero_of_mem_triv e2 a
  simp only [map_sub, map_sum, h4, sub_eq_zero] at e3
  rw [← e3]
  refine ((hZ.mul_left _).map _ (BanachLaurentSeries.continuous_coeff _)).congr_fun fun m => ?_
  rw [Function.comp_apply, ← map_mahler, ← map_mahler, hcst, mul_left_comm, BanachLaurentSeries.coeff_const_mul, hκ]

theorem residue (h : (I → ℂ_[p]) →₀ ℂ_[p]) (hh : ∀ ζ, h ζ ≠ 0 → S.Near ζ) (a : Pole p I) :
    HasSum (fun m => mahlerCoefficient S.z (fun k => (h.sum fun ζ b => b * Res.mon ζ k) * Q.eval fun i => (k i : ℂ_[p])) m * κ m a)
      (∑ t, D.dfrac (fun i => (S.f i).1) S.v (S.Ψ h) (g t) (Pt t) a) := by
  have ok {h : (I → ℂ_[p]) →₀ ℂ_[p]} (hh : h ∈ Finsupp.supported ℂ_[p] ℂ_[p] {ζ | S.Near ζ}) (t) : D.IsRationalFractionData (fun i => (S.f i).1) S.v (S.Ψ h) (g t) :=
    ⟨S.ok.zeros, S.smooth _, S.ok.compact.mul_left, _, (FractionHypotheses.isDen ⟨S.ok.zeros, S.smooth _, S.ok.compact.mul_left, (G t).2, Subtype.prop _,
      S.det_ne (fun ζ k => hh (Finsupp.mem_support_iff.2 k)) n⟩ (hg t)).2⟩
  replace hh : h ∈ Finsupp.supported ℂ_[p] ℂ_[p] {ζ | S.Near ζ} := fun ζ k => hh ζ (Finsupp.mem_support_iff.1 k)
  rw [Finsupp.supported_eq_span_single] at ok hh
  have es (b : ℂ_[p]) (h : (I → ℂ_[p]) →₀ ℂ_[p]) : S.Ψ ⇑(b • h) = b • S.Ψ h := by ext; simp [Ψ]; ring
  have ea (h k : (I → ℂ_[p]) →₀ ℂ_[p]) : S.Ψ ⇑(h + k) = S.Ψ h + S.Ψ k := by ext; simp [Ψ]; ring
  rw [show (fun k => (h.sum fun ζ b => b * Res.mon ζ k) * Q.eval fun i => (k i : ℂ_[p])) =
    Finsupp.linearCombination ℂ_[p] (fun ζ k => Res.mon ζ k * Q.eval fun i => (k i : ℂ_[p])) h by
      ext; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, mul_assoc]]
  induction hh using Submodule.span_induction with
  | mem h hh => obtain ⟨ζ, hζ, rfl⟩ := hh; simpa using S.residue_one hκ hC hsC hg hQ hζ a
  | zero =>
    rw [← zero_smul ℂ_[p] (0 : (I → ℂ_[p]) →₀ ℂ_[p])]
    simp only [es, (ok (zero_mem _) _).smul_left]
    simp [mahlerCoefficient]
  | add h k hh hk ih ik =>
    simp only [ea, (ok hh _).add_left (ok hk _)]
    simpa [mahlerCoefficient, _root_.add_mul, Finset.sum_add_distrib] using ih.add ik
  | smul b h hh ih =>
    simp only [es, (ok hh _).smul_left]
    simpa [mahlerCoefficient, mul_assoc, Finset.mul_sum] using ih.mul_left b

end Setting
end Res

end ArtinSoluble.L.Vec
