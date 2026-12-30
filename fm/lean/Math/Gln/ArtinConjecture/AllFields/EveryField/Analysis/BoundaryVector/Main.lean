import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Density
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.BoundaryVector
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N h : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)
  [HasQuad K] [Fact (7 ≤ p)] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Vec.Site K E) (P : Par N)
  {s : Bool} {a r w : ℕ} {Ω Ω' : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K} {b : GL (Fin N) K} {δ : Chars G ℂ_[p]} {x : Vec.Pt K}
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu IsCont)

local notation "𝔦" => algebraMap (NormalClosureIntegers K) ℂ_[p]
local notation "𝔧" => algebraMap (NormalClosureIntegers K) (Edge.𝔸 (NormalClosureIntegers K) E)

variable (K) in
theorem isPoint : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  refine ⟨1, ‖ϖ.1‖, norm_nonneg _, not_le.1 fun l => h.not_dvd_one (NormalClosureIntegers.dvd_iff.2 (by simpa using l)), fun k a m => ?_⟩
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, NormalClosureIntegers.dvd_iff] at m
  rw [CritCl.norm_algebraMap_OK]; simpa using m

theorem mem_of_dvd {u v : NormalClosureIntegers K} {e : ℕ} (d : (p : NormalClosureIntegers K) ^ e ∣ u - v) : 𝔧 u - 𝔧 v ∈ E.𝕀 (NormalClosureIntegers K) ^ e :=
  Ideal.mem_of_dvd _ (by simpa only [map_pow, map_natCast, map_sub] using map_dvd 𝔧 d)
    (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap (Iwasawa (NormalClosureIntegers K) G) (E.𝔸 (NormalClosureIntegers K))) (E.natCast_mem_I (NormalClosureIntegers K))) e)

theorem cont (H : IsHolder F h a Ω) : IsCont (E.𝕀 (NormalClosureIntegers K)) (𝔧 ∘ Ω) := by
  refine .of_near (.comp_left (.intro (Vec.RationalInterpolation.isCompact_cpt.prod Vec.RationalInterpolation.isCompact_cpt) fun k n => ?_) (map_zero _)) fun e k => ?_
  · refine (map_eq_zero_iff _ inj).1 (norm_le_zero_iff.1 (ge_of_tendsto' (CritCl.tend (p := p)) fun e => dvd_iff.1 ?_))
    simpa using H (.single k 1) e fun g m => by simp [Overconvergence.base_zero (F := F) m n]
  · rw [← map_mul_left_nhds_one, eventually_map]
    refine mem_of_superset (prod_mem_nhds (basis_lev.mem (h + a * e)) (basis_lev.mem (h + a * e))) fun u m => mem_of_dvd ?_
    simpa [Finsupp.sum_sub_index, sub_mul] using H (.single (k * u) 1 - .single k 1) e fun g n => by
      simpa [Finsupp.sum_sub_index, sub_mul, Prod.mul_def] using Overconvergence.base_cong (F := F) n k m.1 m.2

variable (s) in
def m2 (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) (α β : Pole p (F.Idx N)) : E.𝔸 (NormalClosureIntegers K) := mu₂ F S s (𝔧 ∘ Ω) α β

variable (s r δ) in
structure Has (α β : Pole p (F.Idx N)) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) (v : ℂ_[p]) : Prop where
  cont : IsCont (E.𝕀 (NormalClosureIntegers K)) (𝔧 ∘ Ω)
  rad : (m2 F S s Ω α β).Over r r
  val : E.val 𝔦 (m2 F S s Ω α β) δ = v

section
variable {F S} {α β : Pole p (F.Idx N)} {v v' : ℂ_[p]}

theorem isD : Kron.IsDist .univ (EF.Op.meas F s S (NormalClosureIntegers K) α) := (isInt_mu α).dist

theorem m2_close (c : IsCont (E.𝕀 (NormalClosureIntegers K)) (𝔧 ∘ Ω)) (c' : IsCont (E.𝕀 (NormalClosureIntegers K)) (𝔧 ∘ Ω')) {e : ℕ} (d : ∀ k, (p : NormalClosureIntegers K) ^ e ∣ Ω k - Ω' k) :
    m2 F S s Ω α β - m2 F S s Ω' α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  have key {s α} {f g : GL (Fin N) K → _} (c : IsCont (E.𝕀 (NormalClosureIntegers K)) f) (c' : IsCont (E.𝕀 (NormalClosureIntegers K)) g) (d : ∀ k, f k - g k ∈ E.𝕀 (NormalClosureIntegers K) ^ e) :
      mu F s S _ f α - mu F s S _ g α ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
    rw [mu, mu, ← EF.Op.adic_sub isD c c']; exact EF.Op.adic_mem_pow isD (c.sub c') d
  exact key (EF.Op.isCont_adic isD c) (EF.Op.isCont_adic isD c') fun k => key (c.right k) (c'.right k) fun _ => mem_of_dvd (d _)

variable (cv : E.Conv (algebraMap (NormalClosureIntegers K) ℂ_[p]) r δ)
include cv

theorem Has.zero : Has F S s r δ α β 0 0 := by
  have e : m2 F S s 0 α β = 0 := by simp only [m2, mu₂, mu, Function.comp, Pi.zero_apply, map_zero, EF.Op.adic_zero isD]
  exact ⟨by simpa only [Function.comp_def, Pi.zero_apply, map_zero] using IsCont.zero, e ▸ Bdry.over_zero, e ▸ Bdry.Conv.val_zero cv⟩

theorem Has.add (a : Has F S s r δ α β Ω v) (b : Has F S s r δ α β Ω' v') : Has F S s r δ α β (Ω + Ω') (v + v') := by
  have k : 𝔧 ∘ (Ω + Ω') = fun k => (𝔧 ∘ Ω) k + (𝔧 ∘ Ω') k := funext fun _ => map_add ..
  have e : m2 F S s (Ω + Ω') α β = m2 F S s Ω α β + m2 F S s Ω' α β := by
    simp only [m2, k, mu₂, mu, EF.Op.adic_add isD (a.cont.right _) (b.cont.right _)]
    exact EF.Op.adic_add isD (EF.Op.isCont_adic isD a.cont) (EF.Op.isCont_adic isD b.cont)
  exact ⟨k ▸ a.cont.add b.cont, e ▸ a.rad.add b.rad, by rw [e, ← a.val, ← b.val]; exact Bdry.Conv.val_add cv a.rad b.rad⟩

theorem Has.smul (a : Has F S s r δ α β Ω v) (c : NormalClosureIntegers K) : Has F S s r δ α β (fun k => c * Ω k) (𝔦 c * v) := by
  have k : (𝔧 ∘ fun k => c * Ω k) = fun k => 𝔧 c * (𝔧 ∘ Ω) k := funext fun _ => map_mul ..
  have e : m2 F S s (fun k => c * Ω k) α β = algebraMap (Iwasawa (NormalClosureIntegers K) G) _ (algebraMap _ _ c) * m2 F S s Ω α β := by
    simp only [m2, k, mu₂, mu, EF.Op.adic_const_mul isD (a.cont.right _)]
    exact EF.Op.adic_const_mul isD (EF.Op.isCont_adic isD a.cont) _
  refine ⟨k ▸ a.cont.const_mul _, e ▸ a.rad.smul _, ?_⟩
  rw [e]
  exact (Bdry.Conv.val_mul cv (Bdry.over_algebraMap (m := r) _) a.rad).trans
    (congrArg₂ _ ((Bdry.Conv.val_algebraMap cv _).trans (ev_algebraMap (p := p) ..)) a.val)

theorem Has.of_span (a : Has F S s r δ α β Ω v) {A} (m : 𝔦 ∘ Ω ∈ Submodule.span ℚ A) (T : (_ → ℂ_[p]) →+ ℂ_[p])
    (k : ∀ g ∈ A, ∃ Ω, 𝔦 ∘ Ω = g ∧ Has F S s r δ α β Ω (T g)) : v = T (𝔦 ∘ Ω) := by
  obtain ⟨⟨n, n0⟩, m⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ A _ m
  have e (n : ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) : (𝔦 ∘ fun k => n * Ω k) = n • 𝔦 ∘ Ω := by ext; simp
  obtain ⟨Ω', i, b⟩ := Submodule.span_induction (p := fun g _ => ∃ Ω, 𝔦 ∘ Ω = g ∧ Has F S s r δ α β Ω (T g)) k
    ⟨0, by ext; simp, T.map_zero ▸ .zero cv⟩ (by rintro _ _ - - ⟨f, rfl, a⟩ ⟨g, rfl, b⟩; exact ⟨f + g, by ext; simp, T.map_add .. ▸ a.add cv b⟩)
    (by rintro n _ - ⟨f, rfl, a⟩; exact ⟨_, e n f, by rw [map_zsmul]; simpa using a.smul cv n⟩) m
  obtain rfl := inj.comp_left (i.trans (e n Ω).symm)
  simpa [nonZeroDivisors.ne_zero n0] using ((a.smul cv n).val.symm.trans b.val).trans (map_zsmul T n _)
end

theorem translate (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) (f) : ∃ g, ∀ ω k, P.coef f ω (k * b) = P.coef g (ω.mul (idOrInverseTranspose P.o b)) k := by
  obtain ⟨c, e⟩ := exists_lift (K := K) (z := P.cut b)
    (by rw [Par.cut, if_pos m, algHom_apply]; exact prod_mem fun σ _ => zpow_mem (CritCl.emb_mem ..) _) (cut_le P)
  refine ⟨Polynomial.C c • f, fun ω k => ?_⟩
  simp only [Par.coef, Crit.smul_apply, Polynomial.aeval_C, e, Par.cut, map_mul, mul_mem_cancel_right m, if_pos m]
  split_ifs with n
  · rw [AffinoidPoint.mul_mul _ (iwahori_le_monoid n) (iwahori_le_monoid m), Units.val_mul, mul_assoc]
  · simp

variable (h) in
def pr (b : GL (Fin N) K) (w : ℕ) (f : Crit K P.s P.𝒱) (k : GL (Fin N) K × GL (Fin N) K) : NormalClosureIntegers K :=
  cf P w f (k.1 * b) * (nearCen N F h).indicator (cf P w (tp K P)) k.2

def tv (x : Vec.Pt K) (α : Pole p (F.Idx N)) (b : GL (Fin N) K) (w : ℕ) (f : Crit K P.s P.𝒱) : ℂ_[p] := tn F P.s (fun k => P.coef f (om w) (k * b)) x α

variable {F P} {f : Crit K P.s P.𝒱}

theorem map_pr (k) : 𝔦 (pr h F P b w f k) = P.coef f (om w) (k.1 * b) * (nearCen N F h).indicator (P.hi w) k.2 := by
  simp only [pr, map_mul, Set.indicator_apply, apply_ite 𝔦, map_zero, map_integralCoef_eq_coef, coef_top_eq_highest]

theorem holder (H : P.Holds F h a) (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) (w f) : IsHolder F h a (pr h F P b w f) := fun d e k => by
  obtain ⟨g, t⟩ := translate P m f
  simpa only [dvd_iff, map_finsuppSum, map_mul, map_intCast, map_pr, t, AffinoidPoint.mul_w, weightPoint_w] using H d e k g ((om w).mul (idOrInverseTranspose P.o b))

theorem doubleMeasure_product_eq_mul (H : P.Holds F h a) (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) (α β) : m2 F S s (pr h F P b w f) α β =
    mu F (!s) S _ (𝔧 ∘ (nearCen N F h).indicator (cf P w (tp K P))) β * mu F s S _ (𝔧 ∘ fun k => cf P w f (k * b)) α := by
  have one : cf P w (tp K P) 1 = 1 := inj <| by
    rw [map_integralCoef_eq_coef, coef_top_eq_highest]
    have e : pw (w : ℂ_[p]) 1 = 1 := by
      simpa using (hasSum_binomial_weightPow (u := 0) two (IsUltrametricDist.norm_natCast_le_one ℂ_[p] w) (by simp)).unique (hasSum_single 0 (by simp +contextual))
    simp [Par.hi, Par.cut, top, mats, Matrix.submatrix_one _ (Fin.castLE_injective _), e]
  have c := (cont (E := E) F (holder (b := 1) H (by simp) w (tp K P))).right 1
  have d := (cont (E := E) F (holder H m w f)).swap.right 1
  simp only [Function.comp, pr, mul_one, one_mul, one, Set.indicator_of_mem (show 1 ∈ nearCen N F h from ⟨1, by simp⟩)] at c d
  simp only [m2, mu₂, mu, Function.comp_def, pr, map_mul, EF.Op.adic_const_mul isD c]
  rw [EF.Op.adic_mul_const isD d, mul_comm]

theorem ud (alg : IsAlg x.χ) (big : ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights x.χ σ) (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) :
    ∃ h c, ∀ w f, Under (doms N K P.s h) c fun k => (x.χ k.det : ℂ_[p])⁻¹ • P.coef f (om w) (k * b) := by
  obtain ⟨h, c, u⟩ := isUniformlyDominant_twist_coef P two alg big
  exact ⟨h, c, fun w f => (translate P m f).elim fun g t => by simp only [t]; exact u (_, _)⟩

variable (F) in
theorem nice_testVector_of_isAlgebraic (alg : IsAlg x.χ) (big : ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights x.χ σ) (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) (α) : Nice (tv F P x α b) := by
  obtain ⟨h, c, u⟩ := ud alg big m
  obtain ⟨T, e⟩ := exists_form F P.s x α
  have e (w f) : tv F P x α b w f = T fun k => 𝔦 (cf P w f (k * b)) := by simp only [map_integralCoef_eq_coef]; exact e _ ⟨h, c, u w f⟩
  refine ⟨fun w f g => ?_, fun w Q f => ?_, fun {w f v g} _ d => tendsto_tn_of_tendsto F (y := fun _ => x) (fun n => u (v n) (g n)) (fun k =>
    .const_smul (tendsto_of_le fun n => by simpa only [dvd_iff, map_sub, map_integralCoef_eq_coef] using d n (k * b)) _) (fun _ => rfl) α⟩
  · simp only [e, integralCoef_add, map_add]; exact T.map_add ..
  · simp only [e, integralCoef_smul, map_mul]; exact T.map_smul ..

theorem exists_rad (hS : S.IsUniv) (H : P.Holds F h a) : ∃ r, (∀ Ω, 𝔦 ∘ Ω ∈ base N F h → ∀ α β, (m2 F S P.s Ω α β).Over r r) ∧
    ∀ {b}, idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N → ∀ w f α β, (m2 F S P.s (pr h F P b w f) α β).Over r r := by
  obtain ⟨r, k⟩ := pair_over N F P.s hS h
  obtain ⟨r', k'⟩ := holder_over (N := N) (F := F) (S := S) (s := P.s) (Λ := NormalClosureIntegers K) h a
  refine ⟨max r r', fun Ω m α β => (k Ω m α β).mono le_sup_left le_sup_left, fun {b} m w f α β =>
    (k' (fun k => algebraMap _ _ (pr h F P b w f k)) (fun d e l => ?_) α β).mono le_sup_right le_sup_right⟩
  simpa only [map_pow, map_natCast, map_finsuppSum, map_mul, map_intCast] using map_dvd (algebraMap _ (Iwasawa (NormalClosureIntegers K) G)) (holder H m w f d e l)

variable {S} (hS : S.IsUniv) (H : P.Holds F h a)
include hS H

theorem nice_val : ∀ᶠ δ in E.near ℂ_[p], ∀ b, idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N → ∀ α β, Nice fun w f => E.val 𝔦 (m2 F S P.s (pr h F P b w f) α β) δ := by
  obtain ⟨r, -, rad⟩ := exists_rad S hS H
  filter_upwards [E.eventually_conv (isPoint K) r, tendsto_val_of_isWeakAdicLimit ℂ_[p] E (isPoint K) r] with δ cv lim b m α β
  have has (w f) : Has F S P.s r δ α β (pr h F P b w f) _ := ⟨cont F (holder H m w f), rad m w f α β, rfl⟩
  refine ⟨fun w f g => ?_, fun w Q f => ?_, fun {w f v g} c d => lim _ _ _ _ (fun e j => (eventually_ge_atTop e).mono fun n l => ⟨0, ?_⟩) (.of_forall fun _ => rad m ..)⟩
  · rw [← ((has w f).add cv (has w g)).val]; unfold pr; simp only [integralCoef_add, add_mul, Pi.add_def]
  · rw [← ((has w f).smul cv _).val]; unfold pr; simp only [integralCoef_smul, mul_assoc]
  rw [mul_zero, map_zero, sub_zero]
  refine Ideal.pow_le_pow_right l (m2_close (has ..).cont (has ..).cont fun k => dvd_mul_sub_mul (d n _) ?_)
  by_cases m : k.2 ∈ nearCen N F h <;> simp [m, lipschitz_pow_dvd_cf_tp_sub_of_modEq (c n)]

theorem of_large : ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∀ (D : Emb p K → ℤ) t, (∀ σ, N + D σ ≤ integerWeights y.1.χ σ) → (∀ σ ∈ cmType K P.s, P.big ≤ integerWeights y.1.χ σ) →
    ∀ w β, ∃ c, ∀ b, idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N → ∀ f, 𝔦 ∘ pr h F P b w f ∈ Submodule.span ℚ (gens h F P D t) →
    ∀ α, E.val 𝔦 (m2 F S P.s (pr h F P b w f) α β) y.2 = c * tv F P y.1 α b w f := by
  obtain ⟨r, rad₀, rad⟩ := exists_rad S hS H
  filter_upwards [S.of_near (E.eventually_conv (isPoint K) r), S.of_far Vec.GroupRingFactorisation.ev_isFar, pair_value N F P.s hS h] with y cv ⟨_, far⟩ val η D t le big w β
  obtain ⟨u, val⟩ := val η
  obtain ⟨T', e'⟩ := exists_form F (!P.s) y.1 β
  refine ⟨u (t - ∑ σ, N * D σ) * T' ((nearCen N F h).indicator (P.hi w)), fun b m f sp α => ?_⟩
  obtain ⟨T, e⟩ := exists_form F P.s y.1 α
  obtain ⟨L, hL⟩ : ∃ L : (_ → ℂ_[p]) →+ ℂ_[p], ∀ Ω : _ × _ → _, L Ω = u (t - ∑ σ, N * D σ) * T fun k => T' fun k' => Ω (k, k') :=
    ⟨((u (t - ∑ σ, N * D σ)).val • T ∘ₗ .pi fun k => T' ∘ₗ .funLeft _ _ (Prod.mk k)).toAddMonoidHom, fun _ => rfl⟩
  refine (Has.of_span cv ⟨cont F (holder H m w f), rad m w f α β, rfl⟩ sp L fun φ ⟨n, sum, g, cpt, k⟩ => ?_).trans ?_
  · have mem : φ ∈ base N F h := ⟨_, n, D, g, cpt, isBox F P, k⟩
    obtain ⟨Ω, rfl⟩ := Overconvergence.base_int (F := F) mem
    obtain ⟨d', d⟩ := fubini (s := P.s) F (isLv_ori h F P.o) (isLv_nearCen F) far.isAlg le n g T' k
    refine ⟨Ω, rfl, cont (h := h) (a := 1) F fun d e l => ?_, rad₀ Ω mem α β, (val _ n D g cpt (isBox F P) le Ω k α β).trans ?_⟩
    · simpa only [dvd_iff, map_finsuppSum, map_mul, map_intCast, one_mul, Function.comp] using l _ mem
    · rw [hL, ← e _ d, ← sum]; simp only [← e' _ (d' _), Finset.sum_sub_distrib, Nat.cast_sum]; rfl
  · obtain ⟨_, _, d⟩ := ud far.isAlg big m
    rw [hL, tv, e _ ⟨_, _, d w f⟩, mul_assoc, ← smul_eq_mul (T' _), ← T.map_smul]
    refine congrArg _ (congrArg T (funext fun k => ?_))
    simp only [Function.comp, map_pr]
    exact (T'.map_smul ..).trans (mul_comm (G := ℂ_[p]) ..)

omit hS H in
variable (h F P) in
theorem proj_mem₂ (dvd : (p : ℤ) ^ 2 - 1 ∣ (w : ℤ)) : ∃ (D : Emb p K → ℤ) (t : ℕ), (∀ σ ∈ cmType K P.s, N + D σ ≤ P.big) ∧
    ∀ {b}, idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N → ∀ {f}, IsGen w f → 𝔦 ∘ pr h F P b w f ∈ Submodule.span ℚ (gens h F P D t) := by
  obtain ⟨D, t, le, sp⟩ := mem_span h F P two dvd
  refine ⟨D, t, fun σ m => le σ (by simpa [cmType] using m), ?_⟩
  rintro b m _ ⟨u, n, rig, sm, rfl⟩
  refine Set.mem_of_eq_of_mem (funext fun k => (map_pr k).trans (congrArg (· * _) ?_))
    (Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℚ ℂ_[p] fun k : _ × _ => (k.1 * b, k.2)) (sp u n rig sm)))
  · simp only [Par.coef, Par.cut]; split_ifs with m
    · rw [of_gen u rig, om_mul_y_eq_mats m, AffinoidPoint.mul_w, weightPoint_w]
    · simp
  · rintro _ ⟨_, ⟨n, sum, g, cpt, rfl⟩, rfl⟩
    refine ⟨n, sum, b * g, (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem ((isLv_ori h F _).le m) cpt, funext fun k => ?_⟩
    simp [Set.indicator_apply, supp, mul_mem_cancel_right m, mul_assoc]

theorem main : ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → (∀ σ ∈ cmType K P.s, P.big ≤ integerWeights y.1.χ σ) → ∀ b, idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N → ∀ α β γ w f g,
    E.val 𝔦 (m2 F S P.s (pr h F P b w f) α β) y.2 * tv F P y.1 γ 1 w g = E.val 𝔦 (m2 F S P.s (pr h F P 1 w g) γ β) y.2 * tv F P y.1 α b w f := by
  obtain ⟨r, -, rad⟩ := exists_rad S hS H
  obtain ⟨c, _, hol⟩ := E.exists_holAt ℂ_[p] (isPoint K) r
  obtain ⟨k, seq, all⟩ := exists_seq 𝔈 K P.s
  obtain ⟨σ, sec, lifts⟩ := Vec.GroupRingFactorisation.exists_sec (𝔈 := 𝔈) hS
  have lifts : ∀ᶠ x in Vec.far 𝔈 K, S.Lifts (x.χ.comp σ) x.χ := Vec.GroupRingFactorisation.ev_isFar.mono fun x ⟨j, h⟩ => lifts j x h
  filter_upwards [S.of_near (nice_val hS H), S.of_near (P := (· ∈ E.nearSet ℂ_[p] (c + 1))) (mem_iInf_of_mem (c + 1) (mem_principal_self _)), S.ev_lifts,
    S.of_far Vec.GroupRingFactorisation.ev_isFar, S.of_far lifts, S.of_far (all lifts), S.of_far (all (hS.eventually_far.1 (of_large hS H)))]
    with y nice near ly ⟨_, far⟩ l₀ l cls η big b m α β γ
  have one : idOrInverseTranspose P.o 1 ∈ iwahoriSubgroup₈ K N := by simp
  refine dense (nice b m α β) (nice_testVector_of_isAlgebraic F far.isAlg big m α) (nice 1 one γ β) (nice_testVector_of_isAlgebraic F far.isAlg big one γ) fun w dvd f g hf hg => ?_
  have V {b} (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) (f α) := Vec.GroupRingFactorisation.tendsto_of_holAt (hol r _ (rad m w f α β)).1 near (l := atTop) (ψ := fun n => (shift y.1 (k n)).χ.comp σ)
    fun g => by have := ly _ (sec g).1; rw [(sec g).2] at this; rw [this]; exact seq.tendsto y.1 (sec g).1
  have T {b} (m : idOrInverseTranspose P.o b ∈ iwahoriSubgroup₈ K N) (f α) : Tendsto (fun n => tv F P (shift y.1 (k n)) α b w f) atTop (𝓝 (tv F P y.1 α b w f)) := by
    obtain ⟨_, _, d⟩ := ud far.isAlg big m
    refine seq.tendsto_tn_shift F (σ.comp S.π) (fun _ => (sec _).1) (fun n u hu => ?_) ⟨_, _, d w f⟩
      (fun g n => coef_zero P _ _ (mt ((Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem_cancel_right ((isLv_ori h F _).le m)).1 n)) α
    have : y.1.χ (σ (S.π u)) * algHom (k n) (σ (S.π u)) = y.1.χ u * algHom (k n) u := Units.ext (l n u hu)
    rwa [show y.1.χ (σ (S.π u)) = y.1.χ u from Units.ext (l₀ u hu), mul_right_inj] at this
  obtain ⟨D, t, le, sp⟩ := proj_mem₂ h F P dvd
  refine tendsto_nhds_unique_of_eventuallyEq ((V m f α).mul (T one g γ)) ((V one g γ).mul (T m f α)) ?_
  filter_upwards [eventually_all.2 fun σ => eventually_ge_atTop (N + D σ - integerWeights y.1.χ σ).toNat] with n hn
  have e (σ) : integerWeights (shift y.1 (k n)).χ σ = integerWeights y.1.χ σ + k n σ := congrFun (shift_alg far.isAlg _).2 σ
  have big (σ m) : P.big ≤ integerWeights (shift y.1 (k n)).χ σ := (big σ m).trans (by rw [e, seq.rig n σ m, add_zero])
  obtain ⟨c, e⟩ := cls n _ (l n) η D t (fun σ => (em _).elim (fun m => (le σ m).trans (big σ m)) fun m => by
    have := seq.leOfNotMemCmType n σ m; have := hn σ; rw [e]; omega) big w β
  rw [e b m f (sp m hf), e 1 one g (sp one hg), mul_right_comm]

end ArtinAllFields.EF.An.BoundaryVector
