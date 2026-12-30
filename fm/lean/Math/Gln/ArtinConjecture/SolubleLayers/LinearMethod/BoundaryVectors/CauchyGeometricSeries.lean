import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.HolomorphicSeries
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Torus
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Nullstellensatz
noncomputable section
open Filter Topology Function
open scoped Matrix
namespace ArtinSoluble.L.Vec.PolydiscCauchyFormula
open C.Rec C.Rec.Disc
open C.Rec.Sh (sp mem_spanRange mem_spanRange_iff_mem_ideal)
variable {p : ℕ} [Fact p.Prime] {I X σ V : Type} [Fintype I] [DecidableEq I] [Fintype σ] [TopologicalSpace V] {D : Disc p I X} {ρ ρ' : I → ℝ}

variable (p ρ) in
def Tate : Subring (BanachLaurentSeries ℂ_[p] ρ) := ⨅ i, BanachLaurentSeries.reg ℂ_[p] ρ i
lemma reg (x : Tate p ρ) (i) : x.1 ∈ BanachLaurentSeries.reg ℂ_[p] ρ i := Subring.mem_iInf.1 x.2 i
variable (D) in
lemma exists_hom (h : IsRad ρ) : ∃ Φ : D.hol →+* Tate p ρ, ∀ f, (Φ f).1 = ofFun D ρ f :=
  let ⟨Φ, e⟩ := h.exists_ofFun D; ⟨Φ.codRestrict _ fun f => Subring.mem_iInf.2 (e f ▸ h.ofFun_mem f.2), e⟩
variable (D) in
lemma exists_rad (h : IsRad ρ) : ∃ r < 1, ∀ x ∈ box D ρ, D.rad x ≤ r :=
  let ⟨r, r1, r0, k⟩ := Sh.exists_above one_pos h.lt; ⟨r, r1, fun _ m => ReciprocityFractions.rad_le.2 ⟨r0, fun i => (m i).trans (k i)⟩⟩

lemma eval_near {R A τ : Type} [CommRing R] [NormedCommRing A] [IsUltrametricDist A] (j : R →+* A) (hj : ∀ r, ‖j r‖ ≤ 1) (z : τ → A) (hz : ∀ k, ‖z k‖ < 1)
    (F : MvPolynomial τ R) : ‖j F.constantCoeff - F.eval₂ j z‖ < 1 ∧ ‖F.eval₂ j z‖ ≤ 1 := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [hj]
  | add F G a b =>
    rw [map_add, map_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact ⟨(IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt a.1 b.1), (IsUltrametricDist.norm_add_le_max ..).trans (max_le a.2 b.2)⟩
  | mul_X F k a =>
    have l := (_root_.norm_mul_le ..).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right a.2 (norm_nonneg _) (hz k))
    simp [l, l.le]

lemma eval_mem {R A τ : Type} [CommRing R] [CommRing A] (j : R →+* A) {J : Ideal A} {z y : τ → A} (h : ∀ k, z k - y k ∈ J) (F : MvPolynomial τ R)
    (e : F.eval₂ j z = 0) : F.eval₂ j y ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.eval₂_comp_left, ← show Ideal.Quotient.mk J ∘ z = Ideal.Quotient.mk J ∘ y from
    funext fun k => Ideal.Quotient.eq.2 (h k), ← MvPolynomial.eval₂_comp_left, e, map_zero]
lemma map_mem_span₂ {R Q : Type} [CommRing R] [CommRing Q] {f : σ → R} (φ : R →+* Q) {x} (h : x ∈ sp f) : φ x ∈ sp fun i => φ (f i) :=
  Sh.spanRange_le_of_mem (J := (sp fun i => φ (f i)).comap φ) (mem_spanRange fun i => φ (f i)) h

lemma geom_mem {R : Type} [CommRing R] (S : Subring R) {a b : R} (ha : a ∈ S) (hb : b ∈ S) (k : ℕ) : ∃ c ∈ S, a ^ k - b ^ k = (a - b) * c :=
  let ⟨c, e⟩ := sub_dvd_pow_sub_pow (⟨a, ha⟩ : S) ⟨b, hb⟩ k; ⟨c, c.2, congrArg Subtype.val e⟩

lemma exists_delta (h : IsRad ρ) {f : I → X → ℂ_[p]} {v : V → X} (hf : D.IsZeros f v) {w} (hw : w ∈ D.hol) (h0 : ∀ a, v a ∈ box D ρ → w (v a) ≠ 0) :
    ∃ δ > 0, ∀ x ∈ box D ρ, ∃ i : Option I, δ ≤ ‖(i.elim w f : X → ℂ_[p]) x‖ := by
  by_contra! n
  choose x m lt using fun k : ℕ => n (1 / (k + 1)) (by positivity)
  have t (i) := (squeeze_zero_norm (fun k => (lt k i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left (Ultrafilter.of_le atTop)
  obtain ⟨r, r1, hr⟩ := exists_rad D h
  obtain ⟨a, l⟩ := hf.near r r1 (.map x (.of atTop)) (eventually_map.2 (.of_forall fun k => hr _ (m k))) fun i => t (some i)
  exact h0 a (fun i => le_of_tendsto (l i 1).norm (eventually_map.2 (.of_forall fun k => m k i)))
    (tendsto_nhds_unique (tendsto_of_T (x := id) hw l) (t none))

lemma rat_inj : Injective (rat : (I → PInvertedNaturals p) → _) := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
lemma principalPart_ofFun_mul (h : IsRad ρ) {K : BanachLaurentSeries ℂ_[p] ρ} {α : M p I} (e : ∀ a, BanachLaurentSeries.pp a K = α a) {g} (hg : g ∈ D.hol) (a) : BanachLaurentSeries.pp a (ofFun D ρ g * K) = D.mul g α a := by
  have s (a : Pole p I) : ∑' b, D.coeff g b * α (a.add b) = BanachLaurentSeries.pp a (ofFun D ρ g * K) := by
    refine (tsum_congr fun b => ?_).trans (((rat_inj (p := p)).hasSum_iff fun b n => ?_).2 (BanachLaurentSeries.hasSum_coeff_mul (ofFun D ρ g) K (-rat a.e))).tsum_eq
    · rw [comp_apply, h.coeff_ofFun hg, rat_inj.extend_apply, ← e, ← neg_add']; rfl
    · rw [h.coeff_ofFun hg, extend_apply' _ _ _ n]; exact zero_mul _
  simp only [Disc.mul, s]; rw [M.ofFun_apply (h.null_principalPart _)]

variable (D) in
def tt (i : I) : D.hol := ⟨_, T_mem i 1⟩

lemma exists_monic {f : I → D.hol} {v : V → X} (hv : D.IsZeros (fun i => f i) v) {e : D.hol} (s : D.IsStep (fun i => f i) e) (he : e * (e - 1) ∈ sp f)
    (i : I) {c : ℂ_[p]} (c0 : c ≠ 0) (lt : ∀ a, e.1 (v a) = 1 → ‖D.T (v a) i 1‖ < ‖c‖) :
    ∃ n > 0, ∃ w : D.hol, (∀ x, ‖w.1 x‖ ≤ ‖(p : ℂ_[p])‖ * ‖c‖ ^ n) ∧ e * (tt D i ^ n - w) ∈ sp f := by
  obtain ⟨Q, sys, hQ⟩ := s.fin
  obtain ⟨r, r1, ε, ε0, rem⟩ := sys.exists_rem_int
  obtain ⟨r', l, r1⟩ := exists_between r1
  have p0 := Div.p_ne (p := p)
  have d0 := norm_pos_iff.2 (mul_ne_zero p0 c0)
  have g := ReciprocityFractions.smul_mem_hol c⁻¹ (tt D i).2
  obtain ⟨n, u, m, hu, k⟩ := ReciprocityFractions.pow_near (Q := fun _ : Unit => (e - 1).1) hv (fun _ => (e - 1).2) g l r1 (mul_pos d0 ε0) fun a _ y => by
    simpa [tt, inv_mul_lt_one₀ (norm_pos_iff.2 c0)] using lt a (sub_eq_zero.1 (y ()))
  obtain ⟨w, int, hw⟩ := rem _ (ReciprocityFractions.smul_mem_hol ((p : ℂ_[p]) * c)⁻¹ (sub_mem (pow_mem g n) hu)) fun x hx => by
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ d0]; exact k x hx
  have int' : (tt D i).1 * w ∈ D.int := mul_mem (T_mem i 1) int
  refine ⟨n + 1, n.succ_pos, ⟨_, ReciprocityFractions.smul_mem_hol ((p : ℂ_[p]) * c ^ (n + 1)) (mem_int.1 int').1⟩, fun x => ?_, mem_spanRange_iff_mem_ideal.2 ?_⟩
  · simp only [Pi.smul_apply, norm_smul, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) ((mem_int.1 int').2 x)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
  refine ReciprocityFractions.ofEq (ReciprocityFractions.lmul (ReciprocityFractions.smul_mem_hol (c ^ n) (tt D i).2) (add_mem (Div.ideal_smul ((p : ℂ_[p]) * c) (ReciprocityFractions.kills hw hQ))
    (add_mem (ReciprocityFractions.lmul e.2 ha) (ReciprocityFractions.kills (e := e.1) hb fun _ => mem_spanRange_iff_mem_ideal.1 he)))) (funext fun x => ?_)
  simp [mul_pow]; field_simp; ring

lemma exists_cof {A O : Type} [CommRing A] [CommRing O] {R : I → Subring A} (j : O →+* A) (reg : ∀ x i, j x ∈ R i) {f P : I → O} {e g : O} {B : Matrix I I O} {K}
    (hK : Symbol.IsCof R (j ∘ P) K) (hB : ∀ i, ∑ l, B i l * f l = e * P i) (he : 1 - e ∈ sp f) (hg : g - e ∈ sp f) :
    ∃ c, Symbol.IsCof R (j ∘ f) c ∧ c.det - j (g * B.det) * K.det ∈ Symbol.triv R := by
  have kill {f : I → O} {c x} (h : Symbol.IsCof R (j ∘ f) c) (m : x ∈ sp f) : j x * c.det ∈ Symbol.triv R := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]; exact sum_mem fun i _ => Symbol.mul_mem_triv (reg _) (h.mul_det i)
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 he
  obtain ⟨N, hN, d⟩ : ∃ N : Matrix I I O, N *ᵥ f = P ∧ N.det - B.det ∈ sp P := by
    refine ⟨.of fun i l => B i l + P i * b l, funext fun i => ?_, ?_⟩
    · simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hb, hB]; ring
    rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]; congr 1; ext i l
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (mem_spanRange P i)]
  have c := Symbol.IsCof.mul (R := R) (M := j.mapMatrix N) (u := j ∘ f) (c := K)
    (by convert hK using 1; funext i; rw [← hN]; exact (j.map_mulVec ..).symm) fun _ _ => reg _
  refine ⟨_, c, ?_⟩
  convert add_mem (kill c (sub_mem he hg)) (kill hK (Ideal.mul_mem_left _ g d)) using 1
  simp only [Matrix.det_mul, ← RingHom.map_det, map_mul, map_sub, map_one]; ring

variable (h : IsRad ρ) {Φ : D.hol →+* Tate p ρ} (hΦ : ∀ f, (Φ f).1 = ofFun D ρ f)
include h

include hΦ in
lemma one_mem (h' : IsRad ρ') (hlt : ∀ i, ρ i < ρ' i) (f : σ → D.hol) {δ : ℝ} (hδ : 0 < δ) (e : ∀ x ∈ box D ρ', ∃ i, δ ≤ ‖(f i).1 x‖) :
    1 ∈ sp fun i => Φ (f i) := by
  choose c c0 c1 c2 using fun i => C.Rec.Null.exists_norm (p := p) (h.pos i).le (hlt i) (h'.lt i).le
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℂ_[p] hδ
  obtain ⟨r, r1, hr⟩ := exists_rad D h'
  choose f' hf' df using fun i => mem_holIn.1 (f i).2 r r1 _ (half_pos d0)
  obtain ⟨n, F, F1, hF⟩ := C.Rec.Null.rel_top (D := D) (τ := I ⊕ σ) (Sum.elim (fun i x => D.T x i 1) f') (fun k _ => Sum.elim c (fun _ => d) k)
    (Sum.forall.2 ⟨fun i => C.Rec.Null.T_poly i 1, hf'⟩) (fun _ => C.Rec.Null.const_poly trivial) fun x H => by
      have m : x ∈ box D ρ' := fun i => (H (.inl i)).trans (c2 i).le
      obtain ⟨i, l⟩ := e x m
      exact (d1.trans_le l).not_ge (by simpa using Ser.add_le' ((df i x (hr x m)).trans (half_le_self d0.le)) (H (.inr i)))
  have nm (g : D.hol) {B} (k : ∀ x ∈ box D ρ, ‖g.1 x‖ ≤ B) : ‖(Φ g).1‖ ≤ B := hΦ g ▸ (h.norm_ofFun_le_iff g.2).2 k
  have fin (Z : X → I ⊕ I ⊕ σ → ℂ_[p]) (hZ : ∀ x, F.eval₂ (padicComplexIntegers₄ p).subtype (Z x) = 0) (s : ∀ k, ∃ (g u : D.hol) (c : ℂ_[p]) (B : ℝ),
      u ∈ sp f ∧ c ≠ 0 ∧ B < ‖c‖ ∧ (∀ x, Z x k = g.1 x / c) ∧ ∀ x ∈ box D ρ, ‖u.1 x - g.1 x‖ ≤ B) : 1 ∈ sp fun i => Φ (f i) := by
    choose g u c B m c0 lt val le using s
    obtain ⟨j, hj⟩ : ∃ j : ℂ_[p] →+* D.hol, ∀ c x, (j c).1 x = c := ⟨(Pi.constRingHom X ℂ_[p]).codRestrict _ ReciprocityFractions.cmem, fun _ _ => rfl⟩
    have m := eval_mem (j.comp (padicComplexIntegers₄ p).subtype) (J := sp f) (z := fun k => g k * j (c k)⁻¹) (y := fun k => (g k - u k) * j (c k)⁻¹)
      (fun k => by rw [← sub_mul, sub_sub_cancel]; exact Ideal.mul_mem_right _ _ (m k)) F (Subtype.ext (funext fun x => by
        refine (MvPolynomial.eval₂_comp_left (C.Rec.Null.atPt D ⊤ x) ..).trans (Eq.trans ?_ (hZ x))
        exact congrArg₂ (fun a b => F.eval₂ a b) (RingHom.ext fun _ => hj ..) (funext fun k => by simp [C.Rec.Null.atPt, hj, val, div_eq_mul_inv])))
    have n := (eval_near (((Subring.subtype _).comp Φ).comp (j.comp (padicComplexIntegers₄ p).subtype)) (fun r => nm _ fun x _ => (congrArg norm (hj r x)).trans_le r.2)
      ((Subring.subtype _).comp Φ ∘ fun k => (g k - u k) * j (c k)⁻¹) (fun k => (nm _ (B := B k / ‖c k‖) fun x b => by
        simpa [hj, div_eq_mul_inv, norm_sub_rev] using div_le_div_of_nonneg_right (le k x b) (norm_nonneg (c k))).trans_lt
          ((div_lt_one (norm_pos_iff.2 (c0 k))).2 (lt k))) F).1
    rw [F1, map_one, ← MvPolynomial.eval₂_comp_left] at n
    obtain ⟨k, e, -, r⟩ := BanachLaurentSeries.exists_inv n
    convert Ideal.mul_mem_left _ ⟨k, Subring.mem_iInf.2 fun i => r i (reg _ i)⟩ (map_mem_span₂ Φ m) using 1
    exact Subtype.ext e.symm
  refine fin _ (fun x => hF x (Sum.forall.2 ⟨c0, fun _ => norm_pos_iff.1 d0⟩)) ?_
  have pos := C.Rec.Null.ppow_pos (p := p) n
  rintro (i | i | i)
  · exact ⟨⟨_, T_mem i (ppow p n)⟩, 0, 1, _, zero_mem _, one_ne_zero, (Real.rpow_lt_one (h.pos i).le (h.lt i) pos).trans_eq norm_one.symm, by simp,
      fun x m => by simpa using (norm_addChar (D.T x i) (ppow p n)).trans_le (Real.rpow_le_rpow (norm_nonneg _) (m i) pos.le)⟩
  · exact ⟨tt D i, 0, c i, _, zero_mem _, c0 i, c1 i, fun _ => rfl, fun x m => by simpa [tt] using m i⟩
  · exact ⟨⟨_, poly_le (hf' i)⟩, f i, d, _, mem_spanRange f i, norm_pos_iff.1 d0, half_lt_self d0, fun _ => rfl,
      fun x m => df i x (hr x fun i => (m i).trans (hlt i).le)⟩

lemma geom_near {n : I → ℕ} (n0 : ∀ i, 0 < n i) {w P : I → D.hol} (hP : ∀ i, tt D i ^ n i - w i = P i) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (hw : ∀ i x, ‖(w i).1 x‖ ≤ θ * ρ i ^ n i) : (D.IsSys fun i => P i) ∧ ∃ (B : ℕ → I → D.hol) (N : ℕ → Pole p I),
    (∀ k i, (tt D i ^ n i) ^ (k + 1) - w i ^ (k + 1) = P i * B k i) ∧ (∀ k, D.Near (fun i => P i) (θ ^ (k + 1)) (N k) (.diagonal fun i => B k i)) ∧
    ∀ k i, rat (N k).e i = (n i * (k + 1) : ℕ) := by
  have le (i x) := (hw i x).trans (mul_le_of_le_one_right θ0 (pow_le_one₀ (h.pos i).le (h.lt i).le))
  have iw (i) : (w i).1 ∈ D.int := mem_int.2 ⟨(w i).2, fun x => (le i x).trans θ1.le⟩
  have ex (k : ℕ) (i) : ∃ B : D.hol, B.1 ∈ D.int ∧ (tt D i ^ n i) ^ k - w i ^ k = P i * B :=
    hP i ▸ geom_mem (D.int.comap D.hol.subtype) (Subring.pow_mem (D.int.comap D.hol.subtype) (x := tt D i) (T_mem i 1) (n i)) (iw i) k
  choose B iB hB using fun k => ex (k + 1)
  let N (k : ℕ) : Pole p I := ⟨fun i => (n i * (k + 1) : ℕ), fun i => by exact_mod_cast Nat.mul_pos (n0 i) k.succ_pos⟩
  have near (k) : D.Near (fun i => P i) (θ ^ (k + 1)) (N k) (.diagonal fun i => B k i) := by
    refine ⟨by positivity, fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [iB k i, zero_mem _], fun i x => ?_⟩
    rw [Matrix.mulVec_diagonal, mul_comm, ← Subring.coe_mul, ← hB, show D.pows (N k).e i x = _ from ReciprocityFractions.T_nat x i _]
    generalize k + 1 = m
    rw [AddSubgroupClass.coe_sub, Subring.coe_pow, Subring.coe_pow, Subring.coe_pow, Pi.sub_apply, Pi.pow_apply, Pi.pow_apply, Pi.pow_apply, pow_mul,
      show ReciprocityFractions.co D i x = (tt D i).1 x from rfl, sub_sub_cancel, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le i x) m
  have sys : D.IsSys fun i => P i := ⟨fun i => by simp only [← hP]; exact Subring.sub_mem _ (pow_mem (T_mem i 1) _) (iw i), _, by simpa, _, _, near 0⟩
  exact ⟨sys, B, N, hB, near, fun _ _ => rfl⟩

lemma geom {n : I → ℕ} (n0 : ∀ i, 0 < n i) {w P : I → D.hol} (hP : ∀ i, tt D i ^ n i - w i = P i) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (hw : ∀ i x, ‖(w i).1 x‖ ≤ θ * ρ i ^ n i) : (D.IsSys fun i => P i) ∧
    ∃ K, Symbol.IsCof (BanachLaurentSeries.reg ℂ_[p] ρ) (fun i => ofFun D ρ (P i)) K ∧ ∀ a, BanachLaurentSeries.pp a K.det = D.inv (fun i => P i) a := by
  obtain ⟨Φ, hΦ⟩ := h.exists_ofFun D
  obtain ⟨sys, B, N, hB, near, hN⟩ := geom_near h n0 hP θ0 θ1 hw
  obtain ⟨S, hS⟩ : ∃ S : AddChar (I → ℚ) (BanachLaurentSeries ℂ_[p] ρ), ∀ a, S a = BanachLaurentSeries.single ρ a 1 :=
    ⟨⟨fun a => BanachLaurentSeries.single ρ a 1, by simp, by simp [BanachLaurentSeries.single_mul]⟩, fun _ => rfl⟩
  have one (i) : S (Pi.single i (-n i)) * Φ (tt D i) ^ n i = 1 := by
    rw [hΦ, show (tt D i).1 = _ from (Div.mon_single i 1).symm, h.ofFun_mon, ← hS, ← S.map_nsmul_eq_pow, ← S.map_add_eq_mul, ← S.map_zero_eq_one]
    congr 1; funext j; by_cases e : j = i <;> simp [rat, e]
  have lt (i) : ‖S (Pi.single i (-n i)) * Φ (w i)‖ < 1 := by
    have a : ‖S (Pi.single i (-n i))‖ = (ρ i ^ n i)⁻¹ := by
      rw [hS, BanachLaurentSeries.norm_single, radiusWeight_eq_prod ρ h.pos, Fintype.prod_eq_single i fun j e => by simp [e]]; simp
    rw [hΦ]; refine (norm_mul_le_of_le a.le ((h.norm_ofFun_le_iff (w i).2).2 fun x _ => hw i x)).trans_lt ?_
    rwa [mul_comm θ, inv_mul_cancel_left₀ (pow_pos (h.pos i) _).ne']
  have ex (i) : ∃ K, K * Φ (P i) = 1 ∧ ∀ j ≠ i, K ∈ BanachLaurentSeries.reg ℂ_[p] ρ j := by
    obtain ⟨k, e, -, r⟩ := BanachLaurentSeries.exists_inv ((congrArg norm (sub_sub_cancel 1 _)).trans_lt (lt i))
    refine ⟨k * S (Pi.single i (-n i)), by rwa [← hP, map_sub, map_pow, mul_assoc, mul_sub, one], fun j ne => ?_⟩
    have m : S (Pi.single i (-n i)) ∈ BanachLaurentSeries.reg ℂ_[p] ρ j := hS _ ▸ BanachLaurentSeries.single_mem (by simp [ne]) _
    exact mul_mem (r j (sub_mem (Subring.one_mem _) (mul_mem m (hΦ _ ▸ h.ofFun_mem (w i).2 j)))) m
  choose K hK rK using ex
  refine ⟨sys, .diagonal K, ⟨fun i j k ne => by rw [Matrix.diagonal_apply]; split_ifs; exacts [rK i k ne, zero_mem _], by simp [← hΦ, hK]⟩, fun a => ?_⟩
  have val (k) : BanachLaurentSeries.pp a (∏ i, K i * (1 - (S (Pi.single i (-n i)) * Φ (w i)) ^ (k + 1))) = D.mul (Matrix.diagonal fun i => (B k i).1).det (.single (N k)) a := by
    have s : S (-rat (N k).e) = ∏ i, S (Pi.single i (-n i)) ^ (k + 1) := by
      rw [← Finset.univ_sum_single (-rat _)]
      refine (map_prod S.toMonoidHom (fun i => .ofAdd (Pi.single i ((-rat (N k).e) i))) _).trans (Finset.prod_congr rfl fun i _ => ?_)
      rw [← S.map_nsmul_eq_pow, ← Pi.single_smul']; simp [hN, mul_comm]
    rw [Matrix.det_diagonal, ← SubmonoidClass.coe_finset_prod, ← principalPart_ofFun_mul h (K := S (-rat (N k).e)) (fun b => ?_) (∏ i, B k i).2, ← hΦ, map_prod Φ, s, ← Finset.prod_mul_distrib]
    · refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      have e := congrArg Φ (hB k i); simp only [map_sub, map_pow, map_mul] at e
      rw [← one_pow (M := BanachLaurentSeries ℂ_[p] ρ) (k + 1), ← one i, mul_pow, mul_pow, ← mul_sub, e, mul_left_comm, ← mul_assoc (K i), hK, one_mul, mul_comm]
    classical simp [hS, M.single_apply, rat_inj.eq_iff, Pole.ext_iff, eq_comm]
  have t := ((BanachLaurentSeries.continuous_coeff (-rat a.e)).tendsto _).comp (tendsto_finset_prod .univ fun i _ =>
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt i)).comp (tendsto_add_atTop_nat 1)).const_sub 1).const_mul (K i))
  simp only [comp_def, sub_zero, mul_one] at t
  rw [Matrix.det_diagonal]
  exact tendsto_nhds_unique (t.congr val) (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm
    (fun k => (norm_sub_rev ..).trans_le (M.norm_le_iff.1 (Symb.norm_inv_sub sys (near k)) a))
    ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).comp (tendsto_add_atTop_nat 1))))
end ArtinSoluble.L.Vec.PolydiscCauchyFormula
