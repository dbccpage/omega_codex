import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.ChowMembership
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.AnalyticZeros
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation

open Complex Matrix MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
section
variable {σ : Type} {K : IntermediateField ℚ ℂ}

def PolynomialsWithCoeffsIn (σ : Type) (O : Subring ℂ) : Subring (MP σ ℂ) where
  carrier := {P | ∀ d, P.coeff d ∈ O}
  mul_mem' a b d := by classical rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (a _) (b _)
  one_mem' d := by classical rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  add_mem' a b d := by simpa using add_mem (a d) (b d)
  zero_mem' d := zero_mem _
  neg_mem' a d := by simpa using a d
theorem C_mem_polysWithCoeffIn {O : Subring ℂ} {c} (h : c ∈ O) : C c ∈ PolynomialsWithCoeffsIn σ O := fun d => by classical rw [coeff_C]; split_ifs; exacts [h, zero_mem _]
theorem X_mem_polysWithCoeffIn {O : Subring ℂ} (i : σ) : X i ∈ PolynomialsWithCoeffsIn σ O := fun d => by classical rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]
abbrev PolynomialsWithCoeffsInField (σ : Type) (K : IntermediateField ℚ ℂ) := PolynomialsWithCoeffsIn σ K.toSubfield.toSubring

def cut (φ : ℂ →ₗ[K] ℂ) (F : MP σ ℂ) : MP σ ℂ := ∑ d ∈ F.support, monomial d (φ (F.coeff d))
variable {φ : ℂ →ₗ[K] ℂ} {F G P : MP σ ℂ}
theorem coeff_cut (d) : (cut φ F).coeff d = φ (F.coeff d) := by
  classical
  rw [cut, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem cut_hom {e} (h : F.IsHomogeneous e) : (cut φ F).IsHomogeneous e := fun d hd => h fun k => hd (by rw [coeff_cut, k, map_zero])
theorem cut_add : cut φ (F + G) = cut φ F + cut φ G := by ext d; simp [coeff_cut]
theorem cut_sub : cut φ (F - G) = cut φ F - cut φ G := by ext d; simp [coeff_cut]
theorem cut_zero : cut φ (0 : MP σ ℂ) = 0 := by ext d; simp [coeff_cut]
theorem cut_sum {τ : Type} (s : Finset τ) (f : τ → MP σ ℂ) : cut φ (∑ t ∈ s, f t) = ∑ t ∈ s, cut φ (f t) := by
  ext d; simp [coeff_cut, coeff_sum]
theorem cut_mul (h : P ∈ PolynomialsWithCoeffsInField σ K) : cut φ (G * P) = cut φ G * P := by
  classical
  ext d
  simp only [coeff_cut, coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, mul_comm (φ _)]; exact φ.map_smul (⟨_, h x.2⟩ : K) _
theorem cut_C (c) : cut φ (C c : MP σ ℂ) = C (φ c) := by
  classical
  ext d; simp [coeff_cut, apply_ite φ]
theorem cut_K (h0 : φ 1 = 0) (h : P ∈ PolynomialsWithCoeffsInField σ K) : cut φ P = 0 := by rw [← one_mul P, cut_mul h, ← C_1, cut_C, h0, C_0, zero_mul]
theorem exists_cut (K : IntermediateField ℚ ℂ) : ∃ φ : ℂ →ₗ[K] ℂ, φ 1 = 0 ∧ ∀ c, c - φ c ∈ K := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  exact ⟨LinearMap.id - Algebra.linearMap K ℂ ∘ₗ l, by simp [this], fun c => by simp⟩
theorem sub_cut (h : ∀ c, c - φ c ∈ K) : G - cut φ G ∈ PolynomialsWithCoeffsInField σ K := fun d => by simpa [coeff_cut] using h _
end

section
variable {m : ℕ} {f h : (Fin m → ℂ) → ℂ}
theorem eq_zero_of_entire_mul_eq_zero (df : Differentiable ℂ f) (dh : Differentiable ℂ h) (n : f ≠ 0) (e : ∀ v, f v * h v = 0) (v) : h v = 0 :=
  K.cancel isOpen_univ isPreconnected_univ (AH.analyticOnNhd_of_differentiableAt_isOpen isOpen_univ fun z _ => df z) (AH.analyticOnNhd_of_differentiableAt_isOpen isOpen_univ fun z _ => dh z)
    ((Function.ne_iff.1 n).imp fun _ a => ⟨trivial, a⟩) (fun v _ => e v) v trivial
theorem quot {β : Type} {G D : β → (Fin m → ℂ) → ℂ} (dG : ∀ b, Differentiable ℂ (G b)) (dD : ∀ b, Differentiable ℂ (D b))
    (e : ∀ b b' v, G b v * D b' v = G b' v * D b v) (n : ∀ v, ∃ b, D b v ≠ 0) : ∃ s, Differentiable ℂ s ∧ ∀ b v, G b v = s v * D b v := by
  choose o ho using n
  have a : ∀ b v, G b v = G (o v) v / D (o v) v * D b v := fun b v => by rw [div_mul_eq_mul_div, eq_div_iff (ho v), e]
  refine ⟨_, fun v => ((dG (o v) v).mul ((dD (o v) v).inv (ho v))).congr_of_eventuallyEq ?_, a⟩
  filter_upwards [(dD (o v)).continuous.continuousAt.eventually_ne (ho v)] with w hw
  rw [Pi.mul_apply, Pi.inv_apply, eq_mul_inv_iff_mul_eq₀ hw, ← a]
theorem liouville_const_of_periodic {r : ℕ} {P : Matrix (Fin m) (Fin r) ℂ} (on : ∀ v, ∃ x, P *ᵥ rc x = v) (df : Differentiable ℂ f)
    (p : ∀ l v, f (v + P *ᵥ zc (4 • l)) = f v) (v w) : f v = f w := by
  have c : Continuous fun x : Fin r → ℝ => f (P *ᵥ rc x) := df.continuous.comp (by unfold rc; fun_prop)
  refine df.apply_eq_apply_of_bounded (((isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => 4)).image c).isBounded.subset ?_) v w
  rintro _ ⟨v, rfl⟩
  obtain ⟨x, rfl⟩ := on v
  refine ⟨fun i => x i - 4 * ⌊x i / 4⌋, ⟨fun i => ?_, fun i => ?_⟩, (p (fun i => ⌊x i / 4⌋) _).symm.trans ?_⟩
  · have := Int.floor_le (x i / 4); simp only [Pi.zero_apply]; linarith
  · have := Int.lt_floor_add_one (x i / 4); simp only; linarith
  · rw [← mulVec_add]; congr 2; funext i; simp [rc, zc]
end

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ}
structure FibreProperties (Φ : Raw K₀ n g) (z : Fin n → ℂ) (K : IntermediateField ℚ ℂ) : Prop where
  th : ∀ i, Φ.θ i z ∈ Th Φ z 1
  ne : ∀ i, Φ.θ i z ≠ 0
  nz : ∀ v, ∃ i, Φ.θ i z v ≠ 0
  onto : ∀ v, ∃ x, Φ.P z *ᵥ rc x = v
  unit : IsUnit (Φ.per z).det
  wr : ∀ k i j, ∃ c : Φ.ι × Φ.ι → K, ∀ v, pd k (Φ.θ i z) v * Φ.θ j z v - Φ.θ i z v * pd k (Φ.θ j z) v = ∑ p, c p * (Φ.θ p.1 z v * Φ.θ p.2 z v)
  span : ∀ r, Th Φ z (2 ^ r) = frm Φ z '' {F | F.IsHomogeneous (2 ^ r)}
  rel : ∀ r F, F.IsHomogeneous (2 ^ r) → frm Φ z F = 0 → F ∈ Submodule.span ℂ {F' | F' ∈ PolynomialsWithCoeffsInField Φ.ι K ∧ frm Φ z F' = 0}
  chow : ∀ x ∈ Zs {F | (∃ e, F.IsHomogeneous e) ∧ frm Φ z F = 0}, ∃ v, ∃ a : ℂ, ∀ i, x i = a * Φ.θ i z v

theorem fb_of (hS : Stk) (hH : HeatRow) (hP : SpanRow) (hR : RelRow) (hC : ChowRow) {Φ : Raw K₀ n g} {Z c l} [Fact l.Prime] (S : Std Φ Z c) (F : Φ.Fam l)
    {z} (hz : z ∈ Φ.T) {K} (hK : Φ.fld z ≤ K) : FibreProperties Φ z K := by
  obtain ⟨Θ, -, -, e1, -, e2⟩ := F.klein z hz
  refine ⟨(hH _ _ _ Φ Z c l S F).1 z hz, fun i h => ?_, fun v => by simpa [e2] using Θ.nz v, e1 ▸ Θ.onto, ?_, fun k i j => ?_,
    hP _ _ _ Φ Z c l S F z hz, fun r G a b => Submodule.span_mono ?_ (hR _ _ _ Φ Z c l S F z hz r G a b), hC _ _ _ Φ Z c l S F z hz⟩
  · obtain ⟨β, hβ⟩ := S.th
    obtain ⟨ν, n0, hν⟩ := hβ z hz
    refine theta_ne_zero_of_siegel (hS.facts g).toFacts (S.sieg z hz).1 (funext fun x => ?_)
    simpa [Raw.Ψ, h, n0, X0, tr, exp_two_pi_I_ne_zero] using hν i (x - ch (β i))
  · have := (isUnit_iff_isUnit_det _).1 ((preRow _ _ _ Φ Z c l S F).1.dom.2.2 z hz).2.isUnit
    rw [det_smul] at this
    exact isUnit_of_mul_isUnit_right this
  · obtain ⟨c, hc⟩ := F.wr k i j
    exact ⟨fun p => ⟨_, hK (LevelRing.Z.reg_fld Φ z (c p).2)⟩, hc z hz⟩
  · rintro _ ⟨H, rfl, a, b⟩
    exact ⟨fun d => hK (LevelRing.Z.reg_fld Φ z (a d)), (b z hz).2⟩

variable {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ} (h : FibreProperties Φ z K) {φ : ℂ →ₗ[K] ℂ} {F : MP Φ.ι ℂ}
include h
theorem FibreProperties.df (F) : Differentiable ℂ (frm Φ z F) := by
  unfold frm
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simpa using a.fun_add b
  | mul_X p i a => simpa using a.fun_mul (h.th i).1
theorem FibreProperties.mul_ne {G} (a : frm Φ z F ≠ 0) (b : frm Φ z G ≠ 0) : frm Φ z (F * G) ≠ 0 := fun e =>
  b (funext (eq_zero_of_entire_mul_eq_zero (h.df F) (h.df G) a fun v => by simpa [frm] using congrFun e v))
theorem FibreProperties.X_ne (i) : frm Φ z (X i) ≠ 0 := fun e => h.ne i (funext fun v => by simpa [frm] using congrFun e v)
theorem FibreProperties.pow_ne (i k) : frm Φ z (X i ^ k) ≠ 0 := fun e => h.ne i (funext fun v => eq_zero_of_pow_eq_zero (n := k) (by simpa only [frm, map_pow, eval_X, Pi.zero_apply] using congrFun e v))

theorem FibreProperties.cut_van {e} (a : F.IsHomogeneous e) (b : frm Φ z F = 0) (v) : frm Φ z (cut φ F) v = 0 := by
  have t : ∀ G ∈ Submodule.span ℂ {F' | F' ∈ PolynomialsWithCoeffsInField Φ.ι K ∧ frm Φ z F' = 0}, ∀ c v, frm Φ z (cut φ (C c * G)) v = 0 := fun G hG => by
    induction hG using Submodule.span_induction with
    | mem P p => intro c v; rw [cut_mul p.1, frm, map_mul]; exact mul_eq_zero_of_right _ (congrFun p.2 v)
    | zero => simp [cut_zero, frm]
    | add P Q _ _ p q => intro c v; rw [mul_add, cut_add, frm, map_add]; exact (congrArg₂ _ (p c v) (q c v)).trans (add_zero 0)
    | smul s P _ p => intro c v; rw [smul_eq_C_mul, ← mul_assoc, ← C_mul]; exact p _ v
  have r := h.rel e (F * X Φ.o ^ (2 ^ e - e)) (by simpa [Nat.lt_two_pow_self.le] using a.mul ((isHomogeneous_X ℂ Φ.o).pow (2 ^ e - e)))
    (funext fun v => by rw [frm, map_mul]; exact mul_eq_zero_of_left (congrFun b v) _)
  refine eq_zero_of_entire_mul_eq_zero (h.df _) (h.df _) (h.pow_ne Φ.o (2 ^ e - e)) (fun v => ?_) v
  have := t _ r 1 v
  rwa [C_1, one_mul, cut_mul (pow_mem (X_mem_polysWithCoeffIn _) _), frm, map_mul, mul_comm] at this

theorem FibreProperties.unit_ideal {β : Type} [Fintype β] {e} {H : β → MP Φ.ι ℂ} (a : ∀ b, (H b).IsHomogeneous e) (k : ∀ b, H b ∈ PolynomialsWithCoeffsInField Φ.ι K)
    (n0 : ∀ v, ∃ b, frm Φ z (H b) v ≠ 0) (j) : ∃ c : β → MP Φ.ι ℂ, (∀ b, c b ∈ PolynomialsWithCoeffsInField Φ.ι K) ∧ ∀ v, Φ.θ j z v ≠ 0 →
      eval ((Φ.θ j z v)⁻¹ • fun i => Φ.θ i z v) (∑ b, c b * H b) = 1 := by
  obtain ⟨φ, h0, h1⟩ := exists_cut K
  let S : Set (MP Φ.ι ℂ) := {F | (∃ e, F.IsHomogeneous e) ∧ frm Φ z F = 0}
  have t : ∀ r ∈ Ideal.span S, ∀ (s : ℂ) v p, eval (s • fun i => Φ.θ i z v) (p * r - cut φ (p * r)) = 0 := fun r hr s v => by
    induction hr using Submodule.span_induction with
    | mem P p =>
      obtain ⟨⟨e, he⟩, p⟩ := p
      intro q
      induction q using MvPolynomial.induction_on' with
      | monomial d c =>
        have m := (isHomogeneous_monomial c (rfl : d.degree = _)).mul he
        have m0 : frm Φ z (monomial d c * P) = 0 := funext fun v => by rw [frm, map_mul]; exact mul_eq_zero_of_right _ (congrFun p v)
        rw [D.eval_smul (m.sub (cut_hom m)), map_sub]
        exact mul_eq_zero_of_right _ (sub_eq_zero.2 ((congrFun m0 v).trans (h.cut_van m m0 v).symm))
      | add p q x y => rw [add_mul, cut_add, add_sub_add_comm, map_add, x, y, add_zero]
    | zero => simp [cut_zero]
    | add P Q _ _ p q => intro c; rw [mul_add, cut_add, add_sub_add_comm, map_add, p, q, add_zero]
    | smul s P _ p => intro c; rw [smul_eq_mul, ← mul_assoc]; exact p _
  obtain ⟨N, hN⟩ : X j ∈ (Ideal.span S ⊔ Ideal.span (Set.range H)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    by_contra x0
    obtain ⟨v, s, hv⟩ := h.chow x ⟨fun e => x0 (by simp [e]), fun f hf => hx f (Ideal.mem_sup_left (Ideal.subset_span hf))⟩
    obtain ⟨b, hb⟩ := n0 v
    have := hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨b, rfl⟩))
    rw [show x = s • fun i => Φ.θ i z v from funext hv, aeval_eq_eval, D.eval_smul (a b)] at this
    exact x0 (by simp [hv, eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right hb)])
  obtain ⟨r, hr, w, hw, e⟩ := Submodule.mem_sup.1 hN
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hw
  refine ⟨fun b => c b - cut φ (c b), fun b => sub_cut h1, fun v hv => ?_⟩
  have := t r hr (Φ.θ j z v)⁻¹ v 1
  rw [one_mul, eq_sub_of_add_eq e, cut_sub, cut_K h0 (pow_mem (X_mem_polysWithCoeffIn _) _), cut_sum] at this
  simp only [cut_mul (k _), map_sub, map_pow, eval_X, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv, one_pow, map_zero] at this
  simp only [sub_mul, Finset.sum_sub_distrib, map_sub]
  linear_combination -this

end MumfordTateTateForms.LG.LevelRing.B
