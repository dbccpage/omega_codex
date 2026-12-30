import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyOfPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

section Kill
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem kill_C₂ (S : Fin (m + 1) → Prop) (c : CC) :
    kill S (MvPowerSeries.C c : PS m CC) = MvPowerSeries.C c := by
  classical
  ext I
  rw [kill_coeff]
  split_ifs with h
  · rfl
  · rw [MvPowerSeries.coeff_C, if_neg]
    rintro rfl
    exact h (by simp)

theorem kill_kill (S : Fin (m + 1) → Prop) (f : PS m CC) : kill S (kill S f) = kill S f := by
  classical
  ext I
  rw [kill_coeff, kill_coeff]
  split_ifs <;> rfl

theorem kill_congr₂ {S S' : Fin (m + 1) → Prop} (h : ∀ j, S j ↔ S' j) (f : PS m CC) :
    kill S f = kill S' f := by
  have : S = S' := funext fun j => propext (h j)
  subst this
  rfl

theorem norm_coeff_kill_mul_prod_congr (S : Fin (m + 1) → Prop) {ρ ρ' : Fin (m + 1) → ℝ} (h : ∀ j, ¬ S j → ρ j = ρ' j)
    (f : PS m CC) (t : Fin (m + 1) →₀ ℕ) :
    ‖MvPowerSeries.coeff t (kill S f)‖ * t.prod (ρ · ^ ·) =
      ‖MvPowerSeries.coeff t (kill S f)‖ * t.prod (ρ' · ^ ·) := by
  classical
  rw [kill_coeff]
  split_ifs with ht
  · congr 1
    simp only [Finsupp.prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    by_cases hs : S j
    · exact absurd (ht j hs) (Finsupp.mem_support_iff.1 hj)
    · rw [h j hs]
  · simp

theorem polyradiusGaussNorm_kill_congr (S : Fin (m + 1) → Prop) {ρ ρ' : Fin (m + 1) → ℝ} (h : ∀ j, ¬ S j → ρ j = ρ' j)
    (f : PS m CC) : polyradiusGaussNorm ρ (kill S f) = polyradiusGaussNorm ρ' (kill S f) := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  exact congrArg _ (funext fun t => norm_coeff_kill_mul_prod_congr S h f t)

theorem Cv_congr_radius (S : Fin (m + 1) → Prop) {ρ ρ' : Fin (m + 1) → ℝ} (h : ∀ j, ¬ S j → ρ j = ρ' j)
    (f : PS m CC) : Cv S ρ f ↔ Cv S ρ' f := by
  unfold Cv MvPowerSeries.IsRestricted
  rw [show (fun t : Fin (m + 1) →₀ ℕ => ‖MvPowerSeries.coeff t (kill S f)‖ * t.prod (ρ · ^ ·)) =
    fun t => ‖MvPowerSeries.coeff t (kill S f)‖ * t.prod (ρ' · ^ ·) from funext fun t => norm_coeff_kill_mul_prod_congr S h f t]

theorem Cv_congr_pred {S S' : Fin (m + 1) → Prop} (h : ∀ j, S j ↔ S' j) (ρ : Fin (m + 1) → ℝ) (f : PS m CC) :
    Cv S ρ f ↔ Cv S' ρ f := by
  unfold Cv
  rw [kill_congr₂ h]

theorem isRestricted_coe_mvPolynomial (ρ : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin (m + 1)) CC) :
    MvPowerSeries.IsRestricted ρ (P : PS m CC) := by
  unfold MvPowerSeries.IsRestricted
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(P.support.finite_toSet).compl_mem_cofinite] with t ht
  simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp ht]

theorem Cv_of_isRestricted (S : Fin (m + 1) → Prop) {ρ : Fin (m + 1) → ℝ} {f : PS m CC}
    (hf : MvPowerSeries.IsRestricted ρ f) : Cv S ρ f := by
  unfold Cv MvPowerSeries.IsRestricted at *
  have h2 := hf.norm
  rw [norm_zero] at h2
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun t => ?_) h2
  classical
  rw [kill_coeff]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_mul]
    exact norm_nonneg _
end Kill

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

def faceConvergentSubring (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) : Subring (PS m CC) :=
  (MvPowerSeries.IsRestricted.subring ρ).comap (kill S)

theorem mem_cvS_iff {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f : PS m CC} :
    f ∈ faceConvergentSubring S ρ ↔ Cv S ρ f := Iff.rfl

theorem Cv_C₂ (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (c : CC) : Cv S ρ (MvPowerSeries.C c : PS m CC) := by
  unfold Cv
  rw [kill_C₂]
  exact MvPowerSeries.isRestricted_C ρ c

theorem Cv_coe_mvPolynomial (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin (m + 1)) CC) :
    Cv S ρ (P : PS m CC) := Cv_of_isRestricted S (isRestricted_coe_mvPolynomial ρ P)

theorem Cv_add₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f g : PS m CC} (hf : Cv S ρ f) (hg : Cv S ρ g) :
    Cv S ρ (f + g) := (faceConvergentSubring S ρ).add_mem hf hg
theorem Cv_mul₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f g : PS m CC} (hf : Cv S ρ f) (hg : Cv S ρ g) :
    Cv S ρ (f * g) := (faceConvergentSubring S ρ).mul_mem hf hg
theorem Cv_sub₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f g : PS m CC} (hf : Cv S ρ f) (hg : Cv S ρ g) :
    Cv S ρ (f - g) := (faceConvergentSubring S ρ).sub_mem hf hg
theorem Cv_neg₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f : PS m CC} (hf : Cv S ρ f) :
    Cv S ρ (-f) := (faceConvergentSubring S ρ).neg_mem hf
theorem Cv_pow₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f : PS m CC} (hf : Cv S ρ f) (n : ℕ) :
    Cv S ρ (f ^ n) := (faceConvergentSubring S ρ).pow_mem hf n
theorem Cv_sum₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {ι : Type} (s : Finset ι) (f : ι → PS m CC)
    (hf : ∀ i ∈ s, Cv S ρ (f i)) : Cv S ρ (∑ i ∈ s, f i) := (faceConvergentSubring S ρ).sum_mem hf
theorem Cv_prod₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {ι : Type} (s : Finset ι) (f : ι → PS m CC)
    (hf : ∀ i ∈ s, Cv S ρ (f i)) : Cv S ρ (∏ i ∈ s, f i) := (faceConvergentSubring S ρ).prod_mem hf
theorem Cv_kill₂ {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} {f : PS m CC} (hf : Cv S ρ f) :
    Cv S ρ (kill S f) := by
  unfold Cv at *
  rwa [kill_kill]

namespace FaceGaussPointField
variable {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ] {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ}
  (x : FaceGaussPointField (CC := CC) Ψ S ρ)

theorem Cv_one₂ : Cv S ρ (1 : PS m CC) := by
  have h := Cv_C₂ (m := m) S ρ (1 : CC)
  rwa [map_one] at h

theorem ik_mem_L_of_Cv {f : PS m CC} (hf : Cv S ρ f) : ik f ∈ x.L :=
  (x.mem _).2 ⟨f, 1, hf, Cv_one₂, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩

theorem gaussPoint_ev_one : x.ev 1 = 1 := by
  have h := x.ev_C 1
  simp only [map_one] at h
  exact h

theorem gaussPoint_ev_zero : x.ev 0 = 0 := by
  have h := x.ev_C 0
  simp only [map_zero] at h
  exact h

theorem gaussPoint_ev_ik_C (c : CC) : x.ev (ik (MvPowerSeries.C c)) = algebraMap CC Ψ c := x.ev_C c

def gaussPointEvalHom : x.L →+* Ψ where
  toFun y := x.ev y
  map_one' := x.gaussPoint_ev_one
  map_mul' a b := x.ev_mul a a.2 b b.2
  map_zero' := x.gaussPoint_ev_zero
  map_add' a b := x.ev_add a a.2 b b.2

theorem gaussPoint_hom_apply (y : x.L) : x.gaussPointEvalHom y = x.ev y := rfl

theorem gaussPoint_ev_neg {y : LeafSeriesFractionField m CC} (hy : y ∈ x.L) : x.ev (-y) = -x.ev y :=
  eq_neg_of_add_eq_zero_left (by rw [← x.ev_add _ (x.L.neg_mem hy) _ hy, neg_add_cancel, x.gaussPoint_ev_zero])

theorem gaussPoint_ev_sub {y z : LeafSeriesFractionField m CC} (hy : y ∈ x.L) (hz : z ∈ x.L) : x.ev (y - z) = x.ev y - x.ev z := by
  rw [sub_eq_add_neg, x.ev_add _ hy _ (x.L.neg_mem hz), x.gaussPoint_ev_neg hz, ← sub_eq_add_neg]

theorem gaussPoint_ev_sum {ι : Type} (s : Finset ι) (g : ι → LeafSeriesFractionField m CC) (h : ∀ i ∈ s, g i ∈ x.L) :
    x.ev (∑ i ∈ s, g i) = ∑ i ∈ s, x.ev (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using x.gaussPoint_ev_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      x.ev_add _ (h a (by simp)) _ (x.L.sum_mem fun i hi => h i (by simp [hi])),
      ih fun i hi => h i (by simp [hi])]

theorem gaussPoint_ev_prod {ι : Type} (s : Finset ι) (g : ι → LeafSeriesFractionField m CC) (h : ∀ i ∈ s, g i ∈ x.L) :
    x.ev (∏ i ∈ s, g i) = ∏ i ∈ s, x.ev (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using x.gaussPoint_ev_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      x.ev_mul _ (h a (by simp)) _ (x.L.prod_mem fun i hi => h i (by simp [hi])),
      ih fun i hi => h i (by simp [hi])]

theorem gaussPoint_ev_pow {y : LeafSeriesFractionField m CC} (hy : y ∈ x.L) (n : ℕ) : x.ev (y ^ n) = x.ev y ^ n := by
  induction n with
  | zero => simpa using x.gaussPoint_ev_one
  | succ n ih => rw [pow_succ, x.ev_mul _ (x.L.pow_mem hy n) _ hy, ih, pow_succ]

theorem gaussPoint_ev_ik_eq_zero_iff {f : PS m CC} (hf : Cv S ρ f) : x.ev (ik f) = 0 ↔ kill S f = 0 := by
  rw [← norm_eq_zero, x.ev_norm f hf]
  exact polyradiusGaussNorm_eq_zero_iff x.pos hf

theorem gaussPoint_ev_ik_kill {f : PS m CC} (hf : Cv S ρ f) : x.ev (ik (kill S f)) = x.ev (ik f) := by
  have hk := Cv_kill₂ hf
  have h0 : Cv S ρ (f - kill S f) := by
    unfold Cv
    rw [map_sub (kill S) f (kill S f), kill_kill, sub_self]
    exact MvPowerSeries.isRestricted_zero ρ
  have h := x.ev_norm _ h0
  have h3 : polyradiusGaussNorm ρ (0 : PS m CC) = 0 := by simp [polyradiusGaussNorm]
  rw [map_sub (kill S) f (kill S f), kill_kill, sub_self, h3, map_sub ik f (kill S f),
    x.gaussPoint_ev_sub (x.ik_mem_L_of_Cv hf) (x.ik_mem_L_of_Cv hk), norm_eq_zero, sub_eq_zero] at h
  exact h.symm

theorem mem_L_of_mul_ik_eq {y : LeafSeriesFractionField m CC} {f g : PS m CC} (hf : Cv S ρ f) (hg : Cv S ρ g) (hg0 : kill S g ≠ 0)
    (h : y * ik g = ik f) : y ∈ x.L := (x.mem y).2 ⟨f, g, hf, hg, hg0, h⟩

theorem gaussPoint_ev_eq_div {y : LeafSeriesFractionField m CC} {f g : PS m CC} (hf : Cv S ρ f) (hg : Cv S ρ g) (hg0 : kill S g ≠ 0)
    (h : y * ik g = ik f) : x.ev y = x.ev (ik f) / x.ev (ik g) := by
  have hne : x.ev (ik g) ≠ 0 := fun h0 => hg0 ((x.gaussPoint_ev_ik_eq_zero_iff hg).1 h0)
  rw [eq_div_iff hne, ← x.ev_mul _ (x.mem_L_of_mul_ik_eq hf hg hg0 h) _ (x.ik_mem_L_of_Cv hg), h]

theorem inv_mem_L_of_ev_ne_zero {y : LeafSeriesFractionField m CC} (hy : y ∈ x.L) (h0 : x.ev y ≠ 0) : y⁻¹ ∈ x.L := by
  obtain ⟨f, g, hf, hg, hg0, h⟩ := (x.mem y).1 hy
  have hfe : x.ev (ik f) ≠ 0 := by
    intro he
    apply h0
    rw [x.gaussPoint_ev_eq_div hf hg hg0 h, he, zero_div]
  have hf0 : kill S f ≠ 0 := fun hk => hfe ((x.gaussPoint_ev_ik_eq_zero_iff hf).2 hk)
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hfe
    rw [zero_mul] at h
    rw [← h, x.gaussPoint_ev_zero]
  refine (x.mem _).2 ⟨g, f, hg, hf, hf0, ?_⟩
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hy0, one_mul]

theorem gaussPoint_ev_inv {y : LeafSeriesFractionField m CC} (hy : y ∈ x.L) (h0 : x.ev y ≠ 0) : x.ev y⁻¹ = (x.ev y)⁻¹ := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact h0 x.gaussPoint_ev_zero
  have h := x.ev_mul _ (x.inv_mem_L_of_ev_ne_zero hy h0) _ hy
  rw [inv_mul_cancel₀ hy0, x.gaussPoint_ev_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem gaussPoint_map_ev_matrix_mul {ι ι' ι'' : Type} [Fintype ι'] (M : Matrix ι ι' (LeafSeriesFractionField m CC)) (N : Matrix ι' ι'' (LeafSeriesFractionField m CC))
    (hM : ∀ i j, M i j ∈ x.L) (hN : ∀ i j, N i j ∈ x.L) : (M * N).map x.ev = M.map x.ev * N.map x.ev := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [x.gaussPoint_ev_sum _ _ fun k _ => x.L.mul_mem (hM i k) (hN k j)]
  exact Finset.sum_congr rfl fun k _ => x.ev_mul _ (hM i k) _ (hN k j)

theorem gaussPoint_ev_mulVec {ι ι' : Type} [Fintype ι'] (M : Matrix ι ι' (LeafSeriesFractionField m CC)) (v : ι' → LeafSeriesFractionField m CC)
    (hM : ∀ i j, M i j ∈ x.L) (hv : ∀ j, v j ∈ x.L) :
    (fun i => x.ev (M.mulVec v i)) = (M.map x.ev).mulVec fun j => x.ev (v j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [x.gaussPoint_ev_sum _ _ fun k _ => x.L.mul_mem (hM i k) (hv k)]
  exact Finset.sum_congr rfl fun k _ => x.ev_mul _ (hM i k) _ (hv k)

theorem matrix_mul_apply_mem_L {ι ι' ι'' : Type} [Fintype ι'] (M : Matrix ι ι' (LeafSeriesFractionField m CC)) (N : Matrix ι' ι'' (LeafSeriesFractionField m CC))
    (hM : ∀ i j, M i j ∈ x.L) (hN : ∀ i j, N i j ∈ x.L) (i : ι) (j : ι'') : (M * N) i j ∈ x.L :=
  x.L.sum_mem fun k _ => x.L.mul_mem (hM i k) (hN k j)

end FaceGaussPointField

end
end AbsoluteGrothendieck.DifferentialModuleFamily
