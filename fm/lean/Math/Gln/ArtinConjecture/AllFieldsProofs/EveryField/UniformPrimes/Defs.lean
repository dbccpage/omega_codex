import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def lvl (J : Ideal R) (N : ℕ) : Ideal R := J ⊔ Ring.jacobson R ^ N

def slB (n : ℕ) (𝔟 I : Ideal R) : Submodule R (Mat n (R ⧸ I)) where
  carrier := {m | (∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)) ∧ m.trace = 0}
  add_mem' := fun ha hb => ⟨fun i k => by simpa using add_mem (ha.1 i k) (hb.1 i k), by simp [Matrix.trace_add, ha.2, hb.2]⟩
  zero_mem' := ⟨fun i k => by simp, by simp⟩
  smul_mem' := fun c m hm => ⟨fun i k => by
      simpa [Algebra.smul_def] using Ideal.mul_mem_left _ (algebraMap R (R ⧸ I) c) (hm.1 i k),
    by simp [Matrix.trace_smul, hm.2]⟩

structure IsAdm {G : Type} [Group G] (I₁ 𝔟 J : Ideal R) (ρ : G → Mat n R) : Prop where
  le : I₁ * 𝔟 ≤ J
  one : MatrixCongruent I₁ (ρ 1) 1
  mul : ∀ g h, MatrixCongruent I₁ (ρ (g * h)) (ρ g * ρ h)

theorem red_mul_eq_zero {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {a : Mat n R} (ha : MIn I₁ a) {m : Mat n (R ⧸ I)}
    (hm : ∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)) : red I a * m = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.zero_apply, red, Matrix.map_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hm j k)
  rw [← e, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hle (Ideal.mul_mem_mul (ha i j) hb)

theorem mul_red_eq_zero {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {a : Mat n R} (ha : MIn I₁ a) {m : Mat n (R ⧸ I)}
    (hm : ∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)) : m * red I a = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.zero_apply, red, Matrix.map_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hm i j)
  rw [← e, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact hle (Ideal.mul_mem_mul (ha j k) hb)

def EntriesInIdealImage₂ (𝔟 : Ideal R) {I : Ideal R} (m : Mat n (R ⧸ I)) : Prop := ∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)

theorem EntriesInIdealImage₂.mul_left {𝔟 I : Ideal R} {m : Mat n (R ⧸ I)} (hm : EntriesInIdealImage₂ 𝔟 m) (a : Mat n (R ⧸ I)) : EntriesInIdealImage₂ 𝔟 (a * m) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hm j k)

theorem EntriesInIdealImage₂.mul_right {𝔟 I : Ideal R} {m : Mat n (R ⧸ I)} (hm : EntriesInIdealImage₂ 𝔟 m) (a : Mat n (R ⧸ I)) : EntriesInIdealImage₂ 𝔟 (m * a) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hm i j)

theorem red_sub (I : Ideal R) (x y : Mat n R) : red I (x - y) = red I x - red I y := by
  ext i k; simp [red]

theorem red_mul (I : Ideal R) (x y : Mat n R) : red I (x * y) = red I x * red I y := by
  simp only [red]; exact (Matrix.map_mul (f := Ideal.Quotient.mk I)).trans rfl

theorem red_one (I : Ideal R) : red I (1 : Mat n R) = 1 := by
  simp only [red]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem MCong.red_mul {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {x y : Mat n R} (h : MatrixCongruent I₁ x y) {m : Mat n (R ⧸ I)}
    (hm : EntriesInIdealImage₂ 𝔟 m) : red I x * m = red I y * m := by
  have : red I (x - y) * m = 0 := red_mul_eq_zero hle (fun i k => by simpa using h i k) hm
  rwa [red_sub, sub_mul, sub_eq_zero] at this

theorem MCong.mul_red {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {x y : Mat n R} (h : MatrixCongruent I₁ x y) {m : Mat n (R ⧸ I)}
    (hm : EntriesInIdealImage₂ 𝔟 m) : m * red I x = m * red I y := by
  have : m * red I (x - y) = 0 := mul_red_eq_zero hle (fun i k => by simpa using h i k) hm
  rwa [red_sub, mul_sub, sub_eq_zero] at this

def twoSidedMulLinearMap₂ (I : Ideal R) (a b : Mat n (R ⧸ I)) : Mat n (R ⧸ I) →ₗ[R] Mat n (R ⧸ I) where
  toFun m := a * m * b
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c m := by simp

section
variable {G : Type} [Group G] {I₁ 𝔟 J : Ideal R} {ρ : G → Mat n R}

theorem IsAdm.le_lvl (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) : I₁ * 𝔟 ≤ lvl J N := h.le.trans le_sup_left

theorem IsAdm.inv_mul (h : IsAdm I₁ 𝔟 J ρ) (g : G) : MatrixCongruent I₁ (ρ g⁻¹ * ρ g) 1 := fun i k => by
  have := sub_mem (h.one i k) (by simpa [inv_mul_cancel] using h.mul g⁻¹ g i k)
  simpa using this

theorem IsAdm.maps (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) {m : Mat n (R ⧸ lvl J N)} (hm : m ∈ slB n 𝔟 (lvl J N)) :
    twoSidedMulLinearMap₂ (lvl J N) (red _ (ρ g)) (red _ (ρ g⁻¹)) m ∈ slB n 𝔟 (lvl J N) := by
  have hb : EntriesInIdealImage₂ 𝔟 m := hm.1
  refine ⟨(hb.mul_left _).mul_right _, ?_⟩
  show (red _ (ρ g) * m * red _ (ρ g⁻¹)).trace = 0
  rw [Matrix.trace_mul_cycle, ← red_mul, MCong.red_mul (h.le_lvl N) (h.inv_mul g) hb, red_one, one_mul]
  exact hm.2

def adL (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) : slB n 𝔟 (lvl J N) →ₗ[R] slB n 𝔟 (lvl J N) :=
  LinearMap.restrict (twoSidedMulLinearMap₂ (lvl J N) (red _ (ρ g)) (red _ (ρ g⁻¹))) fun _ hm => h.maps N g hm

theorem adjointLinear_val₂ (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) (m : slB n 𝔟 (lvl J N)) :
    ((adL h N g m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) =
      red _ (ρ g) * (m : Mat n (R ⧸ lvl J N)) * red _ (ρ g⁻¹) := rfl

theorem adjointLinear_one₂ (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) : adL h N 1 = 1 := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  have hm : EntriesInIdealImage₂ 𝔟 (m : Mat n (R ⧸ lvl J N)) := m.2.1
  rw [adjointLinear_val₂, inv_one, MCong.red_mul (h.le_lvl N) h.one hm, red_one, one_mul,
    MCong.mul_red (h.le_lvl N) h.one hm, red_one, mul_one]
  rfl

theorem adjointLinear_mul₂ (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g g' : G) : adL h N (g * g') = adL h N g * adL h N g' := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  have hm : EntriesInIdealImage₂ 𝔟 (m : Mat n (R ⧸ lvl J N)) := m.2.1
  rw [Module.End.mul_apply, adjointLinear_val₂, adjointLinear_val₂, adjointLinear_val₂, MCong.red_mul (h.le_lvl N) (h.mul g g') hm, red_mul, mul_inv_rev,
    MCong.mul_red (h.le_lvl N) (h.mul g'⁻¹ g⁻¹) (hm.mul_left _), red_mul]
  simp only [mul_assoc]

def adB (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) : Representation R G (slB n 𝔟 (lvl J N)) where
  toFun := adL h N
  map_one' := adjointLinear_one₂ h N
  map_mul' := adjointLinear_mul₂ h N

theorem adjointAction_apply₂ (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) (m : slB n 𝔟 (lvl J N)) :
    ((adB h N g m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) =
      red _ (ρ g) * (m : Mat n (R ⧸ lvl J N)) * red _ (ρ g⁻¹) := rfl
end

def Mult (𝔟 I : Ideal R) (x : Mat n R) (m : Mat n (R ⧸ I)) : Prop :=
  ∃ l ∈ 𝔟, ∃ s : R ⧸ I, m = red I (l • x) + s • (1 : Mat n (R ⧸ I))

def Good {G : Type} (𝔟 J : Ideal R) (N a : ℕ) (ρ : G → Mat n R) (y : G → (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))) (g : G) : Prop :=
  ∀ m : slB n 𝔟 (lvl J N), Mult 𝔟 (lvl J N) (ρ g) (m : Mat n (R ⧸ lvl J N)) → y g m = 0

end ArtinAllFieldsProofs.UniformLevel
