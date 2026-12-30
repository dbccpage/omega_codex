import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open CategoryTheory

section Alg
variable {k : Type} [Field k] {h : ℕ} (Y : CochainComplex (ModuleCat.{0} k) ℤ) (deg : Fin h → ℤ)
  (s : ∀ i, Y.X i →ₗ[k] (Fin h → k)) (t : ∀ i, (Fin h → k) →ₗ[k] Y.X i)

def cmp (X : Y ⟶ Y) : Matrix (Fin h) (Fin h) k :=
  LinearMap.toMatrix' (∑ i ∈ Finset.univ.image deg, s i ∘ₗ (X.f i).hom ∘ₗ t i)

structure Cmp (c : k) : Prop where
  bs : ∀ i, blk deg i ∘ₗ s i = s i
  bt : ∀ i, t i ∘ₗ blk deg i = t i
  sd : ∀ i, s (i + 1) ∘ₗ (Y.d i (i + 1)).hom = 0
  dt : ∀ i, (Y.d i (i + 1)).hom ∘ₗ t i = 0
  st : ∀ i, s i ∘ₗ t i = c • blk deg i
  ts : ∀ i, ∃ (e : k) (a : Y.X i →ₗ[k] Y.X (i - 1)) (b : Y.X (i + 1) →ₗ[k] Y.X i),
    t i ∘ₗ s i = e • LinearMap.id + (Y.d (i - 1) i).hom ∘ₗ a + b ∘ₗ (Y.d i (i + 1)).hom

theorem blk_comp (i j : ℤ) : blk (A := k) deg i ∘ₗ blk deg j = if i = j then blk deg i else 0 := by
  unfold blk
  rw [← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal]
  split_ifs with e
  · subst e; congr 2; funext u; split_ifs <;> simp
  · have z : (Matrix.diagonal fun u => (if deg u = i then (1 : k) else 0) * if deg u = j then 1 else 0) = 0 := by
      ext u v
      simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs <;> simp_all
    rw [z, map_zero]

theorem sum_blk : ∑ i ∈ Finset.univ.image deg, blk (A := k) deg i = LinearMap.id := by
  unfold blk
  rw [← map_sum, ← Matrix.toLin'_one]
  congr 1
  ext u v
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.diagonal_apply]
  split_ifs with e
  · subst e
    rw [Finset.sum_eq_single (deg u)] <;> simp +contextual [eq_comm]
  · simp [e]

omit [Field k] in
theorem sum_comp' {R M N P ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (u : Finset ι) (f : ι → N →ₗ[R] P) (g : M →ₗ[R] N) : (∑ i ∈ u, f i) ∘ₗ g = ∑ i ∈ u, f i ∘ₗ g :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

omit [Field k] in
theorem comp_sum' {R M N P ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (u : Finset ι) (g : N →ₗ[R] P) (f : ι → M →ₗ[R] N) : g ∘ₗ (∑ i ∈ u, f i) = ∑ i ∈ u, g ∘ₗ f i :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply, map_sum]

variable {Y deg s t} {c : k}

theorem Cmp.sd' (m : Cmp Y deg s t c) {i j : ℤ} (e : i + 1 = j) : s j ∘ₗ (Y.d i j).hom = 0 := by
  subst e; exact m.sd i

theorem Cmp.dt' (m : Cmp Y deg s t c) {i j : ℤ} (e : i + 1 = j) : (Y.d i j).hom ∘ₗ t i = 0 := by
  subst e; exact m.dt i

theorem Cmp.sdT (m : Cmp Y deg s t c) (i : ℤ) {M : Type} [AddCommGroup M] [Module k M] (g : M →ₗ[k] Y.X (i - 1)) :
    s i ∘ₗ (Y.d (i - 1) i).hom ∘ₗ g = 0 := by
  rw [← LinearMap.comp_assoc, m.sd' (show i - 1 + 1 = i by ring), LinearMap.zero_comp]

theorem blk_compT (i j : ℤ) {M : Type} [AddCommGroup M] [Module k M] (g : M →ₗ[k] (Fin h → k)) :
    blk (A := k) deg i ∘ₗ blk deg j ∘ₗ g = if i = j then blk deg i ∘ₗ g else 0 := by
  rw [← LinearMap.comp_assoc, blk_comp]; split_ifs <;> simp

theorem Cmp.tsT (m : Cmp Y deg s t c) (i : ℤ) {e : k} {a : Y.X i →ₗ[k] Y.X (i - 1)} {b : Y.X (i + 1) →ₗ[k] Y.X i}
    (hts : t i ∘ₗ s i = e • LinearMap.id + (Y.d (i - 1) i).hom ∘ₗ a + b ∘ₗ (Y.d i (i + 1)).hom) (g : (Fin h → k) →ₗ[k] Y.X i) :
    t i ∘ₗ s i ∘ₗ g = e • g + (Y.d (i - 1) i).hom ∘ₗ a ∘ₗ g + b ∘ₗ (Y.d i (i + 1)).hom ∘ₗ g := by
  rw [← LinearMap.comp_assoc, hts]
  simp only [LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_assoc]

theorem Cmp.exists_smul_block_of_compression (m : Cmp Y deg s t c) (hc : c ≠ 0) (i : ℤ) : ∃ e : k, e • blk (A := k) deg i = c • blk (A := k) deg i ∧
    ∃ (a : Y.X i →ₗ[k] Y.X (i - 1)) (b : Y.X (i + 1) →ₗ[k] Y.X i),
      t i ∘ₗ s i = e • LinearMap.id + (Y.d (i - 1) i).hom ∘ₗ a + b ∘ₗ (Y.d i (i + 1)).hom := by
  obtain ⟨e, a, b, hts⟩ := m.ts i
  refine ⟨e, ?_, a, b, hts⟩
  have k1 : s i ∘ₗ t i ∘ₗ s i ∘ₗ t i = (e * c) • blk deg i := by
    rw [m.tsT i hts (t i)]
    simp only [LinearMap.comp_add, LinearMap.comp_smul, m.sdT, m.dt i, LinearMap.comp_zero, add_zero, m.st, smul_smul]
  have k2 : s i ∘ₗ t i ∘ₗ s i ∘ₗ t i = (c * c) • blk deg i := by
    rw [show s i ∘ₗ t i ∘ₗ s i ∘ₗ t i = (s i ∘ₗ t i) ∘ₗ (s i ∘ₗ t i) by simp only [LinearMap.comp_assoc], m.st,
      LinearMap.smul_comp, LinearMap.comp_smul, blk_comp, if_pos rfl, smul_smul]
  have k3 : c • ((e • blk (A := k) deg i) - (c • blk (A := k) deg i)) = 0 := by
    rw [smul_sub, smul_smul, smul_smul, mul_comm c e, ← k1, ← k2, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 k3).resolve_left hc)

theorem Cmp.comp_one (m : Cmp Y deg s t c) (hc : c ≠ 0) (X X' : Y ⟶ Y) (i : ℤ) :
    (s i ∘ₗ (X'.f i).hom ∘ₗ t i) ∘ₗ (s i ∘ₗ (X.f i).hom ∘ₗ t i) = c • (s i ∘ₗ ((X ≫ X').f i).hom ∘ₗ t i) := by
  obtain ⟨e, he, a, b, hts⟩ := m.exists_smul_block_of_compression hc i
  have c1T : ∀ g : (Fin h → k) →ₗ[k] Y.X (i - 1),
      (X'.f i).hom ∘ₗ (Y.d (i - 1) i).hom ∘ₗ g = (Y.d (i - 1) i).hom ∘ₗ (X'.f (i - 1)).hom ∘ₗ g := fun g => by
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, X'.comm]
  have c2T : ∀ g : (Fin h → k) →ₗ[k] Y.X i,
      (Y.d i (i + 1)).hom ∘ₗ (X.f i).hom ∘ₗ g = (X.f (i + 1)).hom ∘ₗ (Y.d i (i + 1)).hom ∘ₗ g := fun g => by
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, X.comm]
  have eQ : ∀ R : (Fin h → k) →ₗ[k] Y.X i, e • (s i ∘ₗ R) = c • (s i ∘ₗ R) := fun R => by
    have q : s i ∘ₗ R = blk deg i ∘ₗ (s i ∘ₗ R) := by rw [← LinearMap.comp_assoc, m.bs i]
    rw [q, ← LinearMap.smul_comp, he, LinearMap.smul_comp]
  simp only [LinearMap.comp_assoc, m.tsT i hts, LinearMap.comp_add, LinearMap.comp_smul, c1T, m.sdT, c2T, m.dt i,
    LinearMap.comp_zero, add_zero, HomologicalComplex.comp_f, ModuleCat.hom_comp]
  rw [eQ]

theorem Cmp.cross (m : Cmp Y deg s t c) {i j : ℤ} (ne : i ≠ j) {M : Type} [AddCommGroup M] [Module k M]
    (g : M →ₗ[k] Y.X j) : t i ∘ₗ s j ∘ₗ g = 0 := by
  rw [← m.bt i, ← m.bs j]
  simp only [LinearMap.comp_assoc, blk_compT, if_neg ne, LinearMap.comp_zero]

theorem Cmp.cmp_comp (m : Cmp Y deg s t c) (hc : c ≠ 0) (X X' : Y ⟶ Y) :
    cmp Y deg s t X' * cmp Y deg s t X = c • cmp Y deg s t (X ≫ X') := by
  unfold cmp
  rw [← LinearMap.toMatrix'_comp, ← LinearMapClass.map_smul]
  congr 1
  rw [sum_comp', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_sum', Finset.sum_eq_single i, m.comp_one hc]
  · intro j _ ne
    simp only [LinearMap.comp_assoc, m.cross (Ne.symm ne), LinearMap.comp_zero]
  · intro h; exact absurd ‹_› h

theorem Cmp.cmp_id (m : Cmp Y deg s t c) : cmp Y deg s t (𝟙 Y) = c • 1 := by
  unfold cmp
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_comp, m.st]
  rw [← Finset.smul_sum, sum_blk, LinearMapClass.map_smul, LinearMap.toMatrix'_id]

theorem cmp_add (X X' : Y ⟶ Y) : cmp Y deg s t (X + X') = cmp Y deg s t X + cmp Y deg s t X' := by
  unfold cmp
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_comp, LinearMap.comp_add]

theorem cmp_zero : cmp Y deg s t 0 = 0 := by
  unfold cmp; simp

theorem cmp_sum {ι : Type} (u : Finset ι) (X : ι → (Y ⟶ Y)) : cmp Y deg s t (∑ j ∈ u, X j) = ∑ j ∈ u, cmp Y deg s t (X j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [cmp_zero]
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cmp_add, ih]

theorem Cmp.cmp_htpy (m : Cmp Y deg s t c) {X X' : Y ⟶ Y} (H : Homotopy X X') : cmp Y deg s t X = cmp Y deg s t X' := by
  unfold cmp
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.comm i, dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_comp, LinearMap.comp_add]
  simp only [LinearMap.comp_assoc, m.dt i, m.sdT, LinearMap.comp_zero, zero_add]

end Alg
end ArtinAllFieldsProofs.StageRingChange
