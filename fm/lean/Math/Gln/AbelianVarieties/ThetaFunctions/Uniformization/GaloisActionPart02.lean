import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Part01
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Part02
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Products

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev EightfoldIndex (n : Type) : Type := Σ _ : Fin 8, n

def IsInDualLattice (L : AddSubgroup (RationalVectorPair n)) (a : RationalVectorPair n) : Prop := ∀ b ∈ L, ∃ z : ℤ, sy a b = z

structure ZarhinCoordinates (L : AddSubgroup (RationalVectorPair n)) (T : RationalVectorPair (EightfoldIndex n) ≃ₗ[ℚ] RationalVectorPair (EightfoldIndex n)) (l : ℕ) : Prop where
  sp : ∀ a b, sy (T a) (T b) = sy a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, prj i (T a) ∈ L) → a ∈ IntegralVectors₂ _
  up : ∀ a ∈ IntegralVectors₂ _, ∀ i, l • prj i (T a) ∈ L
  keep : ∀ y : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n, (∀ a ∈ L, y a ∈ L) → (∀ a, IsInDualLattice L a → IsInDualLattice L (y a)) →
    ∀ a ∈ IntegralVectors₂ _, T.symm (sigmaSumMap (fun _ : Fin 8 => y) (T a)) ∈ IntegralVectors₂ _

def shZ : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def shD (L : AddSubgroup (RationalVectorPair n)) : AddSubgroup (RationalVectorPair n) where
  carrier := {a | ∀ b ∈ L, ratSymplecticForm n a b ∈ shZ}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def shJ (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → RationalVectorPair n) →ₗ[ℚ] Fin 4 → RationalVectorPair n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def shB : (Fin 4 → RationalVectorPair n) →ₗ[ℚ] (Fin 4 → RationalVectorPair n) →ₗ[ℚ] ℚ :=
  ∑ i, (ratSymplecticForm n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (RationalVectorPair n)} {u v : Fin 4 → RationalVectorPair n}

theorem shJ_apply (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → RationalVectorPair n) (i) :
    shJ A u i = ∑ j, A i j • u j := by
  simp [shJ]

theorem shB_apply (u v : Fin 4 → RationalVectorPair n) : shB u v = ∑ i, ratSymplecticForm n (u i) (v i) := by
  simp [shB]

theorem shB_antisymm (u v : Fin 4 → RationalVectorPair n) : shB u v = -shB v u := by
  rw [shB_apply, shB_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => thetaModelForm_antisymm _ _

theorem shB_shJ_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → RationalVectorPair n) :
    shB u (shJ A v) = shB (shJ Aᵀ u) v := by
  simp only [shB_apply, shJ_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem shJ_shJ_of_mul_eq_smul_one {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → RationalVectorPair n) : shJ A (shJ A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [shJ_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem shJ_mem (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : shJ A u i ∈ G :=
  shJ_apply A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem shB_mem_of_dual_left (h : ∀ i, u i ∈ shD G) (h' : ∀ i, v i ∈ G) : shB u v ∈ shZ :=
  shB_apply u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem shB_mem_of_dual_right (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ shD G) : shB u v ∈ shZ :=
  shB_antisymm u v ▸ neg_mem (shB_mem_of_dual_left h' h)

theorem mem_shD_of_shB_mem (h : ∀ v : Fin 4 → RationalVectorPair n, (∀ i, v i ∈ G) → shB u v ∈ shZ) (i) : u i ∈ shD G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [shB_apply, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem nsmul_mem_lattice_of_mem_shD {m : ℕ} (k : ∀ a ∈ IntegralVectors₂ n, m • a ∈ G) {a : RationalVectorPair n} (h : a ∈ shD G) : m • a ∈ IntegralVectors₂ n :=
  mem_lattice_of_sy_integral fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [sy_eq_ratSymplecticForm, map_nsmul]
    exact this

theorem mem_of_mem_shD_shD (h : G ≤ IntegralVectors₂ n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ IntegralVectors₂ n, m • a ∈ G) {x : RationalVectorPair n}
    (q : x ∈ shD (shD G)) : x ∈ G := by
  have c : ∀ y : RationalVectorPair n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := mem_of_sy_integral_on_dual m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact mem_lattice_of_sy_integral fun b p => q b fun a r => exists_int_sy_of_mem_lattice p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [sy_eq_ratSymplecticForm, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [sy_eq_ratSymplecticForm, map_smul]
      exact this
  exact c x ▸ this

theorem sh_key (h : G ≤ IntegralVectors₂ n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ IntegralVectors₂ n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → RationalVectorPair n) :
    ((∀ i, u i ∈ shD G) ∧ ∀ i, (v - shJ A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → RationalVectorPair n,
      (∀ i, u' i ∈ shD G) → (∀ i, (v' - shJ A u') i ∈ G) → shB u u' + shB v v' ∈ shZ := by
  have le : G ≤ shD G := fun a p b q => exists_int_sy_of_mem_lattice (h p) (h q)
  have iso : ∀ u v : Fin 4 → RationalVectorPair n, (∀ i, u i ∈ shD G) → (∀ i, (v - shJ A u) i ∈ G) →
      ∀ u' v' : Fin 4 → RationalVectorPair n, (∀ i, u' i ∈ shD G) → (∀ i, (v' - shJ A u') i ∈ G) →
        shB u u' + shB v v' ∈ shZ := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = shJ A u + w := ⟨v - shJ A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = shJ A u' + w' := ⟨v' - shJ A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : shB (m • u) (m • u') ∈ shZ :=
      shB_apply (m • u) (m • u') ▸ sum_mem fun i _ => exists_int_sy_of_mem_lattice (nsmul_mem_lattice_of_mem_shD k (p i)) (nsmul_mem_lattice_of_mem_shD k (p' i))
    have b₂ := shB_mem_of_dual_left (shJ_mem A p) q'
    have b₃ := shB_mem_of_dual_right q (shJ_mem A p')
    have b₄ := shB_mem_of_dual_left (fun i => le (q i)) q'
    have b₅ : shB (shJ A u) (shJ A u') = s * shB u u' := by
      rw [shB_shJ_transpose, shJ_shJ_of_mul_eq_smul_one a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, b₅]
    simp only [nsmul_eq_mul]
    linear_combination shB u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := mem_shD_of_shB_mem (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (shJ_mem A q i)
  have pv := mem_shD_of_shB_mem (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have pw : ∀ i, (v - shJ A u) i ∈ shD G := fun i => sub_mem (pv i) (shJ_mem A pu i)
  have pt := mem_shD_of_shB_mem (u := shJ Aᵀ (v - shJ A u)) (G := shD G) fun x q => by
    have z : ∀ y : Fin 4 → RationalVectorPair n, ∀ i, (shJ A y - shJ A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, shB_shJ_transpose] at this
  have := shJ_mem A (fun i => mem_of_mem_shD_shD h m0 k (pt i)) i
  rw [shJ_shJ_of_mul_eq_smul_one a₁] at this
  have := sub_mem (k _ (nsmul_mem_lattice_of_mem_shD k (pw i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem sh_mat {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end ThetaUniformization.UniformizationLemmas

end
