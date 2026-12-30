import Mathlib
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FlagDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderBasic
open ArtinAllFields.Gal ArtinAllFields.EisensteinLadder Polynomial

variable {n : ℕ} {R : Type} [CommRing R]

section Alg
variable {B : Type} [Ring B] [Algebra R B]

theorem left_prod (E : B) : ∀ L : List B, (∀ x ∈ L, ∃ s : R, IsUnit s ∧ E * x = s • E) →
    ∃ s : R, IsUnit s ∧ E * L.prod = s • E
  | [], _ => ⟨1, isUnit_one, by simp⟩
  | a :: L, h => by
    obtain ⟨s, hs, e⟩ := h a (by simp)
    obtain ⟨r, hr, e'⟩ := left_prod E L fun x hx => h x (by simp [hx])
    exact ⟨s * r, hs.mul hr, by rw [List.prod_cons, ← mul_assoc, e, smul_mul_assoc, e', smul_smul]⟩

theorem right_prod (E : B) : ∀ L : List B, (∀ x ∈ L, ∃ s : R, IsUnit s ∧ x * E = s • E) →
    ∃ s : R, IsUnit s ∧ L.prod * E = s • E
  | [], _ => ⟨1, isUnit_one, by simp⟩
  | a :: L, h => by
    obtain ⟨s, hs, e⟩ := h a (by simp)
    obtain ⟨r, hr, e'⟩ := right_prod E L fun x hx => h x (by simp [hx])
    exact ⟨r * s, hr.mul hs, by rw [List.prod_cons, mul_assoc, e', mul_smul_comm, e, smul_smul]⟩

theorem corner {D : Type} {ρ : D → B} {δ : Fin (n + 1) → D → R} (H : HasFlag ρ δ) (g₀ : D)
    (hu : ∀ i j, i ≠ j → IsUnit (δ i g₀ - δ j g₀)) (E : Fin (n + 1) → B)
    (hl : ∀ i, E i * ρ g₀ = δ i g₀ • E i) (hr : ∀ i, ρ g₀ * E i = δ i g₀ • E i)
    {a b c : Fin (n + 1)} (hbc : b ≤ c) (hca : c ≤ a) (g : D) :
    E a * (ρ g - algebraMap R B (δ c g)) * E b = 0 := by
  classical
  let G : Fin (n + 1) → D := Function.update (fun _ => g₀) c g
  let F : Fin (n + 1) → B := fun i => ρ (G i) - algebraMap R B (δ i (G i))
  have hp : (List.ofFn F).prod = 0 := H G
  have hlen : c.1 < (List.ofFn F).length := by simp; omega
  rw [← List.prod_take_mul_prod_drop (List.ofFn F) c.1, List.drop_eq_getElem_cons hlen, List.prod_cons,
    List.getElem_ofFn] at hp
  have hF : ∀ j, j ≠ c → F j = ρ g₀ - algebraMap R B (δ j g₀) := fun j hj => by
    simp [F, G, Function.update_of_ne hj]
  have hFc : F c = ρ g - algebraMap R B (δ c g) := by simp [F, G]
  obtain ⟨s, hs, es⟩ := left_prod (R := R) (E a) ((List.ofFn F).take c.1) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hx
    have hjc : j < c.1 := by omega
    rw [List.getElem_ofFn, hF _ (Fin.ne_of_val_ne hjc.ne), mul_sub, hl]
    exact ⟨_, hu a ⟨j, by omega⟩ (Fin.ne_of_val_ne (show a.1 ≠ j by omega)), by
      rw [sub_smul, ← Algebra.commutes, ← Algebra.smul_def]⟩
  obtain ⟨r, hr', er⟩ := right_prod (R := R) (E b) ((List.ofFn F).drop (c.1 + 1)) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hx
    rw [List.getElem_ofFn, hF _ (Fin.ne_of_val_ne (show c.1 + 1 + j ≠ c.1 by omega)), sub_mul, hr]
    exact ⟨_, hu b ⟨c.1 + 1 + j, by simp at hj; omega⟩ (Fin.ne_of_val_ne (show b.1 ≠ c.1 + 1 + j by omega)), by
      rw [sub_smul, ← Algebra.smul_def]⟩
  have := congrArg (fun x => E a * x * E b) hp
  simp only [mul_zero, zero_mul] at this
  rw [← mul_assoc (E a), es, smul_mul_assoc, smul_mul_assoc, mul_assoc (E a) (_ * _) (E b), mul_assoc (F _) _ (E b),
    er, mul_smul_comm, mul_smul_comm, smul_smul, (hs.mul hr').smul_eq_zero, ← mul_assoc] at this
  rwa [show (⟨c.1, _⟩ : Fin (n + 1)) = c from rfl, hFc] at this

end Alg

theorem exists_lagrange (l : Fin (n + 1) → R) (hu : ∀ i j, i ≠ j → IsUnit (l i - l j)) :
    ∃ L : Fin (n + 1) → R[X], (∀ i j, (L i).eval (l j) = if i = j then 1 else 0) ∧
      ∀ i, ∏ j, (X - C (l j)) ∣ (X - C (l i)) * L i := by
  classical
  choose u hu' using fun i => (IsUnit.prod_iff (s := Finset.univ.erase i) (f := fun j => l i - l j)).2
    fun j hj => hu i j (Finset.ne_of_mem_erase hj).symm
  refine ⟨fun i => C (↑(u i)⁻¹ : R) * ∏ j ∈ Finset.univ.erase i, (X - C (l j)), fun i j => ?_, fun i => ?_⟩
  · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    split_ifs with h
    · subst h; rw [← hu' i, Units.inv_mul]
    · rw [Finset.prod_eq_zero (i := j) (by simp [Ne.symm h]) (by simp), mul_zero]
  · refine ⟨C (↑(u i)⁻¹ : R), ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (l j)) (Finset.mem_univ i)]
    ring

theorem exists_diag {Ω : Type} [Field Ω] (G : Mat n Ω) (l : Fin (n + 1) → Ω) (hinj : Function.Injective l)
    (h : ∀ i, (Matrix.scalar (Fin (n + 1)) (l i) - G).det = 0) :
    ∃ P : (Mat n Ω)ˣ, (↑P⁻¹ : Mat n Ω) * G * P = Matrix.diagonal l := by
  choose v hv0 hv using fun i => Matrix.exists_mulVec_eq_zero_iff.2 (h i)
  have he : ∀ i, G.mulVec (v i) = l i • v i := fun i => by
    have := hv i
    rw [Matrix.sub_mulVec, sub_eq_zero] at this
    rw [← this]
    ext j; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hli : LinearIndependent Ω v := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' G) l hinj v fun i =>
    ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact he i, hv0 i⟩
  obtain ⟨P, hP⟩ := (Matrix.linearIndependent_cols_iff_isUnit (A := (Matrix.of v).transpose)).1 hli
  refine ⟨P, ?_⟩
  have : G * P = P * Matrix.diagonal l := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply, hP]
    have := congrFun (he k) i
    simp [Matrix.mulVec, dotProduct] at this
    simp [this, mul_comm]
  rw [mul_assoc, this, ← mul_assoc, Units.inv_mul, one_mul]

open Matrix in
theorem of_normal' {Ω D : Type} [Field Ω] [Group D] (ρ : D →* Mat n Ω) (δ : Fin (n + 1) → D →* Ω)
    (D' : Subgroup D) [D'.Normal] {p : ℕ} (hp : ∀ g, g ^ p ∈ D') (hΩ : ∀ z : Ω, z ^ p = 1 → z = 1)
    (H : HasFlag (fun g : D' => ρ g) fun i g => δ i g)
    (h0 : ∃ g ∈ D', (Function.Injective fun i => δ i g) ∧ (ρ g).charpoly = ∏ i, (X - C (δ i g))) :
    (HasFlag ρ fun i => δ i) ∧ ∀ g, (ρ g).charpoly = ∏ i, (X - C (δ i g)) := by
  classical
  obtain ⟨g₀, hg₀, hinj, hch⟩ := h0
  obtain ⟨P, hP⟩ := exists_diag (ρ g₀) (fun i => δ i g₀) hinj fun i => by
    rw [← Matrix.eval_charpoly, hch, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let f := conjHom (R := Ω) (P⁻¹)
  let ρ' : D →* Mat n Ω := f.toRingHom.toMonoidHom.comp ρ
  have hρ' : ∀ g, ρ' g = f (ρ g) := fun g => rfl
  have hG : ρ' g₀ = diagonal fun i => δ i g₀ := by rw [hρ', conjHom_apply, inv_inv, hP]
  have H' : HasFlag (fun g : D' => ρ' g) fun i g => δ i g := hasFlag_map f H
  let E : Fin (n + 1) → Mat n Ω := fun i => single i i 1
  have hD : ∀ g ∈ D', ∀ a c, c ≤ a → ρ' g a c = if a = c then δ c g else 0 := fun g hg a c hca => by
    have := corner H' ⟨g₀, hg₀⟩ (fun i j h => (sub_ne_zero.2 (hinj.ne h)).isUnit) E
      (fun i => by ext x y; simp [E, hG, Matrix.mul_diagonal, Matrix.single_apply]; split_ifs <;> grind)
      (fun i => by ext x y; simp [E, hG, Matrix.diagonal_mul, Matrix.single_apply]; split_ifs <;> grind)
      le_rfl hca ⟨g, hg⟩
    have := congrFun (congrFun this a) c
    simp [E, Matrix.algebraMap_matrix_apply, sub_eq_zero] at this
    exact this
  have hup : ∀ g a b, b < a → ρ' g a b = 0 := by
    intro g a b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hab
      have hmem : g⁻¹ * g₀ * g ∈ D' := by simpa using ‹D'.Normal›.conj_mem g₀ hg₀ g⁻¹
      have e : diagonal (fun i => δ i g₀) * ρ' g = ρ' g * ρ' (g⁻¹ * g₀ * g) := by
        rw [← hG, ← map_mul, ← map_mul]; congr 1; group
      have e1 := congrFun (congrFun e a) b
      rw [diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single b _ (by simp)] at e1
      · have hδ : δ b (g⁻¹ * g₀ * g) = δ b g₀ := by
          rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]
        rw [hD _ hmem b b le_rfl, if_pos rfl, hδ, mul_comm (ρ' g a b)] at e1
        have : (δ a g₀ - δ b g₀) * ρ' g a b = 0 := by linear_combination e1
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hinj.ne hab.ne'))
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with hlt | hgt
        · rw [ih l hlt (hlt.trans hab), zero_mul]
        · rw [hD _ hmem l b hgt.le, if_neg hl, mul_zero]
  have htri : ∀ g, ρ' g ∈ tri n Ω true := fun g a b h => hup g a b h
  have hdiag : ∀ g i, ρ' g i i = δ i g := by
    intro g i
    let χ : D →* Ω :=
      { toFun := fun g => ρ' g i i, map_one' := by simp,
        map_mul' := fun a b => by rw [map_mul, mul_diag_of_tri (htri a) (htri b)] }
    have hδ : δ i g ≠ 0 := ((Group.isUnit g).map (δ i)).ne_zero
    have : (χ g / δ i g) ^ p = 1 := by
      rw [div_pow, ← map_pow, ← map_pow, div_eq_one_iff_eq ((Group.isUnit _).map (δ i)).ne_zero]
      have := hD _ (hp g) i i le_rfl
      rwa [if_pos rfl] at this
    exact (div_eq_one_iff_eq hδ).1 (hΩ _ this)
  refine ⟨?_, fun g => ?_⟩
  · have h1 : HasFlag ρ' fun i => δ i := by
      have := hasFlag_of_upper 1 (fun g => ρ' g) fun g l k h => hup g l k (by simpa [Equiv.Perm.one_def] using h)
      simpa [hdiag] using this
    have h2 := hasFlag_map (conjHom (R := Ω) P) h1
    have : (fun g => conjHom (R := Ω) P (ρ' g)) = fun g => ρ g := by
      funext g; simp [hρ', f, mul_assoc]
    rwa [this] at h2
  · have e : (ρ' g).charpoly = (ρ g).charpoly := by
      rw [hρ', conjHom_apply, inv_inv, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
    rw [← e, Matrix.charpoly_of_isUpperTriangular _ (fun a b h => hup g a b h)]
    simp [hdiag]

end ArtinAllFieldsProofs.MatrixOrderBasic
