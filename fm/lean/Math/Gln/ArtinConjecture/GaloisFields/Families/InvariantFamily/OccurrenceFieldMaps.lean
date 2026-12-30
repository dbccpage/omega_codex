import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.EigenSystemCount
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGaloisProofs.ComplexRankBound (Bd Sys sys_congr)

section lin
variable {L L' : Type} [Field L] [Field L'] (ι : L →+* L')

theorem mem_range_map {m k : ℕ} (M : Matrix (Fin m) (Fin k) L) (x : Fin m → L) :
    ι ∘ x ∈ LinearMap.range (M.map ι).mulVecLin ↔ x ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨v, hv⟩
    let _ : Algebra L L' := ι.toAlgebra
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L L')
      (LinearMap.ker_eq_bot.2 ι.injective)
    have h1 : ∀ a, π (ι a) = a := fun a => LinearMap.congr_fun hπ a
    refine ⟨fun j => π (v j), funext fun i => ?_⟩
    have h2 := congrFun hv i
    simp only [mulVecLin_apply, mulVec, dotProduct, Matrix.map_apply, Function.comp_apply] at h2 ⊢
    rw [← h1 (x i), ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ι (M i j) * v j = M i j • v j from rfl, map_smul, smul_eq_mul]
  · rintro ⟨v, rfl⟩
    exact ⟨ι ∘ v, funext fun i => by simp [RingHom.map_mulVec ι M v i, Function.comp_def]⟩

theorem sys_map {T : Type} {r : ℕ → ℕ} {d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L} {i : ℕ}
    {A : T → Matrix (Fin (r i)) (Fin (r i)) L} {f : T → L} (h : Sys d i A f) :
    Sys (fun j => (d j).map ι) i (fun t => (A t).map ι) (fun t => ι (f t)) := by
  obtain ⟨x, hx, hxB, hk⟩ := h
  have hB : ∀ z, ι ∘ z ∈ Bd (fun j => (d j).map ι) i ↔ z ∈ Bd d i := by
    intro z
    cases i with
    | zero =>
      simp only [Bd, Submodule.mem_bot]
      exact ⟨fun h => funext fun j => ι.injective (by simpa using congrFun h j), fun h => by subst h; ext; simp⟩
    | succ i => exact mem_range_map ι (d i) z
  refine ⟨ι ∘ x, ?_, fun h => hxB ((hB x).1 h), fun t => ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    ext j
    rw [← RingHom.map_mulVec, hx]; simp
  · obtain ⟨k, hk⟩ := hk t
    refine ⟨k, ?_⟩
    have e : (A t).map ι - ι (f t) • (1 : Matrix (Fin (r i)) (Fin (r i)) L') =
        (A t - f t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)).map ι := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    have e2 : ((A t).map ι - ι (f t) • (1 : Matrix (Fin (r i)) (Fin (r i)) L')) ^ k *ᵥ (ι ∘ x) =
        ι ∘ ((A t - f t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)) ^ k *ᵥ x) := by
      ext j
      rw [e, show (A t - f t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)).map ι = ι.mapMatrix _ from rfl, ← map_pow]
      exact (RingHom.map_mulVec ι _ x j).symm
    rw [e2]; exact (hB _).2 hk

end lin

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem by_eq {L : Type} [Field L] (z : bT D c →+* L) (i : ℕ) : BoundariesAtPoint₂ z C.rk C.d i =
    Bd (r := fun j => rankAtPoint z fun n => C.rk n j) (fun j => matrixFamilyAtPoint z fun n => C.d n j) i := by
  cases i <;> rfl

theorem occ_iff_sys {L : Type} [Field L] (z : bT D c →+* L) (i : ℕ) : C.OccursInDegree i z ↔
    Sys (r := fun j => rankAtPoint z fun n => C.rk n j) (fun j => matrixFamilyAtPoint z fun n => C.d n j) i
      (fun t : bT D c => matrixFamilyAtPoint z fun n => C.opT n (t.at n) i) z := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩
    exact ⟨x, h1, by_eq C z i ▸ h3, by_eq C z i ▸ h2⟩
  · rintro ⟨x, h1, h3, h2⟩
    exact ⟨x, ⟨h1, by rw [by_eq C z i]; exact h2⟩, by rw [by_eq C z i]; exact h3⟩

theorem rankAtPoint_comp_fieldHom {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (z : bT D c →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (ι.comp z) rk = rankAtPoint z rk := by
  have key : ∀ r, ((ι.comp z) (ind {n | rk n = r}) = 1) = (z (ind {n | rk n = r}) = 1) :=
    fun r => propext (map_eq_one_iff ι ι.injective)
  simp only [rankAtPoint, key]

theorem occ_comp_of_occ {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (z : bT D c →+* L) {i : ℕ} (h : C.OccursInDegree i z) :
    C.OccursInDegree i (ι.comp z) := by
  rw [occ_iff_sys] at h ⊢
  refine sys_congr (r := fun j => rankAtPoint z fun n => C.rk n j) (r' := fun j => rankAtPoint (ι.comp z) fun n => C.rk n j)
    (funext fun j => (rankAtPoint_comp_fieldHom ι z _).symm) ?_ ?_ (sys_map ι h)
  · intro j a b a' b' ha hb
    simp only [Matrix.map_apply, matrixFamilyAtPoint, ha, hb]; rfl
  · intro t a b a' b' ha hb
    simp only [Matrix.map_apply, matrixFamilyAtPoint, ha, hb]; rfl

end ArtinGaloisProofs.f2_22
