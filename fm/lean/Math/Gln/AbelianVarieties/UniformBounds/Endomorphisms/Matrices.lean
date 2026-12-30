import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Tend
open AbelianTheorem CategoryTheory MonObj Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def cj (v : GL α ℤ) (a : Matrix α α ℤ) : Matrix α α ℤ := v.1 * a * v⁻¹.1

theorem inv_mul_conj_mul (v : GL α ℤ) (a : Matrix α α ℤ) : v⁻¹.1 * cj v a * v.1 = a := by
  simp only [cj, Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]

theorem conj_inv_mul_mul (v : GL α ℤ) (a : Matrix α α ℤ) : cj v (v⁻¹.1 * a * v.1) = a := by
  simp only [cj, Matrix.mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, Matrix.mul_one]

theorem matrixConj_mul (v : GL α ℤ) (a b : Matrix α α ℤ) : cj v (a * b) = cj v a * cj v b := by
  simp only [cj, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem matrixConj_add (v : GL α ℤ) (a b : Matrix α α ℤ) : cj v (a + b) = cj v a + cj v b := by
  simp only [cj, Matrix.mul_add, Matrix.add_mul]

theorem entry {a b : Matrix α α ℤ} (h : ∀ n : ℕ+, ∀ p : α → ZMod n, zc (ZMod n) a *ᵥ p = zc (ZMod n) b *ᵥ p) :
    a = b := by
  ext x y
  let n : ℕ+ := ⟨(b x y - a x y).natAbs + 1, Nat.succ_pos _⟩
  have h2 := congrFun (h n (Pi.single y 1)) x
  simp only [mulVec_single_one, zc, col_apply, map_apply] at h2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a x y) (b x y) (n : ℕ)).1 h2
  have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by
    rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  omega

variable {F : Type} [Field F] {i : F →+* Algebraic} {G : GroupSchemeOver F} {t : TorsionCoordinateSystem α (Pts i G)}

theorem uniq (ht : Tors t) {f : G ⟶ G} {a b : Matrix α α ℤ} (ha : Mx t t f a) (hb : Mx t t f b) :
    a = b :=
  entry fun n p => Multiplicative.ofAdd.injective ((ht n).1 ((ha n p).symm.trans (hb n p)))

theorem comp {f f' : G ⟶ G} {a b : Matrix α α ℤ} (ha : Mx t t f a) (hb : Mx t t f' b) :
    Mx t t (f ≫ f') (b * a) := by
  intro n p
  have e : (f ≫ f').hom.hom = f.hom.hom ≫ f'.hom.hom := rfl
  rw [e, ← Category.assoc, ha n p, hb n, intCastMatrix_mul₃, ← mulVec_mulVec]

theorem add {f f' f'' : G ⟶ G} {a b : Matrix α α ℤ} (ha : Mx t t f a) (hb : Mx t t f' b)
    (h : f''.hom.hom = f.hom.hom * f'.hom.hom) : Mx t t f'' (a + b) := by
  intro n p
  rw [h, MonObj.comp_mul, ha n p, hb n p, ← map_mul (t n), intCastMatrix_add, add_mulVec, ofAdd_add]

end AbelianUniformBounds.P.Tend

open AbelianUniformBounds.P.Tend in
theorem AbelianUniformBounds.P.tend : AbelianUniformBounds.TorsionEndomorphismTransfer := by
  intro F α _ _ _ i G t U v O ht D hO
  have hmor : ∀ a : O, ∃ f, Mx t t f (cj v a) := fun a => D.mor _ ((hO a).1 a.2)
  let φ : O → (G ⟶ G) := fun a => (hmor a).choose
  have hφ : ∀ a : O, Mx t t (φ a) (cj v a) := fun a => (hmor a).choose_spec
  have inj : Function.Injective φ := by
    intro a b h
    have h1 : cj v a = cj v b := uniq ht (hφ a) (by rw [h]; exact hφ b)
    apply Subtype.ext
    rw [← inv_mul_conj_mul v a, h1, inv_mul_conj_mul]
  have surj : Function.Surjective φ := by
    intro f
    obtain ⟨a, ha, hf, -⟩ := D.mat f
    have hm : v⁻¹.1 * a * v.1 ∈ O := (hO _).2 (by
      show cj v (v⁻¹.1 * a * v.1) ∈ U
      rw [conj_inv_mul_mul]; exact ha)
    refine ⟨⟨v⁻¹.1 * a * v.1, hm⟩, ?_⟩
    have h2 := hφ ⟨v⁻¹.1 * a * v.1, hm⟩
    rw [show cj v ((⟨v⁻¹.1 * a * v.1, hm⟩ : O) : Matrix α α ℤ) = a from conj_inv_mul_mul v a] at h2
    exact D.ext _ _ a h2 hf
  let e := Equiv.ofBijective φ ⟨inj, surj⟩
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · rw [he, he, he]
    apply D.ext _ _ (cj v ((a * b : O) : Matrix α α ℤ)) (hφ _)
    rw [Subring.coe_mul, matrixConj_mul]
    exact comp (hφ b) (hφ a)
  · rw [he, he, he]
    obtain ⟨f'', hf''⟩ := D.add (φ a) (φ b)
    have h5 : φ (a + b) = f'' := D.ext _ _ _ (hφ (a + b)) (by
      rw [Subring.coe_add, matrixConj_add]; exact add (hφ a) (hφ b) hf'')
    rw [h5, hf'']
