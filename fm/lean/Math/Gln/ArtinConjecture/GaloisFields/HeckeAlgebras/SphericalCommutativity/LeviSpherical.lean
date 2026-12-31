import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.DoubleCosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.AntiInvolution
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.BlockCartanDecomposition
set_option autoImplicit false
open scoped Classical
open IsDedekindDomain NumberField
noncomputable section
namespace ArtinGaloisProofs.LeviSphericalCartan
open ArtinGaloisProofs.DoubleCosetLeftReps ArtinGalois.Fam

section lev
variable {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (k : ℕ)

lemma go_iff {g : GL (Fin D.N) (w.adicCompletion D.K)} : g ∈ IntegralGeneralLinear₃ D w ↔ g ∈ IntegralGeneralLinear₄ w D.N := by
  change _ ↔ (∀ i j, g.val i j ∈ w.adicCompletionIntegers D.K) ∧ ∀ i j, (g⁻¹).val i j ∈ w.adicCompletionIntegers D.K
  simp only [IntegralGeneralLinear₃, Set.mem_ofPred_eq, HeightOneSpectrum.mem_adicCompletionIntegers]

def LOs : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) where
  carrier := IntegralBlockLevi D w k
  mul_mem' {a b} ha hb := ⟨(go_iff D w).2 (mul_mem ((go_iff D w).1 ha.1) ((go_iff D w).1 hb.1)), by
    rw [Units.val_mul]; exact bd_mul (P := fun i : Fin D.N => i.val < k) ha.2 hb.2⟩
  one_mem' := ⟨(go_iff D w).2 (one_mem _), by rw [Units.val_one]; exact bd_one (P := fun i : Fin D.N => i.val < k)⟩
  inv_mem' {a} ha := ⟨(go_iff D w).2 (inv_mem ((go_iff D w).1 ha.1)),
    bd_inv (P := fun i : Fin D.N => i.val < k) (Units.mul_inv a) ha.2⟩

lemma anti_tr : Anti (LOs D w k) (transposeGeneralLinear (n := D.N)) where
  mul a b := Units.ext (by simp only [transposeGeneralLinear_val, Units.val_mul, Matrix.transpose_mul])
  inv a := Units.ext (by simp only [transposeGeneralLinear_val, Matrix.transpose_transpose])
  memK g hg := ⟨(go_iff D w).2 ⟨fun i j => by rw [transposeGeneralLinear_val]; exact ((go_iff D w).1 hg.1).1 j i,
    fun i j => by rw [transposeGeneralLinear_inv_val]; exact ((go_iff D w).1 hg.1).2 j i⟩,
    bd_tr (P := fun i : Fin D.N => i.val < k) hg.2⟩

lemma cart_LOs_of_blockDiagonal (g : GL (Fin D.N) (w.adicCompletion D.K))
    (hg : ∀ i j : Fin D.N, (i.val < k ↔ ¬ j.val < k) → g.val i j = 0) : ImageMemDoubleCoset (LOs D w k) transposeGeneralLinear g := by
  obtain ⟨U, Ui, U', U'i, i1, i2, i3, i4, b1, b2, b3, b4, e1, e2, t⟩ :=
    exists_integral_block_units_transpose_eq_mul (v := w) (fun i : Fin D.N => i.val < k) g.val (g⁻¹).val (Units.mul_inv g) hg
  let u : GL (Fin D.N) (w.adicCompletion D.K) := ⟨U, Ui, e1, _root_.mul_eq_one_comm.1 e1⟩
  let u' : GL (Fin D.N) (w.adicCompletion D.K) := ⟨U', U'i, e2, _root_.mul_eq_one_comm.1 e2⟩
  refine ⟨u, ⟨(go_iff D w).2 ⟨i1, i2⟩, b1⟩, u', ⟨(go_iff D w).2 ⟨i3, i4⟩, b3⟩, Units.ext ?_⟩
  rw [transposeGeneralLinear_val, Units.val_mul, Units.val_mul]
  exact t

end lev
end ArtinGaloisProofs.LeviSphericalCartan

open ArtinGaloisProofs.LeviSphericalCartan ArtinGaloisProofs.DoubleCosetLeftReps in
theorem ArtinGalois.Fam.lSph_holds : ArtinGalois.Fam.LeviSphericalHeckeCommutative := by
  unfold ArtinGalois.Fam.LeviSphericalHeckeCommutative
  intro B D w k d d' g Rs Rs' hM hR hR'
  have hd := hM d.val (by simp)
  have hd' := hM d'.val (by simp)
  have hg := hM g.val (by simp)
  have hR1 : ArtinGaloisProofs.DoubleCosetLeftReps.IsDoubleCosetLeftReps (LOs D w k) d Rs := hR
  have hR2 : ArtinGaloisProofs.DoubleCosetLeftReps.IsDoubleCosetLeftReps (LOs D w k) d' Rs' := hR'
  have e1 := card_pairs (R := Rs) hR2 g
  have e2 := card_pairs (R := Rs') hR1 g
  exact e1.trans ((cnt_symm' (anti_tr D w k) (cart_LOs_of_blockDiagonal D w k d hd) (cart_LOs_of_blockDiagonal D w k d' hd')
    (cart_LOs_of_blockDiagonal D w k g hg) hR1 hR2).trans e2.symm)
