import Gln.GaussianModel.Cohomology.Field.HardPositiveCharacteristic
import Gln.GaussianModel.Cohomology.Field.Scalars
import Gln.GaussianModel.AllRanks.Code.Hard
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.Main
noncomputable section
namespace GaussianCohomology
open GaussianFoundations GaussianFoundations.Laurent RamanujanBound Maass

theorem Fields.not_hasChar {τ : Scale} {L : Lin} [World L] (W : Wide τ ℚ L) {n : ℕ} (h : n ≠ 0) : ¬HasChar L n := fun c => by
  obtain ⟨f, o, a⟩ : ∃ f : ℚ → L.Map Unit Unit, f 1 = 1 ∧ ∀ x y, f (x + y) = f x + f y :=
    ⟨fun x => W.act ((Chart.unit τ).kernel (Adic.asMatrix fun _ => x)), W.act_unit,
      fun x y => W.act_add (.unit τ) (Adic.Admissible.const x) (Adic.Admissible.const y)⟩
  have e : n • f (n : ℚ)⁻¹ = 1 := ((AddMonoidHom.mk' f a).map_nsmul ..).symm.trans (by simpa [h])
  have z (v : Unit → L.M) : v = 0 := by
    have := map_nsmul (AddMonoidHom.mk' (fun g : L.Map Unit Unit => g v) fun _ _ => rfl) n (f (n : ℚ)⁻¹)
    rw [e] at this; exact this.trans (funext fun _ => c.nsmul_eq_zero _)
  simpa using congrArg rk (show (⊤ : L.Sub Unit) = ⊥ from bot_unique fun v _ => by simp [z v])

theorem Fields.exists_rational : ∃ (R : Type) (_ : OpField R) (_ : Algebra ℚ R), IsHard (lin R) := by
  obtain ⟨L, _, A, swaps, -, ⟨c, p, h⟩, -⟩ := HasSeparatingModel.out
  have : IsHard (Integers.constants L).lin := by
    refine Grand.Code.isHard_of_separating (P := ⊤) ⟨c, p, fun J ε q => (h J ε q).mono fun n h k g => ?_⟩
    obtain ⟨_, x, h⟩ := h k g
    obtain ⟨X, rfl⟩ := (Integers.constants L).exists_incl x
    exact ⟨X, trivial, by simpa only [Maass.HardSubspace₂.moved, ← Lax.map_right, ← Hom.map_map, GaussianFoundations.Emb.excess_hom_eq] using h⟩
  obtain ⟨M, _, _, _, ⟨j⟩⟩ := exists_products (rich_lin_of_rich (.of_hasSwaps (Integers.hasPackings (L := L) le_rfl) swaps le_rfl)).out
  replace j := ((toOp (Op M)).toSitedFieldEmbedding.comp j).toEmb
  have : CharZero (Scalar (Op M)) := charZero_of_inj_zero fun n z => by_contra fun h => by
    replace z : (n : Op M) = 0 := by simpa using congrArg (algebraMap _ (Op M)) z
    have : HasChar (lin (Op M)) n := ⟨fun x : Op M => show n • x = 0 by rw [nsmul_eq_mul, z, zero_mul]⟩
    have := HasChar.of_emb (p := n) j
    exact not_hasChar A.rat h (.of_hom (Integers.constants L).incl.toHom)
  exact ⟨Op M, inferInstance, .compHom _ (Rat.castHom (Scalar (Op M))), .map j⟩

theorem exists_hard (k : Type) [Field k] : ∃ (R : Type) (_ : OpField R) (_ : Algebra k R), IsHard (lin R) ∧ AlgClosed R := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' k
  · obtain ⟨F, _, _, _⟩ := Fields.exists_rational
    obtain ⟨R, _, _, _, -, ⟨j⟩⟩ := exists_scalars ℚ k F
    have := j.isHard
    exact ⟨AlgClosure R, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · exact exists_hard_of_charP k p

end GaussianCohomology
