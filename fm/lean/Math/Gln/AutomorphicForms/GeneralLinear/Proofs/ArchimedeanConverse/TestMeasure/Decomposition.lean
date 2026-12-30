import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.CompactModuloUnipotent
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCutFunctionValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_one)
open GeneralLinearForms.Proofs₂.CompactAveragingTheorem (blk near_dn e_cl)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem lst_eq_apply_last {α : Type} [AddCommMonoid α] (h0 : 0 < m) (x : Fin m → α) : lastEntry x = x ⟨m - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [if_pos]; show m - 1 + 1 = m; omega
  · intro b _ hb; rw [if_neg]; intro h; apply hb; ext; show b.val = m - 1; omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem on_mul {S : Finset (Pl k)} {x y : G k n} (hx : IsTrivialOffPlaces S x) (hy : IsTrivialOffPlaces S y) : IsTrivialOffPlaces S (x * y) :=
  ⟨by rw [map_mul, hx.1, hy.1, one_mul], fun v hv => by rw [map_mul, hx.2 v hv, hy.2 v hv, one_mul]⟩
theorem on_inv {S : Finset (Pl k)} {x : G k n} (hx : IsTrivialOffPlaces S x) : IsTrivialOffPlaces S x⁻¹ :=
  ⟨by rw [map_inv, hx.1, inv_one], fun v hv => by rw [map_inv, hx.2 v hv, inv_one]⟩
theorem supportedOn_blockEmbed_of_supportedOn {S : Finset (Pl k)} {x : G k m} (hx : IsTrivialOffPlaces S x) : IsTrivialOffPlaces S (uh x) :=
  ⟨by rw [archComponent_adelicBlockEmbed, hx.1, map_one], fun v hv => by rw [localComponent_adelicBlockEmbed₂, hx.2 v hv, map_one]⟩

theorem dec (B : St_base) {S : Finset (Pl k)} {M₁ : (Ad k)ˣ}
    (ps1 : ∀ z : Ad k, pinf z = 0 → (∀ v, ‖pv v z‖ ≤ ‖pv v M₁.val‖) → (∀ v ∉ S, pv v z = 0) → psi z = 1)
    {h : G k m} {b η : G k (m + 1)} (hb : IsUnipotentFromRow 0 b) (hη : Near S 0 M₁ η) (e : uh h = b * η) :
    ∃ n a : G k m, Uni n ∧ h = n * a ∧ Near S 0 M₁ a ∧ psi (sup 0 b) = psi (sup 0 n) := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · refine ⟨1, 1, ((B.mat _ _).z0 1).1.2 ((B.mat _ _).qs 0).1, Units.ext (Subsingleton.elim _ _), near_one _ _, ?_⟩
    congr 1
    simp [sup]
  · obtain ⟨n, a, x, hn, e1, e2, e3⟩ := blk B.mat h0 (((B.mat _ _).z0 b).1.2 hb) e
    rw [e2] at hη
    obtain ⟨na, hx⟩ := near_dn B.mat B.cmp hη
    refine ⟨n, a, hn, e1, na, ?_⟩
    have hne : (⟨m - 1, by omega⟩ : Fin m).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
    rw [e3, sub_eq_add_neg, (B.psi k).1, ps1 (-lastEntry x), mul_one]
    · rw [map_neg, neg_eq_zero, lst_eq_apply_last h0]
      have : pinf (x ⟨m - 1, by omega⟩) = (glInfiniteComponent (col m x * uh a : G k (m + 1))).val (⟨m - 1, by omega⟩ : Fin m).castSucc (Fin.last m) :=
        (congrArg pinf (e_cl B.mat x a _)).symm
      rw [this, archComponent_eq_one_of_near_zero₃ hη, Units.val_one, one_apply_ne hne]
    · intro v; rw [map_neg, norm_neg, lst_eq_apply_last h0]; exact hx v _
    · intro v hv
      rw [map_neg, neg_eq_zero, lst_eq_apply_last h0]
      have : pv v (x ⟨m - 1, by omega⟩) = (gv v (col m x * uh a : G k (m + 1))).val (⟨m - 1, by omega⟩ : Fin m).castSucc (Fin.last m) :=
        (congrArg (pv v) (e_cl B.mat x a _)).symm
      rw [this, hη.2.1 v (by simpa using hv), Units.val_one, one_apply_ne hne]

end GeneralLinearForms.Proofs₂.TestMeasureCutFunctionValue
