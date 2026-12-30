import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.PrimeFieldChains.HomologyBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical
namespace ArtinAllFieldsProofs.OrdinaryChainsPrimeField
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem off_ps {R : Type} [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) (b : GA K N) :
    (part Sᶜ b, (), 1) ∈ psRel X S δ := by
  refine ⟨1, ?_, ?_⟩ <;> simp [part_part, Side.IsTri]

theorem finite_prime [Algebra ℤ_[p] (ZMod p)] (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ) (n : ℤ) :
    Module.Finite (ZMod p) (((chains X (wild p K) (idRel N (ZMod p) (wild p K)) A).obj
      (ps X (wild p K) (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ))).homology n) := by
  obtain ⟨e, -⟩ := ExactFreeChains.chains_ind X (S := wild p K) (off_ps X (wild p K) (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ)) hA
  obtain ⟨e', -⟩ := chains_ps (W := ZMod p) (R := ZMod p) X (wild p K) A (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ)
  have := finite_ord (N := N) (k := ZMod p) X hA n
  exact @Module.Finite.equiv _ _ _ _ _ _ _ _ this ((HomologicalComplex.homologyFunctor _ _ n).mapIso (e.app _ ≪≫ e')).toLinearEquiv.symm

theorem fibre_const' (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ) :
    ∃ r : ℤ → ℕ, ∀ (k : Type) [Field k] [CharP k p] [Algebra ℤ_[p] k] (n : ℤ),
      Module.Finite k (((chains X (wild p K) (idRel N k (wild p K)) A).obj (ps X (wild p K) (1 : Fin N → (Af K)ˣ →* kˣ))).homology n) ∧
      Module.finrank k (((chains X (wild p K) (idRel N k (wild p K)) A).obj (ps X (wild p K) (1 : Fin N → (Af K)ˣ →* kˣ))).homology n) ≤ r n := by
  let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
  refine ⟨fun n => Module.finrank (ZMod p) (((chains X (wild p K) (idRel N (ZMod p) (wild p K)) A).obj
      (ps X (wild p K) (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ))).homology n), fun k _ _ _ n => ?_⟩
  let φ : ZMod p →+* k := ZMod.castHom dvd_rfl k
  have fin : (wild p K).Finite := Lc.finite_wild p K
  have nil : IsNilpotent (p : ZMod p) := ⟨1, by simp⟩
  have sm (i : Fin N) : IsLocallyConstant ((1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ) i ∘ part (wild p K)) := .of_constant _ fun _ _ => rfl
  obtain ⟨w, bc, -⟩ := principalSeries_baseChange (δ := (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ)) (δ' := (1 : Fin N → (Af K)ˣ →* kˣ)) X fin nil sm φ (fun i a => by simp)
  have md := isMod_ps (δ := (1 : Fin N → (Af K)ˣ →* (ZMod p)ˣ)) X fin nil sm
  have h := PatchedBaseChange.isInducedBaseChange_idRel w bc ⟨md.smooth, md.at_⟩
  obtain ⟨m, U, -⟩ := h.exists_chains (S := wild p K) X hA (fun b => by simp [idRel, part_part]) fun b => by simp [idRel, part_part]
  have := finite_prime (N := N) X A hA n
  exact homology_baseChange_finrank_le m U.univ n

end ArtinAllFieldsProofs.OrdinaryChainsPrimeField
