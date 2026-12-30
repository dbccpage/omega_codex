import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.Assembly.CuspForms.VectorForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Matrix Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
open AutomorphicCohomology (matRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.l1a
open AutomorphicCohomology.TensorUniformDenominator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
def EmbeddingProductRep₂ (l : ArtinGalois.RCt.WeightWithModels E N) : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix l.δ l.δ ℂ where
  toFun x := tn fun i => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) ⊗ₖ l.ξ' i (x (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))
  map_one' := by
    simp only [Pi.one_apply, map_one, one_kronecker_one]
    exact piKronecker_one₃
  map_mul' x y := by
    rw [piKronecker_mul₃]
    congr 1
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, mul_kronecker_mul]
theorem map_conj_map_eq_map_conjugate (τ : E →+* ℂ) (γ : GLq E N) : GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map τ γ) =
    GeneralLinearGroup.map (ComplexEmbedding.conjugate τ) γ := Units.ext (by
  ext a b
  simp [ComplexEmbedding.conjugate_coe_eq])
theorem alg_of {wt : _} {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GLq E N) V)
    (h : ArtinGalois.RCt.IsWt (E := E) (N := N) wt σ) :
    ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (W : GLq E N →* Matrix δ δ ℂ) (e : V ≃ₗ[ℂ] (δ → ℂ)),
      ArtinGalois.RCt.IsAlgebraicRepresentationGL W ∧ ∀ γ v, e (σ γ v) = matRep W γ (e v) := by
  obtain ⟨l, e, -, he⟩ := h
  obtain ⟨m, P, hP⟩ := uni_den (F := fun p q x => EmbeddingProductRep₂ l x p q)
    (fun p q => Rat.prod _ fun i _ => (Rat.at (l.ξ i) (l.hw i).1 _ _ _).mul (Rat.at (l.ξ' i) (l.hw' i).1 _ _ _))
  let φ : GLq E N →* ((E →+* ℂ) → GL (Fin N) ℂ) := Pi.monoidHom fun τ => GeneralLinearGroup.map τ
  refine ⟨l.δ, inferInstance, inferInstance, (EmbeddingProductRep₂ l).comp φ, e,
    ⟨EmbeddingProductRep₂ l, m, P, fun x p q => hP x p q, fun γ => rfl⟩, fun γ v => funext fun p => ?_⟩
  rw [he]
  show _ = (EmbeddingProductRep₂ l (φ γ) *ᵥ e v) p
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
theorem eq_esymm {a b : Multiset ℂ} {n : ℕ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ k ∈ Finset.Icc 1 n, a.esymm k = b.esymm k) : a = b := by
  have e : (a.map fun t => Polynomial.X + Polynomial.C t).prod = (b.map fun t => Polynomial.X + Polynomial.C t).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [Multiset.esymm]
    · rw [h j (Finset.mem_Icc.2 ⟨h0, by have := Finset.mem_range.1 hj; omega⟩)]
  have neg : ∀ c : Multiset ℂ, (c.map fun t => Polynomial.X + Polynomial.C t).prod.roots = c.map Neg.neg := fun c => by
    rw [show (c.map fun t => Polynomial.X + Polynomial.C t) = (c.map Neg.neg).map (fun t => Polynomial.X - Polynomial.C t) by
      rw [Multiset.map_map]; simp [Function.comp_def]]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  have := congrArg Polynomial.roots e
  rw [neg, neg] at this
  exact Multiset.map_injective neg_injective this
theorem exists_unitary_shifted_isobaric (B : AutomorphicTensorProduct.Isob E) :
    ∃ S : RamanujanSelberg.RealIsobaricSum E, S.rank = AutomorphicTensorProduct.rank B ∧ ∀ v, AutomorphicTensorProduct.SphI B v → S.HasIsobaricSatakeParameters v (AutomorphicTensorProduct.satI B v) := by
  have hx : ∀ π : AutomorphicTensorProduct.CF E, ∃ x : ℝ, (π.f.twAbs x).Unitary := fun π => by
    haveI : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
    exact AutomorphicRepresentationsGL.Cusp.exists_unitary π.f
  choose x hx using hx
  let R : RamanujanSelberg.IsobaricMultiset E := B.map fun π => ((⟨⟨π.rk, π.f.twAbs (x π)⟩, π.2, hx π⟩ : AutomorphicRepresentationsGL.UC E), -x π)
  obtain ⟨S, h1, -, h2, -⟩ := RamanujanSelberg.upS' RamanujanSelberg.up E R
  refine ⟨S, h1.trans ?_, fun v hv => h2 v _ ⟨fun p hp => ?_, ?_⟩⟩
  · simp [RamanujanSelberg.rkS, R, AutomorphicTensorProduct.rank, Multiset.map_map, Function.comp_def]
  · obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
    exact AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ)
  · rw [AutomorphicTensorProduct.satI, Multiset.bind_map]
    refine Multiset.bind_congr fun π hπ => ?_
    have e := BaseChangeAndInduction.SupportCharacterSeparation.sat_abs BaseChangeAndInduction.Main.glob π.f π.2 (x π : ℂ) (hv π hπ) (AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ))
    show AutomorphicTensorProduct.sat (π.f.loc v) = (AutomorphicTensorProduct.sat ((π.f.twAbs (x π)).loc v)).map _
    rw [e, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (AutomorphicTensorProduct.sat (π.f.loc v))]
    refine Multiset.map_congr rfl fun z _ => ?_
    have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
    show z = z * (SymplecticTransfer.qv v : ℂ) ^ (-(x π : ℂ)) * (((SymplecticTransfer.qv v : ℝ) ^ (- -x π) : ℝ) : ℂ)
    rw [neg_neg, Complex.ofReal_cpow q0.le, mul_assoc,
      ← Complex.cpow_add _ _ (by exact_mod_cast q0.ne'), neg_add_cancel, Complex.cpow_zero, mul_one]
theorem card_satake_eq_rank (B : AutomorphicTensorProduct.Isob E) {v : AutomorphicTensorProduct.Pl E} (h : AutomorphicTensorProduct.SphI B v) : (AutomorphicTensorProduct.satI B v).card = AutomorphicTensorProduct.rank B := by
  rw [AutomorphicTensorProduct.satI, Multiset.card_bind, AutomorphicTensorProduct.rank]
  congr 1
  exact Multiset.map_congr rfl fun π hπ => BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob π.f π.2 (h π hπ)
end ArtinGaloisProofs.l1a
