import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.CoefficientExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.T LocalGlobalTorsion.T.GeometricFrobeniusDensity

noncomputable section
namespace DerivedPatching.W
theorem galois_family_weight_zero : GaloisFamilyWeightZero := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R N₁ N₂ hP ⟨J, fJ, Pi, σ, b, hPi, hclo⟩
  have hk := hP.ok
  have hrep : ∀ j, ∃ r : Rep 4 (Ol l), IsRep (Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F r ∧
      ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → ((Pi j).loc w).Sph →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat ((Pi j).loc w))) := fun j =>
    UnitaryTraceFormula.Top.galW F l ι 4 (Pi j) (by norm_num) ⟨⟨_, (hPi j).1.2.2⟩, (hPi j).1.2.1⟩
  choose r h1 h2 h3 h4 using hrep
  obtain ⟨Θ, hΘ⟩ := T.cft_holds F c.T.R (productRayClassCharacter c θ) hP.fin
  rw [productRayClassCharacter_loc] at hΘ
  have hw₀ : w₀ ∈ D.B := hk.sub.2.2 hP.w0
  have hf : ∀ j (i : good D (X ∪ R)) (k : ℕ), (r j i.1.2.2.1⁻¹).val.charpoly.coeff k = b j (goodPlaceOf i, k) := by
    rintro j ⟨⟨w, P, φ, e⟩, hw, hc, ho, hφ⟩ k
    have nB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
    have nZ : w ∉ X ∪ R := fun h => hw (Finset.mem_union_right _ h)
    have hs := (hPi j).2.2.1 w (by
        simp only [Finset.mem_union, not_or] at hw ⊢
        exact ⟨⟨fun h => hw.1 (hk.sub.2.1 h), hw.2.1⟩, hw.2.2⟩)
      (fun h => nB (h ▸ hw₀)) (fun h => nB (h ▸ hk.cj.1 _ hw₀))
    have := (h4 j w ⟨P, ho.1, ho.2.symm⟩ (fun h => nB (hk.sub.2.2 h)) hs).2 φ hφ
    exact coeff_of ι this ((hPi j).2.2.2.2.1 (goodPlaceOf ⟨(w, P, φ, e), hw, hc, ho, hφ⟩, k))
  obtain ⟨t, J', e, hF⟩ := T.coefficient_extension_holds l E' F c.T 4 D.S (Index F) J (fun z => c.ev (D.s z)) indexFrobenius (good D (X ∪ R)) (indexTraceCoeff c θ) r
    (fun j => σ j) ⟨inferInstance, hP.fd, hP.fin, by have := hP.big; omega⟩ (dense_frobenius_good hP.res.bs.2.2 _) h1
    (closure_relation_traces_goodFrobenii hclo h1 hf)
  refine ⟨Θ, J', fun j => r j, fun j => σ j, t, hF, hΘ, fun w hw hc P φ ho hφ => ?_, fun ⟨j, _⟩ => ?_⟩
  · have hg : ∀ e : Bool, ((w, P, φ, e) : Index F) ∈ good D (X ∪ R) := fun e =>
      ⟨by rwa [← Finset.union_assoc], hc, ho, hφ⟩
    have a := e _ (hg false)
    have a' := e _ (hg true)
    simp only [indexFrobenius, indexTraceCoeff] at a a'
    simp at a a'
    exact ⟨a, a'.trans (by ring)⟩
  · exact ⟨Pi j, (hPi j).1, (hPi j).2.1, (hPi j).2.2.1, (hPi j).2.2.2.1, (hPi j).2.2.2.2.2, h2 j, h3 j, h4 j⟩
theorem burnside_two_subgroups : BurnsideTwoSubgroups := by
  intro k _ _ H A B r r' _ hA hB hd hr hr' hi ea et g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := hd g hg
  rw [hr' a (hA ha) b (hB hb), hr a (hA ha) b (hB hb), ea a ha]
  congr 1
  have bu := AutomorphyLiftingStatement.burnside (by norm_num) (hr.mono (inf_le_left.trans hA)) hi
  refine Units.ext (sub_eq_zero.1 (PolarisedDeformation.df3.eq_zero_of_forall_trace_mul_eq_zero fun M => ?_))
  have hM : M ∈ Submodule.span k ((fun g => (r g).val) '' ((A ⊓ B : Subgroup G) : Set G)) := bu ▸ Submodule.mem_top
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have hc' : c ∈ H := hA hc.1
    have e1 : (r' b).val * (r c).val = (r' (b * c)).val := by
      rw [hr' b (hB hb) c hc', ea c hc.1, Units.val_mul]
    have e2 : (r b).val * (r c).val = (r (b * c)).val := by rw [hr b (hB hb) c hc', Units.val_mul]
    rw [sub_mul, Matrix.trace_sub, e1, e2, et _ (mul_mem hb hc.2), sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
open ModularityOverCMFields ModularityOverCMFields.ResidualHypothesesTransfer in
theorem twoOfM : TwoOf := by
  intro l _ E F N₁ N₂ ρb h11 cm hom det n1 n2 dis img gw
  have h5 : 5 < l := by omega
  have l1 : Gal (N₁ ⊔ N₂) ≤ Gal N₁ := Gal_anti le_sup_left
  have l2 : Gal (N₁ ⊔ N₂) ≤ Gal N₂ := Gal_anti le_sup_right
  have lF : Gal (N₁ ⊔ N₂) ≤ Gal F := l1.trans (Gal_anti n1.2.1)
  have d1 : ∀ g ∈ Gal (N₁ ⊔ N₂) ⊓ Gal (cyc l), (ρb g).val.det = 1 := fun g hg => by
    have := det g (lF hg.1)
    rwa [residualCyclotomic_eq_one_of_mem_gal hg.2, one_mul] at this
  have cN : ∀ s ∈ Gal (PolarisedDeformation.kp F), ∀ g ∈ Gal (N₁ ⊔ N₂), s * g * s⁻¹ ∈ Gal (N₁ ⊔ N₂) := fun s hs g hg => by
    have e : Gal (N₁ ⊔ N₂) = Gal N₁ ⊓ Gal N₂ := IntermediateField.fixingSubgroup_sup
    rw [e]
    exact ⟨n1.2.2.2 s hs g (l1 hg), n2.2.2.2 s hs g (l2 hg)⟩
  refine ⟨n1, n2, dis, fun V hV => ModularityOverCMFields.imIrr l _ ρb h5 (hom.mono lF) d1 (Or.inl img) V fun g hg => hV g ⟨l1 hg.1, l2 hg.1⟩,
    fun s hs hn => ?_, ?_⟩
  · obtain ⟨X, h1, h2⟩ := img
    obtain ⟨h, hh, a, b⟩ := big_A (H := Gal (N₁ ⊔ N₂) ⊓ Gal (cyc l)) h5 (fun a ha b hb => hom a (lF ha.1) b (lF hb.1)) d1 X
      h1 h2 (s := s) (fun g hg => ⟨cN s hs g hg.1, cyc_conj s hg.2⟩)
      (fun g hg => ⟨by simpa using cN s⁻¹ (inv_mem hs) g hg.1, by simpa using cyc_conj s⁻¹ hg.2⟩)
    exact ⟨h, Subgroup.commutator_mono (inf_le_left.trans l1) (inf_le_left.trans l1) hh, a, b⟩
  · obtain ⟨σ, a, b, c⟩ := gw
    refine ⟨σ, a, by rw [residue_cyclotomicCharacter]; exact b, fun x s α β α' β' hs hn e1 e2 => ?_⟩
    rw [residue_cyclotomicCharacter]
    exact c x s α β α' β' ⟨hs, hn⟩ e1 e2
end DerivedPatching.W
