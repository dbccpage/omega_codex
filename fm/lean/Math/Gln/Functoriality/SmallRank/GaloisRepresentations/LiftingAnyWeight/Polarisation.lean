import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FiniteOrderCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.LiftingTheoremA
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.SphericalExactWeights

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace HodgeTatePolarisationCM
variable {l n : ℕ} [Fact l.Prime]

lemma two_cm (K : Fld) [NumberField K] [IsCMField K] {g h : G} (hg : g ∈ Gal (kp K)) (hh : h ∈ Gal (kp K))
    (gn : g ∉ Gal K) (hn : h ∉ Gal K) : g * h ∈ Gal K := by
  have i2 := kb.maximalReal_eq_maximalReal K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two K
  have := (Subgroup.mul_mem_iff_of_index_two (H := (Gal K).subgroupOf (Gal (kp K))) i2
    (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)
  exact this

lemma complexConj_not_mem_gal_of_isCMField₂ (K : Fld) [NumberField K] [IsCMField K] {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∉ Gal K := fun m =>
  IsCMField.complexConj_ne_one K (AlgEquiv.ext fun a => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc a).trans (mem_Gal.1 m a a.2)))

theorem pol_cm {K : Fld} [NumberField K] [IsCMField K] {R : Rep n (Ol l)} (rep : IsRep (Gal K) R) (cs : UnitarySimilitudeShimura.IsConjugateSelfDual K R) :
    Pol (kp K) K (eps l) (gen R) := by
  intro s hs hs' g hg
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (M := ℂ) : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcK : c ∉ Gal K := complexConj_not_mem_gal_of_isCMField₂ K ⟨φ, hc⟩
  have hcF : c ∈ Gal (kp K) := kb.conj_mem ⟨φ, hc⟩
  have hh : c⁻¹ * s ∈ Gal K := two_cm K (inv_mem hcF) hs (fun h => hcK (inv_mem_iff.1 h)) hs'
  set h := c⁻¹ * s with hd
  have hg' : h * g * h⁻¹ ∈ Gal K := mul_mem (mul_mem hh hg) (inv_mem hh)
  have t := kc.cyclotomic_pow_mul_trace_conj_eq_trace_inv rep cs (c := c) ⟨φ, hc⟩ hg'
  have e1 : eps l (h * g * h⁻¹) = eps l g := by simpa using GaloisComparison.eps_conj l h⁻¹ g
  have e2 : c * (h * g * h⁻¹) * c⁻¹ = s * g * s⁻¹ := by rw [hd]; group
  have gm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, gen R (a * b) = gen R a * gen R b := fun a ha b hb => by
    simp only [gen, rep.1 a ha b hb, map_mul]
  have e3 : (gen R (h * g * h⁻¹)⁻¹).val.trace = (gen R g⁻¹).val.trace := by
    rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group, gm _ (mul_mem hh (inv_mem hg)) _ (inv_mem hh),
      gm _ hh _ (inv_mem hg), show gen R h⁻¹ = (gen R h)⁻¹ from kc.gen_inv' rep hh, Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  rw [e1, e2, e3] at t
  exact t

theorem polarised_of_attached (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} (hn : 0 < n) (conjSelfDual₂ : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (aR : IsAttachedHalfExponent π ι (hf n) R) (sR : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) :
    Pol (kp K) K (eps l) (gen R) := by
  obtain ⟨un, _, cs⟩ := conjSelfDual₂
  have rc : π.IsRegularAlgebraicConjSelfDual := ⟨ra, cs⟩
  obtain ⟨r, rep, ss, cr, fr⟩ := hW K l ι n π hn rc
  have att : IsAttachedHalfExponent π ι (hf n) r := by
    obtain ⟨B, hB⟩ := ka.sph_AE π
    refine ⟨rep, B ∪ {l}, fun P m o => ?_⟩
    have o1 : Off B P := fun p a => o p (by simp [a])
    have o3 : (l : Zb) ∉ P := o l (by simp) Fact.out
    have sp := hB P m o1
    obtain ⟨_, s⟩ := id sp
    have F := fr _ (DescentStepTower.ovr P m) (fun h => o3 ((kc.mem_pt l m).1 h)) s
    exact ⟨sp, F.1, fun φ hφ => (F.2 φ hφ).trans (HalfExponentFrobenius.hp_HP hn π P m)⟩
  obtain ⟨r₁, -, f₁⟩ := HalfExponentFrobenius.isAttachedHalfExponent_iff_hasFr.1 att
  obtain ⟨r₂, -, f₂⟩ := HalfExponentFrobenius.isAttachedHalfExponent_iff_hasFr.1 aR
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev ka.cheb n l K ι (gen r) (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r₁) (AutomorphicRepresentationsGL.isRep_genericFibre r₂) ss sR f₁ f₂
  have trc : ∀ g ∈ Gal K, (gen R g).val.trace = (gen r g).val.trace := fun g hg => by
    rw [hX g hg, Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  intro s hs sn g hg
  have hc : s * g * s⁻¹ ∈ Gal K := by
    have := two_cm K (mul_mem hs (Gal_anti (show kp K ≤ K from kb.maximalReal_eq_maximalReal K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K) hg)) (inv_mem hs)
      (fun z => sn (by simpa using mul_mem z (inv_mem hg))) (fun z => sn (by simpa using inv_mem z))
    exact this
  rw [trc _ hc, trc _ (inv_mem hg)]
  exact pol_cm rep cr s hs sn g hg

theorem liftingHypotheses_self (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {r : Rep n (Ol l)} (hn : 0 < n) (conjSelfDual₂ : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (att : IsAttachedHalfExponent π ι (hf n) r) (big : Big K (red r)) :
    IsPolarisedLift K r r :=
  { rep := att.1
    pol := polarised_of_attached hW hn conjSelfDual₂ ra att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (big.1.mono inf_le_left)))
    iso := .refl _ _
    ae := by
      obtain ⟨-, B, h⟩ := att
      exact ⟨B, fun P m o => (h P m o).2.1⟩
    big := big }

lemma ht_eq {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {wt : (K →+* ℂ) → Fin n → ℤ}
    (w : π.Wt wt) {h : HodgeTateWeightFamily l} (i : InfinityTypeMatchesHodgeTate ι π h) (j : Qb →+* Ql l) :
    h j = Finset.univ.val.map fun i : Fin n => wt (ι.toRingHom.comp (j.comp (algebraMap K Qb))) i + (n - 1 - i.val : ℕ) := by
  have e := i (ι.toRingHom.comp j)
  have e2 : ι.symm.toRingHom.comp (ι.toRingHom.comp j) = j := by ext x; simp
  rw [e2, (w _).2] at e
  refine Multiset.map_injective (f := fun x : ℤ => ((n : ℂ) - 1) / 2 - x) (fun a b hab => by simpa using hab) ?_
  rw [← e, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  have ha := a.2
  have c : ((n - 1 - a.val : ℕ) : ℂ) = (n : ℂ) - 1 - a.val := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]
  push_cast
  rw [c]
  have : (ι.toRingHom.comp j).comp (algebraMap K Qb) = ι.toRingHom.comp (j.comp (algebraMap K Qb)) := rfl
  simp only [rsC, this]
  ring

end HodgeTatePolarisationCM
end AutomorphyLifting.X
