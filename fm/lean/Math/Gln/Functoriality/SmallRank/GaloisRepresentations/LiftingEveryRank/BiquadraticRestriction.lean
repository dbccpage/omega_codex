import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
namespace GaloisAscentSplitSquares
variable {l n : ℕ} [Fact l.Prime]

lemma conj_not {F : Fld} [NumberField F] [IsCMField F] {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∉ Gal F := fun m => by
  obtain ⟨φ, hφ⟩ := hc
  refine IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap F Qb)) ?_
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have := hφ (x : Qb)
  rw [mem_Gal.1 m x x.2] at this
  exact this.symm

lemma pol_up {F K : Fld} [NumberField F] [IsCMField F] (hK : Fd K) (h : F ≤ K) {A : Type} [CommRing A]
    {e : G → A} {r : Rep n A} (hp : Pol (kp F) F e r) : Pol (kp K) K e r := by
  intro s hs sn g hg
  refine hp s (Gal_anti (DworkFamily.BrauerDescentCMFields.maximalRealSubfield_mono₂ h) hs) (fun m => ?_) g (Gal_anti h hg)
  obtain ⟨c, hc⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have := Gal_anti h (hK.1.two s hs c (DworkFamily.BrauerDescentCMFields.conj_mem hc) sn (hK.1.cx c hc))
  exact conj_not hc (by simpa using mul_mem (inv_mem m) this)

lemma cover {F X : Fld} [NumberField F] (fX : FiniteDimensional ℚ X) (gX : GalOver F X) :
    ∃ B : Finset (AutomorphicTensorProduct.Pl F), ∀ k : Fld, (∀ P hP, (pt F P hP).v ∈ B → loc F P ≤ Gal k) → LinearlyDisjointFromGalois F k X := by
  have ex : ∀ q : G ⧸ Gal X, ∃ v : Finset (AutomorphicTensorProduct.Pl F), ∀ k : Fld, (∀ P hP, (pt F P hP).v ∈ v → loc F P ≤ Gal k) →
      ∀ g ∈ Gal F, (g : G ⧸ Gal X) = q → ∃ h ∈ Gal k, h⁻¹ * g ∈ Gal X := fun q => by
    by_cases hq : ∃ g ∈ Gal F, (g : G ⧸ Gal X) = q
    · obtain ⟨g, hg, e⟩ := hq
      obtain ⟨P, hP, -, -, φ, hφ, m⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F X fX gX g hg ∅ (by simp)
      refine ⟨{(pt F P hP).v}, fun k hk g' _ e' => ⟨φ, hk P hP (Finset.mem_singleton_self _) (LocalLiftingRing.frob_loc inferInstance hP hφ), ?_⟩⟩
      have := mul_mem m (QuotientGroup.eq.1 (e.trans e'.symm))
      simpa [mul_assoc] using this
    · exact ⟨∅, fun _ _ g hg e => (hq ⟨g, hg, e⟩).elim⟩
  choose v hv using ex
  have : Finite (G ⧸ Gal X) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal X)
  have := Fintype.ofFinite (G ⧸ Gal X)
  exact ⟨Finset.univ.biUnion v, fun k hk g hg => hv g k
    (fun P hP m => hk P hP (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m⟩)) g hg rfl⟩

lemma big_up {K : Fld} [NumberField K] {R : Rep n (Ol l)} (hR : IsRep (Gal K) R) (b : Big K (red R)) :
    ∃ B : Finset (AutomorphicTensorProduct.Pl K), ∀ k : Fld, K ≤ k → (∀ P hP, (pt K P hP).v ∈ B → loc K P ≤ Gal k) → Big k (red R) := by
  obtain ⟨N, hN, hNk⟩ := exists_ker' (inferInstance : FiniteDimensional ℚ K) hR
  have := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have f1 : FiniteDimensional ℚ ↥(N ⊔ cyc l) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' f1
  have sub : ∀ g ∈ Gal X, g ∈ Gal K ∧ red R g = 1 := fun g hg =>
    (hNk g).1 (Gal_anti (le_sup_left.trans le) hg)
  obtain ⟨B, hB⟩ := cover (F := K) fX ⟨fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (sub g hg).1 x hx,
    fun g _ h hh => nml g h hh⟩
  refine ⟨B, fun K' hKK hs => ?_⟩
  have hd := hB K' hs
  have e : red R '' (Gal K' ⊓ Gal (cyc l) : Subgroup G) =
      red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, Subgroup.mem_inf.2 ⟨Gal_anti hKK (Subgroup.mem_inf.1 hg).1,
        (Subgroup.mem_inf.1 hg).2⟩, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨h, hh, hx⟩ := hd g hg1
      have hx' := sub _ hx
      have hc : h⁻¹ * g ∈ Gal (cyc l) := Gal_anti (le_sup_right.trans le) hx
      refine ⟨h, Subgroup.mem_inf.2 ⟨hh, ?_⟩, ?_⟩
      · have := mul_mem hg2 (inv_mem hc)
        simpa [mul_assoc] using this
      · have hK' : h ∈ Gal K := Gal_anti hKK hh
        rw [← mul_one (red R h), ← hx'.2, ← hR.1.red _ hK' _ hx'.1]
        simp
  exact ⟨ha.irr_of_sub e.ge b.1, e ▸ b.2.1, fun h z hz => hKK (b.2.2 h z hz)⟩

lemma lf_of_le_of_big {F K : Fld} [NumberField F] [IsCMField F] (hK : Fd K) (h : F ≤ K) {R r : Rep n (Ol l)} (L : IsPolarisedLift F R r)
    (b : Big K (red R)) : IsPolarisedLift K R r := by
  obtain ⟨B, hB⟩ := L.ae
  exact ⟨DworkFamily.BrauerDescentCMFields.isRep_mono (Gal_anti h) L.rep, pol_up hK h L.pol, mm1.iso_mono (Gal_anti h) L.iso,
    ⟨B, fun P hm o => DworkFamily.BrauerDescentCMFields.unram_mono h (hB P hm o)⟩, b⟩

lemma irreducible_of_lf {K : Fld} {R r : Rep n (Ol l)} (L : IsPolarisedLift K R r) : Irr (Gal K) (gen R) ∧ Irr (Gal K) (gen r) :=
  have i : Irr (Gal K) (red R) := DworkFamily.BrauerDescentCMFields.irr_mono inf_le_left L.big.1
  ⟨TensorProductLifting.irr_gen i, TensorProductLifting.irr_gen (mm1.irr_iso L.iso i)⟩
end GaloisAscentSplitSquares
end AutomorphyLifting.E
