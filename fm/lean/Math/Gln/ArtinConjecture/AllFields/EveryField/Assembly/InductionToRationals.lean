import Gln.ArtinConjecture.AllFields.EveryField.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.ExactTransfer
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.BoundedInduction
open NumberField
namespace ArtinAllFields.EF.Top
open ArtinSoluble.Main.Wide ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
variable (I : Nodes) (P : ∀ (K : DworkFamily.St.Fld) [NumberField K] (σ : RamanujanSelberg.Form K), Sph σ.φ → HasTowerBaseChanges σ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd σ S)
include I P

theorem ind_of_tow {K : DworkFamily.St.Fld} [NumberField K] (t : ∀ σ : RamanujanSelberg.Form K, Sph σ.φ → HasTowerBaseChanges σ) : Inducible K := fun σ s =>
  P K σ s (t σ s)

theorem temperedAt_of_isTotallyComplex (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (p) : TemperedOfBoundedAbovePrime F p := by
  obtain ⟨K, _, _, _, _, e, -⟩ := ArtinGalois.TopJ.nEmb_holds F F
  have tc : IsTotallyComplex K := letI := e.toRingHom.toAlgebra; isTotallyComplex_of_algebra F K
  refine TemperedOfBoundedAbovePrime.congr I.toIn (fun a ε r hL σ ψ hψ b => ?_) e.symm
  obtain ⟨A, w⟩ := ind_of_tow I P (I.base.solC K K (.inl tc)).2 σ (ArtinGaloisProofs.BaseChangeGaloisConductor.sph_of_ofForm hψ)
  have u := (I.base.dict ℚ K).2.2.1 σ A w
  obtain ⟨X, hX⟩ := (I.main.comp a ε r hL ℚ A u.2).1
  replace b := bdd_ind I hL p w hψ hX b
  rw [← temperedAtInfinity_weakInduction_iff I.toIn hL w hψ hX]
  obtain ⟨θ, hθ, fin, re, co⟩ := hX
  simp only [IsTemperedAtInfinity, re, co, LayerTemperedness.forall_sum, Multiset.forall_mem_map_iff, u.1 _, Complex.ofReal_zero, add_zero] at fin ⊢
  have t (i) := temperedAt_of_isTotallyReal I.toIn p a ε r hL _ _ (hθ i) fun v e => by
    obtain rfl : v = p := e
    exact ((I.wdb _).2.2.2.2.2.2 _ _ _ _ _ (fin v)).1 b i
  exact ⟨fun w k i => (t i).1 w k, fun w k i => (t i).2 w k⟩

theorem cyc (F : Type) [Field F] [NumberField F] : ArtinSoluble.Main.Wide.Step F ∧ ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ := by
  refine cyc_of I.toIn (𝒜 := fun _ => True) ⟨fun _ => id⟩ ?_ fun _ _ _ => trivial
  rintro k k' _ _ d s σ η C hd l (t | ⟨e, t⟩)
  · exact I.lent2.ac k k' d s σ η C hd IsTotallyComplex.complexEmbedding_not_isReal
  · exact quad I.toIn k k' d s σ η C hd trivial e t ⟨ℚ, inferInstance, inferInstance, fun p _ => temperedAt_of_isTotallyComplex I P k' p⟩

theorem inducible (K : DworkFamily.St.Fld) [NumberField K] : Inducible K := ind_of_tow I P (cyc I P K).2

theorem exists_temperedAt (F : Type) [Field F] [NumberField F] : ∃ p, TemperedOfBoundedAbovePrime F p := by
  obtain ⟨N, _, _, _, c⟩ : ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra F N), IsCyclotomicExtension {3} F N :=
    ⟨CyclotomicField 3 F, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := IsCyclotomicExtension.isAbelianGalois {3} F N
  have : IsTotallyComplex N := nrRealPlaces_eq_zero_iff.1
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num) (IsCyclotomicExtension.zeta_spec 3 F N))
  exact (Down.exists_splits N).imp fun p sp => Down.tower I.toIn ((I.base.towers F F N).2 (isSolvable_of_comm mul_comm'))
    (fun E => (cyc I P E).1) sp (temperedAt_of_isTotallyComplex I P N p)

theorem weak : Weak := by
  intro F K _ _ h
  let := ArtinGalois.Top.alg h
  have i := inducible I P
  have bc (M : DworkFamily.St.Fld) [NumberField M] : HasWeakBaseChangeFromRat M := I.weakBC (exists_temperedAt I P M).choose_spec (i M)
  have gd (M : DworkFamily.St.Fld) [NumberField M] (σ : RamanujanSelberg.Form M) (s : Sph σ.φ) : Gd σ := ⟨(cyc I P M).2 σ s, fun g h => i M g h.1⟩
  obtain ⟨M, _, le, g⟩ := ArtinGaloisProofs.e_e52.exists_galois F
  have w (σ s) := I.e52 F K M h le (i F) g (i M) (bc F) (bc M) (gd F) σ s (gd K σ s)
  exact ⟨w, I.weakBC (exists_temperedAt I P K).choose_spec w⟩

theorem head : EF.Head := by
  have wk := weak I P
  refine fun a ε r hL F _ _ => ⟨fun N ρ hρ hN irr _ => ?_, fun K _ _ _ => ?_⟩
  · obtain ⟨k, _, _, _, _, e, -⟩ := ArtinGalois.TopJ.nEmb_holds F F
    exact I.sa a ε r hL F k e N (wk.artin I.strongArtinUnderHypothesis k N) N ρ hρ hN irr le_rfl
  obtain ⟨k, k', _, _, le, e, e', c, -⟩ := ArtinGalois.TopJ.nEmb_holds F K
  have hI := exI I.main I.base I.ops I.funGam I.funSum I.e22 I.exactOf I.strongArtinUnderHypothesis I.monomialFactorComparison₂ wk I.ranks k k' le
  have hB := exB I.main I.base I.ops I.funGam I.funSum I.e22 I.exactOf I.strongArtinUnderHypothesis I.monomialFactorComparison₂ wk I.ranks k k' le
  let := ArtinGalois.Top.alg le
  let := e.toRingHom.toAlgebra; let := e.symm.toRingHom.toAlgebra
  let := e'.toRingHom.toAlgebra; let := e'.symm.toRingHom.toAlgebra
  have hc (x : F) : algebraMap K k' (algebraMap F K x) = algebraMap k k' (algebraMap F k x) := Subtype.ext (c x)
  obtain ⟨hi, hb⟩ := I.ib a ε r hL F K fun _ => True
  refine ⟨fun n π x => hi (fun f hf _ => ?_) n π x trivial, fun n π x => hb (fun f hf _ => ?_) n π x trivial⟩
  · exact ArtinGaloisProofs.DegreeOneInductionRestriction.exists_exactInduction_of_fieldIso I.main I.base.dict I.ops e.symm_apply_apply e.apply_symm_apply
      e'.symm_apply_apply e'.apply_symm_apply hc hI f hf
  · exact ArtinGaloisProofs.DegreeOneInductionRestriction.exists_exactBaseChange_of_fieldIso I.main I.base.dict I.ops e.symm_apply_apply e.apply_symm_apply
      e'.symm_apply_apply e'.apply_symm_apply hc hB f hf

end ArtinAllFields.EF.Top
