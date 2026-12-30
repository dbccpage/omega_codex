import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.CoordinatePermutation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.TangentBasisAtEmbeddings
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section re
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem firstComponent_realVector (Y : RealLieAlgebraCoordinates D j) : Y1 D j (rl D j Y) = Y := by
  funext ι a b
  show ((rl D j Y ι.1 - (rl D j Y (cj D ι.1))ᴴ) a b) / 2 = Y ι a b
  rw [ArtinGaloisProofs.GaloisConjugateCochains.realToLie_conj_eq_neg_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, ArtinGaloisProofs.GaloisConjugateCochains.realToLie_eq_of_cmType D j Y ι.1 ι.2]
  simp

theorem secondComponent_realVector (Y : RealLieAlgebraCoordinates D j) : Y2 D j (rl D j Y) = 0 := by
  funext ι a b
  show ((rl D j Y ι.1 + (rl D j Y (cj D ι.1))ᴴ) a b) / (2 * Complex.I) = 0
  rw [ArtinGaloisProofs.GaloisConjugateCochains.realToLie_conj_eq_neg_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose]
  simp

theorem eq_ext {h1 h2 : RamanujanSelberg.G D.K D.N} (hf : ∀ a b, (h1.val a b).2 = (h2.val a b).2)
    (ht : ∀ ι, Phi D j ι → twistedInfiniteCoordinate D j ι h1 = twistedInfiniteCoordinate D j ι h2) : h1 = h2 := by
  refine Units.ext (Matrix.ext fun p q => ?_)
  rw [ArtinGaloisProofs.GaloisConjugateCochains.eq_pr_fs_sn D (h1.val p q), ArtinGaloisProofs.GaloisConjugateCochains.eq_pr_fs_sn D (h2.val p q)]
  refine ArtinGaloisProofs.GaloisConjugateCochains.adeleMk_congr D ?_ (hf p q)
  funext w
  obtain ⟨ι0, h0, rfl⟩ : ∃ ι0, Phi D j ι0 ∧ InfinitePlace.mk ι0 = w := by
    by_cases h : Phi D j w.embedding
    · exact ⟨_, h, InfinitePlace.mk_embedding w⟩
    · exact ⟨cj D w.embedding, (ArtinGaloisProofs.GaloisConjugateCochains.cmType_conjEmbedding_iff₂ D j _).2 h,
        (InfinitePlace.mk_conjugate_eq w.embedding).trans (InfinitePlace.mk_embedding w)⟩
  have e1 := ht ι0 h0
  rw [ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite, ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite, if_pos h0, if_pos h0] at e1
  have e3 : ArtinGaloisProofs.GaloisConjugateCochains.cI ι0 (h1.val p q) = ArtinGaloisProofs.GaloisConjugateCochains.cI ι0 (h2.val p q) :=
    congrArg (fun M : GL (Fin D.N) ℂ => M.val p q) e1
  exact (ext D ι0).injective e3
end re

theorem exp_reindex {N m : ℕ} (h : N = m) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ (finCongr h) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.reindexAlgEquiv ℂ ℂ (finCongr h) A) := by
  subst h
  simp

theorem exp_conj {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) := by
  refine NormedSpace.map_exp (starRingEnd ℂ).mapMatrix ?_ A
  exact continuous_id.matrix_map Complex.continuous_conj

def sc (s : Bool) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  if s then A else A.map (starRingEnd ℂ)

theorem exp_sc (s : Bool) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    sc s (NormedSpace.exp A) = NormedSpace.exp (sc s A) := by
  cases s
  · exact exp_conj A
  · rfl

theorem sc_smul (s : Bool) {m : ℕ} (t : ℝ) (A : Matrix (Fin m) (Fin m) ℂ) : sc s (t • A) = t • sc s A := by
  cases s
  · ext a b; simp [sc]
  · rfl

section main
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (j : DworkFamily.St.Qb →+* ℂ)

theorem val_ex (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) (t : ℝ) (p : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) :
    ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t p).val =
      NormedSpace.exp (t • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 p) :=
  letI : NormedAlgebra ℚ (Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  (congrFun ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r_ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t) p).trans
    (Pi.coe_exp (𝔸 := fun _ => Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) _ p)

def TangentBasisAtEmbeddings₂ (sg : (D.K →+* ℂ) → Bool) (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) : RealLieAlgebraCoordinates D j := fun ι a b =>
  (Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN.symm)
    (sc (sg ι.1) (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 (plQ ι.1)))) a b

theorem main (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (hι : IsStandardIdentification j M ι) :
    ∃ Yf, IsBasisVectorTransport j M ι Yf := by
  obtain ⟨sg, hsg⟩ := hι.inf
  refine ⟨fun i => rl D j (TangentBasisAtEmbeddings₂ M j sg i), fun i t => ⟨?_, secondComponent_realVector D j _⟩⟩
  rw [firstComponent_realVector]
  set g := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t with hg
  have H := ArtinGaloisProofs.GaloisConjugateCochains.ex_spec D j (t • TangentBasisAtEmbeddings₂ M j sg i)
  refine eq_ext D j (fun a b => ?_) (fun ι' h => ?_)
  · have := congrArg (fun u : FiniteAdelicGL₁₁ D => u.val a b) (hι.fin1 g)
    exact (this.trans Matrix.one_apply).trans (H.1 a b).symm
  · refine Units.ext (((?_ : _ = _)).trans (H.2 ι').symm)
    have e := congrArg Units.val (hsg g ι' h)
    change Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (twistedInfiniteCoordinate D j ι' (ι (g, 1))).val = _ at e
    have e' : Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (twistedInfiniteCoordinate D j ι' (ι (g, 1))).val = sc (sg ι') (g (plQ ι')).val := by
      rw [e]
      cases sg ι' <;> rfl
    erw [val_ex M i t (plQ ι'), exp_sc, sc_smul] at e'
    apply (Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN)).injective
    rw [e', exp_reindex M.hN]
    congr 1
    show _ = Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (rl D j (t • TangentBasisAtEmbeddings₂ M j sg i) ι')
    rw [ArtinGaloisProofs.GaloisConjugateCochains.realToLie_eq_of_cmType D j _ ι' h]
    ext a b
    simp [TangentBasisAtEmbeddings₂]
end main
end ArtinGaloisProofs.TangentBasisAtEmbeddings

theorem ArtinGalois.HarmonicFormComparison.basisVectorTransportExists_holds : ArtinGalois.HarmonicFormComparison.BasisVectorTransportExists := by
  unfold ArtinGalois.HarmonicFormComparison.BasisVectorTransportExists
  intro B D j Uw S A M ι hι
  exact ArtinGaloisProofs.TangentBasisAtEmbeddings.main M j ι hι
