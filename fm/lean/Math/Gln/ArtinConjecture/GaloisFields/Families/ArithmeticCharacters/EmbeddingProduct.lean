import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.InducingEmbedding
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.ConjugateUnitMap
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.Splitting
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmallPlaceValue
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Data (LieOverSamePlace)

theorem norm_eq_of_local_degree_one {l : ℕ} [Fact l.Prime] {x y : WeilDeligneTheory.Pt} (hl : x.IsLocalExtension y) (hD : y.D = x.D) {j : Qb →+* Ql l}
    {e : x.K →+* Ql l} {e' : y.K →+* Ql l} (h : ClassFieldsTheory.T.Emb x j e) (h' : ClassFieldsTheory.T.Emb y j e') (b : y.K) :
    e (x.nm y b) = e' b := by
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y hl
  let _ := f.toAlgebra
  have d := WeilDeligneTheory.locDeg hl hf
  rw [hD, Subgroup.relIndex_self] at d
  have hb : b ∈ (⊥ : Subalgebra x.K y.K) := by
    rw [Subalgebra.bot_eq_top_of_finrank_eq_one d]; trivial
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hb
  have hnm : x.nm y (algebraMap x.K y.K a) = Algebra.norm x.K (algebraMap x.K y.K a) := by
    have e0 : (⟨f, hf⟩ : ∃ f, x.IsExt y f).choose = f := (WeilDeligneTheory.F.ext x y hl).unique (Classical.choose_spec _) hf
    unfold WeilDeligneTheory.Pt.nm
    rw [dif_pos ⟨f, hf⟩, e0]
  rw [hnm, Algebra.norm_algebraMap, d, pow_one]
  refine (WeilDeligneTheory.F.dense_ext (h'.2.1.comp hf.1) h.2.1 (fun c => ?_) a).symm
  show e' (f (algebraMap x.k x.K c)) = e (algebraMap x.k x.K c)
  rw [hf.2 c ⟨(c : Qb), hl.1 c.2⟩ rfl, h'.2.2, h.2.2]

end ArtinGaloisProofs.SmallPlaceValue

namespace ArtinGaloisProofs.SmallPlaceValue
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Data (LieOverSamePlace)

theorem same_k {B : Base} {D : Datum B} (A : F0 D) {P P0 : Ideal Zb} (hP : P.IsMaximal) (hP0 : P0.IsMaximal)
    (hs : LieOverSamePlace A.Gv P A.Pv) (hs0 : LieOverSamePlace A.Gv P0 A.Pv) (hF : P.under (𝓞 D.F) = P0.under (𝓞 D.F)) :
    P.under (𝓞 ↥(D.kF ⊔ A.M)) = P0.under (𝓞 ↥(D.kF ⊔ A.M)) := by
  obtain ⟨_, _, -, -, -, -, hO, -, -⟩ := ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds B D A
  have hO0 := hO P0 hP0 hs0
  have := hP.isPrime
  have := hP0.isPrime
  obtain ⟨τ, hτ, eτ⟩ := CharactersWithLocalConditions.trans_primes D.F P0 P hF.symm
  have hEG : B.E ≤ A.Gv := A.hE.trans A.hGv.1
  have hE : (τ • P0).under (𝓞 B.E) = P0.under (𝓞 B.E) := by
    rw [← eτ]
    exact (ArtinGaloisProofs.ConjugateHodgeTateWeights.same_mono hEG hs).trans (ArtinGaloisProofs.ConjugateHodgeTateWeights.same_mono hEG hs0).symm
  have hτE : τ ∈ Gal B.E := ArtinGaloisProofs.LocalArtinImage.splitE ArtinGalois.Fam.LocalArtinImage.galTrans_holds B P0 hP0 hO0.2 τ hE
  have hτk : τ ∈ Gal D.kF := by
    unfold Datum.kF
    exact ArtinGaloisProofs.ConjugateHodgeTateWeights.mem_sup.2 ⟨hτE, hτ⟩
  have hkF : LieOverSamePlace D.kF P0 P := by
    unfold LieOverSamePlace
    rw [eτ]; exact (ArtinGaloisProofs.LocalUnitMap.under_smul hτk P0).symm
  have hL0 : Lies P0 D.vv := ⟨hP0, (ArtinGaloisProofs.ConjugateHodgeTateWeights.same_mono A.hGv.1 hs0).trans A.hPv.2⟩
  obtain ⟨P', -, -, -, hu⟩ := A.small P0 hL0
  have h1 := hu P hP hkF hs
  have h2 := hu P0 hP0 rfl hs0
  exact h1.symm.trans h2

theorem under_eq_of_emb {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) {P P0 : Ideal Zb}
    (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal) {j σ : Qb →+* Ql p} (hj : DworkFamily.St.Ind j P)
    (hσ : DworkFamily.St.Ind σ P0) (s : v.adicCompletion F →+* Ql p) (hs : Continuous s)
    (hres : s.comp (algebraMap F (v.adicCompletion F)) = σ.comp (algebraMap F Qb)) :
    P.under (𝓞 F) = P0.under (𝓞 F) := by
  let x : WeilDeligneTheory.Pt := ⟨F, inferInstance, v, P, hP, hv⟩
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := x) hj
  obtain ⟨δ, hδ⟩ := LocalCoefficients.Gal.conj_emb he hs
  ext a
  show algebraMap (𝓞 F) Zb a ∈ P ↔ algebraMap (𝓞 F) Zb a ∈ P0
  rw [hj, hσ]
  have e1 : e (algebraMap F x.K (a : F)) = j ((a : F) : Qb) := he.2.2 (a : F)
  have e2 := hδ (algebraMap F x.K (a : F))
  have e3 := RingHom.congr_fun hres (a : F)
  have h1 : ‖j ((a : F) : Qb)‖ = ‖σ ((a : F) : Qb)‖ := by
    rw [← e1, ← DworkFamily.St.norm_gal δ, ← e2]
    exact congrArg norm e3
  exact Iff.of_eq (congrArg (· < (1 : ℝ)) h1)

theorem finprod_embeddings_indicator {B : Base} {D : Datum B} (v : RamanujanSelberg.Pl D.F) (τ0 : D.F →+* Ql B.p) (m : (D.F →+* Ql B.p) → ℕ)
    (hm : ∀ τ, m τ = if τ = τ0 then 1 else 0) (X : v.adicCompletion D.F) :
    (∃ s : Emb (D := D) v, s.res = τ0 ∧
      ∏ᶠ σ : Emb (D := D) v, σ.1 X ^ (-(m σ.res : ℤ)) = (s.1 X)⁻¹) ∨
    ((∀ s : Emb (D := D) v, s.res ≠ τ0) ∧ ∏ᶠ σ : Emb (D := D) v, σ.1 X ^ (-(m σ.res : ℤ)) = 1) := by
  by_cases hex : ∃ s : Emb (D := D) v, s.res = τ0
  · obtain ⟨s, hs⟩ := hex
    left
    refine ⟨s, hs, ?_⟩
    rw [finprod_eq_single _ s (fun σ hσ => ?_)]
    · rw [hm, if_pos hs]; simp
    · have hne : σ.res ≠ τ0 := fun h => hσ (Subtype.ext (RingHom.ext (WeilDeligneTheory.F.dense_ext σ.2 s.2
        (fun a => RingHom.congr_fun (h.trans hs.symm) a))))
      rw [hm, if_neg hne]; simp
  · right
    push Not at hex
    exact ⟨hex, finprod_eq_one_of_forall_eq_one fun σ => by rw [hm, if_neg (hex σ)]; simp⟩

end ArtinGaloisProofs.SmallPlaceValue
