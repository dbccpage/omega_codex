import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.ComplexTorus
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.ProductIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateTorusFrobenius
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B)

theorem twc_eq_ite_of_isU (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e) (h : RamanujanSelberg.G D.K D.N)
    (ι : D.K →+* ℂ) (w : AutomorphicRepresentationsGL.CP D.K) (hw : w.1 = InfinitePlace.mk ι) (hU : IsUnitaryElement₂ ((e h).1.2 w)) :
    twistedInfiniteCoordinate D j ι h = if (Phi D j ι ↔ w.1.embedding = ι) then (e h).1.2 w else cjG ((e h).1.2 w) := by
  rw [twistedComponent_eq_ite₂ D j e he h ι w hw]
  by_cases p : Phi D j ι <;> by_cases q : w.1.embedding = ι <;> simp [p, q, theta_eq_conjGL_of_isUnitaryElement hU, theta_conjGL_of_isUnitaryElement hU]

theorem embedding_mk_eq_conjEmbedding_iff (ι : D.K →+* ℂ) : (InfinitePlace.mk ι).embedding = cj D ι ↔ ¬ (InfinitePlace.mk ι).embedding = ι := by
  rcases emb_cases D ι with h | h
  · rw [h]; constructor
    · intro h'; exact absurd h'.symm (conjEmbedding_ne_self₃ D ι)
    · intro h'; exact absurd rfl h'
  · rw [h]; exact ⟨fun _ => conjEmbedding_ne_self₃ D ι, fun _ => rfl⟩

theorem stab (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (t : AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ) (ht : ∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N)) :
    InUnitaryCompactSubgroup D (fun ι => twistedInfiniteCoordinate D j ι (e.symm (tC t))) ∧
      IsInfK D j (fun ι => twistedInfiniteCoordinate D j ι (e.symm (tC t))) (e.symm (tC t)) := by
  refine ⟨fun ι => ?_, symm_fin D e he t, fun ι => rfl⟩
  let w : AutomorphicRepresentationsGL.CP D.K := ⟨InfinitePlace.mk ι, isComplex_mk D ι⟩
  have hT : (e (e.symm (tC t))).1.2 w = t w := by rw [ContinuousMulEquiv.apply_symm_apply]; rfl
  have hU : IsUnitaryElement₂ ((e (e.symm (tC t))).1.2 w) := by rw [hT]; exact isUnitaryElement_of_mem_unitaryGroup (ht w)
  have h1 := twc_eq_ite_of_isU D j e he (e.symm (tC t)) ι w rfl hU
  have h2 := twc_eq_ite_of_isU D j e he (e.symm (tC t)) (cj D ι) w (infinitePlace_mk_conjEmbedding D ι).symm hU
  have hc : (Phi D j (cj D ι) ↔ w.1.embedding = cj D ι) ↔ (Phi D j ι ↔ w.1.embedding = ι) := by
    rw [phi_conjEmbedding_iff_not, embedding_mk_eq_conjEmbedding_iff]; exact not_iff_not
  refine ⟨?_, ?_⟩
  · show twistedInfiniteCoordinate D j (cj D ι) _ = twistedInfiniteCoordinate D j ι _
    rw [h1, h2]
    simp only [hc]
  · show ((twistedInfiniteCoordinate D j ι (e.symm (tC t))) : Matrix (Fin D.N) (Fin D.N) ℂ) ∈ Matrix.unitaryGroup (Fin D.N) ℂ
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, h1]
    split_ifs
    · exact isUnitaryElement_mul_conjTranspose hU
    · exact isUnitaryElement_mul_conjTranspose (isUnitaryElement_conjGL hU)

theorem tor_of (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (h : RamanujanSelberg.G D.K D.N) (hk : InCompactTorus D k) (hh : IsInfK D j k h) (w : AutomorphicRepresentationsGL.CP D.K) :
    IsUnitaryElement₂ ((e h).1.2 w) ∧ ∀ a b, a ≠ b → ((e h).1.2 w).val a b = 0 := by
  let ι : D.K →+* ℂ := if Phi D j (AutomorphicRepresentationsGL.coE w) then AutomorphicRepresentationsGL.coE w else cj D (AutomorphicRepresentationsGL.coE w)
  have hp : Phi D j ι := by
    by_cases p : Phi D j (AutomorphicRepresentationsGL.coE w)
    · simp only [ι, if_pos p]; exact p
    · simp only [ι, if_neg p]; exact (phi_conjEmbedding_iff_not D j _).2 p
  have hm : w.1 = InfinitePlace.mk ι := by
    by_cases p : Phi D j (AutomorphicRepresentationsGL.coE w)
    · simp only [ι, if_pos p, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding]
    · simp only [ι, if_neg p, infinitePlace_mk_conjEmbedding, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding]
  have e1 := twistedComponent_eq_ite₂ D j e he h ι w hm
  rw [hh.2 ι, if_pos hp] at e1
  have hU : IsUnitaryElement₂ (k ι) := by
    have := (hk.1 ι).2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
    exact this
  have hd := hk.2 ι
  split_ifs at e1
  · simp only [id] at e1
    rw [← e1]; exact ⟨hU, hd⟩
  · simp only [id] at e1
    rw [← conjGL_conjGL₆ ((e h).1.2 w), ← e1]
    refine ⟨isUnitaryElement_conjGL hU, fun a b hab => ?_⟩
    rw [conjGL_val_apply₂, hd a b hab, map_zero]

def tg (j : DworkFamily.St.Qb →+* ℂ) (ν : (D.K →+* ℂ) → Fin D.N → ℤ) (w : AutomorphicRepresentationsGL.CP D.K) (a : Fin D.N) : ℤ :=
  if Phi D j (AutomorphicRepresentationsGL.coE w) then (SumPositiveRoots D + ν) (AutomorphicRepresentationsGL.coE w) a else -((SumPositiveRoots D + ν) (cj D (AutomorphicRepresentationsGL.coE w)) a)

theorem prod_eq (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (h : RamanujanSelberg.G D.K D.N) (hk : InCompactTorus D k) (hh : IsInfK D j k h)
    (ν : (D.K →+* ℂ) → Fin D.N → ℤ) :
    (∏ w, chT (tg D j ν w) ((e h).1.2 w)) = CompactTorusCharacter D j (SumPositiveRoots D + ν) k := by
  unfold CompactTorusCharacter
  symm
  refine Finset.prod_bij' (fun ι _ => (⟨InfinitePlace.mk ι, isComplex_mk D ι⟩ : AutomorphicRepresentationsGL.CP D.K))
    (fun w _ => if Phi D j (AutomorphicRepresentationsGL.coE w) then AutomorphicRepresentationsGL.coE w else cj D (AutomorphicRepresentationsGL.coE w))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro w _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases p : Phi D j (AutomorphicRepresentationsGL.coE w)
    · rw [if_pos p]; exact p
    · rw [if_neg p]; exact (phi_conjEmbedding_iff_not D j _).2 p
  · intro ι hι
    have hp : Phi D j ι := (Finset.mem_filter.1 hι).2
    show (if Phi D j (InfinitePlace.mk ι).embedding then (InfinitePlace.mk ι).embedding
      else cj D (InfinitePlace.mk ι).embedding) = ι
    rcases emb_cases D ι with q | q
    · rw [q, if_pos hp]
    · rw [q, if_neg (fun h' => (phi_conjEmbedding_iff_not D j ι).1 h' hp), conjEmbedding_conjEmbedding₅]
  · intro w _
    apply Subtype.ext
    show InfinitePlace.mk (if Phi D j (AutomorphicRepresentationsGL.coE w) then AutomorphicRepresentationsGL.coE w else cj D (AutomorphicRepresentationsGL.coE w)) = w.1
    by_cases p : Phi D j (AutomorphicRepresentationsGL.coE w)
    · rw [if_pos p]; exact InfinitePlace.mk_embedding _
    · rw [if_neg p, infinitePlace_mk_conjEmbedding]; exact InfinitePlace.mk_embedding _
  · intro ι hι
    have hp : Phi D j ι := (Finset.mem_filter.1 hι).2
    set w : AutomorphicRepresentationsGL.CP D.K := ⟨InfinitePlace.mk ι, isComplex_mk D ι⟩ with hwdef
    have hcw : AutomorphicRepresentationsGL.coE w = (InfinitePlace.mk ι).embedding := rfl
    have e1 := twistedComponent_eq_ite₂ D j e he h ι w rfl
    rw [hh.2 ι, if_pos hp] at e1
    obtain ⟨hU, hd⟩ := tor_of D j e he k h hk hh w
    unfold tg chT
    rw [hcw]
    rcases emb_cases D ι with q | q
    · rw [q]
      have e2 : k ι = (e h).1.2 w := by rw [e1, if_pos (show w.1.embedding = ι from q)]; rfl
      rw [e2]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [if_pos hp]
    · have hnp : ¬ Phi D j (cj D ι) := fun h' => ((phi_conjEmbedding_iff_not D j ι).1 h') hp
      have hne : ¬ w.1.embedding = ι := by
        show ¬ (InfinitePlace.mk ι).embedding = ι
        rw [q]; exact conjEmbedding_ne_self₃ D ι
      rw [q]
      have e2 : k ι = cjG ((e h).1.2 w) := by rw [e1, if_neg hne]; rfl
      rw [e2]
      have := prod_conjGL_zpow_eq_torusCharacter_neg hU hd (fun a => (SumPositiveRoots D + ν) ι a)
      unfold chT at this
      rw [this]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [if_neg hnp, conjEmbedding_conjEmbedding₅]

end ArtinGaloisProofs.ConjugateTorusFrobenius
