import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.InducedRank
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_ranks
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem img {L : Type} [Field L] [CharZero L] (i : DworkFamily.St.Qb →+* L) (σ : L ≃+* L) :
    ∃ g : DworkFamily.St.AbsGaloisRat, ∀ z, i (g z) = σ (i z) := by
  letI : Algebra DworkFamily.St.Qb L := i.toAlgebra
  haveI : IsScalarTower ℚ DworkFamily.St.Qb L := IsScalarTower.of_algebraMap_eq fun q => by
    simp [eq_ratCast]
  let s : L ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := σ) fun q => by simp [eq_ratCast]
  exact ⟨s.restrictNormal DworkFamily.St.Qb, fun z => AlgEquiv.restrictNormal_commutes s DworkFamily.St.Qb z⟩

theorem ext_emb (F : DworkFamily.St.Fld) [NumberField F] {L : Type} [Field L] [IsAlgClosed L] (f : F →+* L) :
    ∃ i : DworkFamily.St.Qb →+* L, ∀ a : F, i a = f a := by
  letI : Algebra F L := f.toAlgebra
  haveI : Algebra.IsAlgebraic F DworkFamily.St.Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := F) (A := DworkFamily.St.Qb)
  exact ⟨(IsAlgClosed.lift : DworkFamily.St.Qb →ₐ[F] L).toRingHom, fun a => AlgHom.commutes _ a⟩

theorem iso_cast (hL : LocalCorrespondence.LLC) {x : LocalCorrespondence.LF} {n m : ℕ} (U : WD x n) (V : WD x m) (h : n = m) (hU : U.N = 0) (hV : V.N = 0)
    (ht : U.tr = V.tr) : (h ▸ U : WD x m).Iso V := by
  subst h
  obtain ⟨_, g, hg⟩ := ((ArtinGalois.EL.weilRepFirstReduction_holds hL) x).1 n n V U ht.symm
  exact ⟨g, by rw [hU, hV]; simp, hg⟩

theorem artin (hL : LocalCorrespondence.LLC) (F : DworkFamily.St.Fld) [NumberField F] (n : ℕ) (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ) (A A' : Fam F)
    (hA : OfArtin F ρ A) (hA' : OfArtin F ρ A') : IsLocallyIsomorphicFamily A A' := by
  obtain ⟨hn, hf, hr, hc⟩ := hA
  obtain ⟨hn', hf', hr', hc'⟩ := hA'
  refine ⟨⟨?_, ?_⟩, hn.trans hn'.symm, fun v => ?_⟩
  · funext w hw
    obtain ⟨j, hj⟩ := ext_emb F w.embedding
    obtain ⟨c, hc0⟩ := img j (starRingAut : ℂ ≃+* ℂ)
    have hjc : ∀ z, j (c z) = star (j z) := hc0
    have hcF : c ∈ DworkFamily.St.Gal F := by
      intro a
      apply j.injective
      show j (c (a : DworkFamily.St.Qb)) = j (a : DworkFamily.St.Qb)
      rw [hjc, hj]
      exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 hw) a
    have hjw : w = InfinitePlace.mk (j.comp (algebraMap F DworkFamily.St.Qb)) := by
      rw [show j.comp (algebraMap F DworkFamily.St.Qb) = w.embedding from RingHom.ext hj, InfinitePlace.mk_embedding]
    rw [hr w hw c j hcF hjc hjw, hr' w hw c j hcF hjc hjw]
  · funext w hw
    rw [hc w hw, hc' w hw]
  · obtain ⟨i, hi⟩ := ext_emb F ((algebraMap (lf v).K (lf v).Kb).comp (algebraMap F (lf v).K))
    have hov : RegularReciprocity.St.Over v i := hi
    apply iso_cast hL _ _ _ (hf v i hov).1 (hf' v i hov).1
    funext w
    obtain ⟨g, hg⟩ := img i w.1.1.toRingEquiv
    rw [(hf v i hov).2 w g hg, (hf' v i hov).2 w g hg]

end ArtinGaloisProofs.e_ranks

open ArtinGalois.Par in
theorem ArtinGalois.FamilyRanksAndTraces.nRanks_holds : ArtinGalois.FamilyRanksAndTraces.NRanks := by
  intro hL
  refine ⟨?_, ?_, fun x k n d U z V h => ArtinGaloisProofs.e_ranks.tr_sum h, fun x n m l U V T h => ArtinGaloisProofs.e_ranks.trace_of_isTensor h,
    fun x n U V h w => ArtinGaloisProofs.e_ranks.tr_dual h w, fun F _ n ρ A A' _ hA hA' => ArtinGaloisProofs.e_ranks.artin hL F n ρ A A' hA hA'⟩
  · intro F K _ _ _ _ _ φ' φ h
    exact ArtinGaloisProofs.e_ranks.ind_n φ' φ h
  · intro F _ _ φ ψ η
    obtain ⟨v⟩ : Nonempty (RamanujanSelberg.Pl F) := inferInstance
    refine ⟨fun h => (h.1 v).1, fun h => ?_⟩
    rw [(h.1 v).1]
    simp
