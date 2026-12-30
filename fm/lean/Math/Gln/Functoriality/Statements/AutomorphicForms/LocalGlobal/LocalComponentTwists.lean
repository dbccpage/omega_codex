import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FrobeniusReciprocity
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace WeilDeligneDictionary
namespace LocalComponentParameter
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem irr_rp_good {x : LF} {n : ℕ} (τ : Irr x n) : τ.rp.Good := by
  obtain ⟨⟨y, hy⟩, h⟩ := (LiftingRingComputation.irr_iff τ.π).1 τ.irr
  exact ⟨τ.smooth, ⟨⟨y, 0, hy⟩⟩, h⟩
theorem c_eq {v : AdelicSymplecticBasics.Pl k} {w : AdelicSymplecticBasics.Pl K} {c c' : AdelicSymplecticBasics.Fv k v ≃+* AdelicSymplecticBasics.Fv K w} (h : Continuous c) (h' : Continuous c')
    (e : ∀ a : k, c (AdelicSymplecticBasics.toV v a) = c' (AdelicSymplecticBasics.toV v a)) : c = c' :=
  DFunLike.coe_injective ((SymplecticTransfer.denseRange_toCompletion₃ v).equalizer h h' (funext e))
theorem repIso_pull {v : AdelicSymplecticBasics.Pl k} {w : AdelicSymplecticBasics.Pl K} {n : ℕ} (c : AdelicSymplecticBasics.Fv k v ≃+* AdelicSymplecticBasics.Fv K w) {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)}
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c ρ) (AutomorphicRepresentationsGL.Ld.pull c ρ') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g y => he _ y⟩
theorem rec_iso (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) {n : ℕ} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (h : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    AutomorphicRepresentationsGL.rec' x _ ρ = AutomorphicRepresentationsGL.rec' x _ ρ' :=
  LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.ri ((LocalCoefficients.recs S).1 x) h e
theorem rec_conj (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {σ : k ≃+* K} {n : ℕ} {π' : AutomorphicRepresentationsGL.Cusp k (Fin n)} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {v : RamanujanSelberg.Pl K}
    (τ : Irr (lf v) n) (hc : AutomorphicRepresentationsGL.IsConj σ π' π) (hτ : AutomorphicRepresentationsGL.IsIsomorphicRep τ.rp (π.loc v)) (P : WeilDeligneTheory.Pt) (h : P = ptOf σ v)
    (c : P.K ≃+* (lf v).K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c)
    (E : ∀ (a : P.k) (b : k), (a : Qb) = b → c (algebraMap _ _ a) = algebraMap K (lf v).K (σ b)) :
    (h ▸ AutomorphicRepresentationsGL.rec' P _ (AutomorphicRepresentationsGL.Ld.pull c τ.rp) : WeilDeligneTheory.Par (ptOf σ v)) = π'.par (ptOf σ v) := by
  subst h
  obtain ⟨c0, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (AutomorphicRepresentationsGL.plE σ v) v hc (AutomorphicRepresentationsGL.over_placeTransport σ v)
  obtain rfl : c = c0 := c_eq tp.cont c1.continuous fun a => (E a a rfl).trans (c2 a).symm
  have I : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c (π.loc v)) (π'.loc (AutomorphicRepresentationsGL.plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (AutomorphicRepresentationsGL.plE σ v)).2.2.1 _ c3
  exact (rec_iso S _ (tp.good (irr_rp_good τ)) (repIso_pull c hτ)).trans (rec_iso S _ c3.1 I)
theorem dim_par (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) : parameterDim (π.par x) = n := by
  exact (((LocalCoefficients.recs S).1 x).dim (Fin n) (π.loc x.v) (LocalHarmonicAnalysis.locAll.1 x.k n π x.v).1.1).trans (Fintype.card_fin n)
theorem twistParameter_zero {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : AutomorphicRepresentationsGL.Lc.twP 0 φ = φ := by
  refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id _)
  simp [AutomorphicRepresentationsGL.Lc.tw1, AutomorphicRepresentationsGL.Lc.twistIrr_zero]
  rfl
theorem tw_par (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) (t : ℝ) :
    (π.twAbs t).par x = shift t (π.par x) := by
  have L := LocalHarmonicAnalysis.locAll.1 x.k n π x.v
  have L' := LocalHarmonicAnalysis.locAll.1 x.k n (π.twAbs t) x.v
  have T := L.2.2.2.2.1 t
  have I : AutomorphicRepresentationsGL.IsIsomorphicRep ((π.loc x.v).tw t) ((π.twAbs t).loc x.v) := L'.2.2.1 _ T
  have e := AutomorphicRepresentationsGL.Lc.twistParameter_real_add (x := x) t 0 (π.par x)
  rw [add_zero, twistParameter_zero] at e
  refine ((rec_iso S x T.1 I).symm.trans ?_).trans e
  exact AutomorphicRepresentationsGL.Lc.rec_tw LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP S) L.1.1 t
end LocalComponentParameter
end WeilDeligneDictionary
