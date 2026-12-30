import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
noncomputable section
open NumberField IsDedekindDomain ArtinGalois.Fam.F8B_hk2
open ArtinGaloisProofs.HeckeCharacterExtension₂ (Φ Φ_rat)
namespace ArtinSoluble.X.d9
namespace Norm
variable {K : Type} [Field K] [NumberField K]
theorem det_emb {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (x : Aˣ) :
    (Matrix.GeneralLinearGroup.det (RamanujanSelberg.emb (n := 1) ι (RamanujanSelberg.blockScalarDiagonal 1 x))).1 = 1 + ι (x - 1) := by
  simp [RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal]

theorem ideleComparison_finite (v : RamanujanSelberg.Pl K) (x) : Φ (uF v x) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x := by
  classical
  have e : (uF v x).1 = _ := det_emb _ x
  refine Prod.ext ((congrArg ArtinGaloisProofs.HeckeCharacterExtension₂.e3 (Units.ext ((congrArg Prod.fst e).trans (add_zero _)))).trans (map_one _))
    (Units.ext ((congrArg Prod.snd e).trans (AutomorphicRepresentationsGL.ext_ev fun w => ?_)))
  change 1 + Pi.single (M := fun w : RamanujanSelberg.Pl K => w.adicCompletion K) v (x.1 - 1) w = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 x.1)
  obtain rfl | n := eq_or_ne w v
  · simp [AutomorphicRepresentationsGL.ev_update_self]
  · simp [AutomorphicRepresentationsGL.ev_update_ne n, n]

theorem ideleComparison_complex (w : InfinitePlace K) (hw : w.IsComplex) (z) : Φ (uC w hw z) = AutomorphicRepresentationsGL.iC ⟨w, hw⟩ z := by
  classical
  have e : (uC w hw z).1 = _ := det_emb _ z
  have k (v) : (uC w hw z).1.1 v = 1 + Pi.single (M := fun w : InfinitePlace K => w.Completion) w
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm (z - 1)) v := congrArg (fun a : RamanujanSelberg.Ad K => a.1 v) e
  refine Prod.ext (Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)) (Units.ext ((congrArg Prod.snd e).trans (add_zero _)))
  · change ArtinGaloisProofs.HeckeCharacterExtension₂.eR v ((uC w hw z).1.1 v) = 1
    rw [k, Pi.single_eq_of_ne (InfinitePlace.ne_of_isReal_isComplex v.2 hw), add_zero, map_one]
  · obtain ⟨v, hv⟩ := v
    change InfinitePlace.Completion.ringEquivComplexOfIsComplex hv ((uC w hw z).1.1 v) = _
    rw [k, map_add, map_one]
    obtain rfl | n := eq_or_ne v w
    · rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]; simp [AutomorphicRepresentationsGL.iC]
    · simp [AutomorphicRepresentationsGL.iC, n]

section
variable {F : Type} [Field F] [NumberField F] [Algebra F K]
open WeilDeligneTheory.F in
theorem ex_ext (w : RamanujanSelberg.Pl K) : ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (w.under (𝓞 F))) (LocalCorrespondence.lf w), e.Over := by
  obtain ⟨f, hf⟩ := PlaceLiesOverAlong₂.ex (show PlaceLiesOverAlong₂ (algebraMap F K) (w.under (𝓞 F)) w from rfl)
  let := f.toAlgebra
  have : Module.Finite (FinitePlaceCompletion (w.under (𝓞 F))) (FinitePlaceCompletion w) := hf.fin
  have : Algebra.IsAlgebraic (FinitePlaceCompletion (w.under (𝓞 F))) (FinitePlaceCompletion w) := .of_finite _ _
  have : IsAlgClosure (FinitePlaceCompletion (w.under (𝓞 F))) (AlgebraicClosure (FinitePlaceCompletion w)) := ⟨inferInstance, .trans _ (FinitePlaceCompletion w) _⟩
  let b := IsAlgClosure.equiv (FinitePlaceCompletion (w.under (𝓞 F))) (AlgebraicClosure (FinitePlaceCompletion (w.under (𝓞 F)))) (AlgebraicClosure (FinitePlaceCompletion w))
  exact ⟨⟨f, hf.1, b.toRingEquiv, b.commutes⟩, hf.2⟩

theorem under_eq {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : e.Over) : w.under (𝓞 F) = v := by
  refine HeightOneSpectrum.ext (v.isMaximal.eq_of_le (w.under _).isPrime.ne_top fun a m => ?_).symm
  rw [← FinitePlace.norm_lt_one_iff_mem (K := F), ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at m
  change algebraMap _ (𝓞 K) a ∈ w.asIdeal
  rw [← FinitePlace.norm_lt_one_iff_mem (K := K), ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  exact ((e.cont.tendsto' 0 0 (map_zero _)).comp m).congr fun n => (map_pow e.f _ n).trans (congrArg (· ^ n) (he a))
end

open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.B in
theorem val_norm {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] {h : K ≤ K'} {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K'} (hw : w ∈ placesOver₅ h v) {f : ℕ}
    (q : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f) (b) : WeilDeligneTheory.F.od (localNormAtPlace h v w b) = f * WeilDeligneTheory.F.od b := by
  refine WeilDeligneTheory.L.ord_localNorm (f := f) (x := mvP (ptV K v) _ (ptV K' w).max (over_of hw)) (y := ptV K' w) ⟨h, rfl⟩
    (Nat.pos_of_ne_zero fun z => w.isPrime.ne_top (by simpa [z] using q)) ?_ (coe_localUnitNorm hw b)
  rw [← over_of hw, ← show (ptV K' w).P.under (𝓞 K') = w.asIdeal from (ptV K' w).ov] at q
  exact q
end Norm
open Norm

theorem ideleNorm_holds : IdeleNormProperties := fun K K' _ _ _ h => by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨N, c, key⟩ : ∃ N : (RamanujanSelberg.Ad K')ˣ →* (RamanujanSelberg.Ad K)ˣ, Continuous N ∧ ∀ a b, N a = b ↔ AutomorphicRepresentationsGL.nmI K (Φ a) = Φ b :=
    ⟨Φ.symm.toMonoidHom.comp ((AutomorphicRepresentationsGL.nmI K).comp Φ.toMonoidHom), Φ.symm.continuous.comp (AutomorphicRepresentationsGL.continuous_relativeIdeleNorm.comp Φ.continuous), fun _ _ => Φ.symm_apply_eq⟩
  refine ⟨N, c, fun u a e => ?_, fun v w ⟨P, _, a, b⟩ => ?_, fun v w e ov => ?_, fun w hw w' hw' z => ?_⟩
  · rw [key, Φ_rat, Φ_rat, AutomorphicRepresentationsGL.relativeIdeleNorm_principal]; exact congrArg _ (Units.ext e.symm)
  · obtain rfl : w.under (𝓞 K) = v := HeightOneSpectrum.ext (show w.asIdeal.under _ = _ by rw [← a, ← b]; rfl)
    exact ex_ext w
  · have o := congrArg HeightOneSpectrum.asIdeal (under_eq e ov)
    have ex : WeilDeligneTheory.F.Ex (algebraMap K K') (v := v) (w := w) e.f := ⟨e.cont, ov⟩
    refine ⟨fun b a q => ?_, fun f q b m vb => ?_⟩
    · rw [key, ideleComparison_finite, ideleComparison_finite, AutomorphicRepresentationsGL.relativeIdeleNorm_localInclusion (AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 o), AutomorphicRepresentationsGL.localNorm_eq ex]; exact congrArg _ (Units.ext q.symm)
    have hw := (WeilDeligneTheory.mem_plOver h v).2 o
    obtain ⟨b, rfl⟩ : IsUnit b := Ne.isUnit fun z => WithZero.exp_ne_zero (vb.symm.trans (by simp [z]))
    have : e.nm b.1 = (ClassFieldsTheory.B.localNormAtPlace h v w b).1 := by rw [ClassFieldsTheory.B.localNormAtPlace, dif_pos hw, (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w, hw⟩).uniq ex]; rfl
    rw [WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂, WithZero.exp_inj] at vb
    refine (congrArg _ this).trans ((WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ _).trans ?_)
    rw [val_norm hw q, ← vb, mul_neg]
  · have := AutomorphicRepresentationsGL.relativeIdeleNorm_embeddingInclusion (K := K) w'.embedding z
    rw [AutomorphicRepresentationsGL.iE, AutomorphicRepresentationsGL.embeddingCases_complex (w := ⟨w', hw'⟩)] at this
    simp only [key, ideleComparison_complex, this]
    exact ⟨fun e => (congrArg (AutomorphicRepresentationsGL.iE · z) e).trans (AutomorphicRepresentationsGL.embeddingCases_complex (w := ⟨w, hw⟩) ..), fun e => (congrArg (AutomorphicRepresentationsGL.iE · z) e).trans (AutomorphicRepresentationsGL.embeddingCases_conj (w := ⟨w, hw⟩) ..)⟩
end ArtinSoluble.X.d9
