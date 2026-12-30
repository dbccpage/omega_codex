import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open AutomorphicComparison (Rp GLv)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pull)
namespace CuspFormModelComparison
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {σ : k ≃+* K} {n : ℕ}
  {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)}
theorem conj_back (h : IsConj σ π' π) : IsConj σ.symm π π' := (isConj_iff σ.symm).2 (by
  rw [(isConj_iff σ).1 h, ← Submodule.map_comp]
  exact ((congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g =>
    congrArg f (adelicTransport_symm_apply σ.symm g))).trans (Submodule.map_id _)).symm)
theorem conj_unit (h : IsConj σ π' π) : π.Unitary ↔ π'.Unitary :=
  ⟨fun u => RamanujanSelberg.CompletionIsometryTransport.unit_tr σ u ((isConj_iff σ).1 h),
    fun u => RamanujanSelberg.CompletionIsometryTransport.unit_tr σ.symm u ((isConj_iff σ.symm).1 (conj_back h))⟩
theorem conj_twAbs (h : IsConj σ π' π) (z : ℂ) : IsConj σ (π'.twAbs z) (π.twAbs z) := (isConj_iff σ).2 (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, (isConj_iff σ).1 h, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicTransport, idelicNorm_ideleTransport])
theorem both_ways {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ}
    {c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w} {P : Rp (GLv (Fin n) v) → Prop} {Q : Rp (GLv (Fin n) w) → Prop}
    (iP : ∀ ρ ρ', IsIsomorphicRep ρ ρ' → P ρ → P ρ') (iQ : ∀ ρ ρ', IsIsomorphicRep ρ ρ' → Q ρ → Q ρ')
    (a : ∀ ρ, Q ρ → P (pull c ρ)) (b : ∀ ρ, P ρ → Q (pull c.symm ρ)) {ρ : Rp (GLv (Fin n) w)} {ρ' : Rp (GLv (Fin n) v)}
    (I : IsIsomorphicRep (pull c ρ) ρ') : P ρ' ↔ Q ρ :=
  ⟨fun h => iQ _ _ (RamanujanSelberg.CompletionIsometryTransport.pp ρ) (b _ (iP _ _ (AutomorphicRepresentationsGL.Lc.RIso.symm I) h)), fun h => iP _ _ I (a _ h)⟩
open RamanujanSelberg.CompletionIsometryTransport in
theorem conj_sat (h : IsConj σ π' π) (v : Pl K) :
    ((π'.loc (plE σ v)).Sph ↔ (π.loc v).Sph) ∧ satR π' (plE σ v) = satR π v := by
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v h (over_placeTransport σ v)
  have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  refine ⟨both_ways (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I, ?_⟩
  show Classical.epsilon _ = Classical.epsilon _
  congr 1
  funext t
  exact propext (exists_congr fun α => and_congr_left' (both_ways (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
    (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))
end
theorem link (H : AutomorphicHypotheses) {a ε rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
    (σ : k ≃+* K) {n : ℕ} (hn : 0 < n) {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (he : IsAdelicModelComparison e) {ρ : Rep K n} {π : Cusp K (Fin n)}
    {π' : Cusp k (Fin n)} (ho : IsFiniteVectorModuleOf e ρ π) (hc : IsConj σ π' π) : IsRepresentationOfModelCuspForm rec σ ρ π' := by
  obtain ⟨o1, -, o3, o4, o5, o6, -⟩ := H.of K n e he hn ρ π ho
  have G := H.df.ex k K σ
  have R := H.df.rc a ε rec hL k K σ n π' π
  refine ⟨o1, ⟨e, π, he, ho, hc⟩, ?_, fun φ => and_congr (forall_congr' fun v => ?_) (forall_congr' fun τ => ?_),
    fun x => (o4 x).trans (conj_unit (conj_twAbs hc _)), o3.trans (conj_unit hc), fun v a => ?_⟩
  · choose f hf using fun v => (G v n).1 (π'.par (ptOf σ v)) (H.df.dim.1 H.sch (ptOf σ v) n π').1
    choose g hg using fun τ : K →+* ℂ => (H.di.ex k K τ (τ.comp σ.toRingHom) n (famC π')
      (InfinitePlace.isReal_mk_iff.trans ComplexEmbedding.isReal_comp_iff).symm).1 ((H.di.tr k K σ n π' π hc).2 _)
    exact ⟨⟨f, g⟩, hf, hg⟩
  · constructor
    · rintro ⟨τ, t1, t2⟩
      have p := R v τ hc ((o5 v τ.rp ((H.gm.2.2 (lf v) n).2 τ)).1 t1)
      exact ((((G v n).2 _).2 _ p).2.2 _).2 t2
    · intro p
      have gd : (π.loc v).Good := (LocalHarmonicAnalysis.locAll.1 K n π v).1.1
      obtain ⟨τ, t⟩ := (H.gm.2.2 (lf v) n).1 (π.loc v) gd
      have i : IsIsomorphicRep τ.rp (π.loc v) := t ▸ AutomorphicRepresentationsGL.Lc.RIso.refl
      exact ⟨τ, (o5 v τ.rp ((H.gm.2.2 (lf v) n).2 τ)).2 i, ((((G v n).2 _).2 _ (R v τ hc i)).2.2 _).1 p⟩
  · exact H.di.rc H.e0 H.e2 H.of k K σ n e ρ π π' τ _ hn he ho hc
  · rw [o6, (conj_sat hc v).1, (conj_sat hc v).2]
end CuspFormModelComparison
theorem tLc : TLc := fun H a ε rec hL k _ K _ _ σ n => by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  refine ⟨fun ρ hρ => ?_, fun hn π' => ?_⟩
  · obtain ⟨π, ho⟩ := H.dn K n e he ρ hρ
    exact ⟨⟨_, isCusp_map_adelicTransport σ π.2⟩, CuspFormModelComparison.link H hL σ hρ.1 he ho ((isConj_iff σ).2 rfl)⟩
  · let π : Cusp K (Fin n) := ⟨_, isCusp_map_adelicTransport σ.symm π'.2⟩
    have hb : IsConj σ.symm π π' := (isConj_iff σ.symm).2 rfl
    obtain ⟨ρ, ho⟩ := H.up K n e he hn π
    have hc := CuspFormModelComparison.conj_back hb
    rw [RingEquiv.symm_symm] at hc
    exact ⟨ρ, CuspFormModelComparison.link H hL σ hn he ho hc⟩
end AutomorphicRepComparison
end
