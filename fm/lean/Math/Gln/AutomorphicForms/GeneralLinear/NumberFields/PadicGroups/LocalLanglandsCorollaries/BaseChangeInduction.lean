import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.ArtinMapNorm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace TransfersLc
open GeneralLinearForms.Deligne
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes} {v : Pl K} {w : Pl E} {t : K →+* PadicAlgCl p} {t' : E →+* PadicAlgCl p} {R : Family}
theorem wa {n} {π : Irr v n} {γ} : π.Global γ → IsWeaklyAutomorphic γ := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  rintro ⟨_, _, _, c, rfl⟩
  exact ArtinMapAndLocalConstantLaws.weaklyAutomorphic_satake_of_eigen (CuspWhittakerModels.eigen c)
theorem components [AdeleTopologyProperties K] {γ : Sys K} (h : IsWeaklyAutomorphic γ) : ∃ Y σ, Has Y γ ∧ AreComponents (v := v) Y σ := by
  obtain ⟨Y, y, -⟩ := (ArtinMapAndLocalConstantLaws.api K).full γ h
  have C := s_components K (s_model K) (s_coeffs K (s_model K))
  choose V _ π c using fun i => C.ex _ v _ (C.ne _ ((ArtinMapAndLocalConstantLaws.members y).1 i)).choose_spec
  exact ⟨Y, fun i => ⟨⟨V i, π i, GodementJacquetLocalFactors.Model.adm (c i)⟩, (Y.f i).pos, (c i).irr⟩, y, fun i => ⟨_, c i⟩⟩
theorem sum [Footing] [AdeleTopologyProperties K] {L a} {ε : Constants} {par : Map v t} (H : Ctx L R a ε par) {Y γ σ} (h : Has Y γ) (c : AreComponents Y σ) (g : CompletionLanglandsSubgroup t) : ∑ i, par (σ i) g = R t γ g :=
  ((s_rules H.set).sum Y γ g h).symm ▸ Finset.sum_congr rfl fun i _ => congrFun (H.built.global.compatible (σ i) _ ⟨_, _, _, (c i).choose_spec, rfl⟩) g
theorem induced [Algebra K E] (L : Laws R) (ht : t'.comp (algebraMap K E) = t) (hv : PlaceOf t v) (hw : PlaceOf t' w) (one : ∀ w' : Pl E, w'.under (𝓞 K) = v → w' = w) {δ} (h : IsWeaklyAutomorphic δ) (k : GoodFieldModel.IsGoodFieldOrRankOne δ) (g : CompletionLanglandsSubgroup t) :
    ∑ s : E →+* PadicAlgCl p with s.comp (algebraMap K E) = t ∧ g.1 ∈ CompletionLanglandsSubgroup s, R s δ g = Automorphic.ind (H := (CompletionLanglandsSubgroup t').subgroupOf (CompletionLanglandsSubgroup t)) (fun g => R t' δ g.1.1) g := by
  let _ : MulAction (CompletionLanglandsSubgroup t) (E →+* PadicAlgCl p) := .compHom _ ((MonoidHom.fst _ _).comp (CompletionLanglandsSubgroup t).subtype)
  rw [show (CompletionLanglandsSubgroup t').subgroupOf (CompletionLanglandsSubgroup t) = MulAction.stabilizer (CompletionLanglandsSubgroup t) t' from Subgroup.ext fun g => EmbeddingsAndPlaces₂.mem_embeddingStabilizer_iff_smul_eq (t := t') (g := g.1),
    InducedClassFunctions.ind_orbit t' (φ := fun y (g : CompletionLanglandsSubgroup t) => R y δ g) fun g y x _ => (LocalArtinMap₄.lawsAt L y).moved _ g x h k]
  refine (finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun y => and_congr_left fun _ => ?_)).symm
  rw [Finset.coe_filter, Set.mem_ofPred, EmbeddingsAndPlaces₂.mem_embeddingStabilizer_iff_smul_eq]
  subst ht
  refine ⟨fun ⟨⟨g, a⟩, b⟩ => ⟨Finset.mem_univ _, a ▸ RingHom.ext fun x => WeilGroupSubfields.mem_weil.1 g.2 x, b⟩, fun ⟨_, a, b⟩ => ⟨?_, b⟩⟩
  obtain ⟨u, hu⟩ := PlaceOfEmbedding₆.place y
  obtain rfl := one u (WeilGroupSubfields.place_unique (HeckeCharacterForms.under hu a) hv)
  obtain ⟨g, rfl⟩ := WeilGroupSubfields.conjugate hw hu
  exact ⟨⟨(g, 1), WeilGroupSubfields.mem_weil.2 fun x => RingHom.congr_fun a x⟩, rfl⟩
end TransfersLc

open TransfersLc in
theorem c_transfers [Footing] : Transfers := by
  intro K E _ _ _ _ _ p t t' v w a a' ε par par' k k' ht l l'
  have := Main.Top.s_Ra_adelesLocallyCompact K
  have := Main.Top.s_Ra_adelesLocallyCompact E
  obtain ⟨R, laws⟩ := Deligne.s_laws
  obtain ⟨L, H⟩ := Ctx.ex k laws l
  obtain ⟨L', H'⟩ := Ctx.ex k' laws l'
  have A := ((laws.2.choose_spec K).1 k).1
  refine ⟨ht ▸ Subgroup.comap_mono (Deligne.WeilGroupSubfields.weil_le t' _), fun n π γ G => ?_, fun one n π δ G => ?_, ?_⟩
  · obtain ⟨b, c, -⟩ := A.baseChange E k' γ (wa G)
    refine ⟨components b, fun Y σ y s g g' e => ?_⟩
    subst ht
    exact (TransfersLc.sum H' y s g').trans ((c p t' _ g'.2).trans ((congrArg _ e.symm).trans (congrFun (H.built.global.compatible π γ G) g).symm))
  · obtain ⟨b, c, -⟩ := A.induction E δ (wa G) (.inl k')
    refine ⟨components b, fun Y σ y s => funext fun g => ?_⟩
    rw [Finset.sum_apply, TransfersLc.sum H y s, show par' π = _ from H'.built.global.compatible π δ G]
    exact (c p t _ g.2).trans (induced laws ht l.artin.1 l'.artin.1 one (wa G) (.inl k') g)
  · rintro ι ι' u ⟨_, m⟩ c c' h h' rfl
    exact TransfersLc.norm ht l.artin l'.artin u m c c' h h'

end GeneralLinearForms.LocalBijection
