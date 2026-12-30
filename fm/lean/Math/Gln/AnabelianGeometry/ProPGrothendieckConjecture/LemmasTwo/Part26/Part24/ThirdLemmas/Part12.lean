import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_logForm_of_mem_homClassModule {p : ℕ} [Fact p.Prime] {X : Fr p} {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (O : OpenSubgroup X.P) {E} (h : E ∈ HomClassModule (P := O.toSubgroup) p) : ∃ y ≠ 0, ∀ d : O.toSubgroup, X.T.af d y = ζ ^ (E d).appr 1 • y := by
  have z1 : IsPrimitiveRoot ζ (p ^ 1) := by rwa [pow_one]
  obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 h
  obtain ⟨U, u, j⟩ := g2_op (e := MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (aE a b)) cE 1
  exact exists_ne_zero_resolvent_act_eq_smul X.T O ((g2c z1.1).comp (MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (aE a b))) (Subgroup.isOpen_mono (fun d b => (g2_c1 z1 _).2 ((j d).1 b)) u)
theorem restrictionOfForms_of_lemmas (_ : Z.TowerLayersStatement) (_ : LayerLevelsStatement) (tl : LayersOverTameLayer) (_ : ClassesAndPairing) (_ : CurvesPositiveChar.ReductionBasicStatement) (_ : CurvesPositiveChar.ReductionExists) (_ : CurvesPositiveChar.HS) (_ : CurvesPositiveChar.RiemannRochWithForms) (_ : CurvesPositiveChar.ReductionDivisorsAndGenus) (_ : CurvesPositiveChar.DeckGroupsReduce) : RestrictionOfForms := by
  intro p hp X ζ V z n K N₁ U h Λ ⟨⟨a1, a2⟩, a3⟩
  obtain ⟨iV, tl⟩ := tl p X ζ V z n
  have ci : Continuous (Subgroup.inclusion h) := continuous_inclusion h
  refine ⟨⟨?_, fun E => ⟨fun ⟨F, m, e⟩ => ?_, ?_⟩⟩, ?_⟩
  · rintro _ ⟨F, m, rfl⟩
    exact v4_hc _ ci (a1 m)
  · choose G g using (a3 F m).2.2 (.inl fun d i _ => ⟨E ⟨d, iV i⟩, congrFun e ⟨d, iV i⟩⟩)
    exact ⟨G, (a2 G).1 (by rwa [show (p : ℤ_[p]) • G = F from funext fun d => (g d).symm]), funext fun d => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0) ((g _).symm.trans (congrFun e d))⟩
  · rintro ⟨F, m, rfl⟩ _ ⟨F', m', rfl⟩
    exact cupProductVanishes_comp _ ci ((a2 F).2 m F' m')
  rintro _ ⟨F, m, rfl⟩
  obtain ⟨b1, b2, b3⟩ := a3 F m
  refine ⟨fun g E' e => ⟨fun d => F ⟨_, U.isNormal'.conj_mem _ d.2 g⟩, b1 g _ fun d d' q => congrArg F (Subtype.ext q.symm), funext fun d => (e d ⟨_, V.isNormal'.conj_mem _ d.2 g⟩ rfl).symm⟩,
    fun θ c t d d' e => b2 θ c t _ _ e, fun q d => b3 (q.imp (fun q d i k => q ⟨d, iV i⟩ i k) ?_) _⟩
  rintro ⟨_, ⟨y, y0, a, rfl⟩, l⟩
  obtain ⟨w, w0, b⟩ := exists_logForm_of_mem_homClassModule z U.toOpenSubgroup (a1 m)
  exact ⟨_, ⟨w, w0, b, rfl⟩, by simpa using g2_ad X.gd.1 (valuation_logDeriv_sub_lt_one_of_same_character (tl _ le_rfl).1.1 y0 w0 a fun d => b ⟨d, h d.2⟩) l⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
