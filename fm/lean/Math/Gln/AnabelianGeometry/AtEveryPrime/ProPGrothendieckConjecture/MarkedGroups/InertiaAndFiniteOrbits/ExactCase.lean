import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.CompleteCurves
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SurfaceGroupComparison
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.WeightZeroCocycles
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Quotient
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.TateWeights
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs


noncomputable section

namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} {Z : AcAtEveryPrime Y} {A : Subgroup Z.E}

theorem h1_ev_atEveryPrime (R : Z.E → Prop) : (∀ᶠ e in 𝓝 (1 : Z.E), e ∈ (A : Set Z.E) → R e) ↔ Z.HoldsNearOne A R := by
  refine ⟨fun h => ?_, fun ⟨U, h⟩ => mem_of_superset U.mem_nhds_one fun e m a => h e a m⟩
  obtain ⟨O, s, o, m⟩ := mem_nhds_iff.1 h
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨N.toOpenSubgroup, fun e a b => s (n b) a⟩

theorem h1_iso_atEveryPrime (lo : Z.Lo A) (h2 : Z.HoldsNearOne A Z.H2) {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf ⊤ x)
    (l : Y.Q → ℂ_[p]) (hl : l ∈ Z.WeightHomSpan₂ A ⊤ 0) (m : Y.Q → ℂ_[p]) (hm : m ∈ Z.WeightHomSpan₂ A ⊤ 0) : sy (l ∘ x) (m ∘ x) = 0 := by
  let B := (symplecticPairingBilin ℂ_[p] h).compl₁₂ (LinearMap.funLeft ℂ_[p] ℂ_[p] x) (LinearMap.funLeft ℂ_[p] ℂ_[p] x)
  change B l m = 0
  induction hl using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]
  | mem l hl =>
  induction hm using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]
  | mem m hm =>
  change sy (l ∘ x) (m ∘ x) = 0
  obtain ⟨U1, h1⟩ := hl.2
  obtain ⟨U2, h3⟩ := hm.2
  obtain ⟨U3, h4⟩ := h2
  refine (weightSpaceProperties_holds_atEveryPrime p Y Z A lo).1 _ ⟨U1 ⊓ U2 ⊓ U3, fun e he hU u hu => ?_⟩
  rw [hu, ← (shapiro_of_systemsCocyclesSecondHomology_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤ h x hx).2 (Z.κ e) _ (continuous_kappa_apply₂_atEveryPrime e) (fun v => Iff.rfl) (h4 e he hU.2) l m hl.1 hm.1]
  simp only [sy, Function.comp, padicAbsGalois_smul_def, map_sum, map_sub, map_mul, (h1 e he hU.1.1 _ trivial).2, (h3 e he hU.1.2 _ trivial).2, pow_zero, one_mul]

theorem h1_w1_atEveryPrime (lo : Z.Lo A) (we : Z.HasWeightsZeroOne₂ A) (h2 : Z.HoldsNearOne A Z.H2) : W1 p Z.κ Z.pr A := by
  by_contra n
  have z : Z.WeightHomSpan₂ A ⊤ 1 ≤ ⊥ := Submodule.span_le.2 fun l ⟨a, b⟩ => by
    by_contra o
    exact n ⟨l, ⟨continuousOn_univ.1 a.2.1, fun _ h => (h trivial).elim, fun u _ v _ => by simpa using (a.2.2.2 u trivial v trivial).2⟩, o,
      (h1_ev_atEveryPrime _).2 (b.imp fun U h e s m u => by simpa using (h e s m u trivial).2)⟩
  have w : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l ∈ Z.WeightHomSpan₂ A ⊤ 0 := fun l h => (sup_le le_rfl (z.trans bot_le) :) (we ⊤ l h)
  obtain ⟨h, x, s⟩ := (systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤).1 isOpen_univ
  obtain rfl := ((systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤).2 h x s).1
  obtain ⟨l, a, b⟩ := exists_continuous_hom_comp_eq_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime s (Pi.single (.inl 0) 1)
  obtain ⟨m, c, d⟩ := exists_continuous_hom_comp_eq_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime s (Pi.single (.inr 0) 1)
  have := h1_iso_atEveryPrime lo h2 s l (w l a) m (w m c)
  rw [b, d] at this
  simp [sy, Pi.single_apply] at this

theorem h1_ex_atEveryPrime (ex : Z.IsExactOpenImage) (we : Z.HasWeightsZeroOne₂ ⊤) (h : W1 p Z.κ Z.pr (⊤ : Subgroup Z.E) ∨ Z.HoldsNearOne ⊤ fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) : Z.HoldsNearOne ⊤ Z.H2 := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_ker_pr_rangeRestrict_atEveryPrime ex
  obtain ⟨-, c2, d1, d2, d3, d4⟩ := extensionDictionary_holds_atEveryPrime p Y Z φ ex hφ
  have hy : CharacterOnH2FromWeights.HypW p Z.pr.rangeRestrict (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) := ⟨ex.2, continuous_pr_rangeRestrict_atEveryPrime Z, Z.pr.rangeRestrict_surjective, d1, d2, d3.1 we⟩
  have w : CharacterOnH2FromWeights.W1E p Z.pr.rangeRestrict := by
    obtain ⟨ψ, a, b, c⟩ | h := h
    · obtain ⟨U, c⟩ := (h1_ev_atEveryPrime _).1 c
      refine ⟨⊤, fun v => ψ (φ.symm v), U.toSubgroup, isOpen_univ, U.isOpen, fun z => b (funext fun u => by simpa using congrFun z ⟨φ u, trivial⟩),
        ⟨a.1.comp (c2.comp continuous_subtype_val), fun u v => by simpa using a.2.2 _ trivial _ trivial⟩, fun e m u y hy => ⟨trivial, ?_⟩⟩
      obtain rfl : y = φ (Z.κ e (φ.symm u)) := Subtype.ext (by rw [hφ, (Z.inn _ _).1, ← hφ, hy]; simp)
      rw [chi_eq_zC_padicCyclotomicChar]
      simpa using c e trivial m (φ.symm u)
    · refine (CharacterOnH2FromWeights.inertiaChiOnH2Iff_holds_atEveryPrime p Y.odd _ _ _ _ _ _ hy).1.2 ?_
      obtain ⟨A₁, -, l1, l2, -⟩ := exists_le_forall_germActsThrough_atEveryPrime (lo_top_of_ex_atEveryPrime ex) _ h fun q e r m => h2_j_mul_atEveryPrime q e (r (by simpa [(Z.inn 1 q).2] using m))
      refine ⟨A₁.map Z.pr, l1.2.2.1, fun e he m => (d4 e).1 (l2 e ?_ m)⟩
      obtain ⟨a, ha, hae⟩ := he
      have : e * a⁻¹ ∈ Z.pr.ker := by
        have h2 : Z.pr a = Z.pr e := hae
        rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]
      rw [ex.1] at this
      exact (A₁.mul_mem_cancel_right (inv_mem ha)).1 (l1.2.1 this)
  by_cases n : NodalSurfaceGroup.HasNode Z.pr.rangeRestrict
  · obtain ⟨U, o, k⟩ := WeakMarkings.nodeGivesChiOnH2_holds_atEveryPrime p Y.odd _ _ _ _ _ _ hy w n
    exact ⟨⟨U.comap Z.pr, o.preimage Z.con.2.2⟩, fun e _ m => (d4 e).2 (k e m)⟩
  · exact ⟨⊤, fun e _ _ => (d4 e).2 (CharacterOnH2FromWeights.globalChiOnH2FromWeights_holds_atEveryPrime p Y.odd _ _ _ _ _ _ hy w (fun c hc _ h' => n ⟨c, hc, h'⟩) e)⟩

theorem h1_holds_atEveryPrime : H1AtEveryPrime := by
  intro p _ Y Z A lo we
  obtain ⟨Z', ex, l1, l2⟩ := exactQuotientAction_holds_atEveryPrime p Y Z A lo
  have k := fun h => near_second_homology_of_germActsThrough_atEveryPrime l1.2 (h1_ex_atEveryPrime ex (we_of_germActsThrough_atEveryPrime l2.2 we) h)
  refine ⟨⟨fun ⟨ψ, a, b, c⟩ => k (.inl ⟨ψ, a, b, (h1_ev_atEveryPrime _).2 ?_⟩), h1_w1_atEveryPrime lo we⟩, fun h => k (.inr ?_)⟩
  · exact near_relation_of_germActsThrough_atEveryPrime l2.2 (fun σ κ => ∀ u, ψ (κ u) = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) * σ • ψ u) ((h1_ev_atEveryPrime _).1 c)
  · exact near_relation_of_germActsThrough_atEveryPrime l2.2 (fun σ κ => σ ∈ padicInertiaSubgroup p → NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (padicCyclotomicChar σ : ℤ_[p]ˣ)) h

end ProPGrothendieck.MarkedSurfaceGroups
