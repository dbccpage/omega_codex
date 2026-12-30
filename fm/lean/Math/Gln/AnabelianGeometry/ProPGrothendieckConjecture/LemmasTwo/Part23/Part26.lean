import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part30

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open Subgroup (centralizer)
abbrev closedLevelSubgroup {P E Q E' : Type} [Group P] [Group E] [Group Q] [Group E'] (j : P →* E) (j' : Q →* E') (f : E →* E') : Subgroup P := j'.range.comap (f.comp j)
theorem o2_of (_ : ShrinkingClaim) (nt : CurveGraphClaim) (d2 : D2) (oc : TorsionCentralizers) : O2 := by
  intro p _ P E _ _ _ _ _ _ j κ r hA g n S Y E' _ _ _ j' κ' r' f hA' hO hW ψ t t' hψ ht ht'
  have hO' := hO
  obtain ⟨kr, hM, cf, rf, φ, a, hp, hφ, -⟩ := hO
  obtain ⟨pk, nvD⟩ := ker_orbifold_condition_of_finiteIndexLocalAction Y hA'
  have nvP : OrbifoldSurfaceGroup.NotVirtuallyCommutative P := OrbifoldSurfaceGroup.notVirtuallyCommutative_of_surjective φ hp.1 nvD
  obtain ⟨-, tors, -⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma2_holds p g (n + 1) P r'.ker S φ a hp nvD n.succ_pos
  have nR := o2_nr hA'
  have rr : ∀ x, r x = r' (f x) := fun x => by rw [← rf]; rfl
  have rj : ∀ q, r (j q) = 1 := fun q => DFunLike.congr_fun hA.2.2.2.2.2.2.1 q
  have nV : (closedLevelSubgroup j j' f).Normal := nR.comap _
  have o : IsOpen (closedLevelSubgroup j j' f : Set P) := by
    have c : Continuous fun q => f (j q) := cf.comp hA.2.2.1
    refine (closedLevelSubgroup j j' f).isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [(c.tendsto' 1 1 (by simp)).eventually hA'.2.2.2.2.2.2.2.2.1] with q hq
    exact hq (by rw [← rr, rj])
  have hV : ∀ e q, q ∈ closedLevelSubgroup j j' f → κ e q ∈ closedLevelSubgroup j j' f := fun e q h => by
    show f (j (κ e q)) ∈ j'.range
    rw [image_action_eq_conj_of_localAction hA, map_mul, map_mul, map_inv]; exact nR.conj_mem _ h _
  obtain ⟨h, k, T, ι, γ, θ, hk, hθ, hT, hc⟩ := o2_mk S hM.1 (closedLevelSubgroup j j' f) o
  have pV : Pf (closedLevelSubgroup j j' f) := OrbifoldSurfaceGroup.profinite_of_isOpen_subgroup_torsion _ o
  have axV := o2_ax hA (closedLevelSubgroup j j' f) o hV T.pro (S.pro ⟨_, o⟩)
  have mnV := orbifold_cusp_monodromy_condition hA S nvP hM (closedLevelSubgroup j j' f) o hV T ι γ θ hk hT
  have wlV := hasWeightsZeroOneKilling_open_subgroup hW (closedLevelSubgroup j j' f) o hV
  have ji := hA'.2.2.2.1
  choose lam hl0 using fun v : closedLevelSubgroup j j' f => (v.2 : f (j v.1) ∈ j'.range)
  have hl : ∀ v : closedLevelSubgroup j j' f, j' (lam v) = f (j v.1) := hl0
  have lmul : ∀ x y, lam (x * y) = lam x * lam y := fun x y => ji (by
    rw [map_mul, hl, hl, hl]; show f (j (x.1 * y.1)) = _; rw [map_mul, map_mul])
  have clam : Continuous lam := by
    rw [(hA'.2.2.1.isClosedEmbedding ji).isInducing.continuous_iff, show j' ∘ lam = fun v => f (j v.1) from funext hl]
    exact cf.comp (hA.2.2.1.comp continuous_subtype_val)
  have wm : SubgroupFunctionCondition (o2K κ (closedLevelSubgroup j j' f) hV) r ⊤ 0 fun v => ψ (lam v) := by
    refine ⟨⟨hψ.1.1.comp clam, fun x hx => (hx trivial).elim, fun x _ y _ => ?_⟩, ?_⟩
    · show ψ (lam (x * y)) = _
      rw [lmul]; exact hψ.1.2.2 _ trivial _ trivial
    · filter_upwards [(cf.tendsto' 1 1 (map_one f)).eventually hψ.2] with e he y
      have e1 : lam (o2K κ (closedLevelSubgroup j j' f) hV e y) = κ' (f e) (lam y) := ji (by
        rw [hl, image_action_eq_conj_of_localAction hA', hl]; show f (j (κ e y.1)) = _; rw [image_action_eq_conj_of_localAction hA, map_mul, map_mul, map_inv])
      show ψ (lam (o2K κ (closedLevelSubgroup j j' f) hV e y)) = _
      rw [e1, he, rr]
  have dd := d2 p (closedLevelSubgroup j j' f) E (j.comp (closedLevelSubgroup j j' f).subtype) (o2K κ (closedLevelSubgroup j j' f) hV) r axV h k T mnV wlV (fun v => ψ (lam v))
  have nn := nt p (closedLevelSubgroup j j' f) E (j.comp (closedLevelSubgroup j j' f).subtype) (o2K κ (closedLevelSubgroup j j' f) hV) r axV (fun v => ψ (lam v))
  have c2 : ∀ b b' (w w' : closedLevelSubgroup j j' f), DifferenceIsCoboundary (j.comp (closedLevelSubgroup j j' f).subtype) r (fun v => ψ (lam v))
      ((AssociatedSubgroup (j.comp (closedLevelSubgroup j j' f).subtype) (T.c b (ofAdd 1))).map (MulAut.conj ((j.comp (closedLevelSubgroup j j' f).subtype) w)).toMonoidHom)
      ((AssociatedSubgroup (j.comp (closedLevelSubgroup j j' f).subtype) (T.c b' (ofAdd 1))).map (MulAut.conj ((j.comp (closedLevelSubgroup j j' f).subtype) w')).toMonoidHom) := fun b b' w w' =>
    (nn _ _ wm (nn _ _ wm ((nn _ _ wm (dd b' b wm)).2.2 w)).1).2.2 w'
  have lift : ∀ t, ExtensionElementCondition r' t → ∃ b, ∃ w : closedLevelSubgroup j j' f, ∀ U ∈ 𝓝 (1 : E), ∀ᶠ e' in 𝓝 1, e' ∈ centralizer {t} →
      ∃ e ∈ U, e ∈ (AssociatedSubgroup (j.comp (closedLevelSubgroup j j' f).subtype) (T.c b (ofAdd 1))).map (MulAut.conj ((j.comp (closedLevelSubgroup j j' f).subtype) w)).toMonoidHom ∧ f e = e' := fun t ht => by
    have t1 : t ≠ 1 := fun h => by
      have := ht.2
      rw [h, orderOf_one] at this; exact (Fact.out : p.Prime).one_lt.ne this
    obtain ⟨i, q, s', hs⟩ := tors ⟨t, ht.1⟩ (isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, Subtype.ext (by
      show t ^ p = 1
      rw [← ht.2]; exact pow_orderOf_eq_one t)⟩)
    have et : t = f (j (q * S.c i s' * q⁻¹)) := by
      have := congrArg Subtype.val hs
      rw [hφ] at this; exact this
    obtain ⟨b, rfl, v, hv, τ, hq⟩ := hc i q
    obtain ⟨-, -, -, l4⟩ := oc p P E j κ r hA g n S Y E' j' κ' r' f hA' hO' (ι b) q (ofAdd (θ b)) s' t (fun h => hθ b (ofAdd_eq_one.1 h)) et t1
    refine ⟨b, ⟨v, hv⟩, fun U hU => (l4 U hU).mono fun e' he' m => ?_⟩
    obtain ⟨e, eU, eN, fe⟩ := he' m
    refine ⟨e, eU, o2_nz (closedLevelSubgroup j j' f) (T.c b) ⟨v, hv⟩ ?_, fe⟩
    have cm : S.c (ι b) τ * S.c (ι b) (ofAdd (θ b)) * (S.c (ι b) τ)⁻¹ = S.c (ι b) (ofAdd (θ b)) := by
      rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    have e2 : q * S.c (ι b) (ofAdd (θ b)) * q⁻¹ = v * (T.c b (ofAdd 1) : P) * v⁻¹ := by
      rw [hT, mul_one, hq]
      calc _ = v * γ b * (S.c (ι b) τ * S.c (ι b) (ofAdd (θ b)) * (S.c (ι b) τ)⁻¹) * (γ b)⁻¹ * v⁻¹ := by group
        _ = _ := by rw [cm]; group
    rw [← e2]; exact eN
  obtain ⟨b, w, l₁⟩ := lift t ht
  obtain ⟨b', w', l₂⟩ := lift t' ht'
  exact o2_push hA hA' rf kr (fun v => ψ (lam v)) ψ (fun v y hy => congrArg ψ (ji ((hl v).trans hy.symm))) l₁ l₂ (c2 b b' w w')
end ProPGrothendieck.MotivicMarkedExtensions.W
