import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.MaximalCyclicOrbits
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.InertiaPreservation.ExponentWeight
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.X
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p}

theorem exists_system_dual_pair_first_handle_atEveryPrime (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) : ∃ (h : ℕ) (x : Ix h → Y.Q) (l m : Y.Q → ℂ_[p]), Y.IsSurfaceSystemOf ⊤ x ∧ NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m ∧ sy (l ∘ x) (m ∘ x) = 1 := by
  obtain ⟨h, x, s⟩ := (systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤).1 isOpen_univ
  obtain rfl := ((systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤).2 h x s).1
  obtain ⟨l, a, b⟩ := exists_continuous_hom_comp_eq_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime s (Pi.single (.inl 0) 1)
  obtain ⟨m, c, d⟩ := exists_continuous_hom_comp_eq_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime s (Pi.single (.inr 0) 1)
  exact ⟨_, x, l, m, s, a, c, by rw [b, d]; simp [sy, Pi.single_apply]⟩

theorem actsOnSecondHomologyBy_unique_atEveryPrime {φ : MulAut Y.Q} (c : Continuous φ) {u u' : ℤ_[p]} (a : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) φ u) (b : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) φ u') : u = u' := by
  obtain ⟨h, x, l, m, s, hl, hm, e⟩ := exists_system_dual_pair_first_handle_atEveryPrime Y
  have k := (shapiro_of_systemsCocyclesSecondHomology_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤ h x s).2 φ
  have := (k u c (fun _ => Iff.rfl) a l m hl hm).symm.trans (k u' c (fun _ => Iff.rfl) b l m hl hm)
  rw [e, mul_one, mul_one] at this
  exact zC_injective₃ this

theorem eventually_eq_cyclotomicChar_pow_of_closed_atEveryPrime {E : Type} [Group E] [TopologicalSpace E] [Pf E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} {r : E →* padicAbsGaloisGroup p} (ax : IsFiniteIndexLocalActionAtEveryPrime j κ r) (wg : HasWeightsZeroOneAlong p (κ ·) r Set.univ) (η : E → ℤ_[p]ˣ)
    (h2 : ∀ᶠ e in 𝓝 1, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (η e : ℤ_[p])) : ∃ m ≤ 1, ∀ᶠ e in 𝓝 1, r e ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (r e) ^ m := by
  obtain ⟨hp, pp, cj, ij, cr, ro, rj, hk, nr, -⟩ := ax
  have : T2Space E := t2Space_of_profinite E
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 nr)
  have nj : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨κ e q, hk e q⟩⟩
  obtain ⟨A, eA⟩ : ∃ A : Subgroup E, A = j.range ⊔ V.toSubgroup := ⟨_, rfl⟩
  have hA : ∀ e ∈ A, ∃ q, ∃ v ∈ V.toSubgroup, e = j q * v := fun e he => by
    have h1 : e ∈ (j.range : Set E) * (V.toSubgroup : Set E) := by rw [← Subgroup.normal_mul, ← eA]; exact he
    obtain ⟨_, ⟨q, rfl⟩, v, hv, rfl⟩ := h1
    exact ⟨q, v, hv, rfl⟩
  have oA : IsOpen (A : Set E) := Subgroup.isOpen_mono (H₁ := V.toSubgroup) (eA ▸ le_sup_right) V.isOpen
  have nA : (A : Set E) ∈ 𝓝 1 := oA.mem_nhds A.one_mem
  have rq : ∀ q, r (j q) = 1 := fun q => DFunLike.congr_fun rj q
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hk, MulAut.conj_apply, map_mul, map_mul, map_inv])
  let Z : AcAtEveryPrime Y := { E := E, j := j, κ := κ, pr := r, con := ⟨cj, ij, cr⟩, inn := fun e q => ⟨hk e q, rq q⟩ }
  have lo : Z.Lo A := ⟨A.isClosed_of_isOpen oA, eA ▸ le_sup_left, isOpenMap_of_isOpen_range_of_compact r cr ro _ oA, fun e he o => by
    obtain ⟨q, v, hv, rfl⟩ := hA e he
    have o' : r (j q * v) = 1 := o
    rw [map_mul, rq, one_mul] at o'
    obtain ⟨q', rfl⟩ := interior_subset (hV hv) o'
    exact ⟨q * q', (congrArg κ (map_mul j q q').symm).trans (kj _)⟩⟩
  have we : Z.HasWeightsZeroOne₂ A := MarkedSurfaceGroups.closed_weights_of_weights_atEveryPrime (Z := Z) fun O f c => Submodule.span_mono (by
    rintro ψ ⟨a, b, m, d, e⟩
    exact ⟨a, b, m, d, e.mono fun _ q _ => q trivial⟩) (wg O f c)
  obtain ⟨h, x, l, m, s, hl, hm, lm⟩ := exists_system_dual_pair_first_handle_atEveryPrime Y
  have mul : ∀ e (u : ℤ_[p]), NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) u → ∀ l m : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → sy (l ∘ κ e ∘ x) (m ∘ κ e ∘ x) = zC p u * sy (l ∘ x) (m ∘ x) :=
    fun e u H => (shapiro_of_systemsCocyclesSecondHomology_atEveryPrime systemsCocyclesSecondHomology_holds_atEveryPrime p Y ⊤ h x s).2 (κ e) u (continuous_kappa_apply₂_atEveryPrime (Z := Z) e) (fun _ => Iff.rfl) H
  by_cases w1 : MarkedSurfaceGroups.W1 p Z.κ Z.pr A
  · obtain ⟨U', hU'⟩ := (MarkedSurfaceGroups.h1_holds_atEveryPrime p Y Z A lo we).1.1 w1
    refine ⟨1, le_rfl, ?_⟩
    filter_upwards [h2, U'.mem_nhds_one, nA] with e a b c _
    rw [pow_one]
    exact Units.ext (actsOnSecondHomologyBy_unique_atEveryPrime (continuous_kappa_apply₂_atEveryPrime (Z := Z) e) a (hU' e c b))
  have z : Z.WeightHomSpan₂ A ⊤ 1 ≤ ⊥ := Submodule.span_le.2 fun l ⟨a, b⟩ => by
    by_contra o
    exact w1 ⟨l, ⟨continuousOn_univ.1 a.2.1, fun _ h => (h trivial).elim, fun u _ v _ => by simpa using (a.2.2.2 u trivial v trivial).2⟩, o,
      (MarkedSurfaceGroups.h1_ev_atEveryPrime _).2 (b.imp fun U h e s m u => by simpa using (h e s m u trivial).2)⟩
  have w : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l ∈ Z.WeightHomSpan₂ A ⊤ 0 := fun l h => (sup_le le_rfl (z.trans bot_le) :) (we ⊤ l h)
  obtain ⟨ψ, hψ, ψ', hψ', b0⟩ : ∃ ψ, (NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 ψ ∧ Z.HoldsNearOne A fun e => ∀ u ∈ (⊤ : Subgroup Y.Q), Z.κ e u ∈ (⊤ : Subgroup Y.Q) ∧ ψ (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ 0 * Z.pr e • ψ u) ∧
      ∃ ψ', (NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 ψ' ∧ Z.HoldsNearOne A fun e => ∀ u ∈ (⊤ : Subgroup Y.Q), Z.κ e u ∈ (⊤ : Subgroup Y.Q) ∧ ψ' (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ 0 * Z.pr e • ψ' u) ∧ sy (ψ ∘ x) (ψ' ∘ x) ≠ 0 := by
    by_contra hn
    have hl' := w l hl
    have hm' := w m hm
    let B := (symplecticPairingBilin ℂ_[p] h).compl₁₂ (LinearMap.funLeft ℂ_[p] ℂ_[p] x) (LinearMap.funLeft ℂ_[p] ℂ_[p] x)
    suffices B l m = 0 from one_ne_zero (lm.symm.trans this)
    clear lm hl hm
    induction hl' using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
    | mem l hl =>
    induction hm' using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
    | mem m hm => exact by_contra fun o => hn ⟨l, hl, m, hm, o⟩
  obtain ⟨U1, h1⟩ := hψ.2
  obtain ⟨U2, h3⟩ := hψ'.2
  have key : ∀ᶠ e in 𝓝 1, zC p ((η e * padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) * sy (ψ ∘ x) (ψ' ∘ x) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • sy (ψ ∘ x) (ψ' ∘ x) := by
    filter_upwards [h2, U1.mem_nhds_one, U2.mem_nhds_one, nA] with e a u1 u2 ca
    have e1 : sy (ψ ∘ κ e ∘ x) (ψ' ∘ κ e ∘ x) = r e • sy (ψ ∘ x) (ψ' ∘ x) := by
      simp only [sy, Function.comp, padicAbsGalois_smul_def, map_sum, map_sub, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have q1 := fun u => (h1 e ca u1 u trivial).2
      have q2 := fun u => (h3 e ca u2 u trivial).2
      simp only [pow_zero, one_mul, padicAbsGalois_smul_def] at q1 q2
      rw [show ∀ u, ψ (κ e u) = _ from q1, show ∀ u, ψ' (κ e u) = _ from q2, show ∀ u, ψ (κ e u) = _ from q1, show ∀ u, ψ' (κ e u) = _ from q2]
    rw [← e1, mul e _ a ψ ψ' hψ.1 hψ'.1, Units.val_mul, map_mul]
    ring
  refine ⟨0, zero_le_one, (MarkedSurfaceGroups.eventually_exponent_eq_cyclotomic_on_inertia_atEveryPrime cr ro hp (η := fun e => η e * padicCyclotomicChar (r e)) b0 key).mono fun e a hH => ?_⟩
  rw [pow_zero]
  exact mul_right_cancel ((a hH).trans (one_mul _).symm)

end ProPGrothendieck.MotivicMarkedExtensions.X
