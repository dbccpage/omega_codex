import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.WeightEigenfunctions
noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom rankOneBaseCp_iota_eq_zC zC_units_zpow zC_character_ne_zero)
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem action_action_inv (e : X.E) (q : X.Q) : X.κ e (X.κ e⁻¹ q) = q := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
theorem exists_openSubgroup_stabilising (V : Subgroup X.Q) (hV : IsOpen (V : Set X.Q)) :
    ∃ U : OpenSubgroup X.E, ∀ e ∈ U, ∀ q, X.κ e q ∈ V ↔ q ∈ V := by
  let S : Subgroup X.E :=
    { carrier := {e | ∀ q, X.κ e q ∈ V ↔ q ∈ V}
      mul_mem' := fun {a b} ha hb q => by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [map_mul, MulAut.mul_apply, ha, hb]
      one_mem' := fun q => by simp
      inv_mem' := fun {a} ha q => by
        simp only [Set.mem_ofPred_eq] at ha
        rw [← ha (X.κ a⁻¹ q), action_action_inv] }
  have hK : IsCompact (V : Set X.Q) := (V.isClosed_of_isOpen hV).isCompact
  have hc : Continuous fun x : X.E × X.Q => X.κ x.1 x.2 := X.con.2.2
  have A : ∀ᶠ e in 𝓝 (1 : X.E), ∀ q ∈ (V : Set X.Q), X.κ e q ∈ V := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have : X.κ (1 : X.E × X.Q).1 q ∈ V := by simpa using hq
    exact (hc.continuousAt (x := ((1 : X.E), q))).preimage_mem_nhds (hV.mem_nhds (by simpa using hq))
  have B : ∀ᶠ e in 𝓝 (1 : X.E), ∀ q ∈ (V : Set X.Q), X.κ e⁻¹ q ∈ V := by
    have ht : Tendsto (fun e : X.E => e⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_inv.tendsto (1 : X.E))
    exact ht.eventually A
  have hS : (S : Set X.E) ∈ 𝓝 (1 : X.E) := by
    filter_upwards [A, B] with e hA hB
    intro q
    constructor
    · intro h
      have := hB _ h
      rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at this
    · exact hA q
  exact ⟨⟨S, S.isOpen_of_mem_nhds hS⟩, fun e he => he⟩
theorem exists_openSubgroup_stabilising_comp {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) (hs : Continuous s) (V : Subgroup X.Q)
    (hV : IsOpen (V : Set X.Q)) : ∃ U : OpenSubgroup H, ∀ t ∈ U, ∀ q, X.κ (s t) q ∈ V ↔ q ∈ V := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_stabilising V hV
  exact ⟨U.comap s hs, fun t ht q => hU (s t) ht q⟩
theorem action_inv_action (e : X.E) (q : X.Q) : X.κ e⁻¹ (X.κ e q) = q := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
theorem sa_eq_cyclotomic_zpow_smul {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) (V : Subgroup X.Q) (H' : Subgroup (padicInertiaSubgroup p))
    (k : ℤ) (f : X.F) (hf : IsZeroExtendedHom V f) (hk : FreeProPHodgeTateWeights.actionPreservesSubgroup p (X.κ.comp s) H' V) :
    FreeProPHodgeTateWeights.isCyclotomicEigenHom p (X.κ.comp s) V H' k (fun v : V => f v) ↔
      ∀ t : H, (t : padicInertiaSubgroup p) ∈ H' → sa s t f = zC p (cH t : ℤ_[p]) ^ (-k) • f := by
  constructor
  · rintro ⟨-, h⟩ t ht
    funext q
    simp only [sa, Pi.smul_apply, smul_eq_mul]
    have hkq := hk t ht (X.κ (s t)⁻¹ q)
    rw [MonoidHom.comp_apply, action_action_inv] at hkq
    by_cases hq : q ∈ V
    · have hu : X.κ (s t)⁻¹ q ∈ V := hkq.1 hq
      have e := h t ht ⟨_, hu⟩ (by rw [MonoidHom.comp_apply, action_action_inv]; exact hq)
      have e' : f q = zC p (cH t : ℤ_[p]) ^ k * (t.1 • f (X.κ (s t)⁻¹ q)) := by
        have e2 : f (X.κ (s t) (X.κ (s t)⁻¹ q)) = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι
            ((inertiaCyclotomicChar p (t : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) * ((t : padicInertiaSubgroup p) • f (X.κ (s t)⁻¹ q)) := e
        rw [action_action_inv, rankOneBaseCp_iota_eq_zC, zC_units_zpow] at e2
        exact e2
      rw [e', _root_.zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ (zC_character_ne_zero t))]
    · have hu : X.κ (s t)⁻¹ q ∉ V := fun h' => hq (hkq.2 h')
      rw [hf.2.1 _ hu, hf.2.1 _ hq, mul_zero]
      exact smul_zero _
  · intro h
    refine ⟨⟨hf.1.comp continuous_subtype_val, fun u v => hf.2.2 _ u.2 _ v.2⟩, ?_⟩
    intro σ hσ u hu
    have e := congrFun (h σ hσ) (X.κ (s σ) u)
    simp only [sa, Pi.smul_apply, smul_eq_mul, action_inv_action] at e
    show f (X.κ (s σ) u) = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
      ((σ : padicInertiaSubgroup p) • f u)
    have e3 : ((σ : padicInertiaSubgroup p) • f u) = zC p (cH σ : ℤ_[p]) ^ (-k) * f (X.κ (s σ) u) := e
    rw [rankOneBaseCp_iota_eq_zC, zC_units_zpow, e3, _root_.zpow_neg, mul_inv_cancel_left₀ (zpow_ne_zero _ (zC_character_ne_zero σ))]
end ProPGrothendieck.SurfaceGroupOuterActions.K
