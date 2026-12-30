import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.PolynomialRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.CohomologyVanishing

namespace AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights AbsoluteGrothendieck.UniformWeights.Jet
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tw_grp {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (f : H0 → F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hf : Continuous f)
    (hc : ∀ σ τ : H0, f (σ * τ) = f σ * ρ σ (f τ)) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (HK : Subgroup (padicInertiaSubgroup p)) (hHK : IsOpen (HK : Set (padicInertiaSubgroup p))) (hK : actionPreservesSubgroup p ρ HK V) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ H ≤ HK ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → f σ ∈ V := by
  have h1 : f 1 = 1 := by
    have := hc 1 1
    rw [mul_one, map_one, MulAut.one_apply] at this
    exact left_eq_mul.1 this
  let H : Subgroup (padicInertiaSubgroup p) :=
    { carrier := {σ | ∃ h : σ ∈ H0, σ ∈ HK ∧ f ⟨σ, h⟩ ∈ V}
      one_mem' := ⟨H0.one_mem, HK.one_mem, by
        show f 1 ∈ V
        rw [h1]; exact V.one_mem⟩
      mul_mem' := by
        rintro σ τ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
        refine ⟨H0.mul_mem a1 b1, HK.mul_mem a2 b2, ?_⟩
        show f (⟨σ, a1⟩ * ⟨τ, b1⟩) ∈ V
        rw [hc]
        exact V.mul_mem a3 ((hK ⟨σ, a1⟩ a2 _).2 b3)
      inv_mem' := by
        rintro σ ⟨a1, a2, a3⟩
        refine ⟨H0.inv_mem a1, HK.inv_mem a2, ?_⟩
        show f (⟨σ, a1⟩ : H0)⁻¹ ∈ V
        have e := hc ⟨σ, a1⟩ (⟨σ, a1⟩ : H0)⁻¹
        rw [mul_inv_cancel, h1] at e
        refine (hK ⟨σ, a1⟩ a2 _).1 ((V.mul_mem_cancel_left a3).1 ?_)
        rw [← e]; exact V.one_mem }
  refine ⟨H, ?_, fun σ h => h.1, fun σ h => h.2.1, fun σ h => h.2.2⟩
  have e : (H : Set (padicInertiaSubgroup p)) = Subtype.val '' (f ⁻¹' (V : Set F)) ∩ HK := by
    ext σ
    constructor
    · rintro ⟨a1, a2, a3⟩; exact ⟨⟨⟨σ, a1⟩, a3, rfl⟩, a2⟩
    · rintro ⟨⟨τ, a3, rfl⟩, a2⟩; exact ⟨τ.2, a2, a3⟩
  rw [e]
  exact (hH0.isOpenMap_subtype_val _ (hV.preimage hf)).inter hHK

theorem tw_one : TwP p (c1 p) := by
  intro H0 F _ _ _ _ _ _ ρ ρ' f hG hf hc he hJ V hV m φ w hli hφ j
  classical
  choose Hi hHo hH0i hE using fun i => (hφ i).2
  have hhom : ∀ i u v, φ i (u * v) = φ i u + φ i v := fun i => (hE i).1.2
  obtain ⟨HK, hHKo, -, hHK, -⟩ := hG.2.2.2.2.2 V hV
  obtain ⟨H1, h1o, h10, h1K, h1V⟩ := tw_grp p ρ f hG.2.1 hf hc V hV HK hHKo hHK
  set H2 : Subgroup (padicInertiaSubgroup p) := H1 ⊓ ⨅ i, Hi i with hH2
  have h2o : IsOpen (H2 : Set (padicInertiaSubgroup p)) := by
    rw [hH2, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact h1o.inter (isOpen_iInter_of_finite hHo)
  have h20 : H2 ≤ H0 := inf_le_left.trans h10
  have hmem : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ u : F, ρ' σ u ∈ V ↔ u ∈ V := fun σ hσ u => by
    rw [he, V.mul_mem_cancel_right (V.inv_mem (h1V σ hσ)), V.mul_mem_cancel_left (h1V σ hσ)]
    exact hHK σ (h1K hσ) u
  have hE2 : ∀ i, isCyclotomicEigenHom p ρ V H2 (w i) (φ i) := fun i => ⟨(hE i).1, fun σ hσ u h => by
    rw [← (hE i).2 σ (Subgroup.mem_iInf.1 hσ.2 i) u ((hmem σ hσ.1 u).2 u.2),
      ← AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_conj (hhom i) ⟨f σ, h1V σ hσ.1⟩]
    exact congrArg (φ i) (Subtype.ext (he σ u).symm)⟩
  have hα : ∀ i, ∃ y : ℂ_[p], ∀ (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H2),
      φ i ⟨f σ, h1V σ hσ.1⟩ = cyclotomicCharPow p σ (w i) * inertiaRingHom p σ y - y := by
    intro i
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      have := hG.1
      omega
    obtain ⟨y, hy⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.tate_twist_h1_cp_vanishes p H2 (w i)
      (fun σ => if h : σ ∈ H2 then φ i ⟨f ⟨σ, h20 h⟩, h1V _ h.1⟩ else 0) hp3 h2o (hφ i).1
      (by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (H2 : Set (padicInertiaSubgroup p)).domRestrict (fun σ => if h : σ ∈ H2 then φ i ⟨f ⟨σ, h20 h⟩, h1V _ h.1⟩ else 0) =
            fun σ => φ i ⟨f ⟨σ.1, h20 σ.2⟩, h1V _ σ.2.1⟩ := funext fun σ => dif_pos σ.2
        exact e.symm ▸ (hE i).1.1.comp ((hf.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))
      (by
        intro u hu u' hu'
        simp only [dif_pos hu, dif_pos hu', dif_pos (H2.mul_mem hu hu')]
        have hk : ρ ⟨u, h20 hu⟩ (f ⟨u', h20 hu'⟩) ∈ V := (hHK _ (h1K hu.1) _).2 (h1V _ hu'.1)
        have e1 := (hE2 i).2 ⟨u, h20 hu⟩ hu ⟨f ⟨u', h20 hu'⟩, h1V _ hu'.1⟩ hk
        refine Eq.trans ?_ (congrArg (φ i ⟨f ⟨u, h20 hu⟩, h1V _ hu.1⟩ + ·) e1)
        exact (congrArg (φ i) (Subtype.ext (hc ⟨u, h20 hu⟩ ⟨u', h20 hu'⟩))).trans
          (hhom i ⟨_, h1V _ hu.1⟩ ⟨_, hk⟩))
    refine ⟨y, fun σ hσ => ?_⟩
    have := hy σ hσ
    simp only [dif_pos hσ] at this
    exact this
  choose α hα using hα
  obtain ⟨H, hHo', hH0, hK, hsp⟩ := hJ V hV m φ w hli (fun i => ⟨(hφ i).1, H2, h2o, h20, hE2 i⟩) j
  have hK' : actionPreservesSubgroup p ρ' (H ⊓ H2) V := fun σ hσ => hmem σ hσ.2.1
  refine ⟨H ⊓ H2, by rw [Subgroup.coe_inf]; exact hHo'.inter h2o, inf_le_left.trans hH0, hK', fun g0 hg0 => ?_⟩
  generalize hT : Submodule.span ℂ_[p] (_ : Set (V → ℂ_[p])) = Tg
  have hsub := (Submodule.span_le.1 hT.le)
  obtain ⟨Q0, hQ0⟩ := tw_rep_ex hg0.2.1
  have hmain := hsp _ (tw_jet hhom hli hg0 hQ0 (-α))
  have hall : ∃ Q, tw_Rep φ (fun y => Q0 y (-α)) Q ∧ (fun y => Q y α) ∈ Tg := by
    generalize (fun y => Q0 y (-α)) = g at hmain
    induction hmain using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨hg, k, hk⟩ := hg
      obtain ⟨Q, hQ⟩ := tw_rep_ex hg.2.1
      refine ⟨Q, hQ, hsub ⟨tw_jet hhom hli hg hQ α, k, fun σ hσ => ?_⟩⟩
      have := tw_eig hhom hli hQ (fun v => ⟨ρ σ v, (hK σ hσ.1 v).2 v.2⟩)
        (fun u v => Subtype.ext (map_mul (ρ σ) _ _)) (inertiaRingHom p σ) (inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹) (inertiaRingHom_inv_apply p σ)
        (fun i => cyclotomicCharPow p σ (w i)) α (fun i => T_chi p _ _ _)
        (fun i v => (hE2 i).2 σ hσ.2 v _) ⟨f σ, h1V σ hσ.2.1⟩ (fun i => hα i σ hσ.2)
        (cyclotomicCharPow p σ k) (hk σ hσ.1)
      refine (congrArg (· ∈ PolynomialFunctionAlgebra p φ) (funext fun v => ?_)).mp this
      exact congrArg (fun z : V => inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (Q z α) - cyclotomicCharPow p σ k * Q v α)
        (Subtype.ext (he σ v).symm)
    | zero => exact ⟨0, ⟨fun _ => (tw_Pi p m).zero_mem, fun _ _ => by simp⟩, Tg.zero_mem⟩
    | add g g' _ _ h1 h2 =>
      obtain ⟨Q, a1, a2⟩ := h1
      obtain ⟨Q', b1, b2⟩ := h2
      refine ⟨Q + Q', ⟨fun y => (tw_Pi p m).add_mem (a1.1 y) (b1.1 y), fun y v => ?_⟩, Tg.add_mem a2 b2⟩
      simp only [Pi.add_apply, ← a1.2, ← b1.2]
      ring
    | smul c g _ h1 =>
      obtain ⟨Q, a1, a2⟩ := h1
      refine ⟨c • Q, ⟨fun y => (tw_Pi p m).smul_mem (a1.1 y) c, fun y v => ?_⟩, Tg.smul_mem c a2⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← a1.2]
      ring
  obtain ⟨Q, hQ, hQT⟩ := hall
  have h' := tw_rep_sh hhom hli hQ0 (-α)
  have hF1 : tw_pt φ (1 : V) = 0 := funext fun i => AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_one (hhom i)
  have e : g0 = (fun y => Q y α) + g0 1 • fun _ : V => (1 : ℂ_[p]) := by
    funext y
    have e1 : Q y α = Q0 y (-α + α) :=
      tw_eq hhom hli (hQ.1 y) (h'.1 y) (fun v => (hQ.2 y v).symm.trans (h'.2 y v)) α
    have e2 := hQ0.2 y 1
    rw [neg_add_cancel, ← hF1, ← e2, one_mul] at e1
    show g0 y = Q y α + g0 1 * 1
    rw [e1]; ring
  rw [e]
  refine Tg.add_mem hQT (Tg.smul_mem _ (hsub ⟨⟨continuous_const,
    fun _ => by simp only [sub_self]; exact (PolynomialFunctionAlgebra p φ).zero_mem, fun l _ _ => by simpa using dif_fun_zero₂ l⟩,
    0, fun σ _ => ?_⟩))
  convert (PolynomialFunctionAlgebra p φ).zero_mem using 1
  funext v
  rw [chiPow_zero, smul_eq_inertiaRingHom, map_one]
  simp

end
end AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
