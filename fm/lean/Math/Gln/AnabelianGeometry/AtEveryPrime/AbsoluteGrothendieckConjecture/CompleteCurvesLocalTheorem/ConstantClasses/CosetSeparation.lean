import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetSeparation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_point_beta_eq_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hC : ClassesOfPointAtEveryPrime p) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h1⟩ := (hC X M z).2.1
  have := h1 a
  rw [h, norm_zero] at this
  exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using this) hc)

theorem exists_add_sum_eq_beta_of_eqv_zero_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1) (hσ : t.y.σ = 1)
    {x : z.G.CC} (h : Eqv z1.β 0 (t.map x)) : ∃ b, x + ∑ j, z.G.θ j * z.G.io (t.a j) = z.β b := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b, rfl⟩ := t.y.q.surjective b
  have h1 : chi p t.y.σ = 1 := by simp [hσ, chi]
  refine ⟨b, t.γ.injective ?_⟩
  rw [TrAtEveryPrime.map, h1, map_one, one_mul, zero_add] at hb
  rw [hb]
  simp only [PtAtEveryPrime.β, t.lat.2.2, h1, one_mul, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_of_form_eq₃_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hC : ClassesOfPointAtEveryPrime p) {a b : M.B}
    (h : ∀ j, form (z.c j) a = form (z.c j) b) : a = b :=
  sub_eq_zero.mp (eq_zero_of_point_beta_eq_zero_atEveryPrime z hC (by simp [PtAtEveryPrime.β, form_sub₃, h]))

theorem mem_V_of_cosetCocycle_classes_eq_atEveryPrime (hX : ClosedGroupDataExist₂AtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M M0 : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hfull : M.IsFull) {k : ℕ}
    (hVk : M0.IsModPowerKernel k M.V) {f : X.F} (hf : f ∈ M0.V) (x : z.G.CC) {a a' : Fin (M.d + 1) → ℂ_[p]} {b b' : M.B}
    {H H' : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH' : IsOpen (H' : Set (padicInertiaSubgroup p)))
    (hb : x + ∑ j, z.G.θ j * z.G.io (a j) = z.β b) (hb' : x + ∑ j, z.G.θ j * z.G.io (a' j) = z.β b')
    (ha : ∀ τ ∈ H, ∀ j, form (z.c j) (M.ab (cosetCocycle₃AtEveryPrime X f τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a j - a j)
    (ha' : ∀ τ ∈ H', ∀ j, form (z.c j) (M.ab (cosetCocycle₃AtEveryPrime X 1 τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a' j - a' j) :
    f ∈ M.V := by
  obtain ⟨act, -, -, -, hP, -, -, -, hG⟩ := (((hX.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, ⟨z0⟩, -, hπ, h0⟩ := (hX.2.2.2 X).2.2 M0
  obtain ⟨act0, -, -, -, hP0, -, -, -, hG0⟩ := (h0 z0).2
  have hle : M.V ≤ M0.V := fun v hv => ((hVk v).1 hv).1
  obtain ⟨π, hπ⟩ := hπ M hle hfull
  obtain ⟨v, hv, hvb⟩ := hP.2.2.2.1 (b - b')
  have h1 : ∀ j, a j - a' j = form (z.c j) (M.ab v) := fun j => by
    have h := W71.Ch.norm_le_norm_sum_gaussVariable_mul z.G (fun j => a j - a' j - form (z.c j) (M.ab v)) j
    have e : ∑ l, z.G.θ l * z.G.io (a l - a' l - form (z.c l) (M.ab v)) = 0 := by
      simp only [hvb, form_sub₃, map_sub, mul_sub, Finset.sum_sub_distrib]
      simp only [PtAtEveryPrime.β] at hb hb'
      linear_combination hb - hb'
    rw [e, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : 2 ≤ p := X.hyp.1.1
    omega
  have hs : ∀ (σ : padicAbsGaloisGroup p) (s t : ℂ_[p]), σ • (s - t) = σ • s - σ • t := fun σ =>
    map_sub (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)
  have h2 : M0.ab f = M0.ab v := eq_of_form_eq₃_atEveryPrime z0 hC fun l => by
    rw [← sub_eq_zero]
    refine GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant_atEveryPrime hp3 (H ⊓ H' ⊓ (cosetStabilizerAtEveryPrime X M act hP f ⊓ act0.G))
      ((hH.inter hH').inter ((isOpen_cosetStabilizer_atEveryPrime X M act hP f).inter act0.G_open)) one_ne_zero _ fun τ hτ => ?_
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4, t5⟩, t6⟩ := hτ
    have hρv : X.ρ ⟨τ, t4⟩ v ∈ M.V := (hP.2.1 ⟨τ, t4⟩ t3 v).2 hv
    have hρf : X.ρ ⟨τ, t4⟩ f ∈ M0.V := (hP0.2.1 ⟨τ, t4⟩ t6 f).2 hf
    have e1 : M.ab (f⁻¹ * X.ρ ⟨τ, t4⟩ f) = M.ab (X.ρ ⟨τ, t4⟩ v) - M.ab v := eq_of_form_eq₃_atEveryPrime z hC fun j => by
      have s1 := ha τ t1 j
      have s2 := ha' τ t2 j
      have s3 := hG.2.2.2 ⟨τ, t4⟩ t3 v hv j
      have s4 : M.ab 1 = 0 := by
        have := ab_mul_of_isHom₂ hP.2.2.1 M.V.one_mem M.V.one_mem
        rwa [mul_one, left_eq_add] at this
      rw [cosetCocycle_of_mem_atEveryPrime X f t4] at s1
      rw [cosetCocycle_of_mem_atEveryPrime X 1 t4, map_one, mul_one, inv_one, s4] at s2
      have s5 : form (z.c j) 0 = 0 := by simp [form]
      rw [form_sub₃, s1, s3, ← h1, hs]
      linear_combination s5 - s2
    have e2 := congrArg (fun w => form (z0.c l) (π w)) e1
    simp only [map_sub, ← hπ _ t5, ← hπ _ hρv, ← hπ _ hv, ab_mul_of_isHom₂ hP0.2.2.1 (inv_mem hf) hρf,
      ab_inv_of_isHom₂ hP0.2.2.1 hf, neg_add_eq_sub, form_sub₃, hG0.2.2.2 ⟨τ, t4⟩ t6 f hf l,
      hG0.2.2.2 ⟨τ, t4⟩ t6 v (hle hv) l] at e2
    rw [zpow_one]
    show chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • _ = _
    rw [hs]
    linear_combination e2
  exact (hVk f).2 ⟨hf, h2 ▸ ((hVk v).1 hv).2⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
