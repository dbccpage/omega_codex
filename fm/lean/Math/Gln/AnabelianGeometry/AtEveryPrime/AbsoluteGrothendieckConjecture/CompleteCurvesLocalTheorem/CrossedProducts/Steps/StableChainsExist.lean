import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.StableChainsExist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.StableStepInduction


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_U2 {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (V0 V' : Subgroup X.F) (hV0 : IsOpen (V0 : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ U2 : Subgroup (padicAbsGaloisGroup p), IsOpen (U2 : Set (padicAbsGaloisGroup p)) ∧ U2.Normal ∧ U2 ≤ W ∧
      ∀ τ : A.G1, (τ : padicAbsGaloisGroup p) ∈ U2 → ∀ g ∈ V0, A.ρ1 τ g * g⁻¹ ∈ V' := by
  have hK : IsCompact (V0 : Set X.F) := (V0.isClosed_of_isOpen hV0).isCompact
  have hΦ : Continuous fun q : A.G1 × X.F => A.ρ1 q.1 q.2 * q.2⁻¹ := A.cont.mul continuous_snd.inv
  have hev : ∀ᶠ τ in 𝓝 (1 : A.G1), ∀ g ∈ (V0 : Set X.F), A.ρ1 τ g * g⁻¹ ∈ V' :=
    hK.eventually_forall_of_forall_eventually fun g _ => by
      have h1 : (fun q : A.G1 × X.F => A.ρ1 q.1 q.2 * q.2⁻¹) (1, g) ∈ (V' : Set X.F) := by
        simp only [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime.ρ_one, MulAut.one_apply, mul_inv_cancel]
        exact one_mem V'
      exact hΦ.continuousAt.preimage_mem_nhds (hV'.mem_nhds h1)
  obtain ⟨t, hts, hto, h1t⟩ := mem_nhds_iff.1 hev
  have hto' : IsOpen (Subtype.val '' t : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val t hto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hto'.inter hW)
    ⟨⟨1, h1t, rfl⟩, one_mem W⟩
  refine ⟨H.toSubgroup, H.isOpen, inferInstance, fun x hx => (hH hx).2, fun τ hτ g hg => ?_⟩
  obtain ⟨τ', hτ't, hτ'⟩ := (hH hτ).1
  rw [Subtype.ext hτ'] at hτ't
  exact hts hτ't g hg

theorem sc_unif {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ τ : A.G1, (τ : padicAbsGaloisGroup p) ∈ U → A.co σ τ * (A.co (σ * τ * σ⁻¹) σ)⁻¹ ∈ V' := by
  have hc : CompactSpace A.G1 :=
    isCompact_iff_compactSpace.mp (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  have hΦ : Continuous fun q : A.G1 × A.G1 => A.co q.2 q.1 * (A.co (q.2 * q.1 * q.2⁻¹) q.2)⁻¹ :=
    (A.co_cont.comp (continuous_snd.prodMk continuous_fst)).mul
      (A.co_cont.comp (((continuous_snd.mul continuous_fst).mul continuous_snd.inv).prodMk continuous_snd)).inv
  have hev : ∀ᶠ τ in 𝓝 (1 : A.G1), ∀ σ ∈ (Set.univ : Set A.G1), A.co σ τ * (A.co (σ * τ * σ⁻¹) σ)⁻¹ ∈ V' :=
    isCompact_univ.eventually_forall_of_forall_eventually fun σ _ => by
      have h1 : (fun q : A.G1 × A.G1 => A.co q.2 q.1 * (A.co (q.2 * q.1 * q.2⁻¹) q.2)⁻¹) (1, σ) ∈
          (V' : Set X.F) := by
        simp only [mul_one, mul_inv_cancel, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime.co_one_left, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime.co_one_right, inv_one]
        exact one_mem V'
      exact hΦ.continuousAt.preimage_mem_nhds (hV'.mem_nhds h1)
  obtain ⟨t, hts, hto, h1t⟩ := mem_nhds_iff.1 hev
  have hto' : IsOpen (Subtype.val '' t : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val t hto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hto' ⟨1, h1t, rfl⟩
  refine ⟨H.toSubgroup, H.isOpen, fun σ τ hτ => ?_⟩
  obtain ⟨τ', hτ't, hτ'⟩ := hH hτ
  rw [Subtype.ext hτ'] at hτ't
  exact hts hτ't σ (Set.mem_univ _)

theorem sc_inr_conj {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (σ τ : A.G1) :
    (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr σ * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr τ * (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr σ)⁻¹ : CrossedProductAtEveryPrime A).left = A.co σ τ * (A.co (σ * τ * σ⁻¹) σ)⁻¹ := by
  have h2 : (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr (σ * τ * σ⁻¹) * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr σ : CrossedProductAtEveryPrime A) =
      AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (A.co (σ * τ * σ⁻¹) σ) * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr (σ * τ) := by
    rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr_mul_inr, inv_mul_cancel_right]
  have h3 : ∀ a b c d : CrossedProductAtEveryPrime A, a * (b * (c * d)) * d⁻¹ = a * b * c := fun _ _ _ _ => by group
  rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr_mul_inr, eq_inv_mul_of_mul_eq h2.symm, h3, ← map_inv, ← map_mul]
  simp

theorem sc_cl {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (e u : CrossedProductAtEveryPrime A) (el ul : X.F) (er ur : A.G1)
    (he : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl el * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr er = e) (hu : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl ul * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr ur = u) :
    (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl ((e * u * e⁻¹).left) : CrossedProductAtEveryPrime A) = AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (cjAtEveryPrime e ul) * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl el *
      AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl ((AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr er * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr ur * (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr er)⁻¹ : CrossedProductAtEveryPrime A).left) *
      AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (A.ρ1 (er * ur * er⁻¹) el⁻¹) := by
  have hl : ∀ a : CrossedProductAtEveryPrime A, (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl a.left : CrossedProductAtEveryPrime A) = a * (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr a.right)⁻¹ := fun a =>
    eq_mul_inv_of_mul_eq (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_left_mul_inr_right a)
  have her : e.right = er := by rw [← he]; simp
  have hur : u.right = ur := by rw [← hu]; simp
  rw [hl (e * u * e⁻¹), hl (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr er * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr ur * (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr er)⁻¹), AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_aut, cjAtEveryPrime,
    ← AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.conj_inl, map_inv (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (A := A)) el]
  simp only [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.mul_right, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inv_right, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.right_inr, her, hur]
  rw [← he, ← hu]
  group

theorem sc_gam {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (b : sc_B0 A) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (hk : ∀ e ∈ b.E0, ∀ w ∈ V', cjAtEveryPrime e w ∈ V') (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ (U2 : Subgroup (padicAbsGaloisGroup p)) (Γ' : Subgroup b.E0), IsOpen (U2 : Set (padicAbsGaloisGroup p)) ∧ U2 ≤ W ∧ U2 ≤ b.U0 ∧
      Γ'.Normal ∧ Γ'.FiniteIndex ∧ ∀ e : b.E0, e ∈ Γ' ↔ (e : CrossedProductAtEveryPrime A).left ∈ V' ∧ glAtEveryPrime (e : CrossedProductAtEveryPrime A) ∈ U2 := by
  obtain ⟨U'', hU'', -, hco⟩ := A.co_small V' hV'
  obtain ⟨U3, hU3o, hU3⟩ := sc_unif A V' hV'
  obtain ⟨U2, ho, hn, hle, hmv⟩ := sc_U2 A b.M.V V' (exists_pair_foxDerivationMatrix₂_atEveryPrime b.M).1 hV' (W ⊓ b.U0 ⊓ U'' ⊓ U3)
    (((hW.inter b.U0_open).inter hU'').inter hU3o)
  have hρ : ∀ e ∈ b.E0, ∀ w ∈ V', A.ρ1 e.right w ∈ V' := fun e he w hw => by
    have h := hk (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr e.right) ((b.mem0 _).2 ⟨one_mem _, ((b.mem0 e).1 he).2⟩) w hw
    simpa [cjAtEveryPrime] using h
  let Γ' : Subgroup b.E0 :=
    { carrier := {e | (e : CrossedProductAtEveryPrime A).left ∈ V' ∧ glAtEveryPrime (e : CrossedProductAtEveryPrime A) ∈ U2}
      mul_mem' := fun {a c} ha hc => ⟨mul_mem (mul_mem ha.1 (hρ a a.2 _ hc.1))
        (hco _ _ (hle ha.2).1.2 (hle hc.2).1.2), mul_mem ha.2 hc.2⟩
      one_mem' := ⟨one_mem _, one_mem _⟩
      inv_mem' := fun {a} ha => by
        have hai : (((a : CrossedProductAtEveryPrime A).right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U'' := by
          rw [Subgroup.coe_inv]; exact inv_mem (hle ha.2).1.2
        refine ⟨?_, inv_mem ha.2⟩
        show ((a : CrossedProductAtEveryPrime A)⁻¹).left ∈ V'
        rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inv_left]
        exact mul_mem (inv_mem (hco _ _ hai (hle ha.2).1.2)) (hρ _ (inv_mem a.2) _ (inv_mem ha.1)) }
  have hl : ∀ a c : b.E0, glAtEveryPrime (a : CrossedProductAtEveryPrime A) ∈ U2 → glAtEveryPrime (c : CrossedProductAtEveryPrime A) ∈ U2 →
      (a : CrossedProductAtEveryPrime A).left⁻¹ * (c : CrossedProductAtEveryPrime A).left ∈ V' → a⁻¹ * c ∈ Γ' := fun a c ha hc hac => by
    have ha' : (((a : CrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U'' := (hle ha).1.2
    have hc' : (((c : CrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U'' := (hle hc).1.2
    have hai : (((a : CrossedProductAtEveryPrime A).right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U'' := by
      rw [Subgroup.coe_inv]; exact inv_mem ha'
    refine ⟨?_, mul_mem (inv_mem ha) hc⟩
    show ((a : CrossedProductAtEveryPrime A)⁻¹ * c).left ∈ V'
    have e1 : ((a : CrossedProductAtEveryPrime A)⁻¹ * c).left = (A.co (a : CrossedProductAtEveryPrime A).right⁻¹ (a : CrossedProductAtEveryPrime A).right)⁻¹ *
        A.ρ1 (a : CrossedProductAtEveryPrime A).right⁻¹ ((a : CrossedProductAtEveryPrime A).left⁻¹ * (c : CrossedProductAtEveryPrime A).left) *
          A.co (a : CrossedProductAtEveryPrime A).right⁻¹ (c : CrossedProductAtEveryPrime A).right := by
      simp only [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.mul_left, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inv_left, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inv_right, map_mul, mul_assoc]
    rw [e1]
    exact mul_mem (mul_mem (inv_mem (hco _ _ hai ha')) (hρ _ (inv_mem a.2) _ hac)) (hco _ _ hai hc')
  refine ⟨U2, Γ', ho, fun x hx => (hle hx).1.1.1, fun x hx => (hle hx).1.1.2, ⟨fun u hu e => ?_⟩, ?_,
    fun e => Iff.rfl⟩
  · have h2 : glAtEveryPrime ((e : CrossedProductAtEveryPrime A) * (u : CrossedProductAtEveryPrime A) * (e : CrossedProductAtEveryPrime A)⁻¹) ∈ U2 := hn.conj_mem _ hu.2 (glAtEveryPrime (e : CrossedProductAtEveryPrime A))
    refine ⟨?_, h2⟩
    have hel : (e : CrossedProductAtEveryPrime A).left ∈ b.M.V := ((b.mem0 _).1 e.2).1
    have hinl : (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (e : CrossedProductAtEveryPrime A).left : CrossedProductAtEveryPrime A) ∈ b.E0 := (b.mem0 _).2 ⟨hel, one_mem _⟩
    have k := sc_cl (e : CrossedProductAtEveryPrime A) (u : CrossedProductAtEveryPrime A) _ _ _ _ (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_left_mul_inr_right _)
      (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_left_mul_inr_right _)
    rw [← map_mul, ← map_mul, ← map_mul, AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_inj, sc_inr_conj] at k
    show ((e : CrossedProductAtEveryPrime A) * u * (e : CrossedProductAtEveryPrime A)⁻¹).left ∈ V'
    rw [k]
    have e2 : ∀ a b' c d : X.F, a * b' * c * d = a * (b' * c * b'⁻¹) * (b' * (d * b') * b'⁻¹) :=
      fun _ _ _ _ => by group
    rw [e2 (cjAtEveryPrime (e : CrossedProductAtEveryPrime A) (u : CrossedProductAtEveryPrime A).left) (e : CrossedProductAtEveryPrime A).left]
    refine mul_mem (mul_mem (hk e e.2 _ hu.1) ?_) ?_
    · have := hk _ hinl _ (hU3 (e : CrossedProductAtEveryPrime A).right (u : CrossedProductAtEveryPrime A).right (hle hu.2).2)
      simpa [cjAtEveryPrime] using this
    · have h4 := hmv ((e : CrossedProductAtEveryPrime A) * u * (e : CrossedProductAtEveryPrime A)⁻¹).right h2 _ (inv_mem hel)
      rw [inv_inv] at h4
      have := hk _ hinl _ h4
      simpa [cjAtEveryPrime] using this
  · have := Subgroup.quotient_finite_of_isOpen V' hV'
    have := Subgroup.quotient_finite_of_isOpen U2 ho
    classical
    obtain ⟨κ, hκ⟩ : ∃ κ : b.E0 → padicAbsGaloisGroup p ⧸ U2, ∀ e, κ e = (glAtEveryPrime (e : CrossedProductAtEveryPrime A) : padicAbsGaloisGroup p ⧸ U2) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : padicAbsGaloisGroup p ⧸ U2 → b.E0, ∀ e : b.E0, κ (r (κ e)) = κ e :=
      ⟨fun k => if h : ∃ e : b.E0, κ e = k then h.choose else 1, fun e => by
        have h : ∃ e' : b.E0, κ e' = κ e := ⟨e, rfl⟩
        simp only [dif_pos h]
        exact h.choose_spec⟩
    have hU : ∀ e : b.E0, glAtEveryPrime ((((r (κ e))⁻¹ * e : b.E0) : CrossedProductAtEveryPrime A)) ∈ U2 := fun e => by
      have h : ((glAtEveryPrime ((r (κ e) : b.E0) : CrossedProductAtEveryPrime A) : padicAbsGaloisGroup p) : padicAbsGaloisGroup p ⧸ U2) =
          (glAtEveryPrime (e : CrossedProductAtEveryPrime A) : padicAbsGaloisGroup p ⧸ U2) := by
        rw [← hκ, ← hκ]; exact hr e
      exact QuotientGroup.eq.1 h
    have : Finite (b.E0 ⧸ Γ') := Finite.of_injective
      (fun q : b.E0 ⧸ Γ' => (κ q.out, ((((r (κ q.out))⁻¹ * q.out : b.E0) : CrossedProductAtEveryPrime A).left : X.F ⧸ V')))
      fun q q' h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        have h1' : κ q.out = κ q'.out := h1
        have k := QuotientGroup.eq.1 h2
        have ha := hU q.out
        rw [h1'] at k ha
        rw [← q.out_eq', ← q'.out_eq']
        refine QuotientGroup.eq.2 ?_
        have e1 : q.out⁻¹ * q'.out = ((r (κ q'.out))⁻¹ * q.out)⁻¹ * ((r (κ q'.out))⁻¹ * q'.out) := by
          group
        rw [e1]
        exact hl _ _ ha (hU q'.out) k
    exact Subgroup.finiteIndex_of_finite_quotient

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem sc_wt_of {M : ModAtEveryPrime X} (c : Fin M.h → ℂ_[p]) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (h : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
      form c (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M.ab v)) : M.ClosedFormHasWeight 1 c := by
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, (hU.inter A.G1_open).preimage continuous_subtype_val,
    fun τ hτ => (A.mem τ).2 hτ.2, AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime.sc_form_hom M c, fun τ hτ u hu => ?_⟩
  have h1 := h ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), hτ.2⟩ hτ.1 u u.2
  rw [A.res τ _ rfl] at h1
  rw [zpow_one]
  exact h1

theorem sc_change {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hz : (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (P : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p])
    (hP : IsUnit P.det) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (hfix : ∀ u ∈ U, ∀ i j, u • P i j = P i j) :
    ∃ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (h1 : ∀ j, M.ClosedFormHasWeight 1 (c j)) (h2 : LinearIndependent ℂ_[p] c),
      (∀ i, c i = ∑ j, P i j • z.c j) ∧ (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime (⟨c, h1, h2, z.G⟩ : PtAtEveryPrime M)) A := by
  obtain ⟨U', hU', hl⟩ := hz
  have key : ∀ i, ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U ⊓ U' → ∀ v ∈ M.V,
      form (∑ j, P i j • z.c j) (M.ab (A.ρ1 u v)) =
        chi p u * (u : padicAbsGaloisGroup p) • form (∑ j, P i j • z.c j) (M.ab v) := fun i u hu v hv => by
    simp only [form_sum_smul₅, (hl u hu.2 v hv).2, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂, hfix _ hu.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => ∑ j, P i j • z.c j, fun i => sc_wt_of _ (U ⊓ U') (hU.inter hU') (key i), ?_, fun i => rfl,
    U ⊓ U', hU.inter hU', fun u hu v hv => ⟨(hl u hu.2 v hv).1, fun i => key i u hu v hv⟩⟩
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h3 : g ᵥ* P = 0 := funext (Fintype.linearIndependent_iff.1 z.c_ind (g ᵥ* P) (by
    rw [← hg]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm))
  have h4 := congrArg (· ᵥ* P⁻¹) h3
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one, Matrix.zero_vecMul] at h4
  exact congrFun h4

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {b : sc_B0 A}

theorem conj_one_apply₂ (v : X.F) : cjAtEveryPrime (1 : CrossedProductAtEveryPrime A) v = v := by simp [cjAtEveryPrime]

theorem conj_inv_conj_apply (e : CrossedProductAtEveryPrime A) (v : X.F) : cjAtEveryPrime e⁻¹ (cjAtEveryPrime e v) = v := by
  rw [← crossed_conj_mul_atEveryPrime, inv_mul_cancel, conj_one_apply₂]

theorem mem_stableModule_iff_conj_mem (L : sc_St b) {e : CrossedProductAtEveryPrime A} (he : e ∈ b.E0) (w : X.F) : w ∈ L.M.V ↔ cjAtEveryPrime e w ∈ L.M.V :=
  ⟨fun hw => (L.N_eq e he w hw).1, fun hw => by
    have := (L.N_eq e⁻¹ (inv_mem he) _ hw).1
    rwa [conj_inv_conj_apply] at this⟩

theorem sc_sym (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (hM : M.IsFull) {e : CrossedProductAtEveryPrime A} (hk : ∀ w, w ∈ M.V ↔ cjAtEveryPrime e w ∈ M.V) :
    ∃ y : SymAtEveryPrime M M, y.σ = glAtEveryPrime e ∧ ∀ w ∈ M.V, y.φ w = cjAtEveryPrime e w :=
  (hI.pair.2 X M).2.1 A e.left e.right hM hk

theorem conj_mem_of_isModPowerKernel₄ (hI : InAtEveryPrime p) (L : sc_St b) {M' : ModAtEveryPrime X} {k : ℕ} (hV : L.M.IsModPowerKernel k M'.V) {e : CrossedProductAtEveryPrime A}
    (he : e ∈ b.E0) {w : X.F} (hw : w ∈ M'.V) : cjAtEveryPrime e w ∈ M'.V := by
  obtain ⟨y, -, hy⟩ := sc_sym hI L.full (mem_stableModule_iff_conj_mem L he)
  obtain ⟨hwV, hd⟩ := (hV w).1 hw
  refine (hV (cjAtEveryPrime e w)).2 ⟨(mem_stableModule_iff_conj_mem L he w).1 hwV, fun i => ?_⟩
  choose a ha using hd
  have h1 : L.M.ab w = (p : ℤ_[p]) ^ k • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ha j
  rw [← hy w hwV, y.hq w hwV, h1, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Dvd.intro _ rfl

theorem sc_keep' (hI : InAtEveryPrime p) (L : sc_St b) {M' : ModAtEveryPrime X} {k : ℕ} (hV : L.M.IsModPowerKernel k M'.V) {e : CrossedProductAtEveryPrime A}
    (he : e ∈ b.E0) (w : X.F) : w ∈ M'.V ↔ cjAtEveryPrime e w ∈ M'.V :=
  ⟨conj_mem_of_isModPowerKernel₄ hI L hV he, fun hw => by
    have := conj_mem_of_isModPowerKernel₄ hI L hV (inv_mem he) hw
    rwa [conj_inv_conj_apply] at this⟩

theorem exists_semilinear_matrix_on_forms₃ (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (y : SymAtEveryPrime M M) :
    ∃ N1 : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p], ∀ v ∈ M.V, ∀ i,
      form (z.c i) (M.ab (y.φ v)) = chi p y.σ * ∑ j, N1 i j * y.σ • form (z.c j) (M.ab v) := by
  have h : ∀ i, ∃ μ : Fin (M.d + 1) → ℂ_[p], ∑ j, μ j • z.c j = sc_tw y.σ y.q.toLinearMap (z.c i) := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
      ((((hI.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 _ (AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime.sc_twist y (z.c i) (z.c_wt i)).1)
  choose μ hμ using h
  refine ⟨fun i j => y.σ • μ i j, fun v hv i => ?_⟩
  rw [(AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime.sc_twist y (z.c i) (z.c_wt i)).2 v hv, ← hμ i, form_sum_smul₅, padicAbsGalois_smul_sum]
  simp only [padicAbsGalois_smul_mul₂]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

def sc_Law {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (e : CrossedProductAtEveryPrime A) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  ∀ v ∈ M.V, ∀ i, form (z.c i) (M.ab (cjAtEveryPrime e v)) = chi p (glAtEveryPrime e) * ∑ j, N i j * glAtEveryPrime e • form (z.c j) (M.ab v)

theorem sc_law_row {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {e : CrossedProductAtEveryPrime A} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (i : Fin (M.d + 1)) (r : Fin (M.d + 1) → ℂ_[p])
    (hr : ∀ v ∈ M.V, form (z.c i) (M.ab (cjAtEveryPrime e v)) = chi p (glAtEveryPrime e) * ∑ j, r j * glAtEveryPrime e • form (z.c j) (M.ab v)) :
    N i = r :=
  coeff_eq_of_sum_smul_form_eq₂_atEveryPrime z (glAtEveryPrime e) (N i) r fun v hv => mul_left_cancel₀ (chi_absGalois_ne_zero _) ((h v hv i).symm.trans (hr v hv))

theorem sc_law_mul {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {e e' : CrossedProductAtEveryPrime A} {N N' N'' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (h' : sc_Law z e' N') (h'' : sc_Law z (e * e') N'') (hk : ∀ v ∈ M.V, cjAtEveryPrime e' v ∈ M.V) :
    N'' = N * N'.map (glAtEveryPrime e • ·) := by
  funext i
  refine sc_law_row h'' i _ fun v hv => ?_
  rw [crossed_conj_mul_atEveryPrime, h _ (hk v hv) i, galoisPart_mul₂_atEveryPrime, chi_mul_absGalois]
  simp only [h' v hv, padicAbsGalois_smul_mul₂, absGalois_smul_chi₂, padicAbsGalois_smul_sum, Matrix.mul_apply, Matrix.map_apply, padicAbsGalois_mul_smul₂,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem sc_law_one {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {e : CrossedProductAtEveryPrime A} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (hl : e.left ∈ M.V) (hr : ∀ v ∈ M.V, A.ρ1 e.right v ∈ M.V ∧
      ∀ j, form (z.c j) (M.ab (A.ρ1 e.right v)) = chi p (glAtEveryPrime e) * glAtEveryPrime e • form (z.c j) (M.ab v)) : N = 1 := by
  funext i
  refine sc_law_row h i _ fun v hv => ?_
  simp only [cjAtEveryPrime]
  rw [ab_conj_of_mem₂_atEveryPrime M hl (hr v hv).1, (hr v hv).2 i]
  simp [Matrix.one_apply]

theorem sc_law_conj {M : ModAtEveryPrime X} {z z' : PtAtEveryPrime M} {e : CrossedProductAtEveryPrime A} {N N' P : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (hc : ∀ i, z'.c i = ∑ j, P i j • z.c j) (hP : P * N = N' * P.map (glAtEveryPrime e • ·)) :
    sc_Law z' e N' := by
  intro v hv i
  have h1 := congrFun (congrArg (fun Q => Q *ᵥ fun j => glAtEveryPrime e • form (z.c j) (M.ab v)) hP) i
  simp only [← Matrix.mulVec_mulVec] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
  simp only [hc, form_sum_smul₅, h v hv, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂]
  rw [← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_rows_on_previous_forms {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {e : CrossedProductAtEveryPrime A}
    {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]} {N' : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (h' : sc_Law z' e N') (hk : ∀ v ∈ M'.V, cjAtEveryPrime e v ∈ M'.V) (a : Fin (M.d + 1)) :
    (∀ a', N' (s.ι a) (s.ι a') = N a a') ∧ ∀ j, j ∉ Set.range s.ι → N' (s.ι a) j = 0 := by
  have h1 : N' (s.ι a) = Function.extend s.ι (N a) 0 := sc_law_row h' _ _ fun v hv => by
    rw [sc_sum_emb]
    simp only [s.hc, ← s.hπ v hv, ← s.hπ _ (hk v hv)]
    exact h v ((s.hV v).1 hv).1 a
  rw [h1]
  exact ⟨fun a' => s.ι.injective.extend_apply _ _ _, fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem sc_law_ex (hI : InAtEveryPrime p) {b : sc_B0 A} (L : sc_St b) {M' : ModAtEveryPrime X} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime L.z z')
    (hM' : M'.IsFull) (e : b.E0) : ∃ N, sc_Law z' (e : CrossedProductAtEveryPrime A) N := by
  obtain ⟨y, hσ, hy⟩ := sc_sym hI hM' (sc_keep' hI L s.hV e.2)
  obtain ⟨N, hN⟩ := exists_semilinear_matrix_on_forms₃ hI z' y
  exact ⟨N, fun v hv i => by rw [← hy v hv, ← hσ]; exact hN v hv i⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_core (hI : InAtEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (b : sc_B0 A) : StableInductionStep b := by
  classical
  intro L k _
  obtain ⟨M', z', s, hk, hM', hz', -⟩ := hI.stepEx X A L.M L.z L.alg k
  have hkeep : ∀ e ∈ b.E0, ∀ w ∈ M'.V, cjAtEveryPrime e w ∈ M'.V := fun e he w hw => conj_mem_of_isModPowerKernel₄ hI L s.hV he hw
  choose N1 hN1 using sc_law_ex hI L s hM'
  obtain ⟨U', hU', hl⟩ := id hz'
  obtain ⟨U2, Γ', hU2, hle, hle0, hn, hf, hmem⟩ := sc_gam b M'.V (exists_pair_foxDerivationMatrix₂_atEveryPrime M').1 hkeep U' hU'
  let σ : b.E0 →* padicAbsGaloisGroup p :=
    { toFun := fun e => glAtEveryPrime (e : CrossedProductAtEveryPrime A), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hold := fun (e : b.E0) a =>
    matrix_rows_on_previous_forms s (fun v hv => (L.N_eq e e.2 v hv).2) (hN1 e) (hkeep e e.2) a
  obtain ⟨P, N, hP, hPι, hfix, hint, hblk, hrel⟩ := sc_blocks s.ι σ Γ' N1
    (fun e e' => sc_law_mul (hN1 e) (hN1 e') (hN1 (e * e')) (hkeep e' e'.2))
    (fun e he => sc_law_one (hN1 e) ((hmem e).1 he).1 (hl _ (hle ((hmem e).1 he).2)))
    (fun e a => (hold e a).2) (fun e a a' => by rw [(hold e a).1]; exact L.N_int e e.2 a a')
  obtain ⟨c, h1, h2, hc, halg⟩ := sc_change z' hz' P hP U2 hU2 fun u hu =>
    hfix ⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr ⟨u, b.U0_le (hle0 hu)⟩, (b.mem0 _).2 ⟨one_mem _, hle0 hu⟩⟩
      ((hmem _).2 ⟨one_mem _, hu⟩)
  have hcι : ∀ a, c (s.ι a) = z'.c (s.ι a) := fun a => by simp [hc, hPι]
  refine ⟨⟨M', ⟨c, h1, h2, z'.G⟩, hM', halg, fun e => if h : e ∈ b.E0 then N ⟨e, h⟩ else 0,
    fun e he i j => ?_, fun e he v hv => ⟨hkeep e he v hv, ?_⟩⟩,
    ⟨s.k, s.hV, s.π, s.hπ, s.ι, fun j a => ?_, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩, hk, fun e he l j h => ?_⟩
  · rw [dif_pos he]
    exact hint _ i j
  · rw [dif_pos he]
    exact sc_law_conj (z' := ⟨c, h1, h2, z'.G⟩) (hN1 ⟨e, he⟩) hc (hrel ⟨e, he⟩) v hv
  · change form (c (s.ι j)) a = _
    rw [hcι]
    exact s.hc j a
  · change (if h : e ∈ b.E0 then N ⟨e, h⟩ else 0) l j = 0
    rw [dif_pos he]
    exact hblk _ l j h

theorem sc_ScEx (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p := sc_ScEx_of_core (sc_core hI)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end
