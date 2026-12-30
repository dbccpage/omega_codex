import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.PrescribedJumps

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ SemidirectProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {m k : ℕ} {D : Fin m → Subgroup F} {vo vt : Fin k → Fin m} {t : Fin k → F}

theorem pt_norm (N : Subgroup F) [N.Normal] (hNo : IsOpen (N : Set F)) (hq : Fin k → F ⧸ N → ZMod p)
    (ψ : F →* pt_P p (F ⧸ N)) (hψ : IsLocallyConstant ψ) (q : Fin m → pt_P p (F ⧸ N)) (v0 : Fin m)
    (hov1 : ∀ (v : Fin m) (d : F), d ∈ D v → ψ d = q v * inr (d : F ⧸ N) * (q v)⁻¹)
    (hov2 : ∀ e, ψ (t e) = q (vt e) * ⟨Multiplicative.ofAdd (hq e), (t e : F ⧸ N)⟩ * (q (vo e))⁻¹)
    (hconn : ∀ b : Fin m → F → ZMod p, (∀ v : Fin m, IsLocallyConstant (b v)) →
      (∀ (v : Fin m) (f : F), ∀ d ∈ D v, b v (f * d) = b v f) →
      (∀ (e : Fin k) (f : F), b (vo e) (f * t e) = b (vt e) f) → ∀ (v v' : Fin m) (f f' : F), b v f = b v' f') :
    ∃ f : locallyConstantModP p (pt_V D), ∀ (e : Fin k) (x : F),
      f ⟨vt e, (x : F ⧸ D (vt e))⟩ - f ⟨vo e, ((x * t e : F) : F ⧸ D (vo e))⟩ = hq e (x : F ⧸ N) := by
  classical
  set c := q v0
  let ψ' : F → pt_P p (F ⧸ N) := fun x => c⁻¹ * ψ x * c
  let q' : Fin m → pt_P p (F ⧸ N) := fun v => c⁻¹ * q v
  have hψ'm : ∀ x y, ψ' (x * y) = ψ' x * ψ' y := by
    intro x y
    simp only [ψ', map_mul]
    group
  have hψ'lc : IsLocallyConstant ψ' := hψ.comp fun g => c⁻¹ * g * c
  have hd' : ∀ (v : Fin m) (d : F), d ∈ D v → ψ' d = q' v * inr (d : F ⧸ N) * (q' v)⁻¹ := by
    intro v d hd
    simp only [ψ', q']
    rw [hov1 v d hd]
    group
  have ht' : ∀ e, ψ' (t e) = q' (vt e) * ⟨Multiplicative.ofAdd (hq e), (t e : F ⧸ N)⟩ * (q' (vo e))⁻¹ := by
    intro e
    simp only [ψ', q']
    rw [hov2 e]
    group
  let β : Fin m → F → F ⧸ N := fun v x => (ψ' x * q' v).right * (x : F ⧸ N)⁻¹
  have hβ1 : ∀ v x d, d ∈ D v → β v (x * d) = β v x := by
    intro v x d hd
    simp only [β]
    rw [hψ'm, hd' v d hd, show ψ' x * (q' v * inr (d : F ⧸ N) * (q' v)⁻¹) * q' v =
      ψ' x * q' v * inr (d : F ⧸ N) by group, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      QuotientGroup.mk_mul]
    group
  have hβ2 : ∀ e x, β (vo e) (x * t e) = β (vt e) x := by
    intro e x
    simp only [β]
    rw [hψ'm, ht' e, show ψ' x * (q' (vt e) * ⟨Multiplicative.ofAdd (hq e), (t e : F ⧸ N)⟩ *
      (q' (vo e))⁻¹) * q' (vo e) = ψ' x * q' (vt e) * ⟨Multiplicative.ofAdd (hq e), (t e : F ⧸ N)⟩ by group,
      SemidirectProduct.mul_right, QuotientGroup.mk_mul]
    rw [show (⟨Multiplicative.ofAdd (hq e), (t e : F ⧸ N)⟩ : pt_P p (F ⧸ N)).right = (t e : F ⧸ N) from rfl]
    group
  have hβ0 : β v0 1 = 1 := by
    simp only [β, ψ', q', c, map_one, mul_one, inv_mul_cancel, QuotientGroup.mk_one, inv_one]
    rfl
  have hβ : ∀ v x, β v x = 1 := by
    let b : Fin m → F → ZMod p := fun v x => if β v x = 1 then 1 else 0
    have hβlc : ∀ v, IsLocallyConstant (β v) := fun v =>
      IsLocallyConstant.comp₂ hψ'lc (pt_mk_lc N hNo) fun g y => (g * q' v).right * y⁻¹
    have hb1 : ∀ v, IsLocallyConstant (b v) := fun v =>
      (hβlc v).comp fun r => if r = 1 then (1 : ZMod p) else 0
    have hb := hconn b hb1 (fun v x d hd => by simp only [b, hβ1 v x d hd])
      (fun e x => by simp only [b, hβ2 e x])
    intro v x
    have h2 := hb v v0 x 1
    simp only [b, hβ0, if_true] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact zero_ne_one h2
  have hr : ∀ v x, (ψ' x * q' v).right = (x : F ⧸ N) := fun v x => mul_inv_eq_one.1 (hβ v x)
  exact pt_A p D vo vt t N hNo hq ψ' hψ'm hψ'lc q' hr hd' ht'
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
