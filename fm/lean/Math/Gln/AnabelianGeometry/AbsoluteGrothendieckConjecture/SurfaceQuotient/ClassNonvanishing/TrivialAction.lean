import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.Congruence

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section

section
variable {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [TopologicalSpace M]

theorem continuousHomOn_apply_one {U : Subgroup G} {η : G → M} (h : IsContinuousHomOn U η) : η 1 = 0 := by
  have := h.2 1 U.one_mem 1 U.one_mem
  simpa using this

theorem continuousHomOn_apply_inv {U : Subgroup G} {η : G → M} (h : IsContinuousHomOn U η) {y : G} (hy : y ∈ U) :
    η y⁻¹ = -η y := by
  have := h.2 y⁻¹ (U.inv_mem hy) y hy
  rw [inv_mul_cancel, continuousHomOn_apply_one h] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem cl_ext_zero {R U : Subgroup G} : Ext R U (fun _ : G => (0 : M)) :=
  ⟨fun _ => 0, ⟨continuousOn_const, fun _ _ _ _ => by simp⟩, fun _ _ => rfl⟩

theorem cl_ext_add [ContinuousAdd M] {R U : Subgroup G} {β β' : G → M} (h : Ext R U β)
    (h' : Ext R U β') : Ext R U (fun r => β r + β' r) := by
  obtain ⟨χ, ⟨hc, ha⟩, he⟩ := h
  obtain ⟨χ', ⟨hc', ha'⟩, he'⟩ := h'
  refine ⟨fun y => χ y + χ' y, ⟨hc.add hc', fun y hy z hz => ?_⟩, fun r hr => by simp [he r hr, he' r hr]⟩
  simp only [ha y hy z hz, ha' y hy z hz]
  abel

theorem cl_ext_neg [ContinuousNeg M] {R U : Subgroup G} {β : G → M} (h : Ext R U β) :
    Ext R U (fun r => -β r) := by
  obtain ⟨χ, ⟨hc, ha⟩, he⟩ := h
  refine ⟨fun y => -χ y, ⟨hc.neg, fun y hy z hz => ?_⟩, fun r hr => by simp [he r hr]⟩
  simp only [ha y hy z hz]
  abel

theorem cl_ext_conj [IsTopologicalGroup G] {R U : Subgroup G} (hR : R.Normal) {t : G}
    (ht : ∀ y ∈ U, t * y * t⁻¹ ∈ U) {β : G → M} (h : Ext R U β) :
    Ext R U (fun r => β (t * r * t⁻¹)) := by
  obtain ⟨χ, ⟨hc, ha⟩, he⟩ := h
  refine ⟨fun y => χ (t * y * t⁻¹), ⟨?_, fun y hy z hz => ?_⟩, fun r hr => he _ (hR.conj_mem r hr t)⟩
  · exact hc.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun y hy => ht y hy)
  · have : t * (y * z) * t⁻¹ = (t * y * t⁻¹) * (t * z * t⁻¹) := by group
    simp only [this, ha _ (ht y hy) _ (ht z hz)]

theorem cl_inv_conj [IsTopologicalGroup G] {R U : Subgroup G} (hR : R.Normal) {t : G}
    (ht : ∀ y ∈ U, t * y * t⁻¹ ∈ U) {β : G → M} (h : Inv R U β) :
    Inv R U (fun r => β (t * r * t⁻¹)) := by
  obtain ⟨⟨hc, ha⟩, hi⟩ := h
  refine ⟨⟨?_, fun y hy z hz => ?_⟩, fun u hu r hr => ?_⟩
  · exact hc.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun y hy => hR.conj_mem y hy t)
  · have : t * (y * z) * t⁻¹ = (t * y * t⁻¹) * (t * z * t⁻¹) := by group
    simp only [this, ha _ (hR.conj_mem y hy t) _ (hR.conj_mem z hz t)]
  · have : t * (u * r * u⁻¹) * t⁻¹ = (t * u * t⁻¹) * (t * r * t⁻¹) * (t * u * t⁻¹)⁻¹ := by group
    simp only [this, hi _ (ht u hu) _ (hR.conj_mem r hr t)]

theorem cl_inv_sub [ContinuousSub M] {R U : Subgroup G} {β β' : G → M} (h : Inv R U β)
    (h' : Inv R U β') : Inv R U (fun r => β r - β' r) := by
  obtain ⟨⟨hc, ha⟩, hi⟩ := h
  obtain ⟨⟨hc', ha'⟩, hi'⟩ := h'
  refine ⟨⟨hc.sub hc', fun y hy z hz => ?_⟩, fun u hu r hr => by simp only [hi u hu r hr, hi' u hu r hr]⟩
  simp only [ha y hy z hz, ha' y hy z hz]
  abel
end

section
variable (p : ℕ) [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

theorem cl_ext_mul {R U : Subgroup G} (c : ZMod p) {β : G → ZMod p} (h : Ext R U β) :
    Ext R U (fun r => c * β r) := by
  obtain ⟨χ, ⟨hc, ha⟩, he⟩ := h
  refine ⟨fun y => c * χ y, ⟨(continuous_of_discreteTopology (f := fun x : ZMod p => c * x)).comp_continuousOn hc,
    fun y hy z hz => ?_⟩, fun r hr => by simp [he r hr]⟩
  simp only [ha y hy z hz, mul_add]

theorem cl_inv_mul {R U : Subgroup G} (c : ZMod p) {β : G → ZMod p} (h : Inv R U β) :
    Inv R U (fun r => c * β r) := by
  obtain ⟨⟨hc, ha⟩, hi⟩ := h
  refine ⟨⟨(continuous_of_discreteTopology (f := fun x : ZMod p => c * x)).comp_continuousOn hc,
    fun y hy z hz => ?_⟩, fun u hu r hr => by simp only [hi u hu r hr]⟩
  simp only [ha y hy z hz, mul_add]
end

variable (p : ℕ) [Fact p.Prime]

theorem cl_dim (hH2 : H2_Cut) {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] {R B' : Subgroup Φ} (hR : R.Normal)
    (hRc : IsClosed (R : Set Φ)) (hRB : R ≤ B') {β₀ : Φ → ZMod p} (hO : One p R B' β₀) {t : Φ}
    (ht : ∀ y ∈ B', t * y * t⁻¹ ∈ B') (htp : t ^ p ∈ B') {γ : Φ → ZMod p} (hγ : Inv R B' γ) :
    Ext R B' (fun r => γ (t * r * t⁻¹) - γ r) := by
  obtain ⟨Φ', i1, i2, i3, i4, i5, i6, d, x, θ, r0, hP', hFS, hθ, hB, hon, hr0, hne, hcl, hlev⟩ := hO
  have K : ∀ η : Φ → ZMod p, Inv R B' η → η (θ r0) = 0 → Ext R B' η := by
    intro η hη h0
    refine hH2 Φ Φ' (ZMod p) R B' θ η hR hRc hRB hθ hB hon hη
      ⟨fun _ => 0, ⟨continuousOn_const, fun _ _ _ _ => by simp⟩, fun z hz => ?_⟩
    let K0 : Subgroup Φ' :=
      { carrier := {z | θ z ∈ R ∧ η (θ z) = 0}
        one_mem' := ⟨by simp [R.one_mem], by simpa using continuousHomOn_apply_one hη.1⟩
        mul_mem' := fun {a b} ha hb => ⟨by simpa using R.mul_mem ha.1 hb.1, by
          rw [map_mul, hη.1.2 _ ha.1 _ hb.1, ha.2, hb.2, add_zero]⟩
        inv_mem' := fun {a} ha => ⟨by simpa using R.inv_mem ha.1, by
          rw [map_inv, continuousHomOn_apply_inv hη.1 ha.1, ha.2, neg_zero]⟩ }
    have hK0 : K0.Normal := ⟨fun n hn g => ⟨by simpa using hR.conj_mem _ hn.1 (θ g), by
      have : θ (g * n * g⁻¹) = θ g * θ n * (θ g)⁻¹ := by simp
      show η (θ (g * n * g⁻¹)) = 0
      rw [this, hη.2 _ (hB g) _ hn.1, hn.2]⟩⟩
    have hcK : IsClosed (K0 : Set Φ') := by
      have h1 : IsClosed ((R.comap θ : Subgroup Φ') : Set Φ') := hRc.preimage hθ
      have h2 : ContinuousOn (fun z => η (θ z)) ((R.comap θ : Subgroup Φ') : Set Φ') :=
        hη.1.1.comp hθ.continuousOn (fun z hz => hz)
      exact h2.preimage_isClosed_of_isClosed h1 (isClosed_singleton (x := (0 : ZMod p)))
    have hle : (Subgroup.normalClosure {r0}).topologicalClosure ≤ K0 :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
        rintro _ rfl; exact ⟨hr0, h0⟩)) hcK
    rw [hcl] at hle
    exact (hle hz).2.symm
  by_cases hall : ∀ η : Φ → ZMod p, Inv R B' η → η (θ r0) = 0
  · exact K _ (cl_inv_sub (cl_inv_conj hR ht hγ) hγ) (hall _ (cl_inv_sub (cl_inv_conj hR ht hγ) hγ))
  push_neg at hall
  obtain ⟨δ0, hδ0, hne0⟩ := hall
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : Φ → ZMod p, Inv R B' δ ∧ δ (θ r0) = 1 :=
    ⟨fun r => (δ0 (θ r0))⁻¹ * δ0 r, cl_inv_mul p _ hδ0, inv_mul_cancel₀ hne0⟩
  have hred : ∀ η, Inv R B' η → Ext R B' (fun r => η r - η (θ r0) * δ r) := by
    intro η hη
    refine K _ (cl_inv_sub hη (cl_inv_mul p _ hδ)) ?_
    simp [hδ1]
  have hδt : Ext R B' (fun r => δ (t * r * t⁻¹) - δ (t * θ r0 * t⁻¹) * δ r) :=
    hred _ (cl_inv_conj hR ht hδ)
  generalize δ (t * θ r0 * t⁻¹) = c at hδt
  have hk : ∀ k : ℕ, Ext R B' (fun r => δ (t ^ k * r * (t ^ k)⁻¹) - c ^ k * δ r) := by
    intro k
    induction k with
    | zero => exact cl_ext_congr (fun r _ => by simp) cl_ext_zero
    | succ k ih =>
      have h1 := cl_ext_conj hR ht ih
      have h2 := cl_ext_mul p (c ^ k) hδt
      refine cl_ext_congr (fun r _ => ?_) (cl_ext_add h1 h2)
      beta_reduce
      rw [show t ^ (k + 1) * r * (t ^ (k + 1))⁻¹ = t ^ k * (t * r * t⁻¹) * (t ^ k)⁻¹ by
        rw [pow_succ, mul_inv_rev]; simp only [mul_assoc]]
      ring
  have hp := hk p
  have hfix : ∀ r ∈ R, δ (t ^ p * r * (t ^ p)⁻¹) = δ r := fun r hr => hδ.2 _ htp r hr
  rw [ZMod.pow_card] at hp
  have h1c : Ext R B' (fun r => (c - 1) * δ r) :=
    cl_ext_congr (fun r hr => by beta_reduce; rw [hfix r hr]; ring) (cl_ext_neg hp)
  have hE1 : Ext R B' (fun r => γ r - γ (θ r0) * δ r) := hred γ hγ
  generalize γ (θ r0) = a at hE1
  have hE1t := cl_ext_conj hR ht hE1
  refine cl_ext_congr (fun r hr => ?_) (cl_ext_add (cl_ext_add (cl_ext_add hE1t (cl_ext_neg hE1))
    (cl_ext_mul p a hδt)) (cl_ext_mul p a h1c))
  beta_reduce
  ring

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
