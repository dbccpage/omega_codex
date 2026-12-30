import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open R

private theorem pi_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {g : G X} (h : g ∈ ProfiniteFundamentalGroup x) : profinitePathMap f g ∈ ProfiniteFundamentalGroup (f x) :=
  mem_Pi.2 (P.map f (mem_Pi.1 h))

private def fw {I : Type} (a a' : Option I ↪ ℚ) (D y : ℚ) (hD : D ≠ 0)
    (ha : ∀ i, a' i = D * a i + y) :
    C(PuncturedLine (cf q0 (Function.Embedding.some.trans a)), PuncturedLine (cf q0 (Function.Embedding.some.trans a'))) :=
  ⟨fun z => ⟨q0 D * z.1 + q0 y, by
      rintro ⟨i, hi⟩
      apply z.2
      refine ⟨i, ?_⟩
      have hD' : q0 D ≠ 0 := (map_ne_zero q0).2 hD
      have e1 : q0 D * q0 (a (some i)) + q0 y = q0 D * z.1 + q0 y := by
        rw [← hi]
        change q0 D * q0 (a (some i)) + q0 y = q0 (a' (some i))
        rw [ha, map_add, map_mul]
      have e2 := add_right_cancel e1
      exact mul_left_cancel₀ hD' e2⟩,
    ((continuous_const.mul continuous_subtype_val).add continuous_const).subtype_mk _⟩

private def bw {I : Type} (a a' : Option I ↪ ℚ) (D y : ℚ) (hD : D ≠ 0)
    (ha : ∀ i, a' i = D * a i + y) :
    C(PuncturedLine (cf q0 (Function.Embedding.some.trans a')), PuncturedLine (cf q0 (Function.Embedding.some.trans a))) :=
  ⟨fun w => ⟨(w.1 - q0 y) / q0 D, by
      rintro ⟨i, hi⟩
      apply w.2
      refine ⟨i, ?_⟩
      have hD' : q0 D ≠ 0 := (map_ne_zero q0).2 hD
      change q0 (a' (some i)) = w.1
      have hi' : q0 (a (some i)) = (w.1 - q0 y) / q0 D := hi
      rw [ha, map_add, map_mul, hi']
      field_simp
      ring⟩,
    ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _⟩

private theorem fw_bw_apply {I : Type} (a a' : Option I ↪ ℚ) (D y : ℚ) (hD : D ≠ 0)
    (ha : ∀ i, a' i = D * a i + y) (w) : fw a a' D y hD ha (bw a a' D y hD ha w) = w := by
  have hD' : q0 D ≠ 0 := (map_ne_zero q0).2 hD
  apply Subtype.ext
  change q0 D * ((w.1 - q0 y) / q0 D) + q0 y = w.1
  field_simp
  ring

private theorem fw_comp_bw_eq_id {I : Type} (a a' : Option I ↪ ℚ) (D y : ℚ) (hD : D ≠ 0)
    (ha : ∀ i, a' i = D * a i + y) :
    (fw a a' D y hD ha).comp (bw a a' D y hD ha) = ContinuousMap.id _ :=
  ContinuousMap.ext fun w => fw_bw_apply a a' D y hD ha w

private theorem inc_comp_affine_eq_inc {I : Type} (a a' : Option I ↪ ℚ) (D y : ℚ) (hD : D ≠ 0)
    (ha : ∀ i, a' i = D * a i + y) :
    (inc _).comp (fw a a' D y hD ha) = inc (cf q0 (Function.Embedding.some.trans a)) := by
  have hD' : q0 D ≠ 0 := (map_ne_zero q0).2 hD
  ext z
  symm
  apply Quotient.sound
  refine ⟨q0 D, q0 y, hD', fun o => ?_⟩
  cases o with
  | none => rfl
  | some i =>
    change q0 (a' (some i)) = q0 D * q0 (a (some i)) + q0 y
    rw [ha, map_add, map_mul]

theorem affineChangeInvariance_holds : AffineChangeInvariance := by
  intro B I J c c' a a' α β α' β' D y e u v hD he ha hαβ hL l' x' hrep hx' r' hr'
  have hD' : q0 D ≠ 0 := (map_ne_zero q0).2 hD
  have he' : (e : ℂ) ≠ 0 := Rat.cast_ne_zero.2 he
  set φ := fw a a' D y hD ha with hφ
  set ψ := bw a a' D y hD ha with hψ
  have hrep' : Rep (l'.comp φ) (fun z j => (α j : ℂ) * z.1 + β j) := by
    intro z
    obtain ⟨b, hb, hl⟩ := hrep (φ z)
    have key : ∀ j, (α j : ℂ) * z.1 + β j = (e : ℂ) * b.1 j + ((u : ℂ) * z.1 + v) := by
      intro j
      rw [hb]
      obtain ⟨h1, h2⟩ := hαβ j
      have hφz : (φ z).1 = q0 D * z.1 + q0 y := rfl
      simp only []
      rw [hφz, h1, h2, eq_ratCast, eq_ratCast]
      push_cast
      ring
    refine ⟨⟨fun j => (α j : ℂ) * z.1 + β j, fun j k hjk => ?_⟩, rfl, ?_⟩
    · have h := hjk
      simp only at h
      rw [key, key] at h
      exact b.2 (mul_left_cancel₀ he' (add_right_cancel h))
    · change l' (φ z) = _
      rw [hl]
      apply Quotient.sound
      exact ⟨e, (u : ℂ) * z.1 + v, he', fun j => key j⟩
  have hx : (ψ x').1 = q0 (a none) := by
    change (x'.1 - q0 y) / q0 D = q0 (a none)
    rw [hx', ha, map_add, map_mul]
    field_simp
    ring
  have hr : profinitePathMap ψ r' ∈ ProfiniteFundamentalGroup (ψ x') := pi_map ψ hr'
  obtain ⟨r0, hr0, h1, h2⟩ := hL (l'.comp φ) (ψ x') hrep' hx (profinitePathMap ψ r') hr
  have hback : profinitePathMap φ (profinitePathMap ψ r') = r' := by
    rw [← profinitePathMap_comp, hψ, hφ, fw_comp_bw_eq_id, gmap_id_apply]
  have hi : ∀ g, profinitePathMap (inc (cf q0 (Function.Embedding.some.trans a'))) (profinitePathMap φ g) =
      profinitePathMap (inc (cf q0 (Function.Embedding.some.trans a))) g := by
    intro g
    rw [← profinitePathMap_comp, hφ, inc_comp_affine_eq_inc]
  have hl : ∀ g, profinitePathMap l' (profinitePathMap φ g) = profinitePathMap (l'.comp φ) g := fun g => (profinitePathMap_comp _ _ g).symm
  refine ⟨profinitePathMap φ r0, ?_, ?_, ?_⟩
  · have := pi_map φ hr0
    rwa [hψ, hφ, fw_bw_apply] at this
  · rw [hi, ← hback, hi, h1]
  · rw [hl, ← hback, hl, h2]

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
