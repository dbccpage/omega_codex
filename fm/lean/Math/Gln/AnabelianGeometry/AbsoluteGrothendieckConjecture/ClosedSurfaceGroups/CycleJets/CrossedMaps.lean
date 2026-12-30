import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

def isCrossedMap (V N : Subgroup F) (ω : V →* Rˣ) (f : F → R) : Prop :=
  Continuous f ∧ (∀ (v : V) (y : F), f (v * y) = f v + ω v * f y) ∧ ∀ r ∈ N, f r = 0

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem quotient_mk_mul_of_mem (V : Subgroup F) [hV : V.Normal] (v : V) (y : F) :
    (QuotientGroup.mk (v * y) : F ⧸ V) = QuotientGroup.mk y := by
  rw [QuotientGroup.eq]
  have := hV.conj_mem _ (V.inv_mem v.2) y⁻¹
  convert this using 1
  group

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem exists_coset_section_extending (V : Subgroup F) [hV : V.Normal] {ι : Type} (t : ι → F)
    (ht : Function.Injective fun e => (QuotientGroup.mk (t e) : F ⧸ V)) :
    ∃ τ : F ⧸ V → F, (∀ y : F, y * (τ (QuotientGroup.mk y))⁻¹ ∈ V) ∧ ∀ e, τ (QuotientGroup.mk (t e)) = t e := by
  let τ : F ⧸ V → F := Function.extend (fun e => (QuotientGroup.mk (t e) : F ⧸ V)) t Quotient.out
  have h2 : ∀ e, τ (QuotientGroup.mk (t e)) = t e := fun e => ht.extend_apply t _ e
  have h1 : ∀ q, (QuotientGroup.mk (τ q) : F ⧸ V) = q := by
    intro q
    by_cases hq : ∃ e, (QuotientGroup.mk (t e) : F ⧸ V) = q
    · obtain ⟨e, rfl⟩ := hq
      rw [h2]
    · have : τ q = q.out := Function.extend_apply' _ _ _ hq
      rw [this]
      exact QuotientGroup.out_eq' q
  exact ⟨τ, fun y => hV.mem_comm (QuotientGroup.eq.1 (h1 (QuotientGroup.mk y))), h2⟩

theorem exists_crossedMap_extension (V N : Subgroup F) [hV : V.Normal] (hVo : IsOpen (V : Set F)) (hN : N ≤ V) (ω : V →* Rˣ)
    (hω : Continuous fun v => (ω v : R)) (φ : V → R) (hφ : ProPSurfaceGroupDuality.IsCoc ω φ)
    (h0 : ∀ v : V, (v : F) ∈ N → ω v = 1 ∧ φ v = 0) {ι : Type} (t : ι → F)
    (ht : Function.Injective fun e => (QuotientGroup.mk (t e) : F ⧸ V)) (μ : ι → R) :
    ∃ (f : F → R) (c : R), isCrossedMap V N ω f ∧ (∀ v : V, f v = φ v + c * (ω v - 1)) ∧ ∀ e, f (t e) = μ e - c := by
  obtain ⟨τ, h1, h2⟩ := exists_coset_section_extending V t ht
  have : DiscreteTopology (F ⧸ V) := QuotientGroup.discreteTopology hVo
  let μ' : F ⧸ V → R := Function.extend (fun e => (QuotientGroup.mk (t e) : F ⧸ V)) μ 0
  have h3 : ∀ e, μ' (QuotientGroup.mk (t e)) = μ e := fun e => ht.extend_apply μ _ e
  let w : F → V := fun y => ⟨_, h1 y⟩
  have hw : Continuous w := Continuous.subtype_mk (continuous_id.mul
    ((continuous_of_discreteTopology (f := τ)).comp QuotientGroup.continuous_mk).inv) _
  have hwm : ∀ (v : V) (y : F), w (v * y) = v * w y := fun v y => Subtype.ext (by
    show (v : F) * y * (τ (QuotientGroup.mk (v * y)))⁻¹ = v * (y * (τ (QuotientGroup.mk y))⁻¹)
    rw [quotient_mk_mul_of_mem, mul_assoc])
  let g : F → R := fun y => φ (w y) + ω (w y) * μ' (QuotientGroup.mk y)
  have hg : ∀ (v : V) (y : F), g (v * y) = φ v + ω v * g y := fun v y => by
    simp only [g, hwm, quotient_mk_mul_of_mem, hφ.2, map_mul, Units.val_mul]
    ring
  have hv : ∀ v : V, g v - g 1 = φ v + g 1 * (ω v - 1) := fun v => by
    have := hg v 1
    rw [mul_one] at this
    rw [this]
    ring
  have hφ1 : φ 1 = 0 := by
    have := hφ.2 1 1
    simpa using this
  refine ⟨fun y => g y - g 1, g 1, ⟨?_, fun v y => ?_, fun r hr => ?_⟩, hv, fun e => ?_⟩
  · exact ((hφ.1.comp hw).add ((hω.comp hw).mul
      ((continuous_of_discreteTopology (f := μ')).comp QuotientGroup.continuous_mk))).sub continuous_const
  · show g (v * y) - g 1 = g v - g 1 + ω v * (g y - g 1)
    rw [hv, hg]
    ring
  · obtain ⟨e1, e2⟩ := h0 ⟨r, hN hr⟩ hr
    have := hv ⟨r, hN hr⟩
    rw [e1, e2] at this
    simpa using this
  · have : w (t e) = 1 := Subtype.ext (by
      show t e * (τ (QuotientGroup.mk (t e)))⁻¹ = 1
      rw [h2, mul_inv_cancel])
    show φ (w (t e)) + ω (w (t e)) * μ' (QuotientGroup.mk (t e)) - g 1 = _
    rw [this, hφ1, h3]
    simp

omit [IsTopologicalGroup F] [IsTopologicalRing R] in
theorem crossed_map_mul_right_of_mem {V N : Subgroup F} [hNn : N.Normal] (hN : N ≤ V) {ω : V →* Rˣ}
    (hω : ∀ v : V, (v : F) ∈ N → ω v = 1) {f : F → R} (hf : isCrossedMap V N ω f) (y : F) {r : F} (hr : r ∈ N) :
    f (y * r) = f y := by
  have hc := hNn.conj_mem r hr y
  have := hf.2.1 ⟨_, hN hc⟩ y
  rw [hω _ hc, hf.2.2 _ hc] at this
  simpa using this

omit [IsTopologicalGroup F] [IsTopologicalRing R] in
theorem isCoc_of_crossed_map {V N : Subgroup F} {ω : V →* Rˣ} {f : F → R} (hf : isCrossedMap V N ω f) :
    ProPSurfaceGroupDuality.IsCoc ω fun v : V => f v :=
  ⟨hf.1.comp continuous_subtype_val, fun v w => hf.2.1 v w⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
