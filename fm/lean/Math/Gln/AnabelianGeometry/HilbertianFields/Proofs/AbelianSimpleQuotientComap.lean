import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem AbelianSimpleComap.exists_subgroup_map_mul {G H : Type} [Group G] [Group H] (φ : G →* H) (W : Subgroup G) (U' : Subgroup H)
    (h : ∀ w ∈ W, ∀ u ∈ U', φ w * u * (φ w)⁻¹ ∈ U') : ∃ P : Subgroup H, ∀ x, x ∈ P ↔ ∃ w ∈ W, (φ w)⁻¹ * x ∈ U' := by
  refine ⟨{ carrier := {x | ∃ w ∈ W, (φ w)⁻¹ * x ∈ U'}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun x => Iff.rfl⟩
  · rintro x y ⟨w, hw, hx⟩ ⟨w', hw', hy⟩
    refine ⟨w * w', W.mul_mem hw hw', ?_⟩
    have h1 := U'.mul_mem (h _ (W.inv_mem hw') _ hx) hy
    have e : (φ (w * w'))⁻¹ * (x * y) = φ w'⁻¹ * ((φ w)⁻¹ * x) * (φ w'⁻¹)⁻¹ * ((φ w')⁻¹ * y) := by
      rw [map_mul, map_inv]; group
    rw [e]; exact h1
  · exact ⟨1, W.one_mem, by rw [map_one, inv_one, mul_one]; exact U'.one_mem⟩
  · rintro x ⟨w, hw, hx⟩
    refine ⟨w⁻¹, W.inv_mem hw, ?_⟩
    have h1 := h _ hw _ (U'.inv_mem hx)
    have e : (φ w⁻¹)⁻¹ * x⁻¹ = φ w * ((φ w)⁻¹ * x)⁻¹ * (φ w)⁻¹ := by
      rw [map_inv]; group
    rw [e]; exact h1

theorem abelian_simple_quotient_comap : HilbertianFields.AbelianSimpleQuotientComap := by
  intro G H _ _ φ B B' U' hB hN hU
  obtain ⟨hUB, hNU, hc⟩ := hU
  have hφ : ∀ b ∈ B, φ b ∈ B' := fun b hb => hB ⟨b, hb, rfl⟩
  have mem : ∀ x, x ∈ B ⊓ U'.comap φ ↔ x ∈ B ∧ φ x ∈ U' := fun x => Iff.rfl
  refine ⟨inf_le_left, ?_, ?_⟩
  · intro b hb u hu
    rw [mem] at hu ⊢
    refine ⟨B.mul_mem (B.mul_mem hb hu.1) (B.inv_mem hb), ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hNU _ (hφ b hb) _ hu.2
  rcases hc with hc | hc
  · left
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [mem]
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      exact B.mul_mem (B.mul_mem (B.mul_mem ha hb) (B.inv_mem ha)) (B.inv_mem hb)
    · rw [map_commutatorElement]
      exact hc (Subgroup.commutator_mem_commutator (hφ a ha) (hφ b hb))
  · right
    intro W hUW hWB hNW
    have aux : ∀ (V : Subgroup G) (P : Subgroup H), V ≤ B → (∀ x, x ∈ P ↔ ∃ w ∈ V, (φ w)⁻¹ * x ∈ U') →
        U' ≤ P ∧ P ≤ B' ∧ ∀ w ∈ V, φ w ∈ P := by
      intro V P hV hP
      refine ⟨fun u hu => (hP u).2 ⟨1, V.one_mem, by rw [map_one, inv_one, one_mul]; exact hu⟩, fun x hx => ?_,
        fun w hw => (hP _).2 ⟨w, hw, by rw [inv_mul_cancel]; exact U'.one_mem⟩⟩
      obtain ⟨w, hw, hx⟩ := (hP x).1 hx
      have := B'.mul_mem (hφ w (hV hw)) (hUB hx)
      rwa [mul_inv_cancel_left] at this
    obtain ⟨P, hP⟩ := AbelianSimpleComap.exists_subgroup_map_mul φ B U' fun w hw u hu => hNU _ (hφ w hw) u hu
    obtain ⟨Q, hQ⟩ := AbelianSimpleComap.exists_subgroup_map_mul φ W U' fun w hw u hu => hNU _ (hφ w (hWB hw)) u hu
    obtain ⟨p1, p2, p3⟩ := aux B P le_rfl hP
    obtain ⟨q1, q2, q3⟩ := aux W Q hWB hQ
    have nP : NormalizesSubgroup₃ B' P := by
      intro b hb x hx
      obtain ⟨w, hw, hx⟩ := (hP x).1 hx
      obtain ⟨w', hw', e⟩ := hN b hb (φ w) ⟨w, hw, rfl⟩
      refine (hP _).2 ⟨w', hw', ?_⟩
      have e2 : (φ w')⁻¹ * (b * x * b⁻¹) = b * ((φ w)⁻¹ * x) * b⁻¹ := by rw [e]; group
      rw [e2]; exact hNU b hb _ hx
    rcases hc P p1 p2 nP with h | h
    · right
      exact le_antisymm hWB fun b hb => hUW ((mem b).2 ⟨hb, h ▸ p3 b hb⟩)
    have nQ : NormalizesSubgroup₃ B' Q := by
      intro b' hb' x hx
      obtain ⟨w, hw, hx⟩ := (hQ x).1 hx
      obtain ⟨b, hb, hv⟩ := (hP b').1 (h.symm ▸ hb')
      refine (hQ _).2 ⟨b * w * b⁻¹, hNW b hb w hw, ?_⟩
      have h1 := hNU _ (B'.inv_mem (hφ w (hWB hw))) _ hv
      have h2 := hNU _ (hφ b hb) _ (U'.mul_mem (U'.mul_mem h1 hx) (U'.inv_mem hv))
      have e : (φ (b * w * b⁻¹))⁻¹ * (b' * x * b'⁻¹) =
          φ b * ((φ w)⁻¹ * ((φ b)⁻¹ * b') * (φ w)⁻¹⁻¹ * ((φ w)⁻¹ * x) * ((φ b)⁻¹ * b')⁻¹) * (φ b)⁻¹ := by
        rw [map_mul, map_mul, map_inv]; group
      rw [e]; exact h2
    rcases hc Q q1 q2 nQ with h' | h'
    · left
      exact le_antisymm (fun w hw => (mem w).2 ⟨hWB hw, h' ▸ q3 w hw⟩) hUW
    · right
      refine le_antisymm hWB fun b hb => ?_
      obtain ⟨w, hw, hx⟩ := (hQ (φ b)).1 (h'.symm ▸ hφ b hb)
      have h1 : w⁻¹ * b ∈ W := hUW ((mem _).2 ⟨B.mul_mem (B.inv_mem (hWB hw)) hb, by rw [map_mul, map_inv]; exact hx⟩)
      have := W.mul_mem hw h1
      rwa [mul_inv_cancel_left] at this

end HilbertianFields.HilbertianProofs
