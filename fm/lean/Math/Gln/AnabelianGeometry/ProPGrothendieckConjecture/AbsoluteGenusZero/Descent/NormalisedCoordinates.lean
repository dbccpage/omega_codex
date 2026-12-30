import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
variable {F : Type} [Field F]
theorem exists_action_on_closure {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (γ : E → RingAut F) (S : Set F) (h1 : ∀ e, ∀ z ∈ S, γ e z ∈ S)
    (h2 : ∀ e e', ∀ z ∈ S, γ (e * e') z = γ e (γ e' z)) (h4 : ∀ z ∈ S, ∀ᶠ e in nhds 1, γ e z = z) :
    ∃ Φ : E →* RingAut (Subfield.closure S), (∀ e z, (Φ e z).1 = γ e z) ∧ ∀ z, IsOpen {e | Φ e z = z} := by
  have a1 : ∀ e, ∀ z ∈ Subfield.closure S, γ e z ∈ Subfield.closure S := fun e z hz =>
    (Subfield.closure_le (t := (Subfield.closure S).comap (γ e : F →+* F))).2 (fun y hy => Subfield.subset_closure (h1 e y hy)) hz
  have a2 : ∀ e e', ∀ z ∈ Subfield.closure S, γ (e * e') z = γ e (γ e' z) := fun e e' z hz =>
    (Subfield.closure_le (t := RingHom.eqLocusField (γ (e * e') : F →+* F) ((γ e : F →+* F).comp (γ e' : F →+* F)))).2 (h2 e e') hz
  have a3 : ∀ z ∈ Subfield.closure S, γ 1 z = z := fun z hz => (γ 1).injective (by rw [← a2 1 1 z hz, mul_one])
  have a4 : ∀ z ∈ Subfield.closure S, ∀ᶠ e in nhds 1, γ e z = z := fun z hz => by
    induction hz using Subfield.closure_induction with
    | mem x hx => exact h4 x hx
    | one => exact .of_forall fun e => map_one _
    | add x y _ _ a b => filter_upwards [a, b] with e a b; rw [map_add, a, b]
    | neg x _ a => filter_upwards [a] with e a; rw [map_neg, a]
    | inv x _ a => filter_upwards [a] with e a; rw [map_inv₀, a]
    | mul x y _ _ a b => filter_upwards [a, b] with e a b; rw [map_mul, a, b]
  let Φ : E →* RingAut (Subfield.closure S) := MonoidHom.mk' (fun e =>
    { toFun := fun z => ⟨γ e z, a1 e z z.2⟩
      invFun := fun z => ⟨γ e⁻¹ z, a1 _ z z.2⟩
      left_inv := fun z => Subtype.ext ((a2 _ _ _ z.2).symm.trans (by rw [inv_mul_cancel, a3 _ z.2]))
      right_inv := fun z => Subtype.ext ((a2 _ _ _ z.2).symm.trans (by rw [mul_inv_cancel, a3 _ z.2]))
      map_mul' := fun x y => Subtype.ext (map_mul (γ e) (x : F) y)
      map_add' := fun x y => Subtype.ext (map_add (γ e) (x : F) y) })
    fun d e => RingEquiv.ext fun z => Subtype.ext (a2 d e z z.2)
  exact ⟨Φ, fun _ _ => rfl, fun z => ((MulAction.stabilizer _ z).comap Φ).isOpen_of_mem_nhds (g := 1) ((a4 z z.2).mono fun e h => Subtype.ext h)⟩
variable (L : Subfield F)
theorem crossRatio_mem_subfield {a b c w : F} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hw : w ∈ L) : xr a b c w ∈ L :=
  div_mem (mul_mem (sub_mem hw ha) (sub_mem hc hb)) (mul_mem (sub_mem hw hb) (sub_mem hc ha))
theorem mem_of_crossRatio_mem {a b c w : F} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (h : xr a b c w ∈ L) : w ∈ L := by
  by_cases e : w = b
  · exact e ▸ hb
  have := sub_ne_zero.2 e
  have := sub_ne_zero.2 ca
  have := sub_ne_zero.2 cb
  have := sub_ne_zero.2 ab.symm
  have q : xr a b c w * (c - a) - (c - b) = (c - b) * (b - a) / (w - b) := by unfold xr; field_simp; ring
  have r : w = b + (c - b) * (b - a) / (xr a b c w * (c - a) - (c - b)) := by rw [q]; field_simp; ring
  rw [r]
  exact add_mem hb (div_mem (mul_mem (sub_mem hc hb) (sub_mem hb ha)) (sub_mem (mul_mem h (sub_mem hc ha)) (sub_mem hc hb)))
theorem crossRatio_mem_of_crossRatio_mem {I : Type} (v : I → F) (w : F) (hL : ∀ a b c d, xr (v a) (v b) (v c) (v d) ∈ L) {a b c : I} (ab : v a ≠ v b) (ca : v c ≠ v a) (cb : v c ≠ v b)
    (h : xr (v a) (v b) (v c) w ∈ L) (a' b' c' : I) : xr (v a') (v b') (v c') w ∈ L := by
  by_cases e : ∃ d, w = v d
  · obtain ⟨d, rfl⟩ := e
    exact hL ..
  have n : ∀ d, w - v d ≠ 0 := fun d h => e ⟨d, sub_eq_zero.1 h⟩
  let G := fun a b => ∀ c, xr (v a) (v b) (v c) w ∈ L
  have s : ∀ a b c, v c ≠ v a → v c ≠ v b → xr (v a) (v b) (v c) w ∈ L → G a b := fun a b c ca cb h d => by
    have := sub_ne_zero.2 ca
    have := sub_ne_zero.2 cb
    have := n b
    have q : xr (v a) (v b) (v d) w = xr (v a) (v b) (v c) w * xr (v a) (v b) (v d) (v c) := by unfold xr; field_simp
    exact q ▸ mul_mem h (hL ..)
  have i : ∀ a b, G a b → G b a := fun a b h c => by
    have q : xr (v b) (v a) (v c) w = (xr (v a) (v b) (v c) w)⁻¹ := by unfold xr; rw [inv_div]
    exact q ▸ inv_mem (h c)
  have m : ∀ a b c, v a ≠ v b → G a b → G c b := fun a b c ab h => by
    by_cases ca : v c = v a
    · intro d; rw [ca]; exact h d
    refine s c b a (Ne.symm ca) ab ?_
    have := sub_ne_zero.2 ca
    have := sub_ne_zero.2 (Ne.symm ca)
    have := n b
    have q : xr (v c) (v b) (v a) w = 1 - xr (v a) (v b) (v c) w := by unfold xr; field_simp; ring
    exact q ▸ sub_mem (one_mem _) (h c)
  have g := s a b c ca cb h
  by_cases t : v a' = v b
  · have : G a a' := fun d => by rw [t]; exact g d
    exact i _ _ (m a a' b' (t ▸ ab) this) c'
  · exact i _ _ (m b a' b' (Ne.symm t) (i _ _ (m a b a' ab g))) c'
end ProPGrothendieck.AbsoluteGenusZero
