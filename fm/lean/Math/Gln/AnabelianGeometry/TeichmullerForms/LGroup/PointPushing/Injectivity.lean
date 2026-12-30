import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Centraliser

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
open Function SurfaceGroup

variable {g n : ℕ}

def proPush : ProSurface g (n + 1) →ₜ* Aut (ProSurface g (n + 1)) := Completion.lift (hatAut.comp pushHom)

@[simp] theorem proPush_η (w : SurfaceGroup g (n + 1)) : proPush (η w) = hatAut (pushHom w) := Completion.lift_η ..

@[simp] theorem proPush_apply_τ : ∀ w : ProSurface g (n + 1), proPush w (η τ) = η τ :=
  Completion.ext (by simp) ((Aut.continuous_apply _).comp (map_continuous _))

@[simp] theorem fill_τ : fillLast (τ (g := g) (n := n)) = 1 := by simp [τ]

theorem fill_of_mem_lastInertia {w} (hw : w ∈ lastInertia g n) : hat fillLast w = 1 := by
  obtain ⟨m, rfl⟩ := mem_lastInertia.1 hw
  simp

theorem fill_proPush (w z : ProSurface g (n + 1)) :
    hat fillLast (proPush w z) = hat fillLast w * hat fillLast z * (hat fillLast w)⁻¹ := by
  revert w
  refine Completion.ext (fun w => ?_) ((map_continuous _).comp ((Aut.continuous_apply _).comp (map_continuous _)))
  revert z
  exact Completion.ext (by simp [map_pushHom _ fill_τ])

theorem proPush_of_fill_eq_one {w : ProSurface g (n + 1)} (h : hat fillLast w = 1) :
    ∃ γ ∈ lastInertia g n, inn γ = proPush w := by
  let N := ((lastInertia g n).map inn).comap proPush.1
  have : N.Normal := ⟨fun w ⟨γ, hγ, (e : inn γ = proPush w)⟩ z => ⟨γ, hγ, show _ = proPush _ by
    simp [← e, conj_innerAut, apply_of_mem_lastInertia (proPush_apply_τ z) hγ]⟩⟩
  refine Subgroup.topologicalClosure_minimal (t := N) _ ?_
    (((Subgroup.isClosed_topologicalClosure _).isCompact.image continuous_innerAut).isClosed.preimage proPush.2)
    ((hat_eq_one_iff (fill_surjective _)).1 h)
  rw [Subgroup.map_le_iff_le_comap, ker_fill]
  refine Subgroup.normalClosure_le_normal (Set.forall_mem_image.2 fun i (hi : n ≤ i.1) => ?_)
  obtain rfl : i = .last n := le_antisymm i.le_last hi
  obtain ⟨e, he⟩ := pushHom_τ (g := g) (n := n)
  exact ⟨_, τ_zpow_mem e, show _ = proPush (η τ) by simp [he]⟩

theorem mem_lastInertia_iff {β : Aut (ProSurface g (n + 1))} (h : β (η τ) = η τ) (w) :
    β w ∈ lastInertia g n ↔ w ∈ lastInertia g n :=
  ⟨fun hw => EquivLike.injective β (apply_of_mem_lastInertia h hw) ▸ hw,
    fun hw => (apply_of_mem_lastInertia h hw).symm ▸ hw⟩

variable (hyp : 2 < 2 * g + n)
include hyp

theorem pointPushing_lemma1 {β : Aut (ProSurface g (n + 1))}
    (hc : ∀ w, β w ∈ lastInertia g n ↔ w ∈ lastInertia g n) (h : ∀ w, hat fillLast (β w) = hat fillLast w)
    (hβ : ∀ x, ∃ γ w, β * hatAut (push x) * β⁻¹ = inn γ * proPush w) : ∃ γ ∈ lastInertia g n, β = inn γ := by
  refine eq_innerAut_of_commutator hyp hc fun x => ?_
  obtain ⟨γ, w, e⟩ := hβ x
  have ht : η τ = γ * η τ * γ⁻¹ := by
    simpa [apply_of_mem_lastInertia (f := hatAut (push x)) (by simp) ((hc (β⁻¹ (η τ))).1 (by simp))]
      using congr($e (η τ))
  have hγ := (inertia_malnormal (γ := γ) (by omega) (τ_ne_one hyp x) τ_mem (by rw [← ht]; exact τ_mem)).2
  rw [← pushHom_gen, ← proPush_η, mul_inv_eq_iff_eq_mul] at e
  have hw : hat fillLast (η (gen x)) = hat fillLast w :=
    innerAut_injective hyp <| Aut.ext <| (hat_surjective (fill_surjective (n.le_add_right 1))).forall.2 fun z => by
      simpa [h, fill_proPush, fill_of_mem_lastInertia hγ, -proPush_η] using congr(hat fillLast ($e z))
  obtain ⟨δ, hδ, e'⟩ := proPush_of_fill_eq_one (w := η (gen x) * w⁻¹) (by simp [← hw])
  refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), ?_⟩
  rw [← pushHom_gen, ← proPush_η, mul_assoc, e]
  simp [e', mul_assoc]

open DihedralGroup in
theorem exists_eq_zpow {γ} (hγ : γ ∈ lastInertia g n) (h : ∀ w, ∃ w', η w' = γ * η w * γ⁻¹) :
    ∃ k : ℤ, γ = η τ ^ k := by
  obtain ⟨χ, x, ht, hx⟩ : ∃ (χ : SurfaceGroup g (n + 1) →* DihedralGroup 0) (x : _), χ τ = r 2 ∧ χ x = sr 0 := by
    rcases g with _ | g
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact ⟨ofValues (Sum.elim 1 (Sum.elim 1 (Fin.cons (sr 0) (Fin.cons (sr (-2)) 1)))), gen (.inr (.inr 0)),
        by rw [ofValues_τ, prefixWord_eq_surfaceWord]; simp [AnabelianReciprocityLaw.surfaceWord, Pi.one_def], by simp⟩
    · exact ⟨ofValues (Sum.elim (Fin.cons (sr 0) 1) (Sum.elim (Fin.cons (r 1) 1) 1)), gen (.inl 0),
        by rw [ofValues_τ, prefixWord_eq_surfaceWord]; norm_num [AnabelianReciprocityLaw.surfaceWord], by simp⟩
  obtain ⟨w, hw⟩ := h x
  obtain ⟨j, hj⟩ : ∃ j : ℤ, χ w = r j.cast ∨ χ w = sr j.cast := by
    rcases χ w with j | j
    exacts [⟨j, .inl rfl⟩, ⟨j, .inr rfl⟩]
  refine ⟨-j / 4, eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_⟩
  set N := 4 * Nat.card Q
  have : NeZero N := ⟨by simp [N, Nat.card_pos.ne']⟩
  let : TopologicalSpace (DihedralGroup N) := ⊥
  have : DiscreteTopology (DihedralGroup N) := ⟨rfl⟩
  obtain ⟨f⟩ : Nonempty (ZMod 0 →+* ZMod N) := ⟨Int.castRingHom _⟩
  obtain ⟨π, hr, hs⟩ : ∃ π : DihedralGroup 0 →* DihedralGroup N, (∀ i, π (r i) = r (f i)) ∧ ∀ i, π (sr i) = sr (f i) :=
    ⟨.mk' (DihedralGroup.rec (r ∘ f) (sr ∘ f)) (by rintro (i | i) (j | j) <;> simp), fun _ => rfl, fun _ => rfl⟩
  let φ := Completion.lift (π.comp χ)
  obtain ⟨_, ⟨h₁, h₂⟩, l, rfl⟩ := mem_closure_iff.1 hγ ({z | q z = q γ} ∩ {z | φ z = φ γ})
    (((isOpen_discrete {q γ}).preimage q.2).inter ((isOpen_discrete {φ γ}).preimage φ.2)) ⟨rfl, rfl⟩
  change q (η τ ^ l) = q γ at h₁
  change φ (η τ ^ l) = φ γ at h₂
  have e := congr(φ $hw)
  simp only [map_mul, map_inv, ← h₂] at e
  obtain ⟨d, hd⟩ : (N : ℤ) ∣ j + 4 * l := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases hj with hj | hj <;> simp [φ, hj, ht, hx, hr, hs, map_ofNat] at e
    push_cast
    linear_combination e
  have : l = -j / 4 + Nat.card Q * d := by simp only [N, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hd; omega
  simp [← h₁, this, zpow_add, zpow_mul]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
