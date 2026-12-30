import Gln.AnabelianGeometry.CoveringTowers.Action.GenericFibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Hopf

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T₀ : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] {K : Crowell p T} {K₀ : Crowell p T₀} {j : T →ₜ* T₀}

private theorem trace_toMatrix_shift {r : ℕ} {x : Fin 2 ⊕ Fin r × ZMod p → T} (hx : IsBasis p x)
    {τ : T →ₜ* T} {n : ZMod p} (hn : n ≠ 0) (hl : ∀ i, τ (x (.inl i)) = x (.inl i))
    (hr : ∀ l i, τ (x (.inr (l, i))) = x (.inr (l, i + n))) : (K.toMatrix K τ).trace = 2 := by
  have := K.isFree
  have h : K.toMatrix K τ =
      LinearMap.toMatrix K.isBasis.moduleBasis K.isBasis.moduleBasis (PadicModule.map p τ) := by
    ext i l
    rw [LinearMap.toMatrix_apply, IsBasis.moduleBasis_apply]
    rfl
  rw [h, ← LinearMap.trace_eq_matrix_trace, LinearMap.trace_eq_matrix_trace _ hx.moduleBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, hl, hr, hn]

private theorem exists_inverse_deck (K : Crowell p T) {r : ℕ} {σ : T →ₜ* T} (c : CyclicCover p r j σ) :
    ∃ τ : T →ₜ* T, σ.comp τ = .id T ∧ (K.toMatrix K τ).trace = 2 := by
  have := K.isFree
  have := IsFree.t2Space p T
  refine ⟨c.isBasis_up.constr fun i => c.up (i.map id (Prod.map id (· + -1))),
    c.isBasis_up.hom_ext ?_, trace_toMatrix_shift c.isBasis_up (n := -1) (by simp) (by simp) (by simp)⟩
  rintro (i | ⟨l, i⟩) <;> simp [c.deck_inl, c.deck_inr]

theorem augmentation_reidemeisterTrace_deck {r : ℕ} {σ : T →ₜ* T} (c : CyclicCover p r j σ)
    (φ : K.ChainMap K σ) : Iwasawa.augmentation p T (φ.middle.trace - φ.bottom - φ.top) = 0 := by
  obtain ⟨τ, hστ, hτ⟩ := exists_inverse_deck K c
  have hσ : (K.toMatrix K σ).trace = 2 :=
    trace_toMatrix_shift c.isBasis_up one_ne_zero c.deck_inl c.deck_inr
  have hinv : K.toMatrix K τ * K.toMatrix K σ = 1 := by
    rw [mul_eq_one_comm, ← Crowell.toMatrix_comp, hστ, K.toMatrix_id]
  have htop := congrArg (fun A => (K.toMatrix K τ * A * K.form⁻¹).trace) φ.augmentation_top_smul
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, ← mul_assoc, hinv, one_mul,
    mul_nonsing_inv_cancel_right _ _ K.isUnit_det_form,
    trace_conj ((isUnit_iff_isUnit_det _).2 K.isUnit_det_form), trace_transpose, hσ, hτ,
    smul_eq_mul] at htop
  rw [map_sub, map_sub, AddMonoidHom.map_trace, φ.map_augmentation_middle, trace_smul, hσ,
    mul_right_cancel₀ two_ne_zero htop, smul_eq_mul]
  ring

private theorem eq_of_mul_down_pow {r : ℕ} {σ : T →ₜ* T} (c : CyclicCover p r j σ) (i i' : ZMod p) (y : T)
    (h : j y * c.down (.inl 0) ^ i.val = c.down (.inl 0) ^ i'.val) : i = i' := by
  have hy : PadicInt.toZMod ((c.isBasis_down.coord (.inl 0)).comp j y).toAdd = 0 := by
    rw [c.isBasis_up.toAdd_map_eq_sum]
    simp [c.map_zero, c.map_one, c.map_inr]
  have h := congrArg (fun t => PadicInt.toZMod (c.isBasis_down.coord (.inl 0) t).toAdd) h
  simp only [map_mul, toAdd_mul, map_add, map_pow, toAdd_pow, map_nsmul] at h
  simpa [show PadicInt.toZMod (c.isBasis_down.coord (.inl 0) (j y)).toAdd = 0 from hy] using h

theorem not_deck_scalar {r : ℕ} {σ : T →ₜ* T} (c : CyclicCover p r j σ)
    (f : K.Transition K₀ j) (φ : K.Transition K σ)
    {u : Iwasawa p T} (hu : IsUnit u) : ¬ ∀ v, f.hom (φ.hom v) = f.hom (u • v) := by
  intro h
  have := K₀.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T₀
  have := IsFree.t2Space p T₀
  obtain ⟨τ, hτ, -⟩ := exists_inverse_deck K c
  obtain ⟨ψ, hψ⟩ := φ.isSemilinear.exists_chainMap
    (Crowell.isOpen_range_of_surjective fun x => ⟨τ x, DFunLike.congr_fun hτ x⟩)
  have hj : j (c.up (.inl 1)) ≠ 1 := c.map_one ▸ c.isBasis_down.ne_one _
  have hjσ : j.comp σ = j := c.isBasis_up.hom_ext <| by
    rintro (i | ⟨l, i⟩) <;> simp [c.deck_inl, c.deck_inr, c.map_inr]
  let θ := (algebraMap _ (FractionRing (Iwasawa p T₀))).comp (Iwasawa.map p j).toRingHom
  have hθ (a) : θ a = 0 ↔ Iwasawa.map p j a = 0 :=
    IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Iwasawa p T₀)) (x := Iwasawa.map p j a)
  obtain ⟨F⟩ := K.nonempty_fibre (φ := θ)
    ⟨_, Iwasawa.of_sub_one_mem _, Ne.isUnit (mt (hθ _).1 (map_of_sub_one_ne_zero hj))⟩
  have hrank : K.rank - 2 = Nat.card (ZMod p) * (K₀.rank - 2) := by
    simp [K.rank_eq_card c.isBasis_up, K₀.rank_eq_card c.isBasis_down, mul_comm]
  have htrace := ψ.trace_fibre F (B := θ u • 1) (fun a => by simp [θ, Iwasawa.map_map, hjσ]) fun v => by
    rw [hψ, eq_of_transition_eq ⟨_, hj⟩ f (eq_of_mul_down_pow c) hrank hθ F.map (h v),
      F.map.map_smulₛₗ, smul_mulVec, one_mulVec]
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ← map_natCast θ, ← map_mul, ← sub_eq_zero,
    ← map_sub, hθ] at htrace
  have hzero := congrArg (Iwasawa.augmentation p T₀) htrace
  rw [Iwasawa.augmentation_map, map_sub, augmentation_reidemeisterTrace_deck c, sub_zero, map_zero,
    map_mul, (hu.map _).mul_right_eq_zero, map_natCast, Nat.cast_eq_zero] at hzero
  have := K.four_le
  omega

end MainClauses.AnabelianReciprocity.Tower.Action
