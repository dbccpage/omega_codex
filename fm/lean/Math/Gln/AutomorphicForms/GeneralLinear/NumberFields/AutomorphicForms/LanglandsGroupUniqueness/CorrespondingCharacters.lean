import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Constancy

open Filter Topology Matrix MeasureTheory Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.TwinP
open ConstP

section
variable {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {ψ : G → ℂ} (h : IsCharacterOn₂ U ψ) {a b : G}
include h
theorem mul (e : ψ 1 = 1) (ha : a ∈ U) (hb : b ∈ U) : ψ (a * b) = ψ a * ψ b := by
  obtain ⟨ρ, k⟩ := IsUnitaryRepCharacter.rep (d := 1) h (by simpa using e)
  have (x : U) : ψ x = (ρ x).1 0 0 := by rw [← congrFun k x]; exact trace_fin_one _
  rw [this ⟨a, ha⟩, this ⟨b, hb⟩, show ψ (a * b) = _ from this (⟨a, ha⟩ * ⟨b, hb⟩), val_mul, mul_apply, Fin.sum_univ_one]
theorem unit (e : ψ 1 = 1) (ha : a ∈ U) : ψ a * star (ψ a) = 1 := by
  rw [← show ψ a⁻¹ = _ from IsUnitaryRepCharacter.inv h ⟨a, ha⟩, ← mul h e ha (inv_mem ha), mul_inv_cancel, e]
theorem conj (ha : a ∈ U) (hb : b ∈ U) : ψ (a⁻¹ * b * a) = ψ b := by simpa using IsUnitaryRepCharacter.conj h ⟨a, ha⟩⁻¹ ⟨b, hb⟩
theorem cont {X : Type} [TopologicalSpace X] {k : X → G} (c : Continuous k) (m : ∀ x, k x ∈ U) : Continuous fun x => ψ (k x) :=
  (IsUnitaryRepCharacter.continuous h).comp (c.subtype_mk m)
theorem pull {H : Type} [Group H] [TopologicalSpace H] (γ : H →ₜ* G) : IsCharacterOn₂ (pre γ U) (ψ ∘ γ) :=
  IsUnitaryRepCharacter.comp h ⟨γ.toMonoidHom.subgroupComap U, (γ.continuous.comp continuous_subtype_val).subtype_mk _⟩
end

theorem isOpenMap {N Γ : Cpt} (κ : N →ₜ* Γ) (o : IsOpen (Set.range κ)) : IsOpenMap κ := by
  have : CompactSpace κ.toMonoidHom.range := isCompact_iff_compactSpace.1 (isCompact_range κ.continuous)
  exact o.isOpenMap_subtype_val.comp (κ.toMonoidHom.rangeRestrict.isOpenMap_of_sigmaCompact κ.toMonoidHom.rangeRestrict_surjective (κ.continuous.subtype_mk _))

theorem haar (N : Cpt) [MeasurableSpace N] [BorelSpace N] : ∃ μ : Measure N, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ :=
  ⟨.haarMeasure ⊤, inferInstance, ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩⟩

theorem mean {N Γ : Cpt} (κ : N →ₜ* Γ) [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {U : Subgroup Γ} {ψ : Γ → ℂ} (h : IsCharacterOn₂ U ψ) (e : ψ 1 = 1) (l : ∀ y m, y⁻¹ * κ m * y ∈ U) {v} (hv : ψ (κ v) = -1) (o : ∀ y ∉ U, ψ (y⁻¹ * κ v * y) = 1) (y) :
    ∫ m, ψ (y⁻¹ * κ m * y) * star (ψ (κ m)) ∂μ = if y ∈ U then 1 else 0 := by
  have l' m : κ m ∈ U := by simpa using l 1 m
  split_ifs with u
  · simp only [conj h u (l' _), unit h e (l' _)]; simp
  · have := integral_mul_left_eq_self (μ := μ) (fun m => ψ (y⁻¹ * κ m * y) * star (ψ (κ m))) v
    have t m : y⁻¹ * κ (v * m) * y = (y⁻¹ * κ v * y) * (y⁻¹ * κ m * y) := by rw [map_mul]; group
    simp only [t, mul h e (l _ _) (l _ _), o y u] at this
    simp only [map_mul, mul h e (l' _) (l' _), hv, neg_mul, one_mul, star_neg, mul_neg, integral_neg] at this
    linear_combination (-1 / 2) * this

end TwinP
open TwinP ConstP
theorem s_twin (h2 : St_ops) (h5 : St_pair) (h10 : St_const) (h11 : St_small) : St_twin := by
  intro G G' Γ γ γ' R b U uo f hf
  have := b.1.td
  have ho : IsOpen (pre γ U : Set G) := uo.preimage γ.continuous
  have ho' : IsOpen (pre γ' U : Set G') := uo.preimage γ'.continuous
  obtain ⟨e, ρ, hρ⟩ := id hf
  obtain ⟨d, π, hπ⟩ := (h11 G Γ γ b.2.1.1).2 _ e ρ ho
  obtain ⟨π', -, p⟩ := (h5 G G' R b.2.2.2.1).2.2.1 d π
  have vo := (h11 G' Γ γ' b.2.2.1.1).1 d π'
  generalize componentMapKernel π = M at p hπ
  generalize componentMapKernel π' = M' at p vo
  obtain ⟨part, h10⟩ := h10 G' G Γ γ' γ _ (based_symm b)
  obtain ⟨im, close⟩ := h10 _ _ (pair_symm p)
  have MH {n} (h : n ∈ M) : γ n ∈ U := by obtain ⟨x, -, rfl⟩ := hπ h; exact x.2
  have fM {n x} (h : n ∈ M) (hx : x ∈ pre γ U) : f (n * x) = f x := by
    obtain ⟨n, k, rfl⟩ := hπ h
    rw [← congrFun hρ ⟨x, hx⟩]
    refine (congrFun hρ (n * ⟨x, hx⟩)).symm.trans ?_
    rw [tr, map_mul, mem_continuousHomKer_iff.1 k, one_mul, tr]
  have v : IsOpenNormal (M'.map γ'.toMonoidHom) := ⟨p.2.1.map _ b.2.2.1.1, vo⟩
  have VU : M'.map γ'.toMonoidHom ≤ U := fun x h => by obtain ⟨n, k, rfl⟩ := im.le h; exact MH k
  obtain ⟨ψ, hψ, ψ1, _, ⟨v₀, vm, rfl⟩, hv, hy⟩ := b.1.char _ U v VU
  let H := G.sub _ (Subgroup.isClosed_of_isOpen _ ho)
  let H' := G'.sub _ (Subgroup.isClosed_of_isOpen _ ho')
  have hI := (h2 G (pre γ U) (f * ψ ∘ γ)).2.1 ho ((h2 H ⊤ _).1 _ hf (pull hψ γ)).1
  obtain ⟨I', hI', tw⟩ := b.2.2.2.1.1.twin _ hI
  have hJ : IsCharacterOn₂ (pre γ' U) (I' * star (ψ ∘ γ')) := ((h2 H' ⊤ _).1 _ (hI'.isCharacterOn_of_isUnitaryCharacter _) ((h2 H' ⊤ _).1 _ (pull hψ γ') (pull hψ γ')).2).1
  have nc : IsClosed (M'.subgroupOf (pre γ' U) : Set H') := p.2.2.2.1.preimage continuous_subtype_val
  let N := H'.sub _ nc
  have : CompactSpace N := N.cpt
  borelize N.G
  obtain ⟨μ, _, _⟩ := haar N
  refine ⟨fun g' => ∫ m : N, (I' * star (ψ ∘ γ')) (m.1.1 * g') ∂μ, (h2 H' _ _).2.2 (p.2.1.subgroupOf _) nc hJ μ, fun g g' s gu => ?_⟩
  let κ : N →ₜ* Γ := γ'.comp ((incl _).comp (incl _))
  have kv (m : N) : κ m ∈ M'.map γ'.toMonoidHom := ⟨_, m.2, rfl⟩
  have l y (m : N) : y⁻¹ * κ m * y ∈ U := VU (v.1.conj_mem' _ (kv m) y)
  have ko : IsOpenMap κ := isOpenMap κ (by
    convert vo using 1
    exact (Set.range_subset_iff.2 kv).antisymm fun _ ⟨m, h, e⟩ => ⟨⟨⟨m, VU ⟨m, h, rfl⟩⟩, h⟩, e⟩)
  have := (pre γ U).quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (G ⧸ pre γ U)
  let a (c : G ⧸ pre γ U) : ℂ := if c.out⁻¹ * g * c.out ∈ pre γ U then (f * ψ ∘ γ) (c.out⁻¹ * g * c.out) else 0
  have ct y : Continuous fun m => ψ (y⁻¹ * κ m * y) := cont hψ (by fun_prop) (l y)
  have key : (fun m : N => I' (m.1.1 * g')) = fun m => ∑ c, a c * ψ ((γ c.out)⁻¹ * κ m * γ c.out) := by
    refine Continuous.ext_on (b.1.dense.preimage ((isOpenMap_mul_right (γ' g')).comp ko)) (hI'.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
      (continuous_finsetSum _ fun c _ => continuous_const.mul (ct _)) fun m om => ?_
    obtain ⟨h, r, eh⟩ := part (m.1.1 * g')
    obtain ⟨z, zk, zm⟩ := close vo g' g _ h (s0_symm s) ⟨r, eh, by rw [map_mul]; exact om⟩ (by simpa [mul_assoc] using p.2.1.conj_mem' _ m.2 g')
    have nm : z⁻¹ * h * z * g⁻¹ ∈ M := by convert p.1.conj_mem _ zm (g * z⁻¹) using 1; group
    have nk : γ (z⁻¹ * h * z * g⁻¹) = κ m := by
      simp only [map_mul, map_inv, mem_continuousHomKer_iff.1 zk, ← eh, s.2.1]; simp [κ]; rfl
    show I' _ = _
    rw [← tw _ _ r, ← hI.conj z⁻¹, show z⁻¹ * h * z⁻¹⁻¹ = z⁻¹ * h * z * g⁻¹ * g by group]
    generalize z⁻¹ * h * z * g⁻¹ = n at nm nk
    rw [ind, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    have cm := p.1.conj_mem' _ nm c.out
    rw [show c.out⁻¹ * (n * g) * c.out = c.out⁻¹ * n * c.out * (c.out⁻¹ * g * c.out) by group]
    simp only [a, (pre γ U).mul_mem_cancel_left (MH cm)]
    split_ifs with u
    · rw [Pi.mul_apply, Pi.mul_apply, fM cm u, Function.comp_apply, Function.comp_apply, map_mul γ (_ * n * _), mul hψ ψ1 (MH cm) (mem_pre.1 u), map_mul γ (_ * n), map_mul γ _ n, map_inv, nk]; ring
    · simp
  have t (m : N) : (I' * star (ψ ∘ γ')) (m.1.1 * g') = ∑ c, a c * star (ψ (γ g)) * (ψ ((γ c.out)⁻¹ * κ m * γ c.out) * star (ψ (κ m))) := by
    rw [Pi.mul_apply, congrFun key m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.star_apply, Function.comp_apply, map_mul, ← s.2.1, show γ' m.1.1 = κ m from rfl, mul hψ ψ1 (VU (kv m)) gu, star_mul']; ring
  simp only [t]
  rw [integral_finsetSum]
  swap
  · exact fun c _ => (continuous_const.mul ((ct _).mul (cont hψ κ.continuous fun m => VU (kv m)).star)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [integral_const_mul, mean κ μ hψ ψ1 l (v := ⟨⟨v₀, VU ⟨_, vm, rfl⟩⟩, vm⟩) hv hy]
  have o (c : G ⧸ pre γ U) : γ c.out ∈ U ↔ c = QuotientGroup.mk 1 := by
    conv_rhs => rw [← c.out_eq, eq_comm]
    exact (QuotientGroup.eq.trans (by simp)).symm
  simp only [o, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have u := mem_pre.2 ((o _).2 rfl)
  simp only [a]
  rw [ite_eq_left (mul_mem (mul_mem (inv_mem u) (mem_pre.2 gu)) u), Pi.mul_apply, conj hf u gu, conj (pull hψ γ) u gu, mul_assoc, Function.comp_apply, unit hψ ψ1 gu, mul_one]
end GeneralLinearForms.Unique
