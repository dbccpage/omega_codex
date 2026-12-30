import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs

open scoped Classical Matrix
open AutomorphicComparison (Rp)

namespace DefiniteUnitaryGroup

theorem avg {J V : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    [AddCommGroup V] [Module ℂ V] (ρ : J →* Module.End ℂ V) (s : Finset V)
    (hs : ∀ y ∈ s, IsOpen {k | ρ k y = y}) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (q : Q → J),
      ∀ y ∈ s, ∀ k, ρ k (∑ c, ρ (q c) y) = ∑ c, ρ (q c) y := by
  let H : Subgroup J :=
    { carrier := {k | ∀ y ∈ s, ρ k y = y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb y hy => by simp [hb y hy, ha y hy]
      inv_mem' := fun {a} ha y hy => by
        conv_lhs => rw [← ha y hy]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have ho : IsOpen (H : Set J) := by
    have : (H : Set J) = ⋂ y ∈ s, {k | ρ k y = y} := by ext; simp [H]
    rw [this]; exact isOpen_biInter_finset hs
  have := H.quotient_finite_of_isOpen ho
  let _ := Fintype.ofFinite (J ⧸ H)
  refine ⟨J ⧸ H, inferInstance, inferInstance, Quotient.out, fun y hy k => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm k) fun c : J ⧸ H => ρ c.out y]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (k * c.out)
  have : (MulAction.toPerm k c : J ⧸ H) = ((k * c.out : J) : J ⧸ H) := by
    conv_lhs => rw [← c.out_eq]
    rfl
  rw [this, e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h.2 y hy]

section
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V)

def Irr (π : Submodule ℂ V) : Prop := π ≠ ⊥ ∧ (∀ g, ∀ f ∈ π, ρ g f ∈ π) ∧
  ∀ π' ≤ π, (∀ g, ∀ f ∈ π', ρ g f ∈ π') → π' = ⊥ ∨ π' = π
def Iso' (J : Subgroup Γ) (η : J →* ℂˣ) : Submodule ℂ V where
  carrier := {y | ∀ k : J, ρ k y = (η k : ℂ) • y}
  add_mem' ha hb k := by simp [ha k, hb k]
  zero_mem' k := by simp
  smul_mem' c y h k := by simp [h k, smul_comm c]

variable {ρ}
theorem Irr.span {π : Submodule ℂ V} (h : Irr ρ π) {X : Set V} (hX : X ⊆ π) (h0 : ∃ x ∈ X, x ≠ 0)
    (hs : ∀ g, ∀ x ∈ X, ρ g x ∈ Submodule.span ℂ X) : π = Submodule.span ℂ X := by
  refine ((h.2.2 _ (Submodule.span_le.2 hX) fun g f hf => ?_).resolve_left ?_).symm
  · exact (Submodule.span_le (p := (Submodule.span ℂ X).comap (ρ g))).2 (hs g) hf
  · obtain ⟨x, hx, h0⟩ := h0
    exact fun e => h0 ((Submodule.eq_bot_iff _).1 e x (Submodule.subset_span hx))

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
theorem avgη (J : Subgroup Γ) (hJ : IsCompact (J : Set Γ)) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    (s : Finset V) (hs : ∀ y ∈ s, IsOpen {k : J | ρ k y = y}) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (q : Q → J),
      ∀ y ∈ s, ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ (q c) y ∈ Iso' ρ J η := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let ρ' : J →* Module.End ℂ V :=
    { toFun := fun k => ((η k)⁻¹ : ℂˣ) • ρ k
      map_one' := by simp
      map_mul' := fun a b => by simp [smul_mul_smul_comm, mul_comm] }
  have op : ∀ y ∈ s, IsOpen {k | ρ' k y = y} := fun y hy => by
    let H : Subgroup J :=
      { carrier := {k | ρ' k y = y}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at *
          conv_lhs => rw [← ha]
          rw [← Module.End.mul_apply, ← map_mul]; simp }
    refine H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
      ((hη.inter (hs y hy)).mem_nhds ⟨by simp, by simp⟩) fun k hk => ?_)
    show ρ' k y = y
    have h1 : η k = 1 := hk.1
    have h2 : ρ k y = y := hk.2
    simp [ρ', h1, h2]
  obtain ⟨Q, _, _, q, h⟩ := avg ρ' s op
  refine ⟨Q, inferInstance, inferInstance, q, fun y hy k => ?_⟩
  have := h y hy k
  change ((η k)⁻¹ : ℂˣ) • ρ k (∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ (q c) y) =
    ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ (q c) y at this
  rw [inv_smul_eq_iff] at this
  exact this

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem avg_fix {J : Subgroup Γ} {η : J →* ℂˣ} {Q : Type} [Fintype Q] (q : Q → J) {v : V}
    (hv : v ∈ Iso' ρ J η) : ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ (q c) v = (Fintype.card Q : ℂ) • v := by
  have : ∀ c, ((η (q c))⁻¹ : ℂˣ) • ρ (q c) v = v := fun c => by
    rw [hv (q c), inv_smul_eq_iff]; rfl
  simp [this, Nat.cast_smul_eq_nsmul]

theorem iso_span {V' : Type} [AddCommGroup V'] [Module ℂ V'] (ρ' : Representation ℂ Γ V')
    (J : Subgroup Γ) (hJ : IsCompact (J : Set Γ)) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    (Z : Set ((V' →ₗ[ℂ] V) × V')) (hL : ∀ z ∈ Z, ∀ (k : J) y, z.1 (ρ' k y) = ρ k (z.1 y))
    (hs : ∀ z ∈ Z, IsOpen {k : J | ρ' k z.2 = z.2}) {v : V} (hv : v ∈ Iso' ρ J η)
    (h : v ∈ Submodule.span ℂ ((fun z => z.1 z.2) '' Z)) :
    v ∈ Submodule.span ℂ {u | ∃ z ∈ Z, ∃ y ∈ Iso' ρ' J η,
      y ∈ Submodule.span ℂ (Set.range fun k : J => ρ' k z.2) ∧ u = z.1 y} := by
  obtain ⟨T, hT, h⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 h
  obtain ⟨c, rfl⟩ := h
  obtain ⟨Q, _, _, q, hq⟩ := avgη (ρ := ρ') J hJ η hη (T.image Prod.snd) fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact hs z (hT hz)
  have e := avg_fix q hv
  have hc : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← Submodule.smul_mem_iff _ hc, ← e]
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun z _ => ?_
  have : ∑ a, ((η (q a))⁻¹ : ℂˣ) • c z • ρ (q a) (z.1.1 z.1.2) =
      c z • z.1.1 (∑ a, ((η (q a))⁻¹ : ℂˣ) • ρ' (q a) z.1.2) := by
    simp only [map_sum, Finset.smul_sum, Units.smul_def, map_smul, hL _ (hT z.2)]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hT z.2, _,
    hq _ (Finset.mem_image_of_mem _ z.2), Submodule.sum_mem _ fun a _ => ?_, rfl⟩)
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem ex_ne {X : Set V} {v : V} (h0 : v ≠ 0) (h : v ∈ Submodule.span ℂ X) : ∃ x ∈ X, x ≠ 0 := by
  by_contra! hc
  rw [(Submodule.span_eq_bot (R := ℂ)).2 hc] at h
  exact h0 h

theorem combine {π : Submodule ℂ V} (h : Irr ρ π) (sm : ∀ f ∈ π, IsOpen {g | ρ g f = f})
    (A A' : Subgroup Γ) (dec : ∀ g, ∃ a ∈ A, ∃ a' ∈ A', g = a' * a)
    (cm : ∀ a ∈ A, ∀ a' ∈ A', a * a' = a' * a) (J : Subgroup Γ) (hJA : J ≤ A)
    (hJ : IsCompact (J : Set Γ)) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1}) (Q : Submodule ℂ V)
    (hQ : ∀ a ∈ A, ∀ x ∈ Q, ρ a x ∈ Q) {x y : V} (hx : x ∈ π) (hxQ : x ∈ Q) (x0 : x ≠ 0) (hy : y ∈ π)
    (hyJ : y ∈ Iso' ρ J η) (y0 : y ≠ 0) : ∃ z ∈ π, z ∈ Q ∧ z ∈ Iso' ρ J η ∧ z ≠ 0 := by
  let Z : Set ((V →ₗ[ℂ] V) × V) := {z | (∃ a' ∈ A', z.1 = ρ a') ∧ ∃ a ∈ A, z.2 = ρ a x}
  have e : π = Submodule.span ℂ ((fun z => z.1 z.2) '' Z) := by
    refine h.span ?_ ⟨x, ⟨(ρ 1, ρ 1 x), ⟨⟨1, one_mem _, rfl⟩, 1, one_mem _, rfl⟩, by simp⟩, x0⟩ ?_
    · rintro _ ⟨⟨_, _⟩, ⟨⟨a', -, rfl⟩, a, -, rfl⟩, rfl⟩
      exact h.2.1 _ _ (h.2.1 _ _ hx)
    · rintro g _ ⟨⟨_, _⟩, ⟨⟨a', -, rfl⟩, a, -, rfl⟩, rfl⟩
      obtain ⟨b, hb, b', hb', e⟩ := dec (g * a' * a)
      refine Submodule.subset_span ⟨(ρ b', ρ b x), ⟨⟨b', hb', rfl⟩, b, hb, rfl⟩, ?_⟩
      simp only [← Module.End.mul_apply, ← map_mul, ← e, mul_assoc]
  obtain ⟨u, ⟨⟨_, _⟩, ⟨⟨a', -, rfl⟩, a, ha, rfl⟩, z, hz, hz', rfl⟩, u0⟩ := ex_ne y0
    (iso_span ρ J hJ η hη Z (by
      rintro ⟨_, _⟩ ⟨⟨a', ha', rfl⟩, -⟩ k y
      simp only [← Module.End.mul_apply, ← map_mul, cm _ (hJA k.2) _ ha']) (by
      rintro ⟨_, _⟩ ⟨-, a, -, rfl⟩
      exact (sm _ (h.2.1 _ _ hx)).preimage continuous_subtype_val) hyJ (e ▸ hy))
  refine ⟨z, Submodule.span_le.2 ?_ hz', Submodule.span_le.2 ?_ hz', hz, fun e => u0 (by simp [e])⟩
  · rintro _ ⟨k, rfl⟩; exact h.2.1 _ _ (h.2.1 _ _ hx)
  · rintro _ ⟨k, rfl⟩; exact hQ _ (hJA k.2) _ (hQ _ ha _ hxQ)

theorem transfer {π : Submodule ℂ V} (h : Irr ρ π) (A A' : Subgroup Γ)
    (dec : ∀ g, ∃ a ∈ A, ∃ a' ∈ A', g = a' * a) (cm : ∀ a ∈ A, ∀ a' ∈ A', a * a' = a' * a)
    {H : Type} [Group H] [TopologicalSpace H] (σ : Rp H) (sm : SymplecticTransfer.Smooth σ.π) (i : Γ →* H)
    (hi : Continuous i) (φ : σ.Y →ₗ[ℂ] V) (φ0 : φ ≠ 0) (hφ : ∀ y, φ y ∈ π)
    (eq : ∀ g ∈ A, ∀ y, φ (σ.π (i g) y) = ρ g (φ y)) (J : Subgroup Γ) (hJA : J ≤ A)
    (hJ : IsCompact (J : Set Γ)) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1}) {v : V} (hv : v ∈ π)
    (hvJ : v ∈ Iso' ρ J η) : v ∈ Submodule.span ℂ {u | ∃ a' ∈ A', ∃ y,
      (∀ k : J, σ.π (i k) y = (η k : ℂ) • y) ∧ u = ρ a' (φ y)} := by
  let Z : Set ((σ.Y →ₗ[ℂ] V) × σ.Y) := {z | ∃ a' ∈ A', z.1 = ρ a' ∘ₗ φ}
  have e : π = Submodule.span ℂ ((fun z => z.1 z.2) '' Z) := by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 φ0
    refine h.span ?_ ⟨φ y, ⟨(ρ 1 ∘ₗ φ, y), ⟨1, one_mem _, rfl⟩, by simp⟩, hy⟩ ?_
    · rintro _ ⟨⟨_, y⟩, ⟨a', -, rfl⟩, rfl⟩
      exact h.2.1 _ _ (hφ y)
    · rintro g _ ⟨⟨_, y⟩, ⟨a', -, rfl⟩, rfl⟩
      obtain ⟨b, hb, b', hb', e⟩ := dec (g * a')
      refine Submodule.subset_span ⟨(ρ b' ∘ₗ φ, σ.π (i b) y), ⟨b', hb', rfl⟩, ?_⟩
      simp only [LinearMap.comp_apply, eq b hb, ← Module.End.mul_apply, ← map_mul, ← e]
  refine Submodule.span_mono ?_ (iso_span (σ.π.comp i) J hJ η hη Z (by
      rintro ⟨_, _⟩ ⟨a', ha', rfl⟩ k y
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, eq _ (hJA k.2), ← Module.End.mul_apply,
        ← map_mul, cm _ (hJA k.2) _ ha'])
    (fun z _ => (sm z.2).preimage (hi.comp continuous_subtype_val)) hvJ (e ▸ hv))
  rintro _ ⟨⟨_, _⟩, ⟨a', ha', rfl⟩, y, hy, -, rfl⟩
  exact ⟨a', ha', y, hy, rfl⟩

theorem split_sup (P : Set (Submodule ℂ V)) (inv : ∀ π ∈ P, ∀ g, ∀ f ∈ π, ρ g f ∈ π)
    (sm : ∀ π ∈ P, ∀ f ∈ π, IsOpen {g | ρ g f = f}) (J : Subgroup Γ) (hJ : IsCompact (J : Set Γ))
    (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1}) {v : V} (hv : v ∈ sSup P) (hvJ : v ∈ Iso' ρ J η) :
    v ∈ Submodule.span ℂ {u | u ∈ Iso' ρ J η ∧ ∃ π ∈ P, u ∈ π} := by
  let Z : Set ((V →ₗ[ℂ] V) × V) := {z | z.1 = LinearMap.id ∧ ∃ π ∈ P, z.2 ∈ π}
  refine Submodule.span_mono ?_ (iso_span ρ J hJ η hη Z (by rintro ⟨_, _⟩ ⟨rfl, -⟩ k y; rfl)
    (by rintro ⟨_, _⟩ ⟨-, π, hπ, h⟩; exact (sm π hπ _ h).preimage continuous_subtype_val) hvJ
    ((sSup_le fun π hπ f hf => Submodule.subset_span ⟨(LinearMap.id, f), ⟨rfl, π, hπ, hf⟩, rfl⟩ :
      sSup P ≤ Submodule.span ℂ ((fun z => z.1 z.2) '' Z)) hv))
  rintro _ ⟨⟨_, _⟩, ⟨rfl, π, hπ, h⟩, y, hy, hy', rfl⟩
  refine ⟨hy, π, hπ, Submodule.span_le.2 ?_ hy'⟩
  rintro _ ⟨k, rfl⟩; exact inv π hπ _ _ h
end

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ι : Type} [Fintype ι]
  [DecidableEq ι] {Δ : Subgroup Γ} {τ : Γ →* Matrix ι ι ℂ}
theorem isOpen_stabilizer_of_mem_SF {f} (hf : f ∈ SmoothAlgebraicForms Δ τ) : IsOpen {g | act τ g f = f} := by
  have st : ∀ f, {g | act τ g f = f} ∈ nhds (1 : Γ) → IsOpen {g | act τ g f = f} := fun f h =>
    Subgroup.isOpen_of_mem_nhds (g := 1)
      { carrier := {g | act τ g f = f}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at *
          conv_lhs => rw [← ha]
          rw [← Module.End.mul_apply, ← map_mul]; simp } h
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨-, V, h1, -, h3⟩ := h
    exact st f (Filter.mem_of_superset (h1.mem_nhds (one_mem V)) h3)
  | zero => simp
  | add a b _ _ ha hb =>
    refine st _ (Filter.mem_of_superset ((ha.inter hb).mem_nhds ⟨by simp, by simp⟩) fun g hg => ?_)
    have h1 : act τ g a = a := hg.1
    have h2 : act τ g b = b := hg.2
    simp [h1, h2]
  | smul c a _ ha =>
    refine st _ (Filter.mem_of_superset (ha.mem_nhds (by simp)) fun g hg => ?_)
    have h1 : act τ g a = a := hg
    simp [h1]
omit [IsTopologicalGroup Γ] in
theorem smoothAlgebraicForms_left_invariant {f} (hf : f ∈ SmoothAlgebraicForms Δ τ) : ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x := by
  induction hf using Submodule.span_induction with
  | mem f h => exact h.1
  | zero => simp
  | add a b _ _ ha hb => intro γ h x; simp [ha γ h, hb γ h]
  | smul c a _ ha => intro γ h x; simp [ha γ h]
omit [IsTopologicalGroup Γ] in
theorem Const.irr {π} (h : Const Δ τ π) : Irr (act τ) π := h.2
end
end DefiniteUnitaryGroup
