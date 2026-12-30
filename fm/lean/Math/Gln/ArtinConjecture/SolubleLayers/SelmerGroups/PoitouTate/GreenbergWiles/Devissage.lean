import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.CocycleCount
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function

abbrev Arch (Γ : Type) : Type 1 := ∀ ⦃M : Type⦄ [AddCommGroup M], (Γ → M →+ M) → ℕ

variable {Γ ι M N Q M' N' Q' A : Type} [Group Γ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup Q'] [AddCommGroup A] {p : ℕ} {d : Arch Γ} [Fact p.Prime]

section
variable (𝓕 : Filter Γ) (D : ι → Subgroup Γ) (α : Γ → A →+ A) (ρ : Γ → M →+ M)

structure Distinct {X : Type} (c : X → Γ → Γ → M) : Prop where
  cyc : ∀ x a b e, d2 ρ (c x) a b e = 0
  lev : ∀ x, ∀ᶠ j in 𝓕, ∀ a b, c x (a * j) b = c x a b ∧ c x a (b * j) = c x a b
  inj : ∀ x y u, (∀ᶠ j in 𝓕, ∀ a, u (a * j) = u a) → (∀ a b, c x a b - c y a b = d1 ρ u a b) → x = y

variable (p d) in
structure Ctx : Prop where
  twist : Mod 𝓕 (Nat.card A) α
  card : ∃ k, Nat.card A = p ^ k
  factor : ∀ {X : Type} (f : Γ → X), (∀ᶠ j in 𝓕, ∀ a, f (a * j) = f a) → ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ)
    (φ : Γ →* Δ) (F : Δ → X), Surjective φ ∧ (∀ᶠ j in 𝓕, φ j = 1) ∧ ∀ a, F (φ a) = f a
  fin : ∀ {M : Type} [AddCommGroup M] {ρ : Γ → M →+ M}, Mod 𝓕 (Nat.card A) ρ → Finite (Z 𝓕 ρ)
  eq : ∀ {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {ρ ρ'} {B : M →+ M' →+ A}, Dual 𝓕 α ρ ρ' B → (∀ m : M, p • m = 0) →
    Nat.card (TrivialisedCocycles 𝓕 D ρ) * d ρ' = Nat.card (Z 𝓕 ρ')
  pos : ∀ {M : Type} [AddCommGroup M] [Finite M] (ρ : Γ → M →+ M), 0 < d ρ
  mul : ∀ {M N Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] {ρ σ τ} {i : M →+ N} {π : N →+ Q}, Short ρ σ τ i π →
    Mod 𝓕 (Nat.card A) σ → d σ = d ρ * d τ

variable (d) in
noncomputable def h2 : ℚ := Nat.card (Z 𝓕 ρ) / (d ρ * Nat.card M)
end

variable {𝓕 : Filter Γ} {D : ι → Subgroup Γ} {n : ℕ} {ρ : Γ → M →+ M} {σ : Γ → N →+ N} {τ : Γ → Q →+ Q} {ρ' : Γ → M' →+ M'}
  {σ' : Γ → N' →+ N'} {τ' : Γ → Q' →+ Q'} {α : Γ → A →+ A} {i : M →+ N} {π : N →+ Q} {B : M →+ M' →+ A} {B₁ : N →+ N' →+ A}
  {B₂ : Q →+ Q' →+ A}

theorem Z.lev (h : Z 𝓕 ρ) : ∀ᶠ j in 𝓕, ∀ a, h.1 (a * j) = h.1 a := h.2.2.mono fun j hj a => by simp [h.2.1, hj]

namespace Ctx
set_option linter.unusedSectionVars false
variable [Finite A] [IsAddCyclic A] [Fintype ι] [Nonempty ι] (C : Ctx p d 𝓕 D α)
include C

theorem h2_pos (m : Mod 𝓕 (Nat.card A) ρ) : 0 < h2 d 𝓕 ρ :=
  have := m.finite; have := C.fin m
  div_pos (Nat.cast_pos.2 Nat.card_pos) (mul_pos (Nat.cast_pos.2 (C.pos ρ)) (Nat.cast_pos.2 Nat.card_pos))

theorem le_iff (s : Short ρ σ τ i π) (m : Mod 𝓕 (Nat.card A) ρ) (m₁ : Mod 𝓕 (Nat.card A) σ) :
    h2 d 𝓕 τ ≤ h2 d 𝓕 σ ↔ (cocycleMap₂ 𝓕 s.right).range.index ≤ h2 d 𝓕 ρ := by
  have : h2 d 𝓕 τ * h2 d 𝓕 ρ = h2 d 𝓕 σ * (cocycleMap₂ 𝓕 s.right).range.index := by
    simp only [h2, C.mul s m₁, ← card_cocycles_mul_card_range_zmap s.left s.right s.inj s.exact, s.card, ← (cocycleMap₂ 𝓕 s.right).range.card_mul_index]
    push_cast; ring
  rw [← mul_le_mul_iff_left₀ (C.h2_pos m), this, mul_le_mul_iff_right₀ (C.h2_pos m₁)]

theorem card_le_of_mono (mono : ∀ {N Q : Type} [AddCommGroup N] [AddCommGroup Q] {σ τ} (π : N →+ Q), Mod 𝓕 (Nat.card A) σ →
      Mod 𝓕 (Nat.card A) τ → (∀ g m, π (σ g m) = τ g (π m)) → Surjective π → (∀ x : N, n • x = 0) → h2 d 𝓕 τ ≤ h2 d 𝓕 σ)
    (m : Mod 𝓕 (Nat.card A) ρ) (hn : ∀ x : M, n • x = 0) {X : Type} [Finite X] {c : X → Γ → Γ → M} (hc : Distinct 𝓕 ρ c) :
    Nat.card X ≤ h2 d 𝓕 ρ := by
  obtain ⟨Δ, _, _, φ, F, hs, h1, hF⟩ := C.factor (fun a => (ρ a, fun x => c x a)) (by
    filter_upwards [m.triv, Filter.eventually_all.2 hc.lev] with j h h' a
    ext <;> simp [m.mul, h, h'])
  let σ : Γ → (Δ → M) →+ Δ → M := fun g => .mk' (fun f q => f (q * φ g)) fun _ _ => rfl
  let i : M →+ Δ → M := .mk' (fun x q => (F q).1 x) fun _ _ => by ext; simp
  have := m.finite
  have m₁ : Mod 𝓕 (Nat.card A) σ := ⟨inferInstance, fun f => funext fun q => m.tors _, by simp [σ], by simp [σ, mul_assoc],
    h1.mono fun j h => by simp [σ, h]⟩
  have e (g x) : i (ρ g x) = σ g (i x) := funext (hs.forall.2 fun a => by simp [i, σ, ← map_mul, hF, m.mul])
  obtain ⟨_, τ, -, m₂, s⟩ := m₁.exists_short i.range (by rintro g _ ⟨x, rfl⟩; exact ⟨_, e g x⟩)
  replace s : Short ρ σ τ i (QuotientAddGroup.mk' i.range) :=
    ⟨e, s.right, fun a b h => by simpa [i, hF, m.one, -map_one] using congrFun h (φ 1), fun x => by simp, s.surj⟩
  generalize QuotientAddGroup.mk' i.range = π at s
  refine le_trans (Nat.cast_le.2 ?_) ((C.le_iff s m m₁).1 (mono π m₁ m₂ s.right s.surj fun f => funext fun q => hn _))
  have := C.fin m₂
  have mul (x a b) : π (fun q => (F q).2 x (a * b)) = π (fun q => (F q).2 x a) + τ a (π fun q => (F q).2 x b) := by
    rw [← s.right, ← map_add, eq_comm, ← sub_eq_zero, ← map_sub]
    refine (s.exact _).2 ⟨c x a b, funext (hs.forall.2 fun g => ?_)⟩
    have := hc.cyc x g a b
    simp [i, σ, ← map_mul, hF, d2] at this ⊢
    linear_combination (norm := abel) this
  refine Nat.card_le_card_of_injective (fun x => QuotientAddGroup.mk ⟨fun g => π fun q => (F q).2 x g, mul x,
    (hc.lev x).mono fun j h => ?_⟩) fun x y h => ?_
  · rw [← show π (fun q => (F q).2 x 1) = 0 by simpa [m₂.one] using mul x 1 1]
    exact congrArg π (funext (hs.forall.2 fun a => by simpa [hF] using (h a 1).2))
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h
  choose u hu using fun g => (s.exact ((fun q => (F q).2 x g) - (fun q => (F q).2 y g) - k.1 g)).1 (by
    rw [map_sub, map_sub]; exact sub_eq_zero.2 (congrArg (·.1 g) hk).symm)
  replace hu (a g) : ρ a (u g) = c x a g - c y a g - k.1 g (φ a) := by simpa [i, hF] using congrFun (hu g) (φ a)
  have c1 (x g) : c x 1 g = c x 1 1 := by simpa [d2, m.one, sub_eq_zero] using hc.cyc x 1 1 g
  have u1 (g) : u g = c x 1 1 - c y 1 1 - k.1 g 1 := by rw [← m.one (u g), hu, c1 x, c1 y, map_one]
  refine hc.inj x y u ((Z.lev k).mono fun j h a => by rw [u1, u1, h]) fun a b => ?_
  rw [d1, hu, u1, u1, k.2.1, Pi.add_apply, show σ a (k.1 b) 1 = k.1 b (φ a) from congrArg (k.1 b) (one_mul _)]
  abel

theorem mono_of_tors (π : N →+ Q) (m₁ : Mod 𝓕 (Nat.card A) σ) (m₂ : Mod 𝓕 (Nat.card A) τ) (e : ∀ g m, π (σ g m) = τ g (π m))
    (s : Surjective π) (t : ∀ x : N, p • x = 0) : h2 d 𝓕 τ ≤ h2 d 𝓕 σ := by
  have val {M : Type} [AddCommGroup M] {ρ : Γ → M →+ M} {ρ'} (h : Dual 𝓕 α ρ ρ' AddMonoidHom.eval) (t : ∀ x : M, p • x = 0) :
      h2 d 𝓕 ρ = Nat.card (TrivialisedCocycles 𝓕 D ρ') / Nat.card (M →+ A) := by
    have := h.left.finite; have := h.right.finite; have : Finite ((M →+ A) →+ A) := DFunLike.finite _
    have c : Nat.card (M →+ A) = Nat.card M := card_hom_le.antisymm
      ((Nat.card_le_card_of_injective AddMonoidHom.eval fun _ _ e => h.flip.ext (DFunLike.congr_fun e)).trans (card_hom_le (A := A)))
    have : (Nat.card M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [h2, ← C.eq h.flip (h.tors t), c]; push_cast; have := C.pos ρ; field_simp
  obtain ⟨σ', d₁⟩ := m₁.exists_dual C.twist
  obtain ⟨τ', d₂⟩ := m₂.exists_dual C.twist
  obtain ⟨j, hj, -, inj⟩ := d₁.exists_adjoint d₂ e
  have := d₁.right.finite; have := d₂.right.finite; have := C.fin d₁.right
  rw [val d₁ t, val d₂ (s.forall.2 fun x => by rw [← map_nsmul, t, map_zero]),
    div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le,
    ← Nat.card_prod, ← Nat.card_prod]
  obtain ⟨v⟩ := ‹Nonempty ι›
  refine Nat.card_le_card_of_injective (fun x => (⟨(fun g => j (x.1.1.1 g) + (σ' g x.2 - x.2), fun v => j (x.1.1.2 v) + x.2),
    add_mem (cocycleMap₂ 𝓕 hj ⟨_, x.1.2.1⟩).2 (d₁.right.coboundary x.2), fun v g hg => ?_⟩, x.1.1.2 v)) fun x y h => ?_
  · simp only [x.1.2.2 v g hg, map_sub, map_add, hj]; abel
  obtain ⟨h, h0⟩ := Prod.mk.inj h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Subtype.mk.inj h)
  have h3 : x.2 = y.2 := by simpa [h0] using congrFun h2 v
  rw [h3] at h1 h2
  exact Prod.ext (Subtype.ext (Prod.ext (funext fun g => inj s (add_right_cancel (congrFun h1 g)))
    (funext fun g => inj s (add_right_cancel (congrFun h2 g))))) h3

theorem pTors (m : Mod 𝓕 (Nat.card A) ρ) : IsTorsionKilledByPow p M := let ⟨k, h⟩ := C.card; ⟨k, h ▸ m.tors⟩

theorem mono_of_ker (s : Short ρ σ τ i π) (m : Mod 𝓕 (Nat.card A) ρ) (m₁ : Mod 𝓕 (Nat.card A) σ) (m₂ : Mod 𝓕 (Nat.card A) τ)
    (t : ∀ x : M, p • x = 0) : h2 d 𝓕 τ ≤ h2 d 𝓕 σ := by
  have := C.fin m₂
  choose l hl using s.surj
  choose c hc using fun (h : Z 𝓕 τ) a b => (s.exact (d1 σ (fun g => l (h.1 g)) a b)).1 (by simp [d1, s.right, hl, h.2.1])
  refine (C.le_iff s m m₁).2 (C.card_le_of_mono C.mono_of_tors m t (X := Z 𝓕 τ ⧸ (cocycleMap₂ 𝓕 s.right).range) (c := fun x => c x.out)
    ⟨fun x a b e => s.inj ?_, fun x => ?_, fun x y u hu h => ?_⟩)
  · simp only [d2, map_sub, map_add, map_zero, s.left, hc, d1, m₁.mul, mul_assoc]; abel
  · obtain ⟨Δ, _, _, φ, F, -, h1, hF⟩ := C.factor _ (Z.lev x.out)
    filter_upwards [h1, m₁.triv] with j h h' a b
    simp [← s.inj.eq_iff, hc, d1, ← hF, h, m₁.mul, h']
  rw [← x.out_eq', ← y.out_eq']
  generalize x.out = x at h; generalize y.out = y at h
  obtain ⟨k, hk⟩ : ∃ k : Γ → N, ∀ g, k g = l (x.1 g) - l (y.1 g) - i (u g) := ⟨_, fun _ => rfl⟩
  have mul (a b) : k (a * b) = k a + σ a (k b) := by
    have := congrArg i (h a b)
    simp only [hk, map_sub, map_add, hc, d1, s.left] at this ⊢
    linear_combination (norm := abel) -this
  refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨⟨k, mul, ?_⟩, by ext; simp [cocycleMap₂, hk, hl, s.exact.apply_apply_eq_zero]⟩
  filter_upwards [hu, Z.lev x, Z.lev y] with j h1 h2 h3
  rw [← one_mul j, hk, h1, h2, h3, ← hk]; simpa [m₁.one] using mul 1 1

theorem mono (π : N →+ Q) (m₁ : Mod 𝓕 (Nat.card A) σ) (m₂ : Mod 𝓕 (Nat.card A) τ) (e : ∀ g m, π (σ g m) = τ g (π m))
    (s : Surjective π) : h2 d 𝓕 τ ≤ h2 d 𝓕 σ := by
  induction hn : Nat.card N using Nat.strong_induction_on generalizing N with | _ n ih => ?_
  have st (g) (x) (hx : x ∈ π.ker) : σ g x ∈ π.ker := by rw [AddMonoidHom.mem_ker, e, hx, map_zero]
  by_cases h : π.ker = ⊥
  · obtain ⟨ρ, _, m, -, s'⟩ := m₁.exists_short _ st
    exact C.mono_of_ker ⟨s'.left, e, s'.inj, fun x => by simp, s⟩ m m₁ m₂ fun x => Subtype.ext (h.le (p • x).2)
  obtain ⟨S, le, t, lt, ρ, σ', m, m', s'⟩ := m₁.exists_step (C.pTors m₁) _ st h
  exact (ih _ (hn ▸ lt) (QuotientAddGroup.lift S π le) m' (fun g => s'.surj.forall.2 fun x => by rw [← s'.right]; exact e g x)
    (QuotientAddGroup.lift_surjective_of_surjective _ _ s _) rfl).trans (C.mono_of_ker s' m m₁ m' t)

theorem card_le (m : Mod 𝓕 (Nat.card A) ρ) {X : Type} [Finite X] {c : X → Γ → Γ → M} (hc : Distinct 𝓕 ρ c) :
    Nat.card X * (d ρ * Nat.card M) ≤ Nat.card (Z 𝓕 ρ) := by
  have := m.finite
  have := C.card_le_of_mono (fun π a b c d _ => C.mono π a b c d) m m.tors hc
  rw [h2, le_div_iff₀ (mul_pos (Nat.cast_pos.2 (C.pos ρ)) (Nat.cast_pos.2 Nat.card_pos))] at this
  exact_mod_cast this

end Ctx
end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
