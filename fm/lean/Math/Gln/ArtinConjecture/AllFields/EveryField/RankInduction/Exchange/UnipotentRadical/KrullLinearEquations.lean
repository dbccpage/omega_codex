import Mathlib
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.KrullChainMapExtension
open Filter Function Pointwise
open Submodule.Quotient (mk)
variable {A M N L S : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
  {d : M →ₗ[A] M} {d' : N →ₗ[A] N} {d'' : L →ₗ[A] L} {F : M →ₗ[A] N} {G : N →ₗ[A] L} {ε ε' : Aˣ} {u : A}

variable (d d') in
def null : Submodule A (M →ₗ[A] N) where
  carrier := {F | ∃ α β : M →ₗ[A] N, ∀ x, F x = d' (α x) + β (d x)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨a, b, h⟩ ⟨a', b', h'⟩ => ⟨a + a', b + b', fun x => by simp [h, h', add_add_add_comm]⟩
  smul_mem' := fun c _ ⟨a, b, h⟩ => ⟨c • a, c • b, by simp [h]⟩

theorem null_zero : F ∈ null 0 0 ↔ ∀ x, F x = 0 := by simp [null]

def sat (u : A) (B : Submodule A M) : Submodule A M where
  carrier := {x | ∀ᶠ m : ℕ in atTop, u ^ m • x ∈ B}
  zero_mem' := .of_forall (by simp)
  add_mem' a b := (a.out.and b.out).mono fun _ h => by rw [smul_add]; exact add_mem h.1 h.2
  smul_mem' c _ a := a.out.mono fun _ h => by rw [smul_comm]; exact B.smul_mem c h

theorem mem_sat {B : Submodule A M} {x} (m : ℕ) (h : u ^ m • x ∈ B) : x ∈ sat u B :=
  eventually_atTop.2 ⟨m, fun n l => by rw [← pow_sub_mul_pow u l, mul_smul]; exact B.smul_mem _ h⟩

def CommutesUpToUnit (ε : Aˣ) (d : M →ₗ[A] M) (d' : N →ₗ[A] N) (F : M →ₗ[A] N) : Prop := ∀ x, F (d x) = ε.1 • d' (F x)

theorem CommutesUpToUnit.eq (h : CommutesUpToUnit 1 d d' F) (x) : F (d x) = d' (F x) := (h x).trans (one_smul ..)
theorem CommutesUpToUnit.comp (k : CommutesUpToUnit ε' d' d'' G) (h : CommutesUpToUnit ε d d' F) : CommutesUpToUnit (ε * ε') d d'' (G ∘ₗ F) := fun x => by simp [h _, k _, mul_smul]
theorem CommutesUpToUnit.post (k : CommutesUpToUnit ε d' d'' G) : F ∈ null d d' → G ∘ₗ F ∈ null d d'' := fun ⟨a, b, h⟩ => ⟨ε.1 • G ∘ₗ a, G ∘ₗ b, by simp [h, k _]⟩
theorem CommutesUpToUnit.pre (k : CommutesUpToUnit ε d d' F) : G ∈ null d' d'' → G ∘ₗ F ∈ null d d'' := fun ⟨a, b, h⟩ => ⟨a ∘ₗ F, ε⁻¹.1 • b ∘ₗ F, by simp [h, k _, smul_smul]⟩
theorem CommutesUpToUnit.post' (k : CommutesUpToUnit ε d' d'' G) (h : F ∈ sat u (null d d')) : G ∘ₗ F ∈ sat u (null d d'') :=
  Eventually.mono h fun _ h => by rw [← LinearMap.comp_smul]; exact k.post h
theorem CommutesUpToUnit.pre' (k : CommutesUpToUnit ε d d' F) (h : G ∈ sat u (null d' d'')) : G ∘ₗ F ∈ sat u (null d d'') := Eventually.mono h fun _ h => k.pre h

theorem desc (s : Surjective F) (H : M →ₗ[A] L) (k : ∀ x, F x = 0 → H x = 0) : ∃ G : N →ₗ[A] L, ∀ x, G (F x) = H x :=
  ⟨(LinearMap.ker F).liftQ H k ∘ₗ (F.quotKerEquivOfSurjective s).symm, fun _ => by simp; rfl⟩

theorem mk_zero {x : M} : (mk x : QuotSMulTop u M) = 0 ↔ ∃ y, u • y = x := by simp [Submodule.mem_smul_pointwise_iff_exists]

variable [IsNoetherianRing A] [Module.Finite A M] [Module.Finite A N] (u)

theorem rees (ℓ : S → M →ₗ[A] N) (n : ℕ) : ∀ᶠ e : ℕ in atTop, ∀ w, (∀ s, ∃ y, u ^ e • y = ℓ s w) → ∃ w', ∀ s, ℓ s (w - u ^ n • w') = 0 := by
  obtain ⟨T, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (.range ℓ)).1 (IsNoetherian.noetherian _)
  let R := LinearMap.range (LinearMap.pi fun t : T => t.1)
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨fun k => R.comap (u ^ k • LinearMap.id (R := A) (M := T → N)), fun a b l x h =>
    show u ^ b • x ∈ R by rw [← pow_sub_mul_pow u l, mul_smul]; exact R.smul_mem _ h⟩
  refine eventually_atTop.2 ⟨k + n, fun e l w h => ?_⟩
  choose y hy using fun t : T => (Set.forall_mem_range (p := fun f : M →ₗ[A] N => ∃ y, u ^ e • y = f w)).2 h t (sub t.2)
  obtain ⟨w', h'⟩ := ((hk e (by omega)).symm.trans (hk (e - n) (by omega))).le (x := y) ⟨w, (funext hy).symm⟩
  refine ⟨w', fun s => (eq.le.trans (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ (w - u ^ n • w')))|>.2 fun t m => ?_)) (Submodule.subset_span ⟨s, rfl⟩)⟩
  have : t w' = u ^ (e - n) • y ⟨t, m⟩ := congrFun h' ⟨t, m⟩
  change t _ = 0
  rw [map_sub, map_smul, this, smul_smul, pow_mul_pow_sub u (by omega), hy, sub_self]

variable (M N) in
theorem lifts (n : ℕ) : ∀ᶠ e : ℕ in atTop, ∀ F : M →ₗ[A] QuotSMulTop (u ^ e) N, ∃ F' : M →ₗ[A] N, ∀ x, ∃ y, F x = Submodule.Quotient.mk (F' x + u ^ n • y) := by
  obtain ⟨m, π, s⟩ := Module.Finite.exists_fin' A M
  refine (rees u (N := N) (fun x : LinearMap.ker π => LinearMap.applyₗ x.1) n).mono fun e h F => ?_
  obtain ⟨w, hw⟩ := Module.projective_lifting_property _ (F ∘ₗ π) (Submodule.mkQ_surjective _)
  replace hw : ∀ x, mk (w x) = F (π x) := LinearMap.congr_fun hw
  obtain ⟨w', k⟩ := h w fun x => mk_zero.1 ((hw x).trans (by simp))
  exact (desc s (w - u ^ n • w') fun x m => k ⟨x, m⟩).imp fun F' e => s.forall.2 fun x => ⟨w' x, by simp [e, hw]⟩

variable {u} {𝔭 : Ideal A} {ι J : Type} [Finite ι] [Finite J] {P Q : ι → Type} [∀ a, AddCommGroup (P a)] [∀ a, Module A (P a)] [∀ a, Module.Finite A (P a)]
  [∀ a, AddCommGroup (Q a)] [∀ a, Module A (Q a)] [∀ a, Module.Finite A (Q a)]

variable (u) in
theorem rees_many (B : ∀ a, Submodule A (Q a)) (E : ∀ a, Set (M →ₗ[A] Q a)) :
    ∃ e : ℕ, ∀ w, (∀ a, ∀ ℓ ∈ E a, ∃ y, ℓ w - u ^ e • y ∈ B a) → ∃ w', ∀ a, ∀ ℓ ∈ E a, ℓ (w - u • w') ∈ B a := by
  classical
  refine (rees u (fun s : Σ a, E a => LinearMap.single A (fun a => Q a ⧸ B a) s.1 ∘ₗ (B s.1).mkQ ∘ₗ s.2.1) 1).exists.imp fun e h w k =>
    (h w fun s => ?_).imp fun w' k a ℓ m => ?_
  · obtain ⟨y, hy⟩ := k s.1 _ s.2.2
    exact ⟨Pi.single s.1 (mk y), by simp [(Submodule.Quotient.eq _).2 hy, Pi.single_smul]⟩
  · simpa only [LinearMap.comp_apply, LinearMap.coe_single, Pi.single_eq_zero_iff, pow_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using k ⟨a, ℓ, m⟩

theorem solve (mem : u ∈ 𝔭) (B : ∀ a, Submodule A (P a →ₗ[A] Q a)) (m : ℕ → A × M) (hm : ∀ e, (m e).1 ∉ 𝔭) : ∃ w : A × M, w.1 ∉ 𝔭 ∧
    ∀ a (ℓ : A × M →ₗ[A] P a →ₗ[A] Q a), (∀ e, ∃ b ∈ B a, ∀ x, ∃ y, u ^ e • y = ℓ (m e) x - b x) → ℓ w ∈ B a := by
  obtain ⟨n, hn⟩ := rees_many u B fun a => {ℓ | ∀ e, ∃ b ∈ B a, ∀ x, ∃ y, u ^ e • y = ℓ (m e) x - b x}
  obtain ⟨e, he⟩ := (eventually_all.2 fun a => rees u (N := Q a) (fun x : P a => LinearMap.applyₗ x) n).exists
  obtain ⟨w, hw⟩ := hn (m e) fun a ℓ h => by
    obtain ⟨b, hb, k⟩ := h e
    refine (he a (ℓ (m e) - b) k).imp fun y k => ?_
    have : ℓ (m e) - b - u ^ n • y = 0 := LinearMap.ext k
    rw [sub_right_comm, sub_eq_zero] at this
    rwa [this]
  exact ⟨m e - u • w, fun k => hm e ((𝔭.sub_mem_iff_left (𝔭.mul_mem_right w.1 mem)).1 k), hw⟩

theorem solve_maps (mem : u ∈ 𝔭) (dP : J → ∀ a, P a →ₗ[A] P a) (dQ : J → ∀ a, Q a →ₗ[A] Q a) {δ : ℕ → A} (hδ : ∀ e, δ e ∉ 𝔭)
    (t : ∀ (e : ℕ) a, P a →ₗ[A] QuotSMulTop (u ^ e) (Q a)) : ∃ d ∉ 𝔭, ∃ τ : ∀ a, P a →ₗ[A] Q a,
    ∀ j a b (f : P a →ₗ[A] P b) (g : Q a →ₗ[A] Q b) (γ : P a →ₗ[A] Q b),
      (∀ e, t e b ∘ₗ f - QuotSMulTop.map _ g ∘ₗ t e a - δ e • Submodule.mkQ _ ∘ₗ γ ∈ null (dP j a) (QuotSMulTop.map _ (dQ j b))) →
      τ b ∘ₗ f - g ∘ₗ τ a - d • γ ∈ null (dP j a) (dQ j b) := by
  choose e le l r H using fun n => ((eventually_ge_atTop n).and (eventually_all.2 fun a => eventually_all.2 fun b => lifts (P a) (Q b) u n)).exists
  obtain ⟨w, hw, k⟩ := solve mem (fun x : J × ι × ι => null (dP x.1 x.2.1) (dQ x.1 x.2.2)) (fun n => (δ (e n), fun a => l n a a (t _ a))) fun _ => hδ _
  refine ⟨_, hw, w.2, fun j a b f g γ h => k (j, a, b) ⟨⟨fun w => w.2 b ∘ₗ f - g ∘ₗ w.2 a - w.1 • γ, fun _ _ => ?_⟩, fun _ _ => ?_⟩ fun n => ?_⟩
  · ext; simp; module
  · ext; simp; module
  obtain ⟨α, β, h⟩ := h (e n)
  refine ⟨dQ j b ∘ₗ l n a b α + l n a b β ∘ₗ dP j a, ⟨_, _, fun _ => rfl⟩, fun x => ?_⟩
  replace h := sub_eq_zero.2 (h x)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply] at h
  simp only [H, QuotSMulTop.map_apply_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub, mk_zero] at h
  obtain ⟨y, h⟩ := h
  refine ⟨u ^ (e n - n) • y - (r n b b (t _ b) (f x) - g (r n a a (t _ a) x) - dQ j b (r n a b α x) - r n a b β (dP j a x)), ?_⟩
  rw [smul_sub, smul_smul, pow_mul_pow_sub u (le n), h]
  simp; module

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.KrullChainMapExtension
