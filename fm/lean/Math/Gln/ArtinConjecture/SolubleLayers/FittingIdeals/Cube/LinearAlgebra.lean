import Mathlib
namespace ArtinSoluble.R.Cube

variable {A V M ι : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup M] [Module A M] [SemilatticeInf ι]

structure HasCubes (p : ℕ) (𝔏 : Set ι) (safe : ι → Prop) (F : ι → Submodule A V) : Prop where
  nonempty : 𝔏.Nonempty
  inf_mem : ∀ N ∈ 𝔏, ∀ N' ∈ 𝔏, N ⊓ N' ∈ 𝔏
  anti : Antitone F
  pure : ∀ N ∈ 𝔏, ∀ (a : A) (η : V), a • η ∈ F N → ∃ η' ∈ F N, a • η' = a • η
  cube : ∀ N ∈ 𝔏, ∀ m : ℕ, ∃ (E : Type) (_ : Fintype E) (φ : E → V →ₗ[A] V),
    (∀ e, ∃ N' ∈ 𝔏, safe N' ∧ ∀ θ ∈ F N, φ e θ ∈ F N') ∧
    (∀ N₁ ∈ 𝔏, safe N₁ → N ≤ N₁ → ∃ N' ∈ 𝔏, safe N' ∧ N' ≤ N₁ ∧ ∀ e, ∀ θ ∈ F N₁, φ e θ ∈ F N') ∧
    ∀ θ ∈ F N, ∃ η, θ = ∑ e, φ e θ + (p : A) ^ m • η

def union (𝔏 : Set ι) (F : ι → Submodule A V) : Submodule A V := ⨆ N : 𝔏, F N

variable {p : ℕ} {𝔏 : Set ι} {safe : ι → Prop} {F : ι → Submodule A V}

omit [SemilatticeInf ι] in
theorem le_union {N : ι} (hN : N ∈ 𝔏) : F N ≤ union 𝔏 F := le_iSup (fun N : 𝔏 => F N) ⟨N, hN⟩

namespace HasCubes
variable (h : HasCubes p 𝔏 safe F)
include h

theorem mem_union {θ : V} : θ ∈ union 𝔏 F ↔ ∃ N ∈ 𝔏, θ ∈ F N := by
  have := h.nonempty.to_subtype
  rw [union, Submodule.mem_iSup_of_directed]
  · simp
  · exact fun a b => ⟨⟨_, h.inf_mem _ a.2 _ b.2⟩, h.anti inf_le_left, h.anti inf_le_right⟩

theorem span (W : Submodule A V) (hW : ∀ N ∈ 𝔏, safe N → F N ≤ W) {θ : V} (hθ : θ ∈ union 𝔏 F) (m : ℕ) :
    ∃ v ∈ W, ∃ η ∈ union 𝔏 F, θ = v + (p : A) ^ m • η := by
  obtain ⟨N, hN, hθN⟩ := h.mem_union.1 hθ
  obtain ⟨E, _, φ, h1, -, h3⟩ := h.cube N hN m
  choose N' hN' hs hφ using h1
  obtain ⟨η, hη⟩ := h3 θ hθN
  have : (p : A) ^ m • η ∈ union 𝔏 F := by
    rw [eq_sub_of_add_eq' hη.symm]
    exact sub_mem hθ (sum_mem fun e _ => le_union (hN' e) (hφ e θ hθN))
  obtain ⟨N₂, hN₂, h2⟩ := h.mem_union.1 this
  obtain ⟨η', h4, h5⟩ := h.pure N₂ hN₂ _ _ h2
  exact ⟨∑ e, φ e θ, sum_mem fun e _ => hW _ (hN' e) (hs e) (hφ e θ hθN), η', le_union hN₂ h4, by rwa [h5]⟩

theorem eq_zero (I : Ideal A) (hp : (p : A) ∈ I) [hM : IsHausdorff I M] (T : union 𝔏 F →ₗ[A] M)
    (hT : ∀ N ∈ 𝔏, safe N → ∀ θ : union 𝔏 F, θ.1 ∈ F N → T θ = 0) : T = 0 := by
  ext θ
  refine hM.haus _ fun m => SModEq.zero.2 ?_
  obtain ⟨_, ⟨v, hv, rfl⟩, η, hη, e⟩ := h.span ((LinearMap.ker T).map (union 𝔏 F).subtype)
    (fun N hN hs x hx => ⟨⟨x, le_union hN hx⟩, hT N hN hs _ hx, rfl⟩) θ.2 m
  have : θ = v + (p : A) ^ m • ⟨η, hη⟩ := Subtype.ext e
  rw [this, map_add, map_smul, show T v = 0 from hv, zero_add]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp m) trivial

theorem relations (t : ∀ N : {N // N ∈ 𝔏 ∧ safe N}, F N →ₗ[A] M)
    (ht : ∀ N N' θ h h', t N ⟨θ, h⟩ = t N' ⟨θ, h'⟩) (m : ℕ) (U : Submodule A M) (hU : ∀ x, (p : A) ^ m • x ∈ U)
    {η : V} (hη : η ∈ union 𝔏 F) {z : V × M}
    (hz : z ∈ ⨆ N : {N // N ∈ 𝔏 ∧ safe N}, LinearMap.range ((F N).subtype.prod (t N)))
    (e : z.1 = (p : A) ^ m • η) : z.2 ∈ U := by
  have key : ∃ N₀ ∈ 𝔏, ∀ N ≤ N₀, ∀ T : F N →ₗ[A] M,
      (∀ N₁ : {N // N ∈ 𝔏 ∧ safe N}, N ≤ N₁.1 → ∀ θ h h', t N₁ ⟨θ, h'⟩ - T ⟨θ, h⟩ ∈ U) →
      ∃ θ : F N, θ.1 = z.1 ∧ z.2 - T θ ∈ U := by
    clear e
    induction hz using Submodule.iSup_induction' with
    | mem N₁ z hz =>
      obtain ⟨θ, rfl⟩ := hz
      exact ⟨N₁, N₁.2.1, fun N hN T hT => ⟨⟨θ, h.anti hN θ.2⟩, rfl, hT N₁ hN _ _ θ.2⟩⟩
    | zero => exact ⟨_, h.nonempty.some_mem, fun N _ T _ => ⟨0, rfl, by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨b, hb, hy⟩ := hy
      refine ⟨_, h.inf_mem a ha b hb, fun N hN T hT => ?_⟩
      obtain ⟨θ, e1, e2⟩ := hx N (hN.trans inf_le_left) T hT
      obtain ⟨θ', e3, e4⟩ := hy N (hN.trans inf_le_right) T hT
      refine ⟨θ + θ', by simp [e1, e3], ?_⟩
      rw [map_add, Prod.snd_add, add_sub_add_comm]
      exact add_mem e2 e4
  obtain ⟨N₀, hN₀, key⟩ := key
  obtain ⟨N₂, hN₂, hη⟩ := h.mem_union.1 hη
  obtain ⟨E, _, φ, h1, h2, h3⟩ := h.cube _ (h.inf_mem _ hN₀ _ hN₂) m
  choose N' hN' hs hφ using h1
  let T : F (N₀ ⊓ N₂) →ₗ[A] M := ∑ e, t ⟨N' e, hN' e, hs e⟩ ∘ₗ (φ e).restrict (hφ e)
  obtain ⟨θ, e1, e2⟩ := key _ inf_le_left T (by
    intro N₁ hle θ hθ hθ₁
    obtain ⟨N₃, hN₃, hs₃, hle₃, h4⟩ := h2 N₁ N₁.2.1 N₁.2.2 hle
    obtain ⟨ζ, hζ⟩ := h3 θ hθ
    obtain ⟨ζ', h5, h6⟩ := h.pure N₃ hN₃ ((p : A) ^ m) ζ (by
      rw [eq_sub_of_add_eq' hζ.symm]
      exact sub_mem (h.anti hle₃ hθ₁) (sum_mem fun e _ => h4 e θ hθ₁))
    have e5 : (⟨θ, h.anti hle₃ hθ₁⟩ : F N₃) = ∑ e, ⟨φ e θ, h4 e θ hθ₁⟩ + (p : A) ^ m • ⟨ζ', h5⟩ :=
      Subtype.ext (by simpa [h6] using hζ)
    have e6 : T ⟨θ, hθ⟩ = ∑ e, t ⟨N₃, hN₃, hs₃⟩ ⟨φ e θ, h4 e θ hθ₁⟩ := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun e _ => ht _ _ _ _ _
    rw [ht N₁ ⟨N₃, hN₃, hs₃⟩ θ hθ₁ (h.anti hle₃ hθ₁), e6, e5, map_add, map_sum, map_smul, add_sub_cancel_left]
    exact hU _)
  have : θ = (p : A) ^ m • ⟨η, h.anti inf_le_right hη⟩ := Subtype.ext (e1.trans e)
  rw [this, map_smul] at e2
  exact (U.sub_mem_iff_left (hU _)).1 e2

theorem extend (I : Ideal A) (hp : (p : A) ∈ I) [hM : IsAdicComplete I M]
    (t : ∀ N : {N // N ∈ 𝔏 ∧ safe N}, F N →ₗ[A] M) (ht : ∀ N N' θ h h', t N ⟨θ, h⟩ = t N' ⟨θ, h'⟩) :
    ∃ T : union 𝔏 F →ₗ[A] M, ∀ N θ h h', T ⟨θ, h⟩ = t N ⟨θ, h'⟩ := by
  set R : Submodule A (V × M) := ⨆ N : {N // N ∈ 𝔏 ∧ safe N}, LinearMap.range ((F N).subtype.prod (t N))
  have hR : ∀ N θ h', (θ, t N ⟨θ, h'⟩) ∈ R := fun N θ h' => Submodule.mem_iSup_of_mem N ⟨⟨θ, h'⟩, rfl⟩
  have ex : ∀ (θ : union 𝔏 F) (m : ℕ), ∃ z ∈ R, ∃ η ∈ union 𝔏 F, θ.1 = z.1 + (p : A) ^ m • η := fun θ m => by
    obtain ⟨_, ⟨z, hz, rfl⟩, r⟩ := h.span (R.map (LinearMap.fst A V M))
      (fun N hN hs x hx => ⟨_, hR ⟨N, hN, hs⟩ x hx, rfl⟩) θ.2 m
    exact ⟨z, hz, r⟩
  choose z hz η hη e using ex
  have un : ∀ (θ : union 𝔏 F) (m : ℕ), ∀ z' ∈ R, ∀ η' ∈ union 𝔏 F, θ.1 = z'.1 + (p : A) ^ m • η' →
      (z θ m).2 ≡ z'.2 [SMOD (I ^ m • ⊤ : Submodule A M)] := fun θ m z' hz' η' hη' e' =>
    SModEq.sub_mem.2 <| h.relations t ht m _ (fun x => Submodule.smul_mem_smul (Ideal.pow_mem_pow hp m) Submodule.mem_top)
      (sub_mem hη' (hη θ m)) (sub_mem (hz θ m) hz') (by
        rw [Prod.fst_sub]; linear_combination (norm := module) e' - e θ m)
  have lim := fun θ => hM.toIsPrecomplete.prec (f := fun m => (z θ m).2) (fun {m n} hmn =>
    un θ m _ (hz θ n) ((p : A) ^ (n - m) • η θ n) (Submodule.smul_mem _ _ (hη θ n)) (by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmn]; exact e θ n))
  choose T hT using lim
  have eq : ∀ x y : M, (∀ m : ℕ, x ≡ y [SMOD (I ^ m • ⊤ : Submodule A M)]) → x = y := fun x y hxy =>
    (IsHausdorff.eq_iff_smodEq (I := I)).2 hxy
  refine ⟨⟨⟨T, fun a b => eq _ _ fun m => ?_⟩, fun c a => eq _ _ fun m => ?_⟩, fun N θ h1 h2 => eq _ _ fun m => ?_⟩
  · refine (hT _ m).symm.trans (.trans ?_ ((hT a m).add (hT b m)))
    refine un _ m _ (add_mem (hz a m) (hz b m)) _ (add_mem (hη a m) (hη b m)) ?_
    rw [Submodule.coe_add, Prod.fst_add]; linear_combination (norm := module) e a m + e b m
  · refine (hT _ m).symm.trans (.trans ?_ ((hT a m).smul c))
    refine un _ m _ (R.smul_mem c (hz a m)) _ (Submodule.smul_mem _ c (hη a m)) ?_
    rw [Submodule.coe_smul, Prod.smul_fst]; linear_combination (norm := module) c • e a m
  · exact (hT _ m).symm.trans (un _ m _ (hR N θ h2) 0 (zero_mem _) (by simp))

end HasCubes
end ArtinSoluble.R.Cube
