import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.DimensionShift
import Gln.ArtinConjecture.AllFields.Chains.ListFormulas
noncomputable section
open Function MulAction
open scoped Classical
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn Ch.Shuffle
variable {Γ I J 𝒜 k : Type} [Group Γ] [MulAction Γ 𝒜] [Field k] {𝔉 : Fib Γ I} {τ : List J} {σ : List I}

theorem exists_of_eilenbergZilber_ne_zero {c : List (J × I) → k} (h : ez c τ σ ≠ 0) : ∃ r, r.length + 1 = τ.length + σ.length ∧ r.map Prod.fst ⊆ τ ∧ r.map Prod.snd ⊆ σ ∧ c r ≠ 0 := by
  contrapose! h
  exact (eilenbergZilber_congr₂ fun r _ l a b => h r l (fun _ => (a _).1) fun _ => (b _).1).trans eilenbergZilber_zero

theorem ez_finsum_comm {B : Type} {c : B → List (J × I) → k} {R : Set B} (f : R.Finite) (h : ∀ b r, List.map Prod.fst r ⊆ τ → r.map Prod.snd ⊆ σ → c b r ≠ 0 → b ∈ R) :
    ez (fun r => ∑ᶠ b, c b r) τ σ = ∑ᶠ b, ez (c b) τ σ := by
  lift R to Finset B using f
  rw [finsum_eq_sum_of_support_subset (s := R) _ fun b e => let ⟨r, _, x, y, z⟩ := exists_of_eilenbergZilber_ne_zero e; h b r x y z,
    eilenbergZilber_congr₂ fun r _ _ x y => finsum_eq_sum_of_support_subset (s := R) _ fun b => h b r (fun _ => (x _).1) fun _ => (y _).1]
  simpa [Finset.sum_fn] using map_sum (AddMonoidHom.mk' (fun c : _ → k => ez c τ σ) fun _ _ => eilenbergZilber_add₂) c R

theorem eilenbergZilber_singleton_left {c : List (J × I) → k} (j) (n : σ ≠ []) : ez c [j] σ = c (σ.map (j, ·)) := by
  obtain ⟨x, σ, rfl⟩ := List.exists_cons_of_ne_nil n
  induction σ generalizing c x with
  | nil => simp [eilenbergZilber_cons_cons₂]
  | cons y σ ih => rw [eilenbergZilber_cons_cons₂]; simp [ih]

theorem eilenbergZilber_singleton_right₂ {c : List (I × J) → k} (j) (n : σ ≠ []) : ez c σ [j] = c (σ.map (·, j)) := by
  obtain ⟨x, σ, rfl⟩ := List.exists_cons_of_ne_nil n
  induction σ generalizing c x with
  | nil => simp [eilenbergZilber_cons_cons₂]
  | cons y σ ih => rw [eilenbergZilber_cons_cons₂]; simp [ih]

theorem ez_prism_eq_cob_add_cone {θ : List J → k} (cl : ∀ s, cob θ s = 0) {D} (len : ∀ s, θ s ≠ 0 → s.length = D + 2) (o : J) (z : ∀ s, s ⊆ [o] → θ s = 0) (b : I → J) :
    ∃ Ψ : List I → k, (∀ σ, Ψ σ ≠ 0 → ∃ s, s ⊆ o :: σ.map b ∧ θ s ≠ 0) ∧
      ∀ σ, ez (fun r => θ (r.map fun v => bif v.2 then b v.1 else o)) σ [false, true] = cob Ψ σ + (-1) ^ D * θ (o :: σ.map b) := by
  let η (r : List (I × Bool)) := θ (o :: r.map fun v => bif v.2 then b v.1 else o)
  refine ⟨(ez η · [false, true]), fun σ e => ?_, fun σ => ?_⟩
  · obtain ⟨r, -, a, -, e⟩ := exists_of_eilenbergZilber_ne_zero e
    refine ⟨_, List.cons_subset.2 ⟨by simp, List.forall_mem_map.2 ?_⟩, e⟩
    rintro ⟨v, _ | _⟩ m
    exacts [by simp, .tail _ (List.mem_map_of_mem (a (List.mem_map_of_mem m)))]
  by_cases n : σ = []
  · simp [n, z]
  rw [eilenbergZilber_congr₂ (c' := cob η) fun r _ _ _ _ => (sub_eq_zero.1 (cl (o :: _))).trans (cob_map ..), eilenbergZilber_coboundary₃ (c := η) (z _ (by simp))]
  have a : η (σ.map (·, false)) = 0 := z _ (by simp [List.subset_def])
  have c : η (σ.map (·, true)) = θ (o :: σ.map b) := by simp [η, comp_def]
  simp only [cob_cons, cob_nil, eilenbergZilber_singleton_right₂ _ n, a, c]
  by_cases e : θ (o :: σ.map b) = 0
  · simp [e]
  · rw [show σ.length = D + 1 by simpa using len _ e]; ring

variable (𝒜 𝔉) in
structure IsMeet (M : List I → Prop) : Prop where
  cell : ∀ σ, M σ → σ ≠ [] ∧ ¬ 𝔉.bd σ
  finite : ∀ (a : 𝒜) (σ : List I), {γ | γ ∈ stabilizer Γ a ∧ M (σ.map (𝔉.act γ))}.Finite

variable {M : List I → Prop} (h : IsMeet 𝒜 𝔉 M) (v : 𝔉.Valid) {η η' Ψ : List I → k}
include h v

theorem IsMeet.fin (σ : List I) (a a' : 𝒜) : {γ | M (σ.map (𝔉.act γ)) ∧ γ • a = a'}.Finite := by
  refine Set.not_infinite.1 fun i => ?_
  obtain ⟨δ, -, rfl⟩ := i.nonempty
  exact i (((h.finite (δ • a) (σ.map (𝔉.act δ))).image (· * δ)).subset fun γ m =>
    ⟨γ * δ⁻¹, ⟨by simp [mul_smul, m.2], by rw [mv_mv v]; simpa using m.1⟩, by simp⟩)

theorem IsMeet.thin (s : ∀ σ, η σ ≠ 0 → M σ) : η ∈ thin 𝒜 𝔉 := fun σ a a' => (h.fin v σ a a').subset fun _ => .imp_left (s _)

theorem IsMeet.detects {D} {a : 𝒜} {u : k} (d : Detects 𝔉 D (stabilizer Γ a) η) (s : ∀ σ, η σ ≠ 0 → M σ) (s' : ∀ σ, η' σ ≠ 0 → M σ) (sΨ : ∀ σ, Ψ σ ≠ 0 → M σ)
    (ne : u ≠ 0) (e : ∀ σ, η' σ = cob Ψ σ + u * η σ) : Detects 𝔉 D (stabilizer Γ a) η' := by
  have key {c} (m : c ∈ tame 𝔉 a) (cl : ∀ t, del 𝔉 c t = 0) : pair η' c = u * pair η c := by
    have := sub_pair (h.thin v s') (h.thin v (η := (u * η ·)) fun σ n => s σ (right_ne_zero_of_mul n)) m
    simp only [e, add_sub_cancel_right] at this
    rw [← pair_del v (h.thin v sΨ) (fun t n => h.cell t (sΨ t n)) m, funext cl, pair_zero, eq_comm, sub_eq_zero] at this
    rw [this]; simp [pair, mul_finsum, mul_assoc]
  refine ⟨fun N _ _ n z su cl z0 => d.bounds N n z su cl ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_), ?_⟩
  · have := key (c := fun σ => f (z σ)) ((sup_tame v su).imp fun _ h => ⟨h.1, fun σ n => h.2 σ fun e => n (by simp [e])⟩) fun t => by rw [(su.lf v).del_map, cl, map_zero]
    simpa [← map_degree v su (h.thin v s), ← map_degree v su (h.thin v s'), z0, ne] using this.symm
  · obtain ⟨c, su, cl, one⟩ := d.cycle
    exact ⟨(u⁻¹ * c ·), ⟨fun t n => su.supp t (right_ne_zero_of_mul n), su.fin.imp fun _ h t n => h t (right_ne_zero_of_mul n)⟩, by simp [del_mul, cl],
      by simp [pair_mul, key (sup_tame v su) cl, one, ne]⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
