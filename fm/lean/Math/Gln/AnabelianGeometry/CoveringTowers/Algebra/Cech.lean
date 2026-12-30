import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cech

open Filter

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {x : ι → R} {L : Submodule R V} {f g : R} {v : V}

variable (L f) in
def away : Submodule R V where
  carrier := {v | ∃ n : ℕ, f ^ n • v ∈ L}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {v w} ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by
    rw [show f ^ (m + n) • (v + w) = f ^ n • f ^ m • v + f ^ m • f ^ n • w by module]
    exact L.add_mem (L.smul_mem _ hm) (L.smul_mem _ hn)⟩
  smul_mem' r v := fun ⟨n, hn⟩ => ⟨n, smul_comm r (f ^ n) v ▸ L.smul_mem r hn⟩

theorem eventually_pow_smul_mem (h : v ∈ away L f) : ∀ᶠ n : ℕ in atTop, f ^ n • v ∈ L := by
  obtain ⟨m, hm⟩ := h
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← pow_sub_mul_pow f hn, mul_smul]
  exact L.smul_mem _ hm

theorem hartogs (h : HasDepthGE L (Ideal.span (Set.range x)) 2) {i : ι} (hi : IsSMulRegular V (x i))
    (hv : ∀ i, v ∈ away L (x i)) : v ∈ L := by
  choose e he using hv
  obtain ⟨m, hm⟩ := Koszul.cochain_one (h.pow e) (a := fun i => ⟨_, he i⟩) fun i j =>
    Subtype.ext (smul_comm _ _ v)
  exact (hi.pow (e i) (congrArg Subtype.val (hm i)) : v = m) ▸ m.2

theorem bijective_pow (h : Function.Bijective (f • · : V → V)) (n : ℕ) :
    Function.Bijective (f ^ n • · : V → V) := by
  simpa only [smul_iterate] using h.iterate n

theorem bijective_mul (hf : Function.Bijective (f • · : V → V))
    (hg : Function.Bijective (g • · : V → V)) : Function.Bijective ((f * g) • · : V → V) := by
  simpa only [mul_smul, Function.comp_def] using hf.comp hg

theorem coboundary_one [Finite ι] (h : HasDepthGE L (Ideal.span (Set.range x)) 3)
    (hx : ∀ i, Function.Bijective (x i • · : V → V)) {c : ι → ι → V}
    (hc : ∀ i j, c i j ∈ away L (x i * x j)) (hd : ∀ i j k, c j k - c i k + c i j = 0) :
    ∃ b : ι → V, (∀ i, b i ∈ away L (x i)) ∧ ∀ i j, c i j = b j - b i := by
  have := fun i j => eventually_pow_smul_mem (hc i j)
  simp only [← eventually_all] at this
  obtain ⟨n, hn⟩ := this.exists
  obtain ⟨a, ha⟩ := Koszul.cochain_two (h.pow fun _ => n) (a := fun i j => ⟨_, hn i j⟩) fun i j k => by
    ext
    push_cast
    linear_combination (norm := module) (x i * x j * x k) ^ n • hd i j k
  choose b hb using fun i => (bijective_pow (hx i) n).2 (a i)
  beta_reduce at hb
  refine ⟨b, fun i => ⟨n, hb i ▸ (a i).2⟩, fun i j =>
    (bijective_pow (bijective_mul (hx i) (hx j)) n).1 ?_⟩
  have := congrArg Subtype.val (ha i j)
  push_cast [← hb] at this ⊢
  linear_combination (norm := module) this

theorem coboundary_two [Finite ι] (h : HasDepthGE L (Ideal.span (Set.range x)) 4)
    (hx : ∀ i, Function.Bijective (x i • · : V → V)) {c : ι → ι → ι → V}
    (hc : ∀ i j k, c i j k ∈ away L (x i * x j * x k))
    (hd : ∀ i j k l, c j k l - c i k l + c i j l - c i j k = 0) :
    ∃ b : ι → ι → V, (∀ i j, b i j ∈ away L (x i * x j)) ∧
      ∀ i j k, c i j k = b j k - b i k + b i j := by
  have := fun i j k => eventually_pow_smul_mem (hc i j k)
  simp only [← eventually_all] at this
  obtain ⟨n, hn⟩ := this.exists
  obtain ⟨a, ha⟩ := Koszul.cochain_three (h.pow fun _ => n) (a := fun i j k => ⟨_, hn i j k⟩)
    fun i j k l => by
      ext
      push_cast
      linear_combination (norm := module) (x i * x j * x k * x l) ^ n • hd i j k l
  choose b hb using fun i j => (bijective_pow (bijective_mul (hx i) (hx j)) n).2 (a i j)
  beta_reduce at hb
  refine ⟨b, fun i j => ⟨n, hb i j ▸ (a i j).2⟩, fun i j k =>
    (bijective_pow (bijective_mul (bijective_mul (hx i) (hx j)) (hx k)) n).1 ?_⟩
  have := congrArg Subtype.val (ha i j k)
  push_cast [← hb] at this ⊢
  linear_combination (norm := module) this

end MainClauses.AnabelianReciprocity.Tower.Cech
