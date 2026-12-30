import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.LocalOperator
namespace ArtinSoluble.R.Exponent

variable {D X V A : Type} [Group D] [Group X] [AddCommGroup V] [AddCommGroup A]

structure IsSemilinear (p : ℕ) [Fact p.Prime] (lam : ℤ_[p]) (act : D →* MulAut X)
    (Rel : (X → V) → (X → A) → Prop) (𝓕 : Set (D → V)) (K K₁ : Subgroup D)
    (𝓑 : Set (Subgroup D)) : Prop extends IsLocal act Rel 𝓕 where
  torsion : ∀ v : V, p • v = 0
  normal₁ : K₁.Normal
  normal : ∀ B ∈ 𝓑, B.Normal
  le : ∀ B ∈ 𝓑, B ≤ K
  smooth : ∀ f ∈ 𝓕, ∃ B ∈ 𝓑, ∀ n ∈ B ⊓ K₁, ∀ d, f (n * d) = f d
  smul_mem : ∀ f ∈ 𝓕, ∀ B ∈ 𝓑, ∀ ν : D ⧸ B → ℤ, (fun d : D => ν d • f d) ∈ 𝓕
  central : ∀ B ∈ 𝓑, ∀ g ∈ K₁, ∀ d ∈ K, d * g * d⁻¹ * g⁻¹ ∈ B
  inverted : ∀ B ∈ 𝓑, ∀ g ∈ K₁, ∀ d ∉ K, d * g * d⁻¹ * g ∈ B
  pow_mem : ∀ B ∈ 𝓑, ∀ g ∈ K₁, ∃ n, g ^ p ^ n ∈ B
  large : ∀ B ∈ 𝓑, ∀ n, ∃ g ∈ B ⊓ K₁, ∃ B' ∈ 𝓑, g ^ p ^ n ∉ B'
  semi {h h'} : Rel h h' → ∀ B ∈ 𝓑, ∀ g ∈ B ⊓ K₁, ∀ n : ℕ, ∃ l : ℕ, (p : ℤ_[p]) ^ n ∣ lam - l ∧
    Rel (fun x => h (act (g ^ l) x)) fun x => h' (act g x)

namespace IsSemilinear
variable {p : ℕ} [hp : Fact p.Prime] {lam : ℤ_[p]} {act : D →* MulAut X}
  {Rel : (X → V) → (X → A) → Prop} {𝓕 : Set (D → V)} {K K₁ : Subgroup D} {𝓑 : Set (Subgroup D)}
  (L : IsSemilinear p lam act Rel 𝓕 K K₁ 𝓑)
include L

theorem vanish (μ : (D → V) → A) (hadd : ∀ f ∈ 𝓕, ∀ f' ∈ 𝓕, μ (f + f') = μ f + μ f')
    (hμ : ∀ {h h'}, Rel h h' → ∀ x, h' x = μ fun d => h (act d x)) {f} (hf : f ∈ 𝓕)
    (s : ℤ) (hs : s * lam ≠ 1)
    (hd : ∀ d, f d ≠ 0 → ∀ B ∈ 𝓑, ∀ g ∈ K₁, d * g ^ s * d⁻¹ * g⁻¹ ∈ B) : μ f = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ (p : ℤ_[p]) ^ n ∣ s * lam - 1 := ⟨(s * lam - 1).valuation + 1, by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.2 hs)]
    omega⟩
  obtain ⟨B, hB, hfB⟩ := L.smooth f hf
  obtain ⟨g, hg, B', hB', hgn⟩ := L.large B hB n
  have := L.normal B hB; have := L.normal B' hB'; have := L.normal₁
  obtain ⟨m, hm⟩ := L.pow_mem B' hB' g hg.2
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow] at hm hgn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hm)
  have hnk : n ≤ k := by
    by_contra H
    exact hgn (orderOf_dvd_iff_pow_eq_one.1 (hk ▸ pow_dvd_pow _ (by omega)))
  have key : ∀ a b : ℤ, (g : D ⧸ B') ^ a = (g : D ⧸ B') ^ b ↔ (p : ℤ_[p]) ^ k ∣ a - b := by
    intro a b
    rw [← orderOf_dvd_sub_iff_zpow_eq_zpow, hk, ← Int.cast_sub, PadicInt.pow_p_dvd_int_iff]
    simp
  obtain ⟨l₀, hl₀⟩ : ∃ l : ℕ, (p : ℤ_[p]) ^ k ∣ lam - l :=
    ⟨_, Ideal.mem_span_singleton.1 (PadicInt.appr_spec k lam)⟩
  obtain ⟨ν, hν⟩ := exists_primitive_smul L.torsion ((g : D ⧸ B') ^ (s * l₀ - 1)) (n := m)
    (fun H => hn <| (pow_dvd_pow _ hnk).trans <| by
      have := ((key _ 0).1 (H.trans (zpow_zero _).symm)).add (hl₀.mul_left (s : ℤ_[p]))
      refine this.trans (dvd_of_eq ?_); push_cast; ring)
    (by rw [← zpow_natCast, zpow_comm, zpow_natCast, hm, one_zpow])
  obtain ⟨u, u', y, r, e⟩ := L.exists_coeff (L.smul_mem f hf B' hB' ν)
  obtain ⟨l, hl, r'⟩ := L.semi r B hB g hg k
  have e1 := (hμ r' y).symm.trans (hμ r (act g y))
  have e2 : (fun d => u (act (g ^ l) (act d y))) = (fun d => u (act d (act g y))) + f := by
    funext d
    have f2 : f (d * g) = f d := by
      simpa using hfB _ (Subgroup.Normal.conj_mem inferInstance g hg d) d
    simp only [Pi.add_apply, ← MulAut.mul_apply, ← map_mul, e, f2]
    rw [hfB (g ^ l) (Subgroup.pow_mem _ hg l)]
    by_cases h0 : f d = 0
    · simp [h0]
    have c := hd d h0 B' hB' g hg.2
    rw [← QuotientGroup.eq_one_iff] at c
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow,
      QuotientGroup.mk_pow] at c ⊢
    have c' : SemiconjBy (d : D ⧸ B') ((g : D ⧸ B') ^ s) g :=
      mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 c)
    rw [← hν, ← (c'.pow_right l).eq, mul_assoc, ← zpow_one_add, ← zpow_natCast, ← zpow_mul]
    congr 3
    refine (key _ _).2 (((hl₀.sub hl).mul_left (s : ℤ_[p])).trans (dvd_of_eq ?_))
    push_cast; ring
  rw [e2, hadd _ (L.mem r _) _ hf] at e1
  simpa using e1

open Classical in
theorem ite_mem {f} (hf : f ∈ 𝓕) (a b : ℤ) : (fun d => (if d ∈ K then a else b) • f d) ∈ 𝓕 := by
  obtain ⟨B, hB, -⟩ := L.smooth f hf
  have : ∀ d : D, (d : D ⧸ B).out ∈ K ↔ d ∈ K := fun d => by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B d
    rw [hb, K.mul_mem_cancel_right (L.le B hB b.2)]
  simpa only [this] using L.smul_mem f hf B hB fun q => if q.out ∈ K then a else b

theorem eq_of_eqOn (hl : lam ≠ -1) {h h' k k'} (r : Rel h h') (s : Rel k k') {x x'}
    (e : ∀ d ∈ K, h (act d x) = k (act d x')) : h' x = k' x' := by
  classical
  obtain ⟨μ, hadd, hμ⟩ := L.exists_measure
  have : ∀ f ∈ 𝓕, μ f = μ fun d => (if d ∈ K then (1 : ℤ) else 0) • f d := fun f hf => by
    have a := hadd _ (L.ite_mem hf 1 0) _ (L.ite_mem hf 0 1)
    rw [L.vanish μ hadd hμ (L.ite_mem hf 0 1) (-1) (by simpa [neg_eq_iff_eq_neg] using hl)
      fun d hd B hB g hg => by
        simpa using L.inverted B hB _ (inv_mem hg) d fun H => by simp [H] at hd, add_zero] at a
    rw [← a]; congr 1; funext d; by_cases H : d ∈ K <;> simp [H]
  rw [hμ r, hμ s, this _ (L.mem r x), this _ (L.mem s x')]
  congr 1; funext d; by_cases H : d ∈ K <;> simp [H, e]

theorem eq_zero_of_eqOn (hl : lam ≠ -1) {h h'} (r : Rel h h') {x}
    (e : ∀ d ∈ K, h (act d x) = 0) : h' x = 0 := by
  have a : h 1 = 0 := by simpa using L.mul r 1 1
  have b : h' 1 = 0 := by simpa using L.mul' r 1 1
  rw [← b]; exact L.eq_of_eqOn hl r r fun d hd => by simp [a, e d hd]

theorem lam_eq_one (hl : lam ≠ -1) {h h'} (r : Rel h h') {x} (hx : h' x ≠ 0) : lam = 1 := by
  classical
  by_contra H
  obtain ⟨μ, hadd, hμ⟩ := L.exists_measure
  have hf := L.ite_mem (L.mem r x) 1 0
  obtain ⟨u, u', y, s, e⟩ := L.exists_coeff hf
  apply hx
  rw [L.eq_of_eqOn hl r s (x' := y) fun d hd => by simp [e, hd], hμ s]
  simp only [e]
  refine L.vanish μ hadd hμ hf 1 (by simpa using H) fun d hd B hB g hg => ?_
  simpa using L.central B hB g hg d (by by_contra H; simp [H] at hd)

end IsSemilinear
end ArtinSoluble.R.Exponent
