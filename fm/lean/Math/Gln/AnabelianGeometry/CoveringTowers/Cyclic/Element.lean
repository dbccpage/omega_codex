import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Span
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Derivation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Data

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C] (D : Data p r T T₀ C)

theorem map_linearTrace_of_trace_eq_pow {z : MonoidAlgebra (Iwasawa p T) C} {s : Iwasawa p T} {k : ℕ}
    (h : D.base.trace (D.linearRep z) = (Iwasawa.map p D.j s * D.cover.root) ^ k) :
    Iwasawa.map p D.j (D.linearTrace z) =
      if p ∣ k then p * (Iwasawa.map p D.j s * D.cover.root) ^ k else 0 := by
  obtain ⟨b, hb⟩ : ∃ b, (Iwasawa.map p D.j s * D.cover.root) ^ k =
      Iwasawa.map p D.j b * D.cover.root ^ (k % p) :=
    ⟨s ^ k * D.cover.radicand ^ (k / p), by
      rw [map_mul, map_pow, map_pow, D.cover.map_radicand, mul_assoc, ← pow_mul, ← pow_add,
        Nat.div_add_mod, mul_pow]⟩
  rw [D.map_linearTrace (a := fun i => if k % p = i then b else 0), hb]
  · by_cases hk : k % p = 0 <;> simp [Nat.dvd_iff_mod_eq_zero, hk]
  · simp [h, hb, apply_ite (Iwasawa.map p D.j), Nat.mod_lt k (NeZero.pos p)]

theorem exists_derivation_radicand : ∃ δ : Derivation ℤ_[p] (Iwasawa p T) (Iwasawa p T),
    (∀ a, Iwasawa.map p D.j a = 0 → Iwasawa.map p D.j (δ a) = 0) ∧
      δ D.cover.radicand = D.cover.radicand := by
  have := D.cover.isFree_up
  refine ⟨Iwasawa.derivation (D.cover.isBasis_up.coord (.inl 0)), fun a ha => ?_,
    by simp [Iwasawa.derivation_of]⟩
  replace ha := D.cover.span_normal.ge ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    simp [CyclicCover.normal, Iwasawa.derivation_of]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul b a ha h => simp [h, RingHom.mem_ker.1 (D.cover.span_normal.le ha)]

theorem exists_element {q : Ideal (Iwasawa p T)} (hq : IsGoodPrime D.j q) :
    ∃ (a : MonoidAlgebra (Iwasawa p T) C) (s : Iwasawa p T), s ∉ q ∧
      (∀ k, D.base.trace (D.linearRep a ^ (k + 1)) = (Iwasawa.map p D.j s * D.cover.root) ^ (k + 1)) ∧
      ∀ N : ℕ, ∃ t ∉ q, ∃ (m : ℕ) (x y : Fin m → MonoidAlgebra (Iwasawa p T) C),
        D.linearRep (∑ i, x i * a ^ N * y i) = Iwasawa.map p D.j t • 1 := by
  obtain ⟨s, hs, hlift⟩ := D.exists_linearRep_eq hq
  choose lift hlift using hlift
  have hI := D.cover.not_augmentationIdeal_le D.two_le hq
  obtain ⟨q, hq, hp, -, rfl⟩ := hq
  obtain ⟨d, hd, ⟨B⟩⟩ := D.base.exists_frame q fun h =>
    hI fun a ha => h ((Iwasawa.augmentation_map _ _).trans ha)
  obtain ⟨m, v, l, i₀, hlv, hsum⟩ : ∃ (m : ℕ) (v : Fin m → D.base.module)
      (l : Fin m → Module.Dual (Iwasawa p T₀) D.base.module) (i : Fin m),
      l i (v i) = d ∧ ∀ w, ∑ i, l i w • v i = d • w := by
    refine ⟨_, fun i => B.ofFree (Pi.single i 1), fun i => .proj i ∘ₗ B.toFree,
      ⟨0, by have := D.base.four_le; omega⟩, by simp [B.toFree_ofFree], fun w => ?_⟩
    rw [← B.ofFree_toFree, pi_eq_sum_univ' (B.toFree w)]
    simp
  obtain ⟨s', -, hs', b, hb⟩ := D.cover.exists_dvd_map hp (hq.mul_notMem hs hd)
  obtain ⟨a, e, he, ha⟩ : ∃ (a : MonoidAlgebra (Iwasawa p T) C) (e : Iwasawa p T₀),
      e * d = Iwasawa.map p D.j s' * D.cover.root ∧ D.linearRep a = e • (l i₀).smulRight (v i₀) :=
    ⟨lift ((b * D.cover.root) • (l i₀).smulRight (v i₀)), Iwasawa.map p D.j s * (b * D.cover.root),
      by rw [hb]; ring, by rw [hlift, smul_smul]⟩
  have hpow (k : ℕ) : (D.linearRep a ^ k) (v i₀) = (e * d) ^ k • v i₀ := by
    have : D.linearRep a (v i₀) = (e * d) • v i₀ := by simp [ha, hlv, smul_smul]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, this, smul_smul, pow_succ]
  refine ⟨a, s', hs', fun k => ?_, fun N => ?_⟩
  · have : D.linearRep a ^ (k + 1) = (l i₀).smulRight (e • (D.linearRep a ^ k) (v i₀)) := by
      rw [pow_succ]
      generalize D.linearRep a ^ k = f
      ext w
      simp [ha, smul_comm e]
    rw [this, D.base.trace_smulRight, hpow, ← he]
    simp only [map_smul, hlv, smul_eq_mul]
    ring
  have hed : (e * d) ^ N ∉ q := fun h => hq.mul_notMem hs'
    (Ideal.notMem_of_isUnit q ((Group.isUnit _).map (Iwasawa.of p))) (he ▸ hq.mem_of_pow_mem N h)
  obtain ⟨t, -, ht, c, hc⟩ := D.cover.exists_dvd_map hp
    (hq.mul_notMem (hq.mul_notMem (hq.mul_notMem hs hs) (hq.mul_notMem hed hd)) hd)
  refine ⟨t, ht, m, fun i => lift (c • (l i₀).smulRight (v i)),
    fun i => lift ((l i).smulRight (v i₀)), LinearMap.ext fun w => ?_⟩
  rw [LinearMap.smul_apply, Module.End.one_apply, hc, mul_right_comm, mul_smul, ← hsum,
    Finset.smul_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, hlift, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, map_smul, hpow, hlv]
  module

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Data
