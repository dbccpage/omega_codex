import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Rigidity

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Iwasawa IsLocalRing

variable {p g : ℕ} [Fact p.Prime]

theorem mem_span_pair_of_mul_mem {T : Type} [CommGroup T] [TopologicalSpace T] (K : Crowell p T)
    {a b : Iwasawa p T} (ha : ¬(p : Iwasawa p T) ∣ a) {n : ℕ}
    (h : ∀ i, K.param i ^ n * b ∈ Ideal.span {(p : Iwasawa p T), a}) :
    b ∈ Ideal.span {(p : Iwasawa p T), a} := by
  have := K.isFree
  let q := Ideal.Quotient.mk (Ideal.span {(p : Iwasawa p T)})
  have mem (a b) : b ∈ Ideal.span {(p : Iwasawa p T), a} ↔ q a ∣ q b := by
    rw [Ideal.span_insert, sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
  have coprime {i k} (hik : k ≠ i) : ¬q (K.param i) ∣ q (K.param k) := by
    simpa only [Set.image_singleton, mem] using K.isBasis.notMem_span_insert_image K.span_param (s := {i}) hik
  obtain ⟨k, i, hik⟩ := (Fin.nontrivial_iff_two_le.2 (le_trans (by norm_num) K.four_le)).exists_pair_ne
  have prime : Prime (q (K.param i)) := by
    refine ⟨fun e => coprime hik.symm (e ▸ dvd_zero _), fun e => coprime hik e.dvd,
      Ideal.Quotient.mk_surjective.forall₂.2 fun u v => ?_⟩
    simpa only [Set.image_singleton, mem, map_mul] using
      (K.isBasis.isPrime_span_insert_image K.span_param {i}).mem_or_mem (x := u) (y := v)
  simp only [mem, map_mul, map_pow] at h ⊢
  obtain ⟨u, hu⟩ := h i
  obtain ⟨v, hv⟩ := h k
  obtain ⟨f, rfl⟩ := prime.pow_dvd_of_dvd_mul_left (b := u) n (mt (prime.dvd_of_dvd_pow (n := n)) (coprime hik))
    ⟨v, mul_left_cancel₀ (a := q a) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ha)
      (by linear_combination q (K.param i) ^ n * hv - q (K.param k) ^ n * hu)⟩
  exact ⟨f, mul_left_cancel₀ (pow_ne_zero n prime.ne_zero) (by linear_combination hu)⟩

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}
  (h : Φ.LiesOver ρ) (K : Crowell p (Layer Φ.kernel)) (O : OpenSubgroup Φ.group)
  {a b : Iwasawa p (Layer Φ.kernel)}

local notation "Λ" => Iwasawa p (Layer Φ.kernel)

include h K

theorem mem_span_pair_of_fixed (ha : ¬(p : Λ) ∣ a)
    (H : ∀ e ∈ O, (p : Λ) ∣ map p (layerAction Φ e) a * b - map p (layerAction Φ e) b * a) :
    b ∈ Ideal.span {(p : Λ), a} := by
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_map_mem h O
    (I := Submodule.comap (LinearMap.mulRight Λ b) (Ideal.span {(p : Λ), a}))
    (Ideal.mem_span_pair.2 ⟨b, 0, by simp [mul_comm]⟩) ha fun e he =>
      let ⟨u, hu⟩ := H e he
      Ideal.mem_span_pair.2 ⟨u, map p (layerAction Φ e) b, by
        rw [LinearMap.mulRight_apply]; linear_combination -hu⟩
  exact mem_span_pair_of_mul_mem K ha fun i =>
    hn (Ideal.pow_mem_pow ((augmentationIdeal_lt_maximalIdeal p _).le (K.param_mem i)) n)

theorem exists_constant_of_fixed (ha : ¬(p : Λ) ∣ a)
    (H : ∀ e ∈ O, (p : Λ) ∣ map p (layerAction Φ e) a * b - map p (layerAction Φ e) b * a) :
    ∃ c : ℤ_[p], (p : Λ) ∣ b - algebraMap _ _ c * a := by
  obtain ⟨u, f, hf⟩ := Ideal.mem_span_pair.1 (mem_span_pair_of_fixed h K O ha H)
  refine ⟨augmentation p _ f, by_contra fun hb => ?_⟩
  obtain ⟨v, f', hf'⟩ := Ideal.mem_span_pair.1 <| mem_span_pair_of_fixed (b := a) h K O hb fun e he =>
    (H e he).trans ⟨-1, by rw [map_sub, map_mul, AlgHom.commutes]; ring⟩
  have := ((prime_p p _).dvd_or_dvd (b := 1 - f' * (f - algebraMap _ _ (augmentation p _ f)))
    ⟨v + f' * u, by linear_combination -hf' - f' * hf⟩).resolve_left ha
  exact (PadicInt.prime_p (p := p)).not_dvd_one (by simpa using map_dvd (augmentation p _) this)

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
