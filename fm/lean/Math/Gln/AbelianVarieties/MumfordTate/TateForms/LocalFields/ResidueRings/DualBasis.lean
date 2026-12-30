import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Defs

open NumberField
noncomputable section
namespace MumfordTateTateForms.LU

theorem exists_pow_factorization_norm_eq_card_pow {L O : Type} [Field L] [NumberField L] [CommRing O] {q : ℕ} (q0 : q ≠ 0) {ρ : 𝓞 L →+* O} (h : Fr q ρ) :
    ∃ (a a' u' π π' u : 𝓞 L) (n : ℕ), 0 < n ∧ ρ a' = 1 ∧ (∀ x, ρ x = 0 → (q : 𝓞 L) ∣ a' * x) ∧ a * a' = q * u' ∧ IsCoprime u' q ∧ a ^ n = π * u ∧
      IsCoprime u q ∧ π * π' = (q : 𝓞 L) ^ n ∧ |Algebra.norm ℚ (π : L)| = (Nat.card (𝓞 L ⧸ RingHom.ker ρ) : ℚ) ^ n := by
  classical
  obtain ⟨hq, ⟨j, hj1, hjd⟩, -⟩ := h
  have hqO : (q : O) = 0 := by simpa using hq
  have hqI : (q : 𝓞 L) ∈ RingHom.ker ρ := hq
  have hq0 : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr q0
  obtain ⟨t, ht⟩ := hjd (1 - j) (by simp [hj1])
  set I := RingHom.ker ρ with hIdef
  have hmem : ∀ x, x ∈ I ↔ ρ x = 0 := fun x => RingHom.mem_ker
  have hI0 : I ≠ 0 := fun h0 => hq0 (by rw [h0] at hqI; simpa using hqI)
  have hjI : 1 - j ∈ I := by rw [hmem]; simp [hj1]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 L, a = q + (1 - j) ^ 2 := ⟨_, rfl⟩
  have haI : a ∈ I := by rw [hmem, ha]; simp [hqO, hq, hj1]
  have hS : Ideal.span {a} ⊔ I * I = I := by
    refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr haI) Ideal.mul_le_right) ?_
    have hqS : (q : 𝓞 L) ∈ Ideal.span {a} ⊔ I * I := by
      have e : (q : 𝓞 L) = a * j + (1 - j) * (q * (1 - t)) := by
        rw [ha]; linear_combination -(1 - j) * ht
      rw [e]
      exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)))
        (Ideal.mem_sup_right (Ideal.mul_mem_mul hjI (Ideal.mul_mem_right _ _ hqI)))
    intro x hx
    obtain ⟨w, hw⟩ := hjd x ((hmem x).mp hx)
    have e : x = q * w + x * (1 - j) := by linear_combination hw
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hqS) (Ideal.mem_sup_right (Ideal.mul_mem_mul hx hjI))
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haI)
  have hKI : K ⊔ I = ⊤ := by
    apply mul_left_cancel₀ hI0
    rw [Ideal.mul_sup, ← hK, Ideal.mul_top, hS]
  have haK : a ∈ K := by
    have : a ∈ I * K := by rw [← hK]; exact Ideal.mem_span_singleton_self a
    exact (Ideal.mul_le_right : I * K ≤ K) this
  have hKq : K ⊔ Ideal.span {(q : 𝓞 L)} = ⊤ := by
    have h1 : (1 : 𝓞 L) ∈ K ⊔ I := by rw [hKI]; trivial
    obtain ⟨k, hk, i, hi, hki⟩ := Submodule.mem_sup.mp h1
    obtain ⟨w, hw⟩ := hjd i ((hmem i).mp hi)
    rw [Ideal.eq_top_iff_one]
    have e : (1 : 𝓞 L) = (k + i * a) + q * (w * (2 - j) - i) := by
      rw [ha]; linear_combination (-1 : 𝓞 L) * hki + (2 - j) * hw
    rw [e]
    exact Submodule.add_mem_sup (add_mem hk (K.mul_mem_left i haK))
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have hI0m : I ∈ nonZeroDivisors (Ideal (𝓞 L)) := mem_nonZeroDivisors_of_ne_zero hI0
  set n := Fintype.card (ClassGroup (𝓞 L)) with hn
  have hP : (I ^ n).IsPrincipal := by
    refine (ClassGroup.mk0_eq_one_iff (pow_mem hI0m n)).mp ?_
    rw [← SubmonoidClass.mk_pow I hI0m, map_pow, pow_card_eq_one]
  obtain ⟨π, hπ⟩ := hP.principal
  rw [Ideal.submodule_span_eq] at hπ
  have hπ0 : Ideal.span {π} ≠ 0 := by rw [← hπ]; exact pow_ne_zero _ hI0
  obtain ⟨π', hπ'⟩ : π ∣ (q : 𝓞 L) ^ n := by
    rw [← Ideal.mem_span_singleton, ← hπ]; exact Ideal.pow_mem_pow hqI n
  obtain ⟨u, hau⟩ : π ∣ a ^ n := by
    rw [← Ideal.mem_span_singleton, ← hπ]; exact Ideal.pow_mem_pow haI n
  have hu : Ideal.span {u} = K ^ n := by
    apply mul_left_cancel₀ hπ0
    rw [Ideal.span_singleton_mul_span_singleton, ← hau, ← Ideal.span_singleton_pow, hK, mul_pow, hπ]
  have hcop : IsCoprime u (q : 𝓞 L) := by
    rw [← Ideal.isCoprime_span_singleton_iff, hu]
    exact (Ideal.isCoprime_iff_sup_eq.mpr hKq).pow_left
  have hnorm : ((Algebra.norm ℤ π).natAbs : ℤ) = (Nat.card (𝓞 L ⧸ I) : ℤ) ^ n := by
    rw [← Ideal.absNorm_span_singleton, ← hπ, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    push_cast; rfl
  refine ⟨a, q + j ^ 2, 1 + q * (1 - t) ^ 2, π, π', u, n, Fintype.card_pos, by simp [hqO, hq, hj1], ?_, ?_,
    ⟨1, -(1 - t) ^ 2, by ring⟩, hau, hcop, hπ'.symm, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := hjd x hx
    exact ⟨x + j * w, by linear_combination j * hw⟩
  · rw [ha]; linear_combination (j * (1 - j) + q * t - 2 * q) * ht
  · rw [← Algebra.coe_norm_int, Int.natCast_natAbs] at *
    exact_mod_cast hnorm

variable {R O : Type} [CommRing R] [CommRing O] {ρ : R →+* O} {n : ℕ} {b : Fin n → O} (s : ∀ y, ∃ a : Fin n → R, y = ∑ i, ρ (a i) * b i)
  (f : ∀ a : Fin n → R, ∑ i, ρ (a i) * b i = 0 → ∀ i, ρ (a i) = 0)
include s f
theorem card_eq_card_quotient_ker_pow : Nat.card O = Nat.card (R ⧸ RingHom.ker ρ) ^ n := by
  classical
  let g : (Fin n → R ⧸ RingHom.ker ρ) → O := fun c => ∑ i, RingHom.kerLift ρ (c i) * b i
  have hg : Function.Bijective g := by
    constructor
    · intro c c' h
      obtain ⟨a, rfl⟩ : ∃ a : Fin n → R, (fun i => Ideal.Quotient.mk (RingHom.ker ρ) (a i)) = c :=
        ⟨fun i => (Ideal.Quotient.mk_surjective (c i)).choose,
          funext fun i => (Ideal.Quotient.mk_surjective (c i)).choose_spec⟩
      obtain ⟨a2, rfl⟩ : ∃ a : Fin n → R, (fun i => Ideal.Quotient.mk (RingHom.ker ρ) (a i)) = c' :=
        ⟨fun i => (Ideal.Quotient.mk_surjective (c' i)).choose,
          funext fun i => (Ideal.Quotient.mk_surjective (c' i)).choose_spec⟩
      simp only [g, RingHom.kerLift_mk] at h
      have h' := f (a - a2) (by simp [map_sub, sub_mul, Finset.sum_sub_distrib, h])
      funext i
      rw [Ideal.Quotient.eq, RingHom.mem_ker]
      simpa using h' i
    · intro y
      obtain ⟨a, rfl⟩ := s y
      exact ⟨fun i => Ideal.Quotient.mk _ (a i), by simp [g, RingHom.kerLift_mk]⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fun, Nat.card_fin]

theorem exists_dual_addMonoidHom_zmod {β : Type} (ω : Module.Basis β ℤ R) {q : ℕ} {a' : R} (d : ∀ x, ρ x = 0 → (q : R) ∣ a' * x) :
    ∃ φ : Fin n → β → O →+ ZMod q, ∀ i i' c x, φ i c (ρ x * b i') = if i = i' then (ω.repr (a' * x) c : ZMod q) else 0 := by
  classical
  choose g hg using s
  have key : ∀ a a2 : Fin n → R, ∑ i, ρ (a i) * b i = ∑ i, ρ (a2 i) * b i →
      ∀ i c, (ω.repr (a' * a i) c : ZMod q) = ω.repr (a' * a2 i) c := by
    intro a a2 h i c
    have h0 := f (a - a2) (by simp [map_sub, sub_mul, Finset.sum_sub_distrib, h]) i
    obtain ⟨w, hw⟩ := d _ h0
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-ω.repr w c, ?_⟩
    have e : a' * a2 i - a' * a i = (-(q : ℤ)) • w := by
      rw [zsmul_eq_mul]; push_cast; simp only [Pi.sub_apply] at hw; linear_combination -hw
    have e2 := congrArg (fun z => ω.repr z c) e
    simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at e2
    rw [e2]; ring
  refine ⟨fun i c => AddMonoidHom.mk' (fun y => (ω.repr (a' * g y i) c : ZMod q)) fun y y' => ?_, ?_⟩
  · rw [key (g (y + y')) (g y + g y')
      (by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← hg]) i c]
    simp [mul_add]
  · intro i i' c x
    simp only [AddMonoidHom.mk'_apply]
    rw [key (g (ρ x * b i')) (Pi.single i' x) (by
      rw [← hg, Finset.sum_eq_single i' (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp) i c]
    by_cases hi : i = i'
    · subst hi; simp
    · simp [Pi.single_apply, hi]

end MumfordTateTateForms.LU
