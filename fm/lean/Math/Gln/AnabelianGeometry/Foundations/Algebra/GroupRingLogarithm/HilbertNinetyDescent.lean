import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.VanishingOnGroup
noncomputable section
open Classical
namespace PadicSections.G.HilbertNinetyDescent
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IntegralLogarithm PadicSections.G.AugmentationPowerNakayama PadicSections.G.VanishingOnGroup
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O}
theorem int_mod (hU : IsUnramifiedWithFrobenius l O si) {c : O} (h : (l : O) ∣ c - si c) : ∃ (z : ℤ) (d : O), c = z + l * d := by
  have := hU.2.2.2.1
  let _ := Ideal.Quotient.field (Ideal.span {(l : O)})
  let q := Ideal.Quotient.mk (Ideal.span {(l : O)})
  have : CharP (O ⧸ Ideal.span {(l : O)}) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast q]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have h1 : q c ^ l = q c := by
    rw [← map_pow, eq_comm]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by simpa using dvd_add h (hU.2.2.2.2.2 c)))
  obtain ⟨z, hz⟩ := (mem_bot_iff_intCast l _).1 ((Subfield.mem_bot_iff_pow_eq_self _ l).2 h1)
  rw [← map_intCast q, eq_comm] at hz
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hz)
  exact ⟨z, d, by rw [← hd]; ring⟩
theorem step (hU : IsUnramifiedWithFrobenius l O si) {c a : O} (h : c - si c = l * a) : ∃ (z : ℤ) (d : O), c = z + l * d ∧ d - si d = a := by
  have := hU.1
  obtain ⟨z, d, rfl⟩ := int_mod hU ⟨a, h⟩
  refine ⟨z, d, rfl, mul_left_cancel₀ (natCast_ne_zero_of_unramified hU) ?_⟩
  rw [← h]; simp; ring
theorem fixed (hU : IsUnramifiedWithFrobenius l O si) {c : O} (h : c = si c) : ∃ a : ℤ_[l], algebraMap _ O a = c := by
  refine le_of_nakayama_approximation hU ((AddMonoidHom.id O).eqLocus si.toAddMonoidHom) (algebraMap ℤ_[l] O).toAddMonoidHom.range (fun a x hx => ?_) ?_ (fun x hx => ?_) h
  · have hx : x = si x := hx
    change _ * x = si (_ * x)
    rw [map_mul, hU.2.2.2.2.1, ← hx]
  · rintro a _ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
  · have hx : x = si x := hx
    obtain ⟨z, d, e, hd⟩ := step hU (a := 0) (c := x) (by rw [← hx]; simp)
    exact ⟨d, sub_eq_zero.1 hd, z, by simp [e]⟩
theorem h90 (hU : IsUnramifiedWithFrobenius l O si) {a : O} (ha : Algebra.trace ℤ_[l] O a = 0) : ∃ c, c - si c = a := by
  have := hU.1
  have := hU.2.1
  have := hU.2.2.1
  have h0 : Module.finrank ℤ_[l] O ≠ 0 := Module.finrank_pos.ne'
  let s : O ≃ₐ[ℤ_[l]] O := ⟨si.toEquiv, si.map_mul, si.map_add, hU.2.2.2.2.1⟩
  let ψ : O →ₗ[ℤ_[l]] O := LinearMap.id - s.toLinearMap + (Algebra.linearMap ℤ_[l] O).comp (Algebra.trace ℤ_[l] O)
  have h1 : ∀ c, ψ c = c - si c + algebraMap _ O (Algebra.trace ℤ_[l] O c) := fun _ => rfl
  have h2 : ∀ c, Algebra.trace ℤ_[l] O (ψ c) = 0 → Algebra.trace ℤ_[l] O c = 0 := fun c h => by
    rw [h1, map_add, map_sub, trace_frobenius_eq₂ hU, Algebra.trace_algebraMap] at h
    simpa [h0] using h
  have h3 : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun c h => by
    have h4 := h2 c (by simp [h])
    rw [h1, h4, map_zero, add_zero, sub_eq_zero] at h
    obtain ⟨b, rfl⟩ := fixed hU h
    rw [Algebra.trace_algebraMap] at h4
    have : b = 0 := by simpa [h0] using h4
    simp [this]
  have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.range ψ)
  rw [LinearMap.finrank_range_of_inj h3, Nat.add_eq_right] at h4
  obtain ⟨r, hr, e⟩ := Module.finrank_eq_zero_iff.1 h4 ((LinearMap.range ψ).mkQ a)
  rw [← map_smul] at e
  obtain ⟨k, d, hd⟩ := dvd_pow_l ℤ_[l] hr
  obtain ⟨c, hc⟩ := Submodule.smul_mem _ d ((Submodule.Quotient.mk_eq_zero _).1 e)
  have h5 := h2 c (by simp [hc, ha])
  rw [h1, h5, map_zero, add_zero, smul_smul, mul_comm, show r * d = (l : ℤ_[l]) ^ k from hd.symm, Algebra.smul_def, map_pow, map_natCast] at hc
  clear h5 hd
  induction k generalizing c with
  | zero => exact ⟨c, by simpa using hc⟩
  | succ k ih =>
    obtain ⟨_, d, -, h⟩ := step hU (hc.trans (by rw [pow_succ', mul_assoc]))
    exact ih d h
theorem desc (hU : IsUnramifiedWithFrobenius l O si) {V Γ : Type} [AddCommGroup V] [Module O V] (σ : V →+ V) (e : Γ → V) (he : ∀ (c : O) g, σ (c • e g) = si c • e g) (B : Submodule O V)
    (hB : ∀ x ∈ B, σ x ∈ B) (hl : ∀ x, (l : O) • x ∈ B) (W : AddSubgroup V) (hW : ∀ g, e g ∈ W) (hBW : ∀ x ∈ B, x ∈ W) (S : Finset Γ) :
    ∀ a : Γ → O, ∑ g ∈ S, a g • e g - σ (∑ g ∈ S, a g • e g) ∈ B → ∑ g ∈ S, a g • e g ∈ W := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert g S hg ih =>
    intro a h
    rw [Finset.sum_insert hg] at h ⊢
    by_cases h1 : (l : O) ∣ a g - si (a g)
    · obtain ⟨z, d, hz⟩ := int_mod hU h1
      obtain ⟨b, hb⟩ := h1
      refine add_mem ?_ (ih a ?_)
      · rw [hz, add_smul, mul_smul, Int.cast_smul_eq_zsmul]; exact add_mem (zsmul_mem (hW g) z) (hBW _ (hl _))
      · convert sub_mem h (hl (b • e g)) using 1
        rw [map_add, he, smul_smul, ← hb]; module
    · obtain ⟨b, c, hc, hbc⟩ := hU.2.2.2.1.exists_inv (mt Ideal.mem_span_singleton.1 h1)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hc
      have h2 : (a g • e g + ∑ k ∈ S, a k • e k) - ∑ k ∈ S, (a k - a g * b * (a k - si (a k))) • e k ∈ B := by
        convert add_mem (B.smul_mem (a g * b) h) (hl ((a g * c) • e g)) using 1
        simp only [map_add, map_sum, he, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        linear_combination (norm := module) (congrArg (a g * ·) hbc.symm) • e g
      have h3 := ih (fun k => a k - a g * b * (a k - si (a k))) (by
        convert add_mem (sub_mem h h2) (hB _ h2) using 1
        rw [map_sub]; abel)
      simpa using add_mem (hBW _ h2) h3
end PadicSections.G.HilbertNinetyDescent
