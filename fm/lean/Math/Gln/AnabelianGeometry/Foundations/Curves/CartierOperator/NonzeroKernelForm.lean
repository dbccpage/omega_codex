import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Lemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem nonzero_cartierKernel_form_of_exact {p l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E)
    (θ : KaehlerDifferential k F) {f : F} {A B D Z : HDiv k F}
    (hcop : Nat.Coprime p (l ^ a)) (hl : l.Prime) (ha : 1 ≤ a)
    (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (hy0 : c.y ≠ 0) (hf0 : f ≠ 0)
    (hline : ∀ η : KaehlerDifferential k F, ∃ g : F, η = g • θ)
    (hP : pull E (pull E₁ θ) ≠ 0)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E) (hCE : IsCartier p CE)
    (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hDv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    (hDf : IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D)) (hAB : IsReducedPair A B)
    (hRegIn : ∀ j < l ^ a, ∀ g : F, g ≠ 0 →
      (∀ V : HPlace k F, 0 ≤ ((l ^ a : ℕ) : ℤ) * (PadicSections.V.PlaceOrder₂ V g + Z V) +
        (j : ℤ) * (A - B + ((l ^ a : ℕ) : ℤ) • D) V + (((l ^ a : ℕ) : ℤ) - 1)) →
      c.y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E)
    (hForm : ∀ g : F, g ≠ 0 → ∀ G : HDiv k F,
      (FormIn G (g • θ) ↔ ∀ V : HPlace k F, -G V ≤ PadicSections.V.PlaceOrder₂ V g + Z V))
    (hinj : Set.InjOn CE c.newHolo) : NoExactFormTriple p l (l ^ a) A B D := by
  intro i hi0 hin hli ⟨g, hdg, hFg⟩
  have hn0 : 0 < l ^ a := by omega
  obtain ⟨H, hH⟩ := hline (dd (k := k) g)
  have hH0 : H ≠ 0 := by rintro rfl; exact hdg (by rw [hH, zero_smul])
  obtain ⟨s, hs_def⟩ : ∃ s, s = l ^ a - i := ⟨_, rfl⟩
  have hi : i = l ^ a - s := by omega
  have hs : s < l ^ a := by omega
  have hs0 : 0 < s := by omega
  have hln : l ∣ l ^ a := dvd_pow_self l (by omega)
  have hlp : ¬ l ∣ p := by
    intro h
    have := Nat.Coprime.coprime_dvd_left h hcop
    exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm (this.coprime_dvd_right hln)) dvd_rfl)
  have hls : ¬ l ∣ s := by
    intro h; apply hli
    have := Nat.dvd_sub hln h
    rwa [hs_def, Nat.sub_sub_self hin.le] at this
  have hps : p * s = (p * s) % l ^ a + l ^ a * (p * s / l ^ a) := (Nat.mod_add_div _ _).symm
  have hlj : ¬ l ∣ (p * s) % l ^ a := by
    intro h
    have h1 : l ∣ p * s := by
      rw [hps]; exact dvd_add h (dvd_mul_of_dvd_left hln _)
    rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
    · exact hlp h2
    · exact hls h2
  rw [hi] at hFg
  obtain ⟨R, hR⟩ : ∃ R, R = p * s / l ^ a := ⟨_, rfl⟩
  obtain ⟨j, hjd⟩ : ∃ j, j = (p * s) % l ^ a := ⟨_, rfl⟩
  rw [← hR, ← hjd] at hps
  rw [← hjd] at hlj
  have hj : j < l ^ a := by rw [hjd]; exact Nat.mod_lt _ hn0
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact hlj (dvd_zero l))
  have hfR : f ^ R ≠ 0 := pow_ne_zero _ hf0
  have hfp : f ^ p ≠ 0 := pow_ne_zero _ hf0
  have hG0 : (f ^ p)⁻¹ * f ^ R * H ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hfp) hfR) hH0
  have hfE : algebraMap E₁ E (algebraMap F E₁ f) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hf0)
  have hC : CE (c.y ^ j • pull E (pull E₁ (((f ^ p)⁻¹ * f ^ R * H) • θ))) = 0 := by
    have e : c.y ^ j • pull E (pull E₁ (((f ^ p)⁻¹ * f ^ R * H) • θ)) =
        (c.y ^ s * (algebraMap E₁ E (algebraMap F E₁ f))⁻¹) ^ p •
          dd (k := k) (algebraMap E₁ E (algebraMap F E₁ g)) := by
      rw [← pull_pull_dd, hH, pull_pull_smul, pull_pull_smul, smul_smul, smul_smul]
      congr 1
      have hy : (c.y ^ s) ^ p = c.y ^ j * (algebraMap E₁ E (algebraMap F E₁ f)) ^ R := by
        rw [← pow_mul, mul_comm s p]
        conv_lhs => rw [hps]
        rw [pow_add, pow_mul, kummerTower_root_pow c hf ha]
      rw [mul_pow, hy, map_mul, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, map_pow, map_pow,
        map_pow, map_pow, inv_pow]
      field_simp
    rw [e, hCE.semi, hCE.exact, smul_zero]
  have hω0 : c.y ^ j • pull E (pull E₁ (((f ^ p)⁻¹ * f ^ R * H) • θ)) ≠ 0 := by
    rw [pull_pull_smul]
    exact smul_ne_zero (pow_ne_zero _ hy0)
      (smul_ne_zero ((map_ne_zero _).2 ((map_ne_zero _).2 hG0)) hP)
  refine hω0 (hinj (Submodule.mem_inf.2 ⟨?_, pow_smul_pull_mem_newForms c hl hlj _⟩) (zero_mem _)
    (by rw [hC, map_zero]))
  refine hRegIn j hj _ hG0 (fun V => ?_)
  have hFV := (hForm H hH0 _).1 (hH ▸ hFg) V
  have hoG : PadicSections.V.PlaceOrder₂ V ((f ^ p)⁻¹ * f ^ R * H) =
      -((p : ℤ) * PadicSections.V.PlaceOrder₂ V f) + (R : ℤ) * PadicSections.V.PlaceOrder₂ V f + PadicSections.V.PlaceOrder₂ V H := by
    rw [PadicSections.V.placeOrder_mul₂ hU hDv (mul_ne_zero (inv_ne_zero hfp) hfR) hH0,
      PadicSections.V.placeOrder_mul₂ hU hDv (inv_ne_zero hfp) hfR, ord_inv_eq_neg_of_ne_zero hU hDv hfp,
      PadicSections.V.placeOrder_pow hU hDv hf0, PadicSections.V.placeOrder_pow hU hDv hf0]
  have hof := PadicSections.V.placeOrder_eq_of_isDivOf hU hDf V
  have hA0 : 0 ≤ A V := hAB.1 V
  have hB0 : 0 ≤ B V := hAB.2.1 V
  have hAB1 : A V + B V ≤ 1 := by simpa using hAB.2.2.1 V
  have he1 : (p * (l ^ a - s) / l ^ a) * l ^ a ≤ p * (l ^ a - s) := Nat.div_mul_le_self _ _
  have he2 : p * (l ^ a - s) < (p * (l ^ a - s) / l ^ a) * l ^ a + l ^ a :=
    Nat.lt_div_mul_add hn0
  have hsub : ((l ^ a - s : ℕ) : ℤ) = ((l ^ a : ℕ) : ℤ) - (s : ℤ) := by
    rw [Nat.cast_sub hs.le]
  have hpsZ : (p : ℤ) * s = ((l ^ a : ℕ) : ℤ) * (R : ℤ) + j := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hps
    push_cast at this ⊢
    linarith
  have he1Z : ((l ^ a : ℕ) : ℤ) * ((p * (l ^ a - s) / l ^ a : ℕ) : ℤ) ≤
      (p : ℤ) * (((l ^ a : ℕ) : ℤ) - s) := by
    rw [← hsub]; exact_mod_cast (by rw [mul_comm] at he1; exact he1)
  have he2Z : (p : ℤ) * (((l ^ a : ℕ) : ℤ) - s) <
      ((l ^ a : ℕ) : ℤ) * ((p * (l ^ a - s) / l ^ a : ℕ) : ℤ) + ((l ^ a : ℕ) : ℤ) := by
    rw [← hsub]; exact_mod_cast (by rw [mul_comm ((p * (l ^ a - s) / l ^ a))] at he2; exact he2)
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_neg] at hFV hof ⊢
  rw [hoG, hof]
  rw [hof] at hoG
  have key := component_regular_of_goodTriple_bound (by exact_mod_cast hn0) hpsZ (by exact_mod_cast hj0)
    (by exact_mod_cast hj) he1Z he2Z hA0 hB0 hAB1
    (X := -((p : ℤ) * (A V - B V + ((l ^ a : ℕ) : ℤ) * D V)) +
      (R : ℤ) * (A V - B V + ((l ^ a : ℕ) : ℤ) * D V) + PadicSections.V.PlaceOrder₂ V H + Z V) (d := D V)
    (by push_cast [hsub] at hFV ⊢; linarith [hFV])
  linarith [key]

end G
end PadicSections

end
