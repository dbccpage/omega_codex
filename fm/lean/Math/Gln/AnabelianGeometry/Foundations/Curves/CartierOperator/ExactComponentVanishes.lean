import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Lemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem regular_exact_component_eq_zero {p l a : ℕ} [CharP k p] (c : KummerCyclicCover (k := k) (F := E₁) l E)
    (θ : KaehlerDifferential k F) {f : F} {A B D Z : HDiv k F}
    (hcop : Nat.Coprime p (l ^ a)) (hl : l.Prime) (ha : 1 ≤ a)
    (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (hy0 : c.y ≠ 0)
    (hn : ((l ^ a : ℕ) : F) ≠ 0) (hf0 : f ≠ 0)
    (hdec : ∀ w : E, ∃ u : ℕ → F,
      w = ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j)
    (hind : ∀ u : ℕ → F,
      ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j = 0 →
        ∀ j < l ^ a, u j = 0)
    (hline : ∀ η : KaehlerDifferential k F, ∃ g : F, η = g • θ)
    (hP : pull E (pull E₁ θ) ≠ 0)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E) (hCE : IsCartier p CE)
    (hKer : ∀ ω, CE ω = 0 ↔ ∃ w : E, ω = dd (k := k) w)
    (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hDv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    (hDf : IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D)) (hAB : IsReducedPair A B)
    (hRegOut : ∀ j < l ^ a, ∀ g : F, g ≠ 0 → c.y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E →
      ∀ V : HPlace k F, 0 ≤ ((l ^ a : ℕ) : ℤ) * (PadicSections.V.PlaceOrder₂ V g + Z V) +
        (j : ℤ) * (A - B + ((l ^ a : ℕ) : ℤ) • D) V + (((l ^ a : ℕ) : ℤ) - 1))
    (hForm : ∀ g : F, g ≠ 0 → ∀ G : HDiv k F,
      (FormIn G (g • θ) ↔ ∀ V : HPlace k F, -G V ≤ PadicSections.V.PlaceOrder₂ V g + Z V))
    (hGood : NoExactFormTriple p l (l ^ a) A B D)
    (j : ℕ) (hj : j < l ^ a) (hlj : ¬ l ∣ j) (Gj uj : F)
    (hG : Gj • θ = dd (k := k) uj + (uj * (j : F) / (((l ^ a : ℕ) : F) * f)) • dd (k := k) f)
    (hreg : c.y ^ j • pull E (pull E₁ (Gj • θ)) ∈ holo k E) : Gj = 0 := by
  by_contra hG0
  have hn0 : 0 < l ^ a := pos_of_ne_zero (by rintro h; rw [h] at hj; omega)
  obtain ⟨s, hs, hsj⟩ := exists_mul_mod_eq_of_coprime₂ hn0 hcop hj
  have hps : p * s = j + l ^ a * (p * s / l ^ a) := by
    rw [← hsj]; exact (Nat.mod_add_div _ _).symm
  have hfR : f ^ (p * s / l ^ a) ≠ 0 := pow_ne_zero _ hf0
  have hex : c.y ^ j • pull E (pull E₁ (Gj • θ)) =
      dd (k := k) (algebraMap E₁ E (algebraMap F E₁ uj) * c.y ^ j) := by
    rw [towerComponent_differential c hf ha hy0 hn, hG]
  have hC0 : CE (c.y ^ j • pull E (pull E₁ (Gj • θ))) = 0 := by rw [hex]; exact hCE.exact _
  have hrew : c.y ^ j • pull E (pull E₁ (Gj • θ)) =
      (c.y ^ s) ^ p • pull E (pull E₁ (((f ^ (p * s / l ^ a))⁻¹ * Gj) • θ)) := by
    rw [pull_pull_smul, pull_pull_smul, smul_smul, smul_smul]
    congr 1
    have hy : (c.y ^ s) ^ p = c.y ^ j * (algebraMap E₁ E (algebraMap F E₁ f)) ^ (p * s / l ^ a) := by
      rw [← pow_mul, mul_comm s p]
      conv_lhs => rw [hps]
      rw [pow_add, pow_mul, kummerTower_root_pow c hf ha]
    have hfE : algebraMap E₁ E (algebraMap F E₁ f) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hf0)
    rw [hy, map_mul, map_mul, map_inv₀, map_inv₀, map_pow, map_pow]
    field_simp
  rw [hrew, hCE.semi] at hC0
  have hC1 := (smul_eq_zero.1 hC0).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨w, hw⟩ := (hKer _).1 hC1
  obtain ⟨g, hg⟩ := exact_of_pull_pull_exact c θ hf ha hy0 hn hn0 hdec hind hline hP _ w hw
  have hcF : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hH0 : f ^ p * ((f ^ (p * s / l ^ a))⁻¹ * Gj) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hf0) (mul_ne_zero (inv_ne_zero hfR) hG0)
  have hdd : dd (k := k) (f ^ p * g) = (f ^ p * ((f ^ (p * s / l ^ a))⁻¹ * Gj)) • θ := by
    rw [differential_pow_char_mul p, ← hg, smul_smul]
  have hθ : θ ≠ 0 := by rintro rfl; exact hP (by simp)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hsj; exact absurd (hsj ▸ dvd_zero l) hlj
    · exact h
  have hln : l ∣ l ^ a := dvd_pow_self l (by omega)
  have hls : ¬ l ∣ s := by
    intro h
    apply hlj
    have h1 : l ∣ p * s := dvd_mul_of_dvd_right h p
    rw [hps] at h1
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hln _)).1 (by rwa [add_comm] at h1)
  refine hGood (l ^ a - s) (by omega) (by omega) ?_ ⟨f ^ p * g, ?_, ?_⟩
  · intro h
    apply hls
    have := Nat.dvd_sub hln h
    rwa [Nat.sub_sub_self hs.le] at this
  · rw [hdd]; exact smul_ne_zero hH0 hθ
  · rw [hdd]
    refine (hForm _ hH0 _).2 (fun V => ?_)
    have hr := hRegOut j hj Gj hG0 hreg V
    have hoH : PadicSections.V.PlaceOrder₂ V (f ^ p * ((f ^ (p * s / l ^ a))⁻¹ * Gj)) =
        (p : ℤ) * PadicSections.V.PlaceOrder₂ V f - ((p * s / l ^ a : ℕ) : ℤ) * PadicSections.V.PlaceOrder₂ V f +
          PadicSections.V.PlaceOrder₂ V Gj := by
      rw [PadicSections.V.placeOrder_mul₂ hU hDv (pow_ne_zero _ hf0) (mul_ne_zero (inv_ne_zero hfR) hG0),
        PadicSections.V.placeOrder_mul₂ hU hDv (inv_ne_zero hfR) hG0, ord_inv_eq_neg_of_ne_zero hU hDv hfR,
        PadicSections.V.placeOrder_pow hU hDv hf0, PadicSections.V.placeOrder_pow hU hDv hf0]
      ring
    have hof := PadicSections.V.placeOrder_eq_of_isDivOf hU hDf V
    have hA0 : 0 ≤ A V := hAB.1 V
    have hB0 : 0 ≤ B V := hAB.2.1 V
    have hAB1 : A V + B V ≤ 1 := by simpa using hAB.2.2.1 V
    have he1 : (p * (l ^ a - s) / l ^ a) * l ^ a ≤ p * (l ^ a - s) := Nat.div_mul_le_self _ _
    have he2 : p * (l ^ a - s) < (p * (l ^ a - s) / l ^ a) * l ^ a + l ^ a :=
      Nat.lt_div_mul_add hn0
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact hlj (dvd_zero l))
    have hsub : ((l ^ a - s : ℕ) : ℤ) = ((l ^ a : ℕ) : ℤ) - (s : ℤ) := by
      rw [Nat.cast_sub hs.le]
    have hpsZ : (p : ℤ) * s = ((l ^ a : ℕ) : ℤ) * ((p * s / l ^ a : ℕ) : ℤ) + j := by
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
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_neg] at hr hof ⊢
    have key := cartierIndex_bound_of_regular (by exact_mod_cast hn0) hpsZ (by exact_mod_cast hj0)
      (by exact_mod_cast hj) he1Z he2Z hA0 hB0 hAB1 (X := PadicSections.V.PlaceOrder₂ V Gj + Z V) (d := D V)
      (by linarith [hr])
    rw [hoH, hof]
    push_cast [hsub] at key ⊢
    linarith [key]
  
end G
end PadicSections

end
