import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.RamificationIndexBound
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.UnramifiedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.ComponentOrderLemmas

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem kummerTower_ramification [FiniteDimensional F E₁] [FiniteDimensional E₁ E]
    (hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t) (hDF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hU1 : ∀ V : HPlace k E₁, ∃ t, IsUnif V t) (hD1 : ∀ f : E₁, f ≠ 0 → ∃ D : HDiv k E₁, IsDivOf k E₁ f D)
    (hUE : ∀ V : HPlace k E, ∃ t, IsUnif V t) (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (hdeg1 : ∀ W : HPlace k E₁, W.deg = 1) (hdegE : ∀ W : HPlace k E, W.deg = 1)
    {l a : ℕ} (hl : l.Prime) (ha : 1 ≤ a) (hlk : (l : k) ≠ 0)
    (c : KummerCyclicCover (k := k) (F := E₁) l E) (hadj : Algebra.adjoin F {c.f} = ⊤)
    {f : F} (hcf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f)
    (hfin : Module.finrank F E₁ = l ^ (a - 1))
    {A B D : HDiv k F} (hW : IsReducedPair A B) (hAB : IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D))
    (V : HPlace k F) :
    ∃ W : HPlace k E, ∃ e : ℕ, 0 < e ∧ ((e : ℕ) : k) ≠ 0 ∧
      ∀ x : F, x ≠ 0 → PlaceOrder₂ W (algebraMap E₁ E (algebraMap F E₁ x)) = e * PlaceOrder₂ V x := by
  have hy0 : c.y ≠ 0 := BOrdRegOutF_y hl c.gen c.deg
  have hc0 : c.f ≠ 0 := by
    intro h
    apply pow_ne_zero l hy0
    rw [c.pow, h, map_zero]
  have hf0 : f ≠ 0 := by
    intro h
    apply pow_ne_zero (l ^ (a - 1)) hc0
    rw [hcf, h, map_zero]
  obtain ⟨W1, hW1⟩ := exists_placeRestriction_eq (F' := E₁) V
  obtain ⟨W, hWW⟩ := exists_placeRestriction_eq (F' := E) W1
  obtain ⟨e1, he1, hram1⟩ := exists_placeOrder_algebraMap_eq_mul hUF hDF hU1 hD1 W1
  rw [hW1] at hram1
  obtain ⟨e2, he2, hram2⟩ := exists_placeOrder_algebraMap_eq_mul hU1 hD1 hUE hDE W
  rw [hWW] at hram2
  have hV1 : V.1 = W1.1.comap (algebraMap F E₁) := by rw [← hW1]; rfl
  have hVW : W1.1 = W.1.comap (algebraMap E₁ E) := by rw [← hWW]; rfl
  have hramT : ∀ x : F, x ≠ 0 →
      PlaceOrder₂ W (algebraMap E₁ E (algebraMap F E₁ x)) = (e2 * e1) * PlaceOrder₂ V x := by
    intro x hx
    rw [hram2 _ ((map_ne_zero _).2 hx), hram1 x hx, mul_assoc]
  have hd : PlaceOrder₂ V f = A V - B V + ((l ^ a : ℕ) : ℤ) * D V := by
    rw [placeOrder_eq_of_isDivOf hUF hAB V]
    simp [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply]
  obtain ⟨hA0, hB0, hAB1, -⟩ := hW
  have hAV : 0 ≤ A V := hA0 V
  have hBV : 0 ≤ B V := hB0 V
  have hABV : A V + B V ≤ 1 := by simpa using hAB1 V
  have hlpos : 0 < l := hl.pos
  have hla : l ^ a = l ^ (a - 1) * l := by
    rw [← pow_succ]; congr 1; omega
  by_cases hz : A V - B V = 0
  ·
    have hdv1 : ((l ^ (a - 1) : ℕ) : ℤ) ∣ PlaceOrder₂ V f := by
      rw [hd, hz, zero_add, hla]
      exact ⟨l * D V, by push_cast; ring⟩
    have he1' : e1 = 1 := BOrdRegOutE_one hUF hDF hU1 hD1 W1 (hdeg1 W1) V hV1 he1 hram1
      (pow_pos hlpos _) (by push_cast; exact pow_ne_zero _ hlk) hcf hf0 hadj hdv1
    have hoc : ((l ^ (a - 1) : ℕ) : ℤ) * PlaceOrder₂ W1 c.f = ((l ^ (a - 1) : ℕ) : ℤ) * (l * D V) := by
      rw [← placeOrder_pow hU1 hD1 hc0, hcf, hram1 _ hf0, he1', one_mul, hd, hz, zero_add, hla]
      push_cast; ring
    have hoc' : PlaceOrder₂ W1 c.f = l * D V :=
      mul_left_cancel₀ (by positivity) hoc
    have he2' : e2 = 1 := BOrdRegOutE_one hU1 hD1 hUE hDE W (hdegE W) W1 hVW he2 hram2
      hlpos hlk c.pow hc0 c.gen ⟨D V, hoc'⟩
    refine ⟨W, 1, one_pos, by simp, fun x hx => ?_⟩
    rw [hramT x hx, he1', he2']
    simp
  ·
    have hpm : A V - B V = 1 ∨ A V - B V = -1 := by omega
    have hoy : ((l ^ a : ℕ) : ℤ) * PlaceOrder₂ W c.y = (e2 * e1) * PlaceOrder₂ V f := by
      rw [← placeOrder_pow hUE hDE hy0, ← hramT f hf0, ← hcf, map_pow, ← c.pow, ← pow_mul, mul_comm l,
        ← hla]
    have hdvd : ((l ^ a : ℕ) : ℤ) ∣ (e2 * e1) * (A V - B V) := by
      have h1 : ((l ^ a : ℕ) : ℤ) ∣ (e2 * e1) * PlaceOrder₂ V f := ⟨_, hoy.symm⟩
      have h2 : ((l ^ a : ℕ) : ℤ) ∣ (e2 * e1) * (((l ^ a : ℕ) : ℤ) * D V) :=
        (dvd_mul_right ((l ^ a : ℕ) : ℤ) (D V)).mul_left (e2 * e1)
      have := dvd_sub h1 h2
      rw [hd] at this
      simpa [mul_add] using this
    have hdvd' : ((l ^ a : ℕ) : ℤ) ∣ e2 * e1 := by
      rcases hpm with h | h <;> rw [h] at hdvd
      · simpa using hdvd
      · simpa using hdvd
    have hle1 := BOrdRegOutD_le hU1 hD1 W1 V he1 hram1 (hU1 W1).choose_spec
    have hle2 := BOrdRegOutD_le hUE hDE W W1 he2 hram2 (hUE W).choose_spec
    rw [hfin] at hle1
    rw [c.deg] at hle2
    have hge := Int.le_of_dvd (mul_pos he2 he1) hdvd'
    have hup : e2 * e1 ≤ ((l ^ a : ℕ) : ℤ) := by
      rw [hla]; push_cast
      calc e2 * e1 ≤ (l : ℤ) * ((l ^ (a - 1) : ℕ) : ℤ) :=
            mul_le_mul hle2 hle1 he1.le (by positivity)
        _ = _ := by push_cast; ring
    have heq : e2 * e1 = ((l ^ a : ℕ) : ℤ) := le_antisymm hup hge
    refine ⟨W, l ^ a, pow_pos hlpos _, by push_cast; exact pow_ne_zero _ hlk, fun x hx => ?_⟩
    rw [hramT x hx, heq]

end
end G
end PadicSections
