import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.ArtinianAlgebras
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Form
open MvPolynomial Function
variable {κ ι : Type} [Field κ] {S R : ArtinLocalAlgebra κ}

def IsSquareZeroFamily (M : ι → Prop) (S : ArtinLocalAlgebra κ) (v : ι → S) : Prop := (∀ i, v i ^ 2 = 0) ∧ ∀ i, M i → ∀ j, M j → v i * v j = 0
theorem IsSquareZeroFamily.map {M} {v : ι → S} (h : IsSquareZeroFamily M S v) (f : S →ₐ[κ] R) : IsSquareZeroFamily M R (f ∘ v) :=
  ⟨fun i => by simpa using congr(f $(h.1 i)), fun i a j b => by simpa using congr(f $(h.2 i a j b))⟩
variable (κ) in
theorem IsSquareZeroFamily.rep [Finite ι] (M : ι → Prop) : ∃ (U : ArtinLocalAlgebra κ) (u : _), Generic (IsSquareZeroFamily M) U u ∧ IsSquareZeroFamily M U u := by
  obtain ⟨U, u, g⟩ := exists_generic (IsSquareZeroFamily M) 2 (fun _ _ h => h.1) (base κ) 0 (by simp [IsSquareZeroFamily])
  exact ⟨U, u, g, fun i => g.sep _ fun S f h => by simpa using h.1 i, fun i a j b => g.sep _ fun S f h => by simpa using h.2 i a j b⟩

abbrev Nine : ∀ S : ArtinLocalAlgebra κ, (Fin 9 → S) → Prop := IsSquareZeroFamily fun i => i = 6 ∨ i = 7 ∨ i = 8
theorem nine {r s t a b c y u v w : S} (hr : r ^ 2 = 0) (hs : s ^ 2 = 0) (ht : t ^ 2 = 0) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) (hc : c ^ 2 = 0)
    (hy : y ^ 2 = 0) (hu : y ∣ u) (hv : y ∣ v) (hw : y ∣ w) : Nine S ![r, s, t, a, b, c, u, v, w] := by
  have : ∀ i, i = 6 ∨ i = 7 ∨ i = 8 → y ∣ ![r, s, t, a, b, c, u, v, w] i := by rintro _ (rfl | rfl | rfl) <;> assumption
  have q {u} (h : y ∣ u) : u ^ 2 = 0 := zero_dvd_iff.1 (hy ▸ pow_dvd_pow_of_dvd h 2)
  refine ⟨by simp [Fin.forall_fin_succ, hr, hs, ht, ha, hb, hc, q hu, q hv, q hw], fun i a j b => zero_dvd_iff.1 ?_⟩
  rw [← hy, sq]; exact mul_dvd_mul (this i a) (this j b)

local macro "entries" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, true_and, and_true, implies_true]
   and_intros <;> ring_nf <;> simp only [*, mul_zero, zero_mul, neg_zero]))

theorem commutator (Φ : ∀ S : ArtinLocalAlgebra κ, (Fin 9 → S) → S) (nat : ∀ (S R : ArtinLocalAlgebra κ) (f : S →ₐ[κ] R) v, Nine S v → Φ R (f ∘ v) = f (Φ S v))
    (good : ∀ S v, Nine S v → v 6 = 0 → v 0 = 0 ∨ v 1 = 0 → Φ S v = 0)
    (f0 : ∀ (S : ArtinLocalAlgebra κ) (r s t a b y : S), a ^ 2 = 0 → Nine S ![r, s, t, 0, b, 0, 0, y, 0] →
      Φ S ![r, s, t, a, b, s * a * b, 0, y, -(a * r * y)] = Φ S ![r, s, t, 0, b, 0, 0, y, 0])
    (f1 : ∀ (S : ArtinLocalAlgebra κ) (r s t a b y : S), b ^ 2 = 0 → Nine S ![r, s, t, a, 0, 0, 0, y, 0] →
      Φ S ![r, s, t, a, b, 0, b * t * y, y, 0] = Φ S ![r, s, t, a, 0, 0, 0, y, 0])
    {r s a y : S} (hr : r ^ 2 = 0) (hs : s ^ 2 = 0) (ha : a ^ 2 = 0) (hy : y ^ 2 = 0) :
    Φ S ![r, s, 0, a, 0, 0, y, 0, 0] = Φ S ![r, s, 0, 0, 0, 0, y, 0, 0] := by
  have z {S : ArtinLocalAlgebra κ} : (0 : S) ^ 2 = 0 := by simp
  have cong (i : Fin 9) (hi : i = 0 ∨ i = 1) (S : ArtinLocalAlgebra κ) (c : S) {v w} (hv : Nine S v) (hw : Nine S w) (v6 : v 6 = 0) (w6 : w 6 = 0)
      (vi : v i = c) (wi : w i = c) (e : ∀ j, c * v j = c * w j) : Φ S v = Φ S w := by
    obtain ⟨p, q, H⟩ := exists_poly (IsSquareZeroFamily.rep κ _) Φ nat (X i) (X 6) fun S R f v h a b =>
      good _ _ (h.map f) (by simpa using b) (by rw [aeval_X] at a; rcases hi with rfl | rfl; exacts [.inl a, .inr a])
    simp only [H _ _ hv, H _ _ hw, aeval_X, v6, w6, vi, wi, zero_mul, mul_aeval p c v w e]
  have A {S : ArtinLocalAlgebra κ} {r s t a b y : S} (hr : r ^ 2 = 0) (hs : s ^ 2 = 0) (ht : t ^ 2 = 0) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) (hy : y ^ 2 = 0) :
      Φ S ![r, s, t, a, b, 0, 0, y, 0] = Φ S ![r, s, t, 0, b, 0, 0, y, 0] := by
    have hc : (s * a * b) ^ 2 = 0 := by simp [mul_pow, hs]
    have d := dvd_zero y
    rw [← f0 S r s t a b y ha (nine hr hs ht z hb z hy d dvd_rfl d)]
    have mid := nine hr hs ht ha hb hc hy d dvd_rfl d
    refine (cong 1 (.inr rfl) S s (nine hr hs ht ha hb z hy d dvd_rfl d) mid rfl rfl rfl rfl ?_).trans
      (cong 0 (.inl rfl) S r mid (nine hr hs ht ha hb hc hy d dvd_rfl (by simp)) rfl rfl rfl rfl ?_) <;> entries
  obtain ⟨q, _, H⟩ := exists_poly (C := Nine) (IsSquareZeroFamily.rep κ _) (fun S v => Φ S v - Φ S (update v 6 0))
    (fun S R f v h => by
      rw [map_sub, ← nat _ _ f v h, ← nat, comp_update, map_zero]
      refine ⟨fun i => ?_, fun i a j b => ?_⟩ <;> simp only [update_apply]
      · simp [h.1]
      · simp [h.2 i a j b]) (X 6) 0
    (fun S R f v _ e _ => by rw [aeval_X] at e; rw [update_eq_self_iff.2 e.symm, sub_self])
  have B {S : ArtinLocalAlgebra κ} {r s t a b c u v w : S} (h : Nine S ![r, s, t, a, b, c, u, v, w]) :
      u * aeval ![r, s, t, a, b, c, u, v, w] q = Φ S ![r, s, t, a, b, c, u, v, w] - Φ S ![r, s, t, a, b, c, 0, v, w] := by
    have := H S _ h
    rw [show update ![r, s, t, a, b, c, u, v, w] 6 0 = ![r, s, t, a, b, c, 0, v, w] by ext i; fin_cases i <;> rfl] at this
    simp [this]
  have key {S : ArtinLocalAlgebra κ} {r s t a b y : S} (hr : r ^ 2 = 0) (hs : s ^ 2 = 0) (ht : t ^ 2 = 0) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) (hy : y ^ 2 = 0) :
      b * t * Φ S ![r, s, 0, a, 0, 0, y, 0, 0] =
        b * t * Φ S ![r, s, 0, 0, 0, 0, 0, 0, 0] + Φ S ![r, s, t, 0, 0, 0, 0, y, 0] - Φ S ![r, s, t, 0, b, 0, 0, y, 0] := by
    have d := dvd_zero y
    have e := mul_aeval q (b * t * y) ![r, s, 0, a, 0, 0, y, 0, 0] ![r, s, t, a, b, 0, b * t * y, y, 0] (by entries)
    rw [B (nine hr hs ht ha hb z hy (dvd_mul_left _ _) dvd_rfl d), f1 _ _ _ _ _ _ _ hb (nine hr hs ht ha z z hy d dvd_rfl d), mul_assoc,
      B (nine hr hs z ha z z hy dvd_rfl d d), A hr hs z ha z z, A hr hs ht ha z hy, A hr hs ht ha hb hy] at e
    linear_combination e
  refine cancel₂ 1 fun R j b t hb ht => ?_
  have d := dvd_zero y
  have J {a : S} (h : a ^ 2 = 0) : j a ^ 2 = 0 := by rw [← map_pow, h, map_zero]
  rw [← nat _ _ j _ (nine hr hs z ha z z hy dvd_rfl d d), ← nat _ _ j _ (nine hr hs z z z z hy dvd_rfl d d)]
  simp only [comp_vec, comp_nil, map_zero, pow_one]
  rw [key (J hr) (J hs) ht (J ha) hb (J hy), key (J hr) (J hs) ht z hb (J hy)]

theorem of_product (D : ∀ S : ArtinLocalAlgebra κ, S → S → S → S)
    (nat : ∀ (S R : ArtinLocalAlgebra κ) (f : S →ₐ[κ] R) (t ζ y : S), t ^ 2 = 0 → ζ ^ 2 = 0 → y ^ 2 = 0 → D R (f t) (f ζ) (f y) = f (D S t ζ y))
    (van : ∀ (S : ArtinLocalAlgebra κ) (a b ζ y : S), a ^ 2 = 0 → b ^ 2 = 0 → ζ ^ 2 = 0 → y ^ 2 = 0 → D S (a * b) ζ y = 0)
    {t ζ y : S} (ht : t ^ 2 = 0) (hζ : ζ ^ 2 = 0) (hy : y ^ 2 = 0) : D S t ζ y = 0 := by
  obtain ⟨p, _, H⟩ := exists_poly (IsSquareZeroFamily.rep κ fun _ : Fin 3 => False) (fun S v => D S (v 0) (v 1) (v 2))
    (fun S R f v h => nat S R f _ _ _ (h.1 _) (h.1 _) (h.1 _)) (X 0) 0 fun S R f v h e _ => by
      rw [aeval_X] at e
      simpa only [e, mul_zero] using van R 0 0 _ _ (by simp) (by simp) ((h.map f).1 1) ((h.map f).1 2)
  have B {S : ArtinLocalAlgebra κ} {t ζ y : S} (ht : t ^ 2 = 0) (hζ : ζ ^ 2 = 0) (hy : y ^ 2 = 0) : D S t ζ y = t * aeval ![0, ζ, y] p := by
    rw [mul_aeval p t _ ![t, ζ, y] (by entries)]
    simpa using H S ![t, ζ, y] (by simp [IsSquareZeroFamily, Fin.forall_fin_succ, ht, hζ, hy])
  rw [B ht hζ hy]
  refine mul_eq_zero_of_right _ (cancel₂ 1 fun R j a b (ha : a ^ 2 = 0) hb => ?_)
  have J {a : S} (h : a ^ 2 = 0) : j a ^ 2 = 0 := by rw [← map_pow, h, map_zero]
  simp only [hom_aeval, comp_vec, comp_nil, map_zero, pow_one, mul_zero]
  rw [← B (by simp [mul_pow, ha]) (J hζ) (J hy), van _ _ _ _ _ ha hb (J hζ) (J hy)]

end ArtinAllFields.EF.LocalAtP.Form
