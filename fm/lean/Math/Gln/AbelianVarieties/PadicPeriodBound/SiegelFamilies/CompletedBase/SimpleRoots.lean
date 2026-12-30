import Mathlib

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
variable {P R S : Type} [CommRing P] [CommRing R] [CommRing S]

structure Et (i : R →+* S) : Prop where
  lft : ∀ (Λ : Type) [CommRing Λ] (I : Ideal Λ) [HenselianRing Λ I] (f : S →+* Λ ⧸ I) (g : R →+* Λ),
    f.comp i = (Ideal.Quotient.mk I).comp g → ∃ F : S →+* Λ, F.comp i = g ∧ (Ideal.Quotient.mk I).comp F = f
  unr : ∀ (B : Type) [CommRing B] (I : Ideal B) (g g' : S →+* B), (∀ x ∈ I, ∀ y, (1 + x) * y = 0 → y = 0) →
    g.comp i = g'.comp i → (∀ x, g x - g' x ∈ I) → g = g'
  noe : IsNoetherianRing R → IsNoetherianRing S

theorem Et.comp {k : P →+* R} {i : R →+* S} (a : Et k) (b : Et i) : Et (i.comp k) where
  lft Λ _ I _ f g h := by
    obtain ⟨G, h1, h2⟩ := a.lft Λ I (f.comp i) g h
    obtain ⟨F, h3, h4⟩ := b.lft Λ I f G h2.symm
    exact ⟨F, by rw [← RingHom.comp_assoc, h3, h1], h4⟩
  unr B _ I g g' h e c := b.unr B I g g' h (a.unr B I _ _ h e fun _ => c _) c
  noe h := b.noe (a.noe h)

def ctr {n : ℕ} (y₀ : Fin n → S) : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) S :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => MvPolynomial.X i - MvPolynomial.C (y₀ i)
theorem centering_X {n : ℕ} (y₀ : Fin n → S) (i) : ctr y₀ (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (y₀ i) := by
  simp [ctr]
theorem int_ext {n : ℕ} {f g : MvPolynomial (Fin n) ℤ →+* S} (h : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) h

theorem Et.mv (a : Et (Int.castRingHom S)) {n : ℕ} (y₀ : Fin n → S) : Et (ctr y₀) where
  lft Λ _ I _ f g h := by
    obtain ⟨G, -, h2⟩ := a.lft Λ I (f.comp MvPolynomial.C) (Int.castRingHom _) (RingHom.ext_int _ _)
    refine ⟨MvPolynomial.eval₂Hom G fun i => g (MvPolynomial.X i) + G (y₀ i), int_ext fun i => by simp [centering_X],
      MvPolynomial.ringHom_ext (fun r => by simpa using RingHom.congr_fun h2 r) fun i => ?_⟩
    have e1 := RingHom.congr_fun h (MvPolynomial.X i)
    have e2 := RingHom.congr_fun h2 (y₀ i)
    simp only [RingHom.comp_apply, centering_X, map_sub] at e1 e2
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_add, ← e1, e2, sub_add_cancel]
  unr B _ I g g' h e c := by
    have e0 := a.unr B I (g.comp MvPolynomial.C) (g'.comp MvPolynomial.C) h (RingHom.ext_int _ _) fun _ => c _
    refine MvPolynomial.ringHom_ext' e0 fun i => ?_
    have e1 := RingHom.congr_fun e (MvPolynomial.X i)
    have e2 := RingHom.congr_fun e0 (y₀ i)
    simp only [RingHom.comp_apply, centering_X, map_sub] at e1 e2
    rwa [e2, sub_left_inj] at e1
  noe _ := by
    haveI := a.noe inferInstance
    infer_instance

theorem loc_hom' {G : Type} [CommRing G] (ψ : P →+* S) (φ : P →+* G) (d : P) (hd : IsUnit (φ d))
    (h : ∀ B, ψ B = 0 → φ B = 0) (hS : ∀ f, ∃ (m : ℕ) (B : P), ψ d ^ m * f = ψ B) : ∃ χ : S →+* G, χ.comp ψ = φ := by
  choose m B e using hS
  obtain ⟨v, hv⟩ := hd.exists_right_inv
  have hp : ∀ k : ℕ, φ d ^ k * v ^ k = 1 := fun k => by rw [← mul_pow, hv, one_pow]
  have key : ∀ f (k : ℕ) D, ψ d ^ k * f = ψ D → φ (B f) * v ^ m f = φ D * v ^ k := fun f k D hD => by
    have := h (B f * d ^ k - D * d ^ m f) (by
      simp only [map_sub, map_mul, map_pow, ← hD, ← e]; ring)
    simp only [map_sub, map_mul, map_pow] at this
    linear_combination (v ^ k * v ^ m f) * this - φ (B f) * v ^ m f * hp k + φ D * v ^ k * hp (m f)
  refine ⟨⟨⟨⟨fun f => φ (B f) * v ^ m f, ?_⟩, fun f g => ?_⟩, ?_, fun f g => ?_⟩, RingHom.ext fun D => ?_⟩
  · simpa using key 1 0 1 (by simp)
  · refine (key _ (m f + m g) (B f * B g) (by rw [map_mul, ← e, ← e]; ring)).trans ?_
    rw [map_mul]; ring
  · exact (key 0 0 0 (by simp)).trans (by simp)
  · refine (key _ (m f + m g) (B f * d ^ m g + d ^ m f * B g) (by
      simp only [map_add, map_mul, map_pow, ← e]; ring)).trans ?_
    simp only [map_add, map_mul, map_pow, pow_add]
    linear_combination φ (B f) * v ^ m f * hp (m g) + φ (B g) * v ^ m g * hp (m f)
  · exact (key _ 0 D (by simp)).trans (by simp)

theorem et_of {i : R →+* S} {a : S} {A u w : R[X]} {d : R} (m : A.Monic) (ker : ∀ B, B.eval₂ i a = 0 ↔ A ∣ B)
    (bz : u * A + w * derivative A = C d) (un : IsUnit (i d)) (gen : ∀ x, ∃ (k : ℕ) (B : R[X]), i d ^ k * x = B.eval₂ i a) :
    Et i := by
  have r := (ker A).2 dvd_rfl
  have u' : IsUnit ((derivative A).eval₂ i a) := by
    have := congrArg (eval₂ i a) bz
    rw [eval₂_add, eval₂_mul, eval₂_mul, r, mul_zero, zero_add, eval₂_C] at this
    exact isUnit_of_mul_isUnit_right (this ▸ un)
  have ex : ∀ (B : Type) [CommRing B] (g g' : S →+* B), g.comp i = g'.comp i → g a = g' a → g = g' := fun B _ g g' e c =>
    RingHom.ext fun x => by
      obtain ⟨k, D, h⟩ := gen x
      refine ((un.map g).pow k).mul_left_cancel ?_
      rw [← map_pow, ← map_mul, h, hom_eval₂, e, c, ← hom_eval₂, ← h, map_mul, map_pow, map_pow]
      exact congrArg (· ^ k * g' x) (RingHom.congr_fun e d).symm
  refine ⟨fun Λ _ I _ f g h => ?_, fun B _ I g g' h e c => ex B g g' e ?_, fun _ => ?_⟩
  · obtain ⟨a₀, ha⟩ := Ideal.Quotient.mk_surjective (f a)
    have ev : ∀ B : R[X], Ideal.Quotient.mk I ((B.map g).eval a₀) = f (B.eval₂ i a) := fun B => by
      rw [eval_map, hom_eval₂, hom_eval₂, h, ha]
    obtain ⟨α, h1, h2⟩ := HenselianRing.is_henselian (I := I) (A.map g) (m.map g) a₀
      (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [ev, r, map_zero])) (by rw [derivative_map, ev]; exact u'.map f)
    haveI := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
    obtain ⟨F, hF⟩ := loc_hom' (eval₂RingHom i a) (eval₂RingHom g α) (C d) (by
      rw [coe_eval₂RingHom, eval₂_C]
      exact IsUnit.of_map (Ideal.Quotient.mk I) _ ((RingHom.congr_fun h d : f (i d) = Ideal.Quotient.mk I (g d)) ▸ un.map f))
      (fun B hB => by
        obtain ⟨D, rfl⟩ := (ker B).1 hB
        rw [map_mul, coe_eval₂RingHom, ← eval_map, h1.eq_zero, zero_mul]) (by simpa using gen)
    have e1 : F.comp i = g := RingHom.ext fun x => by simpa using RingHom.congr_fun hF (C x)
    have e2 : F a = α := by simpa using RingHom.congr_fun hF X
    refine ⟨F, e1, ex _ _ _ (by rw [RingHom.comp_assoc, e1, h]) ?_⟩
    rw [RingHom.comp_apply, e2, ← ha]
    exact Ideal.Quotient.eq.2 h2
  · obtain ⟨k, hk⟩ := (A.map (g'.comp i)).binomExpansion (g' a) (g a - g' a)
    obtain ⟨v, hv⟩ := (u'.map g').exists_left_inv
    rw [add_sub_cancel, derivative_map, eval_map, eval_map, eval_map, ← hom_eval₂, ← hom_eval₂, ← e, ← hom_eval₂, r,
      map_zero, map_zero] at hk
    refine sub_eq_zero.1 (h (v * k * (g a - g' a)) (I.mul_mem_left _ (c a)) _ ?_)
    linear_combination -v * hk - (g a - g' a) * hv
  · obtain ⟨v, hv⟩ := un.exists_left_inv
    refine isNoetherianRing_of_surjective R[X][X] S (eval₂RingHom (eval₂RingHom i a) v) fun x => ?_
    obtain ⟨k, D, h⟩ := gen x
    refine ⟨X ^ k * C D, ?_⟩
    simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C]
    rw [← h, ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]

theorem Et.der {i : R →+* S} (h : Et i) {B : Type} [CommRing B] (σ : S →+* B) (δ : S →+ B)
    (hm : ∀ x y, δ (x * y) = σ x * δ y + σ y * δ x) (h0 : ∀ r, δ (i r) = 0) (x) : δ x = 0 := by
  let g : S →+* TrivSqZeroExt B B :=
    { toFun := fun x => (σ x, δ x)
      map_one' := TrivSqZeroExt.ext (map_one σ) (by simpa using h0 1)
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul σ x y) ((hm x y).trans (by change _ = σ x * δ y + δ x * σ y; ring))
      map_zero' := TrivSqZeroExt.ext (map_zero σ) (map_zero δ)
      map_add' := fun x y => TrivSqZeroExt.ext (map_add σ x y) (map_add δ x y) }
  have := h.unr _ (RingHom.ker (TrivSqZeroExt.fstHom B B B)) g ((TrivSqZeroExt.inlHom B B).comp σ) (fun x hx y e => by
      have hx : x.fst = 0 := hx
      exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simp [hx])).mul_right_eq_zero.1 e)
    (RingHom.ext fun r => TrivSqZeroExt.ext rfl (h0 r)) fun x => by
      rw [RingHom.mem_ker, map_sub]; exact sub_self (σ x)
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun this x)

end MumfordTateTateForms.LG.LevelRing.K
