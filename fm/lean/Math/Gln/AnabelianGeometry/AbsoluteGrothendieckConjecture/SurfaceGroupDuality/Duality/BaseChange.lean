import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section
variable {g n : ℕ}

theorem as_single_map {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R') (s : Gen g n) :
    θ ∘ (Pi.single s 1 : Gen g n → R) = Pi.single s 1 := by
  funext t
  simp only [Function.comp_apply, Pi.single_apply]
  split_ifs <;> simp

theorem as_inv_map {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R') (x : Rˣ) (y : R'ˣ)
    (h : θ x = y) : θ ((x⁻¹ : Rˣ) : R) = ((y⁻¹ : R'ˣ) : R') := by
  have e : y = Units.map (θ : R →* R') x := Units.ext (by simpa using h.symm)
  subst e
  simp

theorem jd_eq_ringHom_comp {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R') (u : Gen g n → Rˣ)
    (u' : Gen g n → R'ˣ) (h : ∀ s : Gen g n, θ (u s) = u' s) : jd u' = θ ∘ jd u := by
  funext s
  rcases s with i | i | c
  · simp [jd]
  · simp [jd]
  · simp only [jd, Sum.elim_inr, Function.comp_apply, map_sub, map_one, as_inv_map θ _ _ (h _)]

theorem rho_cupProductMatrix_form_baseChange (hM : Map_Cut) (hD : Det_Cut) {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R')
    (u : Gen g n → Rˣ) (u' : Gen g n → R'ˣ) (hu : surfaceRelator₄ u = 1) (h : ∀ s : Gen g n, θ (u s) = u' s) :
    rho u' = θ ∘ rho u ∧ CupProductMatrix u' = (CupProductMatrix u).map θ ∧ ChainToCochainMatrix u' = (ChainToCochainMatrix u).map θ := by
  have hG : CupProductMatrix u' = (CupProductMatrix u).map θ := by
    funext s t
    have e := (hM R R' θ g n u u' h (Pi.single s 1) (UnderlyingCochain u (Pi.single t 1))).2
    have e2 : θ ∘ UnderlyingCochain u (Pi.single t 1) = UnderlyingCochain u' (Pi.single t 1) := by
      funext j
      simp only [UnderlyingCochain, Function.comp_apply, map_mul, jd_eq_ringHom_comp θ u u' h, ← as_single_map θ t]
    rw [e2, as_single_map] at e
    simp only [CupProductMatrix, cup, Matrix.map_apply, map_sub, map_sum, map_mul, e]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← as_single_map θ t, ← as_single_map θ s]
    rfl
  refine ⟨?_, hG, ?_⟩
  · funext s
    have e := (hM R R' θ g n u u' h (Pi.single s 1) 0).1
    rw [as_single_map, show θ ∘ (0 : Gen g n → R) = 0 from by funext j; simp] at e
    exact e
  · have hi : (CupProductMatrix u')⁻¹ = (CupProductMatrix u)⁻¹.map θ := by
      apply inv_eq_left_inv
      rw [hG, ← Matrix.map_mul, nonsing_inv_mul _ (hD R g n u hu), Matrix.map_one _ (map_zero θ) (map_one θ)]
    rw [ChainToCochainMatrix, ChainToCochainMatrix, hi, Matrix.map_mul, diagonal_map (map_zero θ), jd_eq_ringHom_comp θ u u' h]
    rfl

theorem bilinearForm_ringHom_comp (hM : Map_Cut) (hD : Det_Cut) {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R')
    (u : Gen g n → Rˣ) (u' : Gen g n → R'ˣ) (hu : surfaceRelator₄ u = 1) (h : ∀ s : Gen g n, θ (u s) = u' s)
    (v w : Gen g n → R) : bf u' (θ ∘ v) (θ ∘ w) = θ (bf u v w) := by
  rw [bf, bf, (rho_cupProductMatrix_form_baseChange hM hD θ u u' hu h).2.2, RingHom.map_dotProduct]
  congr 1
  funext s
  exact (RingHom.map_mulVec θ _ _ s).symm

theorem as_bd_map {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R')
    (u : Gen g n → Rˣ) (u' : Gen g n → R'ˣ) (h : ∀ s : Gen g n, θ (u s) = u' s) (v : Gen g n → R) :
    bd u' ⬝ᵥ (θ ∘ v) = θ (bd u ⬝ᵥ v) := by
  rw [RingHom.map_dotProduct]
  congr 1
  funext s
  simp [bd, h]

theorem as_base (hA : Alg_Cut) (hM : Map_Cut) (hD : Det_Cut) : BaseStatement := by
  refine ⟨fun R R' _ _ θ g n u u' hu h => rho_cupProductMatrix_form_baseChange hM hD θ u u' hu h, ?_⟩
  intro R _ ι g n u hu hι h v w hv
  have e := as_skew hA hD u hu v (ι ∘ w)
  have e2 := bilinearForm_ringHom_comp hM hD ι u u⁻¹ hu h w (ι ∘ v)
  rw [show ι ∘ (ι ∘ v) = v from funext fun s => hι _] at e2
  rw [hv, zero_mul, neg_zero, e2] at e
  exact eq_neg_of_add_eq_zero_left e
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
