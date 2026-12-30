import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.CommutingIdempotents
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Matrix
open Polynomial Filter IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection

theorem comm_aeval_of {n : ℕ} {A : Type} [CommRing A] {F M : Matrix (Fin n) (Fin n) A} (h : Commute F M) (Q : A[X]) :
    Commute F (aeval M Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial k a =>
    rw [aeval_monomial]
    exact (show Commute (algebraMap A _ a) F from Algebra.commutes a F).symm.mul_right (h.pow_right k)

theorem idempotentMatrix_map {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') : (eb n R).map g = eb n R' := by
  unfold eb; rw [Matrix.diagonal_map (map_zero g)]; congr 1; ext i; split_ifs <;> simp

theorem signMatrix_map {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (u : ℤˣ) :
    (sg n R u).map g = sg n R' u := by
  unfold sg; rw [Matrix.diagonal_map (map_zero g)]; congr 1; ext i; split_ifs <;> simp

theorem cong_map {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {J : Ideal R} {J' : Ideal R'}
    (hg : ∀ x ∈ J, g x ∈ J') {X Y : Matrix (Fin n) (Fin n) R} (h : Cong J X Y) : Cong J' (X.map g) (Y.map g) :=
  fun a b => by rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]; exact hg _ (h a b)

def FrobeniusPolynomialProjector : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  InertiaProjectorFormConjugate U V π ρ → RedAt U ρ → ∀ i : U.Δ.d11.gs, ∃ Q : A[X],
    aeval (ρ fun n => (U.Q n).φ i).val Q * aeval (ρ fun n => (U.Q n).φ i).val Q = aeval (ρ fun n => (U.Q n).φ i).val Q ∧
    (ρ fun n => (U.Q n).τ i).val = 1 + (π ((GermOf U V).δ i) - 1) • aeval (ρ fun n => (U.Q n).φ i).val Q ∧
    ∃ E₁ : Matrix (Fin U.B.p) (Fin U.B.p) (OE U.S.E),
      (∀ a b, aeval (ρ fun n => (U.Q n).φ i).val Q a b - algebraMap U.S.E A ⟨(E₁ a b : Ql U.B.p), (E₁ a b).2.1⟩ ∈
        maximalIdeal A) ∧ Cong (maximalIdeal (OE U.S.E)) E₁ (eb U.B.p (OE U.S.E))

theorem projMatch_of (hB : FrobeniusPolynomialProjector) : ProjMatch := by
  intro U V hF A _ _ _ hJ π hπ ρ hρ hR2 hRed A₀ f r ρ₀ hM i P hP
  obtain ⟨hφ, hχ⟩ := projPhi U i
  obtain ⟨Q, hQi, hτ, E₁, hE₁, hE₁c⟩ := hB U V hF A hJ π hπ ρ hρ hR2 hRed i
  have hf' : ∀ o : OE U.S.E, f (algebraMap (OE U.S.E) A₀.R o) = io A o := hM.scal
  have : IsNoetherianRing (OE U.S.E) := noethO U.S.fd
  have : FiniteDimensional U.S.E A := hJ.fin
  have : IsNoetherianRing A := IsNoetherianRing.of_finite U.S.E A
  have hMf : (ρ fun n => (U.Q n).φ i).val = (ρ₀ fun n => (U.Q n).φ i).val.map f := by rw [hM.eq _ hφ]; rfl
  rw [hMf] at hQi hτ hE₁
  set M₀ := (ρ₀ fun n => (U.Q n).φ i).val with hM₀
  set Ea := aeval (M₀.map f) Q with hEa
  set g := residueRingHom₂ A₀ f hf' hJ.res with hg
  have hRmap : ∀ Z : Matrix (Fin U.B.p) (Fin U.B.p) A₀.R, HasMatrixResidue (Z.map f) (Z.map g) := fun Z a b =>
    gr_spec A₀ f hf' hJ.res (Z a b)
  have hgl : ∀ x ∈ Ring.jacobson A₀.R, g x ∈ Ring.jacobson (OE U.S.E) := fun x hx => by
    rw [ringJacobson_eq_maximalIdeal] at hx ⊢; exact residueRingHom_mem_maximalIdeal A₀ f hf' hJ.res hx
  have hres := hM.resid _ hφ
  rw [hχ, sg_neg_one] at hres
  have hres' : Cong (Ring.jacobson A₀.R) M₀ (sg U.B.p A₀.R (-1)) := by
    rw [ringJacobson_eq_maximalIdeal, sg_neg_one]; exact hres
  have hM₁ : Cong (Ring.jacobson (OE U.S.E)) (M₀.map g) (1 - (2 : OE U.S.E) • eb U.B.p (OE U.S.E)) := by
    have := cong_map g hgl hres'
    rwa [signMatrix_map, sg_neg_one] at this
  set e₁ := (aeval M₀ P).map g with he₁def
  have he₁ : e₁ * e₁ = e₁ := by rw [he₁def, ← Matrix.map_mul, hP.1]
  have he₁M : Commute e₁ (M₀.map g) := by
    show e₁ * M₀.map g = M₀.map g * e₁
    rw [he₁def, ← Matrix.map_mul, ← Matrix.map_mul, hP.2.1.eq]
  have he₁eb : Cong (Ring.jacobson (OE U.S.E)) e₁ (eb U.B.p (OE U.S.E)) := by
    have := cong_map g hgl hP.2.2
    rwa [idempotentMatrix_map] at this
  have hEE : Ea * Ea = Ea := hQi
  have hE₁' : HasMatrixResidue Ea E₁ := hE₁
  have hE₁i : E₁ * E₁ = E₁ := Rs_right_unique (by have := hasMatrixResidue_mul hE₁' hE₁'; rwa [hEE] at this) hE₁'
  have hEaM : Commute Ea (M₀.map f) := comm_aeval _ Q
  have hE₁M : Commute E₁ (M₀.map g) := by
    show E₁ * M₀.map g = M₀.map g * E₁
    exact Rs_right_unique (hasMatrixResidue_mul hE₁' (hRmap M₀)) (by rw [hEaM.eq]; exact hasMatrixResidue_mul (hRmap M₀) hE₁')
  have hE₁eb : Cong (Ring.jacobson (OE U.S.E)) E₁ (eb U.B.p (OE U.S.E)) := by
    rw [ringJacobson_eq_maximalIdeal]; exact hE₁c
  have hodd : Odd U.B.p := ⟨U.B.b, by rw [U.B.hp]⟩
  have hpO : ((U.B.p : ℕ) : OE U.S.E) ∈ Ring.jacobson (OE U.S.E) := by
    rw [ringJacobson_eq_maximalIdeal]; exact mem_lam.2 norm_natCast_coefficientRing_lt_one
  obtain ⟨c, hc⟩ := half hodd hpO
  have huniq : E₁ = e₁ := proj_unique hc (cong_iff.mp hM₁) ⟨he₁, he₁M, he₁eb⟩ ⟨hE₁i, hE₁M, hE₁eb⟩
  set F := (aeval M₀ P).map f with hFdef
  have hFF : F * F = F := by rw [hFdef, ← Matrix.map_mul, hP.1]
  have hFM : Commute F (M₀.map f) := by
    show F * M₀.map f = M₀.map f * F
    rw [hFdef, ← Matrix.map_mul, ← Matrix.map_mul, hP.2.1.eq]
  have hFE : F * Ea = Ea * F := (comm_aeval_of hFM Q).eq
  have hD : EntriesInIdealPow (Ring.jacobson A) 1 (Ea - F) := fun a b => by
    rw [ringJacobson_eq_maximalIdeal, pow_one, Matrix.sub_apply]
    have h1 := hE₁' a b
    have h2 := hRmap (aeval M₀ P) a b
    rw [huniq] at h1
    have e : Ea a b - F a b = (Ea a b - io A (e₁ a b)) - ((aeval M₀ P).map f a b - io A ((aeval M₀ P).map g a b)) := by
      rw [hFdef, he₁def]; ring
    rw [e]; exact sub_mem h1 h2
  have hEF : Ea = F := idem_eq hEE hFF hFE hD
  rw [hτ, hEF]

theorem proj_of_B (hB : FrobeniusPolynomialProjector) : Proj := proj_of projPhi (projMatch_of hB)

end ArtinGaloisProofs.NewtonIdempotentProjection
