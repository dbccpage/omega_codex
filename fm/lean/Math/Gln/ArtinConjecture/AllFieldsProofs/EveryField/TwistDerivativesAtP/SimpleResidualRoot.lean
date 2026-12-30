import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.UniversalQuotient
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Polynomial
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem c3_map_sub_one {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (M : Mat n A) :
    (M - 1).map f = M.map f - 1 := by
  rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]

theorem c3_charpoly_sub_one {A : Type} [CommRing A] (M : Mat n A) : (M - 1).charpoly = M.charpoly.comp (X + 1) := by
  unfold Matrix.charpoly
  rw [show M.charmatrix.det.comp (X + 1) = Polynomial.compRingHom (X + 1) M.charmatrix.det from rfl, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.charmatrix_apply]
  by_cases h : i = j
  · subst h
    simp [Matrix.one_apply]
    ring
  · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]

theorem map_frobeniusPolynomial_eq_charpoly {B : Type} [CommRing B] [Algebra O B] (z : PlainUniversalRingEmpty O D n →ₐ[O] B) (q : TamePrime D.K) :
    ((uT O D.K n).map (z.comp (plainDataHom O D n))).Q q = (((uP O D Empty n).map z).toSol.mat (frob q.1) - 1).charpoly := by
  have : (uT O D.K n).map (plainDataHom O D n) = (uP O D Empty n).dat :=
    Dat.map_hom (Rep.dat_mem fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) (.inl a))
  exact (congrArg (Dat.Q · q) ((congrArg (Dat.map z) this).trans (Sol.dat_map _ z.toRingHom).symm)).trans (Summands₂.Q_dat _ q)

theorem toSol_mat_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (P : Pl D Empty n A) (g : D.K.G) :
    (P.map f).toSol.mat g = (P.toSol.mat g).map f := by
  rw [Pl.map_toSol, c3_sol_mat_map]

variable {E : Scal O} {R : ArtinLocalAlgebra E.κ} {S : D.K.Lev} {k : Kind O D}

theorem c3_simple' (τ : Line k S) (x : Tay E (PlainUniversalRingEmpty O D n) R) [IsLocalHom x.pt] {α : E.Λ}
    (root : IsRoot τ.q (x.pt.comp (plainDataHom O D n)) α)
    (sep : (((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)).toSol.mat (frob τ.q.1)).charpoly.Separable) :
    α - 1 ∈ maximalIdeal E.Λ ∧ R.r ((x.sol.mat (frob τ.q.1) - 1).charpoly.eval (algebraMap _ R α - 1)) = 0 ∧
      R.r ((x.sol.mat (frob τ.q.1) - 1).charpoly.derivative.eval (algebraMap _ R α - 1)) ≠ 0 := by
  set P0 := (uP O D Empty n).map x.pt with hP0
  set M0 := P0.toSol.mat (frob τ.q.1) with hM0
  have hroot : (M0 - 1).charpoly.IsRoot (α - 1) := by
    have h0 := root
    unfold ArtinAllFields.EF.LocalAtP.IsRoot at h0
    rwa [map_frobeniusPolynomial_eq_charpoly] at h0
  have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
  have e1 : ((uP O D Empty n).map x.f).map R.r.toRingHom = P0.map (algebraMap E.Λ E.κ) :=
    Pl.co_inj.2 fun a => by rw [Pl.co_map, Pl.co_map, Pl.co_map, Pl.co_map]; exact x.res _
  have hres : (x.sol.mat (frob τ.q.1)).map R.r.toRingHom = M0.map (algebraMap E.Λ E.κ) := by
    calc (x.sol.mat (frob τ.q.1)).map R.r.toRingHom = ((x.sol.map R.r.toRingHom).toSol.mat (frob τ.q.1)) :=
          (toSol_mat_map _ _ _).symm
      _ = ((P0.map (algebraMap E.Λ E.κ)).toSol.mat (frob τ.q.1)) := by rw [Tay.sol, e1]
      _ = M0.map (algebraMap E.Λ E.κ) := toSol_mat_map _ _ _
  have hQ : (x.sol.mat (frob τ.q.1) - 1).charpoly.map R.r.toRingHom = (M0 - 1).charpoly.map (algebraMap E.Λ E.κ) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, c3_map_sub_one, c3_map_sub_one, hres]
  have hc : R.r.toRingHom (algebraMap E.Λ R α - 1) = algebraMap E.Λ E.κ (α - 1) := by
    rw [map_sub, map_one, map_sub, map_one]
    exact congrArg (· - 1) (r_algebraMap (R := R) α)
  have tr : ∀ P : R[X], ∀ P0' : E.Λ[X], P.map R.r.toRingHom = P0'.map (algebraMap E.Λ E.κ) →
      R.r (P.eval (algebraMap E.Λ R α - 1)) = algebraMap E.Λ E.κ (P0'.eval (α - 1)) := by
    intro P P0' h
    have h1 := congrArg (Polynomial.eval (algebraMap E.Λ E.κ (α - 1))) h
    rw [Polynomial.eval_map, Polynomial.eval_map, ← hc, Polynomial.eval₂_at_apply, hc, Polynomial.eval₂_at_apply] at h1
    exact h1
  have shift := c3_charpoly_sub_one M0
  have hd : (M0 - 1).charpoly.derivative.eval (α - 1) = M0.charpoly.derivative.eval α := by
    rw [shift, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, derivative_add, derivative_X,
      derivative_one, add_zero, eval_one, one_mul, eval_add, eval_X, eval_one, sub_add_cancel]
  have hr : M0.charpoly.eval α = 0 := by
    have h2 := hroot.eq_zero
    rwa [shift, Polynomial.eval_comp, eval_add, eval_X, eval_one, sub_add_cancel] at h2
  have e2 : ((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)) = P0.map (algebraMap E.Λ E.κ) := by
    show Pl.map ⇑((algebraMap E.Λ E.κ).comp (x.pt : PlainUniversalRingEmpty O D n →+* E.Λ)) (uP O D Empty n) = _
    exact Pl.co_inj.2 fun a => by rw [Pl.co_map, Pl.co_map, Pl.co_map]; rfl
  have sep : (M0.charpoly.map (algebraMap E.Λ E.κ)).Separable := by
    have h3 := sep
    rw [e2, toSol_mat_map, Matrix.charpoly_map] at h3
    exact h3
  have hne : M0.charpoly.derivative.eval α ≠ 0 := by
    intro h4
    obtain ⟨a, b, hab⟩ := sep
    have h5 := congrArg (Polynomial.eval (algebraMap E.Λ E.κ α)) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply, hr, h4, map_zero, mul_zero, mul_zero, add_zero] at h5
    exact zero_ne_one h5
  refine ⟨?_, ?_, ?_⟩
  ·
    have hm : (M0 - 1).map (residue E.Λ) = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.zero_apply, residue_eq_zero_iff, hM0, Sol.mat, c3_toMat_sub_one]
      exact Ideal.mul_mem_left _ _ (Pl.uP_mem x.pt (.inl (.x (frob τ.q.1) (.y i j))))
    have h6 := congrArg (Polynomial.eval (residue E.Λ (α - 1))) (Matrix.charpoly_map (M0 - 1) (residue E.Λ))
    rw [hm, Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot.eq_zero, map_zero, Matrix.eval_charpoly, sub_zero,
      Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h6
    exact (residue_eq_zero_iff _).1 (pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 h6)
  · rw [tr _ _ hQ, hroot.eq_zero, map_zero]
  · rw [tr _ (M0 - 1).charpoly.derivative (by rw [← Polynomial.derivative_map, hQ, Polynomial.derivative_map]), hd]
    exact fun h7 => hne (inj (by rw [h7, map_zero]))

theorem simple_residual_root_charpoly (τ : Line k S) (x : Tay E (PlainUniversalRingEmpty O D n) R) {α : E.Λ}
    (root : IsRoot τ.q (x.pt.comp (plainDataHom O D n)) α)
    (sep : (((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)).toSol.mat (frob τ.q.1)).charpoly.Separable) :
    R.r ((x.sol.mat (frob τ.q.1) - 1).charpoly.eval (algebraMap _ R α - 1)) = 0 ∧
      R.r ((x.sol.mat (frob τ.q.1) - 1).charpoly.derivative.eval (algebraMap _ R α - 1)) ≠ 0 := by
  set P0 := (uP O D Empty n).map x.pt with hP0
  set M0 := P0.toSol.mat (frob τ.q.1) with hM0
  have hroot : (M0 - 1).charpoly.IsRoot (α - 1) := by
    have h0 := root
    unfold ArtinAllFields.EF.LocalAtP.IsRoot at h0
    rwa [map_frobeniusPolynomial_eq_charpoly] at h0
  have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
  have e1 : ((uP O D Empty n).map x.f).map R.r.toRingHom = P0.map (algebraMap E.Λ E.κ) :=
    Pl.co_inj.2 fun a => by rw [Pl.co_map, Pl.co_map, Pl.co_map, Pl.co_map]; exact x.res _
  have hres : (x.sol.mat (frob τ.q.1)).map R.r.toRingHom = M0.map (algebraMap E.Λ E.κ) := by
    calc (x.sol.mat (frob τ.q.1)).map R.r.toRingHom = ((x.sol.map R.r.toRingHom).toSol.mat (frob τ.q.1)) :=
          (toSol_mat_map _ _ _).symm
      _ = ((P0.map (algebraMap E.Λ E.κ)).toSol.mat (frob τ.q.1)) := by rw [Tay.sol, e1]
      _ = M0.map (algebraMap E.Λ E.κ) := toSol_mat_map _ _ _
  have hQ : (x.sol.mat (frob τ.q.1) - 1).charpoly.map R.r.toRingHom = (M0 - 1).charpoly.map (algebraMap E.Λ E.κ) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, c3_map_sub_one, c3_map_sub_one, hres]
  have hc : R.r.toRingHom (algebraMap E.Λ R α - 1) = algebraMap E.Λ E.κ (α - 1) := by
    rw [map_sub, map_one, map_sub, map_one]
    exact congrArg (· - 1) (r_algebraMap (R := R) α)
  have tr : ∀ P : R[X], ∀ P0' : E.Λ[X], P.map R.r.toRingHom = P0'.map (algebraMap E.Λ E.κ) →
      R.r (P.eval (algebraMap E.Λ R α - 1)) = algebraMap E.Λ E.κ (P0'.eval (α - 1)) := by
    intro P P0' h
    have h1 := congrArg (Polynomial.eval (algebraMap E.Λ E.κ (α - 1))) h
    rw [Polynomial.eval_map, Polynomial.eval_map, ← hc, Polynomial.eval₂_at_apply, hc, Polynomial.eval₂_at_apply] at h1
    exact h1
  have shift := c3_charpoly_sub_one M0
  have hd : (M0 - 1).charpoly.derivative.eval (α - 1) = M0.charpoly.derivative.eval α := by
    rw [shift, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, derivative_add, derivative_X,
      derivative_one, add_zero, eval_one, one_mul, eval_add, eval_X, eval_one, sub_add_cancel]
  have hr : M0.charpoly.eval α = 0 := by
    have h2 := hroot.eq_zero
    rwa [shift, Polynomial.eval_comp, eval_add, eval_X, eval_one, sub_add_cancel] at h2
  have e2 : ((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)) = P0.map (algebraMap E.Λ E.κ) := by
    show Pl.map ⇑((algebraMap E.Λ E.κ).comp (x.pt : PlainUniversalRingEmpty O D n →+* E.Λ)) (uP O D Empty n) = _
    exact Pl.co_inj.2 fun a => by rw [Pl.co_map, Pl.co_map, Pl.co_map]; rfl
  have sep : (M0.charpoly.map (algebraMap E.Λ E.κ)).Separable := by
    have h3 := sep
    rw [e2, toSol_mat_map, Matrix.charpoly_map] at h3
    exact h3
  have hne : M0.charpoly.derivative.eval α ≠ 0 := by
    intro h4
    obtain ⟨a, b, hab⟩ := sep
    have h5 := congrArg (Polynomial.eval (algebraMap E.Λ E.κ α)) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply, hr, h4, map_zero, mul_zero, mul_zero, add_zero] at h5
    exact zero_ne_one h5
  refine ⟨?_, ?_⟩
  · rw [tr _ _ hQ, hroot.eq_zero, map_zero]
  · rw [tr _ (M0 - 1).charpoly.derivative (by rw [← Polynomial.derivative_map, hQ, Polynomial.derivative_map]), hd]
    exact fun h7 => hne (inj (by rw [h7, map_zero]))

theorem c3_simple (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} (x : Tay E (PlainUniversalRingEmpty O D n) R) [IsLocalHom x.pt] {α : E.Λ}
    (fit : τ.Fits χ x.pt α) :
    α - 1 ∈ maximalIdeal E.Λ ∧ R.r ((x.sol.mat (frob τ.q.1) - 1).charpoly.eval (algebraMap _ R α - 1)) = 0 ∧
      R.r ((x.sol.mat (frob τ.q.1) - 1).charpoly.derivative.eval (algebraMap _ R α - 1)) ≠ 0 :=
  c3_simple' τ x fit.root fit.out.1

theorem c3_tay_map_mat {R' : ArtinLocalAlgebra E.κ} (x : Tay E (PlainUniversalRingEmpty O D n) R) (f : R →ₐ[E.κ] R') (g : D.K.G) :
    (x.map f).sol.mat g = (x.sol.mat g).map (f : R →+* R') := by
  have h : (x.map f).sol = x.sol.map (f : R →+* R') := Pl.co_inj.2 fun a => by simp only [Tay.sol, Pl.co_map]; rfl
  rw [h]
  exact toSol_mat_map _ _ _
end ArtinAllFieldsProofs.KuranishiAtP
