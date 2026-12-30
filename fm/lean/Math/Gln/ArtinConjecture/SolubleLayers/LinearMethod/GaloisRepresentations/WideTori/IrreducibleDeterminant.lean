import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
noncomputable section
namespace ArtinSoluble.L.Rep.WideToriPoints
open Matrix Polynomial IsLocalRing
variable {G A R n ν : Type} [Group G] [CommRing A] [CommRing R] [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν] {ρ : Det G n A}

open Algebra.TensorProduct in
theorem faithful_map (h : ρ.Faithful) (A' : Type) [CommRing A'] [Algebra A A'] [Module.Flat A A'] : (ρ.map (algebraMap A A')).Faithful := by
  obtain ⟨B, _, i, r, hi, e⟩ := h
  let _ := i.toAlgebra
  refine ⟨TensorProduct A A' B, inferInstance, includeLeftRingHom, _, includeLeft_injective (S := A) hi,
    .trans ?_ (Det.map_of r includeRight.toRingHom)⟩
  rw [← e, Det.map_map, Det.map_map, includeLeftRingHom_comp_algebraMap]; rfl

theorem faithful_ext (h : ρ.Faithful) {a b : A}
    (H : ∀ (B : Type) [CommRing B] [IsLocalRing B] (i : A →+* B) r, ρ.map i = .of r → i a = i b) : a = b := by
  obtain ⟨B, _, i, r, hi, e⟩ := h
  refine hi (sub_eq_zero.1 (eq_zero_of_localization _ fun J _ => ?_))
  rw [_root_.map_sub, sub_eq_zero]
  exact H _ ((algebraMap B (Localization.AtPrime J)).comp i) _ (by rw [← Det.map_map, e, Det.map_of])

theorem reflect_poly {f : A →+* R} {r} (h : ρ.map f = .of r) (g) : (r g).charpoly = ((ρ.poly g).reflect (Fintype.card n)).map f := by
  nontriviality R
  exact ArtinSoluble.D.FamilyExistence₇.charpoly_eq h g

theorem natDegree_rev (M : Matrix n n R) : M.charpolyRev.natDegree ≤ Fintype.card n := by
  nontriviality R
  rw [← reverse_charpoly, ← M.charpoly_natDegree_eq_dim]; exact reverse_natDegree_le _

theorem reflect_simple {P : R[X]} {N} (h : P.natDegree ≤ N) (h0 : P.eval 1 = 0) (h1 : IsUnit (P.derivative.eval 1)) :
    (P.reflect N).eval 1 = 0 ∧ IsUnit ((P.reflect N).derivative.eval 1) := by
  obtain ⟨a, b⟩ := ArtinSoluble.D.FamilyExistence₇.reflect_at_one N P h
  rw [h0, mul_zero] at b
  exact ⟨a.trans h0, eq_neg_of_add_eq_zero_left b ▸ h1.neg⟩

variable [IsLocalRing R]

theorem exists_line {M : Matrix n n R} (h0 : M.charpolyRev.eval 1 = 0) (h1 : IsUnit (M.charpolyRev.derivative.eval 1)) :
    ∃ ℓ, IsLineMat 1 M ℓ 0 0 := by
  have := reflect_simple (natDegree_rev M) h0 h1
  rw [ArtinSoluble.D.FamilyExistence₇.charpolyRev_eq, reflect_reflect] at this
  exact ArtinSoluble.D.FamilyExistence₇.exists_line this.1 this.2

theorem rank_one {M : Matrix n n R} {α c : R} {Q : R[X]} (h : M.charpoly = (X - Polynomial.C α) * Q) (hc : Q.eval α * c = 1) :
    ∃ ℓ v, ℓ ⬝ᵥ v = 1 ∧ aeval M (Q * Polynomial.C c) = vecMulVec v ℓ := by
  obtain ⟨ℓ, hℓ⟩ := ArtinSoluble.D.FamilyExistence₇.exists_line (M := M - scalar n (α - 1)) (by rw [charpoly_sub_scalar]; simp [h])
    (by rw [charpoly_sub_scalar, derivative_comp]; simpa [h] using IsUnit.of_mul_eq_one _ hc)
  rw [show M - scalar n (α - 1) = aeval M (X - Polynomial.C α) + 1 by
    rw [_root_.map_sub, _root_.map_one, _root_.map_sub, aeval_X, aeval_C, sub_add]; rfl] at hℓ
  obtain ⟨v, v1, v2⟩ := hℓ.exists_fixed
  have a : aeval M (X - Polynomial.C α) * aeval M (Q * Polynomial.C c) = 0 := by
    rw [← _root_.map_mul, ← mul_assoc, ← h, _root_.map_mul, aeval_self_charpoly, zero_mul]
  obtain ⟨S, b⟩ := X_sub_C_dvd_sub_C_eval (p := Q * Polynomial.C c) (a := α)
  replace b := congrArg (aeval M) b
  rw [eval_mul, eval_C, hc, _root_.map_sub, C_1, aeval_one, aeval_mul _ (q := S)] at b
  generalize aeval M (X - Polynomial.C α) = N at *
  generalize aeval M (Q * Polynomial.C c) = E at *
  have l0 : ℓ ᵥ* N = 0 := by simpa [vecMul_add] using hℓ.vecMul_φ
  have v0 : N *ᵥ v = 0 := by simpa [add_mulVec] using v2
  have l1 : ℓ ᵥ* E = ℓ := by rw [eq_add_of_sub_eq b, vecMul_add, ← vecMul_vecMul, l0]; simp
  refine ⟨ℓ, v, v1, (hℓ.isUnit v1).mul_left_cancel ?_⟩
  rw [add_sub_cancel_right, add_zero, one_smul, add_mul, add_mul, a, vecMulVec_mul_vecMulVec, vecMulVec_mul, mul_vecMulVec]
  simp [l1, v0, v1]

theorem rev_one : (1 : Matrix n n A).charpolyRev = (1 - X) ^ Fintype.card n := by
  rw [charpolyRev, Matrix.map_one _ C_0 C_1, show (1 : Matrix n n A[X]) - (X : A[X]) • 1 = (1 - X : A[X]) • 1 by simp [sub_smul]]
  simp

theorem split_idem {N : Matrix ν ν R} (h : N * N = N) (c : N.charpolyRev = (1 - X) ^ Fintype.card n) :
    ∃ (U : Matrix ν n R) (V : Matrix n ν R), U * V = N ∧ V * U = 1 := by
  let P := LinearMap.range (toLin' N)
  have s : (toLin' N).rangeRestrict ∘ₗ P.subtype = .id := LinearMap.ext fun ⟨_, x, e⟩ => Subtype.ext (by subst e; simp [h])
  have : Module.Projective R P := .of_split _ _ s
  have : Module.Free R P := Module.free_of_flat_of_isLocalRing
  have key (m : Type) [Fintype m] [DecidableEq m] (b : Module.Basis m R P) : ∃ (U : Matrix ν m R) (V : Matrix m ν R), U * V = N ∧ V * U = 1 := by
    refine ⟨P.subtype.toMatrix b (Pi.basisFun R ν), (toLin' N).rangeRestrict.toMatrix (Pi.basisFun R ν) b, ?_, ?_⟩ <;>
      rw [← LinearMap.toMatrix_comp]
    · exact LinearMap.toMatrix'_toLin' N
    · rw [s, LinearMap.toMatrix_id]
  obtain ⟨U, V, a, b⟩ := key _ (Module.finBasis R P)
  refine key _ ((Module.finBasis R P).reindex (Fintype.equivOfCardEq ?_))
  have e := Amitsur.charpolyRev_mul_comm V U
  rw [a, b, c, rev_one] at e
  have d : (1 - X : (ResidueField R)[X]).natDegree = 1 := by compute_degree!
  simpa [d] using congrArg (fun P => (P.map (residue R)).natDegree) e

theorem exists_of_faithful {ρ : Det G n R} (h : ρ.Faithful) {e} (u : IsUnit (ρ.gram e).det) {γ α}
    (h0 : ((ρ.poly γ).reflect (Fintype.card n)).eval α = 0) (h1 : IsUnit (((ρ.poly γ).reflect (Fintype.card n)).derivative.eval α)) :
    ∃ r, ρ = .of r := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 h0
  obtain ⟨c, hc⟩ := IsUnit.exists_right_inv (a := Q.eval α) (by simpa [hQ] using h1)
  obtain ⟨d, hd⟩ := u.exists_left_inv
  obtain ⟨φ, hφ⟩ : ∃ φ : G → R, ∀ (B : Type) [CommRing B] (i : R →+* B) r, ρ.map i = .of r → ∀ g,
      i (φ g) = (r g * aeval (r γ) ((Q * Polynomial.C c).map i)).trace := by
    induction Q * Polynomial.C c using Polynomial.induction_on' with
    | add _ _ a b =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro a b
      exact ⟨a + b, fun B _ i r h g => by simp [ha B i r h, hb B i r h, mul_add]⟩
    | monomial k a => exact ⟨fun g => a * ρ.trace (g * γ ^ k), fun B _ i r h g => by
      rw [_root_.map_mul, ← Det.trace_map, h]; simp [← Algebra.smul_def]⟩
  obtain ⟨N, hN⟩ : ∃ N : G → Matrix (n × n) (n × n) R, ∀ (B : Type) [CommRing B] [IsLocalRing B] (i : R →+* B) r, ρ.map i = .of r →
      ∃ (U : Matrix (n × n) n B) (V : Matrix n (n × n) B), V * U = 1 ∧ ∀ g, (N g).map i = U * r g * V := by
    refine ⟨fun g => (Matrix.of fun j k => φ (e j * g * e k)) * (d • (ρ.gram e).adjugate), fun B _ _ i r hr => ?_⟩
    obtain ⟨ℓ, v, a, b⟩ := rank_one (M := r γ) (α := i α) (c := i c) (Q := Q.map i) (by simp [reflect_poly hr, hQ])
      (by simpa using congrArg i hc)
    refine ⟨.of fun j => ℓ ᵥ* r (e j), (Matrix.of fun k => r (e k) *ᵥ v)ᵀ * (d • (ρ.gram e).adjugate).map i, ?_, fun g => ?_⟩
    · have := congrArg (i d • ·) (Gram.sum_sandwich (fun j => r (e j)) (vecMulVec v ℓ))
      simp only [← Det.gram_of, ← hr, Det.det_gram_map, Det.adj_gram_map, trace_vecMulVec, dotProduct_comm v, a, mul_one, smul_smul,
        ← i.map_mul, hd, i.map_one, one_smul, mul_vecMulVec, vecMulVec_mul] at this
      rw [← this, Finset.sum_comm]
      ext x y
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, vecMulVec_apply,
        transpose_apply, of_apply, map_apply, i.map_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Matrix.map_mul, ← Matrix.mul_assoc]
      congr 1
      ext j k
      change i (φ _) = (ℓ ᵥ* r (e j)) ᵥ* r g ⬝ᵥ r (e k) *ᵥ v
      rw [hφ B i r hr, Polynomial.map_mul, map_C, b, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      simp [dotProduct_mulVec]
  have mul (a b) : N a * N b = N (a * b) := Matrix.ext fun x y => faithful_ext h fun B _ _ i r hr => by
    obtain ⟨U, V, k, m⟩ := hN B i r hr
    refine congrFun₂ (?_ : (N a * N b).map i = (N (a * b)).map i) x y
    simp only [Matrix.map_mul, m, Matrix.mul_assoc, r.map_mul]
    rw [← Matrix.mul_assoc V, k, Matrix.one_mul]
  have poly (g) {P : R[X]} (H : ∀ (B : Type) [CommRing B] (i : R →+* B) r, ρ.map i = .of r → P.map i = (r g).charpolyRev) :
      (N g).charpolyRev = P := Polynomial.ext fun _ => faithful_ext h fun B _ _ i r hr => by
    obtain ⟨U, V, k, m⟩ := hN B i r hr
    rw [← coeff_map, ← coeff_map, H B i r hr, ← Amitsur.charpolyRev_map, m, Amitsur.charpolyRev_mul_comm, ← Matrix.mul_assoc, k, one_mul]
  obtain ⟨U, V, a, b⟩ := split_idem (n := n) (N := N 1) (by rw [mul, one_mul]) (poly 1 fun _ _ _ _ _ => by simp [rev_one])
  refine ⟨⟨⟨fun g => V * N g * U, by rw [← a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]⟩, fun g k => ?_⟩, Det.ext (_root_.funext fun g => ?_)⟩
  · simp only [show N (g * k) = N g * (U * V) * N k by rw [a, mul, mul, mul_one], Matrix.mul_assoc]
  · change _ = (V * N g * U).charpolyRev
    rw [Amitsur.charpolyRev_mul_comm, ← Matrix.mul_assoc, a, mul, one_mul, poly g fun _ _ _ _ h => congrArg (·.poly g) h]

theorem exists_map_of_faithful (h : ρ.Faithful) (f : A →+* R) {e} (u : IsUnit ((ρ.map f).gram e).det) {γ α}
    (h0 : ((ρ.poly γ).reflect (Fintype.card n)).eval α = 0)
    (h1 : IsUnit ((((ρ.map f).poly γ).reflect (Fintype.card n)).derivative.eval (f α))) : ∃ r, ρ.map f = .of r := by
  let P := (maximalIdeal R).comap f
  let L := Localization.AtPrime P
  have un {a} (h : IsUnit (f a)) : IsUnit (algebraMap A L a) := IsLocalization.map_units (M := P.primeCompl) L ⟨a, not_not_intro h⟩
  obtain ⟨r, hr⟩ := exists_of_faithful (faithful_map h L) (e := e) (γ := γ) (α := algebraMap A L α)
    (by rw [Det.det_gram_map] at u ⊢; exact un u) (by rw [Det.map_poly, reflect_map, eval_map_apply, h0, _root_.map_zero])
    (by rw [Det.map_poly, reflect_map, derivative_map, eval_map_apply] at h1 ⊢; exact un h1)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* R, φ.comp (algebraMap A L) = f :=
    ⟨IsLocalization.lift (M := P.primeCompl) (g := f) fun s => not_not.1 s.2, IsLocalization.lift_comp _⟩
  exact ⟨_, .trans (by rw [← hr, Det.map_map, hφ]) (Det.map_of r φ)⟩

theorem exists_of {ρ : Det G n R} (h : ρ.Irreducible) {γ} (h0 : (ρ.poly γ).eval 1 = 0) (h1 : IsUnit ((ρ.poly γ).derivative.eval 1)) :
    ∃ r, ρ = .of r := by
  obtain ⟨e, -, u⟩ := Det.irreducible_iff.1 h
  obtain ⟨A, _, f, ρ, fa, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (f : A →+* R) (ρ₀ : Det G n A), ρ₀.Faithful ∧ ρ₀.map f = ρ := by
    obtain ⟨A, B, _, _, i, f, r, P, a, b, c⟩ := ρ.exists_rep
    exact ⟨A, _, f, ⟨P, A, B, _, _, i, .id A, r, P, a, b, by simp⟩, ⟨B, _, i, r, a, Det.ext (_root_.funext b)⟩, Det.ext (_root_.funext c)⟩
  obtain ⟨B, _, i, r, hi, hr⟩ := id fa
  obtain ⟨k0, k1⟩ := reflect_simple (N := Fintype.card n) (P := (ρ.map f).poly γ)
    (natDegree_map_le.trans (by rw [← natDegree_map_eq_of_injective hi, ← Det.map_poly, hr]; exact natDegree_rev _)) h0 h1
  have := Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_of_injective hi (reflect_poly hr γ ▸ charpoly_monic _))).basis
  rw [Det.map_poly, reflect_map, eval_map] at k0
  have := exists_map_of_faithful (faithful_map fa _) (AdjoinRoot.lift f 1 k0) (e := e) (γ := γ) (α := .root _)
  rw [Det.map_map, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_comp_of, AdjoinRoot.lift_root] at this
  exact this (not_not.1 u) (by rw [Det.map_poly, reflect_map]; exact AdjoinRoot.isRoot_root _) k1

end ArtinSoluble.L.Rep.WideToriPoints
