import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Induced
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur

open Matrix Polynomial

namespace ArtinSoluble.Selmer

variable {G R ι σ τ : Type} [Group G] {K L : Subgroup G} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ] [Fintype τ] {t : σ → G} (ht : IsCosetReps K L t)

theorem det_blockDiagonal' {κ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Matrix (κ i) (κ i) R) : (blockDiagonal' d).det = ∏ i, (d i).det := by
  let _ : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  rw [(blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1; ext a b
  exact blockDiagonal'_apply_eq d i a b

theorem charpolyRev_blockDiagonal' {κ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Matrix (κ i) (κ i) R) : (blockDiagonal' d).charpolyRev = ∏ i, (d i).charpolyRev := by
  unfold charpolyRev
  rw [← det_blockDiagonal', blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_smul, ← blockDiagonal'_one,
    ← blockDiagonal'_sub]; rfl

theorem charpoly_blockDiagonal' {κ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Matrix (κ i) (κ i) R) : (blockDiagonal' d).charpoly = ∏ i, (d i).charpoly := by
  unfold Matrix.charpoly
  rw [← det_blockDiagonal']
  congr 1; refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  by_cases h : i = j
  · subst h; simp [charmatrix_apply, diagonal_apply]
  · simp [blockDiagonal'_apply, h]

variable (R) in
noncomputable def perm : MatRep K σ R :=
  (reindexAlgEquiv R R (Equiv.prodUnique σ Unit)).toRingHom.toMonoidHom.comp (MatRep.induce (1 : MatRep L Unit R) ht)

open Classical in
theorem perm_apply (g : K) (i j : σ) : perm R ht g i j = if (t i)⁻¹ * (g * t j) ∈ L then 1 else 0 := by
  change MatRep.extZero (1 : MatRep L Unit R) ((t i)⁻¹ * (g * t j)) () () = _
  unfold MatRep.extZero; split_ifs <;> rfl

theorem perm_map {O : Type} [CommRing O] (f : O →+* R) (g : K) :
    (perm R ht g).charpolyRev = (perm O ht g).charpolyRev.map f := by
  rw [← Amitsur.charpolyRev_map]; congr 1; ext; simp [perm_apply]

theorem charpolyRev_induce_res (ρ : MatRep K ι R) (g : K) (η : τ → R)
    (h : (perm R ht g).charpolyRev = ∏ k, (1 - X * C (η k))) :
    ((ρ.pull (Subgroup.inclusion ht.le)).induce ht g).charpolyRev = ∏ k, (η k • ρ g).charpolyRev := by
  let c := compRingEquiv σ ι R
  have : (ρ.pull (Subgroup.inclusion ht.le)).induce ht g = c (diagonal (fun i => ρ ⟨_, ht.mem i⟩⁻¹) *
      ((perm R ht g).map (· • ρ g) * diagonal fun i => ρ ⟨_, ht.mem i⟩)) := by
    change c (of fun i j => (ρ.pull (Subgroup.inclusion ht.le)).extZero ((t i)⁻¹ * (g * t j))) = _
    refine congrArg c (Matrix.ext fun i j => ?_)
    rw [diagonal_mul, mul_diagonal, Matrix.map_apply, perm_apply]
    change MatRep.extZero _ _ = _
    split_ifs with h
    · rw [MatRep.extZero_of_mem _ h, one_smul, ← map_mul, ← map_mul]; rfl
    · simp [MatRep.extZero_of_notMem _ h]
  rw [this, map_mul, Amitsur.charpolyRev_mul_comm, ← map_mul, mul_assoc, diagonal_mul_diagonal]
  simp only [← map_mul, mul_inv_cancel, map_one, diagonal_one, mul_one]
  let f : R[X] →+* Matrix ι ι R[X] := (aeval ((X : R[X]) • (ρ g).map C)).toRingHom
  have hf : ∀ a : R, f (X * C a) = (X : R[X]) • (a • ρ g).map C := fun a => by
    rw [mul_comm, ← smul_eq_C_mul]
    refine ((map_smul (aeval _) a X).trans (congrArg _ (aeval_X _))).trans (Matrix.ext fun i j => ?_)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, smul_eq_C_mul]; ring
  have := det_det (1 - (X : R[X]) • (perm R ht g).map C) f
  rw [← charpolyRev, h] at this
  refine Eq.trans ?_ (this.symm.trans ((map_prod (detMonoidHom.comp f.toMonoidHom) _ _).trans
    (Finset.prod_congr rfl fun k _ => congrArg det (?_ : f _ = _))))
  · change det _ = det (compRingEquiv σ ι R[X] (f.mapMatrix _))
    simp only [map_sub, map_one]
    congr 2
    exact Matrix.ext fun i j => (congrFun (congrFun (hf (perm R ht g i.1 j.1)) i.2) j.2).symm
  · rw [map_sub, map_one, hf]

theorem charpolyRev_diagonal (η : σ → R) : (diagonal η).charpolyRev = ∏ k, (1 - X * C (η k)) := by
  rw [charpolyRev, diagonal_map (map_zero _), ← diagonal_smul, ← diagonal_one, diagonal_sub, det_diagonal]; rfl

theorem perm_abelian [IsDomain R] {η : σ → K →* Rˣ} (hη : Function.Injective η)
    (hL : ∀ i (g : K), ↑g ∈ L → η i g = 1) (g : K) : (perm R ht g).charpolyRev = ∏ k, (1 - X * C (η k g : R)) := by
  let W : Matrix σ σ R := of fun k i => η k ⟨_, ht.mem i⟩
  have he : ∀ (g : K) i k, (t i)⁻¹ * g ∈ L → W k i = η k g := fun g i k h => by
    have := hL k (⟨_, ht.mem i⟩⁻¹ * g) h
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact congrArg Units.val this
  have hW : W.det ≠ 0 := fun h => by
    obtain ⟨v, hv, h⟩ := exists_vecMul_eq_zero_iff.2 h
    have li := (linearIndependent_monoidHom K R).comp (fun k => (Units.coeHom R).comp (η k)) fun a b e =>
      hη (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e g))
    refine hv (funext (Fintype.linearIndependent_iff.1 li v (funext fun g => ?_)))
    obtain ⟨i, hi⟩ := ht.surj g g.2
    simpa [vecMul, dotProduct, he g i _ hi] using congrFun h i
  have hc : W * perm R ht g = diagonal (fun k => (η k g : R)) * W := by
    ext k j
    obtain ⟨i, hi⟩ := ht.surj _ (mul_mem g.2 (ht.mem j))
    rw [diagonal_mul, Matrix.mul_apply, Fintype.sum_eq_single i fun i' h => by
      rw [perm_apply, if_neg fun h' => h (ht.unique h' hi), mul_zero], perm_apply, if_pos hi,
      he (g * ⟨_, ht.mem j⟩) i k hi]
    simp [W]
  rw [← charpolyRev_diagonal]
  refine mul_left_cancel₀ (C_ne_zero.2 hW) (Eq.trans ?_ (mul_comm _ _))
  rw [RingHom.map_det, charpolyRev, charpolyRev, ← det_mul, ← det_mul, mul_sub, sub_mul, mul_one, one_mul,
    Matrix.mul_smul, Matrix.smul_mul, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, hc]

theorem perm_pExt {p : ℕ} [Fact p.Prime] (hR : (p : R) = 0) (g : K) {n : ℕ}
    (hg : ∀ k ∈ K, k * (g : G) ^ p ^ n * k⁻¹ ∈ L) : (perm R ht g).charpolyRev = ∏ _k : σ, (1 - X * C 1) := by
  nontriviality R
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hR
  have h1 : perm (ZMod p) ht (g ^ p ^ n) = perm (ZMod p) ht 1 := by
    ext i j
    rw [perm_apply, perm_apply]
    congr 1
    rw [← L.mul_mem_cancel_right (y := (t i)⁻¹ * ((1 : K) * t j)) (hg _ (inv_mem (ht.mem j)))]
    simp [mul_assoc]
  have h2 : ∀ (M : Matrix σ σ (ZMod p)) (n : ℕ), (M ^ p ^ n).charpoly = M.charpoly := fun M n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ZMod.charpoly_pow_card, ih]
  rw [perm_map ht (ZMod.castHom dvd_rfl R : ZMod p →+* R), ← reverse_charpoly, ← h2 _ n, ← map_pow, h1, reverse_charpoly,
    ← perm_map, map_one, ← diagonal_one, charpolyRev_diagonal]

omit [DecidableEq σ] in
theorem exists_cosetReps [L.FiniteIndex] (hL : L ≤ K) (h : Fintype.card σ = L.relIndex K) :
    ∃ t : σ → G, IsCosetReps K L t := by
  obtain ⟨e⟩ := Finite.card_eq.1 (show Nat.card σ = Nat.card (K ⧸ L.subgroupOf K) by rwa [Nat.card_eq_fintype_card])
  have ht := IsCosetReps.out hL
  exact ⟨_, hL, fun i => ht.mem (e i), fun g hg => e.surjective.exists.1 (ht.surj g hg),
    fun i j h => e.injective (ht.inj _ _ h)⟩

end ArtinSoluble.Selmer
