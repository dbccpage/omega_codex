import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.PieceComparison
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.ScalarMultiples

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {X : Family K}

theorem bound_near {V : Type} {L : V → Loc K} (hc : ∀ x, (L x).c = 1)
    {S : ∀ x, (L x).hf.place.genericFibre.Sub ι} (h : RayBdd L S) (s : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
      v.mulVec.Surjective → ∀ (a : ρ → ℕ) (c t : ℕ) (p : κ → ProfileWithHeight),
        (fun x => (colPi fun _ : ρ => filler (L x).hf (S x) s c t).mapSup
          (colDiag ι fun j => (L x).σ (a j))
          (arr s (evenSiteLattice (L x).hf (S x) (c + t)) (v.map (L x).σ) fun i =>
            clamp c (cp (L x).hf 1 ((L x).hf.lattice (p i))))) ∈
          Near L (card ρ * C + card κ * C) fun y => a y.2 * C + v.rowNorm y.2 * C := by
  have h1 : Bdd L fun (q : ℕ × ℕ × ProfileWithHeight) x => op s (evenSiteLattice (L x).hf (S x) q.1)
      ((clamp q.2.1 (cp (L x).hf 1 ((L x).hf.lattice q.2.2))).pow ι) :=
    (Bdd.op s (h.bounded_evenSiteLattice Prod.fst)
      ((bounded_copy_lattice 1 fun q : ℕ × ℕ × ProfileWithHeight => q.2.2).clamp fun q => q.2.1).pow).congr
      fun q x => by simp only [hc, one_mul, Nat.cast_one, one_smul]
  have h2 : Bdd L fun (q : ℕ × ℕ) x => filler (L x).hf (S x) s q.1 q.2 := by
    cases s
    · exact (bdd_ball fun q : ℕ × ℕ => (q.1 : ℝ)).congr fun q x => by
        simp only [hc, one_mul, Nat.cast_one, filler, cond_false]
    · exact (h.bounded_evenSiteLattice fun q : ℕ × ℕ => q.1 + q.2 + q.2).congr fun q x => by
        simp only [hc, one_mul, filler, cond_true]
  obtain ⟨C₁, p₁, h1⟩ := h1
  obtain ⟨C₂, -, h2⟩ := h2
  refine ⟨max C₁ C₂, le_max_of_le_left p₁, fun {ρ κ} _ _ v hv a c t p => ?_⟩
  have hA := near_pi ((Equiv.sigmaEquivProd κ ι).trans (.prodComm κ ι)) fun i =>
    near_mono (le_max_left C₁ C₂) (fun _ => le_max_left C₁ C₂) (h1 (c + t, c, p i))
  have hD := near_pi ((Equiv.sigmaEquivProd ρ ι).trans (.prodComm ρ ι)) fun _ =>
    near_mono (le_max_right C₁ C₂) (fun _ => le_max_right C₁ C₂) (h2 (c, t))
  have := near_mapSup hD (colDiag ι fun j => (a j : 𝓞 K)) (near_img hA (onRows_surjective hv))
  simp only [rowNorm_colDiag, rowNorm_onRows, colDiag_map, onRows_map] at this
  exact this

theorem bound_log {r C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) :
    Real.log (⌈r⌉₊ * C + r * C + 1) ≤ Real.log r + Real.log (3 * C + 1) := by
  have ceil : (⌈r⌉₊ : ℝ) ≤ 2 * r := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr)]
  rw [← Real.log_mul (by linarith) (by linarith)]
  refine Real.log_le_log (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_right ceil hC]

variable (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι)

theorem Family.Tame.defect_piece_le_of_subset (tame : X.Tame) (s : Bool) :
    ∃ C : ℝ, ∀ P {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
      v.mulVec.Surjective → (∀ j, primeSupport ((⌈v.rowNorm j⌉₊ : ℕ) : 𝓞 K) ⊆ P) → ∀ p,
        defectOf (piece X.thin.toIsConvexDegree (X.ray w) s)
          (fun 𝔭 => piece (X.convex 𝔭) (X.rayAt 𝔭 w) s) P v p ≤
            mass (X.ray w) s * size v + C * card κ := by
  obtain ⟨C₀, p₀, hval⟩ := tame.near_val
  obtain ⟨C, pC, near⟩ := bound_near (L := X.locs) (fun x => by cases x <;> rfl)
    (rayBdd_eval X.locs w) s
  refine ⟨2 * C₀ * C + card ι * Real.log (3 * C + 1), fun P ρ κ _ _ v hv sub p => ?_⟩
  have hv₀ : (v.mapAlgebraMap K).mulVec.Surjective := Matrix.mulVec_surjective_map _ hv
  have hv₁ : (v.mapAlgebraMap (𝓞 (AlgebraicClosure K))).mulVec.Surjective :=
    Matrix.mulVec_surjective_map _ hv
  let a (j : ρ) : ℕ := ⌈v.rowNorm j⌉₊
  have one (j) := one_le_rowNorm hv j
  have le_a (j) : v.rowNorm j ≤ a j := Nat.le_ceil _
  let e (𝔭 : HeightOneSpectrum (𝓞 K)) (j : ρ) : ℕ := (𝔭.ord ((a j : 𝓞 K) : K)).toNat
  have he (𝔭 j) : (e 𝔭 j : ℝ) = 𝔭.ord ((a j : 𝓞 K) : K) := by
    have := Int.toNat_of_nonneg (𝔭.ord_algebraMap_nonneg (K := K) (a j : 𝓞 K))
    exact_mod_cast this
  let t : ℕ := P.sup fun 𝔭 => Finset.univ.sup (e 𝔭)
  have ht (𝔭) (mem : 𝔭 ∈ P) (j) : e 𝔭 j ≤ t :=
    (Finset.le_sup (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun 𝔭 => Finset.univ.sup (e 𝔭)) mem)
  have product : size v ≤ ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * ∑ j, (e 𝔭 j : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have formula := meanLogAbs_eq_sum_of_subset (sub j)
    have cast : (((⌈v.rowNorm j⌉₊ : ℕ) : 𝓞 K) : K) = (a j : K) := map_natCast (algebraMap _ K) _
    rw [cast, meanLogAbs_natCast] at formula
    refine (Real.log_le_log (by linarith [one j]) (le_a j)).trans (formula.trans ?_).le
    exact Finset.sum_congr rfl fun 𝔭 _ => by rw [he, 𝔭.coe_nnord]
  have unit (j) : IsUnit (algebraMap (𝓞 K) K (a j)) := by
    have : a j ≠ 0 := (Nat.ceil_pos.2 (by linarith [one j])).ne'
    simpa using this
  have masses (𝔭 s) : mass (X.rayAt 𝔭 w) s = mass (X.ray w) s := by
    simp only [mass, tame.dim_rayAt]
  have total : mass (X.ray w) s + mass (X.ray w) (!s) = card ι := by
    cases s <;> simp [mass]
  have nonneg := mass_nonneg X.thin.toIsConvexDegree (X.ray w) (!s)
  have rows : (card ρ : ℝ) ≤ card κ := by exact_mod_cast card_le_of_surjective hv
  have logs : ∑ y : ι × ρ, Real.log (a y.2 * C + v.rowNorm y.2 * C + 1) ≤
      card ι * (size v + card ρ * Real.log (3 * C + 1)) := by
    refine (Finset.sum_le_sum fun y _ => bound_log (one y.2) pC).trans_eq ?_
    simp [Fintype.sum_prod_type, size, Finset.sum_add_distrib, mul_add, mul_assoc]
  have logpos : 0 ≤ Real.log (3 * C + 1) := Real.log_nonneg (by linarith)
  have key (Θ : LatticeTuple X.locs (ι × ρ)) (member : Θ ∈ Near X.locs (card ρ * C + card κ * C)
      fun y => a y.2 * C + v.rowNorm y.2 * C) (d : HeightOneSpectrum (𝓞 K) → ℝ)
      (le : ∀ 𝔭 ∈ P, d 𝔭 ≤
        val (Θ none) - val (Θ (some 𝔭)) - mass (X.ray w) (!s) * ∑ j, (e 𝔭 j : ℝ)) :
      ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * d 𝔭 ≤
        mass (X.ray w) s * size v + (2 * C₀ * C + card ι * Real.log (3 * C + 1)) * card κ := by
    have same : X.tup (Θ none) (fun 𝔭 => Θ (some 𝔭)) = Θ := by
      funext x
      cases x <;> rfl
    have bound : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (val (Θ none) - val (Θ (some 𝔭))) ≤ _ :=
      (hval P (Set.mem_of_eq_of_mem same member)).2
    have h₀ : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * d 𝔭 ≤
        ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (val (Θ none) - val (Θ (some 𝔭))) -
          mass (X.ray w) (!s) * ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * ∑ j, (e 𝔭 j : ℝ) := by
      rw [Finset.mul_sum P, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun 𝔭 mem => ?_
      rw [mul_left_comm, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (le 𝔭 mem) 𝔭.normalizedLogNorm_pos.le
    have h₁ := mul_le_mul_of_nonneg_left product nonneg
    have h₂ := mul_le_mul_of_nonneg_left rows (mul_nonneg p₀ pC)
    have h₃ := mul_le_mul_of_nonneg_left rows (mul_nonneg (Nat.cast_nonneg (card ι)) logpos)
    have h₄ : card ι * size v = mass (X.ray w) s * size v + mass (X.ray w) (!s) * size v := by
      rw [← total, add_mul]
    linarith
  refine le_of_tendsto' (tendsto_finsetSum P fun 𝔭 _ =>
    ((tendsto_relativeLogVolume_clamp X.thin.toIsConvexDegree (X.ray w) X.tail s hv₀ p (m := (· + t))
      fun _ => le_self_add).sub
    (tendsto_relativeLogVolume_clamp (X.convex 𝔭) (X.rayAt 𝔭 w) (X.tailAt 𝔭) s hv₁ p (m := (· + t))
      fun _ => le_self_add)).const_mul 𝔭.normalizedLogNorm) fun c => ?_
  have lower := le_val_filler X.thin.toIsConvexDegree (X.ray w) s hv₀ t
    (fun i => clamp_mem_Icc c (cp _ 1 (X.thin.lattice (p i)))) unit
  have upper (𝔭) (mem : 𝔭 ∈ P) := val_filler_le (X.convex 𝔭) (X.rayAt 𝔭 w) s hv₁ t
    (fun i => clamp_mem_Icc c (cp _ 1 ((X.convex 𝔭).lattice (p i))))
    (a := fun j => algebraMap (𝓞 K) _ (a j)) (e := e 𝔭)
    (fun j => by rw [he]; exact X.hasOrderGE 𝔭 _) (ht 𝔭 mem)
  refine key _ (near hv a c t p) _ fun 𝔭 mem => ?_
  refine .trans ?_ (sub_le_sub_right (sub_le_sub lower (upper 𝔭 mem)) _)
  simp only [relativeLogVolume, logVolume_op_rayLattice_ball_zero, tame.dim_rayAt, masses]
  exact le_of_eq (by ring)

end ExactProducts
