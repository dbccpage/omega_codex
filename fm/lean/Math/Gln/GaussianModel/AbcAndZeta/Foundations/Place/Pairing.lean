import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.LatticePairing
import Gln.GaussianModel.AbcAndZeta.Foundations.Place.Reduction
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.FiltrationMean

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone EuclideanCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace

namespace PlaceModule.IntegralStructure

variable {O K R ι κ : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))

section Level

noncomputable def truncatedReesLattice (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  P.adicFiltration O ι n ∔ x.map (L.reductionValuationHom n)

theorem truncatedReesLattice_zero (n : ℕ) [NeZero n] :
    L.truncatedReesLattice 0 n = P.adicFiltration O ι n := by
  rw [truncatedReesLattice, RealFiltration.map_zero, coneAdd_zero]

variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)

local notation "gr" => RealFiltration.map (graded O ι ℓ n)
local notation "red" =>
  RealFiltration.map (Reduction.toMetricLatticeHom (reductionAlong L 1 above) ι)
local notation "Ξ" => adicFiltration O ι P n
local notation "directSum" u => rescale n (Filtration.pi (J := Fin n) (Equiv.refl _) u)

theorem map_graded : gr (y.map (L.reductionValuationHom n)) = directSum fun _ => red y :=
  RealFiltration.ext fun _ => congrArg (Sub.pi _) <| funext fun j =>
    Subtype.ext ((L.isRay _).layer_eq j.2)

theorem inner_truncatedReesLattice_sub_le : letI y' := y.map (L.reductionValuationHom n)
    ⟪y', L.truncatedReesLattice x n⟫ - ⟪y', Ξ⟫ ≤ ⟪red y, red x⟫ := by
  let f := L.reductionValuationHom (ι := ι) n
  have contracts := isNormPreservingContraction_map (graded O ι ℓ n)
  have lattice := calc gr (L.truncatedReesLattice x n)
    _ = gr Ξ ∔ gr (x.map f) := contracts.map_coneAdd_of_inner_le (inner_map_graded ..).le
    _ = directSum fun j => const j ∔ red x := by
        rw [L.map_graded x n above, map_graded_adicFiltration, Filtration.pi_coneAdd,
          rescale_coneAdd]
  have raised (j : ℝ) : ⟪red y, const j ∔ red x⟫ = ⟪red y, red x⟫ + ⟪const j, red y⟫ := by
    rw [coneAdd_comm, coneAdd_const, inner_translate, inner_comm (const j), inner_const_right]
  have adic : ⟪y.map f, Ξ⟫ = (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪const j, red y⟫ := by
    rw [inner_comm, ← inner_map_graded O ι ℓ, L.map_graded y n above, map_graded_adicFiltration,
      inner_rescale, Filtration.inner_pi]
  rw [sub_le_iff_le_add]
  calc ⟪y.map f, L.truncatedReesLattice x n⟫
    _ ≤ ⟪gr (y.map f), gr (L.truncatedReesLattice x n)⟫ := contracts.inner_le_inner_map ..
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪red y, const j ∔ red x⟫ := by
        rw [lattice, L.map_graded y n above, inner_rescale, Filtration.inner_pi]
    _ = ⟪red y, red x⟫ + ⟪y.map f, Ξ⟫ := by simp [raised, adic, Finset.sum_add_distrib, mul_add]

end Level

noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reductionValuationHom ·) (P.adicFiltration O ι ·)

variable {x}

theorem pairing_le_inner {k : Type} [CommRing k] {σ : O →+* k} {ℓ : k →+* _} (above : ℓ.comp σ = _)
    (y x : RealFiltration (M.Sub ι)) : letI r := (L.reductionAlong 1 above).toMetricLatticeHom ι
    L.pairing.pair y x ≤ ⟪y.map r, x.map r⟫ :=
  le_of_tendsto' (tendsto_ofTower ..) fun _ => L.inner_truncatedReesLattice_sub_le y x _ above

theorem pairing_action {G : Type} [Monoid G] {a : M.Action G}
    {a' : P.Action G} (equivariant : L.IsEquivariant a a'.genericFibre) (g : G)
    (y x : M.Filtration) : L.pairing.pair ((a g).mapFiltration y) ((a g).mapFiltration x) =
      L.pairing.pair y x := by
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun n => ?_) (tendsto_ofTower ..)
  let b : (P.adicQuotient O n).Action G := a'.onAdicQuotientOver _
  let f := b g
  have fixed : f.mapFiltration (P.adicFiltration O Unit n) = P.adicFiltration O Unit n :=
    RealFiltration.ext fun _ => Subtype.ext (a'.app_ball ..)
  have reduced (z : M.Filtration) : ((a g).mapFiltration z).map (L.reductionValuationHom n) =
      f.mapFiltration (z.map (L.reductionValuationHom n)) :=
    RealFiltration.ext fun _ => isEquivariant_reductionAlong n rfl equivariant g _
  simp only [reduced, ← f.inner_mapFiltration (y.map _), f.mapFiltration_coneAdd, fixed]

def MapsReesLattice (t : Matrix κ ι O) (S : M.Sub ι) (x : RealFiltration (M.Sub ι))
    (z : RealFiltration (M.Sub κ)) : Prop :=
  ∀ (n : ℕ) [NeZero n] a,
  (L.reductionValuationHom n S ⊓ (L.truncatedReesLattice x n).step a).map t ≤
    (L.truncatedReesLattice z n).step a

theorem step_truncatedReesLattice_pow (x : M.Filtration) (n : ℕ) [NeZero n] (a : ℝ) :
    (L.truncatedReesLattice (x.pow ι) n).step a = ((L.truncatedReesLattice x n).step a).pow ι := by
  rw [truncatedReesLattice, Reduction.map_pow, adicFiltration_eq_pow, Filtration.pow_eq_box,
    Filtration.pow_eq_box, ← Filtration.pi_coneAdd]
  rfl

theorem mapsReesLattice_pow (t : Matrix Unit ι O) (S) (x : M.Filtration) :
    L.MapsReesLattice t S (x.pow ι) x := fun n _ a => by
  grw [inf_le_right (a := L.reductionValuationHom n S), step_truncatedReesLattice_pow,
    Sub.map_pow_le, Sub.pow_unit]

theorem mapsReesLattice_zero (t : Matrix κ ι O) (S) : L.MapsReesLattice t S 0 0 := fun n _ a => by
  grw [inf_le_right (a := L.reductionValuationHom n S), truncatedReesLattice_zero,
    truncatedReesLattice_zero, adicFiltration_eq_pow (ι := ι), adicFiltration_eq_pow (ι := κ)]
  exact Sub.map_pow_le ..

variable {L} in
theorem MapsReesLattice.mul {μ : Type} [Fintype μ] {t : Matrix μ κ O} {T z} {x : M.Filtration}
    (maps : L.MapsReesLattice t T (x.pow κ) z) {w : Matrix κ ι O} {S}
    (le : S.map (w.mapAlgebraMap K) ≤ T) :
    L.MapsReesLattice (t * w) S (x.pow ι) z := fun n _ a => by
  have lax : (L.reductionValuationHom n S).map w ≤ L.reductionValuationHom n T :=
    ((L.reduction n).map_app_le ..).trans ((L.reductionValuationHom n).mono le)
  grw [← maps n a, ← Sub.map_map, Sub.map_inf_le (t := w), lax, step_truncatedReesLattice_pow,
    step_truncatedReesLattice_pow, Sub.map_pow_le]

unseal instConeAdd in
theorem map_step_truncatedReesLattice_le {ord : O → ℤ} [P.IsValuedBy ord] [DecidableEq ι] {c : O}
    {e : ℝ} (le : c ≠ 0 → e ≤ ord c) (x : RealFiltration (M.Sub ι)) (n : ℕ) [NeZero n] (a : ℝ) :
    ((L.truncatedReesLattice x n).step a).map (c • 1) ≤
      (L.truncatedReesLattice x n).step (a + e) := by
  let Ξ := P.adicFiltration O ι n
  let w := x.map (L.reductionValuationHom n)
  refine le_iInf fun b => ?_
  calc ((Ξ ∔ w).step a).map (c • 1)
    _ ≤ (Ξ.step (b - e) ⊔ w.step (a - (b - e))).map (c • 1) := Sub.map_mono _ (iInf_le _ (b - e))
    _ = (Ξ.step (b - e)).map (c • 1) ⊔ (w.step (a - (b - e))).map (c • 1) :=
        (Sub.gc_map_comap _).l_sup
    _ ≤ Ξ.step b ⊔ w.step (a + e - b) := by
        grw [map_step_adicFiltration_le n le, Sub.map_smul_le, Sub.map_one, sub_add_cancel,
          sub_sub_eq_add_sub]

variable {L} in
theorem MapsReesLattice.smul {ord : O → ℤ} [P.IsValuedBy ord] {t g : Matrix κ ι O} {S z}
    (maps : L.MapsReesLattice g S x z) {a : O} (congr : (t - a • g).mapAlgebraMap K ∈ S.hom ⊥) :
    L.MapsReesLattice t S x (z.translate (-ord a)) := fun n _ c => by
  classical
  have same : t - a • g ∈ (L.reductionValuationHom n S).hom ⊥ := by
    simpa only [Reduction.app_bot] using! (L.reduction n).isLax.mem_hom _ congr
  have lowered (e : ℝ) :
      L.truncatedReesLattice (z.translate e) n = (L.truncatedReesLattice z n).translate e := by
    simpa [truncatedReesLattice, map_translate, RealFiltration.translate_zero] using
      translate_coneAdd_translate (P.adicFiltration O κ n) (z.map (L.reductionValuationHom n)) 0 e
  set X := L.reductionValuationHom n S ⊓ (L.truncatedReesLattice x n).step c
  calc X.map t = (X.map g).map (a • 1) := by
        rw [Sub.map_map, Matrix.smul_mul, Matrix.one_mul]
        exact Sub.mapSup_eq_of_sub_mem_hom (Sub.hom_mono inf_le_left le_rfl same)
    _ ≤ ((L.truncatedReesLattice z n).step c).map (a • 1) := Sub.map_mono _ (maps n c)
    _ ≤ (L.truncatedReesLattice z n).step (c + ord a) :=
        L.map_step_truncatedReesLattice_le (fun _ => le_rfl) z n c
    _ = _ := by rw [lowered, step_translate, sub_neg_eq_add]

section Weight

variable (n : ℕ+) (X : (P.adicQuotient O n).Sub ι)

variable (x) in
noncomputable def reesWeight : ℝ := ⟪indicator X, L.truncatedReesLattice x n⟫ - n * dim X

variable {L n X} in
theorem MapsReesLattice.reesWeight_add_le {t : Matrix κ ι O} {S z}
    (maps : L.MapsReesLattice t S x z) (le : X ≤ (L.reduction n).app S) (Y) :
    L.reesWeight x n X + L.reesWeight z n Y ≤
      L.reesWeight x n (X.infComap t Y) + L.reesWeight z n (X.mapSup t Y) := by
  have inner := inner_indicator_add_le
    (fun a => (Sub.map_mono t (inf_le_inf_right _ le)).trans (maps n a)) Y
  simp only [reesWeight, dim_infComap, Sub.mapSup_eq]
  linarith

theorem reesWeight_zero : let length (k : ℕ) := val (X.1 ⊔ P.ball k ι) - val (P.ball k ι)
    L.reesWeight 0 n X = -((n : ℝ)⁻¹ * ∑ k ∈ .range n, length (k + 1)) := by
  intro length
  let ℓ := algebraMap O (R ⧸ (P.ballInterval 1).annihilator)
  have terms : (indicator X).map (graded O ι ℓ n) =
      rescale n (Filtration.pi (.refl _) fun j : Fin n => indicator (leadingTerms ℓ j X.1)) := by
    refine (RealFiltration.map_indicator ..).trans (RealFiltration.ext fun a => ?_)
    show _ = Sub.pi _ _
    simp only [step_indicator]
    split_ifs
    · exact Sub.pi_top.symm
    · rfl
    · exact Sub.pi_bot.symm
  have number (j) : dim (leadingTerms ℓ j X.1) = length (j + 1) - length j := by
    simp [dim_leadingTerms, length, val_ball, add_mul, add_sub_add_comm]
  have orders : ⟪P.adicFiltration O ι n, indicator X⟫ =
      (n : ℝ)⁻¹ * ∑ j ∈ .range n, j * (length (j + 1) - length j) := by
    rw [← inner_map_graded O ι ℓ, terms, map_graded_adicFiltration, inner_rescale,
      Filtration.inner_pi, Finset.sum_range]
    simp [inner_comm (const _), inner_const_right, mean_indicator, val_eq_dim, number]
  have parts (m : ℕ) : ∑ j ∈ .range m, j * (length (j + 1) - length j) =
      m * length m - ∑ k ∈ .range m, length (k + 1) := by
    induction m <;> grind [Finset.sum_range_succ, Finset.sum_range_zero]
  have whole : length n = n * dim X := by
    obtain ⟨ball_le, -⟩ := X.2
    have degree : val X.1 = n * (dim X - Fintype.card ι) := val_coe X
    simp [length, ball_le, val_ball, degree, mul_sub]
  rw [reesWeight, truncatedReesLattice_zero, inner_comm, orders, parts, whole, mul_sub,
    inv_mul_cancel_left₀ (by simp), sub_sub_cancel_left]

theorem reesWeight_zero_antitone : Antitone (L.reesWeight (ι := ι) 0 n) := fun X Y le => by
  simp only [reesWeight_zero]
  gcongr
  exact val_mono (sup_le_sup_right (Subquotient.coe_le_coe.2 le) _)

local notation "I[" p ", " A ", " n "]" => Sub.map p (Reduction.app (reduction L n) A)

section Image

variable {p : Matrix κ ι O} {A : M.Sub ι} (bounded : BddAbove (range (L.truncatedIndex p A)))
include bounded

theorem tendsto_index :
    Tendsto (fun n => L.reesWeight 0 n I[p, A, n] + (n + 1) / 2 * dim (A.map (p.mapAlgebraMap K)))
      (hyperfilter ℕ+) (𝓝 (L.index p A)) := by
  let i (k) := L.truncatedIndex p A (k + 1)
  set d := dim (A.map (p.mapAlgebraMap K))
  have limit : Tendsto i atTop (𝓝 (L.index p A)) :=
    (tendsto_atTop_ciSup (L.truncatedIndex_mono p A) bounded).comp (tendsto_add_atTop_nat 1)
  have length (n : ℕ+) (k) (mem : k ∈ Finset.range n) :
      val (I[p, A, n].1 ⊔ P.ball (k + 1 : ℕ) κ) - val (P.ball (k + 1 : ℕ) κ) =
        (k + 1) * d - i k := by
    have image : I[p, A, n].1 = (L.lattice A n).mapSup (p.mapAlgebraMap R) (P.ball (n : ℕ) κ) :=
      L.coe_map_reductionAlong (σ := .id O) n rfl p A
    have truncated : I[p, A, n].1 ⊔ P.ball (k + 1 : ℕ) κ =
        (L.lattice A (k + 1)).mapSup (p.mapAlgebraMap R) (P.ball (k + 1 : ℕ) κ) := by
      rw [image, (L.isRay A).mapSup_sup_ball _ isRay_ball (by grind)]
    rw [truncated]
    simp [i, d, truncatedIndex, val_lattice, val_ball, mul_sub, sub_sub, add_comm]
  have gauss (n : ℕ) : ∑ k ∈ .range n, (k + 1 : ℝ) = n * ((n + 1) / 2) := by
    induction n <;> grind [Finset.sum_range_succ, Finset.sum_range_zero]
  have weight (n : ℕ+) : L.reesWeight 0 n I[p, A, n] =
      -((n : ℝ)⁻¹ * ∑ k ∈ .range n, ((k + 1) * d - i k)) := by
    rw [reesWeight_zero, Finset.sum_congr rfl (length n)]
  have mean (n : ℕ+) :
      (n : ℝ)⁻¹ * ∑ k ∈ .range n, i k = L.reesWeight 0 n I[p, A, n] + (n + 1) / 2 * d := by
    simp [weight, ← Finset.sum_mul, gauss, mul_sub, mul_assoc]
  exact (limit.cesaro.comp PNat.tendsto_hyperfilter_atTop).congr mean

theorem tendsto_degreeChange (x) {X : ∀ n : ℕ+, (P.adicQuotient O n).Sub κ} {c}
    (near : ∀ n : ℕ+, n * dist I[p, A, n] (X n) ≤ c) :
    Tendsto (fun n => L.reesWeight x n (X n) - L.reesWeight 0 n (X n)) (hyperfilter ℕ+)
      (𝓝 (L.pairing.degreeChange x (A.map (p.mapAlgebraMap K)))) := by
  replace near (n : ℕ+) :
      n * dist ((L.reduction n).app (A.map (p.mapAlgebraMap K))) (X n) ≤ L.index p A + c := by
    grw [dist_triangle _ I[p, A, n], mul_add, near, add_le_add_iff_right]
    exact (L.mul_dist_map (σ := .id O) n rfl p A).trans_le (le_ciSup bounded _)
  simpa only [reesWeight, truncatedReesLattice_zero, sub_sub_sub_cancel_right] using!
    tendsto_degreeChange_ofTower x _ near

end Image

theorem degreeChange_add_index_le {μ ν : Type} [Fintype μ] [Fintype ν] {p : Matrix ι μ O} {A}
    {q : Matrix κ ν O} {B} {t : Matrix κ ι O} {z} :
    let j {ι μ : Type} [Fintype ι] [Fintype μ] (p : Matrix ι μ O) (A : M.Sub μ) (x) :=
      L.pairing.degreeChange x (A.map (p.mapAlgebraMap K)) + L.index p A
    let r := (t * p).fromCols q
    let D := A.directSum B
    let Z := D.infKer (r.mapAlgebraMap K)
    L.MapsReesLattice t (A.map (p.mapAlgebraMap K)) x z → BddAbove (range (L.truncatedIndex p A)) →
      BddAbove (range (L.truncatedIndex q B)) →
      BddAbove (range (L.truncatedIndex (p.fromCols 0) Z)) →
      BddAbove (range (L.truncatedIndex r D)) →
    j p A x + j q B z ≤ j (p.fromCols 0) Z x + j r D z := by
  intro j r D Z maps hA hB hZ hD
  set u := p.fromCols (0 : Matrix ι ν O) with u_eq
  let N (n : ℕ+) := ((L.reduction n).app D).infKer r
  let C (n : ℕ+) := (N n).map u
  have sum (n : ℕ+) :
      (L.reduction n).app D = ((L.reduction n).app A).directSum ((L.reduction n).app B) :=
    (L.reduction n).isLax.map_directSum A B
  have meet (n : ℕ+) : C n = I[p, A, n].infComap t I[q, B, n] := by
    simp only [C, N, sum, r, u_eq, Sub.map_infKer_directSum]
  have join (n : ℕ+) : I[r, D, n] = I[p, A, n].mapSup t I[q, B, n] := by
    simp only [sum, r, Sub.map_directSum_mul_fromCols]
  have weights (n : ℕ+) : L.reesWeight x n I[p, A, n] + L.reesWeight z n I[q, B, n] ≤
      L.reesWeight x n (C n) + L.reesWeight z n I[r, D, n] := by
    rw [meet, join]
    exact maps.reesWeight_add_le ((L.reduction n).map_app_le p A) _
  have solutions (n : ℕ+) : (L.reduction n).app Z ≤ N n := by
    simpa only [Reduction.app_bot] using! (L.reduction n).isLax.le_infComap D r ⊥
  have antitone (n : ℕ+) : L.reesWeight 0 n (C n) ≤ L.reesWeight 0 n I[u, Z, n] :=
    L.reesWeight_zero_antitone n (Sub.map_mono u (solutions n))
  have excess (n : ℕ+) := calc n * dist I[u, Z, n] (C n)
    _ ≤ n * dist ((L.reduction n).app Z) (N n) := by grw [RankModule.dist_map_le]
    _ = L.truncatedIndex r D n := L.mul_dist_infKer (σ := .id O) n rfl r D
    _ ≤ L.index r D := le_ciSup hD _
  have rank : dim (A.map (p.mapAlgebraMap K)) + dim (B.map (q.mapAlgebraMap K)) =
      dim (Z.map (u.mapAlgebraMap K)) + dim (D.map (r.mapAlgebraMap K)) := by
    simp [Z, D, r, u_eq, Matrix.fromCols_map, Sub.map_infKer_directSum,
      Sub.map_directSum_mul_fromCols, dim_infComap, Sub.mapSup_eq]
  have image {ι μ} [Fintype ι] [Fintype μ] {p : Matrix ι μ O} {A}
      (bounded : BddAbove (range (L.truncatedIndex p A))) (x) :
      Tendsto (fun n => L.reesWeight x n I[p, A, n] + (n + 1) / 2 * dim (A.map (p.mapAlgebraMap K)))
        (hyperfilter ℕ+) (𝓝 (j p A x)) :=
    ((L.tendsto_degreeChange bounded x (X := fun n => I[p, A, n]) (c := 0) (by simp)).add
      (L.tendsto_index bounded)).congr fun n => by ring
  have kernel : Tendsto (fun n => L.reesWeight x n (C n) - L.reesWeight 0 n (C n) +
      (L.reesWeight 0 n I[u, Z, n] + (n + 1) / 2 * dim (Z.map (u.mapAlgebraMap K))))
      (hyperfilter ℕ+) (𝓝 (j u Z x)) :=
    (L.tendsto_degreeChange hZ x excess).add (L.tendsto_index hZ)
  refine le_of_tendsto_of_tendsto' ((image hA x).add (image hB z)) (kernel.add (image hD z))
    fun n => ?_
  linear_combination weights n + antitone n + (n + 1) / 2 * rank

end Weight

end PlaceModule.IntegralStructure
