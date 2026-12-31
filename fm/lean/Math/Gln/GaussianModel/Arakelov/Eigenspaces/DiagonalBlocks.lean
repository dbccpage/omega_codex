import Gln.GaussianModel.Arakelov.Eigenspaces.ScalarPowers
import Gln.GaussianModel.Arakelov.Transfer.SplitProducts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Ruler Fibre Germ Spare toeplitz toeplitz_mul toeplitz_one branch spread tame mild rational widen jet jets)
open GaussianVarieties.Transfer (cube)
open Fintype (card)
variable {J σ ν : Type} [Fintype J] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {K w : ℕ} (𝔣 : Fibre Qbar σ ν) (M N : Matrix ν ν (MvPowerSeries σ Qbar))

theorem toeplitz_apply (p q) : toeplitz w M p q = if p.2 ≤ q.2 then (M p.1 q.1).coeff (cube w q.2 - cube w p.2) else 0 :=
  (MvPowerSeries.coeff_monomial_mul ..).trans (if_congr .rfl (one_mul _) rfl)

def cellOf (K : ℕ) (p : ν × (σ → Fin w)) (j : σ) : ℕ := K * p.2 j / w
def blocks (K w : ℕ) := of fun p q => if cellOf K p = cellOf K q then toeplitz w M p q else 0

theorem toeplitz_eq_zero (K) (p q) : toeplitz w M p q = 0 ∨ cellOf K p ≤ cellOf K q := by
  rw [toeplitz_apply]; split_ifs with h; exacts [.inr fun j => by unfold cellOf; gcongr; exact h j, .inl rfl]

theorem blocks_mul : blocks M K w * blocks N K w = blocks (M * N) K w := by
  ext p q; simp only [blocks, ← toeplitz_mul, mul_apply, of_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := toeplitz_eq_zero M K p r; have := toeplitz_eq_zero N K r q; have := le_antisymm (a := cellOf K p) (b := cellOf K r); grind

theorem blocks_one : blocks (1 : Matrix ν ν (MvPowerSeries σ Qbar)) K w = 1 := by ext; simp +contextual [blocks, toeplitz_one, one_apply]; grind

def below (K w : ℕ) (j : σ) (t : ℕ) := diagonal fun p : ν × (σ → Fin w) => if cellOf K p j < t then (1 : Qbar) else 0

theorem below_mul (j t) : below K w j t * (toeplitz w M * below K w j t) = toeplitz w M * below K w j t := by
  ext p q; have := (toeplitz_eq_zero M K p q).imp_right (· j); simp only [below, diagonal_mul, mul_diagonal]; grind

theorem cellOf_lt (pos : 0 < K) (p : ν × (σ → Fin w)) (j t) : cellOf K p j < t ↔ p.2 j < ⌈(t / K * w : ℝ)⌉₊ := by
  rw [cellOf, Nat.div_lt_iff_lt_mul (p.2 j).pos, Nat.lt_ceil, div_mul_eq_mul_div, lt_div_iff₀' (by positivity)]; norm_cast

def basis (z : Germ Qbar σ ν) : Matrix ν ν (MvPowerSeries σ Qbar) := 𝔣.vandermonde.submatrix (Fintype.equivFin ν) id * diagonal (branch · z)

theorem basis_mul (y z : Germ Qbar σ ν) : basis 𝔣 y * diagonal (branch · z) = basis 𝔣 (y * z) := by simp [basis, Matrix.mul_assoc]

theorem im_basis (z) {b : σ → ℕ} (le : ∀ j, b j ≤ w) : im (diagonal (fun p : ν × (σ → Fin w) => if ∀ j, p.2 j < b j then (1 : Qbar) else 0) * toeplitz w (basis 𝔣 z)) =
    ((𝔣.cell b).map (.mulRight _ z)).map (jet w) := by
  have row (p) : (diagonal (fun p : ν × (σ → Fin w) => if ∀ j, p.2 j < b j then (1 : Qbar) else 0) * toeplitz w (basis 𝔣 z)).row p =
      if ∀ j, p.2 j < b j then jet w (𝔣.frame (Pi.single (Fintype.equivFin ν p.1) (.monomial (cube w p.2) 1)) * z) else 0 := by
    ext q; rw [row_apply, diagonal_mul]; split_ifs <;> simp [toeplitz, basis, Transfer.jet_eq, Fibre.frame_monomial, Fibre.vandermonde, mul_assoc,
      show ∀ (v : ν) m, branch v (.monomial m 1 : Germ Qbar σ ν) = _ from fun _ _ => MvPowerSeries.map_monomial ..]
  rw [im, range_vecMulLinear, Fibre.cell, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.iSup_map_single]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_)) (Submodule.map_le_iff_le_comap.2 (iSup_le fun j =>
    Submodule.map_le_iff_le_comap.2 (GaussianVarieties.Transfer.box_le fun m l => ?_)))
  · rw [row]; split_ifs with h
    exacts [⟨_, Submodule.mem_iSup_of_mem _ ⟨_, GaussianVarieties.Transfer.monomial_mem_box (m := cube w p.2) 1 h, rfl⟩, rfl⟩, zero_mem _]
  obtain ⟨p, rfl⟩ := Transfer.exists_cube fun j => (l j).trans_le (le j)
  rw [Submodule.mem_comap, Submodule.mem_comap]
  exact Submodule.subset_span ⟨((Fintype.equivFin ν).symm j, p), by rw [row]; simp [show ∀ j, p j < b j from l]⟩

variable [Ground] [Plain] {S : Set GaussianFoundations.Site} {ε : ℝ} {U : Ruler} {𝔖 : Scene J (Spare ⊕ σ) U} (𝒟 : 𝔖.Descent ν S) {g : Germ Qbar σ ν}

def wide : Mats σ ν U →+* Mats (Spare ⊕ σ) ν U := .mk' ⟨⟨fun A u => spread (A u), funext fun _ => by simp [spread]⟩, fun _ _ => funext fun _ => (Transfer.spread_mul ..).symm⟩
  fun _ _ => funext fun _ => by simp [spread, kronecker_add, submatrix_add]

theorem wide_apply (A : Mats σ ν U) (u) : wide A u = spread (A u) := rfl
theorem wide_mem {A : Mats σ ν U} (h : ∀ j, Entries Adm fun i => A (𝔖.link j i)) : wide A ∈ 𝔖.adm ν := fun j => ((Entries.one (Adm.const 1)).kronecker (h j) Adm.mul).submatrix _ _

variable (𝔖) in
theorem toeplitz_mem {M : Matrix ν ν _} (h : ∀ a b, M a b ∈ tame Qbar σ) : wide (fun _ => toeplitz _ M) ∈ 𝔖.adm ν :=
  wide_mem fun j => Transfer.adm_toeplitz (𝔖.link j).short fun _ _ => Transfer.const_mem_mild (h ..)

variable (𝔖) in
theorem power_mem (h : g ∈ tame _ σ) (k : ℕ) : wide (fun u => toeplitz _ (diagonal (branch · (g ^ (U.w u / k))))) ∈ 𝔖.adm ν :=
  wide_mem fun j => Transfer.adm_toeplitz (𝔖.link j).short fun a b => by
    simp only [diagonal_apply]; split_ifs
    exacts [Transfer.branch_mem_mild _ (Transfer.pow_mem_mild h ((𝔖.link j).short.mono (.of_forall fun _ => Nat.div_le_self ..))), Transfer.const_mem_mild (zero_mem _)]

set_option maxHeartbeats 600000 in
theorem Scene.Descent.exists_lattice (mem : g ∈ 𝔣.regular) (unit : IsUnit g) {k : ℕ} (two : 1 < k) (pos : 0 < ε) :
    ∃ d : (𝔖.M ν)ˣ, 𝔖.Light (.range 𝔖.legs) ε d ∧ d * 𝔖.act (wide fun u => toeplitz _ (basis 𝔣 (g ^ (U.w u / k)))) ∈ ops 𝒟.ℱ := by
  obtain ⟨V, W, hW, one⟩ := 𝔣.exists_inverse
  obtain ⟨g', inv⟩ := unit.exists_right_inv
  let M (u) := basis 𝔣 (g ^ (U.w u / k))
  let N (u) := diagonal (branch · (g' ^ (U.w u / k))) * W.submatrix id (Fintype.equivFin ν)
  have MN (u) : M u * N u = 1 := by rw [← Matrix.mul_assoc, basis_mul, ← mul_pow, inv]; simp [basis, ← submatrix_mul _ _ _ _ _ Function.bijective_id, one]
  have NM (u) := mul_eq_one_comm.1 (MN u)
  have a : wide (fun u => toeplitz _ (M u)) ∈ 𝔖.adm ν := by
    simpa only [← map_mul, Pi.mul_def, toeplitz_mul] using! mul_mem (toeplitz_mem 𝔖 (M := 𝔣.vandermonde.submatrix (Fintype.equivFin ν) id) fun _ _ => V ..) (power_mem 𝔖 (𝔣.tame mem) k)
  have b : wide (fun u => toeplitz _ (N u)) ∈ 𝔖.adm ν := by
    simpa only [← map_mul, Pi.mul_def, toeplitz_mul] using! mul_mem (power_mem 𝔖 (𝔣.tame (𝔣.inv_mem mem inv)) k) (toeplitz_mem 𝔖 (M := W.submatrix id (Fintype.equivFin ν)) fun _ _ => hW ..)
  have ne (v) : g.constantCoeff v ≠ 0 := (Pi.isUnit_iff.1 (unit.map MvPowerSeries.constantCoeff) v).ne_zero
  obtain ⟨K, light, pK⟩ := ((𝔖.eventually_light (ν := ν) (fun p : _ × ν => slow_coeff (V p.1 p.2) ((tame ..).mul_mem (Transfer.IsTame.map (𝔣.tame mem) (Pi.evalRingHom _ p.2))
    (Transfer.isTame_monomial 0 (g.constantCoeff p.2)⁻¹)) (by simp [ne])) (card σ + 1) (half_pos pos)).and (eventually_gt_atTop 0)).exists
  let A : (Mats σ ν U)ˣ := ⟨fun u => toeplitz _ (N u), fun u => toeplitz _ (M u), funext (by simp [toeplitz_mul, NM, toeplitz_one]), funext (by simp [toeplitz_mul, MN, toeplitz_one])⟩
  let π : ((σ → ℕ) → Qbar) →+* Mats σ ν U := .pi fun _ => (diagonalRingHom ..).comp (.pi fun p => Pi.evalRingHom _ (cellOf K p))
  have lt {w} (p : ν × (σ → Fin w)) (j) : cellOf K p j < K := (cellOf_lt pK ..).2 (by simp [pK.ne'])
  have cells (R : Subring _) (h : ∀ j, ∀ t ≤ K, (fun _ => below K _ j t) ∈ R) (l : σ → Fin K) : π (fun c => if c = (l · |>.1) then 1 else 0) ∈ R := by
    convert (R.comap π).prod_mem (t := .univ) fun j _ => (R.comap π).sub_mem (x := fun c => if c j < l j + 1 then 1 else 0) (y := fun c => if c j < l j then 1 else 0) (h j _ (l j).2) (h j _ (l j).2.le) using 0
    refine iff_of_eq (congrArg (π · ∈ R) (funext fun c => ?_))
    simp only [funext_iff, ← Fintype.prod_boole, Finset.prod_apply]; congr! 1; dsimp; split_ifs <;> first | omega | simp
  have low (j t) : wide (fun _ => below K _ j t) ∈ 𝒟.ring := by
    convert 𝒟.letter_mem _ (Transfer.Letter.allowed (.inr j) 0 (t / K)) with u
    refine ext_iff_vecMul.2 fun x => (Transfer.sliced _ _).injective (funext₂ fun p q => ((congrFun (Transfer.sliced_spread ..) q).trans ?_).trans (Transfer.vecMul_zero ..).symm)
    simp [below, vecMul_diagonal, cellOf_lt pK]; rfl
  have moved (j t) (le : t ≤ K) : wide (conj A fun _ => below K _ j t) ∈ 𝒟.ring := by
    have adm : wide (conj A fun _ => below K _ j t) ∈ 𝔖.adm ν := by rw [conj_apply, map_mul, map_mul]; exact mul_mem (mul_mem b (low j t).1) a
    refine ⟨adm, mem_of_idem (by rw [← 𝔖.act_mul adm adm, ← map_mul, ← map_mul]; simp +contextual [Pi.mul_def, below, -conj_apply]) (𝒟.isSub ?_ (𝔖.stands_im adm)) (𝒟.isSub ?_ (𝔖.stands_ker adm))⟩
    · refine (Transfer.mem_rational.1 (𝔣.cell_mem (U := U) (b := (if · = j then t / K else 1)) (fun _ => by positivity) {()} (fun _ => mem) (fun _ => unit) fun _ =>
        ⟨1 / k, by positivity, ((tendsto_nat_floor_mul_div_atTop (by positivity)).comp U.big).congr fun u => show _ = ((U.w u / k : ℕ) / U.w u : ℝ) by simp [inv_mul_eq_div, Nat.floor_div_eq_div]⟩)).of_eq
        fun u => .trans (congrArg widen ?_) (Transfer.range_spread _).symm
      rw [Finset.prod_singleton, ← im_basis _ _ fun _ => U.part_le (by split_ifs; exacts [div_le_one_of_le₀ (by simpa) (by simp), le_rfl]) u, conj_apply, mul_assoc, Pi.mul_apply, Transfer.range_mul (A.1 u),
        (A.1 u).vecMulLinear.range_eq_top.2 (vecMul_surjective_iff_exists_left_inverse.2 ⟨_, congrFun A.inv_mul u⟩), Submodule.map_top]
      refine congrArg (fun d => im (diagonal d * _)) (funext fun p => if_congr ?_ rfl rfl)
      rw [cellOf_lt pK]; exact ⟨fun h => by simpa using! h j, fun h _ => by split_ifs with e; exacts [e ▸ h, by simp]⟩
    · refine (Transfer.mem_rational.1 (Transfer.high_mem (Pi.single j (t / K)))).of_eq fun u => .trans (congrArg widen (Submodule.ext fun x => ?_)) (Transfer.ker_spread _).symm
      have keep (M : Matrix ν ν _) (x) (h : x ᵥ* below K (U.w u) j t = 0) : x ᵥ* toeplitz _ M ᵥ* below K _ j t = 0 := by rw [vecMul_vecMul, ← below_mul, ← vecMul_vecMul, h, zero_vecMul]
      trans x ᵥ* below K _ j t = 0
      · simp [funext_iff, below, vecMul_diagonal, cellOf_lt pK, Pi.single_apply, Ruler.part, apply_ite Nat.ceil]
        exact forall₂_congr fun _ _ => ⟨fun h => by simpa using h j, fun h _ => by split_ifs with e; exacts [e ▸ h, nofun]⟩
      refine ⟨fun h => show x ᵥ* (toeplitz (U.w u) (N u) * below K (U.w u) j t * toeplitz (U.w u) (M u)) = 0 by rw [← vecMul_vecMul, ← vecMul_vecMul, keep _ _ h, zero_vecMul], fun h => ?_⟩
      simpa [toeplitz_mul, NM, toeplitz_one] using keep (M u) (x ᵥ* toeplitz _ (N u)) (by simpa [A, mul_assoc, toeplitz_mul, MN, toeplitz_one] using congrArg (· ᵥ* toeplitz _ (N u)) (LinearMap.mem_ker.1 h))
  have rat : wide (fun u => blocks (N u) K _ * toeplitz _ (M u)) ∈ 𝒟.ring := by
    convert (𝒟.ring.comap wide).sum_mem (t := .univ) fun l _ => mul_mem (cells _ (fun j t _ => low j t) l) (Subring.mem_comap.1 (cells ((𝒟.ring.comap wide).comap (conj A)) moved l)) using 0
    simp only [conj_apply, ← mul_assoc, ← Finset.sum_mul]
    refine iff_of_eq (congrArg (wide · ∈ 𝒟.ring) (funext fun u => congrArg (· * _) (Matrix.ext fun p q => ?_)))
    rw [Finset.sum_apply, Matrix.sum_apply, Fintype.sum_eq_single (⟨_, lt q ·⟩)] <;> simp [π, blocks, A]
    exact fun _ ne h => (ne (by simp [h])).elim
  have eq (u) : blocks (M u) K (U.w u) * diagonal (fun p => (g.constantCoeff p.1)⁻¹ ^ (U.w u / k)) * diagonal (fun p => g.constantCoeff p.1 ^ (U.w u / k)) * blocks (N u) K _ = 1 := by
    simp [mul_assoc, ne, blocks_mul, MN, blocks_one]
  obtain ⟨adm, d, ld, hd⟩ := light (wide fun u => blocks (M u) K _ * diagonal fun p => (g.constantCoeff p.1)⁻¹ ^ (U.w u / k)) <| .of_forall fun u => by
    refine ⟨.of_mul_eq_one _ ((Transfer.spread_mul ..).trans ((congrArg spread ((mul_assoc ..).symm.trans (eq u))).trans (congrFun wide.map_one u))), fun p q => ?_⟩
    rw [wide_apply, spread, submatrix_apply, kroneckerMap_apply, one_apply, mul_diagonal, blocks, of_apply, toeplitz_apply]
    generalize Transfer.spareSplitEquiv _ p = p, Transfer.spareSplitEquiv _ q = q
    split_ifs with _ same le <;> try (left; simp; done)
    refine .inr ⟨(Fintype.equivFin ν p.2.1, q.2.1), (cube _ q.2.2 - cube _ p.2.2, U.w u / k), ?_, (Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left _ (by simp)), ?_⟩
    · rw [Finsupp.degree_eq_sum, Finset.mul_sum, add_one_mul]
      refine le_add_right (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
      have a := Nat.lt_div_mul_add (a := K * q.2.2 j) (q.2.2 j).pos; have b := Nat.div_mul_le_self (K * p.2.2 j) (U.w u)
      rw [show _ / _ = _ / _ from congrFun same j] at b; simp [Nat.mul_sub]; omega
    · simp [M, basis, mul_pow, ← mul_assoc, ← map_pow MvPowerSeries.C, -map_pow, map_pow (branch _)]; exact .inl rfl
  obtain ⟨s, d', ld', hd'⟩ := 𝒟.exists_scalar (.inl none) ne two (half_pos pos)
  refine ⟨_, (ld'.mul ld.inv).le (by simp), ?_⟩
  convert mul_mem hd' rat.2 using 1
  rw [Units.val_mul, mul_assoc, mul_assoc, Units.mul_right_inj, Units.inv_mul_eq_iff_eq_mul, hd, ← mul_assoc, ← 𝔖.act_mul adm s, ← 𝔖.act_mul (mul_mem adm s) rat.1,
    show (fun u => diagonal _) = wide fun u => diagonal fun p : ν × (σ → _) => g.constantCoeff p.1 ^ (U.w u / k) from funext fun _ => by
      rw [wide_apply, spread, ← diagonal_one, diagonal_kronecker_diagonal]; simp; exact fun _ _ => rfl, ← map_mul, ← map_mul]
  simp only [Pi.mul_def, ← mul_assoc, eq, one_mul]; rfl

end Arakelov.Eigen
