import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.MirabolicMonoid
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.DeterminantDivisor
noncomputable section
namespace ArtinSoluble.L.Op.MirabolicTest
open Classical NumberField AdelicRules Filter Topology ZetaEulerProduct
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ cpt finitePlaceInclusion₂)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} (I : Set (RamanujanSelberg.Pl K)) (𝔫 : RamanujanSelberg.Pl K → ℕ) (Φ : FiniteAdelicGeneralLinear₂ K N → ℂ)

def mirabolicCount {w : RamanujanSelberg.Pl K} (c j : ℕ) (x : Matrix (Fin N) (Fin N) (w.adicCompletion K)) : ℕ := if x ∈ mir w N c then cnt (RamanujanSelberg.blockScalarDiagonal j (unif w)) x else 0

theorem mirabolicCount_zero {w : RamanujanSelberg.Pl K} (c x) : mirabolicCount c 0 x = if x ∈ mir w N c then 1 else 0 := ite_congr rfl (fun h => by rw [cnt_zero, if_pos h.1]) fun _ => rfl

def determinantDivisorPiece (E : Set I) (n : I →₀ ℤ) (x : FiniteAdelicGeneralLinear₂ K N) : ℂ := if deg I x = n ∧ ∀ w ∉ E, (cpt w.1 x).val ∈ mir w.1 N (𝔫 w.1) then Φ (part Iᶜ x) else 0

variable {I 𝔫 Φ}

theorem determinantDivisorPiece_empty_eq_ite (w : I) (n x) : determinantDivisorPiece I 𝔫 Φ ∅ n x = if (cpt w.1 x).val ∈ mir w.1 N (𝔫 w) then determinantDivisorPiece I 𝔫 Φ {w} n x else 0 := by
  rw [determinantDivisorPiece, determinantDivisorPiece, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2 w id, h.1, fun v _ => h.2 v id⟩, fun h => ⟨h.2.1, fun v _ => (eq_or_ne v w).elim (· ▸ h.1) (h.2.2 v)⟩⟩ rfl rfl

theorem determinantDivisorPiece_sub_single_inv_mul {w : I} {y d} (e : dg y = d) (n x) : determinantDivisorPiece I 𝔫 Φ ∅ (n - .single w d) ((finitePlaceInclusion₂ w.1 y)⁻¹ * x) =
    (if y⁻¹.val * (cpt w.1 x).val ∈ mir w.1 N (𝔫 w) then 1 else 0 : ℕ) * determinantDivisorPiece I 𝔫 Φ {w} n x := by
  have off {v} (h : v ≠ w.1) : cpt v ((finitePlaceInclusion₂ w.1 y)⁻¹ * x) = cpt v x := by simp [cpt_jF_of_ne h]
  rw [determinantDivisorPiece_empty_eq_ite w, map_mul, map_inv, component_localEmbedding₃, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, boole_mul]
  refine if_congr .rfl (if_congr (and_congr (eq_sub_iff_add_eq.trans (Eq.congr_left (Finsupp.ext fun v => ?_)))
    (forall₂_congr fun v h => by rw [off (Subtype.coe_ne_coe.2 h)])) (congrArg Φ (part_eq_iff.2 fun v h => off fun e => h (e ▸ w.2))) rfl) rfl
  obtain rfl | h := eq_or_ne v w
  · simp [e]
  · rw [Finsupp.add_apply, deg_apply, off (Subtype.coe_ne_coe.2 h)]; simp [h]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) V} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {v u : V} {s : ℂ}

theorem acts_sph {w : I} {g n c} (z : 𝔫 w = 0) (h : Acts ρ (pw s) U v u (determinantDivisorPiece I 𝔫 Φ ∅ (n - .single w (dg g))) c) {a : ℂ}
    (e : ∑ y ∈ orb g, ρ (finitePlaceInclusion₂ w.1 y.out) u = a • u) :
    Acts ρ (pw s) U v u (fun x => cnt g (cpt w.1 x).val * determinantDivisorPiece I 𝔫 Φ {w} n x) (a * ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ dg g * c) := by
  refine (congrArg (Acts ρ (pw s) U v u · _) (funext fun x => ?_)).mp (h.conv (fun y m => by rw [pw_jF_eq_absNorm_pow_dg, dg_out_eq_of_mem_orb m]) e)
  rw [cnt_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y m => by simp only [determinantDivisorPiece_sub_single_inv_mul (dg_out_eq_of_mem_orb m), z, mem_mirabolic_zero_iff_integral]

variable [NeZero N]

theorem acts_mirabolicCount {w : I} {j n c} (l : j ≤ N) (h : Acts ρ (pw s) U v u (determinantDivisorPiece I 𝔫 Φ ∅ (n - .single w j)) c) {a : ℂ}
    (e : ∑ y ∈ reps (𝔫 w) (RamanujanSelberg.blockScalarDiagonal j (unif w.1)), ρ (finitePlaceInclusion₂ w.1 y) u = a • u) :
    Acts ρ (pw s) U v u (fun x => mirabolicCount (𝔫 w) j (cpt w.1 x).val * determinantDivisorPiece I 𝔫 Φ {w} n x) (a * ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ (j : ℤ) * c) := by
  have d {y : GL (Fin N) _} (m : y ∈ reps (𝔫 w) (RamanujanSelberg.blockScalarDiagonal j (unif w.1))) := (of_mem_reps m).2.trans (detOrder_diagonal (unif_spec _) l)
  refine (congrArg (Acts ρ (pw s) U v u · _) (funext fun x => ?_)).mp (h.conv (fun y m => by rw [pw_jF_eq_absNorm_pow_dg, d m]) e)
  rw [mirabolicCount, ← count_reps (integral_dia_of_uniformizer (unif_spec _)), Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y m => determinantDivisorPiece_sub_single_inv_mul (d m) _ _

variable {H : RamanujanSelberg.Pl K → Polynomial ℂ} (eig : ∀ w : I, ∀ j ≤ N, ∑ y ∈ reps (𝔫 w) (RamanujanSelberg.blockScalarDiagonal j (unif w.1)), ρ (finitePlaceInclusion₂ w.1 y) u = eigen w.1 (H w) j • u)
include eig

set_option maxHeartbeats 800000 in
theorem exists_slabs (base : Acts ρ (pw s) U v u (determinantDivisorPiece I 𝔫 Φ ∅ 0) 1) (ξ : V →ₗ[ℂ] ℂ) :
    ∃ c : _ → ℂ, (∀ n, Acts ρ (pw s) U v u (determinantDivisorPiece I 𝔫 Φ ∅ n) (c n)) ∧ ∀ (w : I) n, ∑ j ∈ .range (N + 1),
      (H w).coeff j * ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ j * (c (n - .single w j) * ξ u) = if n w = 0 then c n * ξ u else 0 := by
  let a (w : I) (j : ℕ) : ℂ := (-1) ^ j * Ideal.absNorm w.1.asIdeal ^ j.choose 2
  have tam (w : I) (n x) : ∑ j ∈ .range (N + 1), a w j * (mirabolicCount (𝔫 w) j (cpt w.1 x).val * determinantDivisorPiece I 𝔫 Φ {w} n x) =
      if n w = 0 then determinantDivisorPiece I 𝔫 Φ ∅ n x else 0 := by
    by_cases m : (cpt w.1 x).val ∈ mir w.1 N (𝔫 w)
    swap; · simp [mirabolicCount, m, determinantDivisorPiece_empty_eq_ite w]
    have := congrArg (Int.cast (R := ℂ)) (sum_cnt (x := (cpt w.1 x).val) (unif_spec w.1))
    push_cast at this
    simp only [mirabolicCount, if_pos m, ← mul_assoc, ← Finset.sum_mul, a, this, Units.val_inj, exists_eq_right, determinantDivisorPiece_empty_eq_ite w]
    obtain rfl | h := eq_or_ne (deg I x) n
    · by_cases h : dg (cpt w.1 x) = 0 <;> simp [mem_KO_iff_isIntegralLocalMatrix, h, m.1]
    · simp [determinantDivisorPiece, h]
  have neg {n : I →₀ ℤ} {w} (h : n w < 0) : Acts ρ (pw s) U v u (determinantDivisorPiece I 𝔫 Φ ∅ n) 0 := by
    have (x : FiniteAdelicGeneralLinear₂ K N) : determinantDivisorPiece I 𝔫 Φ ∅ n x = 0 := if_neg fun k => by
      obtain ⟨z, e⟩ := isIntegralLocalMatrix_iff_mem_range.1 (k.2 w id).1
      have := detOrder_eq_iff.1 (DFunLike.congr_fun k.1 w)
      rw [← e, ← RingHom.map_det] at this
      exact (neg_pos.2 h).not_ge (WithZero.exp_le_exp.1 (this.ge.trans z.det.2))
    simp [Acts, this]
  have (n : I →₀ ℤ) : ∃ c, Acts ρ (pw s) U v u (determinantDivisorPiece I 𝔫 Φ ∅ n) c := by
    induction n using (InvImage.wf (Finsupp.mapRange (α := I) Int.toNat Int.toNat_zero) wellFounded_lt).induction with | h n ih =>
    obtain rfl | ne := eq_or_ne n 0
    · exact ⟨_, base⟩
    obtain ⟨w, ne : n w ≠ 0⟩ := Finsupp.ne_iff.1 ne
    obtain l | l := ne.lt_or_gt
    · exact ⟨_, neg l⟩
    choose c h using fun j : ℕ => ih (n - .single w (j + 1 : ℕ)) (Finsupp.lt_def.2 ⟨fun v => by
      simp only [Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega, w, by
      simp only [Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.single_eq_same]; omega⟩)
    have := Acts.sum (s := .range N) (fun j => -a w (j + 1)) fun j m =>
      acts_mirabolicCount (j := j + 1) (Finset.mem_range.1 m) (h j) (eig w (j + 1) (Finset.mem_range.1 m))
    refine ⟨_, (congrArg (Acts ρ (pw s) U v u · _) (funext fun x => ?_)).mp this⟩
    have t := tam w n x
    rw [if_neg ne, Finset.sum_range_succ', mirabolicCount_zero] at t
    simpa [a, determinantDivisorPiece_empty_eq_ite w, neg_eq_iff_add_eq_zero] using t
  choose c h using this
  refine ⟨c, h, fun w n => ?_⟩
  have := Acts.sum (s := .range (N + 1)) (a w) (fun j m => acts_mirabolicCount (n := n) (Finset.mem_range_succ_iff.1 m) (h _) (eig w j (Finset.mem_range_succ_iff.1 m))) _ QuotientGroup.out_eq' ξ
  simp only [tam] at this
  refine Eq.trans ?_ (this.unique ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j m => ?_
    have q := q_ne (w := w.1)
    obtain e | e := neg_one_pow_eq_or ℂ j <;> simp only [a, eigen, e, zpow_natCast] <;> field_simp
  · split_ifs
    exacts [h n _ QuotientGroup.out_eq' ξ, by simp]

end ArtinSoluble.L.Op.MirabolicTest
