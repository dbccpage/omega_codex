import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.EntrywiseBounds
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.CompactMirabolicTopology
open ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

variable {x : LocalCorrespondence.LF}

abbrev qq (x : LocalCorrespondence.LF) : ℝ := SymplecticTransfer.qv x.v
theorem one_lt_residueCard₁₅ (x : LocalCorrespondence.LF) : 1 < qq x := SymplecticTransfer.one_lt_residueCard₇ x.v
theorem residueCard_pos₁₀ (x : LocalCorrespondence.LF) : 0 < qq x := lt_trans one_pos (one_lt_residueCard₁₅ x)

def shp (x : LocalCorrespondence.LF) {d : ℕ} (K : ℤ) (i j : Fin (d+1)) : ℝ := qq x ^ (K * ((j : ℤ) - i))
def mirabolicEntryRadius (x : LocalCorrespondence.LF) {d : ℕ} (N K : ℤ) (i j : Fin (d+1)) : ℝ := qq x ^ (-N) * shp x K i j

variable {d : ℕ}

theorem zero_lt_shp (K : ℤ) (i j : Fin (d+1)) : 0 < shp x K i j := zpow_pos (residueCard_pos₁₀ x) _
theorem entryShift_mul (K : ℤ) (i k j : Fin (d+1)) : shp x K i k * shp x K k j = shp x K i j := by
  unfold shp; rw [← zpow_add₀ (residueCard_pos₁₀ x).ne']; congr 1; ring
theorem shp_diag_eq_one (K : ℤ) (i : Fin (d+1)) : shp x K i i = 1 := by simp [shp]
theorem shp_le_one_of_le {K : ℤ} (hK : 0 ≤ K) {i j : Fin (d+1)} (h : j ≤ i) : shp x K i j ≤ 1 := by
  unfold shp
  apply zpow_le_one_of_nonpos₀ (one_lt_residueCard₁₅ x).le
  have : ((j : ℕ) : ℤ) ≤ (i : ℕ) := by exact_mod_cast h
  nlinarith
theorem eps_pos (N : ℤ) : 0 < qq x ^ (-N) := zpow_pos (residueCard_pos₁₀ x) _
theorem eps_lt {N : ℤ} (hN : 1 ≤ N) : qq x ^ (-N) < 1 := zpow_lt_one_of_neg₀ (one_lt_residueCard₁₅ x) (by omega)
theorem zero_lt_rP (N K : ℤ) (i j : Fin (d+1)) : 0 < mirabolicEntryRadius x N K i j := mul_pos (eps_pos N) (zero_lt_shp K i j)
theorem entryRadius_mul_le {N : ℤ} (hN : 1 ≤ N) (K : ℤ) (i k j : Fin (d+1)) : mirabolicEntryRadius x N K i k * mirabolicEntryRadius x N K k j ≤ mirabolicEntryRadius x N K i j := by
  unfold mirabolicEntryRadius
  have e := eps_pos (x := x) N
  have e1 := (eps_lt (x := x) hN).le
  have := zero_lt_shp (x := x) K i j
  calc qq x ^ (-N) * shp x K i k * (qq x ^ (-N) * shp x K k j)
      = qq x ^ (-N) * (qq x ^ (-N) * shp x K i j) := by rw [← entryShift_mul K i k j]; ring
    _ ≤ 1 * (qq x ^ (-N) * shp x K i j) := by gcongr
    _ = _ := one_mul _
theorem rP_mul_rP_eq_zpow (N K : ℤ) (a l b : Fin (d+1)) :
    mirabolicEntryRadius x N K a l * mirabolicEntryRadius x N K l b = qq x ^ (-2 * N + K * ((b : ℤ) - a)) := by
  unfold mirabolicEntryRadius shp
  rw [show -2 * N + K * ((b : ℤ) - a) = -N + (-N + (K * ((l : ℤ) - a) + K * ((b : ℤ) - l))) by ring]
  rw [zpow_add₀ (residueCard_pos₁₀ x).ne', zpow_add₀ (residueCard_pos₁₀ x).ne', zpow_add₀ (residueCard_pos₁₀ x).ne']; ring

theorem entryBound_inv {N : ℤ} (hN : 1 ≤ N) (K : ℤ) {A Y : Matrix (Fin (d+1)) (Fin (d+1)) x.K}
    (hA : Bd (mirabolicEntryRadius x N K) A) (hY : A * Y = 1) : Bd (mirabolicEntryRadius x N K) Y :=
  bd_inv (s := shp x K) (ε := qq x ^ (-N)) (zero_lt_shp K) (fun i => (shp_diag_eq_one K i).ge)
    (fun i k j => (entryShift_mul K i k j).le) (eps_pos N).le (eps_lt hN) hA hY

def V0 (x : LocalCorrespondence.LF) (d : ℕ) (N K : ℤ) : Set (Matrix (Fin (d+1)) (Fin (d+1)) x.K) :=
  {A | Bd (mirabolicEntryRadius x N K) A ∧ Bd (fun _ _ => qq x ^ (-N)) A}

theorem mirabolic_mul_mem {n : ℕ} {a b : x.G n} (ha : a ∈ MirabolicSet n) (hb : b ∈ MirabolicSet n) : a * b ∈ MirabolicSet n := fun i j hi => by
  rw [Units.val_mul, mul_apply_of_row_eq_one (fun k => by rw [ha i k hi, Matrix.one_apply])]; exact hb i j hi

theorem pr_inv {n : ℕ} {a : x.G n} (ha : a ∈ MirabolicSet n) : a⁻¹ ∈ MirabolicSet n := fun i j hi => by
  have := mul_apply_of_row_eq_one (A := a.val) (i := i) (fun k => by rw [ha i k hi, Matrix.one_apply]) (a⁻¹).val j
  rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]

def BoundedMirabolicSubgroup (x : LocalCorrespondence.LF) (d : ℕ) {N : ℤ} (hN : 1 ≤ N) (K : ℤ) : Subgroup (x.G (d+1)) where
  carrier := {g | g ∈ MirabolicSet (d+1) ∧ Bd (mirabolicEntryRadius x N K) g.val ∧ Bd (mirabolicEntryRadius x N K) (g⁻¹).val}
  mul_mem' {a b} ha hb := ⟨mirabolic_mul_mem ha.1 hb.1, by
    rw [Units.val_mul]; exact bd_mul (fun i j => (zero_lt_rP N K i j).le) (entryRadius_mul_le hN K) ha.2.1 hb.2.1, by
    rw [_root_.mul_inv_rev, Units.val_mul]; exact bd_mul (fun i j => (zero_lt_rP N K i j).le) (entryRadius_mul_le hN K) hb.2.2 ha.2.2⟩
  one_mem' := ⟨fun i j _ => by simp [Matrix.one_apply], by
    simpa using bd_one (K := x.K) (fun i j => (zero_lt_rP (x := x) N K i j).le), by
    simpa using bd_one (K := x.K) (fun i j => (zero_lt_rP (x := x) N K i j).le)⟩
  inv_mem' {a} ha := ⟨pr_inv ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

theorem mem_compactMirabolic_iff {N : ℤ} (hN : 1 ≤ N) (K : ℤ) (g : x.G (d+1)) :
    g ∈ BoundedMirabolicSubgroup x d hN K ↔ g ∈ MirabolicSet (d+1) ∧ Bd (mirabolicEntryRadius x N K) g.val ∧ Bd (mirabolicEntryRadius x N K) (g⁻¹).val := Iff.rfl

theorem mem_compactMirabolic_of_entryBound {N : ℤ} (hN : 1 ≤ N) (K : ℤ) (g : x.G (d+1)) (h1 : g ∈ MirabolicSet (d+1)) (h2 : Bd (mirabolicEntryRadius x N K) g.val) :
    g ∈ BoundedMirabolicSubgroup x d hN K := ⟨h1, h2, entryBound_inv hN K h2 (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])⟩

theorem bd_set (r : Fin (d+1) → Fin (d+1) → ℝ) : {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K | Bd r A} =
    ⋂ i, ⋂ j, (fun A : Matrix (Fin (d+1)) (Fin (d+1)) x.K => A i j) ⁻¹'
      Metric.closedBall ((1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) i j) (r i j) := by
  ext A; simp [Bd, dist_eq_norm, Matrix.sub_apply]

theorem isOpen_bd (r : Fin (d+1) → Fin (d+1) → ℝ) (hr : ∀ i j, 0 < r i j) :
    IsOpen {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K | Bd r A} := by
  rw [bd_set]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ (hr i j).ne').preimage (continuous_id.matrix_elem i j)

theorem isCompact_bd (r : Fin (d+1) → Fin (d+1) → ℝ) :
    IsCompact {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K | Bd r A} := by
  have : {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K | Bd r A} = Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
      Metric.closedBall ((1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) i j) (r i j) := by
    ext A; constructor
    · intro h i _ j _; simpa [Metric.mem_closedBall, dist_eq_norm] using h i j
    · intro h i j; simpa [Metric.mem_closedBall, dist_eq_norm] using h i trivial j trivial
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _

theorem isClosed_lastRow_eq_one : IsClosed {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K |
    ∀ i j : Fin (d+1), i.val + 1 = d + 1 → A i j = if i = j then 1 else 0} := by
  have e : {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K |
      ∀ i j : Fin (d+1), i.val + 1 = d + 1 → A i j = if i = j then 1 else 0} =
      ⋂ i : Fin (d+1), ⋂ j : Fin (d+1), ⋂ _ : i.val + 1 = d + 1,
        {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K | A i j = if i = j then 1 else 0} := by
    ext A; simp
  rw [e]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  show Continuous fun A : Matrix (Fin (d+1)) (Fin (d+1)) x.K => A i j
  exact continuous_id.matrix_elem i j

theorem isCompact_compactMirabolic {N : ℤ} (hN : 1 ≤ N) (K : ℤ) : IsCompact (BoundedMirabolicSubgroup x d hN K : Set (x.G (d+1))) := by
  have hC := isCompact_bd (x := x) (d := d) (mirabolicEntryRadius x N K)
  have hC1 := hC.inter_right (isClosed_lastRow_eq_one (x := x) (d := d))
  have hK := hC1.prod (hC.image MulOpposite.continuous_op)
  have e : (BoundedMirabolicSubgroup x d hN K : Set (x.G (d+1))) = Units.embedProduct _ ⁻¹' (({A | Bd (mirabolicEntryRadius x N K) A} ∩
      {A : Matrix (Fin (d+1)) (Fin (d+1)) x.K | ∀ i j : Fin (d+1), i.val + 1 = d + 1 → A i j = if i = j then 1 else 0}) ×ˢ
      (MulOpposite.op '' {A | Bd (mirabolicEntryRadius x N K) A})) := by
    ext g
    simp only [SetLike.mem_coe, mem_compactMirabolic_iff, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_image, MulOpposite.op_inj, exists_eq_right]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩
  rw [e]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hK

theorem exists_isOpen_compactMirabolic_eq_inter {N : ℤ} (hN : 1 ≤ N) (K : ℤ) : ∃ O : Set (x.G (d+1)), IsOpen O ∧
    (BoundedMirabolicSubgroup x d hN K : Set (x.G (d+1))) = O ∩ MirabolicSet (d+1) := by
  refine ⟨{g | Bd (mirabolicEntryRadius x N K) g.val ∧ Bd (mirabolicEntryRadius x N K) (g⁻¹).val}, ?_, ?_⟩
  · exact ((isOpen_bd _ (zero_lt_rP N K)).preimage Units.continuous_val).inter
      ((isOpen_bd _ (zero_lt_rP N K)).preimage Units.continuous_coe_inv)
  · ext g; simp only [SetLike.mem_coe, mem_compactMirabolic_iff, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto

theorem v0_nhds (N K : ℤ) : V0 x d N K ∈ 𝓝 (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) := by
  refine ((isOpen_bd _ (zero_lt_rP N K)).inter (isOpen_bd _ fun _ _ => eps_pos N)).mem_nhds ⟨?_, ?_⟩
  · exact bd_one fun i j => (zero_lt_rP N K i j).le
  · exact bd_one fun _ _ => (eps_pos N).le

theorem v0_compact (N K : ℤ) : IsCompact (V0 x d N K) :=
  (isCompact_bd _).inter_right (isCompact_bd _).isClosed

theorem v0_mul {N : ℤ} (hN : 1 ≤ N) (K : ℤ) : ∀ p ∈ V0 x d N K, ∀ q ∈ V0 x d N K, p * q ∈ V0 x d N K :=
  fun p hp q hq => ⟨bd_mul (fun i j => (zero_lt_rP N K i j).le) (entryRadius_mul_le hN K) hp.1 hq.1,
    bd_mul (fun _ _ => (eps_pos N).le) (fun _ _ _ => by
      have := eps_lt (x := x) hN; have := eps_pos (x := x) N; nlinarith) hp.2 hq.2⟩

theorem genericCharacter_eq (ψ : AddChar x.K Circle) {n : ℕ} (g : x.G n) : superdiagonalCharacterValue ψ g = (ψ (sd g.val) : ℂ) := rfl

theorem continuous_genericCharacter₂ (ψ : AddChar x.K Circle) (hψ : Continuous ψ) {n : ℕ} : Continuous (superdiagonalCharacterValue (x := x) ψ (n := n)) := by
  unfold superdiagonalCharacterValue
  refine continuous_subtype_val.comp (hψ.comp (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_))
  split_ifs
  · exact Units.continuous_val.matrix_elem i j
  · exact continuous_const

theorem norm_genericCharacter (ψ : AddChar x.K Circle) {n : ℕ} (g : x.G n) : ‖superdiagonalCharacterValue ψ g‖ = 1 := Circle.norm_coe _

theorem genericCharacter_ne_zero (ψ : AddChar x.K Circle) {n : ℕ} (g : x.G n) : superdiagonalCharacterValue ψ g ≠ 0 := by
  intro h; have := norm_genericCharacter ψ g; rw [h, norm_zero] at this; exact zero_ne_one this

theorem sd_bound {n : ℕ} {c : ℤ} (A : Matrix (Fin n) (Fin n) x.K)
    (h : ∀ a b : Fin n, a.val + 1 = b.val → ‖A a b‖ ≤ qq x ^ c) : ‖sd A‖ ≤ qq x ^ c := by
  have hc := zpow_pos (residueCard_pos₁₀ x) c
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc.le fun a _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc.le fun b _ => ?_
  split_ifs with hab
  · exact h a b hab
  · simpa using hc.le

theorem genericCharacter_mul_of_mem_compactMirabolic (ψ : AddChar x.K Circle) {c N K : ℤ} (hN : 1 ≤ N) (hK : K = c + 2 * N)
    (htriv : ∀ z : x.K, ‖z‖ ≤ qq x ^ c → ψ z = 1) :
    ∀ p ∈ BoundedMirabolicSubgroup x d hN K, ∀ q ∈ BoundedMirabolicSubgroup x d hN K, superdiagonalCharacterValue ψ (p * q) = superdiagonalCharacterValue ψ p * superdiagonalCharacterValue ψ q := by
  intro p hp q hq
  have e : p.val * q.val = p.val + ((q.val - 1) + (p.val - 1) * (q.val - 1)) := by noncomm_ring
  have eq : sd q.val = sd (q.val - 1) := by
    conv_lhs => rw [show q.val = 1 + (q.val - 1) by abel]
    exact sd_one_add _
  have hJ : ψ (sd ((p.val - 1) * (q.val - 1))) = 1 := by
    apply htriv
    apply sd_bound
    intro a b hab
    show ‖∑ l, (p.val - 1) a l * (q.val - 1) l b‖ ≤ _
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos (residueCard_pos₁₀ x) c).le fun l _ => ?_
    rw [norm_mul]
    calc ‖(p.val - 1) a l‖ * ‖(q.val - 1) l b‖ ≤ mirabolicEntryRadius x N K a l * mirabolicEntryRadius x N K l b :=
          mul_le_mul (hp.2.1 a l) (hq.2.1 l b) (norm_nonneg _) (zero_lt_rP N K a l).le
      _ = qq x ^ c := by
          rw [rP_mul_rP_eq_zpow]; congr 1
          have : (b : ℤ) - a = 1 := by omega
          rw [this, hK]; ring
  rw [genericCharacter_eq, genericCharacter_eq, genericCharacter_eq, Units.val_mul, e, sd_add, sd_add, ← eq, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, hJ, mul_one]
  push_cast; ring

theorem genericCharacter_eq_one_of_mem_nhd (ψ : AddChar x.K Circle) {c N K : ℤ} (hNc : -N ≤ c)
    (htriv : ∀ z : x.K, ‖z‖ ≤ qq x ^ c → ψ z = 1) (κ : x.G (d+1)) (hκ : κ.val ∈ V0 x d N K) :
    superdiagonalCharacterValue ψ κ = 1 := by
  rw [genericCharacter_eq, show κ.val = 1 + (κ.val - 1) by abel, sd_one_add, htriv]
  · simp
  · exact sd_bound _ fun a b _ => (hκ.2 a b).trans (zpow_le_zpow_right₀ (one_lt_residueCard₁₅ x).le hNc)

theorem ann {ψ : AddChar x.K Circle} {c : ℤ} (h0 : ∃ z : x.K, ‖z‖ ≤ qq x ^ (c+1) ∧ ψ z ≠ 1) (a : x.K) (m : ℤ)
    (h : ∀ t : x.K, ‖t‖ ≤ qq x ^ m → ψ (a * t) = 1) : ‖a‖ ≤ qq x ^ (c - m) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨z, hz, hz1⟩ := h0
  have ha : a ≠ 0 := by
    rintro rfl; rw [norm_zero] at hlt; exact absurd hlt (not_lt.2 (zpow_pos (residueCard_pos₁₀ x) _).le)
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (v := x.v) ha
  have hk' : c - m < k := by rw [hk] at hlt; exact (zpow_lt_zpow_iff_right₀ (one_lt_residueCard₁₅ x)).1 hlt
  apply hz1
  have : a * (z / a) = z := by field_simp
  rw [← this]; apply h
  rw [norm_div, hk, div_le_iff₀ (zpow_pos (residueCard_pos₁₀ x) k), ← zpow_add₀ (residueCard_pos₁₀ x).ne']
  exact hz.trans (zpow_le_zpow_right₀ (one_lt_residueCard₁₅ x).le (by omega))

end ArtinGaloisProofs.CompactMirabolicTopology
