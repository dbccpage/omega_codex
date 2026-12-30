import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SatakeExpansions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertWhittakerFunction
noncomputable section
namespace ArtinSoluble.X.OutI
open Matrix ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.SatM Filter Topology
section bd
variable {x : LocalCorrespondence.LF} {α β γ : Type} {r s : ℝ} {N a : ℕ}

theorem one_lt_q (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v

def Bd (M : Matrix α β x.K) (r : ℝ) : Prop := ∀ i j, ‖M i j‖ ≤ r
theorem Bd.mono {M : Matrix α β x.K} (h : Bd M r) (l : r ≤ s) : Bd M s := fun i j => (h i j).trans l
theorem Bd.mul [Fintype α] {A B : Matrix α α x.K} (hA : Bd A r) (hB : Bd B s) : Bd (A * B) (r * s) := fun i j =>
  SymplecticTransfer.norm_sum_le_of_le_local _ _ (mul_nonneg ((norm_nonneg _).trans (hA i j)) ((norm_nonneg _).trans (hB i j)))
    fun t _ => norm_mul_le_of_le (hA i t) (hB t j)
theorem Bd.one [DecidableEq α] : Bd (1 : Matrix α α x.K) 1 := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem Bd.of_sub [DecidableEq α] {A : Matrix α α x.K} (h : Bd (A - 1) 1) : Bd A 1 := fun i j => by
  simpa using SymplecticTransfer.norm_add_le_of_le_local (h i j) (Bd.one (x := x) i j)

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
theorem Bd.det {A : Matrix α α x.K} (hA : Bd A r) (hr : 0 ≤ r) : ‖A.det‖ ≤ r ^ Fintype.card α := by
  rw [det_apply]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (by positivity) fun σ _ => ?_
  rw [norm_units_zsmul, norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _).trans (by simp)

theorem Bd.inv {A : Matrix α α x.K} (hA : Bd A 1) : Bd A⁻¹ ‖A.det‖⁻¹ := fun i j => by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, adjugate_apply]
  refine mul_le_of_le_one_right (by positivity) ((Bd.det (x := x) (fun a b => ?_) zero_le_one).trans (one_pow _).le)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [hA a b]

theorem Bd.minor {A : Matrix α α x.K} {B : Matrix α β x.K} {C : Matrix β α x.K} (hA : Bd A r) (hB : Bd B r) (hC : Bd C r)
    (hr : 0 ≤ r) (hu : IsUnit A.det) : ‖(C * A⁻¹ * B).det‖ ≤ r ^ (Fintype.card α + Fintype.card β) * ‖A.det‖⁻¹ := by
  let _ := invertibleOfIsUnitDet A hu
  have h : Bd (fromBlocks A B C 0) r := by
    rintro (i | i) (j | j)
    exacts [hA i j, hB i j, hC i j, by simpa using hr]
  have := h.det hr
  rw [det_fromBlocks₁₁, zero_sub, det_neg, invOf_eq_nonsing_inv] at this
  rw [le_mul_inv_iff₀ (norm_pos_iff.2 hu.ne_zero), mul_comm]
  simpa using this

theorem eventually_bd (A : Matrix α α x.K) : ∀ᶠ τ : ℕ in atTop, Bd A ((x.q : ℝ) ^ τ) :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (tendsto_pow_atTop_atTop_of_one_lt (one_lt_q x)).eventually_ge_atTop _

theorem Bd.det_eq {A B : Matrix α α x.K} (hA : Bd A 1) (hB : Bd B 1) (h : A * B = 1) : ‖A.det‖ = 1 := by
  have h1 := hA.det zero_le_one
  have h2 := hB.det zero_le_one
  rw [one_pow] at h1 h2
  have : ‖A.det‖ * ‖B.det‖ = 1 := by rw [← norm_mul, ← det_mul, h, det_one, norm_one]
  nlinarith [norm_nonneg A.det]

theorem entryBound_of_mem_maximalCompact {g : x.G N} (h : g ∈ RamanujanSelberg.KO x.v N) : Bd g.val 1 := by
  obtain ⟨g, rfl⟩ := h
  exact fun i j => Valued.toNormedField.norm_le_one_iff.2 (g.val i j).2
theorem norm_det_of_mem_maximalCompact₃ {g : x.G N} (h : g ∈ RamanujanSelberg.KO x.v N) : ‖g.val.det‖ = 1 := (entryBound_of_mem_maximalCompact h).det_eq (entryBound_of_mem_maximalCompact (inv_mem h)) g.mul_inv

theorem eventually_congruent_one_nhds (x : LocalCorrespondence.LF) (N a : ℕ) : ∀ᶠ g in 𝓝 (1 : Matrix (Fin N) (Fin N) x.K), IsPrincipalCongruent g a := by
  have hq := one_lt_q x
  have h1 : ∀ᶠ g in 𝓝 (1 : Matrix (Fin N) (Fin N) x.K), Bd (g - 1) ((x.q : ℝ) ^ (-(a : ℤ))) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_id.matrix_elem i j).tendsto 1)).eventually_le_const (by positivity)
  have h2 := (continuous_id.matrix_det.tendsto (1 : Matrix (Fin N) (Fin N) x.K)).eventually_mem
    ((IsUltrametricDist.isOpen_sphere (0 : x.K) one_ne_zero).mem_nhds (by simp))
  filter_upwards [h1, h2] with g h1 h2
  exact ⟨(h1.mono (zpow_le_one_of_nonpos₀ hq.le (by simp))).of_sub, by simpa using h2, h1⟩

theorem congruent_one_upperLeftBlockEmbed {r : ℕ} (hr : r ≤ N) {u : Matrix (Fin r) (Fin r) x.K} (hu : IsPrincipalCongruent u a) : IsPrincipalCongruent (upperLeftBlockEmbed N u) a := by
  refine ⟨fun i j => ?_, ?_, fun i j => ?_⟩
  · simp only [upperLeftBlockEmbed, of_apply]; split_ifs <;> simp [hu.1]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have : (upperLeftBlockEmbed (r + d) u).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks u 0 0 1 := by
      refine Matrix.ext ?_
      rintro (i | i) (j | j) <;> simp [upperLeftBlockEmbed, Matrix.one_apply, Fin.ext_iff] <;> omega
    rw [← det_submatrix_equiv_self finSumFinEquiv, this]
    simpa using hu.2.1
  · by_cases h : i.val < r ∧ j.val < r
    · simpa [upperLeftBlockEmbed, h, Matrix.one_apply, Fin.ext_iff] using hu.2.2 ⟨i, h.1⟩ ⟨j, h.2⟩
    · simp [upperLeftBlockEmbed, h, Matrix.one_apply]
end bd

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem out_orbit {H : Type} [Group H] {K : Subgroup H} {h : H} {y : H ⧸ K} (hy : y ∈ MulAction.orbit K (h : H ⧸ K)) :
    ∃ a ∈ K, ∃ b ∈ K, y.out = a * h * b := by
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K (a.1 * h)
  exact ⟨a, a.2, b, b.2, hb⟩

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

theorem flat_list (l : List (GL (Fin N) (w.adicCompletion k))) (hl : ∀ h ∈ l, Bd (x := LocalCorrespondence.lf w) h.val 1 ∧
      (MulAction.orbit (RamanujanSelberg.KO w N) (h : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → GL (Fin N) (w.adicCompletion k)),
      (Nat.card ι : ℝ) = (l.map fun h => (cosetCountInDoubleCoset w h : ℝ)).prod ∧
      (∀ i, Bd (x := LocalCorrespondence.lf w) (g i).val 1 ∧ ‖(g i).val.det‖⁻¹ = (l.map fun h => ‖h.val.det‖⁻¹).prod) ∧
      ∀ F y, l.foldr (fun h F => hkLoc w h F) F y = ∑ i, F (y * g i) := by
  induction l with
  | nil => exact ⟨Unit, inferInstance, fun _ => 1, by simp, fun _ => ⟨Bd.one, by simp⟩, by simp⟩
  | cons h l ih =>
    obtain ⟨⟨hb, hf⟩, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨ι, _, g, h1, h2, h3⟩ := ih hl
    have := hf.fintype
    refine ⟨MulAction.orbit (RamanujanSelberg.KO w N) (h : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N) × ι, inferInstance,
      fun p => p.1.1.out * g p.2, ?_, fun p => ?_, fun F y => ?_⟩
    · rw [Nat.card_prod, Nat.cast_mul, h1, List.map_cons, List.prod_cons, Nat.card_coe_set_eq]; rfl
    · obtain ⟨a, ha, b, hb', e⟩ := out_orbit p.1.2
      simp only [e, Units.val_mul]
      refine ⟨((((entryBound_of_mem_maximalCompact (x := LocalCorrespondence.lf w) ha).mul hb).mul (entryBound_of_mem_maximalCompact hb')).mul (h2 _).1).mono (by simp), ?_⟩
      have e1 : ‖a.val.det‖ = 1 := norm_det_of_mem_maximalCompact₃ (x := LocalCorrespondence.lf w) ha
      have e2 : ‖b.val.det‖ = 1 := norm_det_of_mem_maximalCompact₃ (x := LocalCorrespondence.lf w) hb'
      simp only [det_mul, norm_mul, e1, e2, one_mul, mul_one, mul_inv, (h2 _).2, List.map_cons, List.prod_cons]
    · rw [List.foldr_cons, hkLoc, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
      simp only [h3, mul_assoc]

theorem flat {n O J : ℕ} {ν} {cc : Fin J → ℂ} {l} (h : IsBoundedHeckeData w n O ν cc l) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (g : ι → GL (Fin (2 * n + 1)) (w.adicCompletion k)),
      ∑ i, ‖a i‖ ≤ (locLen (LocalCorrespondence.lf w).q ν : ℝ) ^ O ∧
      (∀ i, Bd (x := LocalCorrespondence.lf w) (g i).val 1 ∧ ‖(g i).val.det‖⁻¹ ≤ locLen (LocalCorrespondence.lf w).q ν) ∧
      ∀ F y, ∑ j, cc j * (l j).foldr (fun h F => hkLoc w h F) F y = ∑ i, a i * F (y * g i) := by
  choose ι hι g h1 h2 h3 using fun j => flat_list (l j) (h.1 j)
  refine ⟨Σ j, ι j, inferInstance, fun p => cc p.1, fun p => g p.1 p.2, le_of_eq_of_le ?_ h.2.2,
    fun p => ⟨(h2 _ _).1, (h2 _ _).2.trans_le (h.2.1 _)⟩, fun F y => ?_⟩
  · simp [Fintype.sum_sigma, ← h1, mul_comm]
  · simp only [h3, Fintype.sum_sigma, Finset.mul_sum]

theorem fold_eigen {F lam : GL (Fin N) (w.adicCompletion k) → ℂ} (h : ∀ g y, hkLoc w g F y = lam g * F y)
    (l : List (GL (Fin N) (w.adicCompletion k))) (y) : l.foldr (fun h F => hkLoc w h F) F y = (l.map lam).prod * F y := by
  induction l generalizing y with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm (lam g), mul_assoc, ← h, List.foldr_cons, hkLoc, hkLoc]
    simp only [ih, mul_finsum_mem]

end ArtinSoluble.X.OutI
