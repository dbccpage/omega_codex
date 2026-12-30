import Gln.Functoriality.SmallRank.Adeles.WeightedCovolume.SiegelSet
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.GeneralLinearFiniteVolume
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanDiagonalIntegration
open LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals
open LocalHarmonicAnalysis
open LocalHarmonicAnalysis.Red hiding aT aT_add aT_cont eU ρL ρL_eq
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : LocalHarmonicAnalysis.FlathNumberField.AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
variable (D j) in
structure IsClosedEmbeddingOntoKernel : Prop where
  emb : IsClosedEmbedding j
  rng : ∀ g, D.LogDet₂ g = 0 → ∃ h, j h = g
def IsClosedEmbeddingOntoKernel.mk1 (X : IsClosedEmbeddingOntoKernel D j) (g : GL ι (R × B)) (h : D.LogDet₂ g = 0) : H := (X.rng g h).choose
theorem IsClosedEmbeddingOntoKernel.j_mk (X : IsClosedEmbeddingOntoKernel D j) (g h) : j (X.mk1 g h) = g := (X.rng g h).choose_spec
theorem IsClosedEmbeddingOntoKernel.mk_cont (X : IsClosedEmbeddingOntoKernel D j) {Y : Type} [TopologicalSpace Y] {f : Y → GL ι (R × B)} (c : Continuous f)
    (h : ∀ y, D.LogDet₂ (f y) = 0) :
    Continuous fun y => X.mk1 (f y) (h y) := X.emb.isInducing.continuous_iff.2 (c.congr fun y => (X.j_mk _ _).symm)
theorem weighted_covolume_lt_top [Nontrivial ι] (X : IsClosedEmbeddingOntoKernel D j) (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {ω : Set (GL ι (R × B))} {E : Set (ι → (R × B)ˣ)} {c r : ℝ}
    (h1 : IsCompact ω) (h2 : IsCompact E) (h3 : ∀ u ∈ ω, IsUpperUnitriangularGL u)
    (h4 : ∀ g : H, ∃ γ ∈ Γ, ∃ u ∈ ω, ∃ t, ∃ d ∈ E, ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧
      j (γ * g) = u * aT t * (dU d * k)) (f : H → ℝ≥0∞)
    (hf : ∀ Z : Set H, IsCompact Z → ∃ M : ℝ, ∀ (t : ι → ℝ) (a z g γ : H),
      j a = aT (t - fun _ => (∑ i, t i) / Fintype.card ι) → z ∈ Z → γ ∈ Γ → γ * g = a * z →
      f g ≤ ENNReal.ofReal (M * Real.exp ((Fintype.card ι : ℝ)⁻¹ / 2 * ∑ i, |t i|))) :
    ∫⁻ x in S, f x ∂μ < ⊤ := by
  have pc := fun {S} => X.emb.isCompact_preimage (K := S)
  have hY := (h2.image continuous_dU).mul P.cpt
  have hB : IsCompact (univ.pi fun _ : ι => Icc (-r) r) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, ha⟩ := Finite.exists_min (id : ι → ι)
  obtain ⟨b, hb⟩ := Finite.exists_max (id : ι → ι)
  have hab : a < b := lt_of_le_of_ne (ha b) fun e => by
    obtain ⟨x, y, h⟩ := exists_pair_ne ι
    exact h ((le_antisymm (hb x) (e ▸ ha x)).trans (le_antisymm (hb y) (e ▸ ha y)).symm)
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  have hC : IsCompact (⋃ i, ⋃ j, (fun u : GL ι (R × B) => u.val i j) '' ω) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => h1.image (gl_entry_cont i j)
  obtain ⟨K, k1, l1⟩ := cpt_GL (ι := ι) (((D.box_cpt (Real.exp c)).mul hC).insert 0)
  obtain ⟨B', hB'⟩ := h1.bddAbove_image (f := fun u => ‖D.χ' (u.val a b)‖)
    (χ_cont.comp (gl_entry_cont a b)).norm.continuousOn
  let q : ℝ → R × B := fun s => (algebraMap ℝ R s, 0)
  let x' : ℝ → GL ι (R × B) := fun s => ⟨transvection a b (q s), transvection a b (-q s),
    by rw [transvection_mul_transvection_same _ _ hab.ne]; simp, by rw [transvection_mul_transvection_same _ _ hab.ne]; simp⟩
  have tc : Continuous fun s : R × B => transvection a b s := continuous_matrix fun i j => by
    simp only [transvection, Matrix.add_apply, single, of_apply]; split_ifs <;> fun_prop
  have rc : Continuous q := by fun_prop
  have xc : Continuous x' := Units.continuous_iff.2 ⟨tc.comp rc, tc.comp rc.neg⟩
  have x0 : ∀ s, D.LogDet₂ (x' s) = 0 := fun s => D.Ld_eq_zero_of_det_eq_one (det_transvection_of_ne a b hab.ne _)
  have xr : ∀ s, ρL D j (X.mk1 (x' s) (x0 s)) = rl (transvection a b (s : ℂ)) := fun s => by
    rw [ρL_eq, X.j_mk]
    congr 1
    ext i j
    have : D.χ' (q s) = s := D.χ.commutes _
    simp only [x', transvection, Matrix.map_apply, Matrix.add_apply, map_add, single, of_apply, one_apply,
      apply_ite D.χ', map_one, map_zero, this]
  have n0 : (0 : ℝ) < Fintype.card ι := by positivity
  have n1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let mn : (ι → ℝ) → ι → ℝ := fun t _ => (∑ i, t i) / Fintype.card ι
  have A0 : ∀ t, D.LogDet₂ (aT (t - mn t)) = 0 := fun t => by
    rw [D.Ld_aT_eq_mul_sum]; simp [mn, Finset.sum_sub_distrib]; right; field_simp; ring
  have ad : ∀ t : ι → ℝ, (aT t : GL ι (R × B)).val.map D.χ' = diagonal fun i => (Real.exp (t i) : ℂ) := fun t => by
    simp only [aT, dU, diagonal_map (map_zero D.χ'), eU, χ_e]
  have hQc : IsCompact (j ⁻¹' (K ∩ (Units.val ⁻¹' {M : Matrix ι ι (R × B) | Rad wt M}))) :=
    pc (k1.inter_right ((rad_closed wt).preimage Units.continuous_val))
  have hYc := pc ((hB.image aT_cont).mul hY)
  obtain ⟨M, hM⟩ := hf _ (hQc.mul hYc)
  refine lint_fin μ (ρ := ρL D j) (wt := fun a => wt a.1) ?_ hQc
    hYc ?_ ?_ (x := fun s => X.mk1 (x' s) (x0 s)) (X.mk_cont xc _)
    (fun s => ?_) (a := (a, 0)) (b := (b, 0)) (fun s M h => ?_) (A := fun t => X.mk1 _ (A0 t))
    (X.mk_cont (aT_cont.comp (by fun_prop)) _) (fun s t => X.emb.injective ?_) (fun t => ?_) hS
    (C := |B'| * Real.exp (2 * c + r)) (k := (Fintype.card ι : ℝ)⁻¹) (M := M) (by positivity) f fun g => ?_
  · exact continuous_rl.comp ((Units.continuous_val.comp X.emb.continuous).matrix_map χ_cont)
  · exact fun u h => by rw [ρL_eq]; exact rad_rl (Rad.map h.2 _)
  · rintro y ⟨_, ⟨t, -, rfl⟩, _, ⟨_, ⟨d, -, rfl⟩, k, hk, rfl⟩, e⟩
    rw [ρL_eq, ← e, ← rl_conjTranspose, ← map_mul]
    simp only [Units.val_mul, Matrix.map_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k.val.map _), P.uni k hk, ad]
    simp only [dU, diagonal_map (map_zero D.χ'), diagonal_conjTranspose, Matrix.one_mul, diagonal_mul_diagonal]
    refine (congrArg (fun f => (rl (Matrix.diagonal f)).IsDiag) (funext fun i => ?_)).mpr
      (isDiag_rl_diagonal fun i => Real.exp (t i) ^ 2 * Complex.normSq (D.χ' (d i).val))
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    push_cast; rw [← Complex.mul_conj]; ring
  · rw [xr]
    refine rad_rl fun i j h => ?_
    rw [transvection, Matrix.add_apply, single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact (hw hab).not_ge h
  · rw [xr, mul_apply, Fintype.sum_prod_type, Finset.sum_eq_add a b hab.ne _ (by simp) (by simp)]
    · simp [rl_apply₂, transvection, lm, hab.ne, hab.ne', h (b, 0) (b, 0) le_rfl, add_comm]
    · intro c _ hc
      simp [rl_apply₂, transvection, hc.1.symm, hc.2.symm]
  · rw [map_mul, X.j_mk, X.j_mk, X.j_mk, ← aT_add]; congr 1; funext i; simp [mn, Finset.sum_add_distrib]; ring
  · rw [ρL_eq, X.j_mk, ad]; exact isDiag_rl_diagonal _
  obtain ⟨γ, hγ, u, hu, t, d, hd, k, hk, ht, hR, e⟩ := h4 g
  have ent : ∀ i j, ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val i j = eA (t j - t i) * u.val i j := fun i j => by
    rw [aT_conj]; simp [mn]
  have ru : Rad wt ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val := fun i j h => by
    rw [ent, (isUpperUnitriangular_iff_rad hw).1 (h3 u hu) i j h, one_apply]
    split_ifs with o
    · simp [o, LocalHarmonicAnalysis.FlathNumberField.e_zero]
    · simp
  have u0 := D.Ld_eq_zero_of_det_eq_one ru.det
  have m1 : |(∑ i, t i) / Fintype.card ι| ≤ r := by
    rw [abs_div, abs_of_pos n0]; exact (div_le_self (abs_nonneg _) n1).trans hR
  have e2 : γ * g = X.mk1 _ (A0 t) * X.mk1 _ u0 * ((X.mk1 _ (A0 t) * X.mk1 _ u0)⁻¹ * (γ * g)) := by group
  have mQ : X.mk1 _ u0 ∈ j ⁻¹' (K ∩ (Units.val ⁻¹' {M : Matrix ι ι (R × B) | Rad wt M})) := by
    rw [mem_preimage, X.j_mk]
    refine ⟨l1 _ ru.det fun i j => ?_, ru⟩
    rw [ent]
    rcases le_or_gt i j with o | o
    · refine .inr ⟨_, ⟨?_, one_mem _⟩, _, mem_iUnion₂.2 ⟨i, j, u, hu, rfl⟩, rfl⟩
      simpa [LocalHarmonicAnalysis.FlathNumberField.eA] using by linarith [ht i j o]
    · rw [h3 u hu i j o.le, one_apply_ne o.ne', mul_zero]; exact .inl rfl
  have mY : (X.mk1 _ (A0 t) * X.mk1 _ u0)⁻¹ * (γ * g) ∈ j ⁻¹' ((fun t => aT t) '' (univ.pi fun _ : ι => Icc (-r) r) * ((dU '' E) * (P.K : Set (GL ι (R × B))))) := by
    refine ⟨aT (mn t), ⟨mn t, fun i _ => abs_le.1 m1, rfl⟩, _, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, ?_⟩
    have : (aT t : GL ι (R × B)) = aT (t - mn t) * aT (mn t) := by rw [← aT_add, sub_add_cancel]
    rw [map_mul j _ (γ * g), map_inv, map_mul j (X.mk1 _ _), X.j_mk, X.j_mk, e, this]; group
  refine ⟨γ, hγ, t, X.mk1 _ u0, mQ, _, mY, e2, ?_, ?_⟩
  · rw [ρL_eq, X.j_mk, rl_apply₂, Matrix.map_apply, ent, map_mul, χ_e]
    refine le_trans (Complex.abs_re_le_norm _) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul ((hB' ⟨u, hu, rfl⟩).trans (le_abs_self B')) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have k1 : ∀ i j, t i - t j ≤ t a - t b + 2 * c := fun i j => by linarith [ht a i (ha i), ht j b (hb j)]
    have k2 : ∀ i, |t i| ≤ t a - t b + 2 * c + r := fun i => by
      have p1 := Finset.sum_le_card_nsmul Finset.univ (fun j => t i - t j) _ fun j _ => k1 i j
      have p2 := Finset.sum_le_card_nsmul Finset.univ (fun j => t j - t i) _ fun j _ => k1 j i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at p1 p2
      obtain ⟨q1, q2⟩ := abs_le.1 m1
      rw [le_div_iff₀ n0] at q1
      rw [div_le_iff₀ n0] at q2
      exact abs_le.2 ⟨le_of_mul_le_mul_left (by nlinarith) n0, le_of_mul_le_mul_left (by nlinarith) n0⟩
    have p := Finset.sum_le_card_nsmul Finset.univ (fun i => |t i|) _ fun i _ => k2 i
    rw [Finset.card_univ, nsmul_eq_mul, ← inv_mul_le_iff₀ n0] at p
    linarith
  · exact hM t (X.mk1 _ (A0 t)) _ g γ (X.j_mk _ _) ⟨_, mQ, _, mY, rfl⟩ hγ (by rw [e2.trans (mul_assoc _ _ _)]; simp)
end UnitaryTraceFormula.ArchimedeanDiagonalIntegration
