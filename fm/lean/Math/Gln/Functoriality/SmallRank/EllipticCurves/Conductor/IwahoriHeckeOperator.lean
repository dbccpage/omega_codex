import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyGood
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.IwahoriHeckeNewVector
open SymplecticTransfer TotallyRealModularity.FrobeniusRootsBaseChange
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem diagonalPowerOnSet_eq_diag (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) = GT.diag ϖ 1 := by
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, GT.diag]

theorem conj_val (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) (M : TameTaylorWilesSystems.Gv v 2) :
    ((GT.diag ϖ 1)⁻¹ * M * GT.diag ϖ 1 : TameTaylorWilesSystems.Gv v 2).val =
      !![M.val 0 0, ((ϖ⁻¹ : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) * M.val 0 1; (ϖ : TameTaylorWilesSystems.Fv v) * M.val 1 0, M.val 1 1] := by
  rw [Units.val_mul, Units.val_mul]
  conv_lhs => rw [Matrix.eta_fin_two M.val]
  show !![((ϖ⁻¹ : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v), 0; 0, ((1⁻¹ : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)] * _ *
    !![(ϖ : TameTaylorWilesSystems.Fv v), 0; 0, ((1 : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)] = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [inv_one, Units.val_one, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [mul_comm _ (ϖ : TameTaylorWilesSystems.Fv v), ← mul_assoc, Units.mul_inv, one_mul, mul_comm (M.val 1 0)]

theorem norm_lt_of_max {x : v.adicCompletionIntegers F} (hx : x ∈ IsLocalRing.maximalIdeal _) :
    ‖(x : v.adicCompletion F)‖ < 1 := by
  have L := GT.locF F v
  by_contra h
  have h1 : ‖(x : v.adicCompletion F)‖ ≤ 1 := (L.2.2.1 x).1.2 x.2
  have e : ‖(x : v.adicCompletion F)‖ = 1 := le_antisymm h1 (not_lt.1 h)
  have x0 : (x : v.adicCompletion F) ≠ 0 := fun z => by simp [z] at e
  have hi : (x : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := (L.2.2.1 _).1.1 (by rw [norm_inv, e, inv_one])
  exact (IsLocalRing.mem_maximalIdeal _).1 hx ⟨⟨x, ⟨_, hi⟩, Subtype.ext (by simp [x0]), Subtype.ext (by simp [x0])⟩, rfl⟩

theorem conj_diag_mem_iwahori_iff {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} (hϖ : GT.Unif ϖ) {M : TameTaylorWilesSystems.Gv v 2} (hM : M ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) :
    (GT.diag ϖ 1)⁻¹ * M * GT.diag ϖ 1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ↔ ‖M.val 0 1‖ < 1 := by
  obtain ⟨hK, h10⟩ := mem_iwahori_iff₄.1 hM
  obtain ⟨hI, hd⟩ := mem_integralGL_iff_norm_det.1 hK
  have p0 : 0 < ‖(ϖ : TameTaylorWilesSystems.Fv v)‖ := norm_pos_iff.2 ϖ.ne_zero
  have hd' : (((GT.diag ϖ 1)⁻¹ * M * GT.diag ϖ 1 : TameTaylorWilesSystems.Gv v 2).val).det = M.val.det := by
    rw [conj_val, Matrix.det_fin_two_of, Matrix.det_fin_two]
    have := Units.inv_mul ϖ
    linear_combination -(M.val 0 1 * M.val 1 0) * this
  rw [mem_iwahori_iff₄, mem_integralGL_iff_norm_det, hd', conj_val]
  constructor
  · rintro ⟨⟨hI', -⟩, -⟩
    have h := hI' 0 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, norm_mul, Units.val_inv_eq_inv_val, norm_inv] at h
    have : ‖M.val 0 1‖ ≤ ‖(ϖ : TameTaylorWilesSystems.Fv v)‖ := by
      rw [inv_mul_le_iff₀ p0, mul_one] at h; exact h
    exact lt_of_le_of_lt this hϖ.1
  · intro h
    refine ⟨⟨fun i j => ?_, hd⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
      · exact hI 0 0
      · rw [inv_mul_le_iff₀ p0, mul_one]
        exact hϖ.2 _ h
      · exact mul_le_one₀ hϖ.1.le (norm_nonneg _) (hI 1 0)
      · exact hI 1 1
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hϖ.1 (hI 1 0)

def unipotentResidueRep (b : 𝓞 F ⧸ v.asIdeal) : TameTaylorWilesSystems.Gv v 2 := GT.n (algebraMap (𝓞 F) (TameTaylorWilesSystems.Fv v) b.out)

theorem repsOut : GT.Reps fun b : 𝓞 F ⧸ v.asIdeal => algebraMap (𝓞 F) (TameTaylorWilesSystems.Fv v) b.out := by
  have L := (GT.locF F v).2.2.2.1
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  exact L.2

theorem unipotentResidueRep_mem (b : 𝓞 F ⧸ v.asIdeal) : unipotentResidueRep b ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := integralUnipotent_le_iwahori (unipotent_mem_of_norm_le_one (repsOut.1 b))

theorem entry01 (x : TameTaylorWilesSystems.Fv v) (a : TameTaylorWilesSystems.Gv v 2) : ((GT.n x)⁻¹ * a).val 0 1 = a.val 0 1 - x * a.val 1 1 := by
  rw [Units.val_mul]
  show (!![1, -x; 0, 1] * a.val) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem uniq [Fintype (𝓞 F ⧸ v.asIdeal)] {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} (hϖ : GT.Unif ϖ) {a : TameTaylorWilesSystems.Gv v 2} (ha : a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) :
    ∃! r, r ∈ Finset.univ.image unipotentResidueRep ∧ r⁻¹ * a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ∧ (GT.diag ϖ 1)⁻¹ * (r⁻¹ * a) * GT.diag ϖ 1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := by
  have R := repsOut (v := v)
  have u := norm_iwahori_entry_eq_one ha
  have a0 : a.val 1 1 ≠ 0 := fun z => by simp [z] at u
  have hz : ‖a.val 0 1 * (a.val 1 1)⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, u, inv_one, mul_one]; exact (mem_integralGL_iff_norm_det.1 (mem_iwahori_iff₄.1 ha).1).1 0 1
  obtain ⟨b, hb, hu⟩ := R.2 _ hz
  have key : ∀ x : TameTaylorWilesSystems.Fv v, ‖a.val 0 1 - x * a.val 1 1‖ = ‖a.val 0 1 * (a.val 1 1)⁻¹ - x‖ := fun x => by
    rw [show a.val 0 1 - x * a.val 1 1 = a.val 1 1 * (a.val 0 1 * (a.val 1 1)⁻¹ - x) by field_simp, norm_mul, u, one_mul]
  refine ⟨unipotentResidueRep b, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mul_mem (inv_mem (unipotentResidueRep_mem b)) ha,
    (conj_diag_mem_iwahori_iff hϖ (mul_mem (inv_mem (unipotentResidueRep_mem b)) ha)).2 ?_⟩, ?_⟩
  · rw [unipotentResidueRep, entry01, key]; exact hb
  · rintro r ⟨hr, -, hc⟩
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hr
    have h := (conj_diag_mem_iwahori_iff hϖ (mul_mem (inv_mem (unipotentResidueRep_mem b')) ha)).1 hc
    rw [unipotentResidueRep, entry01, key] at h
    rw [hu b' h]

theorem hk_eq [Fintype (𝓞 F ⧸ v.asIdeal)] {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (TameTaylorWilesSystems.Gv v 2) M)
    {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} (hϖ : GT.Unif ϖ) {y : M} (hy : ∀ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2, ρ g y = y) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = ∑ b, ρ (unipotentResidueRep b * GT.diag ϖ 1) y := by
  rw [diagonalPowerOnSet_eq_diag, heckeOperator_eq_sum_representatives ρ _ _ y hy (Finset.univ.image unipotentResidueRep) (fun r hr => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hr; exact unipotentResidueRep_mem b) (fun a ha => uniq hϖ ha)]
  rw [Finset.sum_image]
  intro b _ b' _ e
  have R := repsOut (v := v)
  have e' : algebraMap (𝓞 F) (TameTaylorWilesSystems.Fv v) b.out = algebraMap (𝓞 F) (TameTaylorWilesSystems.Fv v) b'.out := by
    have := congrArg (fun g : TameTaylorWilesSystems.Gv v 2 => g.val 0 1) e
    simpa [unipotentResidueRep, GT.n] using this
  obtain ⟨i, -, hi⟩ := R.2 _ (R.1 b)
  have h2 : ‖algebraMap (𝓞 F) (TameTaylorWilesSystems.Fv v) b.out - algebraMap (𝓞 F) (TameTaylorWilesSystems.Fv v) b'.out‖ < 1 := by
    rw [e', sub_self, norm_zero]; exact one_pos
  exact (hi b (by simp)).trans (hi b' h2).symm

theorem fix_of {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ (TameTaylorWilesSystems.Gv v 2) M} {y : M}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1) : ∀ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2, ρ g y = y := fun g hg => by
  have h := Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 hy g) hg
  simpa [sub_eq_zero] using h

theorem fix_eig {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (TameTaylorWilesSystems.Gv v 2) M) {ϖ0 : (TameTaylorWilesSystems.Fv v)ˣ}
    (h0 : TameTaylorWilesSystems.Unif ϖ0) {y : M} (hy : y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1) {c : ℂ}
    (hk : TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ0 (TameTaylorWilesSystems.firstS 2 1)) y = c • y) :
    TotallyRealModularity.EllipticConductor.FixY (fun g => ρ g) 1 y ∧ TotallyRealModularity.EllipticConductor.IsUOperatorEigenvectorOf (fun g => ρ g) c y := by
  have L := GT.locF F v
  have fx := fix_of hy
  refine ⟨fun k hk => fx _ (mem_iwahori_iff₄.2 ⟨(L.2.2.2.2 _).2 ⟨k, rfl⟩, ?_⟩), fun ϖ hϖ => ?_⟩
  · rw [pow_one] at hk
    exact norm_lt_of_max hk
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have u0 : GT.Unif ϖ0 := (L.2.1 ϖ0).2.2 h0
  have u1 : GT.Unif ϖ := (L.2.1 ϖ).2.2 hϖ
  have n0 := (L.2.1 ϖ0).1.1 u0
  have n1 := (L.2.1 ϖ).1.1 u1
  set u := ϖ0⁻¹ * ϖ with hu
  have nu : ‖(u : TameTaylorWilesSystems.Fv v)‖ = 1 := by
    rw [hu, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, n0, n1, inv_inv, mul_inv_cancel₀]
    exact fun h => (norm_pos_iff.2 ϖ.ne_zero).ne' (by rw [n1, h]; simp)
  have du : GT.diag u 1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := by
    refine mem_iwahori_iff₄.2 ⟨mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [GT.diag, nu]
    · simp [GT.diag, Matrix.det_fin_two, nu]
    · simp [GT.diag]
  have de : GT.diag ϖ 1 = GT.diag ϖ0 1 * GT.diag u 1 := by
    refine Units.ext ?_
    show !![(ϖ : TameTaylorWilesSystems.Fv v), 0; 0, ((1 : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)] =
      !![(ϖ0 : TameTaylorWilesSystems.Fv v), 0; 0, ((1 : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)] * !![(u : TameTaylorWilesSystems.Fv v), 0; 0, ((1 : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)]
    rw [Matrix.mul_fin_two, hu, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    simp
  show ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, ρ (GT.n (algebraMap (𝓞 F) _ b.out) * GT.diag ϖ 1) y = c • y
  rw [finsum_eq_sum_of_fintype, ← hk, hk_eq ρ u0 fx]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [de, ← mul_assoc, map_mul, Module.End.mul_apply, fx _ du]
  rfl
end TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.IwahoriHeckeNewVector
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorSteinbergCase
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas SymmetricPowerDeduction.Loc TotallyRealModularity.FrobeniusRootsBaseChange TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.IwahoriHeckeNewVector
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)

theorem st_c' (S : SupercuspidalCorrespondenceExists) {y : Pt} (π' : Cusp y.k (Fin 2)) (cc : π'.IsCC (Hecke.one y.k)) (b : BoundedIrreducibleWeilCharacter y.k y.P)
    (hb : IsUnramifiedIrreducible b) (x0 : ℝ) (h : Cusp.par y π' = {((b, 1), x0)}) : ∃ (c : ℂ) (ϖ : (TameTaylorWilesSystems.Fv y.v)ˣ) (u : (π'.loc y.v).Y),
      TameTaylorWilesSystems.Unif ϖ ∧ u ≠ 0 ∧ u ∈ TameTaylorWilesSystems.Iso (π'.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 ∧
      TameTaylorWilesSystems.hkR (π'.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) u = c • u ∧ c ^ 2 = 1 ∧
      ∀ φ, IsFrob y.k y.P φ → b.1 φ * ((y.q : ℝ) : ℂ) ^ (x0 : ℂ) * c = 1 := by
  obtain ⟨a1, -, -, -, -, a6, -⟩ := LocalCoefficients.locF_holds _ 2 π' y.v
  have g : (π'.loc y.v).Good := a1.1
  have := g.2.1
  have R := recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S) y
  have st : IsSt (π'.loc y.v) := ((R.2.1 2 _ two_pos g).1).2 ⟨b, x0, hb, h⟩
  obtain ⟨-, z, q⟩ := st
  obtain ⟨u, u0, iu, hk, hc⟩ := st_U q
  refine ⟨dz z (LocalHarmonicAnalysis.Jac.tG y.v ν2), SymplecticTransfer.unif y.v, u, ?_, u0, iu, hk, ?_, fun φ hφ => ?_⟩
  · exact UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif
  · have e : LocalHarmonicAnalysis.Jac.tG y.v (fun _ : Fin 2 => (1 : ℤ)) = GeneralLinearGroup.scalar _ (SymplecticTransfer.unif y.v) :=
      Units.ext (by simp [LocalHarmonicAnalysis.Jac.uniformizerTorus_val])
    have h4 := (congrArg (fun g => (π'.loc y.v).π g u) e).symm.trans hc
    have h5 := smul_left_injective ℂ u0 ((LinearMap.congr_fun (a6 _ cc (SymplecticTransfer.unif y.v)) u).symm.trans h4)
    have h6 : ((Hecke.one y.k).loc y.v (SymplecticTransfer.unif y.v) : ℂ) = 1 := by
      rw [Hecke.loc_apply]; simp [Hecke.one]
    rw [h6] at h5
    rw [SteinbergAndConvergenceLemmas.dz_tG_eq_prod_norm_cpow, ν2]
    rw [SteinbergAndConvergenceLemmas.dz_tG_eq_prod_norm_cpow] at h5
    simpa [Fin.prod_univ_two, sq] using h5.symm
  · obtain ⟨V, e1, e2, e3⟩ := LocalCoefficients.recUnramifiedTwistSteinberg_of_supercuspidal S y 1 z _ g q
    have hW : φ ∈ y.W := Subgroup.subset_closure hφ
    have d1 : deg y.k y.P φ = 1 := ((LocalCoefficients.wlf.weil.ker y φ hW).2).2 hφ
    have c2 : chP y (Cusp.par y π') = ch V.ρ := (congrArg (chP y) e3).trans (LocalCoefficients.wlf.par.chP y _ V)
    rw [h] at c2
    have q1 := (LocalCoefficients.wlf.weil.phi y).2.2.1
    have q2 := (LocalCoefficients.wlf.weil.phi y).2.2.2
    have qR : (0 : ℝ) < y.q := by exact_mod_cast (by omega : 0 < y.q)
    have hQ : ((y.q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast qR.ne'
    have n1 : ∀ t : ℂ, nrm y.k y.P t φ = ((y.q : ℝ) : ℂ) ^ t := fun t => by simp [nrm, d1]
    have c3 := congrFun c2 φ
    rw [chP_singleton_eq_mul_seg, ch, subgroupExtendByZero_of_mem₂ _ hW, e1] at c3
    simp only [Pi.mul_apply, seg, Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.zero_apply, zero_add,
      trace_diagonal, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, n1, Nat.cast_one, Nat.cast_zero, sub_zero,
      Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one] at c3
    have hs : ∀ a : ℂ, ((y.q : ℝ) : ℂ) ^ (a + 1 / 2) + ((y.q : ℝ) : ℂ) ^ (a + 1 / 2 - 1) =
        ((y.q : ℝ) : ℂ) ^ a * (((y.q : ℝ) : ℂ) ^ (1 / 2 : ℂ) + ((y.q : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) := fun a => by
      rw [Complex.cpow_add _ _ hQ, show a + 1 / 2 - 1 = a + (-1 / 2) by ring, Complex.cpow_add _ _ hQ]; ring
    rw [hs, hs, ← mul_assoc] at c3
    have AB : ((y.q : ℝ) : ℂ) ^ (1 / 2 : ℂ) + ((y.q : ℝ) : ℂ) ^ (-1 / 2 : ℂ) ≠ 0 := by
      have : ((y.q : ℝ) : ℂ) ^ (1 / 2 : ℂ) + ((y.q : ℝ) : ℂ) ^ (-1 / 2 : ℂ) =
          (((y.q : ℝ) ^ (1 / 2 : ℝ) + (y.q : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
        push_cast [Complex.ofReal_cpow qR.le]; rfl
      rw [this]
      exact_mod_cast (add_pos (Real.rpow_pos_of_pos qR _) (Real.rpow_pos_of_pos qR _)).ne'
    have bq : b.1 φ * ((y.q : ℝ) : ℂ) ^ (x0 : ℂ) = ((y.q : ℝ) : ℂ) ^ z := mul_right_cancel₀ AB c3
    have dzc : ((dz z (LocalHarmonicAnalysis.Jac.tG y.v ν2) : ℂˣ) : ℂ) = (((y.q : ℝ)⁻¹ : ℝ) : ℂ) ^ z := by
      rw [dz_tG_eq_prod_norm_cpow]
      simp [ν2, Fin.prod_univ_two, SymplecticTransfer.norm_unif, q2]
      simp [SymplecticTransfer.qv]
    rw [bq, dzc, ← Complex.mul_cpow_ofReal_nonneg qR.le (inv_nonneg.2 qR.le)]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast qR.ne'), Complex.one_cpow]

theorem phi_frob' (x : Pt) : IsFrob x.k x.P (Phi x.k x.P)⁻¹ := by
  have W := LocalCoefficients.wlf.weil
  have hp := W.phi x
  have m : (Phi x.k x.P)⁻¹ ∈ x.W := inv_mem hp.1
  refine ((W.ker x _ m).2).1 ?_
  have := TotallyRealModularity.WeilGroupDegreeSpan.deg_inv (x := x) ⟨_, hp.1⟩
  simp only [Subgroup.coe_inv] at this
  rw [this, hp.2.1]
  rfl

theorem st_case (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (t : ℂ)
    (cc : π.IsCC (Hecke.one k)) {b : BoundedIrreducibleWeilCharacter (ptV k v).k (ptV k v).P} (hb : IsUnramifiedIrreducible b) {x0 : ℝ}
    (h : Cusp.par (ptV k v) π = {((b, 1), x0)})
    (hL : ∀ s, ParameterLFactorInv (Cusp.par (ptV k v) π) s = 1 - t * (TotallyRealModularity.q v : ℂ) ^ (-s)) :
    ∃ y : (π.loc v).Y, y ≠ 0 ∧ FixY (fun g => (π.loc v).π g) 1 y ∧
      IsUOperatorEigenvectorOf (fun g => (π.loc v).π g) ((√(TotallyRealModularity.q v : ℝ) : ℝ) * t) y := by
  obtain ⟨c, ϖ, u, hϖ, u0, iu, hk, -, hc⟩ := st_c' S (y := ptV k v) π cc b hb x0 h
  obtain ⟨fY, eY⟩ := fix_eig (π.loc v).π hϖ iu hk
  refine ⟨u, u0, fY, ?_⟩
  suffices key : ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) * t = c by rw [key]; exact eY
  have W := LocalCoefficients.wlf.weil
  have hp := W.phi (ptV k v)
  have qe : (ptV k v).q = TotallyRealModularity.q v := hp.2.2.2
  have qR : (0 : ℝ) < (ptV k v).q := by exact_mod_cast (by omega : 0 < (ptV k v).q)
  have h0 := hL 0
  rw [h] at h0
  have LS : ∀ (a : IrrF (ptV k v) × ℝ) s, ParameterLFactorInv ({a} : Par (ptV k v)) s = (locOf (ptV k v)).Linv a.1 (s + a.2) :=
    fun a s => by
      show (Multiset.map (fun a : IrrF (ptV k v) × ℝ => (locOf (ptV k v)).Linv a.1 (s + a.2)) {a}).prod = _
      rw [Multiset.map_singleton, Multiset.prod_singleton]
  rw [LS] at h0
  simp only [locOf, hb, and_self, if_true, neg_zero, Complex.cpow_zero, mul_one, zero_add, Nat.cast_one] at h0
  have ht : t = b.1 (Phi (ptV k v).k (ptV k v).P) * ((ptV k v).q : ℂ) ^ (-((x0 : ℂ) + 1 / 2)) := by
    linear_combination h0
  have b1 : b.1 1 = 1 := hb 1 (one_mem _)
  have bp : b.1 (Phi (ptV k v).k (ptV k v).P) * b.1 (Phi (ptV k v).k (ptV k v).P)⁻¹ = 1 := by
    rw [← TotallyRealModularity.FrobeniusRootsBaseChange.hom1 b b1 _ hp.1 _ (inv_mem hp.1), mul_inv_cancel, b1]
  have hc' := hc _ (phi_frob' _)
  have Q0 : ((ptV k v).q : ℂ) ≠ 0 := by exact_mod_cast qR.ne'
  have e1 : (((ptV k v).q : ℝ) : ℂ) = ((ptV k v).q : ℂ) := Complex.ofReal_natCast _
  rw [e1] at hc'
  have sq : ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) = ((ptV k v).q : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← qe, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; rfl
  rw [sq, ht]
  have e2 : ((ptV k v).q : ℂ) ^ (1 / 2 : ℂ) * ((ptV k v).q : ℂ) ^ (-((x0 : ℂ) + 1 / 2)) =
      (((ptV k v).q : ℂ) ^ (x0 : ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ Q0, ← Complex.cpow_neg]; ring_nf
  have e3 : (((ptV k v).q : ℂ) ^ (x0 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl Q0)
  have hcv := eq_inv_of_mul_eq_one_right hc'
  have hB := inv_eq_of_mul_eq_one_left bp
  calc ((ptV k v).q : ℂ) ^ (1 / 2 : ℂ) * (b.1 (Phi (ptV k v).k (ptV k v).P) * ((ptV k v).q : ℂ) ^ (-((x0 : ℂ) + 1 / 2)))
      = b.1 (Phi (ptV k v).k (ptV k v).P) * (((ptV k v).q : ℂ) ^ (x0 : ℂ))⁻¹ := by rw [← e2]; ring
    _ = c := by rw [hcv, mul_inv, hB]
end TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorSteinbergCase
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorRamifiedExponent
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

theorem deg_conj {x : Pt} (w h : x.W) (hh : (h : G) ∈ LocalInertiaGroup x.k x.P) : ((w⁻¹ * h * w : x.W) : G) ∈ LocalInertiaGroup x.k x.P := by
  have W := LocalCoefficients.wlf.weil
  refine ((W.ker x _ (w⁻¹ * h * w).2).1).1 ?_
  rw [TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_inv, ((W.ker x _ h.2).1).2 hh]
  ring

theorem deg_comm {x : Pt} (a b : x.W) : ((a⁻¹ * b⁻¹ * a * b : x.W) : G) ∈ LocalInertiaGroup x.k x.P := by
  have W := LocalCoefficients.wlf.weil
  refine ((W.ker x _ (a⁻¹ * b⁻¹ * a * b).2).1).1 ?_
  rw [TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_inv, TotallyRealModularity.WeilGroupDegreeSpan.deg_inv]
  ring

theorem schur {H : Type} [Group H] {n : ℕ} (hn : 2 ≤ n) (ρ : H →* Mat n ℂ) (ir : Irred ρ)
    (hc : ∀ a b, ρ a * ρ b = ρ b * ρ a) : False := by
  haveI : Nontrivial (Fin n → ℂ) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have scal : ∀ a, ∃ μ : ℂ, ∀ v, ρ a *ᵥ v = μ • v := fun a => by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρ a))
    let E := Module.End.eigenspace (Matrix.toLin' (ρ a)) μ
    have inv : ∀ g, ∀ v ∈ E, ρ g *ᵥ v ∈ E := fun g v hv => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rcases ir.2 E inv with h | h
    · exact absurd h hμ
    · refine ⟨μ, fun v => ?_⟩
      have hv : v ∈ E := h ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
      exact hv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let V : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {Pi.single i0 1}
  have inv : ∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V := fun g v hv => by
    obtain ⟨μ, hμ⟩ := scal g
    rw [hμ]; exact V.smul_mem _ hv
  rcases ir.2 V inv with h | h
  · have : (Pi.single i0 1 : Fin n → ℂ) ∈ V := Submodule.subset_span rfl
    rw [h, Submodule.mem_bot] at this
    have := congrFun this i0
    simp at this
  · have : (Pi.single i1 1 : Fin n → ℂ) ∈ V := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    have := congrFun hc i1
    have ne : i1 ≠ i0 := fun e => by simp [i1, i0, Fin.ext_iff] at e
    simp [Pi.single_apply, ne] at this

theorem triv_dim {x : Pt} {n : ℕ} (ρ : x.W →* Mat n ℂ) (ir : Irred ρ)
    (ht : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), ρ ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩ = 1) : n = 1 := by
  have n0 := ir.1
  by_contra hn
  refine schur (by omega) ρ ir fun a b => ?_
  have e : a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
  have h1 : ρ (a⁻¹ * b⁻¹ * a * b) = 1 := by
    have := ht _ (deg_comm a b)
    rwa [Subtype.coe_eta] at this
  rw [← map_mul, ← map_mul, e, map_mul, h1, mul_one]

theorem avg_zero {x : Pt} {N : Fld} {n : ℕ} [Fintype (InertiaQuotientGroup x N)] (ρ : x.W →* Mat n ℂ)
    (ir : Irred ρ) (hK : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), g ∈ Gal N → ρ ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩ = 1)
    (hne : ¬ ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), ρ ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩ = 1) :
    ∑ c : InertiaQuotientGroup x N, (ρ ⟨(c.out : G), (LocalCoefficients.wlf.weil.le x).1 c.out.2⟩).trace = 0 := by
  have hW : LocalInertiaGroup x.k x.P ≤ x.W := (LocalCoefficients.wlf.weil.le x).1
  let ρ' : LocalInertiaGroup x.k x.P →* Mat n ℂ := ρ.comp (Subgroup.inclusion hW)
  let P : Mat n ℂ := ∑ c : InertiaQuotientGroup x N, ρ' c.out
  have key : ∀ h : LocalInertiaGroup x.k x.P, ρ' h * P = P := fun h => by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun c => ?_
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)) (h * c.out)
    have e : (MulAction.toPerm h c : InertiaQuotientGroup x N) = QuotientGroup.mk (h * c.out) := by
      rw [MulAction.toPerm_apply]
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      first | rfl | exact MulAction.Quotient.smul_mk _ _
    rw [e, hs, map_mul, map_mul]
    have : ρ' s = 1 := hK _ s.1.2 s.2
    rw [this, mul_one]
  let Vh : Submodule ℂ (Fin n → ℂ) := ⨅ h : LocalInertiaGroup x.k x.P, LinearMap.ker (Matrix.toLin' (ρ' h) - LinearMap.id)
  have mem : ∀ v, v ∈ Vh ↔ ∀ h, ρ' h *ᵥ v = v := fun v => by
    simp only [Vh, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply,
      LinearMap.id_apply, sub_eq_zero]
  have inv : ∀ g, ∀ v ∈ Vh, ρ g *ᵥ v ∈ Vh := fun g v hv => by
    rw [mem] at hv ⊢
    intro h
    have hc := deg_conj g ⟨h, hW h.2⟩ h.2
    have e : ρ' h * ρ g = ρ g * ρ' ⟨_, hc⟩ := by
      show ρ ⟨h, hW h.2⟩ * ρ g = ρ g * ρ ⟨((g⁻¹ * ⟨h, hW h.2⟩ * g : x.W) : G), _⟩
      rw [← map_mul, ← map_mul]
      congr 1
      ext
      simp [mul_assoc]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hv]
  rcases ir.2 Vh inv with h0 | h1
  · have hP : P = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      have : P *ᵥ v ∈ Vh := (mem _).2 fun h => by rw [Matrix.mulVec_mulVec, key]
      rw [h0, Submodule.mem_bot] at this
      simpa using this
    have := congrArg Matrix.trace hP
    rw [Matrix.trace_sum, Matrix.trace_zero] at this
    exact this
  · refine absurd (fun g hg => ?_) hne
    have h2 : ∀ v, ρ' ⟨g, hg⟩ *ᵥ v = v := fun v => (mem v).1 (h1 ▸ Submodule.mem_top) _
    have : Matrix.toLin' (ρ' ⟨g, hg⟩) = Matrix.toLin' 1 := LinearMap.ext fun v => by simp [h2]
    exact Matrix.toLin'.injective this

theorem finite_inertiaQuotientGroup_of_level {x : Pt} {N : Fld} (h : TotallyRealModularity.EllipticConductor.Lev x N) : Finite (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N) := by
  have hi : (Gal N).index ≠ 0 := (gal_fi h.1).1
  have h2 : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).index ≠ 0 := fun e =>
    hi (Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  have : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).FiniteIndex := ⟨h2⟩
  exact Subgroup.finite_quotient_of_finiteIndex

theorem iOf_pos (hR : RamificationGroupProperties) {x : Pt} {N : Fld} (hL : Lev x N) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) (hN : g ∉ Gal N) :
    1 ≤ iOf N x.P g := by
  obtain ⟨b, hb⟩ := hR.fin x N hL
  have fin : {i : ℕ | InRam N x.P i g}.Finite := (Set.finite_Iio b).subset fun i hi => by
    by_contra c
    exact hN (hb g hg (hR.mono _ _ _ _ _ (not_lt.1 c) hi))
  have : Finite {i : ℕ | InRam N x.P i g} := fin
  have ne : Nonempty {i : ℕ | InRam N x.P i g} := ⟨⟨0, hR.zero x N hL g hg⟩⟩
  exact Nat.card_pos_iff.2 ⟨ne, this⟩

theorem artin_ge (hR : RamificationGroupProperties) {x : Pt} {N : Fld} (hL : Lev x N) {n : ℕ} (ρ : x.W →* Mat n ℂ) (ir : Irred ρ)
    (bd : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), ‖(ρ ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩).trace‖ ≤ n)
    (hK : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), g ∈ Gal N → ρ ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩ = 1)
    (hne : ¬ ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), ρ ⟨g, (LocalCoefficients.wlf.weil.le x).1 hg⟩ = 1) :
    (n : ℝ) ≤ (artin x N (ch ρ)).re := by
  have hW : LocalInertiaGroup x.k x.P ≤ x.W := (LocalCoefficients.wlf.weil.le x).1
  have : Finite (InertiaQuotientGroup x N) := finite_inertiaQuotientGroup_of_level hL
  let _ := Fintype.ofFinite (InertiaQuotientGroup x N)
  have z := avg_zero (N := N) ρ ir hK hne
  have c1 : ch ρ 1 = n := by
    rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
    show (ρ 1).trace = n
    rw [map_one, Matrix.trace_one]; simp
  have cg : ∀ c : InertiaQuotientGroup x N, ch ρ (c.out : G) = (ρ ⟨(c.out : G), hW c.out.2⟩).trace := fun c => by
    rw [ch, subgroupExtendByZero_of_mem₂ _ (hW c.out.2)]
  have hm : (0 : ℝ) < Fintype.card (InertiaQuotientGroup x N) := by exact_mod_cast Fintype.card_pos
  rw [artin, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Complex.div_natCast_re, Complex.re_sum,
    le_div_iff₀ hm]
  have term : ∀ c : InertiaQuotientGroup x N, (n : ℝ) - (ch ρ (c.out : G)).re ≤ ((iOf N x.P c.out : ℂ) * (ch ρ 1 - ch ρ c.out)).re :=
    fun c => by
      rw [c1, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.sub_re,
        Complex.natCast_re]
      have nn : 0 ≤ (n : ℝ) - (ch ρ (c.out : G)).re := by
        rw [cg]; exact sub_nonneg.2 ((Complex.re_le_norm _).trans (bd _ c.out.2))
      by_cases hN : (c.out : G) ∈ Gal N
      · have : ch ρ (c.out : G) = n := by rw [cg, hK _ c.out.2 hN]; simp
        rw [this]; simp
      · have := iOf_pos hR hL c.out.2 hN
        nlinarith [show (1 : ℝ) ≤ iOf N x.P c.out from by exact_mod_cast this]
  calc (n : ℝ) * Fintype.card (InertiaQuotientGroup x N) = ∑ c : InertiaQuotientGroup x N, ((n : ℝ) - (ch ρ (c.out : G)).re) := by
        rw [Finset.sum_sub_distrib, ← Complex.re_sum, Finset.sum_congr rfl fun c _ => cg c, z]
        simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun c _ => term c
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

theorem tr_le2 {x : Pt} {ρ : x.W →* Mat 2 ℂ} (hb : Bdd ρ) (w : x.W) : ‖(ρ w).trace‖ ≤ 2 := by
  obtain ⟨C, hC⟩ := hb
  have pw : ∀ m : ℕ, ∀ i j, ‖((ρ w) ^ m) i j‖ ≤ C := fun m i j => by rw [← map_pow]; exact hC _ _ _
  obtain ⟨c1, hc1⟩ := Module.End.exists_eigenvalue (ρ w).mulVecLin
  obtain ⟨v, hv⟩ := hc1.exists_hasEigenvector
  have e1 : (ρ w) *ᵥ v = c1 • v := hv.apply_eq_smul
  have n1 := TotallyRealModularity.TameConductorBound.eig_le pw hv.2 e1
  have d1 : ((ρ w) - c1 • (1 : Mat 2 ℂ)).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
    ⟨v, hv.2, by rw [Matrix.sub_mulVec, e1, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
  have d2 : ((ρ w) - ((ρ w).trace - c1) • (1 : Mat 2 ℂ)).det = 0 := by
    rw [Matrix.det_fin_two] at d1 ⊢
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero, Matrix.trace_fin_two]
      at d1 ⊢
    linear_combination d1
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d2
  have e2 : (ρ w) *ᵥ u = ((ρ w).trace - c1) • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu; exact hu
  have n2 := TotallyRealModularity.TameConductorBound.eig_le pw u0 e2
  calc ‖(ρ w).trace‖ = ‖c1 + ((ρ w).trace - c1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖c1‖ + ‖(ρ w).trace - c1‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

theorem epsilon_exponent_of_ramified_constituent (hA : EpsilonExponentArtinConductor) (hR : RamificationGroupProperties) {x : Pt} (b : BoundedIrreducibleWeilCharacter x.k x.P) (hb : ¬ IsUnramifiedIrreducible b)
    (h2 : b.1 1 = 1 ∨ b.1 1 = 2) : ∃ (n : ℕ) (a : ℤ), b.1 1 = n ∧ (n : ℝ) ≤ a ∧ IsCh x.k x.P n b.1 ∧
      HasEpsilonExponent₄ x b.1 ((a : ℝ) + n * (nPsi x (psi x) : ℝ)) := by
  obtain ⟨n, ρ, sm, ir, bd, ea, an, n0⟩ := TotallyRealModularity.TameEpsilonFactor.irr_dim b
  have hW : LocalInertiaGroup x.k x.P ≤ x.W := (LocalCoefficients.wlf.weil.le x).1
  obtain ⟨N0, f0, h0⟩ := sm
  obtain ⟨N, fN, nN, l1, l2⟩ := exists_normal_gal_le_gal f0 x.fd
  have hL : Lev x N := ⟨fN, fun z hz => mem_of_fixed fun _ hg => mem_Gal.1 (l2 hg) z hz,
    fun g _ h hh => nN.conj_mem h hh g⟩
  have hK : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), g ∈ Gal N → ρ ⟨g, hW hg⟩ = 1 := fun g hg hN => h0 ⟨g, hW hg⟩ hg (l1 hN)
  have ic : IsCh x.k x.P n b.1 := ⟨ρ, ⟨N0, f0, h0⟩, ea⟩
  have fac : Fac x N b.1 := fun g hg h hh => by
    rw [ea, ch, subgroupExtendByZero_of_mem₂ _ (hW (mul_mem hg hh.1)), subgroupExtendByZero_of_mem₂ _ (hW hg)]
    show (ρ (⟨g, hW hg⟩ * ⟨h, hW hh.1⟩)).trace = _
    rw [map_mul, hK h hh.1 hh.2, mul_one]
  have hne : ¬ ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), ρ ⟨g, hW hg⟩ = 1 := fun hall => by
    have n1 := triv_dim ρ ir hall
    subst n1
    exact hb fun g hg => by rw [ea, ch, subgroupExtendByZero_of_mem₂ _ (hW hg), hall g hg]; simp
  have nn : n = 1 ∨ n = 2 := by
    rcases h2 with h | h <;> [left; right] <;> exact_mod_cast an.symm.trans h
  have bdd : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), ‖(ρ ⟨g, hW hg⟩).trace‖ ≤ n := by
    rcases nn with rfl | rfl
    · intro g hg
      rw [Matrix.trace_fin_one]
      simpa using TotallyRealModularity.TameEpsilonFactor.norm_le_one_of_bounded bd _
    · intro g hg
      simpa using tr_le2 bd _
  have ge := artin_ge hR hL ρ ir bdd hK hne
  obtain ⟨a, ha, he⟩ := hA x N n b.1 hL ic fac
  refine ⟨n, a, an, ?_, ic, he⟩
  rw [← ea, ha] at ge
  simpa using ge
end TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorRamifiedExponent
end
end
