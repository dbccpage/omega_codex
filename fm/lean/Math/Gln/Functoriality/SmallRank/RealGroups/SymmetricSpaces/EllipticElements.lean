import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.UnitaryCartanBases
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Basic
section
open Matrix Polynomial UnitaryWhittaker
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)

theorem S_poly {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (hs : (mat k).charpoly.Separable) :
    ∃ p : ℂ[X], aeval (mat k) p = Sg sg := Sy.comm_poly hs (commute_Sg_of_mem_KC sg hk).symm

theorem comm_S {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (hs : (mat k).charpoly.Separable) {B : ComplexFinMatrix N}
    (hB : B * mat k = mat k * B) : B * Sg sg = Sg sg * B := by
  obtain ⟨p, hp⟩ := S_poly sg hk hs
  rw [← hp]; exact Sy.comm_aeval hB p

theorem det_one_sub_unitaryAdjointP_ne_zero {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (hs : (mat k).charpoly.Separable) :
    (1 - (1 : ℝ) • unitaryAdjointP sg k).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have h1 : unitaryAdjointP sg k *ᵥ y = y := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, one_smul, sub_eq_zero] at hy; exact hy.symm
  set Z : ComplexFinMatrix N := ∑ j, y j • Y sg j with hZdef
  have hZ : mat k * Z = Z * mat k := by
    have e : Z = ∑ j, y j • ∑ i, unitaryAdjointP sg k i j • Y sg i := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, hZdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul]; congr 1
      conv_lhs => rw [← h1]
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    calc mat k * Z = ∑ j, y j • (mat k * Y sg j) := by rw [hZdef, Matrix.mul_sum]; simp only [Matrix.mul_smul]
      _ = (∑ j, y j • ∑ i, unitaryAdjointP sg k i j • Y sg i) * mat k := by
        rw [Matrix.sum_mul]; simp only [Matrix.smul_mul, mul_noncompactBasis_eq_unitaryAdjointP sg hk]
      _ = Z * mat k := by rw [← e]
  have hc := comm_S sg hk hs hZ.symm
  have hanti : Z * Sg sg = -(Sg sg * Z) := by
    rw [hZdef, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, (noncompactBasis_mem sg j).2, smul_neg]
  have h0 : Sg sg * Z = 0 := by
    have : (2 : ℝ) • (Sg sg * Z) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← hc]; rw [hanti]; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hZ0 : Z = 0 := by
    have := congrArg (Sg sg * ·) h0
    simpa only [← Matrix.mul_assoc, Sg_mul_self₂, Matrix.one_mul, Matrix.mul_zero] using this
  refine hy0 (funext fun i => ?_)
  have := entryCoordinate_sum i.a i.b i.im Finset.univ (fun j => y j • Y sg j)
  rw [← hZdef, hZ0] at this
  simp only [entryCoordinate_smul] at this
  have e2 : ∀ j, cv i.a i.b i.im (Y sg j) = if j = i then 1 else 0 := fun j => noncompactCoordinate_basis sg j i
  simp only [e2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [← this]; simp [cv]

theorem sq_one {h : ComplexFinMatrix N} (hp : (h + 1).PosDef) (hsq : h * h = 1) : h = 1 := by
  have hu := hp.isUnit
  have e : (h - 1) * (h + 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, hsq]; abel
  have h0 : h - 1 = 0 := by
    have := congrArg (· * (h + 1)⁻¹) e
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu)] using this
  exact sub_eq_zero.1 h0

theorem ell_uniq {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (hs : (mat k).charpoly.Separable) (x : UC (Sg sg))
    (hx : x⁻¹ * k * x ∈ RealUnitaryMaximalCompact (Sg sg)) : x ∈ RealUnitaryMaximalCompact (Sg sg) := by
  have hu := mem_realUnitaryMaximalCompact.1 hx
  rw [mat_mul, mat_mul, conjTranspose_mul, conjTranspose_mul] at hu
  set h : ComplexFinMatrix N := mat x * (mat x)ᴴ with hh
  have e : mat k * h * (mat k)ᴴ = h := by
    have e1 : ((mat x⁻¹)ᴴ * (mat x)ᴴ) = 1 := by
      rw [← conjTranspose_mul, mat_mul_inv, conjTranspose_one]
    have e2 : mat x * mat x⁻¹ = 1 := mat_mul_inv x
    have e3 : mat x⁻¹ * (mat k * h * (mat k)ᴴ) * (mat x⁻¹)ᴴ = 1 := by rw [← hu]; simp only [hh, Matrix.mul_assoc]
    generalize mat k * h * (mat k)ᴴ = W at e3
    calc W = (mat x * mat x⁻¹) * W * ((mat x⁻¹)ᴴ * (mat x)ᴴ) := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
      _ = mat x * (mat x⁻¹ * W * (mat x⁻¹)ᴴ) * (mat x)ᴴ := by simp only [Matrix.mul_assoc]
      _ = h := by rw [e3, Matrix.mul_one]
  have e2 : h * mat k = mat k * h := by
    calc h * mat k = mat k * h * (mat k)ᴴ * mat k := by rw [e]
      _ = mat k * h := by rw [Matrix.mul_assoc _ _ (mat k), conjTranspose_mul_self_of_mem_KC sg hk, Matrix.mul_one]
  have hc := comm_S sg hk hs e2
  have g1 : (mat x)ᴴ * Sg sg * mat x = Sg sg := by
    have := flip_S (x := (mat x)ᴴ) (Sg_mul_self₂ sg) (by rw [conjTranspose_conjTranspose]; exact mat_mem x)
    rwa [conjTranspose_conjTranspose] at this
  have g2 : h * Sg sg * h = Sg sg := by
    calc h * Sg sg * h = mat x * ((mat x)ᴴ * Sg sg * mat x) * (mat x)ᴴ := by simp only [hh, Matrix.mul_assoc]
      _ = _ := by rw [g1]; exact mat_mem x
  have hsq : h * h = 1 := by
    have := congrArg (Sg sg * ·) g2
    simp only [hc, Sg_mul_self₂] at this
    simpa only [← Matrix.mul_assoc, Sg_mul_self₂, Matrix.one_mul] using this
  have hp : (h + 1).PosDef := by
    rw [add_comm, hh]; exact PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)
  exact mem_realUnitaryMaximalCompact.2 (sq_one hp hsq)

theorem ell_prop {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (hs : (mat k).charpoly.Separable) {Q : Set (UC (Sg sg))}
    (hQ : IsCompact Q) : IsCompact {x | x⁻¹ * k * x ∈ Q} := by
  obtain ⟨p, hp⟩ := S_poly sg hk hs
  set f : UC (Sg sg) → ℝ := fun q => (aeval (mat q) p * Sg sg).trace.re with hf
  have cf : Continuous f := Complex.continuous_re.comp
    ((((Polynomial.continuous_aeval p).comp continuous_unitary_mat).matrix_mul continuous_const).matrix_trace)
  obtain ⟨C, hC⟩ := hQ.bddAbove_image cf.continuousOn
  have ef : ∀ x : UC (Sg sg), f (x⁻¹ * k * x) = (mat x⁻¹ * (mat x⁻¹)ᴴ).trace.re := fun x => by
    have a1 : aeval (mat (x⁻¹ * k * x)) p = mat x⁻¹ * Sg sg * mat x := by
      have := Sy.conj_aeval x.1 (mat k) p
      rw [hp] at this
      rw [mat_mul, mat_mul]; exact this
    have a2 : mat x = Sg sg * (mat x⁻¹)ᴴ * Sg sg := by
      have := mat_inv (hS sg) x⁻¹
      rwa [inv_inv] at this
    simp only [hf]
    rw [a1]
    congr 2
    rw [a2]
    simp only [Matrix.mul_assoc]
    rw [Sg_mul_self₂, Matrix.mul_one, ← Matrix.mul_assoc (Sg sg), Sg_mul_self₂, Matrix.one_mul]
  have hcont : Continuous fun x : UC (Sg sg) => x⁻¹ * k * x := (continuous_inv.mul continuous_const).mul continuous_id
  refine ((ball_compact (hS sg) (1 + (Fintype.card (Fin N) : ℝ) ^ 2 * Real.sqrt C)).inv).of_isClosed_subset
    (hQ.isClosed.preimage hcont) fun x hx => ?_
  have hb : ∀ a b, ‖mat x⁻¹ a b‖ ≤ Real.sqrt C := fun a b => Real.le_sqrt_of_sq_le ((Sy.ent_sq_le _ a b).trans
    (by rw [← ef]; exact hC ⟨_, hx, rfl⟩))
  have := n1_le hb
  show 1 + n1 _ ≤ _
  linarith

end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)

theorem log_gen {A : Type*} [CStarAlgebra A] {k : A} (hk : star k * k = 1) (hk' : k * star k = 1)
    (hf : (spectrum ℂ k).Finite) : ∃ Z : A, star Z = -Z ∧ NormedSpace.exp Z = k ∧
      ∀ B, Commute k B → Commute (star k) B → Commute Z B := by
  have hn : IsStarNormal k := ⟨by show star k * k = k * star k; rw [hk, hk']⟩
  let f : ℂ → ℂ := fun z => Complex.I * (Complex.arg z : ℂ)
  have hfc : ContinuousOn f (spectrum ℂ k) := hf.continuousOn _
  have hsk : star (cfc f k) = -cfc f k := by
    rw [← cfc_star, ← cfc_neg]
    exact cfc_congr fun z _ => by simp [f]
  have hZn : IsStarNormal (cfc f k) := ⟨by
    show star (cfc f k) * cfc f k = cfc f k * star (cfc f k)
    rw [hsk]; simp⟩
  refine ⟨cfc f k, hsk, ?_, fun B h1 h2 => ?_⟩
  · rw [← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp' Complex.exp f k (Complex.continuous_exp.continuousOn) hfc]
    conv_rhs => rw [← cfc_id' ℂ k]
    refine cfc_congr fun z hz => ?_
    have h1 : ‖z‖ = 1 := by
      simpa using spectrum.subset_circle_of_unitary (E := A) (u := k) ⟨hk, hk'⟩ hz
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [h1] at this
    simpa [f, mul_comm] using this
  · exact Commute.cfc h1 h2 f

theorem log_U {k : ComplexFinMatrix N} (hk : kᴴ * k = 1) : ∃ Z : ComplexFinMatrix N, Zᴴ = -Z ∧ NormedSpace.exp Z = k ∧
    ∀ B : ComplexFinMatrix N, k * B = B * k → kᴴ * B = B * kᴴ → Z * B = B * Z := by
  let _ : CStarAlgebra (ComplexFinMatrix N) := Matrix.instCStarAlgebra
  obtain ⟨Z, a, b, c⟩ := log_gen (k := k) hk (mul_eq_one_comm.1 hk) (Matrix.finite_spectrum k)
  exact ⟨Z, a, b, fun B h1 h2 => c B h1 h2⟩

theorem exp_inj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ∃ T ∈ 𝓝 (0 : 𝔸), Set.InjOn (NormedSpace.exp : 𝔸 → 𝔸) T := by
  have hf : HasStrictFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
    simpa [ContinuousLinearMap.one_def] using hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
  exact ⟨_, (hf.toOpenPartialHomeomorph NormedSpace.exp).open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source,
    (hf.toOpenPartialHomeomorph NormedSpace.exp).injOn⟩

theorem exK {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : ∃ Z : gU sg, InCompactSubalgebra sg Z.1 ∧ k = exU sg Z 1 := by
  obtain ⟨Z, h1, h2, h3⟩ := log_U (conjTranspose_mul_self_of_mem_KC sg hk)
  have hK : InCompactSubalgebra sg Z := ⟨h1, h3 _ (commute_Sg_of_mem_KC sg hk) (kS' sg (commute_Sg_of_mem_KC sg hk))⟩
  exact ⟨⟨Z, hK.inG⟩, hK, mat_inj (by rw [mat_exU, one_smul, h2])⟩

theorem maximalCompact_mem_closure_exp (k : UC (Sg sg)) (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : k ∈ Subgroup.closure
    {x | ∃ (Z : gU sg) (t : ℝ) (y : IK sg → ℝ), Z.1 = ∑ a, y a • X sg a ∧ x = exU sg Z t} := by
  obtain ⟨Z, hK, e⟩ := exK sg hk
  exact Subgroup.subset_closure ⟨Z, 1, fun a => ck sg a Z.1, eq_sum_compactBasis sg hK, e⟩

theorem indefiniteUnitary_mem_closure_exp (x : UC (Sg sg)) : x ∈ Subgroup.closure {g | ∃ Z t, g = exU sg Z t} := by
  obtain ⟨W, γ, hW, hγ, k, hk, e⟩ := UnitaryWhittaker.Adm.polar (hS sg) x
  obtain ⟨Z, _, e'⟩ := exK sg hk
  rw [e]
  refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨⟨W, hW⟩, 1, mat_inj ?_⟩)
    (Subgroup.subset_closure ⟨Z, 1, e'⟩)
  rw [hγ 1, mat_exU]

theorem loc (V : Set (gU sg)) (hV : V ∈ 𝓝 (0 : gU sg)) : {x | ∃ Z ∈ V, x = exU sg Z 1} ∈ 𝓝 (1 : UC (Sg sg)) := by
  obtain ⟨T0, hsrc, hinj⟩ := exp_inj (𝔸 := ComplexFinMatrix N)
  obtain ⟨u, hu, huV⟩ := mem_nhds_subtype _ _ _ |>.1 hV
  let σ : ComplexFinMatrix N → ComplexFinMatrix N := fun Z => -(Sg sg * Zᴴ * Sg sg)
  have cσ : Continuous σ := ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const).neg
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hT : u ∩ T0 ∩ σ ⁻¹' T0 ∈ 𝓝 (0 : ComplexFinMatrix N) :=
    inter_mem (inter_mem hu hsrc) (cσ.continuousAt.preimage_mem_nhds (by rw [hσ0]; exact hsrc))
  have h1 : NormedSpace.exp '' (u ∩ T0 ∩ σ ⁻¹' T0) ∈ 𝓝 (1 : ComplexFinMatrix N) :=
    Sy.exp_nhds (n := N) ▸ Filter.image_mem_map hT
  have h2 : (mat : UC (Sg sg) → ComplexFinMatrix N) ⁻¹' (NormedSpace.exp '' (u ∩ T0 ∩ σ ⁻¹' T0)) ∈ 𝓝 (1 : UC (Sg sg)) :=
    continuous_unitary_mat.continuousAt.preimage_mem_nhds (by simpa using h1)
  refine Filter.mem_of_superset h2 fun x hx => ?_
  obtain ⟨Z, ⟨⟨hZu, hZs⟩, hZσ⟩, eZ⟩ := hx
  have hSinv : (Sg sg)⁻¹ = Sg sg := Matrix.inv_eq_right_inv (Sg_mul_self₂ sg)
  have hSu : IsUnit (Sg sg) := IsUnit.of_mul_eq_one _ (Sg_mul_self₂ sg)
  have e1 : NormedSpace.exp (Sg sg * Zᴴ * Sg sg) = mat x⁻¹ := by
    have := Matrix.exp_conj (Sg sg) Zᴴ hSu
    rw [hSinv] at this
    rw [this, Matrix.exp_conjTranspose, eZ, mat_inv (hS sg)]
  have e2 : NormedSpace.exp (σ Z) = NormedSpace.exp Z := by
    rw [Matrix.exp_neg, e1, eZ]; exact Matrix.inv_eq_right_inv (mat_inv_mul x)
  have e3 : σ Z = Z := hinj hZσ hZs e2
  have hG : InUnitaryLieAlgebra (Sg sg) Z := by
    show Z * Sg sg + Sg sg * Zᴴ = 0
    nth_rewrite 1 [← e3]
    simp only [σ, Matrix.neg_mul, Matrix.mul_assoc, Sg_mul_self₂, Matrix.mul_one]
    exact neg_add_cancel _
  exact ⟨⟨Z, hG⟩, huV hZu, mat_inj (by rw [mat_exU, one_smul, eZ])⟩

end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
