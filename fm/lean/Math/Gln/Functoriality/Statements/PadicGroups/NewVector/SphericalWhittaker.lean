import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.PolynomialFamilies
import Gln.Functoriality.Statements.PadicGroups.NewVector.LaurentNullstellensatz
import Gln.Functoriality.Statements.PadicGroups.NewVector.SymmetricLaurentPolynomials
import Gln.Functoriality.Statements.PadicGroups.NewVector.HeckePieri
import Gln.Functoriality.Statements.PadicGroups.NewVector.EssentialVector
import Gln.Functoriality.Statements.PadicGroups.NewVector.SchurSupport
import Gln.Functoriality.Statements.PadicGroups.NewVector.FixedVectors
import Gln.Functoriality.Statements.PadicGroups.NewVector.JacquetPiatetskiShapiroShalika
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.SphericalWhittakerDual
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction.S1
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open TemperedForms (trivFam trivialBlocks trivSq)
open WhittakerFunctionals (alt)
section SchurDual
variable {n : ℕ}
theorem rev_cast (i : Fin n) : ((i.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℕ) := by
  have := i.2
  rw [Fin.val_rev]; omega
theorem alt_dual {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) (μ : Fin n → ℤ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * alt (fun i : Fin n => -μ i.rev + ((n : ℤ) - 1 - (i : ℕ))) y =
      alt (fun i : Fin n => μ i + ((n : ℤ) - 1 - (i : ℕ))) (fun k => (y k)⁻¹) * ∏ k, y k ^ ((n : ℤ) - 1) := by
  have e := Matrix.det_permute (Fin.revPerm (n := n))
    (Matrix.of fun (i k : Fin n) => y k ^ (-μ i.rev + ((n : ℤ) - 1 - (i : ℕ))))
  have s : (Matrix.of fun (i k : Fin n) => y k ^ (-μ i.rev + ((n : ℤ) - 1 - (i : ℕ)))).submatrix (Fin.revPerm (n := n)) id =
      (Matrix.of fun (i k : Fin n) => (y k)⁻¹ ^ (μ i + ((n : ℤ) - 1 - (i : ℕ)))) *
        Matrix.diagonal fun k => y k ^ ((n : ℤ) - 1) := by
    ext i k
    rw [Matrix.mul_diagonal]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, Fin.revPerm_apply, Fin.rev_rev, rev_cast, _root_.inv_zpow',
      ← zpow_add₀ (h0 k)]
    congr 1; ring
  rw [s, Matrix.det_mul, Matrix.det_diagonal] at e
  rw [alt, alt]
  exact e.symm
theorem sign_ne : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) ≠ 0 := by
  exact_mod_cast (Units.ne_zero _ : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤˣ) : ℤ) ≠ 0)
theorem anti_dual {μ : Fin n → ℤ} : Antitone (fun i : Fin n => -μ i.rev) ↔ Antitone μ := by
  have : ∀ μ : Fin n → ℤ, Antitone μ → Antitone (fun i : Fin n => -μ i.rev) := fun μ h i j l =>
    neg_le_neg (h (Fin.rev_le_rev.2 l))
  exact ⟨fun h => by simpa using this _ h, this μ⟩
theorem schur_inj {y : Fin n → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) {μ : Fin n → ℤ} (a : Antitone μ) :
    schur (fun i : Fin n => -μ i.rev) y = schur μ (fun k => (y k)⁻¹) := by
  have h' : Function.Injective fun k => (y k)⁻¹ := fun i j e => h (inv_injective e)
  have h0' : ∀ i, (y i)⁻¹ ≠ 0 := fun i => inv_ne_zero (h0 i)
  have e1 : schur (fun i : Fin n => -μ i.rev) y * alt (fun i : Fin n => (n : ℤ) - 1 - (i : ℕ)) y =
      alt (fun i : Fin n => -μ i.rev + ((n : ℤ) - 1 - (i : ℕ))) y := (WhittakerFunctionals.schur_alt h h0).2 _ (anti_dual.2 a)
  have e2 := (WhittakerFunctionals.schur_alt h' h0').2 μ a
  have d1 := alt_dual h0 μ
  have d0 := alt_dual h0 (0 : Fin n → ℤ)
  simp only [Pi.zero_apply, neg_zero, zero_add] at d0
  have n1 := (WhittakerFunctionals.schur_alt h h0).1
  have : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * alt (fun i : Fin n => (n : ℤ) - 1 - (i : ℕ)) y *
      (schur (fun i : Fin n => -μ i.rev) y - schur μ (fun k => (y k)⁻¹)) = 0 := by
    linear_combination ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * e1 + d1 -
      (∏ k, y k ^ ((n : ℤ) - 1)) * e2 - schur μ (fun k => (y k)⁻¹) * d0
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero sign_ne n1))
theorem schur_dual {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) {μ : Fin n → ℤ} (a : Antitone μ) :
    schur (fun i : Fin n => -μ i.rev) y = schur μ (fun k => (y k)⁻¹) := by
  obtain ⟨u, tu, ev⟩ := WhittakerFunctionals.generic h0
  have h0' : ∀ i, (y i)⁻¹ ≠ 0 := fun i => inv_ne_zero (h0 i)
  have t1 := (WhittakerFunctionals.schur_cont (fun i : Fin n => -μ i.rev) h0).tendsto.comp tu
  have ti : Tendsto (fun t k => (u t k)⁻¹) (nhdsWithin 0 {0}ᶜ) (nhds fun k => (y k)⁻¹) :=
    tendsto_pi_nhds.2 fun k => (tendsto_pi_nhds.1 tu k).inv₀ (h0 k)
  have t2 := (WhittakerFunctionals.schur_cont μ h0').tendsto.comp ti
  exact tendsto_nhds_unique_of_eventuallyEq t1 t2 (ev.mono fun t p => schur_inj p.1 p.2 a)
end SchurDual
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem δ_dual (μ : Fin n → ℤ) : δnh v (fun i : Fin n => -μ i.rev) = δnh v μ := by
  rw [δnh, δnh]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  have : (((i.rev : ℕ) : ℝ)) = (n : ℝ) - 1 - (i : ℕ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (rev_cast i)
  simp only [Fin.revPerm_apply, this]
  congr 1; push_cast; ring
theorem dual_mul (u t k : GG n v) : Jn n _ * invTranspose (u * t * k) = starGL u * starGL t * (Jn n _ * invTranspose k) := by
  rw [starGL_eq, starGL_eq, inverseTranspose_mul₃, inverseTranspose_mul₃]
  have j := Jn_mul_self_eq_one (n := n) (A := Fv F v)
  calc _ = Jn n _ * invTranspose u * 1 * invTranspose t * 1 * invTranspose k := by simp [mul_assoc]
    _ = _ := by rw [← j]; simp only [mul_assoc]
theorem cs_dual {V' : Type} [AddCommGroup V'] [Module ℂ V'] {π' : Representation ℂ (GG n v) V'} {Λ' : V' →ₗ[ℂ] ℂ} {y' : V'}
    {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (h : IsCasselmanShalika ψ t (Wf π' Λ' y')) :
    IsCasselmanShalika ψ⁻¹ (fun i => (t i)⁻¹) (Wf (tρ π') (tΛ π' Λ') y') := fun u μ k hk hu => by
  have e : Wf (tρ π') (tΛ π' Λ') y' (u * tμ n v μ * k) =
      Wf π' Λ' y' (starGL u * tμ n v (fun i : Fin n => -μ i.rev) * (Jn n _ * invTranspose k)) := by
    rw [← starGL_tμ, ← dual_mul, Wf, Wf, tΛ, LinearMap.comp_apply, tρ_app, pi_mul]
  rw [e, h _ _ _ (mul_mem Jn_mem_integralGL (RankinSelbergGammaFactors.inverseTranspose_mem_integralGL hk)) hu.star, superdiagonalSum_starGL hu, AddChar.inv_apply]
  by_cases a : Antitone μ
  · rw [if_pos a, if_pos (anti_dual.2 a), δ_dual, schur_dual ht a]
  · rw [if_neg a, if_neg (fun b => a (anti_dual.1 b))]
theorem sph_vec (hc : Continuous ψ) (h1 : ψ ≠ 1) (hU : Unram v ψ) {z : Fin m → ℂ} (hz : Antitone fun i => (z i).re) :
    ∃ Λ' y', WeilDeligneDictionary.GenericNewVector.SphericalVectorData ψ z Λ' y' := by
  obtain ⟨Λ', S⟩ := wt_ind hc h1 (good_sg z) fun i => gen_one (good_sg z i) hc h1
  let 𝔣 := trivFam m v
  have U : 𝔣.Unr := ⟨Function.injective_id, fun _ _ _ => MonoidHom.one_apply _⟩
  have χ : 𝔣.IsSat fun _ => 1 := fun _ _ _ => (MonoidHom.one_apply _).trans (one_smul _ _).symm
  obtain ⟨e⟩ := Sph.exists_equiv U.1
  have E : ParabolicInducedSpace (trivialBlocks m) (sg v z) 0 = 𝔣.InducedFamilySpace z := (Lc.ind_tw 0).trans (by rw [add_zero]; rfl)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := ParabolicInducedSpace (trivialBlocks m) (sg v z) 0) Λ'
  have k : ∀ x : (UnramifiedPrincipalSeries₂ v z).Y, L x.1 = Λ' x := fun x => LinearMap.congr_fun hL x
  have w : 𝔣.IsWhittakerFunctional₂ ψ z L := fun u hu ξ p => by
    have := S.w u hu ⟨ξ, E.ge p⟩
    rwa [← k, ← k] at this
  obtain ⟨W, hW⟩ := Sph.exists_isCasselmanShalika hU (𝔣.y (fun _ => 1) z)
  have f := Sph.cs_fam e hU U χ w hW
  have p := E.ge (Sph.ofL_mem_Pi e U χ (Sph.fE (Sph.Φy_L (Sph.y_ne U.1 χ z)) 0))
  have gn := Sph.gen_Pi e U χ hz one_ne_zero
  rw [one_smul] at gn
  have gc := fun c (h : c ≠ 0) => Sph.gen_Pi e U χ hz (c := c) h
  have fK : ∀ κ ∈ IntegralGLSubgroup v (Fin m), rt κ (Sph.ofL e _ (Sph.fE (Sph.Φy_L (Sph.y_ne U.1 χ z)) 0)) =
      Sph.ofL e _ (Sph.fE (Sph.Φy_L (Sph.y_ne U.1 χ z)) 0) := fun κ hκ => funext fun g => by
    simp only [rt, Sph.ofL_apply₂, Sph.auxFamily_zero, ← mul_assoc, (Sph.Φy_L (Sph.y_ne U.1 χ z)).rK κ hκ]
  generalize Sph.ofL e _ (Sph.fE (Sph.Φy_L (Sph.y_ne U.1 χ z)) 0) = φ at f p gn gc fK
  have n0 : L φ ≠ 0 := fun z0 => S.ne (LinearMap.ext fun x => by
    have : 𝔣.InducedFamilySpace z ≤ LinearMap.ker L := gn ▸ Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact (f b).trans (mul_eq_zero_of_left z0 _))
    exact (k x).symm.trans (this (E.le x.2)))
  have q : ∀ g, Wf (UnramifiedPrincipalSeries₂ v z).π Λ' ((L φ)⁻¹ • ⟨φ, p⟩) g = W g := fun g => by
    rw [Wf, map_smul, map_smul, ← k]
    exact (congrArg _ (f g)).trans (inv_mul_cancel_left₀ n0 _)
  have hW' : IsCasselmanShalika ψ (fun i => Xs v (z i)) W := by convert hW using 2; exact (one_mul _).symm
  have K : ∀ κ ∈ IntegralGLSubgroup v (Fin m), W κ = 1 := fun κ hκ => by
    simpa [δnh, show Antitone (0 : Fin m → ℤ) from antitone_const, LC.schur_zero] using hW' 1 0 κ hκ UniT.one
  refine ⟨Λ', (L φ)⁻¹ • ⟨φ, p⟩, S, ?_, ?_, fun κ hκ => ?_, ?_⟩
  · have a1 := q (GeneralLinearGroup.scalar _ (-1))
    have a2 := q 1
    rw [K _ (one_mem _)] at a2
    rw [K _ (mem_integralGLSubgroup.2 ⟨fun i j => by by_cases e : i = j <;> simp [e], fun i j => by
      rw [← map_inv]; by_cases e : i = j <;> simp [e]⟩), Wf, RankinSelbergGammaFactors.X.sgn_spec ⟨_, S⟩] at a1
    rw [Wf, map_one, Module.End.one_apply] at a2
    rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, a2] at a1
    simpa using a1
  · have : Wf (UnramifiedPrincipalSeries₂ v z).π Λ' ((L φ)⁻¹ • ⟨φ, p⟩) = W := funext q
    rw [this]; exact hW'
  · rw [map_smul]
    exact congrArg _ (Subtype.ext (fK κ hκ))
  · have g2 := gc _ (inv_ne_zero n0)
    refine Submodule.map_injective_of_injective (Submodule.injective_subtype (ParabolicInducedSpace (trivialBlocks m) (sg v z) 0)) ?_
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    exact g2.trans E.symm
end loc
end WeilDeligneDictionary.SphericalWhittakerDual
namespace WeilDeligneDictionary.GenericNewVector
theorem sphericalVectorExists_holds : SphericalVectorExists := fun x m ψ z hc hU hz => WeilDeligneDictionary.SphericalWhittakerDual.sph_vec hc (BaseChangeAndInduction.S1.unr_ne hU) hU hz
theorem csD : SphericalWhittakerDual₂ := fun x m V' _ _ π' ψ Λ' y' t hU ht h => WeilDeligneDictionary.SphericalWhittakerDual.cs_dual ht h
end WeilDeligneDictionary.GenericNewVector
end
end
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.SphericalLanglandsType
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl)
open LocalHarmonicAnalysis.ClassTwistDual (class_eq_of_iso cl_rx')
open LocalHarmonicAnalysis.GeometricLemma (IsSegmentClassOf)
open BaseChangeAndInduction.S1 (sg UnramifiedPrincipalSeries₂ good_sg)
open TemperedForms (trivialBlocks)
variable {x : Pt} {n m : ℕ} {ψ : AddChar x.K Circle}
theorem class_sg_eq_twist_trivial (z : Fin m → ℂ) (i) : cl (sg x.v z i) = tw (nu x (z i)) (BaseChangeAndInduction.ch 1) := by
  rw [BaseChangeAndInduction.ch, tw_nu, ← cl_rx' (Fintype.equivFin _).symm]
  refine cl_eq.2 ⟨Fintype.equivOfCardEq (by simp), LinearEquiv.refl ℂ ℂ, fun g y => ?_⟩
  show (‖_‖ : ℂ) ^ z i • y = (‖_‖ : ℂ) ^ z i • (((1 : ℂˣ) : ℂ) • y)
  rw [Units.val_one, one_smul]
  exact congrArg (fun t : x.K => (‖t‖ : ℂ) ^ z i • y) ((Lc.det_reindexGL₂ _ _).trans (Lc.det_reindexGL₂ _ _))
theorem exponent_twist_trivial_character (w : ℂ) : HasCentralExponent₄ ((LocalCoefficients.chr x 1).tw w) w.re := fun ω h u => by
  have := LinearMap.congr_fun (h u) (1 : ℂ)
  change (‖(GeneralLinearGroup.scalar (Fin 1) u).val.det‖ : ℂ) ^ w • (((1 : ℂˣ) : ℂ) • (1 : ℂ)) = (ω u : ℂ) • (1 : ℂ) at this
  have d : (GeneralLinearGroup.scalar (Fin 1) u).val.det = u := by simp [GeneralLinearGroup.scalar]
  rw [d, Units.val_one, one_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
  rw [← this, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 u.ne_zero)]; simp
theorem lType_trivialBlocks_of_antitone {z : Fin m → ℂ} (h : Antitone fun i => (z i).re) : IsLanglandsType (trivialBlocks m) (sg x.v z) := by
  refine ⟨fun i => (z i).re, h, fun i => ⟨1, (LocalCoefficients.chr x 1).tw (z i), 0, ?_, exponent_twist_trivial_character _⟩⟩
  have c1 : Continuous (1 : Chr x) := continuous_const
  have c : Cu (tw (nu x (z i)) (BaseChangeAndInduction.ch 1)) := (cuspidal_charClass c1).tw (nu_cont _)
  have s : SC ((LocalCoefficients.chr x 1).tw (z i)) := Lc.tw_eq (LocalCoefficients.chr x 1) (z i) ▸ ZelevinskyClassification.supercuspidal_charTwist (LocalCoefficients.Loc.sc_chr c1) (nu_cont (z i))
  refine IsSegmentClassOf.any s ?_
  have := SG_qs_of_cu (p := (tw (nu x (z i)) (BaseChangeAndInduction.ch 1), 0)) c
  rw [segmentClass_zero c] at this
  rw [class_sg_eq_twist_trivial, ← tw_nu]
  exact this
theorem lFactor_of_class_eq {ρ τ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} {P} (g : ρ.Good) (g' : τ.Good) (e : cl ρ = cl τ)
    (h : LF τ ρ' ψ P) : LF ρ ρ' ψ P := (Ld.Eqv.le (Ld.eqv_iso g g' (iso_of_class_eq₂ g g' e)) Ld.Eqv.rfl).2 h
theorem main (G : GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (w : Generic ρ ψ)
    {z : Fin m → ℂ} (h : Antitone fun i => (z i).re) {Q} (L : LF ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q) :
    Q = ∏ j, Ld.sh x.v (z j) (InverseLocalLPolynomial ψ (cl ρ) (BaseChangeAndInduction.ch 1)) := by
  have c1 : Continuous (1 : Chr x) := continuous_const
  have cu : Cu (BaseChangeAndInduction.ch (1 : Chr x)) := cuspidal_charClass c1
  have p : 0 < dm (cl ρ) := by rw [dm_class_eq_card g]; simpa
  obtain ⟨M, s⟩ := exists_isUnlinkedSegmentProduct G p ((generic_class_iff_generic g).2 w)
  have e1 := lPolynomial_eq_prod_segments G p (dm_qs_pos (p := (BaseChangeAndInduction.ch 1, 0)) cu) s (isUnlinkedSegmentProduct_qs_singleton (p := (BaseChangeAndInduction.ch 1, 0)) cu)
  rw [Multiset.map_singleton, segmentClass_zero cu] at e1
  have k1 := s.cu.gn G
  obtain ⟨n', β, π, gi, e, t, f⟩ := exists_langlands_type_induction s
  obtain rfl : n' = n := by simpa [dm_class_eq_card gi, dm_class_eq_card g] using congrArg dm e
  rw [f] at k1 e1
  replace k1 := fun i => Multiset.forall_mem_map_iff.1 k1 i (Finset.mem_univ i)
  have cz : ∀ j, Cu (cl (sg x.v z j)) := fun j => class_sg_eq_twist_trivial z j ▸ cu.tw (nu_cont _)
  rw [LocalHarmonicAnalysis.j94 x n' m β (trivialBlocks m) π (sg x.v z) ψ Q (fun i j => InverseLocalLPolynomial ψ (cl (π i)) (cl (sg x.v z j))) hn hm G t (lType_trivialBlocks_of_antitone h)
    (lFactor_of_class_eq gi g e L) fun i j => by
      have := isLFactor_lPolynomial G (ρ := reindexToFin (π i)) (ρ' := reindexToFin (sg x.v z j))
      simp only [reindexToFin, cl_rx'] at this; exact this (k1 i).1 (cz j).pos (k1 i).2 ((cz j).gp G), Finset.prod_comm, e1]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : LpM ψ (Finset.univ.val.map fun i => cl (π i)) {BaseChangeAndInduction.ch 1} = ∏ i, InverseLocalLPolynomial ψ (cl (π i)) (BaseChangeAndInduction.ch 1) := by
    simp only [LpM, Multiset.map_map, Multiset.map_singleton, Multiset.prod_singleton]; rfl
  rw [this, Ld.sh, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [class_sg_eq_twist_trivial, ← lp_tw_move G (k1 i).1 cu.pos (k1 i).2 (cu.gp G) (nu_cont _), lp_nu G (k1 i).1 cu.pos (k1 i).2 (cu.gp G), Ld.sh]
end WeilDeligneDictionary.SphericalLanglandsType
namespace WeilDeligneDictionary.GenericNewVector
open AutomorphicRepresentationsGL BaseChangeAndInduction
theorem lOrd : LFactorLanglandsOrder := fun x m ρ ψ Λ P Pd c f D z Q Qd η h L => by
  have G : WeilDeligneTheory.GoodPsi x ψ := ⟨D.ws.c, D.ws.c1⟩
  have g : ρ.Good := ⟨D.ws.s, D.ws.i⟩
  have c1 : Continuous (1 : Chr x) := continuous_const
  obtain ⟨y, hy⟩ := D.ws.one
  have w : Generic ρ ψ := ⟨_, D.ws.wh.2 ⟨y, rfl⟩, fun e => by simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, hy] using congrFun e 1⟩
  have e := (AutomorphicTensorProduct.lp_le G m.succ_pos one_pos g (good_chr c1) w (S1.generic_of_rank_one₂ (good_chr c1) G.1 G.2) D.le).1
  rw [SphericalLanglandsType.main G m.succ_pos D.pos g w h (.inl ⟨m.lt_succ_self, L.1⟩), ch, e]
  rfl
end WeilDeligneDictionary.GenericNewVector
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.NewVectorPolynomialUniqueness
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction BaseChangeAndInduction.S1 WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
theorem eq_of_ne0 {p q : ℂ[X]} (h : ∀ u : ℂ, u ≠ 0 → p.eval u = q.eval u) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun u hu => h u hu)
theorem poly_mono {R U : ℂ[X]} {A B : ℂ} {d : ℤ} (hR : R.eval 0 = 1) (hU : U.eval 0 = 1) (hB : B ≠ 0)
    (h : ∀ u : ℂ, u ≠ 0 → A * R.eval u = B * u ^ d * U.eval u) : d = 0 ∧ A = B ∧ R = U := by
  have U0 : U ≠ 0 := by rintro rfl; simp at hU
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · have e : C A * R = C B * X ^ n * U := eq_of_ne0 fun u hu => by simpa using h u hu
    have e0 := congrArg (eval 0) e
    simp only [eval_mul, eval_C, eval_pow, eval_X, hR, hU, mul_one] at e0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, mul_one] at e0
      subst e0
      simp only [pow_zero, mul_one] at e
      have C0 : (C A : ℂ[X]) ≠ 0 := by simpa using hB
      exact ⟨by simp, rfl, mul_left_cancel₀ C0 e⟩
    · rw [zero_pow hn.ne', mul_zero] at e0
      subst e0
      have C0 : (C B : ℂ[X]) ≠ 0 := by simpa using hB
      exact absurd (show C B * X ^ n * U = 0 by rw [← e]; simp) (mul_ne_zero (mul_ne_zero C0 (pow_ne_zero _ X_ne_zero)) U0)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : C A * R = C B * U := eq_of_ne0 fun u hu => by simpa using h u hu
      have e0 := congrArg (eval 0) e
      simp only [eval_mul, eval_C, hR, hU, mul_one] at e0
      subst e0
      have C0 : (C A : ℂ[X]) ≠ 0 := by simpa using hB
      exact ⟨by simp, rfl, mul_left_cancel₀ C0 e⟩
    · have e : C A * R * X ^ n = C B * U := eq_of_ne0 fun u hu => by
        have := h u hu
        simp only [eval_mul, eval_C, eval_pow, eval_X, this, _root_.zpow_neg, zpow_natCast]
        field_simp
      have e0 := congrArg (eval 0) e
      simp only [eval_mul, eval_C, eval_pow, eval_X, hU, mul_one, zero_pow hn.ne', mul_zero] at e0
      exact absurd e0.symm hB
theorem scaledProduct_eval {m : ℕ} (P : ℂ[X]) (t : Fin m → ℂ) (u : ℂ) : (scaledProduct P t).eval u = ∏ j, P.eval (t j * u) := by
  simp [scaledProduct, eval_prod, eval_comp]
section
variable {x : WeilDeligneTheory.Pt}
theorem clear2 {A B : ℂ → ℂ} {U V : ℂ[X]} (w : ℂ) (cA : Continuous A) (cB : Continuous B) (dU : U.eval 0 = 1) (dV : V.eval 0 = 1)
    (h : MeromorphicEq (fun s => A s / evq x.v U (1 - s)) fun s => B s / evq x.v V (1 - (s + w))) (s) :
    A s * evq x.v V (1 - (s + w)) = B s * evq x.v U (1 - s) := by
  have D : Differentiable ℂ (Xs x.v) := differentiable_neg.const_cpow (.inl qc0)
  have D1 : Differentiable ℂ fun s => U.eval (Xs x.v (1 - s)) := U.differentiable.comp (D.comp (by fun_prop))
  have D2 : Differentiable ℂ fun s => V.eval (Xs x.v (1 - (s + w))) := V.differentiable.comp (D.comp (by fun_prop))
  obtain ⟨s0, h0⟩ := (ev_refl (v := x.v) dU).exists
  obtain ⟨s1, h1⟩ := (ev_refl (v := x.v) dV).exists
  have h1' : (fun s => V.eval (Xs x.v (1 - (s + w)))) (s1 - w) ≠ 0 := by simpa using h1
  refine congrFun (MeromorphicEq.eq_of_cont (f := fun s => A s * evq x.v V (1 - (s + w))) (g := fun s => B s * evq x.v U (1 - s)) ?_
    (cA.mul D2.continuous) (cB.mul D1.continuous)) s
  filter_upwards [h, (isMeromorphicNowhereLocallyZero_of_entire D1 h0).ne, (isMeromorphicNowhereLocallyZero_of_entire D2 h1').ne] with s p q r
  exact (div_eq_div_iff q r).1 p
end
open TemperedForms (trivFam trivialBlocks trivSq)
variable {x : WeilDeligneTheory.Pt} {m : ℕ} {ρ : Rp (GG (m + 1) x.v)} {ψ : AddChar x.K Circle} {Λ : ρ.Y →ₗ[ℂ] ℂ} {P Pd : ℂ[X]} {c : ℂ} {f : ℤ}
theorem blockFE (D : Dat x m ρ ψ Λ P Pd c f) (z : Fin m → ℂ) (i : Fin (trivialBlocks m).r) {Q Qd η}
    (l : HasPairLAndEpsilonFactors ρ (reindexToFin (sg x.v z i)) ψ Q Qd η) (s) :
    η s * evq x.v Q s * evq x.v Pd (1 - (s + z i)) =
      c * Xs x.v (s + z i) ^ f * evq x.v P (s + z i) * evq x.v Qd (1 - s) := by
  have S := D.ws
  have hn : 0 < m + 1 := Nat.succ_pos m
  have G : WeilDeligneTheory.GoodPsi x ψ := ⟨S.c, S.c1⟩
  have g : ρ.Good := ⟨S.s, S.i⟩
  obtain ⟨y, hy⟩ := S.one
  have w : AutomorphicRepresentationsGL.Generic ρ ψ := ⟨_, ⟨Λ, S.w, y, rfl⟩, fun e => by
    have := congrFun e 1
    simp [hy] at this⟩
  have gi := gen_one (good_sg (v := x.v) z i) G.1 G.2
  have go : (reindexToFin (sg x.v z i)).Good := Lc.good_reidx (Fintype.equivFin _).symm (good_sg (v := x.v) z i)
  have c1 : Continuous (1 : Chr x) := continuous_const
  have w1 : AutomorphicRepresentationsGL.Generic (LocalCoefficients.chr x 1) ψ := generic_of_rank_one₂ (good_chr c1) G.1 G.2
  have a := gamLE x _ _ ρ _ ψ hn (card_B i) G g go w gi
  have b := gamLE x _ _ ρ _ ψ hn one_pos G g (good_chr c1) w w1
  have d : 0 < LinkedSegments.dm (LinkedSegments.cl ρ) := by rw [LinkedSegments.dm_class_eq_card g]; simp
  have o := gamOps x ψ (LinkedSegments.cl ρ) (ch 1) G d (by rw [dim_charClass c1]; exact one_pos) ((generic_class_iff_generic g).2 w) ((generic_class_iff_generic (good_chr c1)).2 w1)
  have e : LinkedSegments.cl (reindexToFin (sg x.v z i)) = tw (nu x (z i)) (ch 1) := by
    rw [ch, tw_nu]
    refine LinkedSegments.cl_eq.2 ⟨Fintype.equivOfCardEq (by simp), LinearEquiv.refl ℂ ℂ, fun g y => ?_⟩
    show (‖_‖ : ℂ) ^ z i • y = (‖_‖ : ℂ) ^ z i • (((1 : ℂˣ) : ℂ) • y)
    rw [Units.val_one, one_smul]
    exact congrArg (fun t : x.K => (‖t‖ : ℂ) ^ z i • y) ((Lc.det_reindexGL₂ _ _).trans (Lc.det_reindexGL₂ _ _))
  have h1 : MeromorphicEq (rankinSelbergGammaFactor ρ (reindexToFin (sg x.v z i)) ψ) fun s => rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ (s + z i) := by
    rw [← a.2.1, e]
    refine (o.2.1 _ (nu_cont _)).symm.trans ((o.2.2.1 _).trans ?_)
    rw [ch, b.2.1]
    exact Filter.EventuallyEq.rfl
  rw [funext (a.1 _ _ _ l)] at h1
  simp only [b.1 _ _ _ D.le] at h1
  have cQ : Continuous fun s => η s * evq x.v Q s := by
    obtain ⟨a', k, -, e'⟩ := Ja.mono_LE g go G.1 G.2 w gi l
    simp only [funext e', cpow_neg_mul_eq_residueCardPow_zpow]
    exact (continuous_const.mul (continuous_residueCardPow_zpow k)).mul (Q.continuous.comp (continuous_neg.const_cpow (.inl qc0)))
  have cP : Continuous fun s => c * Xs x.v (s + z i) ^ f * evq x.v P (s + z i) :=
    (continuous_const.mul ((continuous_residueCardPow_zpow f).comp (continuous_add_const _))).mul
      (P.continuous.comp ((continuous_neg.const_cpow (.inl qc0)).comp (continuous_add_const _)))
  exact clear2 (z i) cQ cP (LE.one l).2 (LE.one D.le).2 h1 s
end WeilDeligneDictionary.NewVectorPolynomialUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.NewVectorPolynomialUniqueness
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction BaseChangeAndInduction.S1 WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open TemperedForms (trivFam trivialBlocks trivSq)
variable {x : WeilDeligneTheory.Pt} {m : ℕ} {ρ : Rp (GG (m + 1) x.v)} {ψ : AddChar x.K Circle} {Λ : ρ.Y →ₗ[ℂ] ℂ} {P Pd : ℂ[X]} {c : ℂ} {f : ℤ}
theorem pairFE (LO : LFactorLanglandsOrder) (D : Dat x m ρ ψ Λ P Pd c f) {z : Fin m → ℂ} (hz : ∀ i, (z i).re = 0) {Q Qd η}
    (L : LEpsilonFactorsOfLt ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q Qd η) (s) :
    η s * (scaledProduct Pd fun i => (Xs x.v (z i))⁻¹).eval (Xs x.v (1 - s)) =
      c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ ((m : ℤ) * f) * Qd.eval (Xs x.v (1 - s)) := by
  have S := D.ws
  have hm := D.pos
  have hn : 0 < m + 1 := Nat.succ_pos m
  have G : WeilDeligneTheory.GoodPsi x ψ := ⟨S.c, S.c1⟩
  have g : ρ.Good := ⟨S.s, S.i⟩
  obtain ⟨y, hy⟩ := S.one
  have w : AutomorphicRepresentationsGL.Generic ρ ψ := ⟨_, ⟨Λ, S.w, y, rfl⟩, fun e => by
    have := congrFun e 1
    simp [hy] at this⟩
  have hQ : Q = scaledProduct P fun i => Xs x.v (z i) := LO x m ρ ψ Λ P Pd c f D z Q Qd η
    (fun i j _ => by show (z j).re ≤ (z i).re; rw [hz, hz]) L
  have Lz : HasPairLAndEpsilonFactors ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q Qd η := .inl ⟨Nat.lt_succ_self m, L⟩
  have gi := fun i => gen_one (good_sg (v := x.v) z i) G.1 G.2
  have go : ∀ i, (reindexToFin (sg x.v z i)).Good := fun i => Lc.good_reidx (Fintype.equivFin _).symm (good_sg (v := x.v) z i)
  choose Q' Qd' η' l using fun i => exists_LE hn (card_B i) (wt_good G.1 G.2 g w) (wt_good G.1 G.2 (go i) (gi i))
  have M := (j31 x m (m + 1) _ (sg x.v z) ρ ψ Q Qd η Q' Qd' η' hm hn G (fun i => ⟨good_sg z i, gi i⟩) g w).2 Lz l
  have wI := wt_ind G.1 G.2 (good_sg z) gi
  have Q1 : Q ≠ 0 := by rintro rfl; simpa using (LE.one Lz).1
  have hT : ∀ s, (scaledProduct Pd fun i => (Xs x.v (z i))⁻¹).eval (Xs x.v (1 - s)) = ∏ i : Fin m, evq x.v Pd (1 - (s + z i)) := fun s => by
    rw [scaledProduct_eval]
    refine Finset.prod_congr rfl fun i _ => ?_
    show _ = Pd.eval (Xs x.v (1 - (s + z i)))
    rw [show 1 - (s + z i) = (1 - s) + -z i by ring, residueCardPow_add, Xs_neg_eq_inv, mul_comm]
  have hV : ∀ s, evq x.v Q s = ∏ i : Fin m, evq x.v P (s + z i) := fun s => by
    show Q.eval (Xs x.v s) = _
    rw [hQ, scaledProduct_eval]
    refine Finset.prod_congr rfl fun i _ => ?_
    show _ = P.eval (Xs x.v (s + z i))
    rw [residueCardPow_add, mul_comm]
  have E : ∀ᶠ s in lR, η s * (scaledProduct Pd fun i => (Xs x.v (z i))⁻¹).eval (Xs x.v (1 - s)) =
      c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ ((m : ℤ) * f) * Qd.eval (Xs x.v (1 - s)) := by
    filter_upwards [eventually_all.2 fun i => ev_refl (v := x.v) (LE.one (l i)).2, poly_ev (v := x.v) Q1] with s q q2
    have W0 : ∏ i, evq x.v (Qd' i) (1 - s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => q i
    have V0 : evq x.v Q s ≠ 0 := q2
    have key : (∏ i, η' i s * evq x.v (Q' i) s) * (∏ i : Fin m, evq x.v Pd (1 - (s + z i))) =
        (∏ i : Fin m, c * Xs x.v (s + z i) ^ f * evq x.v P (s + z i)) * ∏ i, evq x.v (Qd' i) (1 - s) := by
      exact Finset.prod_mul_distrib.symm.trans ((Finset.prod_congr rfl fun i _ => blockFE D z i (l i) s).trans Finset.prod_mul_distrib)
    have pr : (∏ i : Fin m, c * Xs x.v (s + z i) ^ f * evq x.v P (s + z i)) =
        c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ ((m : ℤ) * f) * evq x.v Q s := by
      have a2 : ∏ i : Fin m, Xs x.v (s + z i) ^ f = (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ ((m : ℤ) * f) := by
        simp only [residueCardPow_add, mul_zpow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_zpow]
        rw [mul_comm (m : ℤ), _root_.zpow_mul, zpow_natCast]
        exact mul_comm _ _
      rw [hV, Finset.prod_mul_distrib, Finset.prod_mul_distrib, a2]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hT]
    change η s * _ = _ * evq x.v Qd (1 - s)
    refine mul_right_cancel₀ (mul_ne_zero V0 W0) ?_
    have M' := M s
    linear_combination (∏ i : Fin m, evq x.v Pd (1 - (s + z i))) * M' + evq x.v Qd (1 - s) * key +
      evq x.v Qd (1 - s) * (∏ i, evq x.v (Qd' i) (1 - s)) * pr
  have F := La.ext (e := fun s => η s * (scaledProduct Pd fun i => (Xs x.v (z i))⁻¹).eval (Xs x.v (1 - s)))
    (e' := fun s => c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ ((m : ℤ) * f) * Qd.eval (Xs x.v (1 - s)))
    ((epsilon_laurent_of_lEpsilonFactors (wt_good G.1 G.2 g w) wI Lz).mul (La.refl (isLaurentPolynomialIn_eval _)))
    (((isLaurentPolynomialIn_const _).mul (laurent_residuePower_zpow _)).mul (La.refl (isLaurentPolynomialIn_eval _))) E
  exact congrFun F s
theorem scaledProduct_eval_zero {P : ℂ[X]} (h : P.eval 0 = 1) (t : Fin m → ℂ) : (scaledProduct P t).eval 0 = 1 := by
  rw [scaledProduct_eval]; simp [h]
theorem uni_core (LO : LFactorLanglandsOrder) (D : Dat x m ρ ψ Λ P Pd c f) {z : Fin m → ℂ} (hz : ∀ i, (z i).re = 0) {Q Qd η}
    (L : LEpsilonFactorsOfLt ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q Qd η) : Qd = scaledProduct Pd (fun i => (Xs x.v (z i))⁻¹) ∧
      ∀ s, η s = c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ (m * f) := by
  have S := D.ws
  have Lz : HasPairLAndEpsilonFactors ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q Qd η := .inl ⟨Nat.lt_succ_self m, L⟩
  obtain ⟨a, k, a0, e⟩ := Ja.mono_lt S (Nat.lt_succ_self m) L
  have ev : ∀ s, η s = a * Xs x.v s ^ k := fun s => by rw [e, cpow_neg_mul_eq_residueCardPow_zpow]
  set B := c ^ m * (∏ i, Xs x.v (z i)) ^ f with hB
  have B0 : B ≠ 0 := mul_ne_zero (pow_ne_zero _ D.ne) (zpow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => residueCardNegPow_ne_zero _))
  have q0 : Xs x.v (-1) ≠ 0 := residueCardNegPow_ne_zero _
  have X1 : ∀ s, Xs x.v s = Xs x.v 1 * (Xs x.v (1 - s))⁻¹ := fun s => by
    rw [← Xs_neg_eq_inv, ← residueCardPow_add]; congr 1; ring
  have H : ∀ u : ℂ, u ≠ 0 → (a * Xs x.v 1 ^ k * Xs x.v 1 ^ (-((m : ℤ) * f))) * (scaledProduct Pd fun i => (Xs x.v (z i))⁻¹).eval u =
      B * u ^ (k - (m : ℤ) * f) * Qd.eval u := fun u hu => by
    obtain ⟨w, hw⟩ := Sph.exists_log x.v hu
    have hu' : Xs x.v (1 - (1 + w)) = u := by
      rw [show 1 - (1 + w) = -w by ring, Xs, neg_neg, hw]
    have P1 := pairFE LO D hz L (1 + w)
    rw [hu', ev, X1 (1 + w), hu', mul_zpow, mul_zpow, _root_.inv_zpow, _root_.inv_zpow, ← hB] at P1
    have U0 : u ^ k ≠ 0 := zpow_ne_zero _ hu
    have V0 : u ^ ((m : ℤ) * f) ≠ 0 := zpow_ne_zero _ hu
    have r0 : Xs x.v 1 ^ ((m : ℤ) * f) ≠ 0 := zpow_ne_zero _ (residueCardNegPow_ne_zero _)
    rw [_root_.zpow_neg, zpow_sub₀ hu]
    generalize (scaledProduct Pd fun i => (Xs x.v (z i))⁻¹).eval u = R at P1 ⊢
    generalize Qd.eval u = T at P1 ⊢
    generalize Xs x.v 1 ^ k = p at P1 ⊢
    generalize Xs x.v 1 ^ ((m : ℤ) * f) = r at P1 r0 ⊢
    generalize u ^ k = U at P1 U0 ⊢
    generalize u ^ ((m : ℤ) * f) = V at P1 V0 ⊢
    calc a * p * r⁻¹ * R = (a * (p * U⁻¹) * R) * (U * r⁻¹) := by field_simp
      _ = B * (U / V) * T := by rw [P1]; field_simp
  obtain ⟨d, A, R⟩ := poly_mono (scaledProduct_eval_zero (LE.one D.le).2 _) (LE.one Lz).2 B0 H
  have kk : k = (m : ℤ) * f := by omega
  subst kk
  refine ⟨R.symm, fun s => ?_⟩
  have A' : a = B := by
    have t := residueCardNegPow_ne_zero (v := x.v) 1
    rw [← A, _root_.zpow_neg]; field_simp
  rw [ev, A']
end WeilDeligneDictionary.NewVectorPolynomialUniqueness
namespace WeilDeligneDictionary.GenericNewVector
theorem lUni : LFactorLanglandsOrder → LEpsilonUnitaryPrincipalSeries := fun LO _ _ _ _ _ _ _ _ _ _ D z _ _ _ hz L => WeilDeligneDictionary.NewVectorPolynomialUniqueness.uni_core LO D hz L
end WeilDeligneDictionary.GenericNewVector
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeilDeligneDictionary.WhittakerSchurSeries
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL
open WeilDeligneDictionary.GenericNewVector
variable {m : ℕ}
theorem sym_zero : SymL (fun _ : Fin m → ℂ => 0) :=
  ⟨⟨0, 0, fun t _ => by simp⟩, fun _ _ _ => rfl⟩
theorem sym_add {G H : (Fin m → ℂ) → ℂ} (a : SymL G) (b : SymL H) : SymL fun t => G t + H t := by
  obtain ⟨⟨p, N, hp⟩, a2⟩ := a
  obtain ⟨⟨r, M, hr⟩, b2⟩ := b
  refine ⟨⟨p * (∏ i, MvPolynomial.X i) ^ M + r * (∏ i, MvPolynomial.X i) ^ N, N + M, fun t ht => ?_⟩, fun s t ht => ?_⟩
  · simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X, ← hp t ht, ← hr t ht]
    ring
  · show G (t ∘ s) + H (t ∘ s) = G t + H t
    rw [a2 s t ht, b2 s t ht]
theorem sym_mul (c : ℂ) {G : (Fin m → ℂ) → ℂ} (a : SymL G) : SymL fun t => c * G t := by
  obtain ⟨⟨p, N, hp⟩, a2⟩ := a
  refine ⟨⟨MvPolynomial.C c * p, N, fun t ht => ?_⟩, fun s t ht => ?_⟩
  · simp only [map_mul, MvPolynomial.eval_C, ← hp t ht]
    ring
  · show c * G (t ∘ s) = c * G t
    rw [a2 s t ht]
theorem sym_sum {I : Type} (T : Finset I) (c : I → ℂ) {G : I → (Fin m → ℂ) → ℂ} (h : ∀ i, SymL (G i)) :
    SymL fun t => ∑ i ∈ T, c i * G i t := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using sym_zero
  | insert a T n ih =>
    simp only [Finset.sum_insert n]
    exact sym_add (sym_mul _ (h a)) ih
def hP (k : ℤ) : MvPolynomial (Fin m) ℂ := if 0 ≤ k then MvPolynomial.hsymm (Fin m) ℂ k.toNat else 0
theorem hP_eval (t : Fin m → ℂ) (k : ℤ) : MvPolynomial.eval t (hP k) = hc t k := by
  rw [hP, hc]; split_ifs <;> simp
theorem prod_ne {t : Fin m → ℂ} (h : Tor t) : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h i
theorem exists_schur_mul_prod_pow_eq_eval (μ : Fin m → ℤ) : ∃ (p : MvPolynomial (Fin m) ℂ) (N : ℕ), ∀ t, Tor t →
    schur μ t * (∏ i, t i) ^ N = MvPolynomial.eval t p := by
  refine ⟨(∏ i, MvPolynomial.X i) ^ (lastZ μ).toNat *
    (Matrix.of fun i j : Fin m => (hP (μ i - lastZ μ - i + j) : MvPolynomial (Fin m) ℂ)).det, (-lastZ μ).toNat, fun t ht => ?_⟩
  have e : MvPolynomial.eval t (Matrix.of fun i j : Fin m => (hP (μ i - lastZ μ - i + j) : MvPolynomial (Fin m) ℂ)).det =
      (Matrix.of fun i j : Fin m => hc t (μ i - lastZ μ - i + j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [hP_eval]
  have z : (∏ i, t i) ^ lastZ μ * (∏ i, t i) ^ (-lastZ μ).toNat = (∏ i, t i) ^ (lastZ μ).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (prod_ne ht)]
    congr 1
    omega
  simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_X, e, schur]
  rw [← z]
  ring
theorem schur_sym (μ : Fin m → ℤ) : SymL (schur μ) :=
  ⟨exists_schur_mul_prod_pow_eq_eval μ, fun s t _ => SymplecticTransfer.PolynomialSectionFamilies.schur_perm s μ t⟩
theorem prod_zpow_eq_zpow_sum₁₇ {u : ℂ} (h : u ≠ 0) {I : Type} (T : Finset I) (f : I → ℤ) : ∏ i ∈ T, u ^ f i = u ^ ∑ i ∈ T, f i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T n ih => rw [Finset.prod_insert n, Finset.sum_insert n, zpow_add₀ h, ih]
theorem hc_scal {u : ℂ} (h : u ≠ 0) (t : Fin m → ℂ) (k : ℤ) : hc (u • t) k = u ^ k * hc t k := by
  rw [WhittakerFunctionals.hc_eq, WhittakerFunctionals.hc_eq]
  split_ifs with e
  · have : ∀ n : ℕ, WhittakerFunctionals.CompleteHomogeneousEval (u • t) n = u ^ n * WhittakerFunctionals.CompleteHomogeneousEval t n := fun n => by
      simp only [WhittakerFunctionals.CompleteHomogeneousEval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : s.1.map (u • t) = s.1.map (fun a => u * t a) := rfl
      have c : Multiset.card s.1 = n := s.2
      rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, c]
    rw [this, ← zpow_natCast, Int.toNat_of_nonneg e]
  · simp
theorem schur_hom (μ : Fin m → ℤ) {u : ℂ} (h : u ≠ 0) (t : Fin m → ℂ) : schur μ (u • t) = u ^ (∑ i, μ i) * schur μ t := by
  have e : (Matrix.of fun i j : Fin m => hc (u • t) (μ i - lastZ μ - i + j)) =
      Matrix.of fun i j : Fin m => u ^ (μ i - lastZ μ - i) * (u ^ (j.val : ℤ) * hc t (μ i - lastZ μ - i + j)) := by
    ext i j
    simp only [of_apply]
    rw [hc_scal h, zpow_add₀ h, mul_assoc]
  have d := Matrix.det_mul_column (fun i : Fin m => u ^ (μ i - lastZ μ - i))
    (Matrix.of fun i j : Fin m => u ^ (j.val : ℤ) * hc t (μ i - lastZ μ - i + j))
  have d2 := Matrix.det_mul_row (fun j : Fin m => u ^ (j.val : ℤ)) (Matrix.of fun i j : Fin m => hc t (μ i - lastZ μ - i + j))
  simp only [of_apply] at d d2
  have p : ∏ i, (u • t) i = u ^ (m : ℤ) * ∏ i, t i := by
    simp [Finset.prod_mul_distrib]
  rw [schur, schur, e, d, d2, p, mul_zpow, prod_zpow_eq_zpow_sum₁₇ h, prod_zpow_eq_zpow_sum₁₇ h]
  have s : u ^ ((m : ℤ) * lastZ μ) * (u ^ (∑ i : Fin m, (μ i - lastZ μ - i)) * u ^ (∑ i : Fin m, (i.val : ℤ))) = u ^ ∑ i, μ i := by
    rw [← zpow_add₀ h, ← zpow_add₀ h]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← _root_.zpow_mul, ← s]
  ring
end WeilDeligneDictionary.WhittakerSchurSeries
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.WhittakerSchurSeries
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction.S1
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open WeilDeligneDictionary.GenericNewVector
theorem anti_of {m : ℕ} {μ : Fin m → ℤ} (h : ∀ i j : Fin m, j.val = i.val + 1 → μ j ≤ μ i) : Antitone μ := by
  rcases m with _ | k
  · exact fun a => a.elim0
  · exact Fin.antitone_iff_succ_le.2 fun i => h i.castSucc i.succ (by simp)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG (m + 1) v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
theorem coef_ne {μ} (h : torusWhittakerCoeff π Λ y μ ≠ 0) : Wf π Λ y (emb m.le_succ (tμ m v μ)) ≠ 0 :=
  right_ne_zero_of_mul h
theorem coef_anti (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ) (U : Unram v ψ) (K : IsIntegralGLFixed π y) {μ} (h : torusWhittakerCoeff π Λ y μ ≠ 0) : Antitone μ :=
  anti_of fun i j l => by
    have := dom (π := π.comp (emb m.le_succ)) (unr_cond U) (fun u hu y => by
      rw [← emb_sup m.le_succ]; exact S.w _ (emb_uni _ hu) y) K (coef_ne h) i j l
    omega
theorem coef_low (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ) : ∃ L : ℕ, ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i := by
  obtain ⟨L, hL⟩ := exists_support_whittaker_emb (whittakerTypeFunctional_of_mirabolic S) y
  exact ⟨L, fun μ h => hL μ 1 (one_mem _) (by rw [mul_one]; exact coef_ne h)⟩
def antitoneWeightsOfDegree (L : ℕ) (N : ℤ) : Finset (Fin m → ℤ) := by
  classical
  exact ((fin_deg (m := m) L N).subset (t := {μ | ((∀ i, -(L : ℤ) ≤ μ i) ∧ ∑ i, μ i = N) ∧ Antitone μ}) fun μ h => h.1).toFinset
theorem mem_wts_iff {L : ℕ} {N : ℤ} {μ : Fin m → ℤ} : μ ∈ antitoneWeightsOfDegree L N ↔ ((∀ i, -(L : ℤ) ≤ μ i) ∧ ∑ i, μ i = N) ∧ Antitone μ := by
  simp [antitoneWeightsOfDegree]
theorem ser_fin {L : ℕ} (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) (N : ℤ) (t : Fin m → ℂ) :
    zetaSeriesCoeff π Λ y N t = Xs v (-(1 / 2)) ^ N * ∑ μ ∈ antitoneWeightsOfDegree L N, torusWhittakerCoeff π Λ y μ * schur μ t := by
  rw [zetaSeriesCoeff]
  congr 1
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext μ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe, mem_wts_iff]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨⟨⟨hL μ (left_ne_zero_of_mul c), b⟩, a⟩, c⟩
  · rintro ⟨⟨⟨a, b⟩, d⟩, c⟩
    exact ⟨⟨d, b⟩, c⟩
end
end WeilDeligneDictionary.WhittakerSchurSeries
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction.S1 WeilDeligneDictionary.WhittakerSchurSeries
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
theorem ser : Ser := by
  intro x m V _ _ π ψ Λ y S U K
  classical
  obtain ⟨L, hL⟩ := coef_low (y := y) S
  refine ⟨fun μ h => coef_anti S U K h, ⟨L, hL⟩, fun N => ?_, fun N t u ht hu => ?_, ?_⟩
  · have := sym_mul (Xs x.v (-(1 / 2)) ^ N) (sym_sum (antitoneWeightsOfDegree L N) (torusWhittakerCoeff π Λ y) (G := fun μ => schur μ) schur_sym)
    exact (funext fun t => ser_fin hL N t : zetaSeriesCoeff π Λ y N = _) ▸ this
  · have e : ∀ μ ∈ antitoneWeightsOfDegree (m := m) L N, torusWhittakerCoeff π Λ y μ * schur μ (u • t) = u ^ N * (torusWhittakerCoeff π Λ y μ * schur μ t) := fun μ h => by
      rw [schur_hom μ hu, (mem_wts_iff.1 h).1.2]
      ring
    rw [ser_fin hL, ser_fin hL, Finset.sum_congr rfl e, ← Finset.mul_sum]
    ring
  intro V' _ _ π' Λ' y' t S' cs
  have T := whittakerTypeFunctional_of_mirabolic S
  have C := convergent_f0 T S' m.lt_succ_self (y, y')
  set f := f0 π Λ π' Λ' m.le_succ (y, y') with hf
  have aq : ∀ μ, aμ f μ = torusWhittakerCoeff π Λ y μ * if Antitone μ then schur μ t else 0 := fun μ => by
    have p := (Sph.δnh_pos (v := x.v) (n := m) μ).ne'
    have pc : (δnh x.v μ : ℂ) ≠ 0 := by exact_mod_cast p
    rw [aμ_of (C := Wf π Λ y (emb m.le_succ (tμ m x.v μ)) * if Antitone μ then (δnh x.v μ : ℂ) * schur μ t else 0) fun κ a => by
      have e : Wf π Λ y (emb m.le_succ (tμ m x.v μ * κ)) = Wf π Λ y (emb m.le_succ (tμ m x.v μ)) := by
        rw [Wf, Wf, map_mul, pi_mul, K κ a]
      have c : Wf π' Λ' y' (tμ m x.v μ * κ) = if Antitone μ then (δnh x.v μ : ℂ) * schur μ t else 0 := by
        simpa using cs 1 μ κ a UniT.one
      rw [hf, f0, e, c]]
    rw [torusWhittakerCoeff]
    split_ifs
    · push_cast
      field_simp
    · simp
  have cq : ∀ N, cN f N = ∑ μ ∈ antitoneWeightsOfDegree L N, torusWhittakerCoeff π Λ y μ * schur μ t := fun N => by
    rw [cN, tsum_subtype, tsum_eq_sum (s := antitoneWeightsOfDegree L N) fun μ h => ?_]
    · refine Finset.sum_congr rfl fun μ h => ?_
      rw [Set.indicator_of_mem (by simpa using (mem_wts_iff.1 h).1.2), aq, if_pos (mem_wts_iff.1 h).2]
    · by_cases a : ∑ i, μ i = N
      · rw [Set.indicator_of_mem (by simpa using a), aq]
        by_cases b : Antitone μ
        · have : torusWhittakerCoeff π Λ y μ = 0 := by_contra fun c => h (mem_wts_iff.2 ⟨⟨hL μ c, a⟩, b⟩)
          rw [this, zero_mul]
        · rw [if_neg b, mul_zero]
      · exact Set.indicator_of_notMem (by simpa using a) _
  filter_upwards [(sh_lR (-(1 / 2))).eventually (eventually_hasSum_zetaIntegral C)] with s h
  rw [← zetaIntegral_shift, show (0 : ℂ) - -(1 / 2) = 1 / 2 by ring] at h
  refine (congrArg (HasSum · _) (funext fun N => ?_)).mp h
  rw [ser_fin hL, cq, residueCardPow_add, mul_zpow]
  ring
end WeilDeligneDictionary.GenericNewVector
end
end
section
namespace WeilDeligneDictionary.GenericNewVector
theorem newVector_of_supercuspidal_correspondence (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : NewVectorTheorem :=
  have f := feC S sphericalVectorExists_holds lOrd (lUni lOrd) ser csD laurentMultipleCoefficients_holds
  have x := finX ser vanish f
  newV ser f (essential ser x (hecke sphericalVectorExists_holds ser vanish) (noZero sphericalVectorExists_holds lOrd ser laurentMultipleCoefficients_holds x) null) (supp ser) grp
end WeilDeligneDictionary.GenericNewVector
end
