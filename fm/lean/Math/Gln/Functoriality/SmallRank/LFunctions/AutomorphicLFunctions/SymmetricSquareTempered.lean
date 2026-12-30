import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
open NumberField Filter Topology IsDedekindDomain Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData EulerProductAnalysis AutomorphicComparison
section loc
variable {W : AutomorphicData} {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ} (R : LLC W) (hT : SquareIntegrableParameterBounded R) (H : (W.loc K (.inl v)).Laws)
  (tw : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (z : ℂ), ρ.Good → (ρ.tw z).Good)
include hT H tw
theorem fam_sat {𝔣 : SymplecticTransfer.Fam n v} (u : 𝔣.Unr) {χ} (hχ : 𝔣.IsSat χ) {z : Fin 𝔣.β.r → ℂ} (hz : ∀ i, (z i).re = 0) :
    Unr (∑ i, R.rec' ((squareIntegrableRep (𝔣.δ i)).tw (z i))) ∧
    sat (∑ i, R.rec' ((squareIntegrableRep (𝔣.δ i)).tw (z i))) = Finset.univ.val.map (𝔣.y χ z) ∧ ∀ i, ‖𝔣.y χ z i‖ = 1 := by
  have hu : ∀ i, Unr (R.rec' ((squareIntegrableRep (𝔣.δ i)).tw (z i))) := fun i => by
    have := (𝔣.δ i).irr.1
    obtain ⟨y, hy⟩ := exists_ne (0 : (𝔣.δ i).V)
    exact (R.sph _ _ (sq_good _)).2 ⟨y, hy, fun k hk => by
      show (𝔣.δ i).π k y = y
      rw [u.2 i k hk]; rfl⟩
  have k : ∀ i, ∃ a, R.rec' ((squareIntegrableRep (𝔣.δ i)).tw (z i)) = {(a, 0)} ∧
      (W.loc K (.inl v)).ev a = χ i * (SymplecticTransfer.qv v : ℂ) ^ (-z i) ∧ ‖(W.loc K (.inl v)).ev a‖ = 1 := fun i => by
    obtain ⟨a, ha⟩ := hT K v _ (𝔣.δ i) (z i).im (nonempty_B _ i)
    rw [show ((z i).im : ℂ) * Complex.I = z i by
      conv_rhs => rw [← Complex.re_add_im (z i), hz]
      simp] at ha
    have ua : (W.loc K (.inl v)).unr a := hu i (a, 0) (ha ▸ Multiset.mem_singleton_self _)
    refine ⟨a, ha, ?_, (H.unr_dim a ua).2⟩
    obtain ⟨b⟩ := nonempty_B 𝔣.β i
    have d : (diagonal (Pi.mulSingle b (SymplecticTransfer.unif v).val : 𝔣.β.B i → _)).det = (SymplecticTransfer.unif v).val := by
      rw [det_diagonal, Finset.prod_pi_mulSingle']; simp
    let g : GLv (𝔣.β.B i) v := GeneralLinearGroup.mkOfDetNeZero _ (d ▸ (SymplecticTransfer.unif v).ne_zero)
    have e := (R.cft _ _ (tw _ _ _ (sq_good _)) ha ua).2 g d
    have := (𝔣.δ i).irr.1
    obtain ⟨y, hy⟩ := exists_ne (0 : (𝔣.δ i).V)
    have e : ((‖g.val.det‖ : ℂ) ^ z i • (𝔣.δ i).π g) y = (W.loc K (.inl v)).ev a • y := DFunLike.congr_fun e y
    rw [hχ i g d, show g.val.det = _ from d, SymplecticTransfer.norm_unif, smul_smul] at e
    rw [← smul_left_injective ℂ hy e, mul_comm, Complex.ofReal_inv, Complex.inv_cpow, Complex.cpow_neg]
    rw [Complex.arg_ofReal_of_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]; exact Real.pi_ne_zero.symm
  choose a h1 h2 h3 using k
  refine ⟨unr_sum.2 hu, ?_, fun i => (congrArg norm (h2 _)).symm.trans (h3 _)⟩
  have : Finset.univ.val.map (𝔣.y χ z) = Finset.univ.val.map fun i => χ i * (SymplecticTransfer.qv v : ℂ) ^ (-z i) := by
    conv_rhs => rw [← Finset.map_univ_equiv (Equiv.ofBijective _ ⟨u.1, 𝔣.β.surj⟩)]
    rw [Finset.map_val, Multiset.map_map]; rfl
  simp only [h1]
  rw [this, sat, sum_sing, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp [h2]
theorem concl_sat {ψ : AddChar (AdelicSymplecticBasics.Fv K.K v) Circle} (c : Continuous ψ) (c1 : ψ ≠ 1) {𝔣 : SymplecticTransfer.Fam n v}
    (u : 𝔣.Unr) {χ} (hχ : 𝔣.IsSat χ) {z : Fin 𝔣.β.r → ℂ} (hz : ∀ i, (z i).re = 0) {β : SymplecticTransfer.Blocks n}
    {π : ∀ i, Rp (GLv (β.B i) v)} {y T} (hπ : ∀ i, (π i).Good) (hs : ∀ i, (π i).Sph)
    (h : SymplecticTransfer.NzMap (𝔣.FamilyWhittakerModel ψ z) {f | f ∈ ParabolicInducedSpace β π y} T) :
    sat (∑ i, R.rec' ((π i).tw (y i))) = Finset.univ.val.map (𝔣.y χ z) := by
  obtain ⟨t1, t2, f0, hf0, t3⟩ := h
  obtain ⟨S, s1, s2, -⟩ := exists_whittaker_map_surjective (WhittakerFunctionals.inJac_ps c c1 𝔣 u.1) z
  have m : ∀ f ∈ 𝔣.InducedFamilySpace z, S f ∈ 𝔣.FamilyWhittakerModel ψ z := fun f hf => s1 ▸ Submodule.mem_map_of_mem hf
  obtain ⟨ρ, g, q1, q2⟩ := common (rightInvariant_inducedFamily 𝔣 z) smooth_of_mem_parabolicInducedSpace (T.comp S) (fun f hf => t1 _ (m f hf))
    (fun g f hf => by simp only [LinearMap.comp_apply]; rw [s2, t2 g _ (m f hf)]) (by
      rw [← s1] at hf0
      obtain ⟨f, hf, rfl⟩ := hf0
      exact ⟨f, hf, t3⟩)
  obtain ⟨a, b, -⟩ := fam_sat R hT H tw u hχ hz
  rw [← b, ← H.sup_unr a, ← H.sup_unr (unr_sum.2 fun i => (R.sph _ _ (hπ i)).2 (hs i)),
    ← R.supp β π y ρ hπ g q2]
  exact congrArg sat (R.supp 𝔣.β _ z ρ (fun i => sq_good _) g q1)
end loc
theorem sat_sum {l : SymmetricPowerDeduction.Loc} {ι : Type} (I : Finset ι) (f : ι → l.Par) :
    sat (∑ i ∈ I, f i) = ∑ i ∈ I, sat (f i) := by
  induction I using Finset.induction_on <;> simp [*]
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield} {n : ℕ} {b : ℝ}
theorem AutomorphicLFunctionHypotheses.inSym (A : AutomorphicLFunctionHypotheses) (lf : LocalFacts (world X)) (sh : LocalFactorShape (world X)) (R : LLC (world X))
    (hT : SquareIntegrableParameterBounded R) {S0 : Finset (TotallyRealFieldFinitePlace K)} (C : CuspFormDictionary₃ R K S0) (ψ : SymplecticTransfer.GlobalAddCharacter K.K S0) (φ : SymplecticTransfer.Datum K.K S0 n b)
    (hD : TemperedForms.IsTemperedDatum φ) : TemperedForms.InSym ψ φ := by
  intro β ρ z hz hc T χ hχ
  let π : Fin β.r → UC K.K := fun i => C.cusp (ρ i) (z i).im
  let y := fun v : {v // v ∉ T} => (φ.fam v.1).y (χ v.1) (φ.z v.1)
  have tw : ∀ (v : TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (z : ℂ), ρ.Good →
      (ρ.tw z).Good := fun v ι _ _ ρ z h => ((A.B.recX (WeilDeligneTheory.pt K v)).1 ι ρ z h).1
  have yn : ∀ v i, ‖y v i‖ = 1 := fun v =>
    (fam_sat R hT (lf.laws K _) (tw _) (hχ _ v.2).1.2 (hχ _ v.2).2 (hD v.1)).2.2
  have ys : ∀ v : {v // v ∉ T}, ∑ i, sat ((π i).par (.inl v.1.1)) = Finset.univ.val.map (y v) := fun v => by
    obtain ⟨c, T', c1, c2, -⟩ := hc v.1
    rw [← concl_sat R hT (lf.laws K _) (tw _) (ψ.loc_cont _) (ψ.ne _) (hχ _ v.2).1.2 (hχ _ v.2).2 (hD v.1)
      (π := fun i => localComponentRep (c i)) (y := z) (T := T') (fun i => ⟨(c i).smooth, (c i).irr⟩) (c2 (hχ _ v.2).1.2).2
      ⟨fun f hf => Submodule.subset_span (c1.1 f hf), c1.2⟩, sat_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg sat ((C.par _ _ _ (c i) (nonempty_B _ i)).trans ?_)
    congr 2
    conv_rhs => rw [← Complex.re_add_im (z i), hz]
    simp
  obtain ⟨S, ⟨L, x₀, l1, l2, l3, l4⟩, hS⟩ := ((A.meromorphicNonvanishingAtOne_symSquare lf sh π Finset.univ).and
    (eventually_ge_atTop ((S0 ∪ T.image Subtype.val).image Sum.inl))).exists
  let j : Out S → {v // v ∉ T} := fun v => ⟨⟨v.1, fun h => v.2 (hS (by simp [h]))⟩,
    fun h => v.2 (hS (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))))⟩
  have ji : Function.Injective j := fun a b e => Subtype.ext (congrArg (·.1.1) e)
  let U : Finset {v // v ∉ T} := S.preimage (fun v => Sum.inl v.1.1)
    fun a _ b _ e => Subtype.ext (Subtype.ext (Sum.inl.inj e))
  have sm : ∀ s : ℂ, 1 < s.re → Summable (term (fun v => symSquareTraceCoeff (∑ i, sat ((π i).par (.inl v)))) S s) :=
    fun s hs => ((A.zeta lf S s hs).norm.mul_left ((n : ℝ) ^ 2 + n)).of_norm_bounded fun x => by
      rw [norm_term, norm_term, norm_one, one_mul, ← mul_div_assoc]
      have := norm_csym_le_sq_add (yn (j x.1)) (x.2 + 1)
      rw [← ys] at this
      gcongr
  have eq := ext_H1 l3 (differentiableOn_eulerProductFunction sm) x₀ fun s h1 h2 => (l4 s h2).uniq (eulerProduct_eulerProductFunction (sm s h1))
  let f := fun (v : {v // v ∉ T}) (s : ℂ) => SymplecticTransfer.iSym (y v) ((SymplecticTransfer.qv v.1.1 : ℂ) ^ (-s))
  have fq : ∀ v s, f v s = ((projectionDatum (y v)).map fun α => 1 - α * (qv v.1.1 : ℂ) ^ (-s)).prod := fun v s => by
    rw [prod_one_sub_prs_eq_iSym]; simp [f, SymplecticTransfer.qv, qv]
  have df : Differentiable ℂ fun s => ∏ v ∈ U, f v s := Differentiable.fun_finsetProd fun v _ =>
    Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun j _ =>
      ((differentiable_id.neg.const_cpow (.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ _).ne'))).const_mul _).const_sub _
  have nz : ∏ v ∈ U, f v 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [fq]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 h0
    have := norm_lt (v := v.1.1) (α := α) (s := 1) (by
      rw [norm_eq_one_of_mem_prs (yn v) α hα]; have := two_le_qv₂ v.1.1; simp; omega)
    rw [← sub_eq_zero.1 e] at this; simp at this
  have m := mero_div (differentiable_const 1) df 1
  refine ⟨L * fun s => 1 / ∏ v ∈ U, f v s, l1.mul m, meromorphicOrderAt_mul l1 m ▸ add_nonpos l2
    (ord_le (lower (differentiable_const 1) df ⟨1, nz⟩ one_ne_zero)), fun s hs => ?_⟩
  have p := hasProd_euler_multiset_exp (fun v => projectionDatum (y (j v))) (fun v => funext fun k => by rw [trPow_prs_eq_csym, ← ys])
    (fun v => norm_eq_one_of_mem_prs (yn _)) (one_pos.trans hs) (sm s hs).hasSum
  have p' : HasProd ((fun v => (f v s)⁻¹) ∘ j) (EulerProductFunction (fun v => symSquareTraceCoeff (∑ i, sat ((π i).par (.inl v)))) S s) := by
    convert p using 2 with v
    exacts [congrArg _ (fq _ _), rfl]
  have := ((U.hasProd fun v => (f v s)⁻¹).mul_isCompl (t := Set.range j) (by
    rw [← eq_compl_iff_isCompl, eq_comm, compl_eq_comm]
    ext v; simp only [U, Finset.coe_preimage, Set.mem_compl_iff, Set.mem_preimage, Finset.mem_coe]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩) (ji.hasProd_range_iff.2 p')).tprod_eq
  refine Eq.trans ?_ this.symm
  rw [Pi.mul_apply, eq s hs, Finset.prod_inv_distrib, one_div, mul_comm]
theorem inSym (W : WeilGroupTheorems) (B : Bas) (G : GlobalGLTheorems) (O : T.ParOps) (hE : WeilDeligneTheory.T.EpsLoc) (hL : T.LocalLanglandsCorrespondence₆) (K : TotallyRealSubfield)
    (S0 : Finset (TotallyRealFieldFinitePlace K)) (ψ : SymplecticTransfer.GlobalAddCharacter K.K S0) (n : ℕ) (b : ℝ) (φ : SymplecticTransfer.Datum K.K S0 n b) (hD : TemperedForms.IsTemperedDatum φ) :
    TemperedForms.InSym ψ φ :=
  let ⟨R, h, t⟩ := hL galoisHodgeTateData₂
  AutomorphicLFunctionHypotheses.inSym ⟨W, B, G, O⟩ (WeilDeligneTheory.localFacts WeilDeligneTheory.weil hE _) (WeilDeligneTheory.localShape_world WeilDeligneTheory.weil hE _) R t
    (cuspFormDictionary₂ G.flath B.cusps B.abs G.loc.ht B.locF R h K S0) ψ φ hD
end AutomorphicRepresentationsGL
