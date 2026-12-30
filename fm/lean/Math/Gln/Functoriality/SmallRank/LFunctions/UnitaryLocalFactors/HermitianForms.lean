import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.PositiveForms
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
section ten
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
  (ip : ∀ i, Y i →ₗ⋆[ℂ] Y i →ₗ[ℂ] ℂ)
def tensorInnerFunctional (x : ∀ i, Y i) : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ :=
  lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap fun i => ip i (x i))
theorem tensorInnerFunctional_tprod (x y : ∀ i, Y i) : tensorInnerFunctional ip x (tprod ℂ y) = ∏ i, ip i (x i) (y i) := by simp [tensorInnerFunctional]
theorem prod_inner_update (x y : ∀ i, Y i) (i : ι) (a : Y i) :
    ∏ j, ip j (Function.update x i a j) (y j) =
      ip i a (y i) * ∏ j ∈ Finset.univ.erase i, ip j (x j) (y j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
def conjTensorInnerFunctional (x : ∀ i, Y i) : (⨂[ℂ] i, Y i) →ₗ⋆[ℂ] ℂ where
  toFun y := starRingEnd ℂ (tensorInnerFunctional ip x y)
  map_add' a b := by simp
  map_smul' c a := by simp
def tensorHermitianForm₂ : (⨂[ℂ] i, Y i) →ₗ[ℂ] (⨂[ℂ] i, Y i) →ₗ⋆[ℂ] ℂ := lift
  { toFun := conjTensorInnerFunctional ip
    map_update_add' := fun x i a b => by
      refine LinearMap.ext fun y => ?_
      have : ∀ (x : ∀ i, Y i) , tensorInnerFunctional ip (Function.update x i (a + b)) y =
          tensorInnerFunctional ip (Function.update x i a) y + tensorInnerFunctional ip (Function.update x i b) y := fun x => by
        induction y using PiTensorProduct.induction_on with
        | smul_tprod c z =>
          simp only [map_smul, tensorInnerFunctional_tprod, prod_inner_update, map_add, LinearMap.add_apply, smul_eq_mul]; ring
        | add p q hp hq => simp only [map_add, hp, hq]; ring
      simp [conjTensorInnerFunctional, this]
    map_update_smul' := fun x i c a => by
      refine LinearMap.ext fun y => ?_
      have : ∀ (x : ∀ i, Y i) , tensorInnerFunctional ip (Function.update x i (c • a)) y =
          starRingEnd ℂ c * tensorInnerFunctional ip (Function.update x i a) y := fun x => by
        induction y using PiTensorProduct.induction_on with
        | smul_tprod d z =>
          simp only [map_smul, tensorInnerFunctional_tprod, prod_inner_update, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; ring
        | add p q hp hq => simp only [map_add, hp, hq]; ring
      simp [conjTensorInnerFunctional, this] }
def tensorInnerProduct : (⨂[ℂ] i, Y i) →ₗ⋆[ℂ] (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => starRingEnd ℂ (tensorHermitianForm₂ ip a b))
    (fun a a' b => by simp) (fun c a b => by simp) (fun a b b' => by simp) (fun c a b => by simp)
theorem tensorInnerProduct_t (x y : ∀ i, Y i) : tensorInnerProduct ip (tprod ℂ x) (tprod ℂ y) = ∏ i, ip i (x i) (y i) := by
  simp [tensorInnerProduct, tensorHermitianForm₂, conjTensorInnerFunctional, tensorInnerFunctional_tprod]
variable {ip}
theorem tensorInnerProduct_symm (h : ∀ i x y, ip i y x = starRingEnd ℂ (ip i x y)) (a b) :
    tensorInnerProduct ip b a = starRingEnd ℂ (tensorInnerProduct ip a b) := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod d y => simp [LinearMap.map_smulₛₗ, tensorInnerProduct_t, h _ (x _) (y _)]; ring
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
theorem tensorInnerProduct_inv {A : ∀ i, Module.End ℂ (Y i)} (h : ∀ i x y, ip i (A i x) (A i y) = ip i x y) (a b) :
    tensorInnerProduct ip (map A a) (map A b) = tensorInnerProduct ip a b := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod d y => simp [LinearMap.map_smulₛₗ, tensorInnerProduct_t, h]
    | add p q hp hq => simp only [map_add, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
theorem tensorInnerProduct_posDef (pd : ∀ i, LocalHarmonicAnalysis.PD (ip i)) : LocalHarmonicAnalysis.PD (tensorInnerProduct ip) := by
  refine ⟨fun p p0 => ?_, fun x y => tensorInnerProduct_symm (fun i => (pd i).2) x y⟩
  obtain ⟨S, hS⟩ := loc p
  have : ∀ i, FiniteDimensional ℂ (Submodule.span ℂ (S i : Set (Y i))) := fun i =>
    FiniteDimensional.span_of_finite ℂ (S i).finite_toSet
  choose m e on eW he using fun i => (pd i).frame (Submodule.span ℂ (S i : Set (Y i)))
  let A : ∀ i, Module.End ℂ (Y i) := fun i => ∑ a, (ip i (e i a)).smulRight (e i a)
  have hA : ∀ i x, A i x = ∑ a, ip i (e i a) x • e i a := fun i x => by simp [A]
  have e1 : map A p = p := by
    have := hS A (fun _ => LinearMap.id) fun i x hx => by
      rw [hA, he i x (Submodule.subset_span hx)]; rfl
    rw [this]; exact LinearMap.congr_fun map_id p
  let t : (∀ i, Fin (m i)) → ⨂[ℂ] i, Y i := fun u => tprod ℂ fun i => e i (u i)
  have key : ∀ p₀, map A p₀ = ∑ u, tensorInnerProduct ip (t u) p₀ • t u := fun p₀ => by
    induction p₀ using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul, map_tprod, hA, tensorInnerProduct_t, t]
      rw [MultilinearMap.map_sum (tprod ℂ) fun i a => ip i (e i a) (x i) • e i a, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MultilinearMap.map_smul_univ, smul_smul, smul_eq_mul, mul_comm]
    | add a b ha hb =>
      simp only [map_add, ha, hb, add_smul, Finset.sum_add_distrib]
  have e2 : tensorInnerProduct ip p p = ∑ u, ((‖tensorInnerProduct ip (t u) p‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => enter [2]; rw [← e1, key]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, tensorInnerProduct_symm (fun i => (pd i).2) (t u) p, smul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  obtain ⟨u, hu⟩ : ∃ u, tensorInnerProduct ip (t u) p ≠ 0 := by
    by_contra! z
    exact p0 (by rw [← e1, key]; simp [z])
  rw [e2, Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨u, Finset.mem_univ _, by have := norm_pos_iff.2 hu; positivity⟩
end ten
section ind
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)}
theorem ind_herm (b : (⨂[ℂ] i, (π i).Y) →ₗ⋆[ℂ] (⨂[ℂ] i, (π i).Y) →ₗ[ℂ] ℂ)
    (hb : ∀ l y y', b (tensorBlockRep π l y) (tensorBlockRep π l y') = b y y') (pd : LocalHarmonicAnalysis.PD b) :
    ∃ B : ParabolicInducedSpace β π 0 →ₗ⋆[ℂ] ParabolicInducedSpace β π 0 →ₗ[ℂ] ℂ, LocalHarmonicAnalysis.PD B ∧ ∀ l y y', B (BlockInducedRepresentation π l y) (BlockInducedRepresentation π l y') = B y y' := by
  set D := glD v (Fin n)
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  have ct : ∀ (f f' : ParabolicInducedSpace β π 0), Continuous fun x => b (f.1 x) (f'.1 x) := fun f f' =>
    (((mem_I.1 f.2).1.isLocallyConstant.prodMk (mem_I.1 f'.2).1.isLocallyConstant).comp fun p => b p.1 p.2).continuous
  have it : ∀ (f f' : ParabolicInducedSpace β π 0), Integrable (fun x : IntegralGLSubgroup v (Fin n) => b (f.1 x) (f'.1 x)) (normalizedHaar _ Set.univ) :=
    fun f f' => ((ct f f').comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eE : ∀ (p : PB v β) y y', b (BlockInducingRepresentation π p y) (BlockInducingRepresentation π p y') =
      ((leviHalfSumRealCharacter (BlockJacquetDatum v β) 0 (mu β) ((lv β).pm p) ^ 2)⁻¹ : ℝ) * b y y' := fun p y y' => by
    simp only [BlockInducingRepresentation, MonoidHom.comp_apply, tw_apply, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply, hb, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, leviModulus_eq_leviHalfSumRealCharacter, smul_eq_mul]
    simp only [Complex.conj_ofReal, map_inv₀]
    push_cast; ring
  have eK : ∀ (p : PB v β), p.1 ∈ D.K → ∀ y y', b (BlockInducingRepresentation π p y) (BlockInducingRepresentation π p y') = b y y' := fun p hp y y' => by
    obtain ⟨d, d1, d2⟩ := exists_blockParabolicModulus_eq_leviHalfSum p
    rw [eE, ← d2, mod_cpt (D.P_closed _) D.K_open D.K_cpt d1 hp]; simp
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f f' => ∫ x : IntegralGLSubgroup v (Fin n), b (f.1 x) (f'.1 x) ∂normalizedHaar _ Set.univ)
    (fun f1 f2 f' => by simpa using integral_add (it f1 f') (it f2 f'))
    (fun c f f' => by simp [integral_const_mul, LinearMap.map_smulₛₗ])
    (fun f f1 f2 => by simpa using integral_add (it f f1) (it f f2)) (fun c f f' => by simp [integral_const_mul]),
    ⟨fun f f0 => ?_, fun f f' => ?_⟩, fun x f f' => ?_⟩
  · obtain ⟨k, hk, k0⟩ : ∃ k ∈ D.K, f.1 k ≠ 0 := by
      by_contra! z
      refine f0 (Subtype.ext (funext fun g => ?_))
      obtain ⟨p, k, a, b, rfl⟩ := D.iwa (mu β) trivial g
      exact ((mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨p, a⟩ k).trans (by rw [z k b, map_zero]; rfl)
    let φ : IntegralGLSubgroup v (Fin n) → ℝ := fun x => (b (f.1 x) (f.1 x)).re
    have hφ : Continuous φ := Complex.continuous_re.comp ((ct f f).comp continuous_subtype_val)
    have eR : ∀ x : IntegralGLSubgroup v (Fin n), b (f.1 x) (f.1 x) = (φ x : ℂ) := fun x => by
      have := pd.2 (f.1 x) (f.1 x)
      exact Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.1 this.symm))
    have nn : ∀ y, 0 ≤ (b y y).re := fun y => by
      by_cases h : y = 0
      · simp [h]
      · exact (pd.1 y h).le
    simp only [LinearMap.mk₂'ₛₗ_apply, eR, integral_complex_ofReal, Complex.ofReal_re]
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := normalizedHaar _ Set.univ) (f := φ) (x := ⟨k, hk⟩)
      hφ (HasCompactSupport.of_compactSpace _) (fun x => nn _) (pd.1 _ k0).ne'
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => pd.2 _ _)
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    refine integral_compact_mul_right_of_modulus (P := PB v β) (D.P_closed _) integralGLSubgroup_compact integralGLSubgroup_open (normalizedHaar _ (IntegralGLSubgroup v (Fin n))) haarGL_K
      (Set.eq_univ_of_forall fun g => ?_) (ct f f') (fun q hq h g => ?_) (fun p hp => ?_) x
    · obtain ⟨p, k, a, b, c⟩ := D.iwa (mu β) trivial g; exact ⟨p, a, k, b, c⟩
    · rw [(mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨q, hq⟩, (mem_compactInduction_iff_mem_blockInduction.2 f'.2).2.1 ⟨q, hq⟩, eK ⟨q, hq⟩ h]
    · obtain ⟨d, d1, d2⟩ := exists_blockParabolicModulus_eq_leviHalfSum ⟨p, hp⟩
      exact ⟨d, d1, fun g => by rw [(mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨p, hp⟩, (mem_compactInduction_iff_mem_blockInduction.2 f'.2).2.1 ⟨p, hp⟩, eE, d2]⟩
end ind
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
section abs
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X] {π : Representation ℂ G X}
  {ip : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ}
def perp (ip : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (R : Submodule ℂ X) : Submodule ℂ X where
  carrier := {u | ∀ r ∈ R, ip u r = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h h' r hr => by simp [h r hr, h' r hr]
  smul_mem' := fun c _ h r hr => by simp [LinearMap.map_smulₛₗ, h r hr]
theorem perp_compl (ha : Admis π) (pd : LocalHarmonicAnalysis.PD ip) (inv : ∀ g x y, ip (π g x) (π g y) = ip x y)
    (hfix : ∀ x, ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ x ∈ LB.fx π J)
    {R : Submodule ℂ X} (hR : ∀ h, ∀ ξ ∈ R, π h ξ ∈ R) : IsCompl R (perp ip R) := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' => by_contra fun h => (pd.1 x h).ne' (by rw [hx' x hx]; rfl), ?_⟩
  refine codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨J, Jo, Jc, hx⟩ := hfix x
  obtain ⟨W, W1, W2⟩ := ha.2 J Jo
  have : FiniteDimensional ℂ (R ⊓ LB.fx π J : Submodule ℂ X) :=
    Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => W2 y hy.2
  obtain ⟨w, hw, hw'⟩ := LocalHarmonicAnalysis.compl ha.1 pd inv Jc hR hx
  have e : x = w + (x - w) := by abel
  rw [e]
  exact Submodule.add_mem_sup hw.1 fun r hr => hw' r hr
theorem eq_top_of_whittakerFunctional_ne_zero (ha : Admis π) (pd : LocalHarmonicAnalysis.PD ip) (inv : ∀ g x y, ip (π g x) (π g y) = ip x y)
    (hfix : ∀ x, ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ x ∈ LB.fx π J)
    {N : Set G} {κ : G → ℂ} {L : X →ₗ[ℂ] ℂ}
    (uniq : ∀ L' : X →ₗ[ℂ] ℂ, (∀ u ∈ N, ∀ x, L' (π u x) = κ u * L' x) → ∃ c : ℂ, ∀ x, L' x = c * L x)
    {R : Submodule ℂ X} (hR : ∀ h, ∀ ξ ∈ R, π h ξ ∈ R) (hne : ∃ ξ ∈ R, L ξ ≠ 0)
    (hL : ∀ u ∈ N, ∀ x, L (π u x) = κ u * L x) (hker : ∀ u, (∀ g, L (π g u) = 0) → u ∈ R) : R = ⊤ := by
  have hc := perp_compl ha pd inv hfix hR
  have hP : ∀ h, ∀ ξ ∈ perp ip R, π h ξ ∈ perp ip R := fun h ξ hξ r hr => by
    have := inv h ξ (π h⁻¹ r)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
    rw [this]; exact hξ _ (hR _ _ hr)
  let pr : X →ₗ[ℂ] R := Submodule.linearProjOfIsCompl R (perp ip R) hc
  have pr1 : ∀ r : R, pr r = r := Submodule.linearProjOfIsCompl_apply_left hc
  have pr2 : ∀ t ∈ perp ip R, pr t = 0 := fun t ht =>
    Submodule.linearProjOfIsCompl_apply_right' hc ht
  have dec : ∀ x, ∃ r ∈ R, ∃ t ∈ perp ip R, x = r + t := fun x => by
    have := hc.sup_eq_top ▸ Submodule.mem_top (x := x)
    obtain ⟨r, hr, t, ht, e⟩ := Submodule.mem_sup.1 this
    exact ⟨r, hr, t, ht, e.symm⟩
  obtain ⟨c, hc'⟩ := uniq (L ∘ₗ R.subtype ∘ₗ pr) fun u hu x => by
    obtain ⟨r, hr, t, ht, rfl⟩ := dec x
    have e1 : pr (π u r) = ⟨π u r, hR u r hr⟩ := pr1 ⟨_, hR u r hr⟩
    have e2 : pr r = ⟨r, hr⟩ := pr1 ⟨r, hr⟩
    simp only [LinearMap.comp_apply, map_add, e1, e2, pr2 _ (hP u t ht), pr2 _ ht, Submodule.subtype_apply, hL u hu,
      map_zero, add_zero]
  obtain ⟨ξ, hξ, h0⟩ := hne
  have c1 : c = 1 := by
    have := hc' ξ
    simp only [LinearMap.comp_apply, show pr ξ = ⟨ξ, hξ⟩ from pr1 ⟨ξ, hξ⟩, Submodule.subtype_apply] at this
    exact (mul_right_cancel₀ h0 (by rw [← this, one_mul])).symm
  have z : ∀ t ∈ perp ip R, L t = 0 := fun t ht => by
    have := hc' t
    simp only [LinearMap.comp_apply, pr2 _ ht, map_zero, c1, one_mul] at this
    exact this.symm
  have e : perp ip R = ⊥ := eq_bot_iff.2 fun t ht => by
    have tR : t ∈ R := hker t fun g => z _ (hP g t ht)
    exact hc.disjoint.le_bot ⟨tR, ht⟩
  simpa [e] using hc.sup_eq_top
end abs
section fam
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem tw_unit {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) {z : ℂ} (hz : z.re = 0) (g x y) :
    δ.ip (((AutomorphicComparison.squareIntegrableRep δ).tw z).π g x) (((AutomorphicComparison.squareIntegrableRep δ).tw z).π g y) = δ.ip x y := by
  have e : ∀ x, ((AutomorphicComparison.squareIntegrableRep δ).tw z).π g x = (‖g.val.det‖ : ℂ) ^ z • δ.π g x := fun _ => rfl
  have p : (0 : ℝ) < ‖g.val.det‖ := norm_pos_iff.2 g.det_ne_zero
  have n1 : ‖(‖g.val.det‖ : ℂ) ^ z‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos p, hz, Real.rpow_zero]
  rw [e, e, LinearMap.map_smulₛₗ₂, map_smul, δ.ip_inv, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : starRingEnd ℂ ((‖g.val.det‖ : ℂ) ^ z) * (‖g.val.det‖ : ℂ) ^ z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, n1]; simp
  simp [this]
theorem exists_invariant_posDef_form (𝔣 : Fam n v) {z : 𝔣.Z} (hz : ∀ i, (z i).re = 0) : ∃ B : 𝔣.InducedFamilySpace z →ₗ⋆[ℂ] 𝔣.InducedFamilySpace z →ₗ[ℂ] ℂ,
    LocalHarmonicAnalysis.PD B ∧ ∀ g y y', B ((𝔣.isRightInvariantSpace_inducedFamilySpace z).rep g y) ((𝔣.isRightInvariantSpace_inducedFamilySpace z).rep g y') = B y y' := by
  have e : ParabolicInducedSpace 𝔣.β (fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) 0 = 𝔣.InducedFamilySpace z := by
    have := ind_tw (β := 𝔣.β) (π := fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) (z := z) 0
    rw [add_zero] at this; exact this
  have key : ∀ S : Submodule ℂ (GLv (Fin n) v → ⨂[ℂ] i, (𝔣.δ i).V), ∀ hS : IsRightInvariantSpace S,
      ParabolicInducedSpace 𝔣.β (fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) 0 = S → ∃ B : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ,
        LocalHarmonicAnalysis.PD B ∧ ∀ g y y', B (hS.rep g y) (hS.rep g y') = B y y' := fun S hS e => by
    subst e
    exact ind_herm (π := fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) (tensorInnerProduct fun i => (𝔣.δ i).ip)
      (fun l y y' => tensorInnerProduct_inv (fun i x y => tw_unit _ (hz i) (l i) x y) y y')
      (tensorInnerProduct_posDef fun i => ⟨(𝔣.δ i).ip_pos, (𝔣.δ i).ip_symm⟩)
  exact key _ _ e
end fam
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section fam
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v} {ψ : AddChar (Fv F v) Circle} {Λ : 𝔣.Lam}
def ToWhittakerModel (Λ : 𝔣.Lam) (z : 𝔣.Z) : 𝔣.InducedFamilySpace z →ₗ[ℂ] (GL (Fin n) (Fv F v) → ℂ) :=
  LinearMap.pi fun a => Λ z ∘ₗ (𝔣.InducedFamilySpace z).subtype ∘ₗ (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep a
theorem toWhittakerModel_apply (z : 𝔣.Z) (ξ : 𝔣.InducedFamilySpace z) (a) : ToWhittakerModel Λ z ξ a = Λ z (rt a ξ.1) := rfl
theorem toWhittakerModel_rightTranslate (z : 𝔣.Z) (ξ : 𝔣.InducedFamilySpace z) (g) : ToWhittakerModel Λ z ((𝔣.isRightInvariantSpace_inducedFamilySpace z).rep g ξ) = rt g (ToWhittakerModel Λ z ξ) := funext fun a => by
  simp only [toWhittakerModel_apply, IsRightInvariantSpace.rep_val, rightTranslate_apply₂]; rw [rightTranslate_mul₂]
theorem exists_toWhittakerModel_eq (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z) {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z) : ∃ ξ, W = ToWhittakerModel Λ z ξ := by
  induction hW using Submodule.span_induction with
  | mem W h =>
    obtain ⟨L, hL, ξ, hξ, rfl⟩ := h
    obtain ⟨c, hc⟩ := (hΛ.1 z).2.2 L hL
    refine ⟨c • ⟨ξ, hξ⟩, funext fun a => ?_⟩
    rw [map_smul, Pi.smul_apply, toWhittakerModel_apply, smul_eq_mul]
    exact hc _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a _ hξ)
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x + y, by simp⟩
  | smul c a _ ha => obtain ⟨x, rfl⟩ := ha; exact ⟨c • x, by simp⟩
theorem toWhittakerModel_mem (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z) (ξ) : ToWhittakerModel Λ z ξ ∈ 𝔣.FamilyWhittakerModel ψ z :=
  Submodule.subset_span ⟨Λ z, (hΛ.1 z).1, ξ.1, ξ.2, rfl⟩
theorem WM_invariant_submodule_eq_bot_or_eq (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} (hz : ∀ i, (z i).re = 0) (Q : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ))
    (hQ : Q ≤ 𝔣.FamilyWhittakerModel ψ z) (hR : IsRightInvariantSpace Q) : Q = ⊥ ∨ Q = 𝔣.FamilyWhittakerModel ψ z := by
  by_cases h0 : Q = ⊥
  · exact .inl h0
  refine .inr (hQ.antisymm ?_)
  obtain ⟨B, pd, inv⟩ := HermitianLaurentSections.exists_invariant_posDef_form 𝔣 hz
  set π := (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep
  let R : Submodule ℂ (𝔣.InducedFamilySpace z) := Q.comap (ToWhittakerModel Λ z)
  let L : 𝔣.InducedFamilySpace z →ₗ[ℂ] ℂ := Λ z ∘ₗ (𝔣.InducedFamilySpace z).subtype
  have hInv : ∀ h, ∀ ξ ∈ R, π h ξ ∈ R := fun h ξ hξ => by
    show ToWhittakerModel Λ z (π h ξ) ∈ Q
    rw [toWhittakerModel_rightTranslate]; exact hR h _ hξ
  have top : R = ⊤ := by
    refine eq_top_of_whittakerFunctional_ne_zero (N := {u | UniT u}) (κ := fun u => (ψ (supA u.val) : ℂ)) (L := L) (LocalHarmonicAnalysis.Pi_admis 𝔣 z) pd inv (fun x => ?_) (fun L' hL' => ?_) hInv ?_ (fun u hu x => ?_) (fun u hu => ?_)
    · obtain ⟨m, -, h⟩ := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).exists_mem_fixedVectors_congruence (LocalHarmonicAnalysis.Pi_admis 𝔣 z).1 x
      exact ⟨_, (LocalHarmonicAnalysis.Jac.glD v (Fin n)).J_open m, (LocalHarmonicAnalysis.Jac.glD v (Fin n)).J_cpt m, h⟩
    · obtain ⟨L2, e⟩ := LinearMap.exists_extend L'
      have e' : ∀ x : 𝔣.InducedFamilySpace z, L2 x.1 = L' x := fun x => LinearMap.congr_fun e x
      obtain ⟨c, hc⟩ := (hΛ.1 z).2.2 L2 fun u hu ξ hξ => by
        have := hL' u hu ⟨ξ, hξ⟩
        rw [← e', ← e'] at this; exact this
      exact ⟨c, fun x => by rw [← e']; exact hc _ x.2⟩
    · obtain ⟨W, hW, W0⟩ := (Submodule.ne_bot_iff _).1 h0
      obtain ⟨ξ, rfl⟩ := exists_toWhittakerModel_eq hΛ z (hQ hW)
      obtain ⟨a, ha⟩ := Function.ne_iff.1 W0
      exact ⟨π a ξ, hInv a ξ hW, ha⟩
    · exact (hΛ.1 z).1 u hu x.1 x.2
    · have : ToWhittakerModel Λ z u = 0 := funext fun a => hu a
      show ToWhittakerModel Λ z u ∈ Q
      rw [this]; exact Q.zero_mem
  intro W hW
  obtain ⟨ξ, rfl⟩ := exists_toWhittakerModel_eq hΛ z hW
  exact (top ▸ Submodule.mem_top : ξ ∈ R)
theorem smooth_toWhittakerModel (z : 𝔣.Z) (ξ : 𝔣.InducedFamilySpace z) : FSmooth (ToWhittakerModel Λ z ξ) := by
  obtain ⟨J, hJ, e⟩ := smooth_iff_exists_open_subgroup.1 (Fam.smooth_of_mem_inducedFamilySpace ξ.2)
  refine smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => ?_⟩
  rw [← toWhittakerModel_rightTranslate]
  exact congrArg _ (Subtype.ext (e j hj))
theorem irreducible_whittakerModel (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} (hz : ∀ i, (z i).re = 0) : Irred (𝔣.rInv_whittakerModel (ψ := ψ) z).rep := by
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨ξ, hξ, h0⟩ := (hΛ.1 z).2.1
    refine ⟨⟨⟨ToWhittakerModel Λ z ⟨ξ, hξ⟩, toWhittakerModel_mem hΛ z _⟩, 0, fun e => h0 ?_⟩⟩
    have := congrFun (congrArg Subtype.val e) 1
    simpa [toWhittakerModel_apply, rightTranslate_one₃] using this
  · have hM : W.map (𝔣.FamilyWhittakerModel ψ z).subtype ≤ 𝔣.FamilyWhittakerModel ψ z := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hR : IsRightInvariantSpace (W.map (𝔣.FamilyWhittakerModel ψ z).subtype) := by
      rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩
    rcases WM_invariant_submodule_eq_bot_or_eq hΛ hz _ hM hR with e | e
    · exact .inl (eq_bot_iff.2 fun x hx => Subtype.ext (by
        have := e.le (⟨x, hx, rfl⟩ : x.1 ∈ W.map (𝔣.FamilyWhittakerModel ψ z).subtype)
        simpa using this))
    · refine .inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨y, hy, e'⟩ := e.ge x.2
      rwa [show y = x from Subtype.ext e'] at hy
theorem admissible_whittakerModel (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} (hz : ∀ i, (z i).re = 0) : Admis (𝔣.rInv_whittakerModel (ψ := ψ) z).rep :=
  (LocalHarmonicAnalysis.Jac.glD v (Fin n)).irr_adm (LocalHarmonicAnalysis.Jac.rep_smooth _ fun f hf => by
    obtain ⟨ξ, rfl⟩ := exists_toWhittakerModel_eq hΛ z hf; exact smooth_toWhittakerModel z ξ) (irreducible_whittakerModel hΛ hz)
end fam
section ten
open PiTensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
abbrev WMw (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (z : ZZ 𝔉) (w : Ov v) : Submodule ℂ (GL (Fin n) (Fv E w.1) → ℂ) :=
  (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)
def tensorToFunctions (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (z : ZZ 𝔉) : (⨂[ℂ] w, WMw ψ 𝔉 z w) →ₗ[ℂ] FnL n v :=
  LinearMap.pi fun a => lift ((MultilinearMap.mkPiAlgebra ℂ (Ov v) ℂ).compLinearMap fun w =>
    LinearMap.proj (gw w a) ∘ₗ (WMw ψ 𝔉 z w).subtype)
theorem tensorToFunctions_tprod {z : ZZ 𝔉} (W : ∀ w, WMw ψ 𝔉 z w) : tensorToFunctions ψ 𝔉 z (tprod ℂ W) = tensorOverPlaces fun w => (W w).1 :=
  funext fun a => by simp [tensorToFunctions, tensorOverPlaces]
theorem tensorToFunctions_mem_placeTensorSpan {z : ZZ 𝔉} (p) : tensorToFunctions ψ 𝔉 z p ∈ PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w) := by
  induction p using PiTensorProduct.induction_on with
  | smul_tprod c W =>
    rw [map_smul, tensorToFunctions_tprod]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun w => (W w).2, rfl⟩)
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
theorem exists_tauL_eq_of_mem_PV {z : ZZ 𝔉} {W} (h : W ∈ PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)) : ∃ p, tensorToFunctions ψ 𝔉 z p = W := by
  have : PlaceTensorSpan (fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)) ≤ LinearMap.range (tensorToFunctions ψ 𝔉 z) := Submodule.span_le.2 (by
    rintro _ ⟨W, hW, rfl⟩
    exact ⟨tprod ℂ fun w => ⟨W w, hW w⟩, tensorToFunctions_tprod _⟩)
  exact this h
theorem tensorToFunctions_map {z : ZZ 𝔉} (l : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) (p) :
    tensorToFunctions ψ 𝔉 z (map (fun w => ((𝔉 w).rInv_whittakerModel (ψ := ψ w) (zc z w)).rep (l w)) p) = rt (semilocalGLOfComponents l) (tensorToFunctions ψ 𝔉 z p) := by
  induction p using PiTensorProduct.induction_on with
  | smul_tprod c W =>
    simp only [map_smul, map_tprod, tensorToFunctions_tprod]
    funext a
    simp [tensorOverPlaces, rightTranslate_apply₂, IsRightInvariantSpace.rep_val]
  | add a b ha hb => simp only [map_add, ha, hb]; rfl
theorem whittakerModelOverPlaces_irr (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {z : ZZ 𝔉} (hz : ∀ j, (z j).re = 0) (Q : Submodule ℂ (FnL n v))
    (hQ : Q ≤ WhittakerModelOverPlaces 𝔉 ψ false z) (hR : IsRightInvariantSpace Q) : Q = ⊥ ∨ Q = WhittakerModelOverPlaces 𝔉 ψ false z := by
  classical
  have e : WhittakerModelOverPlaces 𝔉 ψ false z = PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w) := by simp [WhittakerModelOverPlaces]
  rw [e] at hQ ⊢
  by_cases h0 : Q = ⊥
  · exact .inl h0
  refine .inr (hQ.antisymm ?_)
  by_contra hn
  have hz' : ∀ w i, (zc z w i).re = 0 := fun w i => hz _
  obtain ⟨W, hW, W0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨p, rfl⟩ := exists_tauL_eq_of_mem_PV (hQ hW)
  have hm : Q.mkQ ∘ₗ tensorToFunctions ψ 𝔉 z ≠ 0 := fun h => hn fun x hx => by
    obtain ⟨p, rfl⟩ := exists_tauL_eq_of_mem_PV hx
    exact (Submodule.Quotient.mk_eq_zero Q).1 (LinearMap.congr_fun h p)
  have := AutomorphicRepresentationsGL.Lc.tensor_eq_zero_of_forall_map_eq_zero (fun w => ((𝔉 w).rInv_whittakerModel (ψ := ψ w) (zc z w)).rep)
    (fun w => (irreducible_whittakerModel (hJ w) (hz' w)))
    (fun w T hT => LocalHarmonicAnalysis.schur_adm (admissible_whittakerModel (hJ w) (hz' w)) (irreducible_whittakerModel (hJ w) (hz' w)) T hT) _ hm (p := p) (fun l => by
      simp only [LinearMap.comp_apply, tensorToFunctions_map]
      exact (Submodule.Quotient.mk_eq_zero Q).2 (hR _ _ hW))
  exact W0 (by rw [this, map_zero])
end ten
end UnitaryLift.HermitianLaurentSections
end
end
