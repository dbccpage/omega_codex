import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.HilbertSpace
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open AutomorphicRepresentationsGL Red
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K]
abbrev ArchimedeanCompletionProduct (K : Type) [Field K] := (AutomorphicRepresentationsGL.RP K → ℝ) × (CP K → ℂ)
theorem nonempty_realPlace_or_complexPlace₂ (K : Type) [Field K] [NumberField K] : Nonempty (AutomorphicRepresentationsGL.RP K) ∨ Nonempty (CP K) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact w.isReal_or_isComplex.imp (fun h => ⟨⟨w, h⟩⟩) fun h => ⟨⟨w, h⟩⟩
instance : NormOneClass (ArchimedeanCompletionProduct K) := ⟨by
  have a : ‖(1 : AutomorphicRepresentationsGL.RP K → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  have b : ‖(1 : CP K → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  rw [Prod.norm_def, Prod.fst_one, Prod.snd_one]
  rcases nonempty_realPlace_or_complexPlace₂ K with h | h
  · rw [norm_one, max_eq_left b]
  · rw [norm_one (α := CP K → ℂ), max_eq_right a]⟩
instance : Nontrivial (ArchimedeanCompletionProduct K) := NormOneClass.nontrivial
abbrev AdeleRingProduct (K : Type) [Field K] [NumberField K] := ArchimedeanCompletionProduct K × FiniteAdeles₄ K
variable (K) in
def φK : K →+* AdeleRingProduct K := ((RingHom.pi reE).prod (RingHom.pi coE)).prod (algebraMap K (FiniteAdeles₄ K))
def eR (w : AutomorphicRepresentationsGL.RP K) : AdeleRingProduct K →+* ℝ := (Pi.evalRingHom _ w).comp ((RingHom.fst _ _).comp (RingHom.fst _ _))
def eC (w : CP K) : AdeleRingProduct K →+* ℂ := (Pi.evalRingHom _ w).comp ((RingHom.snd _ _).comp (RingHom.fst _ _))
theorem continuous_realComponent (w) : Continuous (eR (K := K) w) := (continuous_apply w).comp continuous_fst.fst
theorem continuous_complexComponent (w) : Continuous (eC (K := K) w) := (continuous_apply w).comp continuous_fst.snd
theorem adeleRingProduct_ext {x y : AdeleRingProduct K} (h1 : ∀ w, eR w x = eR w y) (h2 : ∀ w, eC w x = eC w y) (h3 : x.2 = y.2) : x = y :=
  Prod.ext (Prod.ext (funext h1) (funext h2)) h3
def ideleToAdele : IdeleGroup₃ K →* AdeleRingProduct K where
  toFun x := ((fun w => (x.1.1 w).val, fun w => (x.1.2 w).val), x.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem continuous_vI : Continuous (ideleToAdele : IdeleGroup₃ K → AdeleRingProduct K) := by
  show Continuous fun x : IdeleGroup₃ K => (((fun w => (x.1.1 w).val, fun w => (x.1.2 w).val), x.2.val) : AdeleRingProduct K)
  fun_prop
theorem injective_vI : Function.Injective (ideleToAdele : IdeleGroup₃ K → _) := fun x y e =>
  Prod.ext (Prod.ext (funext fun w => Units.ext (congrArg (eR w) e)) (funext fun w => Units.ext (congrArg (eC w) e)))
    (Units.ext (congrArg Prod.snd e))
theorem exists_vI_eq_of_isUnit {x : AdeleRingProduct K} (h : IsUnit x) : ∃ y, ideleToAdele y = x := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨((fun w => Units.map (eR w).toMonoidHom u, fun w => Units.map (eC w).toMonoidHom u),
    Units.map (RingHom.snd _ _).toMonoidHom u), rfl⟩
open Classical in
def LogIdeleNorm (x : AdeleRingProduct K) : ℝ := if h : ∃ y, ideleToAdele y = x then Real.log (abI h.choose) else 0
theorem LK_vI_eq_log_abI (y : IdeleGroup₃ K) : LogIdeleNorm (ideleToAdele y) = Real.log (abI y) := by
  have h : ∃ z, ideleToAdele z = ideleToAdele y := ⟨y, rfl⟩
  rw [LogIdeleNorm, dif_pos h, injective_vI h.choose_spec]
theorem vI_ratI_eq (q : Kˣ) : ideleToAdele (principalIdele₂ K q) = φK K q := rfl
theorem vI_aI_eq_eA (τ : ℝ) : ideleToAdele (aI τ : IdeleGroup₃ K) = eA τ :=
  adeleRingProduct_ext (fun w => rfl) (fun w => (Complex.ofReal_exp τ).symm) rfl
theorem finiteIdeleNorm_le_prod (x : (FiniteAdeles₄ K)ˣ) {T} (h : x.val ∈ AfT T) : abF x ≤ ∏ v ∈ T, ‖ev v x.val‖ := by
  classical
  have hf := finite_mulSupport_norm_ev x
  rw [abF, finprod_eq_prod_of_mulSupport_subset (s := T ∪ hf.toFinset) _ (fun v hv => by
    simp only [Finset.coe_union, Finite.coe_toFinset]; exact .inr hv), ← Finset.prod_sdiff Finset.subset_union_left]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) fun v hv => h v (Finset.mem_sdiff.1 hv).2)
theorem lgK : IsLogModule (φK K) LogIdeleNorm := by
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, fun C hC => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_vI_eq_of_isUnit hx
    obtain ⟨y, rfl⟩ := exists_vI_eq_of_isUnit hy
    rw [← map_mul, LK_vI_eq_log_abI, LK_vI_eq_log_abI, LK_vI_eq_log_abI, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne']
  · exact (congrArg LogIdeleNorm (vI_ratI_eq (Units.mk0 x hx)).symm).trans (by rw [LK_vI_eq_log_abI, ideleNorm_principal_eq_one, Real.log_one])
  obtain ⟨T, hT⟩ := exists_subset_integralOutside_of_isCompact (hC.image continuous_snd)
  have c1 : Continuous fun x : AdeleRingProduct K => (∏ w, |eR w x|) * (∏ w, ‖eC w x‖ ^ 2) * ∏ v ∈ T, ‖ev v x.2‖ :=
    ((continuous_finsetProd _ fun w _ => (continuous_realComponent w).abs).mul (continuous_finsetProd _ fun w _ =>
      (continuous_complexComponent w).norm.pow 2)).mul (continuous_finsetProd _ fun v _ => ((ev_cont v).comp continuous_snd).norm)
  obtain ⟨b, hb⟩ := hC.bddAbove_image c1.continuousOn
  refine ⟨Real.log b, fun x hx u => ?_⟩
  obtain ⟨y, rfl⟩ := exists_vI_eq_of_isUnit u
  rw [LK_vI_eq_log_abI]
  refine Real.log_le_log (ideleNorm_pos₂ y) (le_trans ?_ (hb ⟨_, hx, rfl⟩))
  exact mul_le_mul_of_nonneg_left (finiteIdeleNorm_le_prod y.2 (hT ⟨_, hx, rfl⟩)) (by positivity)
def idK (p : Finset (Pl K) × ℕ) : AddSubgroup (FiniteAdeles₄ K) where
  carrier := {x | x ∈ IntegralFiniteAdeles₃ K ∧ ∀ v ∈ p.1, ‖ev v x‖ ≤ 1 / ((p.2 : ℝ) + 1)}
  zero_mem' := ⟨zero_mem _, fun v _ => by simp; positivity⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun v hv => by rw [map_add]; exact SymplecticTransfer.norm_add_le_of_le_local (ha.2 v hv) (hb.2 v hv)⟩
  neg_mem' := fun ha => ⟨neg_mem ha.1, fun v hv => by rw [map_neg, norm_neg]; exact ha.2 v hv⟩
theorem isOpen_idK (p) : IsOpen (idK (K := K) p : Set (FiniteAdeles₄ K)) := by
  refine isOpen_integralFiniteAdeles₄.inter ?_
  show IsOpen {x : FiniteAdeles₄ K | ∀ v ∈ p.1, ‖ev v x‖ ≤ 1 / ((p.2 : ℝ) + 1)}
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun v _ => (SymplecticTransfer.isClopen_ball v _ (by positivity)).isOpen.preimage (ev_cont v)
theorem exists_open_addSubgroup_mul_closed : ∀ U ∈ 𝓝 (0 : FiniteAdeles₄ K), ∃ I : AddSubgroup (FiniteAdeles₄ K), IsOpen (I : Set (FiniteAdeles₄ K)) ∧ (I : Set (FiniteAdeles₄ K)) ⊆ U ∧
    ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun U hU => by
  classical
  obtain ⟨p, hp⟩ := exists_subset_nhds_of_isCompact (V := fun p => (idK (K := K) p : Set (FiniteAdeles₄ K)))
    (directed_of_isDirected_le fun p q (h : p ≤ q) x hx => ⟨hx.1, fun v hv => (hx.2 v (h.1 hv)).trans
      (Nat.one_div_le_one_div h.2)⟩)
    (fun p => isCompact_integralFiniteAdeles₄.of_isClosed_subset ((idK p).isClosed_of_isOpen (isOpen_idK p)) fun _ h => h.1) (U := U)
    <| mem_nhdsSet_iff_forall.2 fun x hx => by
      obtain rfl : x = 0 := ext_ev fun v => by
        rw [map_zero, ← norm_le_zero_iff]
        exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
          (Set.mem_iInter.1 hx ({v}, k)).2 v (Finset.mem_singleton_self v)
      exact hU
  exact ⟨_, isOpen_idK p, hp, fun x hx y hy => ⟨mul_mem hx.1 hy.1, fun v hv => by
    rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx.1 v)).trans (hy.2 v hv)⟩⟩
theorem cocompact_field_in_adeles : ∃ C : Set (AdeleRingProduct K), IsCompact C ∧ ∀ x, ∃ q, x + φK K q ∈ C := by
  classical
  let b := mixedEmbedding.latticeBasis K
  refine ⟨((fun c : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ => ∑ i, c i • b i) '' Icc 0 1) ×ˢ IntegralFiniteAdeles₃ K, (isCompact_Icc.image (by fun_prop)).prod isCompact_integralFiniteAdeles₄,
    fun x => ?_⟩
  obtain ⟨q, hq⟩ := (strongApproximation_finiteAdeles (K := K)).exists_mem_open (s := {y | x.2 + y ∈ IntegralFiniteAdeles₃ K})
    (isOpen_integralFiniteAdeles₄.preimage (by fun_prop)) ⟨-x.2, by simp⟩
  let X : mixedEmbedding.mixedSpace K := x.1 + mixedEmbedding K q
  obtain ⟨a, ha⟩ := (mixedEmbedding.mem_span_latticeBasis K).1 (ZSpan.floor b X).2
  have hf := ZSpan.fract_mem_fundamentalDomain b X
  refine ⟨q - a, ⟨b.repr (ZSpan.fract b X), ⟨fun i => (hf i).1, fun i => (hf i).2.le⟩, ?_⟩, ?_⟩
  · refine (b.sum_repr _).trans ?_
    rw [ZSpan.fract_apply, ← ha, map_sub, Prod.fst_add, Prod.fst_sub, add_sub]; rfl
  · rw [map_sub, Prod.snd_add, Prod.snd_sub, add_sub]
    exact sub_mem hq fun v => SymplecticTransfer.norm_toCompletion_integer_le_one a
theorem ideleK : ∃ C : Set (AdeleRingProduct K), IsCompact C ∧ ∀ t : (AdeleRingProduct K)ˣ, ∃ (q : K) (τ : ℝ) (c : (AdeleRingProduct K)ˣ), q ≠ 0 ∧ c.val ∈ C ∧
    (c⁻¹).val ∈ C ∧ t.val = φK K q * eA τ * c.val := by
  obtain ⟨C, hC, h⟩ := idele_cpt (K := K)
  refine ⟨_, (hC.union hC.inv).image continuous_vI, fun t => ?_⟩
  obtain ⟨y, hy⟩ := exists_vI_eq_of_isUnit t.isUnit
  obtain ⟨q, τ, hc⟩ := h y
  refine ⟨(q⁻¹).val, -τ, ideleToAdele.toHomUnits (principalIdele₂ K q * aI τ * y), (q⁻¹).ne_zero, ⟨_, .inl hc, rfl⟩,
    ⟨_, .inr (inv_mem_inv.2 hc), rfl⟩, ?_⟩
  rw [← hy, ← vI_ratI_eq, ← vI_aI_eq_eA, MonoidHom.coe_toHomUnits, ← map_mul, ← map_mul, aI_neg_eq_inv, map_inv, mul_comm (principalIdele₂ K q)]
  congr 1; group
def adK (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) : AD K (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K) where
  φ := φK K
  L := LogIdeleNorm
  d := dK K
  d1 := by exact_mod_cast dK_pos
  lg := lgK
  Le τ := by rw [← vI_aI_eq_eA, LK_vI_eq_log_abI, ideleNorm_archimedeanScalar, Real.log_exp]
  O := IntegralFiniteAdeles₃ K
  OrderIsOpen := isOpen_integralFiniteAdeles₄
  Oc := isCompact_integralFiniteAdeles₄
  idl := exists_open_addSubgroup_mul_closed
  dense := strongApproximation_finiteAdeles
  cocpt := cocompact_field_in_adeles
  disc _ h := K_discrete h
  idele := ideleK
  χ := χ
end LocalHarmonicAnalysis.FlathNumberField
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open AutomorphicRepresentationsGL Red
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K]
open scoped ComplexOrder in
theorem iwasawa_exists_unitary_mul_upperTriangular {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (g : GL (Fin n) 𝕜) :
    ∃ k : GL (Fin n) 𝕜, k.val * k.valᴴ = 1 ∧ (g * k).val.IsUpperTriangular := by
  have hG := PosDef.conjTranspose_mul_self (g⁻¹).val (mulVec_injective_of_isUnit (g⁻¹).isUnit)
  have h1 := LDL.diag_eq_lowerInv_conj hG
  have hp : (LDL.diag hG).PosDef := by
    rw [h1]; exact hG.mul_mul_conjTranspose_same (vecMul_injective_of_invertible _)
  have hd : ∀ i, 0 < LDL.diagEntries hG i := fun i => by simpa [LDL.diag] using hp.diag_pos (i := i)
  set A := (LDL.lowerInv hG)ᴴ * Matrix.diagonal fun i => (((√(RCLike.re (LDL.diagEntries hG i)))⁻¹ : ℝ) : 𝕜) with hA
  have h : Aᴴ * ((g⁻¹).valᴴ * (g⁻¹).val) * A = 1 := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * _) _ᴴ, ← Matrix.mul_assoc (LDL.lowerInv hG), ← Matrix.mul_assoc (LDL.lowerInv hG), ← h1,
      LDL.diag, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    obtain ⟨a, b⟩ := RCLike.pos_iff.1 (hd i)
    have e : LDL.diagEntries hG i = (RCLike.re (LDL.diagEntries hG i) : ℝ) := RCLike.ext (by simp) (by rw [b, RCLike.ofReal_im])
    have h2 := Real.mul_self_sqrt a.le
    have h3 := Real.sqrt_pos.2 a
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]
    conv_lhs => enter [2, 1]; rw [e]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_one]
    congr 1; field_simp; linarith
  have hd : A.det ≠ 0 := fun h0 => by
    have := congrArg det h
    rw [det_mul, h0] at this; simp at this
  refine ⟨g⁻¹ * GeneralLinearGroup.mkOfDetNeZero A hd, ?_, ?_⟩
  · exact mul_eq_one_comm.1 (by
      rw [← h]; show ((g⁻¹).val * A)ᴴ * ((g⁻¹).val * A) = _
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc])
  · rw [mul_inv_cancel_left]
    intro a b (h : b < a)
    show A a b = 0
    rw [hA, mul_diagonal, conjTranspose_apply, LDL.isLowerTriangular_lowerInv hG (OrderDual.toDual_lt_toDual.2 h), star_zero, zero_mul]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def UG (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι 𝕜) where
  carrier := {k | k.val * k.valᴴ = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
    show (a.val * b.val) * (a.val * b.val)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b.val, hb, Matrix.one_mul, ha]
  inv_mem' := fun {a} (ha : _ = _) => by
    show (a⁻¹).val * (a⁻¹).valᴴ = 1
    rw [left_inv_eq_right_inv a.inv_mul ha, conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 ha
theorem norm_entry_le_one_of_mem_UG {𝕜 : Type} [RCLike 𝕜] {k : GL ι 𝕜} (h : k ∈ UG 𝕜 ι) (a c) : ‖k.val a c‖ ≤ 1 :=
  entry_norm_bound_of_unitary (mem_unitaryGroup_iff.2 h) a c
theorem isClosed_unitaryGroup_GL {𝕜 : Type} [RCLike 𝕜] : IsClosed (UG 𝕜 ι : Set (GL ι 𝕜)) :=
  isClosed_eq (Units.continuous_val.matrix_mul Units.continuous_val.matrix_conjTranspose) continuous_const
def eV (v : Pl K) : AdeleRingProduct K →+* Fv K v := (ev v).comp (RingHom.snd _ _)
theorem eV_cont (v) : Continuous (eV (K := K) v) := (ev_cont v).comp continuous_snd
variable (K ι) in
def AdelicMaximalCompact₂ : Subgroup (GL ι (AdeleRingProduct K)) := ((⨅ w, (UG ℝ ι).comap (GeneralLinearGroup.map (eR w))) ⊓
  ⨅ w, (UG ℂ ι).comap (GeneralLinearGroup.map (eC w))) ⊓ ⨅ v, (SymplecticTransfer.IntegralGLSubgroup v ι).comap (GeneralLinearGroup.map (eV v))
theorem mem_adelicMaximalCompact_iff {k} : k ∈ AdelicMaximalCompact₂ K ι ↔ ((∀ w, GeneralLinearGroup.map (eR w) k ∈ UG ℝ ι) ∧
    ∀ w, GeneralLinearGroup.map (eC w) k ∈ UG ℂ ι) ∧ ∀ v, GeneralLinearGroup.map (eV v) k ∈ SymplecticTransfer.IntegralGLSubgroup v ι := by
  simp only [AdelicMaximalCompact₂, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
theorem isCompact_adelicMaximalCompact₂ (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) : IsCompact (AdelicMaximalCompact₂ K ι : Set (GL ι (AdeleRingProduct K))) := by
  have b : ∀ k ∈ AdelicMaximalCompact₂ K ι, ∀ a c, k.val a c ∈ (adK χ).box 1 := fun k hk a c =>
    ⟨max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => norm_entry_le_one_of_mem_UG ((mem_adelicMaximalCompact_iff.1 hk).1.1 w) a c)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => norm_entry_le_one_of_mem_UG ((mem_adelicMaximalCompact_iff.1 hk).1.2 w) a c),
      fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 ((mem_adelicMaximalCompact_iff.1 hk).2 v)).1 a c⟩
  refine (SymplecticTransfer.gl_closedEmb.isCompact_preimage ((ent_cpt ((adK χ).box_cpt 1)).prod
    (ent_cpt ((adK χ).box_cpt 1)))).of_isClosed_subset ?_ fun k hk => ⟨b k hk, b _ (inv_mem hk)⟩
  simp only [AdelicMaximalCompact₂, Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_comap]
  exact ((isClosed_iInter fun w => isClosed_unitaryGroup_GL.preimage (SymplecticTransfer.glMap_cont (continuous_realComponent w))).inter
    (isClosed_iInter fun w => isClosed_unitaryGroup_GL.preimage (SymplecticTransfer.glMap_cont (continuous_complexComponent w)))).inter
    (isClosed_iInter fun v => SymplecticTransfer.integralGLSubgroup_compact.isClosed.preimage (SymplecticTransfer.glMap_cont (eV_cont v)))
theorem adele_ext_of_components {x y : AdeleRingProduct K} (h1 : ∀ w, eR w x = eR w y) (h2 : ∀ w, eC w x = eC w y) (h3 : ∀ v, eV v x = eV v y) :
    x = y := adeleRingProduct_ext h1 h2 (ext_ev h3)
theorem mat_ext' {M N : Matrix ι ι (AdeleRingProduct K)} (h1 : ∀ w, M.map (eR w) = N.map (eR w))
    (h2 : ∀ w, M.map (eC w) = N.map (eC w)) (h3 : ∀ v, M.map (eV v) = N.map (eV v)) : M = N :=
  Matrix.ext fun a b => adele_ext_of_components (fun w => congrFun (congrFun (h1 w) a) b) (fun w => congrFun (congrFun (h2 w) a) b)
    fun w => congrFun (congrFun (h3 w) a) b
def adelicMatrixHom₂ : GA K ι →* Matrix ι ι (AdeleRingProduct K) where
  toFun g := of fun a b => ((fun w => (g.1.1 w).val a b, fun w => (g.1.2 w).val a b), g.2.val a b)
  map_one' := mat_ext' (fun w => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    (fun w => (Matrix.map_one _ (map_zero _) (map_one _)).symm) fun v => by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact Matrix.map_one _ (map_zero (ev v)) (map_one _)
  map_mul' g h := mat_ext' (fun w => by rw [Matrix.map_mul]; rfl) (fun w => by rw [Matrix.map_mul]; rfl) fun v => by
    rw [Matrix.map_mul]; exact Matrix.map_mul (f := ev v)
def jG : GA K ι →* GL ι (AdeleRingProduct K) := adelicMatrixHom₂.toHomUnits
def tG (g : GL ι (AdeleRingProduct K)) : GA K ι := ((fun w => GeneralLinearGroup.map (eR w) g, fun w => GeneralLinearGroup.map (eC w) g),
  GeneralLinearGroup.map (RingHom.snd _ _) g)
theorem tG_jG_eq_self (g : GA K ι) : tG (jG g) = g := rfl
theorem jG_tG_eq_self (g : GL ι (AdeleRingProduct K)) : jG (tG g) = g := Units.ext rfl
theorem continuous_vG : Continuous (adelicMatrixHom₂ : GA K ι → Matrix ι ι (AdeleRingProduct K)) := continuous_matrix fun a b => by
  have c1 := SymplecticTransfer.gl_entry_cont (A := ℝ) a b
  have c2 := SymplecticTransfer.gl_entry_cont (A := ℂ) a b
  have c3 := SymplecticTransfer.gl_entry_cont (A := FiniteAdeles₄ K) a b
  show Continuous fun g : GA K ι => (((fun w => (g.1.1 w).val a b, fun w => (g.1.2 w).val a b), g.2.val a b) : AdeleRingProduct K)
  fun_prop
theorem isClosedEmbedding_jG : IsClosedEmbedding (jG : GA K ι → GL ι (AdeleRingProduct K)) :=
  Function.LeftInverse.isClosedEmbedding (f := tG) tG_jG_eq_self
    (((continuous_pi fun w => SymplecticTransfer.glMap_cont (continuous_realComponent w)).prodMk (continuous_pi fun w => SymplecticTransfer.glMap_cont (continuous_complexComponent w))).prodMk
      (SymplecticTransfer.glMap_cont continuous_snd)) (Units.continuous_iff.2 ⟨continuous_vG, continuous_vG.comp continuous_inv⟩)
theorem det_jG_eq_vI_detA (g : GA K ι) : (jG g).val.det = ideleToAdele (adelicDet g) :=
  adeleRingProduct_ext (fun w => RingHom.map_det _ _) (fun w => RingHom.map_det _ _) (RingHom.map_det (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) _)
theorem adelicEmbedding_rational_eq_map (γ : GL ι K) : jG (rationalToAdelicGL₄ K ι γ) = GeneralLinearGroup.map (φK K) γ := Units.ext rfl
variable {n : ℕ}
theorem iwasawa_exists_integralGL_mul_upperTriangular {v : Pl K} (g : GL (Fin n) (Fv K v)) : ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (g * k).val.IsUpperTriangular := by
  obtain ⟨u, μ, k, hk, hu, h⟩ := SymplecticTransfer.iwasawa_GL g
  refine ⟨k⁻¹, inv_mem hk, ?_⟩
  rw [h, mul_inv_cancel_right]
  exact BlockTriangular.mul (fun a b (h : b < a) => (hu a b h.le).trans (one_apply_ne h.ne')) (blockTriangular_diagonal _)
theorem iwasawa_adelicGL (g : GL (Fin n) (AdeleRingProduct K)) : ∃ b, ∃ k ∈ AdelicMaximalCompact₂ K (Fin n), b.val.IsUpperTriangular ∧ g = b * k := by
  choose x x1 x2 using fun w => iwasawa_exists_unitary_mul_upperTriangular (GeneralLinearGroup.map (eR w) g)
  choose z z1 z2 using fun w => iwasawa_exists_unitary_mul_upperTriangular (GeneralLinearGroup.map (eC w) g)
  choose y y1 y2 using fun v => iwasawa_exists_integralGL_mul_upperTriangular (GeneralLinearGroup.map (eV v) g)
  let m : (∀ v, Matrix (Fin n) (Fin n) (Fv K v)) → Prop := fun y => ∀ v, SymplecticTransfer.IsIntegralMatrix₃ v (y v)
  let M : ∀ y, m y → Matrix (Fin n) (Fin n) (FiniteAdeles₄ K) := fun y h a b => FiniteAdeles₄.mk' (fun v => y v a b) (.of_forall fun v => h v a b)
  have e : M _ (fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (y1 v)).1) * M _ (fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (y1 v)).2) = 1 :=
    Matrix.ext fun a b => ext_ev fun v => by
      rw [← Matrix.map_apply (f := ev v), ← Matrix.map_apply (f := ev v), Matrix.map_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact congrFun (congrFun (y v).mul_inv a) b
  let k : GL (Fin n) (AdeleRingProduct K) := jG ((x, z), ⟨_, _, e, mul_eq_one_comm.1 e⟩)
  have k3 : ∀ v, GeneralLinearGroup.map (eV v) k = y v := fun v => Units.ext rfl
  have hk : k ∈ AdelicMaximalCompact₂ K (Fin n) := mem_adelicMaximalCompact_iff.2 ⟨⟨x1, z1⟩, fun v => k3 v ▸ y1 v⟩
  refine ⟨g * k, k⁻¹, inv_mem hk, fun a b h => adele_ext_of_components (fun w => ?_) (fun w => ?_) fun v => ?_, by simp⟩ <;> rw [map_zero]
  · exact (congrArg (fun g : GL _ ℝ => g.val a b) (map_mul (GeneralLinearGroup.map (eR w)) g k)).trans (x2 w h)
  · exact (congrArg (fun g : GL _ ℂ => g.val a b) (map_mul (GeneralLinearGroup.map (eC w)) g k)).trans (z2 w h)
  · exact (congrArg (fun g : GL _ (Fv K v) => g.val a b) (map_mul (GeneralLinearGroup.map (eV v)) g k)).trans (y2 v h)
theorem exists_chi : ∃ χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ, ∀ k ∈ AdelicMaximalCompact₂ K ι, k.val.map (adK χ).χ' * (k.val.map (adK χ).χ')ᴴ = 1 := by
  rcases nonempty_realPlace_or_complexPlace₂ K with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · refine ⟨Complex.ofRealAm.comp ((Pi.evalAlgHom ℝ _ w).comp (AlgHom.fst ℝ _ _)), fun k hk => ?_⟩
    have := congrArg (Complex.ofRealHom.mapMatrix) ((mem_adelicMaximalCompact_iff.1 hk).1.1 w)
    rw [map_mul, map_one] at this
    exact (congrArg₂ (· * ·) rfl (Matrix.ext fun a b => Complex.conj_ofReal _)).trans this
  · exact ⟨(Pi.evalAlgHom ℝ _ w).comp (AlgHom.snd ℝ _ _), fun k hk => (mem_adelicMaximalCompact_iff.1 hk).1.2 w⟩
end LocalHarmonicAnalysis.FlathNumberField
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL FlathNumberField
theorem reductionTheoryStatement_numberField (K : Type) [Field K] [NumberField K] (n : ℕ) : ReductionTheoryStatement K n := fun μ D _ hD => by
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin n)
  let P : KD (adK χ) (Fin n) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  have ld : ∀ g : GA K (Fin n), (adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ G1 K (Fin n) := fun g => by
    rw [AD.LogDet₂, det_jG_eq_vI_detA, mem_normOneSubgroup]
    show LogIdeleNorm _ = 0 ↔ _
    rw [LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  have X : IsNormOneEmbedding (adK χ) (jG.comp (G1 K (Fin n)).subtype) (Γ1 K (Fin n)) :=
    ⟨isClosedEmbedding_jG.comp isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
      fun h => ⟨⟨tG g, (ld _).1 (by rwa [jG_tG_eq_self])⟩, jG_tG_eq_self g⟩⟩, fun h => mem_Γ1.trans (exists_congr fun γ =>
      isClosedEmbedding_jG.injective.eq_iff.symm)⟩
  refine ⟨vol X P μ hD, X.smoother P μ hD fun c hc => ⟨c, hc, Subgroup.ext fun u => ?_⟩⟩
  rw [Subgroup.mem_comap, SymplecticTransfer.mem_unipotentRadicalGL, Subgroup.mem_subgroupOf, mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
end LocalHarmonicAnalysis
end
end
section
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer AdelicSymplecticBasics
open WeilRepresentationPresentation (norm_toV_le_one_iff int_of poles eT eT_eq_one eT_int exists_den)
variable {F : Type} [Field F] [NumberField F]
def IsGlobalPrincipalPart (v : Pl F) (x : Fv F v) (q : F) : Prop := ‖toV v q - x‖ ≤ 1 ∧ ∀ w, w ≠ v → ‖toV w q‖ ≤ 1
theorem ex_f (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ q : F, ∀ v, ‖toV v q - AutomorphicRepresentationsGL.ev v a‖ ≤ 1 := by
  obtain ⟨q, h⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open (s := {y | y - a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F}) (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (by fun_prop))
    ⟨a, by simp⟩
  exact ⟨q, fun v => by simpa [AutomorphicRepresentationsGL.ev_alg] using AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 h v⟩
theorem ap_of {v : Pl F} {x : Fv F v} {q : F} (h : ∀ w, ‖toV w q - AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 0 x)‖ ≤ 1) : IsGlobalPrincipalPart v x q :=
  ⟨by simpa [AutomorphicRepresentationsGL.ev_update_self] using h v, fun w hw => by simpa [AutomorphicRepresentationsGL.ev_update_ne hw] using h w⟩
theorem exists_ap (v : Pl F) (x : Fv F v) : ∃ q, IsGlobalPrincipalPart v x q := (ex_f (AutomorphicRepresentationsGL.upd v 0 x)).imp fun _ => ap_of
theorem ap_eq {v : Pl F} {x : Fv F v} {q q' : F} (h : IsGlobalPrincipalPart v x q) (h' : IsGlobalPrincipalPart v x q') : eT (-q) = eT (-q') := by
  obtain ⟨a, ha⟩ := int_of (q := q - q') fun w => by
    by_cases e : w = v
    · subst e; simpa using norm_sub_le_of_le_local h.1 h'.1
    · simpa using norm_sub_le_of_le_local (h.2 w e) (h'.2 w e)
  have : -q' = -q + a := by rw [ha]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
def psi (v : Pl F) : AddChar (Fv F v) Circle where
  toFun x := eT (-(exists_ap v x).choose)
  map_zero_eq_one' := by
    rw [ap_eq (exists_ap v 0).choose_spec (q' := 0) ⟨by simp, by simp⟩]; simp
  map_add_eq_mul' x y := by
    have hx := (exists_ap v x).choose_spec
    have hy := (exists_ap v y).choose_spec
    rw [ap_eq (exists_ap v (x + y)).choose_spec (q' := (exists_ap v x).choose + (exists_ap v y).choose)
      ⟨by convert norm_add_le_of_le_local hx.1 hy.1 using 2; rw [map_add]; ring,
        fun w hw => by rw [map_add]; exact norm_add_le_of_le_local (hx.2 w hw) (hy.2 w hw)⟩, neg_add, AddChar.map_add_eq_mul]
theorem psi_eq {v : Pl F} {x : Fv F v} {q : F} (h : IsGlobalPrincipalPart v x q) : psi v x = eT (-q) :=
  by
  have := ap_eq (exists_ap v x).choose_spec h
  unfold psi
  rw [AddChar.coe_mk]; exact this
theorem psi_triv (v : Pl F) (x : Fv F v) (h : ‖x‖ ≤ 1) : psi v x = 1 := by
  rw [psi_eq (q := 0) ⟨by simpa using h, by simp⟩]; simp
theorem psi_cont (v : Pl F) : Continuous (psi v) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have : y = x + (y - x) := by ring
  rw [this, AddChar.map_add_eq_mul, psi_triv v (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
theorem psi_bd : ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ (v : Pl F) (x : Fv F v), 1 < ‖x‖ → (∀ y, ‖y‖ ≤ ‖x‖ → psi v y = 1) →
    ‖toV v (N : F)‖ * ‖x‖ ≤ 1 := by
  obtain ⟨N, h0, hN⟩ := exists_den (F := F)
  refine ⟨N, h0, fun v x hx h => ?_⟩
  obtain ⟨q, hq⟩ := exists_ap v x
  have e : ‖toV v q‖ = ‖x‖ := by
    have : toV v q = x + (toV v q - x) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hq.1.trans_lt hx).ne', max_eq_left (hq.1.trans hx.le)]
  obtain ⟨b, hb⟩ := hN q fun a => by
    rw [← neg_neg (q * a), ← psi_eq (v := v) (x := toV v (-(q * a))) ⟨by simp, fun w hw => by
      simpa using mul_le_one₀ (hq.2 w hw) (norm_nonneg _) (norm_toCompletion_integer_le_one a)⟩]
    refine h _ ?_
    rw [map_neg, norm_neg, map_mul, norm_mul, e]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_toCompletion_integer_le_one a)
  rw [← e, ← norm_mul, ← map_mul, ← hb]; exact norm_toCompletion_integer_le_one b
theorem psi_ne (v : Pl F) : psi v ≠ 1 := fun h => by
  obtain ⟨N, h0, hN⟩ := psi_bd (F := F)
  have p : 0 < ‖toV v (N : F)‖ := norm_pos_iff.2 (by simpa using h0)
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm (Fv F v) (max 1 ‖toV v (N : F)‖⁻¹)
  have := hN v x (lt_of_le_of_lt (le_max_left _ _) hx) (by simp [h])
  have h2 := (inv_lt_iff_one_lt_mul₀' p).1 (lt_of_le_of_lt (le_max_right _ _) hx)
  linarith
theorem psi_unram : ∀ᶠ v in cofinite, Unram v (psi (F := F) v) := by
  obtain ⟨N, h0, hN⟩ := psi_bd (F := F)
  filter_upwards [(poles (N : F)⁻¹).compl_mem_cofinite] with v hv
  refine ⟨psi_triv v, ?_⟩
  by_contra! e
  have p : 0 < ‖toV v (N : F)‖ := norm_pos_iff.2 (by simpa using h0)
  have hx : ‖(unif v ^ (-1 : ℤ)).val‖ = qv v := by rw [norm_unif_zpow]; simp
  have := hN v _ (hx ▸ one_lt_residueCard₇ v) (hx ▸ e)
  rw [hx] at this
  have h1 : ‖toV v (N : F)‖⁻¹ ≤ 1 := by simpa using hv
  have := (inv_le_one₀ p).1 h1
  nlinarith [one_lt_residueCard₇ v]
theorem f_eq {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q q' : F} (h : ∀ v, ‖toV v q - AutomorphicRepresentationsGL.ev v a‖ ≤ 1) (h' : ∀ v, ‖toV v q' - AutomorphicRepresentationsGL.ev v a‖ ≤ 1) :
    eT (-q) = eT (-q') := by
  obtain ⟨a, ha⟩ := int_of (q := q - q') fun w => by simpa using norm_sub_le_of_le_local (h w) (h' w)
  have : -q' = -q + a := by rw [ha]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
def finiteAdeleAddChar : AddChar (AutomorphicRepresentationsGL.FiniteAdeles₄ F) Circle where
  toFun x := eT (-(ex_f x).choose)
  map_zero_eq_one' := by rw [f_eq (ex_f 0).choose_spec (q' := 0) (by simp)]; simp
  map_add_eq_mul' x y := by
    rw [f_eq (ex_f (x + y)).choose_spec (q' := (ex_f x).choose + (ex_f y).choose) fun v => by
      convert norm_add_le_of_le_local ((ex_f x).choose_spec v) ((ex_f y).choose_spec v) using 2; rw [map_add, map_add]; ring,
      neg_add, AddChar.map_add_eq_mul]
theorem finiteAdeleCharacter_eq_of_norm_sub_le {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q : F} (h : ∀ v, ‖toV v q - AutomorphicRepresentationsGL.ev v a‖ ≤ 1) : finiteAdeleAddChar a = eT (-q) :=
  by
  have := f_eq (ex_f a).choose_spec h
  unfold finiteAdeleAddChar
  rw [AddChar.coe_mk]; exact this
theorem finiteAdelicChar_update (v : Pl F) (x) : finiteAdeleAddChar (AutomorphicRepresentationsGL.upd v 0 x) = psi v x :=
  let ⟨_, h⟩ := ex_f (AutomorphicRepresentationsGL.upd v 0 x); (finiteAdeleCharacter_eq_of_norm_sub_le h).trans (psi_eq (ap_of h)).symm
theorem continuous_finiteAdeleCharacter : Continuous (finiteAdeleAddChar (F := F)) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [(AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_sub_right x)).mem_nhds (by simp)] with y hy
  have : y = x + (y - x) := by ring
  rw [this, AddChar.map_add_eq_mul, finiteAdeleCharacter_eq_of_norm_sub_le (a := y - x) (q := 0) fun v => by
    rw [map_zero, zero_sub, norm_neg]; exact AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 hy v]
  simp
open FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
def trI (x : ArchimedeanCompletionProduct F) : ℝ := ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re
theorem archimedeanTrace_add (x y : ArchimedeanCompletionProduct F) : trI (x + y) = trI x + trI y := by
  simp [trI, Finset.sum_add_distrib, mul_add]; ring
theorem archimedeanTrace_rational (q : F) : trI (φK F q).1 = ((Algebra.trace ℚ F q : ℚ) : ℝ) := by
  classical
  have h := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := q))
  have e : ∀ φ : F →+* ℂ, (φ q).re = ((InfinitePlace.mk φ).embedding q).re := fun φ => by
    rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h]
  rw [Complex.re_sum, ← (RingHom.equivRatAlgHom (R := F) (S := ℂ)).sum_comp] at h
  refine Eq.trans ?_ (show _ = _ from h.symm)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun φ _ => (e φ).symm)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := InfinitePlace.mk) (by simp)]
  rw [Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl (g := fun _ => (w.embedding q).re) fun φ hφ => by
    rw [(Finset.mem_filter.1 hφ).2]]
  simp only [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [InfinitePlace.sum_eq_sum_add_sum, trI]
  congr 1
  · refine (Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun w _ => ?_)
    rw [InfinitePlace.mult_isReal, ← InfinitePlace.embedding_of_isReal_apply w.2]; simp; rfl
  · refine (Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun w _ => ?_)
    rw [InfinitePlace.mult_isComplex]; rfl
variable (F) in
def χK : AddChar (AdeleRingProduct F) ℂ where
  toFun x := Circle.exp (2 * Real.pi * trI x.1) * finiteAdeleAddChar x.2
  map_zero_eq_one' := by simp [trI]
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, archimedeanTrace_add, mul_add, Circle.exp_add, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
theorem χK_ap (x : AdeleRingProduct F) : χK F x = Circle.exp (2 * Real.pi * trI x.1) * finiteAdeleAddChar x.2 := rfl
theorem χK_cont : Continuous (χK F) := by
  have : Continuous (trI : ArchimedeanCompletionProduct F → ℝ) := by unfold trI; fun_prop
  have c : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact ((c.comp (Circle.exp.continuous.comp (continuous_const.mul (this.comp continuous_fst)))).mul
    (c.comp (continuous_finiteAdeleCharacter.comp continuous_snd))).congr fun x => (χK_ap x).symm
theorem χK_nrm (x) : ‖χK F x‖ = 1 := by rw [χK_ap, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]
theorem χK_rat (q) : χK F (φK F q) = 1 := by
  rw [χK_ap, archimedeanTrace_rational, finiteAdeleCharacter_eq_of_norm_sub_le (q := q) fun v => by simp [φK, AutomorphicRepresentationsGL.ev_alg], ← Circle.coe_mul]
  show ((eT q * eT (-q) : Circle) : ℂ) = 1
  rw [← AddChar.map_add_eq_mul]; simp
theorem standardAdeleCharacter_nondegenerate (x) (h : ∀ y, χK F (y * x) = 1) : x = 0 := by
  classical
  have k : ∀ y : ArchimedeanCompletionProduct F, trI (y * x.1) ≠ 2⁻¹ := fun y e => by
    have := h (y, 0)
    rw [χK_ap, Prod.fst_mul, Prod.snd_mul, e, zero_mul, AddChar.map_zero_eq_one, Circle.coe_exp,
      show ((2 * Real.pi * 2⁻¹ : ℝ) : ℂ) = Real.pi by push_cast; ring, Complex.exp_pi_mul_I] at this
    norm_num at this
  refine Prod.ext (Prod.ext (funext fun w => by_contra fun c => k (Pi.single w (2 * x.1.1 w)⁻¹, 0) ?_)
    (funext fun w => by_contra fun c => k (0, Pi.single w (4 * x.1.2 w)⁻¹) ?_)) (AutomorphicRepresentationsGL.ext_ev fun v => by_contra fun c => ?_)
  · have c : x.1.1 w ≠ 0 := c
    rw [trI, Finset.sum_eq_single w (fun u _ e => by simp [e]) (by simp)]; simp; field_simp
  · have c : x.1.2 w ≠ 0 := c
    rw [trI, Finset.sum_eq_single (s := Finset.univ (α := AutomorphicRepresentationsGL.CP F)) w (fun u _ e => by simp [e]) (by simp)]
    simp [c, mul_comm _ (4⁻¹ : ℂ)]; norm_num
  · have c : AutomorphicRepresentationsGL.ev v x.2 ≠ 0 := by simpa using c
    refine psi_ne v (AddChar.ext _ _ fun y => Circle.ext ?_)
    have := h (0, AutomorphicRepresentationsGL.upd v 0 (y * (AutomorphicRepresentationsGL.ev v x.2)⁻¹))
    rw [χK_ap, Prod.fst_mul, Prod.snd_mul, zero_mul, show AutomorphicRepresentationsGL.upd v 0 (y * (AutomorphicRepresentationsGL.ev v x.2)⁻¹) * x.2 = AutomorphicRepresentationsGL.upd v 0 y from
      AutomorphicRepresentationsGL.ext_ev fun w => by
        by_cases e : w = v
        · subst e; simp [AutomorphicRepresentationsGL.ev_update_self, c]
        · simp [AutomorphicRepresentationsGL.ev_update_ne e], finiteAdelicChar_update] at this
    simpa [trI] using this
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals EisensteinContinuation.L
open FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK cocompact_field_in_adeles)
variable {F : Type} [Field F] [NumberField F]
structure IsNondegenerateAdeleCharacter (χ : AddChar (AdeleRingProduct F) ℂ) : Prop where
  cont : Continuous χ
  nrm : ∀ x, ‖χ x‖ = 1
  rat : ∀ q, χ (φK F q) = 1
  nd : ∀ x, (∀ y, χ (y * x) = 1) → x = 0
variable {χ : AddChar (AdeleRingProduct F) ℂ}
theorem IsNondegenerateAdeleCharacter.ne (h : IsNondegenerateAdeleCharacter χ) (x) : χ x ≠ 0 := fun e => by simpa [e] using h.nrm x
theorem IsNondegenerateAdeleCharacter.neg (h : IsNondegenerateAdeleCharacter χ) (x) : χ (-x) = conj (χ x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (h.nrm x)]
theorem IsNondegenerateAdeleCharacter.perp (h : IsNondegenerateAdeleCharacter χ) {x : AdeleRingProduct F} (hx : ∀ q, χ (φK F q * x) = 1) : ∃ q, x = φK F q := by
  obtain ⟨C, c1, c3⟩ := cocompact_field_in_adeles (K := F)
  let P : Set (AdeleRingProduct F) := {x | ∀ q, χ (φK F q * x) = 1}
  have Pc : IsClosed P := by
    simp only [P, Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq (h.cont.comp (continuous_const_mul _)) continuous_const
  have U : ∀ᶠ x in 𝓝 (0 : AdeleRingProduct F), ∀ y ∈ C, ‖χ (y * x) - 1‖ < 1 :=
    c1.eventually_forall_of_forall_eventually fun y _ =>
      (show Continuous fun p : AdeleRingProduct F × AdeleRingProduct F => ‖χ (p.2 * p.1) - 1‖ from
        ((h.cont.comp (continuous_snd.mul continuous_fst)).sub continuous_const).norm).continuousAt.eventually_lt
        continuousAt_const (by simp)
  have iso : ∀ᶠ x in 𝓝 (0 : AdeleRingProduct F), x ∈ P → x = 0 := U.mono fun x hx hP => h.nd x fun y =>
    no_small (h.nrm _) fun k => by
      obtain ⟨q, hq⟩ := c3 (k • y)
      have := hx _ hq
      rwa [add_mul, AddChar.map_add_eq_mul, hP q, mul_one, smul_mul_assoc, AddChar.map_nsmul_eq_pow] at this
  have sub : ∀ x ∈ P, ∀ y ∈ P, x - y ∈ P := fun x a y b q => by
    rw [mul_sub, AddChar.map_sub_eq_div, a q, b q, div_one]
  obtain ⟨t, t1, t2⟩ := (c1.inter_right Pc).elim_nhds_subcover (fun x => {y | y - x ∈ P → y - x = 0}) fun x _ =>
    ((continuous_sub_right x).tendsto' x 0 (sub_self x)).eventually iso
  have fin : (C ∩ P).Finite := t.finite_toSet.subset fun y hy => by
    obtain ⟨z, a, b⟩ := Set.mem_iUnion₂.1 (t2 hy)
    rwa [sub_eq_zero.1 (b (sub _ hy.2 _ (t1 z a).2))]
  choose r hr using c3
  have := fin.to_subtype
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun a : F =>
    (⟨φK F a * x + φK F (r (φK F a * x)), hr _, fun q => by
      rw [mul_add, AddChar.map_add_eq_mul, ← mul_assoc, ← map_mul (φK F), ← map_mul (φK F), hx, h.rat, one_mul]⟩ : ↥(C ∩ P))
  have e' := congrArg Subtype.val e
  refine ⟨(a - b)⁻¹ * (r (φK F b * x) - r (φK F a * x)), ?_⟩
  have : φK F (a - b)⁻¹ * φK F (a - b) = 1 := by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hab), map_one]
  rw [map_sub] at this
  simp only at e'
  rw [map_mul, map_sub]
  linear_combination φK F (a - b)⁻¹ * e' - x * this
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def ch (χ : AddChar (AdeleRingProduct F) ℂ) (ξ : κ → F) (x : κ → AdeleRingProduct F) : ℂ := χ (∑ i, φK F (ξ i) * x i)
theorem dualCharacter_add_right (ξ : κ → F) (x y) : ch χ ξ (x + y) = ch χ ξ x * ch χ ξ y := by
  simp only [ch, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
theorem dualCharacter_add_left (ξ η : κ → F) (x) : ch χ (ξ + η) x = ch χ ξ x * ch χ η x := by
  simp only [ch, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
theorem dualCharacter_zero (x : κ → AdeleRingProduct F) : ch χ 0 x = 1 := by simp [ch]
theorem IsNondegenerateAdeleCharacter.dualCharacter_neg (h : IsNondegenerateAdeleCharacter χ) (ξ : κ → F) (x) : ch χ (-ξ) x = conj (ch χ ξ x) := by
  simp only [ch, ← h.neg, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
theorem IsNondegenerateAdeleCharacter.dualCharacter_rational (h : IsNondegenerateAdeleCharacter χ) (ξ q : κ → F) : ch χ ξ (fun i => φK F (q i)) = 1 := by
  simp only [ch, ← map_mul, ← map_sum, h.rat]
theorem IsNondegenerateAdeleCharacter.continuous_dualCharacter (h : IsNondegenerateAdeleCharacter χ) (ξ : κ → F) : Continuous (ch χ ξ) := h.cont.comp (by fun_prop)
theorem IsNondegenerateAdeleCharacter.norm_dualCharacter (h : IsNondegenerateAdeleCharacter χ) (ξ : κ → F) (x) : ‖ch χ ξ x‖ = 1 := h.nrm _
set_option maxHeartbeats 800000 in
theorem IsNondegenerateAdeleCharacter.complete (h : IsNondegenerateAdeleCharacter χ) {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {p : X → κ → AdeleRingProduct F} (hp : ∀ g : (κ → AdeleRingProduct F) → ℂ, Continuous g → AEStronglyMeasurable (fun u => g (p u)) μ)
    {f : (κ → AdeleRingProduct F) → ℂ} (fc : Continuous f) (fp : ∀ (q : κ → F) x, f ((fun i => φK F (q i)) + x) = f x)
    (h0 : ∀ ξ, ∫ u, f (p u) * ch χ ξ (p u) ∂μ = 0) : ∫ u, f (p u) * conj (f (p u)) ∂μ = 0 := by
  let L : AddSubgroup (κ → AdeleRingProduct F) :=
    { carrier := {x | ∀ ξ, ch χ ξ x = 1}
      zero_mem' := fun ξ => by simp [ch]
      add_mem' := fun a b ξ => by rw [dualCharacter_add_right, a ξ, b ξ, one_mul]
      neg_mem' := fun {x} a ξ => by simpa [ch] using a (-ξ) }
  have Lr : ∀ x ∈ L, ∃ q : κ → F, x = fun i => φK F (q i) := fun x hx => by
    choose q hq using fun i => h.perp (x := x i) fun a => by
      have := hx (Pi.single i a)
      rwa [ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same] at this
    exact ⟨q, funext hq⟩
  have : IsClosed (L : Set (κ → AdeleRingProduct F)) := by
    show IsClosed {x | ∀ ξ, ch χ ξ x = 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_eq (h.continuous_dualCharacter ξ) continuous_const
  let Q := (κ → AdeleRingProduct F) ⧸ L
  have : CompactSpace Q := by
    obtain ⟨C, c1, c3⟩ := cocompact_field_in_adeles (K := F)
    choose r hr using c3
    refine ⟨((isCompact_univ_pi fun _ : κ => c1).image QuotientAddGroup.continuous_mk).of_isClosed_subset
      isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨x + fun i => φK F (r (x i)), fun i _ => hr _, QuotientAddGroup.mk_add_of_mem _ fun ξ => h.dualCharacter_rational _ _⟩
  have lift : ∀ g : (κ → AdeleRingProduct F) → ℂ, Continuous g → (∀ (q : κ → F) x, g ((fun i => φK F (q i)) + x) = g x) →
      ∃ G : C(Q, ℂ), ∀ x, G (QuotientAddGroup.mk x) = g x := fun g gc gp =>
    ⟨⟨Quotient.lift g fun a b e => by
      obtain ⟨q, hq⟩ := Lr _ (QuotientAddGroup.leftRel_apply.1 e)
      rw [← gp q a, ← hq]; congr 1; abel, gc.quotient_lift _⟩, fun _ => rfl⟩
  choose e he using fun ξ : κ → F => lift (ch χ ξ) (h.continuous_dualCharacter ξ) fun q x => by rw [dualCharacter_add_right, h.dualCharacter_rational, one_mul]
  obtain ⟨G, hG⟩ := lift f fc fp
  have ext : ∀ a b : C(Q, ℂ), (∀ x, a (QuotientAddGroup.mk x) = b (QuotientAddGroup.mk x)) → a = b := fun a b k =>
    ContinuousMap.ext fun y => by obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y; exact k x
  have em : ∀ a b, e a * e b = e (a + b) := fun a b => ext _ _ fun x => by simp [he, dualCharacter_add_left]
  have es : ∀ a, star (e a) = e (-a) := fun a => ext _ _ fun x => by simp [he, h.dualCharacter_neg]
  let A : StarSubalgebra ℂ C(Q, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range e)
      star_mem' := by
        show Algebra.adjoin ℂ (Set.range e) ≤ star (Algebra.adjoin ℂ (Set.range e))
        refine Algebra.adjoin_le ?_
        rintro - ⟨a, rfl⟩
        exact Algebra.subset_adjoin ⟨-a, (es a).symm⟩ }
  have sp : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range e) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, ext _ _ fun x => by simp [he, dualCharacter_zero]⟩ ?_ hx
    rintro - - - - ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (em a b).symm⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y hxy => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    by_contra! k
    refine hxy (QuotientAddGroup.eq.2 fun ξ => ?_)
    have := k _ ⟨e ξ, Algebra.subset_adjoin ⟨ξ, rfl⟩, rfl⟩
    simp only [he] at this
    have h2 := dualCharacter_add_right (χ := χ) ξ x (-x + y)
    rw [add_neg_cancel_left, ← this] at h2
    exact (mul_left_cancel₀ (h.ne _) (h2.symm.trans (mul_one _).symm))
  have ig : ∀ a : C(Q, ℂ), Integrable (fun u => a (QuotientAddGroup.mk (p u))) μ := fun a =>
    Integrable.of_bound (hp _ (a.continuous.comp QuotientAddGroup.continuous_mk)) ‖a‖
      (.of_forall fun _ => a.norm_coe_le_norm _)
  let T : C(Q, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∫ u, (G * a) (QuotientAddGroup.mk (p u)) ∂μ
      map_add' := fun a b => by rw [← integral_add (ig _) (ig _)]; simp [mul_add]
      map_smul' := fun c a => by
        rw [mul_smul_comm, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; rfl }
  have Tc : Continuous T := (T.mkContinuous (‖G‖ * μ.real Set.univ) fun a =>
    (norm_integral_le_of_norm_le_const (.of_forall fun u => ((G * a).norm_coe_le_norm _).trans
      (norm_mul_le _ _))).trans_eq (by ring)).continuous
  have z : ∀ a ∈ closure (A : Set C(Q, ℂ)), T a = 0 := fun a ha =>
    closure_minimal (t := {a | T a = 0}) (fun a ha => by
      have : a ∈ Submodule.span ℂ (Set.range e) := sp ▸ ha
      exact Submodule.span_le (p := LinearMap.ker T) |>.2 (by
        rintro - ⟨ξ, rfl⟩; simpa [T, hG, he] using h0 ξ) this) (isClosed_eq Tc continuous_const) ha
  simpa [T, hG] using z (star G) (show star G ∈ A.topologicalClosure by rw [top]; trivial)
theorem psK : IsNondegenerateAdeleCharacter (χK F) := ⟨χK_cont, χK_nrm, χK_rat, standardAdeleCharacter_nondegenerate⟩
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ U U' : Subgroup H} [Countable Γ]
structure IsRationalAdditiveSurjection (Γ U : Subgroup H) (p : U → κ → AdeleRingProduct F) : Prop where
  cont : Continuous p
  add : ∀ u v, p (u * v) = p u + p v
  rat : ∀ γ : U, γ.1 ∈ Γ → ∃ q : κ → F, p γ = fun i => φK F (q i)
  surj : Function.Surjective p
def Per (f : (κ → AdeleRingProduct F) → ℂ) : Prop :=
  Continuous f ∧ ∀ (q : κ → F) x, f ((fun i => φK F (q i)) + x) = f x
variable [LocallyCompactSpace U] {ν : Measure U} {E : Set U} {p : U → κ → AdeleRingProduct F} {f : (κ → AdeleRingProduct F) → ℂ}
theorem IsRationalAdditiveSurjection.inv (P : IsRationalAdditiveSurjection Γ U p) (hf : Per f) (γ : U) (h : γ.1 ∈ Γ) (u) : f (p (γ * u)) = f (p u) := by
  obtain ⟨q, e⟩ := P.rat γ h
  rw [P.add, e, hf.2]
theorem IsNondegenerateAdeleCharacter.per (h : IsNondegenerateAdeleCharacter χ) (ξ : κ → F) : Per (ch χ ξ) := ⟨h.continuous_dualCharacter ξ, fun q x => by rw [dualCharacter_add_right, h.dualCharacter_rational, one_mul]⟩
theorem inj (h : IsNondegenerateAdeleCharacter χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection Γ U p) (hf : Per f)
    (h0 : ∀ ξ, ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν = 0) (x) : f x = 0 := by
  have := q.prob; have := q.1; have := q.isRight
  have c := hf.1.comp P.cont
  have k := h.complete (ν.restrict E) (p := p) (fun g hg => (hg.comp P.cont).aestronglyMeasurable) hf.1 hf.2
    fun ξ => by simpa only [h.dualCharacter_neg, Complex.conj_conj, mul_comm] using h0 (-ξ)
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at k
  obtain ⟨y, rfl⟩ := P.surj x
  refine congrFun (WhittakerL2Bounds.zero_of_norm q.2.1 c (fun γ a u => P.inv hf γ a u) ?_) y
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (q.integrableOn (f := fun x => ‖f (p x)‖ ^ 2) (c.norm.pow 2))] at k
  refine (lintegral_congr_ae (k.mono fun u hu => ?_)).trans lintegral_zero
  simpa using hu
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals CellEstimates.MirabolicSeriesAndConstantTerms
open FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG isClosedEmbedding_jG det_jG_eq_vI_detA adelicEmbedding_rational_eq_map jG_tG_eq_self ideleToAdele uA radicalElement_add continuous_radicalElement radicalElement_rational radicalElement_mem_radical cocompact_field_in_adeles)
open Four (wV IndexBelow row rad_col superdiagonalSum_conj col_add col_succ col_zero unitriangular_of_columnUnipotent)
open AutomorphicRepresentationsGL (Γ1)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {b c : Fin n}
abbrev GG (F : Type) [Field F] [NumberField F] (n : ℕ) := AutomorphicRepresentationsGL.G1 F (Fin n)
def jH : GG F n →* GL (Fin n) (AdeleRingProduct F) := jG.comp (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype
theorem isClosedEmbedding_jH : IsClosedEmbedding (jH : GG F n → _) := isClosedEmbedding_jG.comp AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal
theorem adelicGL_embedding_injective : Function.Injective (jH : GG F n → _) := isClosedEmbedding_jH.injective
def rG : GL (Fin n) F →* GG F n := (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _).codRestrict _ AutomorphicRepresentationsGL.rat_mem
theorem jH_rG_eq_map (γ : GL (Fin n) F) : jH (rG γ : GG F n) = GeneralLinearGroup.map (φK F) γ := adelicEmbedding_rational_eq_map γ
theorem mem_ΓL {g : GG F n} : g ∈ Γ1 F (Fin n) ↔ ∃ γ, rG γ = g := AutomorphicRepresentationsGL.mem_Γ1.trans (exists_congr fun γ => (Subtype.ext_iff (a1 := rG γ)).symm)
def mk1 (u : GL (Fin n) (AdeleRingProduct F)) (h : u.val.det = 1) : GG F n := ⟨FlathNumberField.tG u, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by
  rw [show AutomorphicRepresentationsGL.adelicDet (FlathNumberField.tG u) = 1 from FlathNumberField.injective_vI (by rw [← det_jG_eq_vI_detA, jG_tG_eq_self, h, map_one]), AutomorphicRepresentationsGL.ideleNorm_one₂])⟩
theorem jH_mk1_eq_self (u : GL (Fin n) (AdeleRingProduct F)) (h) : jH (mk1 u h) = u := jG_tG_eq_self u
variable (F n) in
def adelicUnipotentRadicalGL₂ (wt : Fin n → ℤ) : Subgroup (GG F n) := (unipotentRadicalGL wt (AdeleRingProduct F)).comap jH
theorem mem_adelicUnipotentRadicalGL {wt} {u : GG F n} : u ∈ adelicUnipotentRadicalGL₂ n F wt ↔ Rad wt (jH u).val := mem_unipotentRadicalGL
theorem isClosed_adelicUnipotentRadicalGL (wt) : IsClosed (adelicUnipotentRadicalGL₂ n F wt : Set (GG F n)) := (isClosed_unipotentRadicalGL _).preimage isClosedEmbedding_jH.continuous
instance (wt) : LocallyCompactSpace (adelicUnipotentRadicalGL₂ n F wt) := (isClosed_adelicUnipotentRadicalGL wt).locallyCompactSpace
theorem quot (wt) : ∃ ν E, IsQ (Γ1 F (Fin n)) (adelicUnipotentRadicalGL₂ n F wt) ν E := by
  have : DiscreteTopology (Γ1 F (Fin n)) := disc_of_inter fun C hC => Set.Finite.of_finite_image (f := Subtype.val)
    (((AutomorphicRepresentationsGL.rat_finite (hC.image continuous_subtype_val)).image (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _)).subset (by
      rintro _ ⟨x, ⟨h, γ, e⟩, rfl⟩; exact ⟨γ, ⟨x, h, e.symm⟩, e⟩)) Subtype.val_injective.injOn
  obtain ⟨C, c1, c3⟩ := cocompact_field_in_adeles (K := F)
  obtain ⟨K1, k1, l1⟩ := cpt_GL (ι := Fin n) ((c1.insert 0).insert 1)
  refine exists_quotient_measure_of_cocompact ((isClosed_adelicUnipotentRadicalGL wt).isClosedEmbedding_subtypeVal.isCompact_preimage (isClosedEmbedding_jH.isCompact_preimage k1)) fun u => ?_
  have rg := mem_adelicUnipotentRadicalGL.1 u.2
  obtain ⟨γ, h1, h2⟩ := rad_reduce (φK F) c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
  let γ' : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero)
  have m : rG γ' ∈ adelicUnipotentRadicalGL₂ n F wt := mem_adelicUnipotentRadicalGL.2 (by rw [jH_rG_eq_map]; exact h1.map _)
  refine ⟨⟨_, m⟩, mem_ΓL.2 ⟨_, rfl⟩, l1 _ (mem_adelicUnipotentRadicalGL.1 (mul_mem m u.2)).det fun a b => ?_⟩
  show (jH (rG γ' * u.1)).val a b ∈ _
  rw [map_mul, jH_rG_eq_map]
  show (γ.map (φK F) * (jH u.1).val) a b ∈ _
  by_cases h : wt b < wt a
  · refine .inr (.inr (h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))))
    exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  · rw [((h1.map _).mul rg) a b (not_lt.1 h), one_apply]; split_ifs <;> simp
variable (F n) in
abbrev AdelicColumnRadical (k : ℕ) := adelicUnipotentRadicalGL₂ n F (wV n k)
theorem mem_adelicColumnRadical {k : ℕ} {u : GG F n} : u ∈ AdelicColumnRadical n F k ↔ Col k (jH u) := by rw [mem_adelicUnipotentRadicalGL, rad_col]
theorem adelicColumnRadical_anti {k k' : ℕ} (h : k ≤ k') : AdelicColumnRadical n F k' ≤ AdelicColumnRadical n F k := fun u hu => mem_adelicColumnRadical.2 (Four.Col.mono (mem_adelicColumnRadical.1 hu) h)
def InR (k : ℕ) (g : GG F n) : Prop := jH g ∈ rowGrp n k _
theorem InR.conj {k : ℕ} {g u : GG F n} (h : InR k g) (hu : u ∈ AdelicColumnRadical n F k) : g * u * g⁻¹ ∈ AdelicColumnRadical n F k :=
  mem_adelicColumnRadical.2 (by rw [map_mul, map_mul, map_inv]; exact (mem_adelicColumnRadical.1 hu).conj h)
theorem InR.inv {k : ℕ} {g : GG F n} (h : InR k g) : InR k g⁻¹ := by rw [InR, map_inv]; exact inv_mem h
theorem inR_V {k k' : ℕ} {u : GG F n} (h : u ∈ AdelicColumnRadical n F k) : InR k' u := unitriangular_le_rowGrp _ (mem_adelicColumnRadical.1 h).mem
theorem inR_rat {k : ℕ} {γ : GL (Fin n) F} (h : γ ∈ rowGrp n k F) : InR k (rG γ) := by
  rw [InR, jH_rG_eq_map]; exact map_rowGrp _ h
theorem rat_N {k k' : ℕ} {γ : GL (Fin n) F} (h : (rG γ : GG F n) ∈ AdelicColumnRadical n F k) : γ ∈ rowGrp n k' F :=
  unitriangular_le_rowGrp _ (Col.mem (k := k) fun i j e => (φK F).injective (by
    have := mem_adelicColumnRadical.1 h i j e
    rw [jH_rG_eq_map] at this
    exact this.trans (by split_ifs <;> simp)))
def sA (u : GG F n) : AdeleRingProduct F := supA (jH u).val
def en (u : GG F n) (i j : Fin n) : AdeleRingProduct F := (jH u).val i j
def pc (c : Fin n) (u : GG F n) : IndexBelow c → AdeleRingProduct F := fun i => en u i.1 c
theorem continuous_adelicEntry₂ (i j) : Continuous fun u : GG F n => en u i j := (gl_entry_cont _ _).comp isClosedEmbedding_jH.continuous
theorem sA_cont : Continuous (sA : GG F n → _) := continuous_superdiagonalSum.comp (Units.continuous_val.comp isClosedEmbedding_jH.continuous)
theorem sA_mul {k k'} {u v : GG F n} (hu : u ∈ AdelicColumnRadical n F k) (hv : v ∈ AdelicColumnRadical n F k') : sA (u * v) = sA u + sA v := by
  rw [sA, map_mul]; exact superdiagonalSum_mul (unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 hu)) (unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 hv))
theorem sA_rat (γ : GL (Fin n) F) : sA (rG γ : GG F n) = φK F (supA γ.val) := by
  rw [sA, jH_rG_eq_map]; exact superdiagonalSum_map₂ _ _
theorem sA_conj (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (h : γ ∈ rowGrp n c F) {u : GG F n}
    (hu : u ∈ AdelicColumnRadical n F c) : sA (rG γ * u * (rG γ)⁻¹) =
      sA u - en u b c + ∑ i : IndexBelow c, φK F (row b c γ i) * pc c u i := by
  rw [sA, map_mul, map_mul, map_inv]; exact superdiagonalSum_conj hbc (inR_rat h) (mem_adelicColumnRadical.1 hu)
theorem columnCoord_mul {u v : GG F n} (hu : u ∈ AdelicColumnRadical n F c) (hv : v ∈ AdelicColumnRadical n F c) : pc c (u * v) = pc c u + pc c v :=
  funext fun i => by rw [pc, en, map_mul]; exact col_add (mem_adelicColumnRadical.1 hu) (mem_adelicColumnRadical.1 hv) i
theorem columnCoord_eq_zero {u : GG F n} (hu : u ∈ AdelicColumnRadical n F (c + 1)) : pc c u = 0 := funext fun i => col_zero (mem_adelicColumnRadical.1 hu) i
theorem mem_succ {u : GG F n} (hu : u ∈ AdelicColumnRadical n F c) (h : pc c u = 0) : u ∈ AdelicColumnRadical n F (c + 1) :=
  mem_adelicColumnRadical.2 (col_succ (mem_adelicColumnRadical.1 hu) (congrFun h))
theorem adelicUnipotentRadicalGL_le_adelicColumnRadical (hbc : (c : ℕ) = b + 1) : adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b) ≤ AdelicColumnRadical n F c := fun u hu => by
  have k : ∀ x y, wV n c x ≤ wV n c y → CuspFormDecay.wc b x ≤ CuspFormDecay.wc b y := fun x y h => not_lt.1 fun e => by
    have := CuspFormDecay.wc_lt_wc_iff.1 e
    simp only [wV, Fin.le_def, Fin.lt_def] at h this; omega
  exact mem_adelicUnipotentRadicalGL.2 fun x y h => mem_adelicUnipotentRadicalGL.1 hu x y (k x y h)
theorem conj_U {A : Type} [CommRing A] {υ Y : GL (Fin n) A} (h : Red.IsUpperUnitriangularGL υ) (hY : Rad (CuspFormDecay.wc c) Y.val) :
    Rad (CuspFormDecay.wc c) (υ⁻¹ * Y * υ).val := by
  obtain ⟨wt, hw⟩ := exists_strictAnti (Fin n)
  have k : ∀ {x : GL (Fin n) A}, Red.IsUpperUnitriangularGL x → ∀ a b, CuspFormDecay.wc c a < CuspFormDecay.wc c b → x.val a b = 0 := fun hx a b e => by
    have l := (CuspFormDecay.wc_lt_wc_iff.1 e).1.trans_lt (CuspFormDecay.wc_lt_wc_iff.1 e).2
    rw [hx a b l.le, one_apply_ne l.ne']
  exact ConstantTermBlocks.SymplecticTransfer.Rad.conj_par hY (k h)
    (k ((Red.isUpperUnitriangular_iff_rad hw).2 (mem_unipotentRadicalGL.1 (inv_mem (mem_unipotentRadicalGL.2 ((Red.isUpperUnitriangular_iff_rad hw).1 h)))))) υ.inv_mul
theorem conj_mem_radL_wc_of_mem_VV {k} {x u : GG F n} (hx : x ∈ AdelicColumnRadical n F k) (hu : u ∈ adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b)) :
    x * u * x⁻¹ ∈ adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b) := mem_adelicUnipotentRadicalGL.2 (by
  have := conj_U (υ := jH x⁻¹) (unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 (inv_mem hx))) (mem_adelicUnipotentRadicalGL.1 hu)
  rwa [← map_inv, inv_inv, ← map_mul, ← map_mul] at this)
def sc (b c : Fin n) (x : IndexBelow c → AdeleRingProduct F) : GG F n :=
  mk1 (uA b fun p => if h : (p.1 : ℕ) < c then x ⟨p.1, h⟩ else 0) (radicalElement_mem_radical _).det
theorem sc_cont : Continuous (sc b c : (IndexBelow c → AdeleRingProduct F) → _) := isClosedEmbedding_jH.isInducing.continuous_iff.2
  ((continuous_radicalElement.comp (continuous_pi fun p => by split_ifs <;> fun_prop)).congr fun x => (jH_mk1_eq_self _ _).symm)
theorem columnSection_mem_adelicUnipotentRadicalGL (x) : (sc b c x : GG F n) ∈ adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b) := mem_adelicUnipotentRadicalGL.2 (by rw [sc, jH_mk1_eq_self]; exact radicalElement_mem_radical _)
theorem sc_mem (hbc : (c : ℕ) = b + 1) (x) : (sc b c x : GG F n) ∈ AdelicColumnRadical n F c := adelicUnipotentRadicalGL_le_adelicColumnRadical hbc (columnSection_mem_adelicUnipotentRadicalGL _)
theorem columnCoord_columnSection (hbc : (c : ℕ) = b + 1) (x : IndexBelow c → AdeleRingProduct F) : pc c (sc b c x) = x := funext fun i => by
  have h := i.2
  have ne : i.1 ≠ c := fun e => by rw [e] at h; omega
  have l : CuspFormDecay.wc b c < CuspFormDecay.wc b i.1 := CuspFormDecay.wc_lt_wc_iff.2 ⟨Fin.le_def.2 (by omega), Fin.lt_def.2 (by omega)⟩
  simp [pc, en, sc, jH_mk1_eq_self, uA, CuspFormDecay.unipotentOfMatrix_val, CuspFormDecay.mk_apply, l, Fin.lt_def.2 h, one_apply_ne ne]
theorem sc_add (x y : IndexBelow c → AdeleRingProduct F) : sc b c (x + y) = sc b c x * sc b c y := adelicGL_embedding_injective (by
  rw [map_mul, sc, sc, sc, jH_mk1_eq_self, jH_mk1_eq_self, jH_mk1_eq_self, ← radicalElement_add]; congr 1; funext p; simp only [Pi.add_apply]; split_ifs <;> simp)
theorem sc_rat (q : IndexBelow c → F) : ∃ γ, (sc b c fun i => φK F (q i)) = rG γ :=
  ⟨CuspFormDecay.uX b (of fun x y => if h : (x : ℕ) < c then q ⟨x, h⟩ else 0), adelicGL_embedding_injective (by
    rw [sc, jH_mk1_eq_self, jH_rG_eq_map, CuspFormDecay.map_unipotentOfMatrix, uA]; congr 1; refine Matrix.ext fun x y => ?_; simp only [of_apply, Matrix.map_apply]; split_ifs <;> simp)⟩
theorem isRationalAdditiveSurjection_columnCoord (hbc : (c : ℕ) = b + 1) : IsRationalAdditiveSurjection (Γ1 F (Fin n)) (AdelicColumnRadical n F c) fun u => pc c u.1 :=
  ⟨continuous_pi fun i => (continuous_adelicEntry₂ _ _).comp continuous_subtype_val, fun u v => columnCoord_mul u.2 v.2, fun γ h => by
    obtain ⟨δ, e⟩ := mem_ΓL.1 h
    exact ⟨fun i => δ.val i.1 c, e ▸ rfl⟩, fun x => ⟨⟨_, sc_mem hbc x⟩, columnCoord_columnSection hbc x⟩⟩
theorem superdiagonalSum_eq_entry (hbc : (c : ℕ) = b + 1) {u : GG F n} (hu : u ∈ adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b)) : sA u = en u b c := by
  have hx := mem_adelicUnipotentRadicalGL.1 hu
  rw [sA, en, superdiagonalSum_fin, Finset.sum_eq_single b (fun i _ hi => Finset.sum_eq_zero fun j _ => ?_) (by simp),
    Finset.sum_eq_single c (fun j _ hj => if_neg fun e => hj (Fin.ext (by omega))) (by simp), if_pos hbc]
  split_ifs with e
  · rw [hx i j (not_lt.1 fun l => hi (Fin.ext (by
      have := CuspFormDecay.wc_lt_wc_iff.1 l; simp only [Fin.le_def, Fin.lt_def] at this; omega))),
      one_apply_ne fun e' => by rw [e'] at e; omega]
  · rfl
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals CellEstimates.MirabolicSeriesAndConstantTerms
open FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open Four (wV IndexBelow row row_le row_surj zf avg)
open AutomorphicRepresentationsGL (Γ1)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {b c : Fin n} {χ : AddChar (AdeleRingProduct F) ℂ} {Φ : GG F n → ℂ}
variable (F n) in
def νV (k : ℕ) : Measure (AdelicColumnRadical n F k) := (quot (F := F) (wV n k)).choose
variable (F n) in
def ColumnRadicalFundamentalDomain (k : ℕ) : Set (AdelicColumnRadical n F k) := (quot (F := F) (wV n k)).choose_spec.choose
theorem qV (k : ℕ) : IsQ (Γ1 F (Fin n)) (AdelicColumnRadical n F k) (νV n F k) (ColumnRadicalFundamentalDomain n F k) :=
  (quot (wV n k)).choose_spec.choose_spec
def AdelicPartialWhittaker (χ : AddChar (AdeleRingProduct F) ℂ) (k : ℕ) (Φ : GG F n → ℂ) (g : GG F n) : ℂ :=
  ∫ u in ColumnRadicalFundamentalDomain n F k, Φ (u.1 * g) * conj (χ (sA u.1)) ∂νV n F k
def Aut (Φ : GG F n → ℂ) : Prop := Continuous Φ ∧ ∀ γ g, Φ (rG γ * g) = Φ g
def HasVanishingConstantTerms₂ (Φ : GG F n → ℂ) : Prop := ∀ b : Fin n, (∃ c, b < c) → ∀ ν E,
  IsQ (Γ1 F (Fin n)) (adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b)) ν E → ∀ g, ∫ u in E, Φ (u.1 * g) ∂ν = 0
theorem sA_one : sA (1 : GG F n) = 0 := by
  simpa using sA_mul (one_mem (AdelicColumnRadical n F 0)) (one_mem (AdelicColumnRadical n F 0))
theorem W_cont (h : IsNondegenerateAdeleCharacter χ) (hΦ : Continuous Φ) (k) : Continuous (AdelicPartialWhittaker χ k Φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV k) ((hΦ.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem adelicWhittakerIntegrand_rational_mul (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) {k k'} (g) : ∀ γ ∈ Γ1 F (Fin n), γ ∈ AdelicColumnRadical n F k → ∀ u ∈ AdelicColumnRadical n F k',
    Φ (γ * u * g) * conj (χ (sA (γ * u))) = Φ (u * g) * conj (χ (sA u)) := fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [mul_assoc, hΦ.2, sA_mul d hu, sA_rat, AddChar.map_add_eq_mul, h.rat, one_mul]
theorem W_V (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) {k} {v} (hv : v ∈ AdelicColumnRadical n F k) (g) : AdelicPartialWhittaker χ k Φ (v * g) = χ (sA v) * AdelicPartialWhittaker χ k Φ g := by
  rw [AdelicPartialWhittaker, AdelicPartialWhittaker, ← (qV k).integral_mul_right (f := fun u => Φ (u.1 * g) * conj (χ (sA u.1)))
    (fun γ a u => adelicWhittakerIntegrand_rational_mul h hΦ g _ a γ.2 _ u.2) ⟨v, hv⟩, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, sA_mul u.2 hv, AddChar.map_add_eq_mul, map_mul, mul_assoc]
  have : χ (sA v) * conj (χ (sA v)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  linear_combination (-Φ (u.1 * (v * g)) * conj (χ (sA u.1))) * this
theorem W_top (Φ : GG F n → ℂ) : AdelicPartialWhittaker χ n Φ = Φ := funext fun g => by
  have := (qV (F := F) (n := n) n).prob
  have e : ∀ u : AdelicColumnRadical n F n, u.1 = 1 := fun u => adelicGL_embedding_injective (by
    rw [map_one]; exact Units.ext (Matrix.ext fun i j => by rw [mem_adelicColumnRadical.1 u.2 i j (.inr j.2)]; simp [one_apply, eq_comm]))
  have : sA (1 : GG F n) = 0 := sA_one
  simp [AdelicPartialWhittaker, e, this]
theorem W_conj (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) {k} {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n k F) (g) :
    AdelicPartialWhittaker χ k Φ (rG γ * g) = ∫ u in ColumnRadicalFundamentalDomain n F k, Φ (u.1 * g) *
      conj (χ (sA (rG γ * u.1 * (rG γ)⁻¹))) ∂νV n F k := by
  rw [AdelicPartialWhittaker, ← (qV k).integral_conj (qV k) (g := rG γ) (fun u => ⟨(inR_rat hγ).conj, fun e => by
      simpa [mul_assoc] using (inR_rat hγ).inv.conj e⟩) (fun u _ => conj_mem_iff (mem_ΓL.2 ⟨γ, rfl⟩) u)
    (f := fun u => Φ (u * (rG γ * g)) * conj (χ (sA u))) (adelicWhittakerIntegrand_rational_mul h hΦ _)]
  simp only [mul_assoc, inv_mul_cancel_left, hΦ.2]
theorem W_N (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) {k k'} {γ : GL (Fin n) F} (hγ : (rG γ : GG F n) ∈ AdelicColumnRadical n F k') (g) :
    AdelicPartialWhittaker χ k Φ (rG γ * g) = AdelicPartialWhittaker χ k Φ g := by
  rw [W_conj h hΦ (rat_N hγ), AdelicPartialWhittaker]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have a := adelicColumnRadical_anti (Nat.zero_le _) hγ
  have a2 := adelicColumnRadical_anti (Nat.zero_le _) u.2
  have e := sA_mul (inv_mem a) a
  have : sA (1 : GG F n) = 0 := sA_one
  rw [inv_mul_cancel, this] at e
  simp only
  rw [sA_mul (mul_mem a a2) (inv_mem a), sA_mul a a2]
  congr 3; linear_combination -e
def ψ' (χ : AddChar (AdeleRingProduct F) ℂ) (b c : Fin n) (ξ : IndexBelow c → F) (u : GG F n) : ℂ :=
  χ (sA u - en u b c) * ch χ ξ (pc c u)
theorem W_coef (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    AdelicPartialWhittaker χ c Φ (rG γ * g) = ∫ u in ColumnRadicalFundamentalDomain n F c, Φ (u.1 * g) * conj (ψ' χ b c (row b c γ) u.1) ∂νV n F c := by
  rw [W_conj h hΦ hγ]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [sA_conj hbc hγ u.2, AddChar.map_add_eq_mul]; rfl
def hh (χ : AddChar (AdeleRingProduct F) ℂ) (Φ : GG F n → ℂ) (b c : Fin n) (g : GG F n) (x : IndexBelow c → AdeleRingProduct F) : ℂ :=
  AdelicPartialWhittaker χ (c + 1) Φ (sc b c x * g)
theorem periodic_adelicPartialWhittaker_column (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (g) : Per (hh χ Φ b c g) := by
  refine ⟨(W_cont h hΦ.1 _).comp (sc_cont.mul continuous_const), fun q x => ?_⟩
  obtain ⟨γ, e⟩ := sc_rat (b := b) q
  have m := sc_mem hbc fun i => φK F (q i)
  rw [e] at m
  rw [hh, sc_add, mul_assoc, e, W_N h hΦ m, hh]
theorem adelicPartialWhittaker_column_zero (g) : hh χ Φ b c g 0 = AdelicPartialWhittaker χ (c + 1) Φ g := by
  rw [hh, show sc b c (0 : IndexBelow c → AdeleRingProduct F) = 1 from mul_eq_left.1 ((sc_add 0 0).symm.trans (by rw [add_zero])), one_mul]
theorem entry_mul_of_mem_adelicColumnRadical (hbc : (c : ℕ) = b + 1) {u v : GG F n} (hu : u ∈ AdelicColumnRadical n F c) (hv : v ∈ AdelicColumnRadical n F c) :
    en (u * v) b c = en u b c + en v b c := congrFun (columnCoord_mul hu hv) ⟨b, by omega⟩
theorem ψ'_mul (hbc : (c : ℕ) = b + 1) (ξ) {u v : GG F n} (hu : u ∈ AdelicColumnRadical n F c) (hv : v ∈ AdelicColumnRadical n F c) :
    ψ' χ b c ξ (u * v) = ψ' χ b c ξ u * ψ' χ b c ξ v := by
  rw [ψ', ψ', ψ', sA_mul hu hv, entry_mul_of_mem_adelicColumnRadical hbc hu hv, columnCoord_mul hu hv, dualCharacter_add_right, add_sub_add_comm, AddChar.map_add_eq_mul]
  ring
theorem ψ'_succ (hbc : (c : ℕ) = b + 1) (ξ) {u : GG F n} (hu : u ∈ AdelicColumnRadical n F (c + 1)) :
    ψ' χ b c ξ u = χ (sA u) := by
  have : en u b c = 0 := congrFun (columnCoord_eq_zero hu) ⟨b, by omega⟩
  simp [ψ', this, columnCoord_eq_zero hu, ch]
theorem fac (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {u} (hu : u ∈ AdelicColumnRadical n F c) (g) :
    AdelicPartialWhittaker χ (c + 1) Φ (u * g) = ψ' χ b c 0 u * hh χ Φ b c g (pc c u) := by
  have m := sc_mem hbc (pc c u)
  have m1 := mul_mem hu (inv_mem m)
  have e : u = u * (sc b c (pc c u))⁻¹ * sc b c (pc c u) := by simp
  have m2 : u * (sc b c (pc c u))⁻¹ ∈ AdelicColumnRadical n F (c + 1) := mem_succ m1 (by
    have := columnCoord_mul m1 m
    rw [← e, columnCoord_columnSection hbc] at this
    exact left_eq_add.1 (this.trans (add_comm _ _)))
  have e2 : ψ' χ b c 0 (sc b c (pc c u)) = 1 := by
    rw [ψ', superdiagonalSum_eq_entry hbc (columnSection_mem_adelicUnipotentRadicalGL _)]; simp [dualCharacter_zero]
  conv_lhs => rw [e, mul_assoc, W_V h hΦ m2]
  conv_rhs => rw [e, ψ'_mul hbc _ m1 m, e2, ψ'_succ hbc _ m2, ← e, mul_one, hh]
def cf (χ : AddChar (AdeleRingProduct F) ℂ) (Φ : GG F n → ℂ) (b c : Fin n) (g : GG F n) (ξ : IndexBelow c → F) : ℂ :=
  ∫ u in ColumnRadicalFundamentalDomain n F c, conj (ch χ ξ (pc c u.1)) * hh χ Φ b c g (pc c u.1) ∂νV n F c
theorem ψ'_cont (h : IsNondegenerateAdeleCharacter χ) (ξ) : Continuous (ψ' χ b c ξ) :=
  (h.cont.comp (sA_cont.sub (continuous_adelicEntry₂ _ _))).mul ((h.continuous_dualCharacter ξ).comp (continuous_pi fun _ => continuous_adelicEntry₂ _ _))
theorem ψ'_rat (h : IsNondegenerateAdeleCharacter χ) (ξ) (γ : GL (Fin n) F) : ψ' χ b c ξ (rG γ) = 1 := by
  rw [ψ', sA_rat, show en (rG γ : GG F n) b c = φK F (γ.val b c) from rfl, ← map_sub, h.rat, one_mul]
  exact h.dualCharacter_rational ξ fun i => γ.val i.1 c
theorem inv1 (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (ξ g) : ∀ γ ∈ Γ1 F (Fin n), γ ∈ AdelicColumnRadical n F c →
    ∀ u ∈ AdelicColumnRadical n F c, Φ (γ * u * g) * conj (ψ' χ b c ξ (γ * u)) = Φ (u * g) * conj (ψ' χ b c ξ u) :=
  fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [mul_assoc, hΦ.2, ψ'_mul hbc _ d hu, ψ'_rat h, one_mul]
theorem coef_eq (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (g ξ) :
    ∫ u in ColumnRadicalFundamentalDomain n F c, Φ (u.1 * g) * conj (ψ' χ b c ξ u.1) ∂νV n F c = cf χ Φ b c g ξ := by
  rw [avg (isClosed_adelicUnipotentRadicalGL _) (isClosed_adelicUnipotentRadicalGL _) (adelicColumnRadical_anti (Nat.le_succ c)) (fun x hx u hu => (inR_V hx).conj hu)
    (qV (c + 1)) (qV c) (D := fun z => Φ (z * g) * conj (ψ' χ b c ξ z))
    ((hΦ.1.comp (continuous_mul_const g)).mul (Complex.continuous_conj.comp (ψ'_cont h ξ))) (inv1 h hΦ hbc ξ g)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ e : AdelicColumnRadical n F (c + 1), Φ (e.1 * z.1 * g) * conj (ψ' χ b c ξ (e.1 * z.1)) =
      Φ (e.1 * (z.1 * g)) * conj (χ (sA e.1)) * conj (ψ' χ b c ξ z.1) := fun e => by
    rw [ψ'_mul hbc _ (adelicColumnRadical_anti (Nat.le_succ _) e.2) z.2, ψ'_succ hbc _ e.2, map_mul, mul_assoc, mul_assoc]
  simp only [e]
  rw [integral_mul_const]
  have := fac h hΦ hbc z.2 g
  rw [AdelicPartialWhittaker] at this
  rw [this]
  have k : χ (sA z.1 - en z.1 b c) * conj (χ (sA z.1 - en z.1 b c)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  simp only [ψ', dualCharacter_zero, map_mul]
  linear_combination (hh χ Φ b c g (pc c z.1) * conj (ch χ ξ (pc c z.1))) * k
theorem fourierCoeff_row_eq_adelicPartialWhittaker (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    cf χ Φ b c g (row b c γ) = AdelicPartialWhittaker χ c Φ (rG γ * g) := by rw [W_coef h hΦ hbc hγ, coef_eq h hΦ hbc]
theorem fourierCoeff_zero_of_vanishingConstantTerms (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (h0 : HasVanishingConstantTerms₂ Φ) (hbc : (c : ℕ) = b + 1) (g) : cf χ Φ b c g 0 = 0 := by
  obtain ⟨ν, E, q⟩ := quot (F := F) (CuspFormDecay.wc b)
  rw [← coef_eq h hΦ hbc]
  refine zf (isClosed_adelicUnipotentRadicalGL _) (isClosed_adelicUnipotentRadicalGL _) (adelicUnipotentRadicalGL_le_adelicColumnRadical hbc) (fun x hx u hu => conj_mem_radL_wc_of_mem_VV hx hu)
    q (qV c) (D := fun z => Φ (z * g) * conj (ψ' χ b c 0 z))
    ((hΦ.1.comp (continuous_mul_const g)).mul (Complex.continuous_conj.comp (ψ'_cont h 0))) (inv1 h hΦ hbc 0 g)
    fun y hy => ?_
  have e : ∀ e : adelicUnipotentRadicalGL₂ n F (CuspFormDecay.wc b), ψ' χ b c 0 (e.1 * y) = ψ' χ b c 0 y := fun e => by
    rw [ψ'_mul hbc _ (adelicUnipotentRadicalGL_le_adelicColumnRadical hbc e.2) hy, ψ', superdiagonalSum_eq_entry hbc e.2]; simp [dualCharacter_zero]
  simp only [e, mul_assoc]
  rw [integral_mul_const, h0 b ⟨c, Fin.lt_def.2 (by omega)⟩ ν E q, zero_mul]
theorem W_inj (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (h0 : HasVanishingConstantTerms₂ Φ) (hn : 1 ≤ n) (hW : AdelicPartialWhittaker χ 1 Φ = 0) : Φ = 0 := by
  have : ∀ k, k + 1 ≤ n → AdelicPartialWhittaker χ (k + 1) Φ = 0 := fun k => by
    induction k with
    | zero => exact fun _ => hW
    | succ k ih =>
      intro hk
      let b : Fin n := ⟨k, by omega⟩
      let c : Fin n := ⟨k + 1, by omega⟩
      have hbc : (c : ℕ) = b + 1 := rfl
      funext g
      refine (adelicPartialWhittaker_column_zero (b := b) (c := c) g).symm.trans (inj h (qV c) (isRationalAdditiveSurjection_columnCoord hbc) (periodic_adelicPartialWhittaker_column h hΦ hbc g) (fun ξ => ?_) 0)
      by_cases e : ξ = 0
      · exact e ▸ fourierCoeff_zero_of_vanishingConstantTerms h hΦ h0 hbc g
      · obtain ⟨γ, a, rfl⟩ := row_surj hbc e
        exact (fourierCoeff_row_eq_adelicPartialWhittaker h hΦ hbc a g).trans (congrFun (ih (by omega)) _)
  rw [← W_top (χ := χ) Φ]
  simpa [Nat.sub_add_cancel hn] using this (n - 1) (by omega)
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer
theorem pack {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (h : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) : ∃ (E : URep H) (i : σ →ₗ[ℂ] E.E), Function.Injective i ∧ DenseRange i ∧
    (∀ g (φ ψ : σ), ψ.1 = rt g φ.1 → i ψ = E.ρ g (i φ)) ∧ CompactApproximateIdentity (ur E) μ ∧
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] (p : X → H), Continuous p →
      ∀ α : X → ℂ, Continuous α → ∀ φ : σ, ∃ ψ : σ, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        i ψ = ∫ x, α x • E.ρ (p x) (i φ) ∂ν := by
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  refine ⟨hsURep h hD hΓ, EisensteinContinuation.N.jH h.1, EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD, EisensteinContinuation.N.denseRange_jH h.1, fun g φ ψ e => ?_,
    compactApproximateIdentity_of_smoother h.1 hD hΓ hf hs, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩
  · exact (congrArg _ (Subtype.ext e)).trans (EisensteinContinuation.N.π0_j h.1 hD g φ).symm
  · obtain ⟨m, e⟩ := EisensteinContinuation.N.integral_smul_rep_jH_eq_jH_conv h.1 hD ν hp hα (.of_compactSpace _) φ
    exact ⟨_, rfl, e.symm⟩
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem Γ1_fin (C : Set (AutomorphicRepresentationsGL.G1 K (Fin n))) (hC : IsCompact C) : (C ∩ Γ1 K (Fin n)).Finite :=
  Set.Finite.of_finite_image (f := Subtype.val)
    (((rat_finite (hC.image continuous_subtype_val)).image (rationalToAdelicGL₄ K _)).subset (by
      rintro _ ⟨x, ⟨h, γ, e⟩, rfl⟩; exact ⟨γ, ⟨x, h, e.symm⟩, e⟩)) Subtype.val_injective.injOn
def pjH : AutomorphicRepresentationsGL.GA K (Fin n) →* AutomorphicRepresentationsGL.G1 K (Fin n) := MonoidHom.mk' AutomorphicRepresentationsGL.pj AutomorphicRepresentationsGL.normOneProj_mul
theorem me : MeasurableEmbedding (Subtype.val : AutomorphicRepresentationsGL.G1 K (Fin n) → AutomorphicRepresentationsGL.GA K (Fin n)) :=
  IsClosedEmbedding.measurableEmbedding (f := (Subtype.val : AutomorphicRepresentationsGL.G1 K (Fin n) → AutomorphicRepresentationsGL.GA K (Fin n)))
    AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal
theorem compactApproximateIdentity_ucomp_map_val (E : URep (AutomorphicRepresentationsGL.G1 K (Fin n))) (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (h : CompactApproximateIdentity (ur E) μ) :
    CompactApproximateIdentity (ur (unitaryPullback E pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩)) (μ.map Subtype.val) := fun U hU => by
  have c : Continuous fun q : ℝ × AutomorphicRepresentationsGL.G1 K (Fin n) => scA (aI q.1) * q.2.1 :=
    (continuous_adelicScalar.comp (continuous_archimedeanScalarIdele.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨V1, h1, V2, h2, e⟩ := mem_nhds_prod_iff.1
    ((c.tendsto' (0, 1) 1 (by simp [archimedeanScalarIdele_zero, adelicScalar_one])) hU)
  obtain ⟨α, ac, as, aU, a0, a1, cp⟩ := h V2 h2
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_contDiff_tsupport_subset (n := 0) h1
  have k : ∀ g : AutomorphicRepresentationsGL.G1 K (Fin n), α (AutomorphicRepresentationsGL.pj g.1) * β (tG g.1) = α g := fun g => by rw [AutomorphicRepresentationsGL.normOneProj_coe, tG_eq_zero_of_mem_G1, b5, mul_one]
  refine ⟨fun g => α (AutomorphicRepresentationsGL.pj g) * β (tG g), (ac.comp AutomorphicRepresentationsGL.continuous_normOneProj).mul (b3.continuous.comp continuous_logNormDet),
    HasCompactSupport.intro ((b2.prod as).image c) fun g hg => not_not.1 fun z => hg
      ⟨(tG g, AutomorphicRepresentationsGL.pj g), ⟨subset_tsupport _ (right_ne_zero_of_mul z), subset_tsupport _ (left_ne_zero_of_mul z)⟩, adelicScalar_mul_normOneProj g⟩,
    fun g z => ?_, fun g => mul_nonneg (a0 _) (b4 ⟨_, rfl⟩).1, by rw [me.integral_map]; simp only [k, a1], ?_⟩
  · rw [← adelicScalar_mul_normOneProj g]
    exact e (a := (tG g, AutomorphicRepresentationsGL.pj g)) ⟨b1 (subset_tsupport _ (right_ne_zero_of_mul z)), aU (left_ne_zero_of_mul z)⟩
  · refine (congrArg IsCompactOperator (funext fun v => ?_)).mp cp
    refine .trans (integral_congr_ae (.of_forall fun g => ?_)) (me.integral_map _).symm
    show _ = ((α (AutomorphicRepresentationsGL.pj g.1) * β (tG g.1) : ℝ) : ℂ) • E.ρ (AutomorphicRepresentationsGL.pj g.1) v
    rw [k, AutomorphicRepresentationsGL.normOneProj_coe]
theorem dat (π : Cusp K (Fin n)) : Nonempty (Dat π) := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := π.2
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  obtain ⟨E, i, i1, i2, i3, i4, i5⟩ := pack h hD Γ1_fin hf sm
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  refine ⟨⟨s, unitaryPullback E pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, i ∘ₗ r, i1.comp ri,
    (congrArg Dense (rs.range_comp i)).mpr i2, fun g φ => ?_,
    ⟨μ.map Subtype.val, ⟨fun C hC => ?_⟩, compactApproximateIdentity_ucomp_map_val E μ i4⟩, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩⟩
  · refine .trans ?_ (congrArg _ (i3 (AutomorphicRepresentationsGL.pj g) (r φ) ⟨_, h.1.2.1 _ _ (r φ).2⟩ rfl))
    rw [← map_smul]
    refine congrArg i (Subtype.ext (funext fun x => ?_))
    have := k _ φ.2 x.1 g
    rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  · rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
  · obtain ⟨ψ, e1, e2⟩ := i5 X ν _ (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (fun x => α x * Complex.exp (s * tG (p x)))
      (by have := continuous_logNormDet (K := K) (ι := Fin n); fun_prop) (r φ)
    obtain ⟨ψ, rfl⟩ := rs ψ
    refine ⟨ψ, funext fun g => ?_, e2⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = _ from congrFun e1 (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
theorem Kf_open : IsOpen (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := by
  have : (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) =
      ⋂ a, ⋂ b, {g | g.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K} ∩ {g | (g⁻¹).val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K} := Set.ext fun g => by
    simp only [SetLike.mem_coe, AutomorphicRepresentationsGL.Loc.mem_Kf, mem_integralGLSubgroup, mem_iInter]
    exact ⟨fun h a b => ⟨fun v => (h v).1 a b, fun v => (h v).2 a b⟩,
      fun h v => ⟨fun a b => (h a b).1 v, fun a b => (h a b).2 v⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (gl_entry_cont a b)).inter (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (gl_inv_entry_cont a b))
theorem locallyProfinite_GL_finiteAdeles : HasCompactOpenSubgroupBasis (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := fun U hU => by
  obtain ⟨χ, -⟩ := FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨J, a, b⟩ := FlathNumberField.exists_J (D := FlathNumberField.adK χ) (inter_mem hU (Kf_open.mem_nhds (one_mem _)))
  exact ⟨J, a, AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset (J.isClosed_of_isOpen a) fun g h => (b h).2, fun g h => (b h).1⟩
theorem continuous_finitePlaceEmbedding (v : Pl K) : Continuous (finitePlaceEmbeddingGL (ι := Fin n) v) :=
  (Continuous.prodMk_right 1).comp (Continuous.units_map (jM v) (continuous_matrix fun a b =>
    (continuous_update_finiteAdele v (a := (1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) a b) (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])).comp (continuous_id.matrix_elem a b)))
theorem continuous_realPlaceEmbedding₂ (w : AutomorphicRepresentationsGL.RP K) : Continuous (AutomorphicRepresentationsGL.jR (ι := Fin n) w) := by
  classical
  exact (Continuous.prodMk_left 1).comp ((Continuous.prodMk_left 1).comp
    (continuous_mulSingle (A := fun _ : AutomorphicRepresentationsGL.RP K => GL (Fin n) ℝ) w))
theorem continuous_complexPlaceEmbedding (w : CP K) : Continuous (jC (ι := Fin n) w) := by
  classical
  exact (Continuous.prodMk_left 1).comp ((Continuous.prodMk_right 1).comp
    (continuous_mulSingle (A := fun _ : CP K => GL (Fin n) ℂ) w))
end LocalHarmonicAnalysis.NumberFieldFlath
end
end
