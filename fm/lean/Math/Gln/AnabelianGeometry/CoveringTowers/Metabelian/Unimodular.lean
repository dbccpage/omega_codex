import Gln.AnabelianGeometry.CoveringTowers.Crowell.Hopf
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Logarithm
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Fibres
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Roots

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence

open Matrix Crowell Iwasawa

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T] {K : Crowell p T} {j j' : T →ₜ* T} {f f' : K.module → K.module}
  {d d' : ℤ_[p]}

variable (j f d) in
def HasDeterminant : Prop :=
  ∃ c : ChainMap K K j, ⇑c.hom = f ∧ augmentation p T c.bottom = 1 ∧ IsUnit c.top ∧
    c.middle.det = algebraMap _ _ d * (c.bottom * c.top)

namespace HasDeterminant

theorem isSemilinear (h : HasDeterminant j f d) : IsSemilinear j f := by
  obtain ⟨c, rfl, -⟩ := h
  exact c.isSemilinear

theorem comp (h' : HasDeterminant j' f' d') (h : HasDeterminant j f d) :
    HasDeterminant (j'.comp j) (f' ∘ f) (d' * d) := by
  obtain ⟨⟨c', rfl, b', t', e'⟩, c, rfl, b, t, e⟩ := h', h
  refine ⟨c'.comp c, funext (c'.hom_comp c), by simp [ChainMap.comp, augmentation_map, b, b'],
    t'.mul (t.map _), ?_⟩
  have : (c.middle.map (Iwasawa.map p j')).det = _ := ((Iwasawa.map p j').map_det c.middle).symm
  simp only [ChainMap.comp, Matrix.det_mul, this, e, e', map_mul, AlgHom.commutes]
  ring

theorem det_fibre (h : HasDeterminant j f d) {L : Type} [Field L] {φ : Iwasawa p T →+* L} (Φ : K.Fibre φ)
    (hφ : ∀ a, φ (Iwasawa.map p j a) = φ a) {B : Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) L}
    (hB : ∀ v, Φ.map (f v) = B *ᵥ Φ.map v) : B.det = φ (algebraMap _ _ d) := by
  have := K.isFree
  obtain ⟨c, rfl, b, t, e⟩ := h
  refine (((isUnit_of_augmentation_eq_one b).mul t).map φ).mul_right_cancel ?_
  rw [c.det_fibre Φ hφ hB, e, map_mul]

end HasDeterminant

theorem hasDeterminant_iff {f : Module.End (Iwasawa p T) K.module} :
    HasDeterminant (.id T) f d ↔ K.scalarHom f = 1 ∧ K.det f = algebraMap _ _ d := by
  have := K.isFree
  have hj := isOpen_range_of_surjective (j := .id T) Function.surjective_id
  have key (c : ChainMap K K (.id T)) (hc : ⇑c.hom = f) : K.scalarHom f = augmentation p T c.bottom ∧
      K.det f * (c.bottom * c.top) = c.middle.det :=
    ⟨(congrArg _ hc.symm).trans (c.scalar_hom hj), c.det_mul (fun _ => rfl) (congrFun hc)⟩
  constructor
  · rintro ⟨c, hc, b, t, e⟩
    exact ⟨(key c hc).1.trans b,
      ((isUnit_of_augmentation_eq_one b).mul t).mul_right_cancel ((key c hc).2.trans e)⟩
  · rintro ⟨b, e⟩
    obtain ⟨c, hc⟩ := (isSemilinear_linearMap f).exists_chainMap hj
    have bij := ((isSemilinear_linearMap f).isUnit_scalar_iff Function.bijective_id).1
      (b ▸ isUnit_one : IsUnit (K.scalarHom f))
    exact ⟨c, hc, (key c hc).1 ▸ b, (c.isUnit_of_bijective Function.bijective_id (hc ▸ bij)).2.1,
      e ▸ (key c hc).2.symm⟩

theorem exists_hasDeterminant (hK : IsUnit ((K.rank - 2 : ℕ) : ℤ_[p])) (hj : Function.Bijective j)
    (hf : IsSemilinear j f) (hb : Function.Bijective f) :
    ∃ (a : Iwasawa p T) (d : ℤ_[p]), HasDeterminant j (fun v => a • f v) d := by
  have := K.isFree
  obtain ⟨c, rfl⟩ := hf.exists_chainMap (isOpen_range_of_surjective hj.2)
  obtain ⟨b, t, B, hB, -⟩ := c.isUnit_of_bijective hj hb
  obtain ⟨w, hw⟩ := ((b.mul t).mul (isUnit_det_of_left_inverse hB)).map (augmentation p T)
    |>.exists_left_inv
  obtain ⟨z, hz⟩ := (b.map (augmentation p T)).exists_left_inv
  obtain ⟨a, ha, e⟩ := exists_pow_eq hK (u := algebraMap _ _ w * (c.bottom * c.top * B.det))
    (by simpa using hw)
  have det : c.middle.det * B.det = 1 := by rw [← Matrix.det_mul, hB, det_one]
  refine ⟨algebraMap _ _ z * a, z ^ (K.rank - 2) * w, c.smul _, funext (c.hom_smul _),
    by simp [ChainMap.smul, ha, hz],
    (((IsUnit.of_mul_eq_one _ hz).map _).mul (isUnit_of_augmentation_eq_one ha)).mul t, ?_⟩
  have card : Fintype.card (Fin K.rank) = K.rank - 2 + 2 := by have := K.four_le; simp; omega
  simp only [ChainMap.smul, Matrix.det_smul, card, pow_add, mul_pow, e, map_mul, map_pow]
  linear_combination algebraMap _ (Iwasawa p T) z ^ (K.rank - 2) * algebraMap _ _ w *
    (algebraMap _ _ z * a) ^ 2 * c.bottom * c.top * det

variable {F : TraceFamily ρ T} {r : kernel ρ →* Module.End (Iwasawa p T) K.module} {γ γ' : G}

variable (F r γ f d) in
structure IsNormalized : Prop where
  hasDeterminant : HasDeterminant (F.act γ) f d
  conj : ∀ ν v, f (r ν v) = r (MulAut.conjNormal γ ν) (f v)

theorem IsNormalized.comp (h' : IsNormalized f' d' F r γ') (h : IsNormalized f d F r γ) :
    IsNormalized (f' ∘ f) (d' * d) F r (γ' * γ) := by
  have : (F.act γ').comp (F.act γ) = F.act (γ' * γ) := by ext; exact (F.act_mul ..).symm
  exact ⟨this ▸ h'.1.comp h.1, fun ν v => by simp [h.2, h'.2]⟩

theorem act_eq_id (F : TraceFamily ρ T) (ν : kernel ρ) : F.act ν = .id T := by
  ext
  exact F.act_kernel ..

variable [IsTopologicalGroup T] (hr : ∀ ν, K.trace (r ν) = F.trace ν)
include hr

theorem isNormalized_rep (ν : kernel ρ) : IsNormalized (r ν) 1 F r ν := by
  refine ⟨act_eq_id F ν ▸ hasDeterminant_iff.2 ⟨(isUnit_rank F K).mul_eq_left.1 ?_, ?_⟩, fun μ v => ?_⟩
  · rw [← Crowell.augmentation_trace, hr, F.augmentation_trace_kernel, rank_sub_two F]
    simp [two_mul]
  · rw [det_eq_one hr, map_one]
  · simp only [← Module.End.mul_apply, ← map_mul, MulAut.conjNormal_val, MulAut.conj_apply,
      inv_mul_cancel_right]

theorem IsNormalized.eq_id (h : IsNormalized f d F r 1) : f = id ∧ d = 1 := by
  have := K.isFree
  have hd : HasDeterminant (.id T) f d := act_eq_id F 1 ▸ h.1
  obtain ⟨f, rfl⟩ := hd.isSemilinear.exists_linearMap fun _ => rfl
  obtain ⟨a, rfl⟩ := exists_eq_smul_one hr (f := f) fun ν => by ext; simp [h.2]
  obtain ⟨ha, e⟩ := hasDeterminant_iff.1 hd
  rw [scalarHom_smul, map_one, mul_one] at ha
  rw [K.det_smul, map_one, mul_one] at e
  obtain rfl : 1 = d := by simpa [ha] using congr(augmentation p T $e)
  obtain rfl : a = 1 := map_eq_one_of_pow_eq_one (.id _) (isUnit_rank F K) ha (e.trans (map_one _))
  exact ⟨by ext; simp, rfl⟩

theorem continuous_of_isNormalized {φ : G → K.module → K.module} {δ : G → ℤ_[p]}
    (h : ∀ γ, IsNormalized (φ γ) (δ γ) F r γ) (unique : ∀ γ f d, IsNormalized f d F r γ → f = φ γ)
    (v : K.module) : Continuous fun γ => φ γ v := by
  have := K.isFree
  have := IsFree.compactSpace p T
  have hmap (a) : Continuous fun γ => Iwasawa.map p (F.act γ) a := by
    simpa only [Function.comp_def] using
      (continuous_map_family p (α := F.act) F.continuous_act).comp (Continuous.prodMk_left a)
  have hvec (a : Fin K.rank → Iwasawa p T) := continuous_pi fun i => hmap (a i)
  have : CompactSpace (Matrix (Fin K.rank) (Fin K.rank) (Iwasawa p T)) := Pi.compactSpace
  let P := {z : G × Matrix (Fin K.rank) (Fin K.rank) (Iwasawa p T) × Iwasawa p T × Iwasawa p T |
    (K.param ᵥ* z.2.1 = z.2.2.1 • fun i => Iwasawa.map p (F.act z.1) (K.param i)) ∧
      (z.2.1 *ᵥ fun i => Iwasawa.map p (F.act z.1) (K.relation i)) = z.2.2.2 • K.relation}
  have : CompactSpace P := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    (isClosed_eq (continuous_const.matrix_vecMul continuous_snd.fst)
      (continuous_snd.snd.fst.smul (hvec _).fst')).and
    (isClosed_eq (continuous_snd.fst.matrix_mulVec (hvec _).fst')
      (continuous_snd.snd.snd.smul continuous_const))
  let c (z : P) : ChainMap K K (F.act z.1.1) := ⟨_, _, _, z.2.1, z.2.2⟩
  have hc (v) : Continuous fun z => (c z).hom v := by
    obtain ⟨v, rfl⟩ := K.mkQ_surjective v
    simp only [ChainMap.hom_mkQ]
    exact K.continuous_mkQ.comp <| .subtype_mk
      (continuous_subtype_val.snd.fst.matrix_mulVec ((hvec v.1).comp continuous_subtype_val.fst)) _
  let Q := {y : P × ℤ_[p] × Iwasawa p T | augmentation p T y.1.1.2.2.1 = 1 ∧ y.1.1.2.2.2 * y.2.2 = 1 ∧
    y.1.1.2.1.det = y.2.1 • (y.1.1.2.2.1 * y.1.1.2.2.2) ∧
    ∀ ν v, (c y.1).hom (r ν v) = r (MulAut.conjNormal y.1.1.1 ν) ((c y.1).hom v)}
  have : CompactSpace Q := by
    refine isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
      (isClosed_eq (continuous_augmentation.comp (by fun_prop)) continuous_const).and <|
      (isClosed_eq (by fun_prop) continuous_const).and <| (isClosed_eq (by fun_prop) (by fun_prop)).and ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun ν => isClosed_iInter fun v => isClosed_eq (hc _).fst' ?_
    have hν : Continuous fun γ : G => MulAut.conjNormal γ ν :=
      Continuous.subtype_mk (by fun_prop : Continuous fun γ : G => γ * ν * γ⁻¹) _
    exact ((Crowell.continuous_uncurry (fun ν => isSemilinear_linearMap (r ν)) (continuous_rep hr)).comp
      ((hν.comp continuous_subtype_val.fst).prodMk (hc v))).fst'
  have hπ : Continuous fun y : Q => y.1.1.1.1 := by fun_prop
  refine (hπ.isClosedMap.isQuotientMap hπ fun γ => ?_).continuous_iff.2
    (((hc v).comp continuous_subtype_val.fst).congr fun y => congrFun (unique _ _ y.1.2.1
      ⟨⟨c y.1.1, rfl, y.2.1, .of_mul_eq_one _ y.2.2.1, y.2.2.2.1.trans (Algebra.smul_def _ _)⟩,
        y.2.2.2.2⟩) v)
  obtain ⟨⟨e, he, b, t, det⟩, conj⟩ := h γ
  obtain ⟨u, hu⟩ := t.exists_right_inv
  rw [← he] at conj
  exact ⟨⟨⟨⟨⟨γ, e.middle, e.bottom, e.top⟩, e.param_vecMul, e.mulVec_relation⟩, δ γ, u⟩, b, hu,
    det.trans (Algebra.smul_def _ _).symm, conj⟩, rfl⟩

theorem exists_action (h : ∀ γ, ∃ φ : K.module ≃+ K.module,
      (∀ (a : Iwasawa p T) v, φ (a • v) = Iwasawa.map p (F.act γ) a • φ v) ∧
        ∀ ν v, φ (r ν v) = r (MulAut.conjNormal γ ν) (φ v)) :
    ∃ (A : K.Action F.act) (δ : G →* ℤ_[p]), (∀ (ν : kernel ρ) v, A.rep ν v = r ν v) ∧
      ∀ γ, HasDeterminant (F.act γ) (A.rep γ) (δ γ) := by
  have ex (γ) : ∃ f d, IsNormalized f d F r γ := by
    obtain ⟨φ, hφ, conj⟩ := h γ
    obtain ⟨a, d, hd⟩ := exists_hasDeterminant (isUnit_rank F K)
      (Function.bijective_iff_has_inverse.2 ⟨_, F.act_inv_act γ, F.act_act_inv γ⟩) ⟨map_add φ, hφ⟩
      φ.bijective
    exact ⟨_, d, hd, fun ν v => by simp only [conj, map_smul]⟩
  choose φ δ hφ using ex
  have unique {γ f d} (hf : IsNormalized f d F r γ) : φ γ = f ∧ δ γ = d := by
    obtain ⟨e, e'⟩ := (mul_inv_cancel γ ▸ (hφ γ).comp (hφ γ⁻¹)).eq_id hr
    obtain ⟨i, i'⟩ := (inv_mul_cancel γ ▸ (hφ γ⁻¹).comp hf).eq_id hr
    exact ⟨congr(φ γ ∘ $i).symm.trans congr($e ∘ f), left_inv_eq_right_inv e' i'⟩
  have one := (hφ 1).eq_id hr
  have mul (γ γ') := unique ((hφ γ).comp (hφ γ'))
  exact ⟨⟨⟨⟨fun γ => (hφ γ).1.isSemilinear.toLinearMap, DFunLike.coe_injective one.1⟩,
      fun γ γ' => DFunLike.coe_injective (mul γ γ').1⟩, fun γ => (hφ γ).1.isSemilinear.map_smul,
      continuous_of_isNormalized hr hφ fun _ _ _ hf => (unique hf).1.symm⟩,
    ⟨⟨δ, one.2⟩, fun γ γ' => (mul γ γ').2⟩, fun ν => congrFun (unique (isNormalized_rep hr ν)).1,
    fun γ => (hφ γ).1⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence
