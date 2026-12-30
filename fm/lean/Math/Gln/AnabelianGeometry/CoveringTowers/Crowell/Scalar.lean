import Gln.AnabelianGeometry.CoveringTowers.Crowell.ChainMap
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transport
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cotangent

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' T'' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] [CommGroup T''] [TopologicalSpace T'']
  (K : Crowell p T) (K' : Crowell p T') (K'' : Crowell p T'')

def coord : T ≃ₜ* Multiplicative (Fin K.rank → ℤ_[p]) := K.isBasis.choose

def toMatrix (j : T →ₜ* T') : Matrix (Fin K'.rank) (Fin K.rank) ℤ_[p] :=
  .of fun i k => (K'.coord (j (K.basis k))).toAdd i

theorem toMatrix_mulVec (j : T →ₜ* T') (x : T) :
    K.toMatrix K' j *ᵥ (K.coord x).toAdd = (K'.coord (j x)).toAdd := by
  ext i
  exact (dotProduct_comm _ _).trans (K.isBasis.toAdd_map_eq_sum ((K'.isBasis.coord i).comp j) x).symm

theorem toMatrix_id : K.toMatrix K (.id T) = 1 := by
  ext i k
  exact K.isBasis.coord_basis i k

theorem toMatrix_comp (j' : T' →ₜ* T'') (j : T →ₜ* T') :
    K.toMatrix K'' (j'.comp j) = K'.toMatrix K'' j' * K.toMatrix K' j := by
  ext i k
  exact (congrFun (K'.toMatrix_mulVec K'' j' (j (K.basis k))) i).symm

theorem map_augmentation_eq_of_mulVec_eq {ι : Type*} {A B : Matrix ι (Fin K.rank) (Iwasawa p T)}
    (h : A *ᵥ K.param = B *ᵥ K.param) :
    A.map (Iwasawa.augmentation p T) = B.map (Iwasawa.augmentation p T) :=
  Matrix.ext fun i => K.augmentation_eq_of_dotProduct_eq (congrFun h i)

theorem exists_dotProduct_eq_of_sub_one (x : T) : ∃ v : Fin K.rank → Iwasawa p T,
    v ⬝ᵥ K.param = Iwasawa.of p x - 1 ∧ ∀ i, Iwasawa.augmentation p T (v i) = (K.coord x).toAdd i := by
  have := K.isFree
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.1 (K.span_param ▸ Iwasawa.of_sub_one_mem x)
  refine ⟨v, hv, fun i => Eq.trans ?_ (K.isBasis.moduleBasis_repr x i)⟩
  have h : ∑ k, Iwasawa.augmentation p T (v k) • K.isBasis.moduleBasis k = PadicModule.of p x := by
    simpa [Iwasawa.cotangent_mul, param] using congrArg (Iwasawa.cotangent p T) hv
  rw [← h, Module.Basis.repr_sum_self]

theorem exists_mulVec_param (j : T →ₜ* T') : ∃ B : Matrix (Fin K.rank) (Fin K'.rank) (Iwasawa p T'),
    B *ᵥ K'.param = (fun i => Iwasawa.map p j (K.param i)) ∧
      B.map (Iwasawa.augmentation p T') = (K.toMatrix K' j)ᵀ := by
  choose v hv hv' using fun i => K'.exists_dotProduct_eq_of_sub_one (j (K.basis i))
  exact ⟨.of v, funext fun i => (hv i).trans (by simp [param]), Matrix.ext hv'⟩

theorem toMatrix_mul_toMatrix_symm (e : T ≃ₜ* T') : K.toMatrix K' e * K'.toMatrix K e.symm = 1 := by
  rw [← toMatrix_comp, ← K'.toMatrix_id]
  exact congrArg _ (ContinuousMonoidHom.ext e.apply_symm_apply)

def form : Matrix (Fin K.rank) (Fin K.rank) ℤ_[p] :=
  K.exists_alternating.choose.map (Iwasawa.augmentation p T)

theorem map_augmentation_eq_form {A : Matrix (Fin K.rank) (Fin K.rank) (Iwasawa p T)}
    (h : A *ᵥ K.param = K.relation) : A.map (Iwasawa.augmentation p T) = K.form :=
  K.map_augmentation_eq_of_mulVec_eq (h.trans K.exists_alternating.choose_spec.2.2.2.symm)

theorem isUnit_det_form : IsUnit K.form.det := by
  have h := K.exists_alternating.choose_spec.2.2.1.map (Iwasawa.augmentation p T)
  rwa [AlgHom.map_det] at h

include K K' K'' in
theorem isOpen_range_comp {j' : T' →ₜ* T''} {j : T →ₜ* T'} (hj' : IsOpen (Set.range j'))
    (hj : IsOpen (Set.range j)) : IsOpen (Set.range (j'.comp j)) := by
  obtain ⟨_, _, _⟩ := K'.isFree.profinite
  obtain ⟨_, _, _⟩ := K''.isFree.profinite
  have := K.isFree.compactSpace
  have := Subgroup.quotient_finite_of_isOpen j'.toMonoidHom.range hj'
  have := Subgroup.quotient_finite_of_isOpen (j.toMonoidHom.range ⊔ j'.toMonoidHom.ker)
    (Subgroup.isOpen_mono le_sup_left hj)
  have : (j'.toMonoidHom.comp j.toMonoidHom).range.FiniteIndex := ⟨by
    rw [MonoidHom.range_comp, Subgroup.index_map]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex (j'.toMonoidHom.comp j.toMonoidHom).range
    (isCompact_range (j'.comp j).continuous).isClosed

variable {K K' K''} {j : T →ₜ* T'} {j' : T' →ₜ* T''}

theorem isOpen_range_id : IsOpen (Set.range (ContinuousMonoidHom.id T)) :=
  isOpen_range_of_surjective Function.surjective_id

open Classical in
def scalar (j : T →ₜ* T') (f : K.module → K'.module) : ℤ_[p] :=
  if h : ∃ c : ChainMap K K' j, ⇑c.hom = f then Iwasawa.augmentation p T' h.choose.bottom else 0

namespace ChainMap

variable (c : ChainMap K K' j)

theorem scalar_hom (hj : IsOpen (Set.range j)) : scalar j c.hom = Iwasawa.augmentation p T' c.bottom := by
  have h : ∃ c' : ChainMap K K' j, ⇑c'.hom = c.hom := ⟨c, rfl⟩
  obtain ⟨u, -, hu, -⟩ := homotopic_of_hom_eq hj (congrFun h.choose_spec.symm)
  rw [scalar, dite_eq_left h, hu]
  simp [dotProduct, param]

theorem scalar_eq (hj : IsOpen (Set.range j)) {f : K.module → K'.module} (h : ∀ v, c.hom v = f v) :
    scalar j f = Iwasawa.augmentation p T' c.bottom :=
  funext h ▸ c.scalar_hom hj

theorem map_augmentation_middle :
    c.middle.map (Iwasawa.augmentation p T') = Iwasawa.augmentation p T' c.bottom • K.toMatrix K' j := by
  obtain ⟨B, hB, hB'⟩ := K.exists_mulVec_param K' j
  have h := K'.map_augmentation_eq_of_mulVec_eq (A := c.middleᵀ) (B := c.bottom • B)
    (by rw [mulVec_transpose, c.param_vecMul, smul_mulVec, hB])
  ext i k
  have hB' : Iwasawa.augmentation p T' (B k i) = K.toMatrix K' j i k := congrFun₂ hB' k i
  simpa [hB'] using congrFun₂ h k i

theorem augmentation_top_smul : Iwasawa.augmentation p T' c.top • K'.form =
    Iwasawa.augmentation p T' c.bottom • (K.toMatrix K' j * K.form * (K.toMatrix K' j)ᵀ) := by
  obtain ⟨B, hB, hB'⟩ := K.exists_mulVec_param K' j
  obtain ⟨A, -, -, -, hA⟩ := K.exists_alternating
  obtain ⟨A', -, -, -, hA'⟩ := K'.exists_alternating
  have h := K'.map_augmentation_eq_of_mulVec_eq (A := c.top • A')
      (B := c.middle * A.map (Iwasawa.map p j) * B) <| by
    rw [smul_mulVec, hA', ← c.mulVec_relation, ← mulVec_mulVec, ← mulVec_mulVec, hB, ← hA]
    exact congrArg _ (funext ((Iwasawa.map p j).toRingHom.map_mulVec A K.param))
  have hform : (A.map (Iwasawa.map p j)).map (Iwasawa.augmentation p T') = K.form :=
    (Matrix.ext fun _ _ => Iwasawa.augmentation_map j _).trans (K.map_augmentation_eq_form hA)
  rwa [Matrix.map_smul' _ _ _ (map_mul _), K'.map_augmentation_eq_form hA', Matrix.map_mul,
    Matrix.map_mul, hB', hform, map_augmentation_middle, Matrix.smul_mul, Matrix.smul_mul] at h

theorem isUnit_top (hj : Function.Bijective j) (h : IsUnit c.bottom) : IsUnit c.top := by
  have := K'.isFree
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  have h₁ : K'.toMatrix K e.symm * K.toMatrix K' e = 1 := K'.toMatrix_mul_toMatrix_symm K e.symm
  have h₂ := congrArg (fun A => (K'.toMatrix K e.symm * A * (K'.toMatrix K e.symm)ᵀ).det)
    c.augmentation_top_smul
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.det_smul, ← Matrix.mul_assoc, h₁,
    Matrix.one_mul] at h₂
  rw [Matrix.mul_assoc K.form, ← transpose_mul, h₁, transpose_one, mul_one, Fintype.card_fin] at h₂
  have h₃ := ((h.map (Iwasawa.augmentation p T')).pow K.rank).mul K.isUnit_det_form
  rw [← h₂, IsUnit.mul_iff, isUnit_pow_iff (by have := K.four_le; omega)] at h₃
  exact h₃.1.of_map

theorem exists_inverse_middle (hj : Function.Bijective j) (h : IsUnit c.bottom) :
    ∃ B : Matrix (Fin K.rank) (Fin K'.rank) (Iwasawa p T'), c.middle * B = 1 ∧ B * c.middle = 1 := by
  have := K'.isFree
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  obtain ⟨N, hN⟩ : ∃ N : Matrix _ _ (Iwasawa p T'),
      N.map (Iwasawa.augmentation p T') = K'.toMatrix K e.symm :=
    ⟨(K'.toMatrix K e.symm).map (algebraMap _ _), by ext; simp⟩
  have hu : IsUnit (c.middle * N).det := .of_map (Iwasawa.augmentation p T') _ <| by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, hN, map_augmentation_middle,
      Matrix.smul_mul, toMatrix_mul_toMatrix_symm, Matrix.det_smul, det_one, mul_one]
    exact (h.map _).pow _
  have h₁ : c.middle * (N * (c.middle * N)⁻¹) = 1 := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu]
  exact ⟨_, h₁, (mul_eq_one_comm_of_equiv
    (finCongr (by simpa using K'.rank_eq_card (K.isBasis.map e)))).1 h₁⟩

theorem bijective_hom (hj : Function.Bijective j) (h : IsUnit c.bottom) : Function.Bijective c.hom := by
  obtain ⟨B, hB, hB'⟩ := c.exists_inverse_middle hj h
  have htop := c.isUnit_top hj h
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  have hφ : Function.Bijective (Iwasawa.map p (e : T →ₜ* T')) := (Iwasawa.mapEquiv p e).bijective
  refine ⟨(injective_iff_map_eq_zero _).2 (K.mkQ_surjective.forall.2 fun v hv => ?_),
    K'.mkQ_surjective.forall.2 fun w => ?_⟩
  · rw [hom_mkQ, mkQ_eq_zero_iff] at hv
    obtain ⟨a, ha⟩ := hv
    obtain ⟨a, rfl⟩ : c.top ∣ a := htop.dvd
    obtain ⟨a, rfl⟩ := hφ.2 a
    rw [mul_comm, mul_smul, ← c.mulVec_relation, ← mulVec_smul] at ha
    have ha := congrArg (B *ᵥ ·) ha
    simp only [onCycles, mulVec_mulVec, hB', one_mulVec] at ha
    exact (K.mkQ_eq_zero_iff v).2 ⟨a, funext fun i => hφ.1 ((congrFun ha i).trans (map_mul _ _ _).symm)⟩
  · choose v hv using fun i => hφ.2 ((B *ᵥ w.1) i)
    have hw : (c.middle *ᵥ fun i => Iwasawa.map p (e : T →ₜ* T') (v i)) = w.1 := by
      rw [funext hv, mulVec_mulVec, hB, one_mulVec]
    have h₀ := K'.mem_cycles.1 w.2
    rw [← hw, dotProduct_comm, dotProduct_mulVec, c.param_vecMul, smul_dotProduct, h.smul_eq_zero,
      dotProduct_comm] at h₀
    refine ⟨K.mkQ ⟨v, K.mem_cycles.2 (hφ.1 ?_)⟩, (c.hom_mkQ _).trans (congrArg _ (Subtype.ext hw))⟩
    simpa only [dotProduct, map_sum, map_mul, map_zero] using h₀

theorem isUnit_of_bijective (hj : Function.Bijective j) (hc : Function.Bijective c.hom) :
    IsUnit c.bottom ∧ IsUnit c.top ∧ ∃ B : Matrix (Fin K.rank) (Fin K'.rank) (Iwasawa p T'),
      c.middle * B = 1 ∧ B * c.middle = 1 := by
  suffices h : IsUnit c.bottom from ⟨h, c.isUnit_top hj h, c.exists_inverse_middle hj h⟩
  have := K'.isFree
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  obtain ⟨c', hc'⟩ := (IsSemilinear.symm (f := .ofBijective c.hom hc) c.isSemilinear).exists_chainMap
    (isOpen_range_of_surjective e.symm.surjective)
  have h := (c.comp c').scalar_eq (f := fun v => v)
      (isOpen_range_of_surjective (e.surjective.comp e.symm.surjective)) fun v => by
    rw [hom_comp, hc']
    exact (LinearEquiv.ofBijective c.hom hc).apply_symm_apply v
  rw [comp_bottom, map_mul, show (e : T →ₜ* T').comp e.symm = .id T' from
    ContinuousMonoidHom.ext e.apply_symm_apply, (ChainMap.id K').scalar_eq isOpen_range_id hom_id,
    id_bottom, map_one] at h
  exact (IsUnit.of_mul_eq_one _ h.symm).of_map

end ChainMap

theorem scalar_id : scalar (.id T) (fun v : K.module => v) = 1 :=
  ((ChainMap.id K).scalar_eq isOpen_range_id ChainMap.hom_id).trans (map_one _)

namespace IsSemilinear

variable {f : K.module → K'.module} {g : K'.module → K''.module}

theorem scalar_comp (hg : IsSemilinear j' g) (hf : IsSemilinear j f) (hj' : IsOpen (Set.range j'))
    (hj : IsOpen (Set.range j)) : scalar (j'.comp j) (g ∘ f) = scalar j' g * scalar j f := by
  obtain ⟨c, rfl⟩ := hf.exists_chainMap hj
  obtain ⟨c', rfl⟩ := hg.exists_chainMap hj'
  rw [(c'.comp c).scalar_eq (f := c'.hom ∘ c.hom) (isOpen_range_comp K K' K'' hj' hj) (c'.hom_comp c),
    c.scalar_hom hj, c'.scalar_hom hj', ChainMap.comp_bottom, map_mul, Iwasawa.augmentation_map]

theorem scalar_smul (hf : IsSemilinear j f) (hj : IsOpen (Set.range j)) (a : Iwasawa p T') :
    scalar j (fun v => a • f v) = Iwasawa.augmentation p T' a * scalar j f := by
  obtain ⟨c, rfl⟩ := hf.exists_chainMap hj
  rw [(c.smul a).scalar_eq hj (c.hom_smul a), c.scalar_hom hj, ChainMap.smul_bottom, map_mul]

theorem scalar_add {f' : K.module → K'.module} (hf : IsSemilinear j f) (hf' : IsSemilinear j f')
    (hj : IsOpen (Set.range j)) : scalar j (fun v => f v + f' v) = scalar j f + scalar j f' := by
  obtain ⟨c, rfl⟩ := hf.exists_chainMap hj
  obtain ⟨c', rfl⟩ := hf'.exists_chainMap hj
  rw [c.scalar_hom hj, c'.scalar_hom hj, ← _root_.map_add]
  refine ChainMap.scalar_eq ⟨c.bottom + c'.bottom, c.middle + c'.middle, c.top + c'.top,
    by rw [vecMul_add, c.param_vecMul, c'.param_vecMul, add_smul],
    by rw [add_mulVec, c.mulVec_relation, c'.mulVec_relation, add_smul]⟩ hj
    (K.mkQ_surjective.forall.2 fun v => ?_)
  simp only [ChainMap.hom_mkQ, ← _root_.map_add]
  exact congrArg _ (Subtype.ext (add_mulVec c.middle c'.middle _))

theorem isUnit_scalar_iff (hf : IsSemilinear j f) (hj : Function.Bijective j) :
    IsUnit (scalar j f) ↔ Function.Bijective f := by
  have := K'.isFree
  obtain ⟨c, rfl⟩ := hf.exists_chainMap (isOpen_range_of_surjective hj.2)
  rw [c.scalar_hom (isOpen_range_of_surjective hj.2), isUnit_map_iff]
  exact ⟨c.bijective_hom hj, fun h => (c.isUnit_of_bijective hj h).1⟩

theorem exists_similitude (hf : IsSemilinear j f) (hj : Function.Bijective j) (hb : Function.Bijective f) :
    ∃ m : ℤ_[p]ˣ, K.toMatrix K' j * K.form * (K.toMatrix K' j)ᵀ = (m : ℤ_[p]) • K'.form := by
  obtain ⟨c, rfl⟩ := hf.exists_chainMap (isOpen_range_of_surjective hj.2)
  obtain ⟨h₀, h₂, -⟩ := c.isUnit_of_bijective hj hb
  obtain ⟨u, hu⟩ := h₀.map (Iwasawa.augmentation p T')
  obtain ⟨w, hw⟩ := h₂.map (Iwasawa.augmentation p T')
  exact ⟨u⁻¹ * w, by
    rw [Units.val_mul, mul_smul, hw, c.augmentation_top_smul, ← hu, smul_smul, u.inv_mul, one_smul]⟩

end IsSemilinear

variable (K) in
def scalarHom : Module.End (Iwasawa p T) K.module →+* ℤ_[p] where
  toFun f := scalar (.id T) f
  map_one' := scalar_id
  map_mul' f g :=
    (isSemilinear_linearMap f).scalar_comp (isSemilinear_linearMap g) isOpen_range_id isOpen_range_id
  map_zero' := (((ChainMap.id K).smul 0).scalar_eq isOpen_range_id
    (by simp [ChainMap.hom_smul])).trans (by simp)
  map_add' f g := (isSemilinear_linearMap f).scalar_add (isSemilinear_linearMap g) isOpen_range_id

theorem scalarHom_smul (a : Iwasawa p T) (f : Module.End (Iwasawa p T) K.module) :
    K.scalarHom (a • f) = Iwasawa.augmentation p T a * K.scalarHom f :=
  (isSemilinear_linearMap f).scalar_smul isOpen_range_id a

theorem continuous_scalar {X : Type*} [TopologicalSpace X] {j : X → T →ₜ* T'} {f : X → K.module → K'.module}
    (hf : ∀ x, IsSemilinear (j x) (f x)) (hj : ∀ x, IsOpen (Set.range (j x)))
    (hmap : ∀ a, Continuous fun x => Iwasawa.map p (j x) a) (h : ∀ v, Continuous fun x => f x v) :
    Continuous fun x => scalar (j x) (f x) := by
  have := K'.isFree
  obtain ⟨_, _, _⟩ := K'.isFree.profinite
  let C : Set ((X × ℤ_[p]) × (Iwasawa p T' × Iwasawa p T') ×
      (Fin K'.rank → Fin K.rank → Iwasawa p T') × (K.cycles → K'.cycles)) :=
    {y | K'.param ᵥ* .of y.2.2.1 = (y.2.1.1 • fun i => Iwasawa.map p (j y.1.1) (K.param i)) ∧
      (.of y.2.2.1 *ᵥ fun i => Iwasawa.map p (j y.1.1) (K.relation i)) = y.2.1.2 • K'.relation ∧
      (fun v : K.cycles => .of y.2.2.1 *ᵥ fun i => Iwasawa.map p (j y.1.1) (v.1 i)) =
        (fun v => (y.2.2.2 v).1) ∧
      (fun v => K'.mkQ (y.2.2.2 v)) = (fun v => f y.1.1 (K.mkQ v)) ∧
      Iwasawa.augmentation p T' y.2.1.1 = y.1.2}
  have hC : IsClosed C := by
    have hj (v : Fin K.rank → Iwasawa p T) := continuous_pi fun i => hmap (v i)
    refine .and (isClosed_eq ?_ ?_) (.and (isClosed_eq ?_ ?_) (.and (isClosed_eq ?_ ?_)
      (.and (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_))))
    exacts [continuous_const.matrix_vecMul continuous_snd.snd.fst,
      continuous_snd.fst.fst.smul (hj _).fst'.fst',
      .matrix_mulVec continuous_snd.snd.fst (hj _).fst'.fst', by fun_prop,
      continuous_pi fun _ => .matrix_mulVec continuous_snd.snd.fst (hj _).fst'.fst', by fun_prop,
      continuous_pi fun _ => K'.continuous_mkQ.comp (by fun_prop), continuous_pi fun _ => (h _).fst'.fst',
      Iwasawa.continuous_augmentation.comp (by fun_prop), by fun_prop]
  suffices e : Function.graph (fun x => scalar (j x) (f x)) = Prod.fst '' C from
    continuous_of_isClosed_graph (e ▸ isClosedMap_fst_of_compactSpace C hC)
  refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (hf y.1).exists_chainMap (hj _)
    exact ⟨(y, (c.bottom, c.top), c.middle, c.onCycles), ⟨c.param_vecMul, c.mulVec_relation, rfl,
      funext fun v => (c.hom_mkQ v).symm.trans (congrFun hc _),
      (c.scalar_eq (hj _) (congrFun hc)).symm.trans hy⟩, rfl⟩
  · rintro ⟨y, ⟨h₁, h₂, h₃, h₄, h₅⟩, rfl⟩
    refine (ChainMap.scalar_eq ⟨_, _, _, h₁, h₂⟩ (hj _) (K.mkQ_surjective.forall.2 fun v => ?_)).trans h₅
    rw [ChainMap.hom_mkQ, ← congrFun h₄ v]
    exact congrArg _ (Subtype.ext (congrFun h₃ v))

theorem Action.isOpen_range {H : Type} [Group H] [TopologicalSpace H] {α : H → T →ₜ* T} (A : K.Action α)
    (h : H) : IsOpen (Set.range (α h)) :=
  isOpen_range_of_surjective (A.base_bijective h).2

def Action.scalar {H : Type} [Group H] [TopologicalSpace H] {α : H → T →ₜ* T} (A : K.Action α) :
    H →ₜ* ℤ_[p] where
  toFun h := Crowell.scalar (α h) (A.rep h)
  map_one' := by
    rw [A.base_one, map_one]
    exact scalar_id
  map_mul' h h' := by
    rw [A.base_mul, map_mul]
    exact (A.isSemilinear h).scalar_comp (A.isSemilinear h') (A.isOpen_range h) (A.isOpen_range h')
  continuous_toFun := continuous_scalar A.isSemilinear A.isOpen_range A.continuous_map A.continuous

end MainClauses.AnabelianReciprocity.Tower.Crowell
