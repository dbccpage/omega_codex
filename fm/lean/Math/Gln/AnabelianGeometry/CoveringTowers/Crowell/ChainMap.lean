import Gln.AnabelianGeometry.CoveringTowers.Algebra.CohenMacaulay
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' T'' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] [CommGroup T''] [TopologicalSpace T'']

structure ChainMap (K : Crowell p T) (K' : Crowell p T') (j : T →ₜ* T') where
  bottom : Iwasawa p T'
  middle : Matrix (Fin K'.rank) (Fin K.rank) (Iwasawa p T')
  top : Iwasawa p T'
  param_vecMul : K'.param ᵥ* middle = bottom • fun i => Iwasawa.map p j (K.param i)
  mulVec_relation : (middle *ᵥ fun i => Iwasawa.map p j (K.relation i)) = top • K'.relation

variable {K : Crowell p T} {K' : Crowell p T'} {K'' : Crowell p T''} {j : T →ₜ* T'} {j' : T' →ₜ* T''}

theorem map_dotProduct_param (j : T →ₜ* T') (v : K.cycles) :
    (fun i => Iwasawa.map p j (K.param i)) ⬝ᵥ (fun i => Iwasawa.map p j (v.1 i)) = 0 := by
  simpa [dotProduct, mul_comm] using congrArg (Iwasawa.map p j) (K.mem_cycles.1 v.2)

theorem mulVec_koszul (D : Matrix (Fin K'.rank) (Fin K.rank) (Iwasawa p T')) (i k : Fin K.rank) :
    (D *ᵥ fun m => Iwasawa.map p j ((K.koszul i k).1 m)) =
      Iwasawa.map p j (K.param k) • D.col i - Iwasawa.map p j (K.param i) • D.col k := by
  funext m
  simp [koszul, mulVec, dotProduct, Pi.single_apply, apply_ite (Iwasawa.map p j), mul_sub, mul_comm]

variable (K K') in
include K' in
theorem hasDepthGE_map_param (hj : IsOpen (Set.range j)) :
    HasDepthGE (Iwasawa p T') (Ideal.span (Set.range fun i => Iwasawa.map p j (K.param i))) 4 := by
  have := K'.isFree
  have hCM := IsCohenMacaulay.of_isRegularLocalRing (Iwasawa p T')
  rw [Set.range_comp' (Iwasawa.map p j), ← Ideal.map_span, K.span_param]
  set J := (Iwasawa.augmentationIdeal p T).map (Iwasawa.map p j)
  obtain ⟨n, hn⟩ := (IsFree.eventually_pow_mem (p := p) (hj.mem_nhds ⟨1, map_one j⟩)).exists
  have h : (4 : ℕ) + 1 ≤ (J ⊔ Ideal.span {(p : Iwasawa p T')}).height := by
    refine Height.le_height_iff.2 fun q hq hle => le_trans ?_
      (Ideal.height_mono (I := IsLocalRing.maximalIdeal _) ?_)
    · rw [K'.isBasis.height_maximalIdeal, Nat.card_fin]
      exact_mod_cast Nat.succ_le_succ K'.four_le
    rw [sup_le_iff] at hle
    rw [Iwasawa.maximalIdeal_eq_span_sup, ← K'.span_param]
    refine sup_le hle.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => hq.mem_of_pow_mem (p ^ n) ?_))
    obtain ⟨x, hx⟩ := hn (K'.basis i)
    refine (q.sub_mem_iff_left (hle.1 (Ideal.mem_map_of_mem _ (Iwasawa.of_sub_one_mem x)))).1
      (hle.2 (Ideal.Quotient.eq.1 ?_))
    simp [param, hx, sub_pow_char_pow]
  obtain ⟨y, hy, hreg⟩ := hCM.exists_isRegularFamily (n := 4) ((ENat.add_le_add_iff_right (by simp)).1
    (h.trans (hCM.height_sup_span_singleton_le J (Iwasawa.p_mem_maximalIdeal p T'))))
  exact hreg.hasDepthGE_of_mem hy (by simp)

namespace ChainMap

variable (c : ChainMap K K' j)

def onCycles (v : K.cycles) : K'.cycles := ⟨c.middle *ᵥ fun i => Iwasawa.map p j (v.1 i), by
  rw [mem_cycles, dotProduct_comm, dotProduct_mulVec, c.param_vecMul, smul_dotProduct,
    map_dotProduct_param, smul_zero]⟩

def semilinearMap : K.module →ₛₗ[(Iwasawa.map p j).toRingHom] K'.module :=
  K.boundaries.mapQ K'.boundaries
    { toFun := c.onCycles
      map_add' v w := Subtype.ext (by simp [onCycles, ← mulVec_add]; rfl)
      map_smul' a v := Subtype.ext (by simp [onCycles, ← mulVec_smul]; rfl) }
    ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_span_singleton.2 ⟨c.top, Subtype.ext c.mulVec_relation.symm⟩))

def hom : K.module →ₗ[ℤ_[p]] K'.module :=
  IsSemilinear.toLinearMap (j := j) ⟨c.semilinearMap.map_add, c.semilinearMap.map_smulₛₗ⟩

theorem hom_mkQ (v : K.cycles) : c.hom (K.mkQ v) = K'.mkQ (c.onCycles v) := rfl

theorem isSemilinear : IsSemilinear j c.hom := ⟨c.hom.map_add, c.semilinearMap.map_smulₛₗ⟩

variable (K) in
@[simps]
protected def id : ChainMap K K (.id T) := ⟨1, 1, 1, by simp [Iwasawa.map_id], by simp [Iwasawa.map_id]⟩

theorem hom_id (v : K.module) : (ChainMap.id K).hom v = v := by
  obtain ⟨v, rfl⟩ := K.mkQ_surjective v
  simp [hom_mkQ, onCycles, Iwasawa.map_id]

theorem map_middle_mulVec (j' : T' →ₜ* T'') (v : Fin K.rank → Iwasawa p T) :
    (c.middle.map (Iwasawa.map p j') *ᵥ fun i => Iwasawa.map p (j'.comp j) (v i)) =
      fun i => Iwasawa.map p j' ((c.middle *ᵥ fun k => Iwasawa.map p j (v k)) i) := by
  funext i
  simp [mulVec, dotProduct, Iwasawa.map_map]

@[simps]
def comp (c' : ChainMap K' K'' j') (c : ChainMap K K' j) : ChainMap K K'' (j'.comp j) where
  bottom := c'.bottom * Iwasawa.map p j' c.bottom
  middle := c'.middle * c.middle.map (Iwasawa.map p j')
  top := c'.top * Iwasawa.map p j' c.top
  param_vecMul := by
    rw [← vecMul_vecMul, c'.param_vecMul, smul_vecMul, mul_smul]
    refine congrArg _ (funext fun i => ?_)
    simpa [vecMul, dotProduct, Iwasawa.map_map] using congrArg (Iwasawa.map p j') (congrFun c.param_vecMul i)
  mulVec_relation := by
    rw [← mulVec_mulVec, map_middle_mulVec, c.mulVec_relation, mul_comm, mul_smul, ← c'.mulVec_relation,
      ← mulVec_smul]
    exact congrArg _ (funext fun _ => map_mul _ _ _)

theorem hom_comp (c' : ChainMap K' K'' j') (c : ChainMap K K' j) (v : K.module) :
    (c'.comp c).hom v = c'.hom (c.hom v) := by
  obtain ⟨v, rfl⟩ := K.mkQ_surjective v
  simp only [hom_mkQ, onCycles, comp_middle, ← mulVec_mulVec, map_middle_mulVec]

@[simps]
def smul (a : Iwasawa p T') : ChainMap K K' j :=
  ⟨a * c.bottom, a • c.middle, a * c.top, by rw [vecMul_smul, c.param_vecMul, mul_smul],
    by rw [smul_mulVec, c.mulVec_relation, mul_smul]⟩

theorem hom_smul (a : Iwasawa p T') (v : K.module) : (c.smul a).hom v = a • c.hom v := by
  obtain ⟨v, rfl⟩ := K.mkQ_surjective v
  rw [hom_mkQ, hom_mkQ, ← map_smul]
  exact congrArg _ (Subtype.ext (smul_mulVec a c.middle _))

def Homotopic (c c' : ChainMap K K' j) : Prop :=
  ∃ (u : Fin K'.rank → Iwasawa p T') (w : Fin K.rank → Iwasawa p T'),
    c'.bottom = c.bottom + u ⬝ᵥ K'.param ∧
    c'.middle = c.middle + vecMulVec u (fun i => Iwasawa.map p j (K.param i)) + vecMulVec K'.relation w ∧
    c'.top = c.top + w ⬝ᵥ fun i => Iwasawa.map p j (K.relation i)

theorem homotopic_of_hom_eq (hj : IsOpen (Set.range j)) {c c' : ChainMap K K' j}
    (h : ∀ v, c.hom v = c'.hom v) : c.Homotopic c' := by
  have := K'.isFree
  have hd := hasDepthGE_map_param K K' hj
  have hz := smul_left_injective (Iwasawa p T') K'.relation_ne_zero
  choose a ha using fun i k => (K'.mkQ_eq_mkQ_iff (c'.onCycles (K.koszul i k))
    (c.onCycles (K.koszul i k))).1 (h (K.mkQ (K.koszul i k))).symm
  simp only [onCycles, mulVec_koszul] at ha
  obtain ⟨b, hb⟩ := Koszul.cochain_two (hd.of_le (by norm_num)) (a := a) fun i k m => hz (by
    simp only [smul_eq_mul]
    linear_combination (norm := module) Iwasawa.map p j (K.param k) • ha i m -
      Iwasawa.map p j (K.param i) • ha k m - Iwasawa.map p j (K.param m) • ha i k)
  simp only [hb, smul_eq_mul] at ha
  obtain ⟨u, hu⟩ := Koszul.cochain_one ((hd.of_le (by norm_num)).of_flat (Fin K'.rank → Iwasawa p T'))
    (a := fun i => c'.middle.col i - c.middle.col i + b i • K'.relation) fun i k => by
      linear_combination (norm := module) ha k i
  have hm : c'.middle =
      c.middle + vecMulVec u (fun i => Iwasawa.map p j (K.param i)) + vecMulVec K'.relation (-b) :=
    Matrix.ext fun m i => by
      have : c'.middle m i - c.middle m i + b i * K'.relation m = _ * u m := congrFun (hu i) m
      simp only [Matrix.add_apply, vecMulVec_apply, Pi.neg_apply]
      linear_combination this
  refine ⟨u, -b, sub_eq_zero.1 (Koszul.cochain_zero (hd.of_le (by norm_num)) fun i => ?_), hm, hz ?_⟩
  · have := congrFun c'.param_vecMul i
    simp only [hm, vecMul_add, c.param_vecMul, vecMul_vecMulVec, dotProduct_comm K'.param,
      K'.relation_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination -this
  · simp only [← c'.mulVec_relation, hm, add_mulVec, c.mulVec_relation, vecMulVec_mulVec, op_smul_eq_smul,
      map_dotProduct_param j ⟨_, K.sum_relation⟩, zero_smul, add_zero, add_smul]

end ChainMap

theorem isOpen_range_of_surjective (h : Function.Surjective j) : IsOpen (Set.range j) :=
  h.range_eq ▸ isOpen_univ

theorem IsSemilinear.exists_matrix_koszul {f : K.module → K'.module} (hf : IsSemilinear j f)
    (hj : IsOpen (Set.range j)) : ∃ D : Matrix (Fin K'.rank) (Fin K.rank) (Iwasawa p T'), ∀ i k,
      ∃ w : K'.cycles, w.1 = Iwasawa.map p j (K.param k) • D.col i - Iwasawa.map p j (K.param i) • D.col k ∧
        K'.mkQ w = f (K.mkQ (K.koszul i k)) := by
  have := K'.isFree
  have hd := hasDepthGE_map_param K K' hj
  obtain ⟨y, hy⟩ : ∃ y : Fin K.rank → Iwasawa p T', ∀ i, Iwasawa.map p j (K.param i) = y i := ⟨_, fun _ => rfl⟩
  simp only [hy] at hd ⊢
  choose g hg using fun i k => K'.mkQ_surjective (f (K.mkQ (K.koszul i k)))
  have (i k m : Fin K.rank) :
      ∃ a : Iwasawa p T', y i • (g k m).1 - y k • (g i m).1 + y m • (g i k).1 = a • K'.relation := by
    refine (K'.mkQ_eq_zero_iff (y i • g k m - y k • g i m + y m • g i k)).1 ?_
    have := congrArg (fun v => hf.toLinearMap (K.mkQ v)) (K.koszul_cocycle i k m)
    simp only [_root_.map_add, map_sub, _root_.map_zero, K.mkQ.map_smul] at this
    simpa [hg, hf.map_smul, hy] using this
  choose a ha using this
  obtain ⟨b, hb⟩ := Koszul.cochain_three hd (a := a) fun i k m n =>
    smul_left_injective _ K'.relation_ne_zero (by
      simp only [smul_eq_mul]
      linear_combination (norm := module) y k • ha i m n - y i • ha k m n - y m • ha i k n + y n • ha i k m)
  simp only [hb, smul_eq_mul] at ha
  obtain ⟨D, hD⟩ := Koszul.cochain_two ((hd.of_le (by norm_num)).of_flat (Fin K'.rank → Iwasawa p T'))
    (a := fun i k => b i k • K'.relation - (g i k).1) fun i k m => by
      linear_combination (norm := module) -ha i k m
  refine ⟨(of D)ᵀ, fun i k => ⟨g i k + -b i k • ⟨_, K'.sum_relation⟩, ?_, ?_⟩⟩
  · show (g i k).1 + -b i k • K'.relation = y k • D i - y i • D k
    linear_combination (norm := module) -hD i k
  · exact ((K'.mkQ_eq_mkQ_iff _ _).2 ⟨-b i k, rfl⟩).trans (hg i k)

theorem IsSemilinear.exists_matrix_cycles {f : K.module → K'.module} (hf : IsSemilinear j f)
    (hj : IsOpen (Set.range j)) : ∃ D : Matrix (Fin K'.rank) (Fin K.rank) (Iwasawa p T'), ∀ v : K.cycles,
      ∃ w : K'.cycles, w.1 = (D *ᵥ fun i => Iwasawa.map p j (v.1 i)) ∧ K'.mkQ w = f (K.mkQ v) := by
  refine (hf.exists_matrix_koszul hj).imp fun D hD v => ?_
  induction Submodule.eq_top_iff'.1 K.span_koszul v using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨i, k⟩, rfl⟩ := h; simpa only [Function.uncurry, mulVec_koszul] using hD i k
  | zero => exact ⟨0, by simp [← Pi.zero_def], by simp [hf.map_zero]⟩
  | add v v' _ _ h h' =>
    obtain ⟨⟨w, h₁, h₂⟩, w', h₃, h₄⟩ := h, h'
    exact ⟨w + w', by simp [h₁, h₃, ← mulVec_add]; rfl, by simp [hf.map_add, h₂, h₄]⟩
  | smul a v _ h =>
    obtain ⟨w, h₁, h₂⟩ := h
    exact ⟨Iwasawa.map p j a • w, by simp [h₁, ← mulVec_smul]; rfl, by simp [hf.map_smul, h₂]⟩

theorem IsSemilinear.exists_chainMap {f : K.module → K'.module} (hf : IsSemilinear j f)
    (hj : IsOpen (Set.range j)) : ∃ c : ChainMap K K' j, ⇑c.hom = f := by
  choose D w hw hfw using hf.exists_matrix_cycles hj
  obtain ⟨b, hb⟩ := Koszul.cochain_one ((hasDepthGE_map_param K K' hj).of_le (by norm_num))
    (a := fun i => K'.param ⬝ᵥ D.col i) fun i k => by
      have := K'.mem_cycles.1 (w (K.koszul k i)).2
      rwa [hw, mulVec_koszul, dotProduct_comm, dotProduct_sub, sub_eq_zero, dotProduct_smul,
        dotProduct_smul] at this
  obtain ⟨z, hz⟩ : ∃ z : K.cycles, z.1 = K.relation := ⟨⟨_, K.sum_relation⟩, rfl⟩
  obtain ⟨t, ht⟩ := (K'.mkQ_eq_zero_iff (w z)).1 (by
    rw [hfw, (K.mkQ_eq_zero_iff z).2 ⟨1, by rw [hz, one_smul]⟩, hf.map_zero])
  rw [hw, hz] at ht
  refine ⟨⟨b, D, t, funext fun i => (hb i).trans (mul_comm (Iwasawa.map p j (K.param i)) b), ht⟩,
    funext (K.mkQ_surjective.forall.2 fun v => ?_)⟩
  rw [ChainMap.hom_mkQ, ← hfw]
  exact congrArg _ (Subtype.ext (hw v).symm)

end MainClauses.AnabelianReciprocity.Tower.Crowell
