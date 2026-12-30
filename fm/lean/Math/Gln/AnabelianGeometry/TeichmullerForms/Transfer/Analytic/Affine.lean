import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Etale
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Levi
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Volume
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {W : IntermediateField Qbar F} {f g : F} {e e' S : Set F}

variable (C) in
structure AffineModel where
  ring : Subalgebra Qbar F
  fg : ring.FG
  x_mem : ∀ i, C.x i ∈ ring
  D_mem : ∀ i, ∀ f ∈ ring, C.D i f ∈ ring

namespace AffineModel
variable (R : AffineModel C)

structure IsModelOf (W : IntermediateField Qbar F) : Prop where
  mem : ∀ f ∈ R.ring, f ∈ W
  exists_denominator : ∀ f ∈ W, ∃ b ∈ R.ring, b ≠ 0 ∧ b * f ∈ R.ring

def Inverts (S : Set F) : Prop := ∀ f ∈ S, f ∈ R.ring ∧ f⁻¹ ∈ R.ring

variable (ι) in
def homs : Set (F → ℂ) := {v | (∀ f ∉ R.ring, v f = 0) ∧ (∀ c, v (algebraMap Qbar F c) = ι c) ∧
  ∀ f ∈ R.ring, ∀ g ∈ R.ring, v (f + g) = v f + v g ∧ v (f * g) = v f * v g}

@[reducible] def algebra : Algebra (MvPolynomial (Fin d) Qbar) R.ring :=
  (MvPolynomial.aeval (R := Qbar) fun i => (⟨C.x i, R.x_mem i⟩ : R.ring)).toRingHom.toAlgebra

attribute [local instance] algebra

theorem etale : Algebra.Etale (MvPolynomial (Fin d) Qbar) R.ring := C.etale R.fg R.x_mem R.D_mem

theorem coe_algebraMap (Q : MvPolynomial (Fin d) Qbar) : (algebraMap _ R.ring Q : F) = MvPolynomial.aeval C.x Q :=
  MvPolynomial.comp_aeval_apply _ R.ring.val Q

theorem adjoin_le : Algebra.adjoin Qbar (range C.x) ≤ R.ring := Algebra.adjoin_le (range_subset_iff.2 R.x_mem)

theorem isAlgebraic : Algebra.IsAlgebraic (MvPolynomial (Fin d) Qbar) R.ring :=
  have := C.isTranscendenceBasis.isAlgebraic
  .of_ringHom_of_comp_eq C.isTranscendenceBasis.1.aevalEquiv R.ring.val (AlgEquiv.surjective _)
    Subtype.val_injective (RingHom.ext fun Q => (R.coe_algebraMap Q).symm)

theorem div_mem_of_isIntegral (hf : f ∈ R.ring) (hg : g ∈ R.ring) (h : IsIntegral R.ring (f / g)) :
    f / g ∈ R.ring := by
  have := R.etale
  have := R.isAlgebraic
  have : FaithfulSMul (MvPolynomial (Fin d) Qbar) R.ring := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun _ _ h => C.isTranscendenceBasis.1 (by rw [← R.coe_algebraMap, h, R.coe_algebraMap])
  have := Etale.isIntegrallyClosed (MvPolynomial (Fin d) Qbar) R.ring
  let j : FractionRing R.ring →ₐ[R.ring] F := IsFractionRing.liftAlgHom (g := Algebra.ofId R.ring F) Subtype.val_injective
  have he : f / g = j (algebraMap R.ring _ ⟨f, hf⟩ / algebraMap R.ring _ ⟨g, hg⟩) := by
    rw [map_div₀, j.commutes, j.commutes]; rfl
  rw [he] at h ⊢
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff j j.injective).1 h)
  rw [← hy, j.commutes]
  exact y.2

variable {R}

def toHom (v : R.homs ι) : R.ring →+* ℂ where
  toFun f := v.1 f
  map_one' := by simpa using v.2.2.1 1
  map_zero' := by simpa using v.2.2.1 0
  map_add' f g := (v.2.2.2 _ f.2 _ g.2).1
  map_mul' f g := (v.2.2.2 _ f.2 _ g.2).2

theorem toHom_injective : Function.Injective (toHom (R := R) (ι := ι)) := fun v w h => by
  ext f
  by_cases hf : f ∈ R.ring
  · exact congr($h ⟨f, hf⟩)
  · rw [v.2.1 f hf, w.2.1 f hf]

theorem exists_toHom_eq (φ : R.ring →+* ℂ) (hφ : ∀ c, φ (algebraMap Qbar _ c) = ι c) :
    ∃ v : R.homs ι, toHom v = φ := by
  have h := Subtype.val_injective.extend_apply φ 0
  refine ⟨⟨Function.extend Subtype.val φ 0, fun f hf => Function.extend_apply' _ _ _ (by simpa),
    fun c => (h (algebraMap Qbar R.ring c)).trans (hφ c), fun f hf g hg => ?_⟩, RingHom.ext h⟩
  rw [h ⟨f, hf⟩, h ⟨g, hg⟩, ← map_add, ← map_mul]
  exact ⟨h (⟨f, hf⟩ + ⟨g, hg⟩), h (⟨f, hf⟩ * ⟨g, hg⟩)⟩

theorem toHom_comp (v : R.homs ι) :
    (toHom v).comp (algebraMap _ R.ring) = MvPolynomial.eval₂Hom ι fun i => v.1 (C.x i) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_ <;> change v.1 (algebraMap _ R.ring _ : F) = _ <;>
    rw [R.coe_algebraMap] <;> simp [v.2.2.1]

theorem continuous_homs_apply (f : F) : Continuous fun v : R.homs ι => v.1 f :=
  (continuous_apply f).comp continuous_subtype_val

open scoped ContDiff in
theorem exists_local_section (v : R.homs ι) : ∃ s : (Fin d → ℂ) → R.homs ι,
    Tendsto s (𝓝 fun i => v.1 (C.x i)) (𝓝 v) ∧ (∀ᶠ y in 𝓝 fun i => v.1 (C.x i), (fun i => (s y).1 (C.x i)) = y) ∧
      ∀ f, ContDiffAt ℂ ∞ (fun y => (s y).1 f) fun i => v.1 (C.x i) := by
  have := R.etale
  obtain ⟨σ, h0, h1, h2⟩ := Etale.exists_lift (MvPolynomial.eval₂Hom ι) (fun Q : MvPolynomial (Fin d) Qbar => by
    simpa using (AnalyticOnNhd.eval_mvPolynomial (Q.map ι)).contDiff) _ (toHom v) (toHom_comp v)
  obtain ⟨s, hs⟩ := (h1.mono fun y hy => exists_toHom_eq (ι := ι) (σ y) fun c => by
    simpa [RingHom.algebraMap_toAlgebra] using congr($hy (.C c))).choice
  have h f : ContDiffAt ℂ ∞ (fun y => (s y).1 f) fun i => v.1 (C.x i) := by
    by_cases hf : f ∈ R.ring
    · exact (h2 ⟨f, hf⟩).congr_of_eventuallyEq (hs.mono fun y hy => congr($hy ⟨f, hf⟩))
    · simpa only [(s _).2.1 f hf] using contDiffAt_const
  refine ⟨s, tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun f => ?_), ?_, h⟩
  · simpa only [toHom_injective (hs.self_of_nhds.trans h0)] using (h f).continuousAt.tendsto
  · filter_upwards [h1, hs] with y h1 hs
    rw [← hs, toHom_comp] at h1
    exact funext fun i => by simpa using congr($h1 (.X i))

theorem isLocalHomeomorph : IsLocalHomeomorph fun (v : R.homs ι) i => v.1 (C.x i) := by
  have := R.etale
  have hc := continuous_homs_apply (R := R) (ι := ι)
  have ho : IsOpenMap fun (v : R.homs ι) i => v.1 (C.x i) := .of_nhds_le fun v =>
    let ⟨_, h1, h2, _⟩ := exists_local_section v
    le_map_of_right_inverse h2 h1
  obtain ⟨T, hT⟩ := Etale.exists_diagonal (MvPolynomial (Fin d) Qbar) R.ring
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun v => ?_
  have : ∀ᶠ w : R.homs ι × R.homs ι in 𝓝 (v, v), ∑ a ∈ T, toHom w.1 a.1 * toHom w.2 a.2 ≠ 0 :=
    (continuous_finsetSum T fun a _ => (hc a.1).fst'.fun_mul (hc a.2).snd').continuousAt.eventually_ne
      ((hT (toHom v) (toHom v) rfl).trans_ne (by simp))
  obtain ⟨U, hU, hv, h⟩ := exists_nhds_square this
  refine ⟨U, hU.mem_nhds hv, .of_continuous_injective_isOpenMap
    ((continuous_pi fun _ => hc _).comp continuous_subtype_val) (fun a b hab => ?_) (ho.comp hU.isOpenMap_subtype_val)⟩
  refine Subtype.ext (toHom_injective (by_contra fun hn => h (mk_mem_prod a.2 b.2) ?_))
  rw [hT _ _ (by rw [toHom_comp, toHom_comp]; exact congrArg _ hab)]
  simp [hn]

variable (ι R) in
def domain : RiemannDomain d :=
  haveI := C.countable
  { carrier := R.homs ι
    proj := fun v i => v.1 (C.x i)
    isLocalHomeomorph := isLocalHomeomorph }

end AffineModel

variable {R R' : AffineModel C}

theorem AffineModel.exists_of_denominators {U : Set F} (hU : U.Finite) (hx : ∀ i, C.x i ∈ U) (B : Subalgebra Qbar F)
    (hB : U ⊆ B) (h : ∀ i, ∀ f ∈ U, ∃ b ∈ Algebra.adjoin Qbar U, b⁻¹ ∈ B ∧ b ≠ 0 ∧ b * C.D i f ∈ Algebra.adjoin Qbar U) :
    ∃ R : AffineModel C, U ⊆ R.ring ∧ R.ring ≤ B := by
  choose b hb hinv h0 hD using fun k : Fin d × U => h k.1 _ k.2.2
  have := hU.to_subtype
  let A := Algebra.adjoin Qbar (U ∪ range fun k => (b k)⁻¹)
  have hA : Algebra.adjoin Qbar U ≤ A := Algebra.adjoin_mono subset_union_left
  have hUA : U ⊆ A := fun _ h => Algebra.subset_adjoin (.inl h)
  have hi k : (b k)⁻¹ ∈ A := Algebra.subset_adjoin (.inr ⟨k, rfl⟩)
  have step i {V : Set F} (hV : Algebra.adjoin Qbar V ≤ A) (h : ∀ f ∈ V, C.D i f ∈ A) f
      (hf : f ∈ Algebra.adjoin Qbar V) : C.D i f ∈ A := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact h f hf
    | algebraMap c => simp
    | add f g _ _ h h' => simpa using add_mem h h'
    | mul f g hf hg h h' => simpa using add_mem (mul_mem (hV hf) h') (mul_mem (hV hg) h)
  have hDU i f (hf : f ∈ U) : C.D i f ∈ A := by
    simpa [h0] using mul_mem (hi (i, ⟨f, hf⟩)) (hA (hD (i, ⟨f, hf⟩)))
  refine ⟨⟨A, Subalgebra.fg_def.2 ⟨_, hU.union (finite_range _), rfl⟩, fun i => hUA (hx i),
    fun i => step i le_rfl ?_⟩, hUA, Algebra.adjoin_le (union_subset hB (range_subset_iff.2 hinv))⟩
  rintro f (hf | ⟨k, rfl⟩)
  · exact hDU i f hf
  · rw [Derivation.leibniz_inv]
    exact mul_mem (neg_mem (pow_mem (hi k) 2)) (step i hA (hDU i) _ (hb k))

theorem AffineModel.exists_of_isEtaleAt {t : Set F} {z : Point F} (hW : IsSmoothLevel W t) (hC : C.IsEtaleAt W t z)
    (hS : S.Finite) (h : S ⊆ z.stalk W t) :
    ∃ R : AffineModel C, R.IsModelOf W ∧ (R.ring : Set F) ⊆ z.stalk W t ∧ S ⊆ R.ring := by
  have ht := hW.isLinearSystem
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨G, hG⟩ := chart_fg ht hs.1 hW.fg
  have hU : S ∪ range C.x ∪ G ⊆ z.stalk W t := union_subset (union_subset h (range_subset_iff.2 hC.x_mem))
    fun f hf => hs.mem_stalk (hG.le (Algebra.subset_adjoin hf))
  have hle : chart W t s ≤ Algebra.adjoin Qbar (S ∪ range C.x ∪ G) := hG ▸ Algebra.adjoin_mono subset_union_right
  obtain ⟨R, h1, h2⟩ := exists_of_denominators ((hS.union (finite_range C.x)).union G.finite_toSet)
    (fun i => .inl (.inr ⟨i, rfl⟩)) (z.localRing ht) hU fun i f hf =>
      ((hs.mem_stalk_iff ht).1 (hC.D_mem i f (hU hf))).imp fun b hb =>
        ⟨hle hb.1, Point.inv_mem_stalk (hs.mem_stalk hb.1) hb.2.1, z.ne_zero_of_value_ne_zero hb.2.1, hle hb.2.2⟩
  refine ⟨R, ⟨fun f hf => Point.mem_of_mem_stalk (h2 hf), fun f hf => ?_⟩, h2, fun f hf => h1 (.inl (.inl hf))⟩
  obtain ⟨b, hb, h0, hi⟩ := exists_mul_mem_chart ((hW.isAlgebraic s hs.1).1 f)
  have hb : b ∈ chart W t s := Algebra.adjoin_le (image_subset_iff.2 fun _ => div_mem_chart ht hs.1) hb
  exact ⟨b, Algebra.adjoin_le h1 (hle hb), h0, Algebra.adjoin_le h1 (hle ⟨W.mul_mem hb.1 hf, hi⟩)⟩

theorem exists_affineModel (hW : W.FG) (hx : ∀ i, C.x i ∈ W) (hS : S.Finite) (h : S ⊆ W) :
    ∃ R : AffineModel C, R.IsModelOf W ∧ R.Inverts S := by
  obtain ⟨G, hG⟩ := hW
  let U := S ∪ Inv.inv '' S ∪ range C.x ∪ G
  have hU : U.Finite := ((hS.union (hS.image _)).union (finite_range _)).union G.finite_toSet
  have hUW : U ⊆ W := union_subset (union_subset (union_subset h (image_subset_iff.2 fun f hf => inv_mem (h hf)))
    (range_subset_iff.2 hx)) (hG ▸ IntermediateField.subset_adjoin _ _)
  have den f (hf : f ∈ W) : ∃ b ∈ Algebra.adjoin Qbar U, b ≠ 0 ∧ b * f ∈ Algebra.adjoin Qbar U := by
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1
      (IntermediateField.adjoin.mono Qbar _ U subset_union_right (hG.ge hf))
    by_cases h0 : b = 0
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨b, hb, h0, by rwa [mul_div_cancel₀ _ h0]⟩
  obtain ⟨R, h1, h2⟩ := AffineModel.exists_of_denominators (C := C) hU (fun i => .inl (.inr ⟨i, rfl⟩)) W.toSubalgebra hUW
    fun i f hf => (den _ (C.D_mem hx i (hUW hf))).imp fun b hb =>
      ⟨hb.1, W.inv_mem (Algebra.adjoin_le (S := W.toSubalgebra) hUW hb.1), hb.2⟩
  exact ⟨R, ⟨h2, fun f hf => (den f hf).imp fun b h => ⟨Algebra.adjoin_le h1 h.1, h.2.1, Algebra.adjoin_le h1 h.2.2⟩⟩,
    fun f hf => ⟨h1 (.inl (.inl (.inl hf))), h1 (.inl (.inl (.inr ⟨f, hf, rfl⟩)))⟩⟩

variable (R) in
theorem AffineModel.exists_integral_multiples (hS : S.Finite) : ∃ Δ ∈ Algebra.adjoin Qbar (range C.x), Δ ≠ 0 ∧
    ∃ G : Set F, Algebra.adjoin Qbar G = R.ring ∧ ∀ f ∈ S ∪ G, IsIntegral (Algebra.adjoin Qbar (range C.x)) (Δ * f) := by
  have := C.isTranscendenceBasis.isAlgebraic
  obtain ⟨G, hG⟩ := R.fg
  obtain ⟨Δ, h0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin Qbar (range C.x))
    (hS.union G.finite_toSet).toFinset
  exact ⟨Δ, Δ.2, by simpa, G, hG, fun f hf => h f (by simpa using hf)⟩

theorem AffineModel.IsModelOf.mem_of_isIntegral (h : R.IsModelOf W) (hf : f ∈ W) (hi : IsIntegral R.ring f) :
    f ∈ R.ring := by
  obtain ⟨b, hb, h0, h⟩ := h.exists_denominator f hf
  simpa [h0] using R.div_mem_of_isIntegral h hb (by simpa [h0])

def value (f : F) (p : R.domain ι) : ℂ := Subtype.val p f

def eval (p : R.domain ι) : R.ring →+* ℂ where
  toFun f := value f.1 p
  map_one' := (AffineModel.toHom p).map_one
  map_zero' := (AffineModel.toHom p).map_zero
  map_add' := (AffineModel.toHom p).map_add
  map_mul' := (AffineModel.toHom p).map_mul

variable (p : R.domain ι)

theorem proj_apply (i : Fin d) : (R.domain ι).proj p i = value (C.x i) p := rfl

@[simp] theorem value_algebraMap (c : Qbar) : value (algebraMap Qbar F c) p = ι c := (Subtype.prop p).2.1 c

theorem AffineModel.value_of_notMem (hf : f ∉ R.ring) : value f p = 0 := (Subtype.prop p).1 f hf

@[simp] theorem value_zero : value 0 p = 0 := (eval p).map_zero

@[simp] theorem value_one : value 1 p = 1 := (eval p).map_one

theorem value_add (hf : f ∈ R.ring) (hg : g ∈ R.ring) : value (f + g) p = value f p + value g p :=
  (eval p).map_add ⟨f, hf⟩ ⟨g, hg⟩

theorem value_mul (hf : f ∈ R.ring) (hg : g ∈ R.ring) : value (f * g) p = value f p * value g p :=
  (eval p).map_mul ⟨f, hf⟩ ⟨g, hg⟩

namespace AffineModel

theorem value_pow (hf : f ∈ R.ring) (n : ℕ) : value (f ^ n) p = value f p ^ n := (eval p).map_pow ⟨f, hf⟩ n

theorem value_smul (c : Qbar) (hf : f ∈ R.ring) : value (c • f) p = ι c * value f p := by
  rw [Algebra.smul_def, value_mul p (R.ring.algebraMap_mem c) hf, value_algebraMap]

theorem value_sum {J : Type*} (T : Finset J) {f : J → F} (hf : ∀ j, f j ∈ R.ring) :
    value (∑ j ∈ T, f j) p = ∑ j ∈ T, value (f j) p := by
  rw [← show (∑ j ∈ T, ⟨f j, hf j⟩ : R.ring).1 = ∑ j ∈ T, f j by simp]
  exact map_sum (eval p) (fun j => (⟨f j, hf j⟩ : R.ring)) T

theorem value_aeval (Q : MvPolynomial (Fin d) Qbar) :
    value (MvPolynomial.aeval C.x Q) p = MvPolynomial.eval ((R.domain ι).proj p) (Q.map ι) := by
  rw [← R.coe_algebraMap, MvPolynomial.eval_map]
  exact congr($(toHom_comp p) Q)

theorem isClosedEmbedding_value : IsClosedEmbedding fun (p : R.domain ι) f => value f p := by
  refine IsClosed.isClosedEmbedding_subtypeVal (s := R.homs ι) ?_
  simp only [homs, ofPred_and, ofPred_forall]
  repeat' first | refine isClosed_iInter fun _ => ?_ | apply IsClosed.inter | exact isClosed_eq (by fun_prop) (by fun_prop)

open scoped Classical in
variable (R) in
theorem exists_diagonal : ∃ T : Finset (R.ring × R.ring), ∀ p q : R.domain ι, (R.domain ι).proj p = (R.domain ι).proj q →
    ∑ a ∈ T, value a.1.1 p * value a.2.1 q = if p = q then 1 else 0 := by
  let := R.algebra
  have := R.etale
  obtain ⟨T, hT⟩ := Etale.exists_diagonal (MvPolynomial (Fin d) Qbar) R.ring
  exact ⟨T, fun p q h => (hT (toHom p) (toHom q) ((toHom_comp p).trans ((congrArg _ h).trans (toHom_comp q).symm))).trans
    (if_congr toHom_injective.eq_iff rfl rfl)⟩

theorem isRoot_value {A : Subalgebra Qbar F} (hA : A ≤ R.ring) (hf : f ∈ R.ring) {Q : Polynomial A}
    (hQ : Q.eval₂ (algebraMap A F) f = 0) :
    (Q.map ((eval p).comp (Subalgebra.inclusion hA).toRingHom)).IsRoot (value f p) := by
  have : Q.eval₂ (Subalgebra.inclusion hA).toRingHom ⟨f, hf⟩ = 0 :=
    Subtype.ext ((Q.hom_eval₂ _ R.ring.val.toRingHom _).trans hQ)
  exact (Q.eval_map _ _).trans ((Q.hom_eval₂ _ (eval p) ⟨f, hf⟩).symm.trans (by rw [this, map_zero]))

theorem eventually_norm_le_pow (hS : S ⊆ R.ring) (hf : IsIntegral (Algebra.adjoin Qbar S) f) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : R.domain ι) (c : ℝ), 2 ≤ c → (∀ s ∈ S, ‖value s p‖ ≤ c) → ‖value f p‖ ≤ c ^ k := by
  have hA := Algebra.adjoin_le hS
  let P (f : F) (k : ℕ) := ∀ (p : R.domain ι) (c : ℝ), 2 ≤ c → (∀ s ∈ S, ‖value s p‖ ≤ c) → ‖value f p‖ ≤ c ^ k
  have mono {f} k (h : P f k) : ∀ᶠ k in atTop, P f k := (eventually_ge_atTop k).mono fun n hn p c hc hs =>
    (h p c hc hs).trans (pow_le_pow_right₀ (by linarith) hn)
  have base g (hg : g ∈ Algebra.adjoin Qbar S) : ∀ᶠ k in atTop, P g k := by
    induction hg using Algebra.adjoin_induction with
    | mem f hf => exact mono 1 fun p c _ h => by simpa using h f hf
    | algebraMap a =>
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖ι a‖ one_lt_two
      exact mono k fun p c hc _ => by grw [value_algebraMap, hk, hc]
    | add f g hf hg h h' =>
      obtain ⟨k, h, h'⟩ := (h.and h').exists
      refine mono (k + 1) fun p c hc hs => ?_
      grw [value_add p (hA hf) (hA hg), norm_add_le, h p c hc hs, h' p c hc hs, ← mul_two, hc, pow_succ]
    | mul f g hf hg h h' =>
      obtain ⟨k, h, h'⟩ := (h.and h').exists
      refine mono (k + k) fun p c hc hs => ?_
      grw [value_mul p (hA hf) (hA hg), norm_mul, h p c hc hs, h' p c hc hs, pow_add]
  by_cases hR : f ∈ R.ring
  swap
  · exact mono 0 fun p c _ _ => by simp [value_of_notMem p hR]
  obtain ⟨Q, hm, hQ⟩ := hf
  obtain ⟨k, hk⟩ := ((Finset.range Q.natDegree).eventually_all.2 fun i _ => base _ (Q.coeff i).2).exists
  refine mono (k + 1) fun p c hc hs => ?_
  have h := (isRoot_value p hA hR hQ).norm_lt_cauchyBound (hm.map _).ne_zero
  rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map] at h
  lift c to NNReal using by linarith
  have : ‖value f p‖₊ ≤ c ^ k + 1 := h.le.trans (add_le_add (Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]; exact hk i hi p c hc hs) le_rfl)
  have : ‖value f p‖ ≤ (c : ℝ) ^ k + 1 := this
  rw [pow_succ]
  nlinarith [one_le_pow₀ (n := k) (one_le_two.trans hc)]

end AffineModel

theorem AffineModel.Inverts.value_ne_zero (h : R.Inverts S) (hf : f ∈ S) (h0 : f ≠ 0) : value f p ≠ 0 := fun he => by
  simpa [h0, he] using value_mul p (h f hf).1 (h f hf).2

@[fun_prop] theorem smoothAt_value (f : F) : SmoothAt ℂ (value f) p := by
  obtain ⟨s, h1, h2, h3⟩ := AffineModel.exists_local_section p
  refine (h3 f).congr_of_eventuallyEq ?_
  filter_upwards [h2, h1.eventually (eventually_sheet_proj p)] with y h h'
  exact congrArg (value f) ((congrArg (sheet p) h.symm).trans h')

@[fun_prop] theorem continuous_value (f : F) : Continuous (value f : R.domain ι → ℂ) :=
  AffineModel.continuous_homs_apply f

theorem diff_value (hf : f ∈ R.ring) (ξ : Fin d → ℂ) : diff (value f) p ξ = ∑ i, value (C.D i f) p * ξ i := by
  let := R.algebra
  have := R.etale
  let δ (f : F) := diff (value f) p ξ - ∑ i, value (C.D i f) p * ξ i
  have hs f := (smoothAt_value p f).real
  have hD i (a : R.ring) := R.D_mem i _ a.2
  have hadd (a b : R.ring) : δ ↑(a + b) = δ a + δ b := by
    simp only [δ, Subalgebra.coe_add, funext fun q : R.domain ι => value_add q a.2 b.2, diff_add ξ (hs _) (hs _), map_add,
      value_add p (hD _ a) (hD _ b), add_mul, Finset.sum_add_distrib]
    ring
  have hmul (a b : R.ring) : δ ↑(a * b) = value a.1 p * δ b + value b.1 p * δ a := by
    simp only [δ, Subalgebra.coe_mul, funext fun q : R.domain ι => value_mul q a.2 b.2, diff_mul ξ (hs _) (hs _),
      Derivation.leibniz, smul_eq_mul, value_add p (mul_mem a.2 (hD _ b)) (mul_mem b.2 (hD _ a)), value_mul p a.2 (hD _ b),
      value_mul p b.2 (hD _ a), add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hx i : δ (C.x i) = 0 := by
    have : diff (value (C.x i)) p ξ = _ := (diff_comp ξ smoothAt_proj (hasFDerivAt_apply i ((R.domain ι).proj p)) :)
    simp [δ, this, C.D_x, apply_ite (value · p)]
  refine sub_eq_zero.1 (Etale.derivation_eq_zero (MvPolynomial (Fin d) Qbar) (eval p) (fun a => δ a) hadd hmul
    (fun Q => ?_) ⟨f, hf⟩)
  induction Q using MvPolynomial.induction_on with
  | C c => simp [R.coe_algebraMap, δ, funext fun q : R.domain ι => value_algebraMap q c]
  | add Q Q' h h' => rw [map_add, hadd, h, h', add_zero]
  | mul_X Q i h => rw [map_mul, hmul, h]; simp [R.coe_algebraMap, hx]

theorem ae_value_ne_zero (hf : f ∈ R.ring) (h0 : f ≠ 0) : ∀ᵐ p : R.domain ι, value f p ≠ 0 := by
  let := R.algebra
  obtain ⟨Q, hQ, g, hg⟩ := (R.isAlgebraic.1 ⟨f, hf⟩).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero fun h => h0 congr($h.1))
  filter_upwards [quasiMeasurePreserving_proj.ae
    (ae_eval_ne_zero ((map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).2 hQ))] with p hp
  rw [← AffineModel.value_aeval, ← R.coe_algebraMap, hg, Subalgebra.coe_mul, value_mul p hf g.2] at hp
  exact left_ne_zero_of_mul hp

theorem exists_eval_eq (φ : R.ring →+* ℂ) (hφ : ∀ c, φ (algebraMap Qbar _ c) = ι c) :
    ∃ p : R.domain ι, eval p = φ := AffineModel.exists_toHom_eq φ hφ

theorem ext_value {p q : R.domain ι} (h : ∀ f ∈ R.ring, value f p = value f q) : p = q :=
  AffineModel.toHom_injective (RingHom.ext fun f => h f f.2)

variable (ι) in
def point (z : Point F) (h : R.ring ≤ z.subalgebra) : R.domain ι :=
  (exists_eval_eq (ι.comp (z.eval R.ring h).toRingHom) (by simp)).choose

theorem value_point (z : Point F) (h : R.ring ≤ z.subalgebra) (hf : f ∈ R.ring) :
    value f (point ι z h) = ι (z f) :=
  congr($((exists_eval_eq (ι := ι) (ι.comp (z.eval R.ring h).toRingHom) (by simp)).choose_spec) ⟨f, hf⟩)

theorem AffineModel.dense_point : Dense {p : R.domain ι | ∃ z h, point ι z h = p} := by
  obtain ⟨Δ, hΔ, h0, G, hG, hi⟩ := R.exists_integral_multiples finite_empty
  refine ((Measure.dense_of_ae (ae_value_ne_zero (ι := ι) (R.adjoin_le hΔ) h0)).inter_of_isOpen_left
    ((DenseRange.piMap fun _ : Fin d => denseRange_of_isAlgClosed ι).preimage (R.domain ι).isLocalHomeomorph.isOpenMap)
      (isOpen_ne.preimage (continuous_value Δ))).mono ?_
  rintro p ⟨hp, x, hx⟩
  have step {V : Set F} (hV : Algebra.adjoin Qbar V ≤ R.ring) (h : ∀ f ∈ V, value f p ∈ ι.fieldRange) f
      (hf : f ∈ Algebra.adjoin Qbar V) : value f p ∈ ι.fieldRange := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact h f hf
    | algebraMap c => simp
    | add f g hf hg h h' => exact value_add p (hV hf) (hV hg) ▸ add_mem h h'
    | mul f g hf hg h h' => exact value_mul p (hV hf) (hV hg) ▸ mul_mem h h'
  have base := step R.adjoin_le (forall_mem_range.2 fun i => ⟨x i, congrFun hx i⟩)
  have all (f : R.ring) : ∃ c, ι c = eval p f := by
    refine step hG.le (fun f hf => ?_) f (hG.ge f.2)
    have hR := hG.le (Algebra.subset_adjoin hf)
    obtain ⟨Q, hm, hQ⟩ := hi f (.inr hf)
    have hr := isRoot_value p R.adjoin_le (mul_mem (R.adjoin_le hΔ) hR) hQ
    obtain ⟨Q', he, -, hm'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := ι)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by rw [Polynomial.coeff_map]; exact base _ (Q.coeff n).2)
      (hm.map ((eval p).comp (Subalgebra.inclusion R.adjoin_le).toRingHom))
    rw [← he, value_mul p (R.adjoin_le hΔ) hR] at hr
    rw [← mul_div_cancel_left₀ (value f p) hp]
    exact ι.fieldRange.div_mem ((IsAlgClosed.splits Q').mem_range_of_isRoot hm'.ne_zero hr) (base Δ hΔ)
  choose φ hφ using all
  obtain ⟨z, hz, h⟩ := Point.exists_of_algHom R.ring
    { toFun := φ
      map_one' := ι.injective (by simp only [hφ, map_one])
      map_zero' := ι.injective (by simp only [hφ, map_zero])
      map_add' := fun _ _ => ι.injective (by simp only [hφ, map_add])
      map_mul' := fun _ _ => ι.injective (by simp only [hφ, map_mul])
      commutes' := fun c => ι.injective ((hφ _).trans (value_algebraMap p c)) }
  exact ⟨z, hz, ext_value fun f hf => (value_point z hz hf).trans ((congrArg ι (h ⟨f, hf⟩)).trans (hφ _))⟩

theorem AffineModel.tendsto_of_value {J : Type*} {l : Filter J} {q : J → R.domain ι} {p : R.domain ι}
    (h : ∀ f ∈ R.ring, Tendsto (fun j => value f (q j)) l (𝓝 (value f p))) : Tendsto q l (𝓝 p) := by
  refine isClosedEmbedding_value.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun f => ?_)
  by_cases hf : f ∈ R.ring
  · exact h f hf
  · simpa only [Function.comp, value_of_notMem _ hf] using tendsto_const_nhds

def restrict (h : R.ring ≤ R'.ring) (p : R'.domain ι) : R.domain ι :=
  (exists_eval_eq ((eval p).comp (Subalgebra.inclusion h).toRingHom) (value_algebraMap p)).choose

theorem value_restrict (h : R.ring ≤ R'.ring) (p : R'.domain ι) (hf : f ∈ R.ring) :
    value f (restrict h p) = value f p :=
  congr($((exists_eval_eq ((eval p).comp (Subalgebra.inclusion h).toRingHom) (value_algebraMap p)).choose_spec) ⟨f, hf⟩)

theorem isMorphism_restrict (h : R.ring ≤ R'.ring) : IsMorphism (restrict (ι := ι) h) :=
  ⟨continuous_iff_continuousAt.2 fun p => AffineModel.tendsto_of_value fun f hf => by
    simpa only [value_restrict h _ hf] using (continuous_value f).tendsto p,
    fun p => funext fun i => value_restrict h p (R.x_mem i)⟩

theorem AffineModel.isCompact_of_bounded (hS : Algebra.adjoin Qbar S = R.ring) {K : Set (R.domain ι)} (hK : IsClosed K)
    (h : ∀ f ∈ S, ∃ c, ∀ p ∈ K, ‖value f p‖ ≤ c) : IsCompact K := by
  have (f : F) : ∃ c, ∀ p ∈ K, ‖value f p‖ ≤ c := by
    by_cases hf : f ∈ Algebra.adjoin Qbar S
    swap
    · exact ⟨0, fun p _ => by simp [value_of_notMem p (hS ▸ hf)]⟩
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact h f hf
    | algebraMap c => exact ⟨‖ι c‖, by simp⟩
    | add f g hf hg h h' =>
      exact ⟨_, fun p hp => value_add p (hS.le hf) (hS.le hg) ▸ norm_add_le_of_le (h.choose_spec p hp) (h'.choose_spec p hp)⟩
    | mul f g hf hg h h' =>
      exact ⟨_, fun p hp => value_mul p (hS.le hf) (hS.le hg) ▸ norm_mul_le_of_le (h.choose_spec p hp) (h'.choose_spec p hp)⟩
  choose c hc using this
  exact (isClosedEmbedding_value.isCompact_preimage
    (isCompact_univ_pi fun f => isCompact_closedBall 0 (c f))).of_isClosed_subset hK fun p hp f _ => by simpa using hc f p hp

theorem isCompact_of_isIntegral (hS : S ⊆ R.ring) (h : ∀ f ∈ R.ring, IsIntegral (Algebra.adjoin Qbar S) f)
    (c : ℝ) : IsCompact {p : R.domain ι | ∀ f ∈ S, ‖value f p‖ ≤ c} := by
  refine AffineModel.isCompact_of_bounded (Algebra.adjoin_eq R.ring) ?_ fun f hf => ?_
  · simp only [ofPred_forall]
    exact isClosed_biInter fun f _ => isClosed_le (by fun_prop) continuous_const
  · obtain ⟨k, hk⟩ := (AffineModel.eventually_norm_le_pow (ι := ι) hS (h f hf)).exists
    exact ⟨_, fun p hp => hk p _ (le_max_left 2 c) fun s hs => le_max_of_le_right (hp s hs)⟩

theorem AffineModel.isPseudoconvex (R : AffineModel C) : (R.domain ι).IsPseudoconvex := by
  obtain ⟨G, hG⟩ := R.fg
  exact ⟨fun p => ∑ f ∈ G, ‖value f p‖ ^ 2, fun p => ⟨by positivity, smoothPshAt_sum_norm_sq fun f _ => smoothAt_value p f⟩,
    fun c => isCompact_of_bounded hG (isClosed_le (by fun_prop) continuous_const) fun f hf => ⟨√c, fun p hp =>
      Real.le_sqrt_of_sq_le ((Finset.single_le_sum (fun f _ => sq_nonneg ‖value f p‖) hf).trans hp)⟩⟩

def size (e : Set F) (p : R.domain ι) : ℝ := ⨆ s : e, ‖value s.1 p‖

theorem size_nonneg : 0 ≤ size e p := Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_le_size (he : e.Finite) (hf : f ∈ e) : ‖value f p‖ ≤ size e p :=
  have := he.to_subtype
  le_ciSup (f := fun s : e => ‖value s.1 p‖) (finite_range _).bddAbove ⟨f, hf⟩

theorem exists_size_eq (he : e.Finite) (h : e.Nonempty) : ∃ s ∈ e, size e p = ‖value s p‖ := by
  obtain ⟨s, hs, h⟩ := e.exists_max_image (‖value · p‖) he h
  exact ⟨s, hs, (Real.iSup_le (fun a : e => h a a.2) (norm_nonneg _)).antisymm (norm_le_size p he hs)⟩

theorem continuous_size (he : e.Finite) : Continuous (size e : R.domain ι → ℝ) := by
  have := he.fintype
  refine (continuous_pi fun s : e => continuous_value s.1).norm.congr fun p => le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (size_nonneg p)).2 fun s => norm_le_size p he s.2
  · exact Real.iSup_le (norm_le_pi_norm fun s : e => value s.1 p) (norm_nonneg _)

theorem size_mul (he : e.Finite) (he' : e'.Finite) (h : e ⊆ R.ring) (h' : e' ⊆ R.ring) :
    size (e * e') p = size e p * size e' p := by
  rcases e.eq_empty_or_nonempty with rfl | hn
  · rw [empty_mul]; simp [size]
  rcases e'.eq_empty_or_nonempty with rfl | hn'
  · rw [mul_empty]; simp [size]
  apply le_antisymm
  · obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hs⟩ := exists_size_eq p (he.mul he') (hn.mul hn')
    rw [hs, value_mul p (h ha) (h' hb)]
    exact norm_mul_le_of_le (norm_le_size p he ha) (norm_le_size p he' hb)
  · obtain ⟨a, ha, hs⟩ := exists_size_eq p he hn
    obtain ⟨b, hb, hs'⟩ := exists_size_eq p he' hn'
    rw [hs, hs', ← norm_mul, ← value_mul p (h ha) (h' hb)]
    exact norm_le_size p (he.mul he') (mul_mem_mul ha hb)

theorem size_pow (he : e.Finite) (h : e ⊆ R.ring) (n : ℕ) : size (e ^ n) p = size e p ^ n := by
  suffices (e ^ n).Finite ∧ e ^ n ⊆ R.ring ∧ size (e ^ n) p = size e p ^ n from this.2.2
  induction n with
  | zero => simpa using exists_size_eq p finite_one one_nonempty
  | succ n ih =>
    rw [pow_succ, pow_succ, size_mul p ih.1 he ih.2.1 h, ih.2.2]
    exact ⟨ih.1.mul he, mul_subset_iff.2 fun a ha b hb => mul_mem (ih.2.1 ha) (h hb), rfl⟩

theorem norm_value_le {c : ℝ} (he : e.Finite) (h : e ⊆ R.ring) (hf : Dominated (NumberField.place ι) e c f) :
    ‖value f p‖ ≤ c * size e p := by
  by_cases hR : f ∈ R.ring
  swap
  · simpa [AffineModel.value_of_notMem p hR] using mul_nonneg hf.nonneg (size_nonneg p)
  refine AffineModel.dense_point.induction (P := fun p => ‖value f p‖ ≤ c * size e p) ?_
    (isClosed_le (by fun_prop) (continuous_const.mul (continuous_size he))) p
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs, hle⟩ := hf.exists_value_le (z := z) fun s hs => hz (h hs)
  have := hf.nonneg
  grw [← norm_le_size _ he hs, value_point z hz hR, value_point z hz (h hs)]
  exact hle

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
