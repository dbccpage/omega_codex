import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module Function ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
def rationalVectorOfLinearForm (cv : ∀ i, Cv (C i) ∅) (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (w : CurveHomProduct p C) : CurveHomProduct p C := fun i => ⟨fun u => f ((w i).1 u) • (1 : ℂ_[p]), j1_up (j1_dn completeCurveMapsFreeValues_holds (cv i) f (w i)) 1⟩
theorem linearFormGerms_rationalVectorOfLinearForm (cv : ∀ i, Cv (C i) ∅) (f f' : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (w : CurveHomProduct p C) : linearFormGerms C f' (rationalVectorOfLinearForm cv f w) = f' 1 • linearFormGerms C f w := funext fun i => by
  show functionGerm (C i) (f' ∘ fun u => f ((w i).1 u) • (1 : ℂ_[p])) = f' 1 • functionGerm (C i) (f ∘ (w i).1)
  rw [← map_smul]
  exact congrArg (functionGerm (C i)) (funext fun u => (f'.map_smul (f ((w i).1 u)) 1).trans (mul_comm _ _))
theorem map_rationalVectorOfLinearForm (cv : ∀ i, Cv (C i) ∅) {E : End ℂ_[p] (CurveHomProduct p C)} {g : Qb p → Qb p} (h : actsOnGermsByMatrix C g E) (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (w : CurveHomProduct p C) : E (rationalVectorOfLinearForm cv f w) = rationalVectorOfLinearForm cv f (E w) :=
  eq_of_linearFormGerms_eq completeCurveMapsFreeValues_holds ge_holds cv fun f' => by
    obtain ⟨A, -, e⟩ := h
    rw [e, linearFormGerms_rationalVectorOfLinearForm, linearFormGerms_rationalVectorOfLinearForm, map_smul, e]
def germValuesMap (C : Fin r → IntermediateField (Qb p) Ω) : CurveHomProduct p C →ₗ[ℂ_[p]] (Σ i, Ge (C i)) → ℂ_[p] := LinearMap.pi fun u => LinearMap.proj u.2 ∘ₗ Submodule.subtype _ ∘ₗ LinearMap.proj u.1
omit [IsAlgClosed Ω] in
theorem germValuesMap_injective : Injective (germValuesMap C) := fun _ _ e => funext fun i => Subtype.ext (funext fun u => congrFun e ⟨i, u⟩)
theorem ev_up_eq_smul_one (cv : ∀ i, Cv (C i) ∅) (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (w : CurveHomProduct p C) (u : Σ i, Ge (C i)) : germValuesMap C (rationalVectorOfLinearForm cv f w) u = f (germValuesMap C w u) • (1 : ℂ_[p]) := rfl
theorem vc_module_finite (cv : ∀ i, Cv (C i) ∅) : Module.Finite ℂ_[p] (CurveHomProduct p C) := by
  have : ∀ i, Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (ProPGrothendieck.AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) := fun i => by
    obtain ⟨g, x, -, -, c⟩ := completeCurveMapsFreeValues_holds p (Qb p) Ω (C i) ⟨RingHom.id _⟩ (cv i)
    exact Module.Finite.of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ Submodule.subtype _) fun a b e => Subtype.ext (c.injOn (hc_mem.1 a.2) (hc_mem.1 b.2) e)
  exact Module.Finite.pi
set_option maxHeartbeats 800000 in
theorem linearForm_key (cv : ∀ i, Cv (C i) ∅) {ι : Type} [Fintype ι] [DecidableEq ι] {e : End ℂ_[p] (CurveHomProduct p C)} (he : actsOnGermsByMatrix C id e) {w : ι → CurveHomProduct p C} (li : LinearIndependent ℂ_[p] w) (fx : ∀ i, e (w i) = w i)
    (rg : ∀ y, e y ∈ Submodule.span ℂ_[p] (Set.range w)) : ∃ f₀ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], (∀ q : ι → ℚ_[p], ∑ i, q i • linearFormGerms C f₀ (w i) = 0 → q = 0) ∧
      ∀ f y, ∃ q : ι → ℚ_[p], linearFormGerms C f (e y) = ∑ i, q i • linearFormGerms C f₀ (w i) := by
  obtain ⟨u, hu⟩ := exists_det_values_ne_zero_of_linearIndependent (fun i => germValuesMap C (w i)) (li.map' _ (LinearMap.ker_eq_bot.2 germValuesMap_injective))
  obtain ⟨f₀, h0⟩ := exists_linearForm_det_map_ne_zero (K := ℚ_[p]) _ hu
  have sp : ∀ s ∈ Submodule.span ℂ_[p] (Set.range w), e s = s := fun s m => by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact fx i
    | zero => exact map_zero e
    | add _ _ _ _ a b => rw [map_add, a, b]
    | smul c _ _ a => rw [map_smul, a]
  have z : ∀ s, e s = s → (∀ a, germValuesMap C s (u a) = 0) → s = 0 := fun s es h => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (es ▸ rg s)
    rw [Matrix.eq_zero_of_vecMul_eq_zero hu (v := c) (funext fun a => by simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using h a)]
    simp
  have eu : ∀ f y, e (rationalVectorOfLinearForm cv f (e y)) = rationalVectorOfLinearForm cv f (e y) := fun f y => by rw [map_rationalVectorOfLinearForm cv he, sp _ (rg y)]
  have eu' : ∀ i, e (rationalVectorOfLinearForm cv f₀ (w i)) = rationalVectorOfLinearForm cv f₀ (w i) := fun i => by rw [map_rationalVectorOfLinearForm cv he, fx]
  have es : ∀ q : ι → ℚ_[p], e (∑ i, q i • rationalVectorOfLinearForm cv f₀ (w i)) = ∑ i, q i • rationalVectorOfLinearForm cv f₀ (w i) := fun q => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul_of_tower, eu']
  have vs : ∀ (q : ι → ℚ_[p]) a, germValuesMap C (∑ i, q i • rationalVectorOfLinearForm cv f₀ (w i)) (u a) = (Matrix.vecMul q ((Matrix.of fun i a => germValuesMap C (w i) (u a)).map f₀) a) • (1 : ℂ_[p]) := fun q a => by
    rw [map_sum, Finset.sum_apply, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul_of_tower, Pi.smul_apply, ev_up_eq_smul_one, mul_smul]; rfl
  have gs : ∀ (q : ι → ℚ_[p]) f', linearFormGerms C f' (∑ i, q i • rationalVectorOfLinearForm cv f₀ (w i)) = f' 1 • ∑ i, q i • linearFormGerms C f₀ (w i) := fun q f' => by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, linearFormGerms_rationalVectorOfLinearForm, smul_comm]
  have i1 : Injective fun c : ℚ_[p] => c • (1 : ℂ_[p]) := fun a b e => (algebraMap ℚ_[p] ℂ_[p]).injective (by simpa [Algebra.smul_def] using e)
  refine ⟨f₀, fun q hq => ?_, fun f y => ?_⟩
  · have s0 : ∑ i, q i • rationalVectorOfLinearForm cv f₀ (w i) = 0 := eq_of_linearFormGerms_eq completeCurveMapsFreeValues_holds ge_holds cv fun f' => by rw [gs, hq, smul_zero, map_zero]
    exact Matrix.eq_zero_of_vecMul_eq_zero h0 (funext fun a => i1 (by
      have := vs q a
      rw [s0, map_zero] at this
      simpa using this.symm))
  · obtain ⟨f₁, h1⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
    obtain ⟨q, hq⟩ : ∃ q : ι → ℚ_[p], Matrix.vecMul q ((Matrix.of fun i a => germValuesMap C (w i) (u a)).map f₀) = fun a => f (germValuesMap C (e y) (u a)) :=
      ⟨Matrix.vecMul (fun a => f (germValuesMap C (e y) (u a))) ((Matrix.of fun i a => germValuesMap C (w i) (u a)).map f₀)⁻¹, by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0), Matrix.vecMul_one]⟩
    have s0 := z (∑ i, q i • rationalVectorOfLinearForm cv f₀ (w i) - rationalVectorOfLinearForm cv f (e y)) (by rw [map_sub, es, eu]) fun a => by
      rw [map_sub, Pi.sub_apply, vs, hq, ev_up_eq_smul_one, sub_self]
    refine ⟨q, ?_⟩
    have := congrArg (linearFormGerms C f₁) s0
    rw [map_sub, gs, linearFormGerms_rationalVectorOfLinearForm, h1, one_smul, one_smul, map_zero, sub_eq_zero] at this
    exact this.symm
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
