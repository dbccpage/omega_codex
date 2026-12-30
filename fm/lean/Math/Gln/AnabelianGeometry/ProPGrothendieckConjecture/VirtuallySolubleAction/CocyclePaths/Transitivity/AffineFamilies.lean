import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Matrix
open scoped Classical
section
variable {A C J : Type} [Field C] [Fintype J]
theorem ps_fn {S : Submodule C (J → C)} {w} (n : w ∉ S) : ∃ β : J → C, β ⬝ᵥ w = 1 ∧ ∀ u ∈ S, β ⬝ᵥ u = 0 := by
  obtain ⟨f, a, b⟩ := S.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ u, (fun j => f (Pi.single j 1)) ⬝ᵥ u = f u := fun u => by
    rw [f.pi_apply_eq_sum_univ u, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]; congr; ext; simp [Pi.single_apply, eq_comm]
  exact ⟨(f w)⁻¹ • fun j => f (Pi.single j 1), by rw [smul_dotProduct, e, smul_eq_mul, inv_mul_cancel₀ a], fun u m => by rw [smul_dotProduct, e, show f u = 0 from b.le ⟨u, m, rfl⟩, smul_zero]⟩
theorem ps_ann [CommRing A] [IsDomain A] [IsNoetherianRing A] (E : Set (J → A)) : ∃ d ≠ 0, ∀ e : A →+* C, e d ≠ 0 → ∀ w : J → C,
    (∀ α : J → A, (∀ s ∈ E, α ⬝ᵥ s = 0) → (e ∘ α) ⬝ᵥ w = 0) → w ∈ span C ((e ∘ ·) '' E) := by
  refine (valueSpan_inf_ker_off_hypersurface (C := C) ⊤ (LinearMap.pi fun s : E => (dotProductBilin A A).flip s.1)).imp fun d h => ⟨h.1, fun e n w k => by_contra fun o => ?_⟩
  obtain ⟨β, a, b⟩ := ps_fn o
  have := (h.2 e n (LinearMap.pi fun s : E => (dotProductBilin C C).flip (e ∘ s.1)) fun s _ => funext fun t => (e.map_dotProduct s t.1).symm).ge
    (show β ∈ _ from ⟨by
      rw [pi_eq_sum_univ β]
      exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨Pi.single j 1, trivial, funext fun i => by simp [Pi.single_apply, apply_ite e, eq_comm]⟩), funext fun s => b _ (subset_span ⟨_, s.2, rfl⟩)⟩)
  exact one_ne_zero (a.symm.trans ((span_le (p := LinearMap.ker ((dotProductBilin C C).flip w))).2 (by rintro _ ⟨α, m, rfl⟩; exact k α fun s t => congrFun m.2 ⟨s, t⟩) this))
theorem ps_det [DecidableEq J] {X : Type} {g : J → X → C} (li : LinearIndependent C g) : ∃ x : J → X, (Matrix.of fun l j => g j (x l)).det ≠ 0 := by
  obtain ⟨b, s, t, i⟩ := exists_linearIndependent C (Set.range (flip g))
  rw [span_flip_eq_top_iff_linearIndependent.2 li] at t
  let e := (Pi.basisFun C J).indexEquiv (Basis.mk i (by rw [Subtype.range_coe, t]))
  choose x hx using fun l => s (e l).2
  refine ⟨x, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  exact (show Subtype.val ∘ e = (Matrix.of fun l j => g j (x l)).row from funext fun l => (hx l).symm) ▸ i.comp e e.injective
theorem exists_dotProduct_transfer_algebraMap_range (K : Type) {I : Type} [Field K] [IsAlgClosed K] [Algebra K C] [Fintype I] (μ : I → C) (ν : J → C) : ∃ (μ' : I → C) (ν' : J → C), (∀ i, μ' i ∈ (algebraMap K C).range) ∧
    (∀ a : I → J → C, (∀ i j, a i j ∈ (algebraMap K C).range) → ∑ i, μ i * ν ⬝ᵥ a i = 0 → ∑ i, μ' i * ν' ⬝ᵥ a i = 0) ∧ (∀ a : I → C, (∀ i, a i ∈ (algebraMap K C).range) → μ ⬝ᵥ a = 1 → μ' ⬝ᵥ a = 1) ∧
    ∀ (a : J → C) (k : ℕ), (∀ i, a i ∈ (algebraMap K C).range) → ν ⬝ᵥ a = k → ν' ⬝ᵥ a = k := by
  obtain ⟨M, m, l⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (MvPolynomial.aeval (R := K) (Sum.elim μ ν)))
  obtain ⟨z, rfl⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 m
  have k : ∀ F : MvPolynomial (I ⊕ J) K, MvPolynomial.aeval (Sum.elim μ ν) F = 0 → MvPolynomial.aeval (fun i => algebraMap K C (z i)) F = 0 := fun F o => by
    refine (MvPolynomial.aeval_algebraMap_apply C z F).trans ?_
    rw [(MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).1 (l o), map_zero]
  have q : ∀ i, (fun i => algebraMap K C (z i)) i ∈ (algebraMap K C).range := fun i => ⟨_, rfl⟩
  generalize (fun i => algebraMap K C (z i)) = w at k q
  refine ⟨fun i => w (.inl i), fun i => w (.inr i), fun i => q _, fun a h o => ?_, fun a h o => ?_, fun a n h o => ?_⟩ <;> choose b hb using h
  · have t := k (∑ i, .X (.inl i) * ∑ j, .X (.inr j) * .C (b i j)) (by simpa [dotProduct, hb] using o)
    simp only [map_sum, map_mul, map_sub, map_one, map_natCast, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hb, sub_eq_zero] at t
    exact t
  · have t := k (∑ i, .X (.inl i) * .C (b i) - 1) (by simpa [dotProduct, hb, sub_eq_zero] using o)
    simp only [map_sum, map_mul, map_sub, map_one, map_natCast, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hb, sub_eq_zero] at t
    exact t
  · have t := k (∑ i, .X (.inr i) * .C (b i) - n) (by simpa [dotProduct, hb, sub_eq_zero] using o)
    simp only [map_sum, map_mul, map_sub, map_one, map_natCast, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hb, sub_eq_zero] at t
    exact t
end
variable {p : ℕ} [Fact p.Prime] {V U W : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Group W] [TopologicalSpace W]
def psA (g : Pt p V → Pt p W) : Prop := ∃ (j : W → V) (ζ : Pt p W), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p W ∧ ∀ Ψ y, g Ψ y = Ψ (j y) * ζ y
def psI (π : Pt p W) : Pt p W := ⟨⟨fun y => π y⁻¹, by simp⟩, fun a b => by simp [mul_comm]⟩
def psD (π ω : Pt p W) : Pt p (W × W) := (ω * psI π).coprod π
omit [TopologicalSpace W] in
theorem ps_i (π : Pt p W) : psI π * π = 1 := MonoidHom.ext fun y => (map_mul π y⁻¹ y).symm.trans (by simp)
omit [TopologicalSpace W] in
theorem ps_i' (π ω : Pt p W) : ω * psI π * π = ω := by rw [mul_assoc, ps_i, mul_one]
variable {g g' : Pt p V → Pt p U} {R R' : Pt p V → Prop}
omit [IsTopologicalGroup V] in
theorem affineCharMap_const {ζ : Pt p W} (h : ζ ∈ FiniteOrderCharacters₂ p W) : psA fun _ : Pt p V => ζ := ⟨1, ζ, continuous_const, h, by simp⟩
omit [IsTopologicalGroup V] in
theorem affineCharMap_comp (f : W →* V) (c : Continuous f) : psA fun Ψ : Pt p V => Ψ.comp f := ⟨f, 1, c, .const 1, by simp⟩
omit [IsTopologicalGroup V] in
theorem affineCharMap_id : psA fun Ψ : Pt p V => Ψ := affineCharMap_comp (.id V) continuous_id
omit [IsTopologicalGroup U] in
theorem affineCharMap_mul (a : psA g) (b : psA g') : psA fun Ψ => g Ψ * g' Ψ := by
  obtain ⟨j, ζ, a1, a2, a3⟩ := a
  obtain ⟨k, η, b1, b2, b3⟩ := b
  exact ⟨j * k, ζ * η, a1.mul b1, IsLocallyConstant.mul a2 b2, fun Ψ y => by simp [a3, b3, mul_mul_mul_comm]⟩
theorem inv_mem_finiteOrderCharacters {ζ : Pt p U} (h : ζ ∈ FiniteOrderCharacters₂ p U) : psI ζ ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := ζ) h continuous_inv
theorem affineCharMap_div (a : psA g) (b : psA g') : psA fun Ψ => psD (g Ψ) (g' Ψ) := by
  obtain ⟨j, ζ, a1, a2, a3⟩ := a
  obtain ⟨k, η, b1, b2, b3⟩ := b
  exact ⟨fun y => k y.1 * j y.1⁻¹ * j y.2, psD ζ η, by fun_prop, ((IsLocallyConstant.mul b2 (inv_mem_finiteOrderCharacters a2)).comp_continuous continuous_fst).mul (a2.comp_continuous continuous_snd),
    fun Ψ y => by simp only [psD, psI, MonoidHom.coprod_apply, MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk, a3, b3, map_mul]; ring⟩
omit [IsTopologicalGroup V] in
theorem continuous_and_mem_Ch_of_affineFamily {g : Pt p V → Pt p W} (a : psA g) {Ψ : Pt p V} : (Continuous Ψ → Continuous (g Ψ)) ∧ (Ψ ∈ FiniteOrderCharacters₂ p V → g Ψ ∈ FiniteOrderCharacters₂ p W) := by
  obtain ⟨j, ζ, a1, a2, a3⟩ := a
  exact ⟨fun c => ((c.comp a1).mul a2.continuous).congr fun y => (a3 Ψ y).symm, fun c => show IsLocallyConstant _ from funext (a3 Ψ) ▸ (c.comp_continuous a1).mul a2⟩
theorem continuous_div_character {π ω : Pt p U} (a : Continuous π) (b : Continuous ω) : Continuous (psD π ω) := ((b.mul (a.comp continuous_inv)).fst').mul a.snd'
variable (fv : HasFreeFiniteRankHomology p V)
include fv
theorem ps_dom : IsDomain (Br p V) := (boundedRingNoetherianFactorial_holds p V fv).2.1.1
theorem affineCharMap_comp_mem_bounded [CompactSpace W] {g : Pt p V → Pt p W} (a : psA g) {φ} (h : φ ∈ BoundedCharacterFunctions p W) : (fun Ψ => φ (g Ψ)) ∈ BoundedCharacterFunctions p V := let ⟨j, ζ, a1, a2, a3⟩ := a; (boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 W j g ζ a2 a1 a3 φ h
theorem holdsOffThinSet_comp_of_exists_lift [CompactSpace W] {g : Pt p V → Pt p W} (a : psA g) (s : ∀ ψ : Pt p W, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ g Ψ = ψ) {R : Pt p W → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (g Ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, c, n⟩, k⟩ := h
  obtain ⟨Ψ, d, rfl⟩ := s ψ c
  exact ⟨_, affineCharMap_comp_mem_bounded fv a m, ⟨Ψ, trivial, d, n⟩, fun Φ _ e o => k _ trivial ((continuous_and_mem_Ch_of_affineFamily a).1 e) o⟩
theorem ps_to (bf : BoundedFunctionRingProperties) (h : HoldsOffThinSet R) : ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ := by
  obtain ⟨_, _, a, n, x, χ, b, c, d⟩ := fv
  obtain ⟨S, s, k⟩ := (bf p V _ x χ a b c d).2.1 R h
  obtain ⟨l, c, o⟩ := exists_padicInt_hom_ne_one_on_finset S s
  obtain ⟨m, t⟩ := ((eventually_all_finset S).2 fun y w => eventually_dvd_prime_pow_padicInt (a := (l y).toAdd) (o y w)).exists
  obtain ⟨E, e, -, f⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (m + 1)
  refine ⟨E.comp l, e.comp_continuous c, k _ (e.comp_continuous c) (fun y w => show E (l y) = 1 by rw [w l c, map_one]) fun y w q => ?_⟩
  exact m.lt_succ_self.not_ge ((pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 (((f _).1 q).trans (t y w)))
theorem ps_dn (bf : BoundedFunctionRingProperties) (h : HoldsOffThinSet R) {f} (m : f ∈ BoundedCharacterFunctions p V) (z : ∀ ψ ∈ FiniteOrderCharacters₂ p V, R ψ → f ψ = 0) (ψ : Pt p V) (c : Continuous ψ) : f ψ = 0 := by_contra fun n =>
  have := ps_dom fv
  let ⟨χ, a, b⟩ := ps_to fv bf (Th_and_of_isDomain h ⟨f, m, ⟨ψ, trivial, c, n⟩, fun _ _ _ o => o⟩)
  b.2 (z χ a b.1)
theorem apply_mem_range_padicAlgCl {f} (m : f ∈ BoundedCharacterFunctions p V) {ψ} (h : ψ ∈ FiniteOrderCharacters₂ p V) : f ψ ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range := by
  have := fv.1
  have k : ∀ f ∈ BoundedCharacterFunctions p V, f 1 ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range := fun f m => by
    induction m using span_induction with
    | mem φ h =>
      obtain ⟨a, h⟩ := h
      have c : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
      obtain ⟨z, e⟩ := (isCompact_range c).isClosed.mem_of_tendsto (h 1 continuous_const) (.of_forall fun n => ⟨((a n).sum fun _ c => c : ℤ), by simp [Finsupp.sum]⟩)
      exact ⟨algebraMap ℚ_[p] _ z, (IsScalarTower.algebraMap_apply ..).symm.trans e⟩
    | zero => exact zero_mem _
    | add _ _ _ _ s t => exact add_mem s t
    | smul a _ _ s => rw [Pi.smul_apply, Algebra.smul_def]; exact mul_mem ⟨a, rfl⟩ s
  exact k _ (affineCharMap_comp_mem_bounded fv (affineCharMap_const h) m)
theorem ps_pi (J : Type) [Fintype J] : HasFreeFiniteRankHomology p (J → V) := let ⟨a1, a2, a3, _, _, _, a4⟩ := fv; fv_holds₂ (exists_isUniversalCharacterBasis_pi ⟨a1, a2, a3, a4⟩ J).choose_spec
omit fv [IsTopologicalGroup V] in
theorem ps_cs {J : Type} [DecidableEq J] (l : J) : Continuous (MonoidHom.mulSingle (fun _ : J => V) l) := continuous_mulSingle (A := fun _ : J => V) l
omit fv [IsTopologicalGroup V] in
theorem exists_continuous_comp_mulSingle_eq {J : Type} [Fintype J] [DecidableEq J] (ψ : J → Pt p V) (c : ∀ l, Continuous (ψ l)) : ∃ Ξ : Pt p (J → V), Continuous Ξ ∧ ∀ l, Ξ.comp (MonoidHom.mulSingle (fun _ => V) l) = ψ l :=
  ⟨∏ l, (ψ l).comp (Pi.evalMonoidHom _ l), (continuous_finsetProd Finset.univ fun l _ => (c l).comp (continuous_apply l)).congr fun y => by rw [MonoidHom.finsetProd_apply]; rfl, fun l => MonoidHom.ext fun y => by
    rw [MonoidHom.comp_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single l (fun k _ n => by simp [n]) (by simp)]; simp⟩
theorem ps_co {J : Type} [Fintype J] [DecidableEq J] (l : J) (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ξ : Pt p (J → V) => R (Ξ.comp (MonoidHom.mulSingle (fun _ => V) l)) :=
  have := fv.1
  holdsOffThinSet_comp_of_exists_lift (ps_pi fv J) (affineCharMap_comp _ (ps_cs l)) (fun ψ c => (exists_continuous_comp_mulSingle_eq (fun _ => ψ) fun _ => c).imp fun _ a => ⟨a.1, a.2 l⟩) h
omit fv in
def psN (R : Pt p V → Prop) : Prop := ∀ f ∈ span ℂ_[p] (BoundedCharacterFunctions p V : Set (Pt p V → ℂ_[p])), (∀ ψ : Pt p V, Continuous ψ → R ψ → f ψ = 0) → ∀ ψ : Pt p V, Continuous ψ → f ψ = 0
theorem ps_n (h : ∀ (J : Type) [Fintype J] [DecidableEq J] (T : Pt p (J → V) → Prop), HoldsOffThinSet T → ∃ Ξ : Pt p (J → V), Continuous Ξ ∧ T Ξ ∧ ∀ l, R (Ξ.comp (MonoidHom.mulSingle (fun _ => V) l))) : psN R := fun f m z ψ c => by
  have := fv.1
  obtain ⟨b, s, t, i⟩ := exists_linearIndependent ℂ_[p] ((· ∘ Subtype.val) '' (BoundedCharacterFunctions p V : Set (Pt p V → ℂ_[p])) : Set (ContinuousCharacterPoint p V → ℂ_[p]))
  obtain ⟨F, hF, o⟩ := mem_span_finite_of_mem_span (t.ge (apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val) m))
  obtain ⟨a, e⟩ := (mem_span_range_iff_exists_fun _).1 (show f ∘ Subtype.val ∈ span ℂ_[p] (Set.range fun j : F => j.1) by rw [Subtype.range_coe_subtype]; exact o)
  choose φ φ1 φ2 using fun j : F => s (hF j.2)
  obtain ⟨x, d⟩ := ps_det (i.comp (Set.inclusion hF) (Set.inclusion_injective hF))
  obtain ⟨Ξ, e1, e2⟩ := exists_continuous_comp_mulSingle_eq (fun l => (x l).1) fun l => (x l).2
  let G : Matrix F F (Br p (F → V)) := .of fun l j => bq (affineCharMap_comp_mem_bounded (ps_pi fv F) (affineCharMap_comp _ (ps_cs l)) (φ1 j))
  have hG : ∀ Θ : ContinuousCharacterPoint p (F → V), vl Θ G.det = (Matrix.of fun l j => φ j (Θ.1.comp (MonoidHom.mulSingle (fun _ => V) l))).det := fun Θ => (RingHom.map_det _ _).trans (congrArg det (Matrix.ext fun _ _ => rfl))
  obtain ⟨Θ, f1, f2, f3⟩ := h F (fun Θ => ∀ c, vl ⟨Θ, c⟩ G.det ≠ 0) (Th_iff_exists_ne_zero_function.2 ⟨G.det, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨Ξ, e1⟩, by
    rw [hG]
    exact fun q => d ((congrArg det (Matrix.ext fun l j => ((congrArg (φ j) (e2 l)).trans (congrFun (φ2 j) (x l))).symm)).trans q)⟩, fun _ a _ => a⟩)
  have := f2 f1
  rw [hG] at this
  obtain rfl := Matrix.eq_zero_of_mulVec_eq_zero this (v := a) (funext fun l => by
    have q : Continuous (Θ.comp (MonoidHom.mulSingle (fun _ => V) l)) := f1.comp (ps_cs l)
    refine .trans ?_ ((congrFun e ⟨_, q⟩).trans (z (Θ.comp _) q (f3 l)))
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (congrArg (a j * ·) (congrFun (φ2 j) ⟨_, q⟩)))
  simpa using (congrFun e ⟨ψ, c⟩).symm
theorem not_thin_finiteOrder_and_of_holdsOffThinSet (bf : BoundedFunctionRingProperties) (h : HoldsOffThinSet R) : psN fun ψ => ψ ∈ FiniteOrderCharacters₂ p V ∧ R ψ := ps_n fv fun J _ _ _ t =>
  have := ps_dom (ps_pi fv J)
  let ⟨Ξ, a, b⟩ := ps_to (ps_pi fv J) bf (Th_and_of_isDomain t (holdsOffThinSet_forall_finite Set.finite_univ fun l _ => ps_co fv l h))
  ⟨Ξ, a.continuous, b.1, fun l => ⟨a.comp_continuous (ps_cs l), b.2 l trivial⟩⟩
theorem not_thin_generic (bf : BoundedFunctionRingProperties) : psN (IsGenericPointOf (Set.univ : Set (Pt p V))) := ps_n fv fun J _ _ T t => by
  obtain ⟨_, _, a, n, x, χ, b, c, d⟩ := ps_pi fv J
  obtain ⟨Ξ, k⟩ := (bf p _ _ x χ a b c d).2.2.1
  exact ⟨Ξ, k.2.1, k.2.2 T t, fun l => ⟨trivial, k.2.1.comp (ps_cs l), fun R r => k.2.2 _ (ps_co fv l r)⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
