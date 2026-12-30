import Gln.AnabelianGeometry.CoveringTowers.Example.LineSteps
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Filter Topology Polynomial AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
  AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line

namespace Monodromy

section Injectivity

variable {g n : ℕ}

def KeepsLast (β : Aut (ProSurface g (n + 1))) : Prop :=
  ∀ x ∈ inertia g (.last n), β x ∈ inertia g (.last n) ∧ β⁻¹ x ∈ inertia g (.last n)

theorem KeepsLast.image_eq {β : Aut (ProSurface g (n + 1))} (h : KeepsLast β) :
    β '' inertia g (.last n) = inertia g (.last n) :=
  (Set.image_subset_iff.2 fun x hx => (h x hx).1).antisymm fun x hx => ⟨_, (h x hx).2, by simp⟩

theorem KeepsLast.proPush_mul {β : Aut (ProSurface g (n + 1))} (h : KeepsLast β) (w : ProSurface g (n + 1)) :
    KeepsLast (Push.proPush w * β) := fun x hx => by
  have key (w y : ProSurface g (n + 1)) (hy : y ∈ inertia g (.last n)) :
      Push.proPush w y ∈ inertia g (.last n) := (Push.mem_lastInertia_iff (Push.proPush_apply_τ w) y).2 hy
  exact ⟨key w _ (h x hx).1, by simpa using (h _ (key w⁻¹ x hx)).2⟩

theorem isClosed_keepsLast : IsClosed {β : Aut (ProSurface g (n + 1)) | KeepsLast β} :=
  have h : IsClosed (inertia g (.last n) : Set (ProSurface g (n + 1))) := Subgroup.isClosed_topologicalClosure _
  Tower.isClosed_forall fun x => Tower.isClosed_forall fun _ =>
    (h.preimage (Aut.continuous_apply x)).inter (h.preimage ((Aut.continuous_apply x).comp continuous_inv))

theorem eventually_lift (hyp : 2 < 2 * g + n) {U : Set (Aut (ProSurface g (n + 1)))} (hU : U ∈ 𝓝 1) :
    ∀ᶠ α in 𝓝 (1 : Aut (ProSurface g n)), ∀ β, IsStep α β → KeepsLast β → ∃ γ, β * inn γ ∈ U := by
  have closed : IsClosed {α : Aut (ProSurface g n) |
      ∃ β, IsStep α β ∧ KeepsLast β ∧ ∀ γ, β * inn γ ∉ interior U} :=
    Tower.isClosed_exists <| (Tower.isClosed_isStep continuous_fst continuous_snd).and <|
      (isClosed_keepsLast.preimage continuous_snd).and <| Tower.isClosed_forall fun γ =>
        isOpen_interior.isClosed_compl.preimage (continuous_snd.mul continuous_const)
  refine mem_of_superset (closed.compl_mem_nhds ?_) fun α hα β step keeps => ?_
  · rintro ⟨β, step, keeps, h⟩
    obtain ⟨γ, -, rfl⟩ := eq_innerAut_of_fillLast_eq hyp (fun p => (step.normalises p).2) keeps.image_eq step.fill_apply
    exact h γ⁻¹ (by simpa using mem_interior_iff_mem_nhds.2 hU)
  · by_contra h
    exact hα ⟨β, step, keeps, fun γ hγ => h ⟨γ, interior_subset hγ⟩⟩

end Injectivity

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k] {n : ℕ}

theorem exists_finset_acts {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 n} (hμ : Surjective μ)
    {W : Set (Aut (ProSurface 0 n))} (hW : W ∈ 𝓝 1) :
    ∃ s : Finset Ω, ∀ τ e α, Acts μ τ e α → (∀ x ∈ s, e x = x) → α ∈ W := by
  classical
  by_contra! h
  choose τ e α acts fixes hα using h
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Ω))
  have fixed (x : Ω) : ∀ᶠ s in l, e s x = x :=
    hl ((eventually_ge_atTop {x}).mono fun s hs => fixes s x (hs (by simp)))
  have : IsGalois (RatFunc k) Ω := {}
  obtain ⟨A, hA⟩ : ∃ A, Tendsto α l (𝓝 A) := ⟨_, (l.map α).le_nhds_lim⟩
  suffices A = 1 from (hA.eventually_mem (this ▸ hW)).exists.elim hα
  refine Aut.ext (hμ.forall.2 fun γ => ?_)
  obtain ⟨δ, hδ⟩ : ∃ δ, Tendsto (fun s => (acts s).semilinear.restrict γ) l (𝓝 δ) :=
    ⟨_, (l.map fun s => (acts s).semilinear.restrict γ).le_nhds_lim⟩
  obtain rfl : δ = γ := AlgEquiv.ext fun x => by
    obtain ⟨s, h₁, h₂, h₃⟩ :=
      ((hδ.eventually (eventually_apply_eq δ x)).and ((fixed x).and (fixed (δ x)))).exists
    simpa only [h₁, RingEquiv.coe_toRingHom, h₂, h₃] using (acts s).semilinear.apply_restrict γ x
  exact tendsto_nhds_unique ((hA.eval (((map_continuous μ).tendsto δ).comp hδ)).congr
    fun s => (acts s).restrict δ) tendsto_const_nhds

theorem exists_finset_markings (p : Fin n → Option k) {W : Set (Aut (ProSurface 0 n))} (hW : W ∈ 𝓝 1) :
    ∃ s : Finset Ω, ∀ μ τ e α, IsMarking p μ → Acts μ τ e α → (∀ x ∈ s, e x = x) → α ∈ W := by
  by_cases! h : ∀ ν, ¬ IsMarking (Ω := Ω) p ν
  · exact ⟨∅, fun μ _ _ _ hμ => (h μ hμ).elim⟩
  obtain ⟨ν, hν⟩ := h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨s, hs⟩ := exists_finset_acts hν.surjective N.toOpenSubgroup.mem_nhds_one
  refine ⟨s, fun μ τ e α hμ hα he => interior_subset (hN ?_)⟩
  have linear : Semilinear (.id k) (.id Ω) := fun _ => by simp
  obtain ⟨A, hA⟩ := hν.exists_comparison hμ linear fun i => ⟨i, by simp⟩
  replace hA (γ) : A (μ γ) = ν γ := (hA γ).trans (congrArg ν (AlgEquiv.ext (linear.apply_restrict γ)))
  have := hs τ e (A * α * A⁻¹) ⟨hα.semilinear, fun γ γ' h => by simp [← hA, hα.conj γ γ' h]⟩ he
  show α ∈ N.toSubgroup
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using N.isNormal'.conj_mem' _ this A

theorem keepsLast_of_acts {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (n + 1)} {V : ValuationSubring Ω}
    (hV : μ '' inertiaAt k V = inertia 0 (.last n)) {τ e β} (h : Acts μ τ e β) (he : ∀ x, e x ∈ V ↔ x ∈ V) :
    KeepsLast β := fun x hx => by
  obtain ⟨γ, hγ, rfl⟩ := hV.ge hx
  have key {τ e β} (h : Acts μ τ e β) (he : ∀ x, e x ∈ V ↔ x ∈ V) : β⁻¹ (μ γ) ∈ inertia 0 (.last n) := by
    have : V.comap (e : Ω →+* Ω) = V := SetLike.ext he
    rw [← h.restrict γ, Aut.inv_apply_self]
    exact hV.le ⟨_, this ▸ h.semilinear.restrict_mem_inertiaAt hγ, rfl⟩
  exact ⟨key h.inv fun x => (he (e.symm x)).symm.trans (by simp), key h he⟩

theorem exists_marking [RiemannLine] [Countable k] (j : k →+* ℂ) (hn : 1 ≤ n) {S : Fin (n + 1) → k}
    (hS : Injective S) {V : ValuationSubring Ω} (hV : LiesOver V (some (S (.last n)))) :
    ∃ μ, IsTopological j S μ ∧ μ '' inertiaAt k V = inertia 0 (.last (n + 1)) ∧
      ∀ (τ : k ≃+* k) (e : Ω ≃+* Ω), Semilinear (τ : k →+* k) (e : Ω →+* Ω) → (∀ i, τ (S i) = S i) →
        ∃ β φ, Acts μ τ e β ∧ Extends β φ := by
  obtain ⟨μ, p, hμ, B⟩ := exists_isBetti Ω j (by omega) hS
  obtain ⟨d, hd⟩ := hμ.cusp (.last (n + 1)) V hV
  have T := IsTopological.change ⟨by omega, hS, hμ, p, B⟩ (one_mem _) d⁻¹
  refine ⟨_, T, ?_, fun τ e he hτ => ?_⟩
  · simpa [Set.image_image, mul_assoc] using congr(inn d⁻¹ '' $hd)
  · have keeps (i) : τ (S i) ∈ Set.range S := ⟨i, (hτ i).symm⟩
    obtain ⟨α, hα, -⟩ := T.exists_acts he keeps
    obtain ⟨β, tower, rfl, -⟩ := exists_tower IsArithmetic (.intro T hα keeps) fun _ _ _ h => h.exists_step
    obtain ⟨φ, hφ⟩ := tower.exists_extends (by omega)
    exact ⟨_, φ, hα, hφ⟩

end Monodromy

open Monodromy in
theorem monodromyStep_of [RiemannLine] (h : HilbertStep) : MonodromyStep := by
  intro K _ _ r hr U hU
  have hyp : 2 < 2 * 0 + (r + 1) := by omega
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (AlgebraicClosure K) := Set.countable_univ_iff.1 <|
    (Algebraic.countable K _).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨j⟩ : Nonempty (AlgebraicClosure K →+* ℂ) :=
    ⟨NumberField.ComplexEmbedding.lift _ (Classical.arbitrary (K →+* ℂ))⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → K, Injective S := ⟨_, Nat.cast_injective.comp Fin.val_injective⟩
  obtain ⟨s, hs⟩ := exists_finset_markings (Ω := LineField K)
    (withInfinity (algebraMap K (AlgebraicClosure K) ∘ S)) (eventually_lift hyp hU)
  obtain ⟨a, ⟨V, hV, hilbert⟩, ha⟩ := (h K s).exists_notMem_finite (Set.finite_range S)
  have injective := Fin.snoc_injective_of_injective hS ha
  obtain ⟨μ, T, last, acts⟩ := exists_marking j (by omega)
    ((algebraMap K (AlgebraicClosure K)).injective.comp injective) (V := V) (by simpa using hV)
  have filled := (T.fill hr (r.le_add_right 1)).marking
  rw [comp_assoc, show Fin.snoc S a ∘ Fin.castLE (r.le_add_right 1) = S from Fin.snoc_comp_castSucc] at filled
  refine ⟨_, μ, injective, T.marking, fun P hP => ?_⟩
  obtain ⟨⟨d, w⟩, rfl⟩ := Push.exists_eq_proPush hyp hP
  obtain ⟨γ, rfl⟩ := T.marking.surjective w
  obtain ⟨σ, e, semilinear, heV, near⟩ := hilbert γ
  obtain ⟨β, φ, hβ, hφ⟩ := acts _ e semilinear fun _ => σ.commutes _
  have keeps := (keepsLast_of_acts last hβ heV).proPush_mul (μ γ)⁻¹
  obtain ⟨α, step⟩ := ((extends_of_mem_braids (Push.proPush_mem (μ γ)⁻¹)).mul hφ).exists_isStep hyp
    ⟨1, keeps.image_eq.trans (by simp)⟩
  have hα := (((acts_innerAut γ⁻¹).mul hβ).comp_iff T.marking.surjective (hat fillLast) α).2 fun x => by
    rw [← step.fill_apply, Aut.mul_apply, Aut.mul_apply, Push.fill_proPush]
    simp
  obtain ⟨c, hc⟩ := hs _ _ _ α filled hα (fun x hx => γ.symm_apply_eq.2 (near x hx)) _ step keeps
  obtain ⟨e', he'⟩ := hβ.congr (α₁ := inn d * β * inn c) T.marking.surjective (by simp)
  exact ⟨σ, e', _, he', by simpa [mul_assoc] using hc⟩

end MainClauses.AnabelianReciprocity.Tower.Example
