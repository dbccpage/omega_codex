import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Weierstrass
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity WithZero Module IntermediateField
open scoped Pointwise

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra K F]

namespace Horizontal

section disjoint
variable [Algebra k K] [Algebra k F] [IsScalarTower k K F] {ι κ : Type} (D : κ → Derivation ℤ F F)
  (hD : ∀ j c, ∃ d, D j (algebraMap K F c) = algebraMap K F d)
  (hk : ∀ c, (∀ j, D j (algebraMap K F c) = 0) → c ∈ Set.range (algebraMap k K)) {u : ι → F} (hu : ∀ j i, D j (u i) = 0)
include hD hk hu

theorem linearIndependent (h : LinearIndependent k u) : LinearIndependent K u := by
  classical
  choose δ hδ using hD
  refine linearIndependent_iff'.2 fun s => ?_
  induction s using Finset.strongInduction with | H s ih =>
  refine fun c hc i hi => by_contra fun h₀ => ?_
  obtain ⟨c, hc, one⟩ : ∃ c : ι → K, ∑ i ∈ s, c i • u i = 0 ∧ c i = 1 :=
    ⟨(c i)⁻¹ • c, by simp [mul_smul, ← Finset.smul_sum, hc], by simp [h₀]⟩
  choose! a ha using fun l (hl : l ∈ s) => hk (c l) fun j => by
    obtain rfl | ne := eq_or_ne l i
    · simp [one]
    rw [hδ, ih _ (Finset.erase_ssubset hi) (fun l => δ j (c l)) ?_ l (by simp [hl, ne]), map_zero]
    rw [Finset.sum_erase _ (by simp [Algebra.smul_def, ← hδ, one])]
    simpa [Algebra.smul_def, hu, hδ, mul_comm] using congr(D j $hc)
  have := linearIndependent_iff'.1 h s a (hc ▸ Finset.sum_congr rfl fun l hl => by simp [← ha l hl]) i hi
  simpa [this, one] using ha i hi

theorem algebraicIndependent (h : AlgebraicIndependent k u) : AlgebraicIndependent K u := by
  refine (MvPolynomial.aeval u).toLinearMap.injective_of_linearIndependent (MvPolynomial.basisMonomials ι K).span_eq
    (linearIndependent D hD hk (fun j m => ?_) ?_)
  · simpa [MvPolynomial.aeval_monomial, Finsupp.prod] using Finset.prod_induction (s := m.support)
      (fun i => u i ^ m i) (D j · = 0) (by simp +contextual) (by simp) (by simp [hu])
  · simpa [Function.comp_def, MvPolynomial.aeval_monomial] using
      (MvPolynomial.basisMonomials ι k).linearIndependent.map_injOn (MvPolynomial.aeval u).toLinearMap
        (Function.Injective.injOn h)

end disjoint

variable (K F) in
def functions : Set F := {f | ∀ D, KeepsPlaces K D → D f = 0}

theorem map_mem_functions (ε : F ≃ₐ[K] F) {f : F} (hf : f ∈ functions K F) : ε f ∈ functions K F := fun D hD => by
  obtain ⟨D', hD', e⟩ := hD.exists_conjugate (.refl K) ε.toRingEquiv ε.commutes
  exact (e f).trans (by simp [hf D' hD'])

variable [IsAlgClosed K] [CharZero K]

section generation
variable [IsFunctionField K F] (hg : 2 ≤ genus K F)
include hg

theorem infinite_points : {v : Place K F | ∀ D, KeepsPlaces K D → IsHorizontal D v}.Infinite := by
  obtain ⟨x, hx⟩ := Weierstrass.functions_nonempty hg
  have (n : ℕ) : ∃ v : Place K F, 0 < v.ord (x - n) := by
    simpa [← Place.ord_nonneg_iff] using Place.exists_notMem (k := K) (x := (x - n)⁻¹) fun h =>
      Weierstrass.transcendental hx (by simpa using h.inv.add (isAlgebraic_algebraMap (n : K)))
  choose v hv using this
  have value (n : ℕ) : (v n).eval x = n :=
    ((v n).eval_eq_iff (by simpa using add_mem ((v n).ord_nonneg_iff.1 (hv n).le) (natCast_mem _ n))).2 <| by
      simp [(v n).valuation_eq_exp ((v n).ne_zero_of_ord_ne_zero (hv n).ne'), hv]
  refine Set.infinite_of_injective_forall_mem (f := v) (fun m n e => by simpa [value] using congr(($e).eval x))
    fun n D hD => ?_
  exact isHorizontal_of_valuation_le hD.exists_restriction.choose_spec (hv n).ne'
    (by simp [Weierstrass.derivation_eq_zero hD hx])

theorem le_span (V : Submodule K F) [Module.Finite K V] (hV : ∀ D, KeepsPlaces K D → ∀ f ∈ V, D f ∈ V) :
    V ≤ .span K (functions K F) := by
  induction hn : finrank K V using Nat.strong_induction_on generalizing V with | _ n ih =>
  intro f hf
  have key {u} (hu : u ∈ V) (h₀ : u ≠ 0) : ∃ v : Place K F, (∀ D, KeepsPlaces K D → IsHorizontal D v) ∧
      v.valuation u = exp 0 ∧ f ∈ v.stalk 0 ∧ V ⊓ v.stalk (-1) ≤ .span K (functions K F) := by
    obtain ⟨v, hv, h⟩ := (infinite_points hg).exists_notMem_finite
      ((Place.finite_ord_ne_zero K f).union (Place.finite_ord_ne_zero K u))
    replace h : v.ord f = 0 ∧ v.ord u = 0 := by simpa using h
    have e : v.valuation u = exp 0 := by rw [v.valuation_eq_exp h₀, h.2, neg_zero]
    refine ⟨v, hv, e, v.mem_stalk_of_le (by omega), ih _ ?_ _ (fun D hD f h => ⟨hV D hD f h.1, (hv D hD f).trans h.2⟩) rfl⟩
    exact hn ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun le => (v.mem_stalk_iff_lt.1 (le hu)).ne e)
  obtain rfl | h₀ := eq_or_ne f 0
  · exact zero_mem _
  obtain ⟨u, hu, h₀, mem⟩ : ∃ u ∈ V, u ≠ 0 ∧ u ∈ Submodule.span K (functions K F) := by
    obtain ⟨v, hv, e, -, le⟩ := key hf h₀
    obtain ⟨c, hc⟩ := v.exists_sub_smul_mem_stalk (n := -1) e (v.mem_stalk_zero.2 (one_mem _))
    by_cases! h : ∀ D, KeepsPlaces K D → D (c • f) = 0
    · exact ⟨_, V.smul_mem c hf, fun e => by simp [e, v.mem_stalk_iff_lt] at hc, Submodule.subset_span h⟩
    obtain ⟨D, hD, ne⟩ := h
    have := hV D hD _ (V.smul_mem c hf)
    exact ⟨_, this, ne, le ⟨this, v.mem_stalk.2 (by simpa using (hv D hD _).trans hc)⟩⟩
  obtain ⟨v, -, e, regular, le⟩ := key hu h₀
  obtain ⟨c, hc⟩ := v.exists_sub_smul_mem_stalk (n := -1) e regular
  simpa using add_mem (le ⟨V.sub_mem hf (V.smul_mem c hu), hc⟩) (Submodule.smul_mem _ c mem)

theorem mem_adjoin (f : F) : f ∈ adjoin K (functions K F) := by
  obtain ⟨v, hv⟩ := (infinite_points hg).nonempty
  let A := Finsupp.single v (2 * genus K F + (principalDivisor K f)⁻.degree)
  have le : sections A ≤ (adjoin K (functions K F)).toSubmodule := by
    refine (le_span hg (sections A) fun D hD f hf => (and_forall_ne v).1 ⟨(hv D hD f).trans (hf v), fun w hw => ?_⟩).trans
      (Submodule.span_le.2 (subset_adjoin _ _))
    have := hf w
    rw [Finsupp.single_eq_of_ne hw, exp_zero, w.valuation_le_one_iff] at this ⊢
    exact hD w f this
  obtain ⟨u, hu, e⟩ := exists_mem_sections_valuation_eq (D := A - (principalDivisor K f)⁻)
    (by rw [map_sub, Finsupp.degree_single, add_sub_cancel_right]) v
  rw [← mul_div_cancel_left₀ f (v.valuation.ne_zero_iff.1 (e.trans_ne exp_ne_zero))]
  exact div_mem (le (by simpa using mul_mem_sections hu (mem_sections_negPart f)))
    (le (sections_mono (sub_le_self _ (negPart_nonneg _)) hu))

theorem exists_generators : ∃ s ⊆ functions K F, s.Finite ∧ adjoin K s = ⊤ := by
  have := ((isFunctionField_iff K F).1 ‹_›).1
  obtain ⟨t, ht⟩ := fg_top K F
  choose s hs mem using fun f => exists_finset_of_mem_adjoin (mem_adjoin hg f)
  exact ⟨⋃ f : t, s f, Set.iUnion_subset (hs ·), Set.toFinite _, top_unique <| ht.ge.trans <| adjoin_le_iff.2
    fun f hf => adjoin.mono _ _ _ (Set.subset_iUnion (fun f : t => (s f : Set F)) ⟨f, hf⟩) (mem f)⟩

end generation
end Horizontal

namespace GaloisCurve
variable [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [CharZero K] {g : ℕ} {G : Type} [Group G]

theorem exists_of_isConstantExtension {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] (C : GaloisCurve K g G)
    {σ : k →+* K} {ε : F →+* C.F} (h : IsConstantExtension σ ε) (hG : ∀ (γ : G) f, ∃ f', ε f' = γ • ε f) :
    ∃ C₀ : GaloisCurve k g G, C₀.MapsTo σ C := by
  let _ : SMul G F := ⟨fun γ f => (hG γ f).choose⟩
  have hε (γ : G) (f : F) : ε (γ • f) = γ • ε f := (hG γ f).choose_spec
  let _ : MulSemiringAction G F :=
    { ε.injective.distribMulAction ε.toAddMonoidHom hε, ε.injective.mulDistribMulAction ε.toMonoidHom hε with }
  have : SMulCommClass G k F := ⟨fun γ c f => ε.injective (by simp [hε, Algebra.smul_def, h.map_const])⟩
  refine ⟨⟨F, fun v γ e => ?_, h.genus_eq ▸ C.genus_eq⟩, ε, h.map_const, hε, h.adjoin_eq⟩
  obtain ⟨w, hw⟩ := h.exists_over v
  refine C.free w γ ((w.ring_smul γ).symm.trans (congrArg _ (h.place_unique (fun f => ?_) hw)))
  rw [w.ring_smul, ← e, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hε, hw]

variable [Finite G]

theorem exists_descent (hg : 2 ≤ g) (C : GaloisCurve K g G) (σ : k →+* K) {ι : Type} (D : ι → Derivation ℤ C.F C.F)
    (hD : ∀ i, KeepsPlaces K (D i)) (hσ : ∀ a : K, (∀ i, D i (algebraMap K C.F a) = 0) ↔ a ∈ Set.range σ) :
    ∃ C₀ : GaloisCurve k g G, C₀.MapsTo σ C := by
  algebraize [σ, (algebraMap K C.F).comp σ]
  obtain ⟨s, hs, finite, top⟩ := Horizontal.exists_generators (K := K) (F := C.F) <| by
    nlinarith [C.genus_eq, Nat.card_pos (α := G)]
  let F₀ := adjoin k (Set.image2 (fun (γ : G) f => γ • f) .univ s)
  have mem (γ : G) {f} (hf : f ∈ s) : γ • f ∈ F₀ := subset_adjoin _ _ (Set.mem_image2_of_mem trivial hf)
  have h : IsConstantExtension σ (algebraMap F₀ C.F) :=
    ⟨fun _ => rfl, top_unique <| top.ge.trans <| adjoin.mono _ _ _ fun f hf => ⟨⟨_, mem 1 hf⟩, one_smul G f⟩⟩
  have zero (i) {f} (hf : f ∈ F₀) : D i f = 0 := by
    induction hf using adjoin_induction with
    | mem f hf =>
      obtain ⟨γ, -, f, hf, rfl⟩ := hf
      exact Horizontal.map_mem_functions (MulSemiringAction.toAlgEquiv K _ γ) (hs hf) _ (hD i)
    | algebraMap c => exact (hσ _).2 ⟨c, rfl⟩ i
    | add _ _ _ _ h h' | mul _ _ _ _ h h' => simp [h, h']
    | inv _ _ h => simp [Derivation.leibniz_inv, h]
  have : IsFunctionField k F₀ := by
    refine (isFunctionField_iff _ _).2 ⟨essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_univ.image2 _ finite)),
      le_antisymm (ciSup_le' fun u => ?_) ?_⟩
    · exact (Horizontal.algebraicIndependent D (fun i c => ⟨_, (hD i).exists_restriction.choose_spec c⟩) (fun c => (hσ c).1)
        (fun i f => zero i f.1.2) (u.2.map' F₀.val.injective)).cardinalMk_le_trdeg.trans
          ((isFunctionField_iff K C.F).1 inferInstance).2.le
    · obtain ⟨x, hx⟩ := h.exists_transcendental
      have : Algebra.Transcendental k F₀ := ⟨x, hx.of_ringHom_of_comp_eq σ _ σ.injective rfl⟩
      exact Cardinal.one_le_iff_pos.2 (trdeg_pos k F₀)
  refine C.exists_of_isConstantExtension h fun γ f => ⟨⟨_, ?_⟩, rfl⟩
  exact (adjoin_le_iff (T := F₀.comap ((MulSemiringAction.toAlgHom K C.F γ).restrictScalars k))).2
    (Set.image2_subset_iff.2 fun γ' _ f hf => show γ • γ' • f ∈ F₀ from mul_smul γ γ' f ▸ mem _ hf) f.2

end GaloisCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
