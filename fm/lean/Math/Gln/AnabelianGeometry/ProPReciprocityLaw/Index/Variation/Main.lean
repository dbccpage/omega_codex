import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Curve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Monodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Punctures
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Torsion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Set Family ProP.Count
open scoped Matrix.Norms.Elementwise

namespace Continuation
variable {K Y : Type} [Field K] [Algebra K ℂ] [Countable K] [CharZero K] [TopologicalSpace Y] {p : Y → ℂ}
  {Z G : Finset ℂ} {g n D : ℕ} {v : Fin n → Y → Quarter g → ℂ} {β₀ : Fin n → Quarter g} {q : Y × (Fin n → Mat g ℂ)}
  [ConnectedSpace (periodSurface v q)] (hX : IsUnbranched Z fun x : periodSurface v q => p x.1.1)
  (hτ : IsHolomorphic (fun x : periodSurface v q => p x.1.1) fun x => x.1.2) (h1 : ∀ i y, v i y (β₀ i) = 1)
  [T2Space Y]

def variation (hZ : IsSpread D Z) (hD : ∀ z, {y | p y = z}.encard ≤ D) :
    Variation D (monodromyGroup v q) (periodSurface v q) where
  punctures := Z
  __ := hZ
  proj x := ⟨p x.1.1, hX.notMem x⟩
  isCoveringMap := hX.isCoveringMap
  connectedSpace := ‹_›
  continuous_smul γ := ((continuousOn_deck γ.2.1).comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  proj_smul _ _ := rfl
  exists_finset z := by
    classical
    obtain ⟨fin, le⟩ := encard_le_coe_iff_finite_ncard_le.1 (hD z)
    let π (x : periodSurface v q) := x.1.1
    refine ⟨fin.toFinset.image π.invFun, Finset.card_image_le.trans (ncard_eq_toFinset_card _ fin ▸ le), ?_⟩
    rintro x rfl
    obtain ⟨γ, e⟩ := exists_smul_eq h1 (Function.invFun_eq (f := π) ⟨x, rfl⟩).symm
    exact ⟨γ, Finset.mem_image.2 ⟨π x, fin.mem_toFinset.2 rfl, e.symm⟩⟩
  period x := x.1.2
  isPeriodMatrix x i := (mem_periodSet x.2 i).1
  differentiableOn _ _ _ h i a b :=
    (((hτ.apply i).comp fun _ => analyticAt_entry a b).analyticOnNhd h.2).differentiableOn
  symplectic _ h i := (h.1 i).1
  isHom γ x i := (moebius_spec (γ.2.1 i).1 (mem_periodSet x.2 i).1).2

include hX hτ h1 in
theorem isMonodromyGroup (hv : ∀ i β, (v i · β) ∈ algebraicFunctions K p) (x : periodSurface v q)
    (hx : Transcendental K (p x.1.1)) {e : G → Y → ℂ} (he : ∀ c, e c ∈ algebraicFunctions K p)
    (sep : ∀ y, y = x.1.1 ↔ p y = p x.1.1 ∧ ∀ c, e c y = c) (hG : ∀ i, moduli (x.1.2 i) ⊆ G) :
    IsMonodromyGroup (fixingSubgroup _ (insert (p x.1.1) (G : Set ℂ) ∪ {c | IsAlgebraic K c})) x.1.2
      (monodromyGroup v q) := by
  have tors (i) := torsionRatio_mem (hτ.apply i) (fun y => h1 i y.1.1) (fun y => mem_periodSet y.2 i)
    fun y β => (hv i β).2 y.1.1
  replace he (c) := comp_mem_algebraicFunctions (N := periodSurface v q) (he c) continuous_subtype_val.fst
  have val := ((sep _).1 rfl).2
  have hΩ (i) := (mem_periodSet x.2 i).1
  have h0 (i) := null_ne_zero_of_mem (h1 i _) (mem_periodSet x.2 i)
  have law {γ : monodromyGroup v q} {y} (h : γ • y = x) (i) : Transforms (γ.1 i) (y.1.2 i) (x.1.2 i) :=
    h ▸ (γ.2.1 i).2 _ (mem_periodSet y.2 i).1
  refine fun l _ hl => ⟨fun γ hγ => ?_, fun σ hσ a => ?_⟩
  · lift γ to monodromyGroup v q using hγ
    obtain ⟨σ, hσ⟩ := hX.exists_ringEquiv (x := x) (y := γ⁻¹ • x) hx hx
    refine ⟨σ, (mem_fixingSubgroup_iff _).2 ?_, fun i =>
      (law (smul_inv_smul γ x) i).isTateMatrix (hΩ i) (h0 i) hl fun N m β => hσ _ (tors i N m β)⟩
    rintro c ((rfl | hc) | hc)
    · exact hσ _ self_mem_algebraicFunctions
    · exact (congrArg σ (val ⟨c, hc⟩)).symm.trans ((hσ _ (he ⟨c, hc⟩)).trans (val ⟨c, hc⟩))
    · exact hσ _ (const_mem_algebraicFunctions hc)
  replace hσ : ∀ c ∈ _, σ c = c := (mem_fixingSubgroup_iff _).1 hσ
  obtain ⟨y, hy, h⟩ := hX.exists_forall_eq_conjugate (x := x) hx (fun c hc => hσ c (.inr hc)) (hσ _ (.inl (.inl rfl)))
    (f := Sum.elim (fun c y => e c y.1.1) fun (j : Fin n × Fin (g + g) × Quarter g) y =>
      torsionRatio (y.1.2 j.1) (β₀ j.1) (l ^ a) (Pi.single j.2.1 1) j.2.2)
    (Sum.forall.2 ⟨he, fun j => tors ..⟩)
  obtain ⟨γ, hγ⟩ := exists_smul_eq h1 ((sep y.1.1).2 ⟨hy, fun c =>
    (h (.inl c)).trans ((congrArg σ (val c)).trans (hσ c (.inl (.inr c.2))))⟩)
  refine ⟨γ, γ.2, fun i => (law hγ i).map_toZModPow (hΩ i) (h0 i) hl (Varieties.isTateMatrix_tate l (hΩ i)
    ⟨fun ζ hζ => hσ ζ (.inr (IsAlgebraic.of_pow (n := 32) (by norm_num) (hζ ▸ isAlgebraic_one))),
      σ (null (x.1.2 i) (β₀ i)) / null (x.1.2 i) (β₀ i), funext fun β => ?_⟩) fun j β => (h (.inr (i, j, β))).symm⟩
  have := hσ _ (.inl (.inr (hG i ⟨β, β₀ i, rfl⟩)))
  rwa [map_div₀, div_eq_iff ((map_ne_zero σ).2 (h0 i)), div_mul_comm] at this

open Polynomial in
theorem exists_variation {Q : K[X][X]} {z₀ : ℂ} {Ω : Fin n → Mat g ℂ} (hZ : IsSpread D Z)
    (hD : Q.natDegree ^ G.card ≤ D) (hz : z₀ ∉ Z) (tr : Transcendental K z₀)
    (hQ : ∀ z ∉ Z, (equationAt Q z).Separable ∧ (equationAt Q z).natDegree = Q.natDegree)
    (hG : ∀ c ∈ G, (equationAt Q z₀).eval c = 0) (hΩ : ∀ i, IsPeriodMatrix (Ω i) ∧ moduli (Ω i) ⊆ G) :
    ∃ (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) (M : Type) (_ : TopologicalSpace M) (_ : MulAction Γ M)
      (V : Variation D Γ M) (x : M), V.period x = Ω ∧
      IsMonodromyGroup (fixingSubgroup _ (insert z₀ (G : Set ℂ) ∪ {c | IsAlgebraic K c})) Ω Γ ∧
      ∀ i, (∀ y, V.period y i = Ω i) → IsPeriodMatrix (Ω i) ∧ ∀ β β', IsAlgebraic K (null (Ω i) β / null (Ω i) β') := by
  obtain ⟨Y, _, _, _, p, e, y₀, hp, card, he, sep⟩ := exists_curve hQ hz hG
  obtain ⟨rfl, val⟩ := (sep _).1 rfl
  choose v β₀ hv h1 mem cone using fun i =>
    hp.exists_nulls tr (hΩ i).1 fun c hc => ⟨_, he ⟨c, (hΩ i).2 hc⟩, val _⟩
  have hA := IsMultivalued.pi fun i =>
    isMultivalued_periodSet hp.continuous (.pi fun β => (hv i β).1) (h1 i) (cone i)
  have hX := hA.isUnbranched hp (fun z => finite_of_encard_le_coe (card z)) (y₀, Ω)
  have hτ := hA.isHolomorphic (y₀, Ω)
  have : ConnectedSpace (periodSurface v (y₀, Ω)) := connectedSpace_surface mem
  let x : periodSurface v (y₀, Ω) := ⟨_, mem_surface mem⟩
  refine ⟨_, _, _, _, variation hX hτ h1 hZ fun z => (card z).trans (Nat.cast_le.2 hD), x, rfl,
    isMonodromyGroup hX hτ h1 hv x tr he sep fun i => (hΩ i).2, fun i h => ⟨(hΩ i).1, fun β β' => ?_⟩⟩
  refine hX.isAlgebraic_of_const (x := x) (f := fun _ => null (Ω i) β / null (Ω i) β')
    ⟨isHolomorphic_self.comp fun _ => analyticAt_const, fun y => ?_⟩ fun _ => rfl
  rw [null_div_null (Ω := Ω i) (h1 i y.1.1) (h y ▸ mem_periodSet y.2 i)]
  exact div_mem ((hv i β).2 _) ((hv i β').2 _)

end Continuation

open Continuation Polynomial IntermediateField in
theorem variationExists : VariationExists := by
  refine fun m k => (exists_spread_equation m k).imp fun E H D t G hD ht hG small => ?_
  obtain ⟨σ, Z, Q, hσ, hZ, deg, hz, root, hQ⟩ := H D t G hD ht hG small
  refine ⟨σ, hσ, fun g n Ω hΩ => ?_⟩
  let K := adjoin ℚ (range (Fin.tail (σ ∘ t)))
  have : Countable K := Cardinal.mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have tr : Transcendental K (σ (t 0)) := by
    have := (ht.map' (f := σ.toRingHom.toRatAlgHom) σ.injective).transcendental_adjoin (s := range Fin.succ)
      (i := 0) (by simp)
    rw [← range_comp] at this
    exact transcendental_adjoin_iff.2 this
  let φ : MvPolynomial (Fin (m + 1)) ℤ →+* K[X] :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) (Matrix.vecCons X fun i => C ⟨_, subset_adjoin ℚ _ ⟨i, rfl⟩⟩)
  have e (z) : equationAt (Q.map φ) z = Q.map (MvPolynomial.aeval (Matrix.vecCons z (Fin.tail (σ ∘ t)))).toRingHom := by
    rw [equationAt, Polynomial.map_map]
    refine congrArg Q.map (MvPolynomial.ringHom_ext' (Subsingleton.elim ..) fun i => ?_)
    induction i using Fin.cases <;> simp [φ]
  simp only [← e] at hQ
  have d : (Q.map φ).natDegree = Q.natDegree := natDegree_map_le.antisymm ((hQ _ hz).2.ge.trans natDegree_map_le)
  rw [← Finset.coe_image] at hΩ ⊢
  refine exists_variation (Q := Q.map φ) hZ (by rwa [d, G.card_image_of_injective σ.injective]) hz tr (by rwa [d])
    (Finset.forall_mem_image.2 fun c hc => ?_) hΩ
  rw [e, Matrix.vecCons, Fin.cons_self_tail, eval_map, root c hc]

end MainClauses.AnabelianReciprocity.ProP.Index
