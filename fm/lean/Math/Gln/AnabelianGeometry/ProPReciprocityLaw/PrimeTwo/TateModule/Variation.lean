import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Set ProP.Family ProP.Count ProP.Index ProP.Index.Continuation
open scoped Matrix Matrix.Norms.Elementwise

def IsMonodromyGroup {g n : ℕ} (N : Subgroup (ℂ ≃+* ℂ)) (Ω : Fin n → Mat g ℂ)
    (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime],
    (∀ γ ∈ Γ, ∃ σ ∈ N, ∀ i, IsTateMatrix σ (Ω i) (Ω i) ((γ i).val.map (Int.cast : ℤ → ℤ_[l]))) ∧
    ∀ σ ∈ N, ∀ a : ℕ, ∃ γ ∈ Γ, ∀ i,
      (tate l (Ω i) σ).map (PadicInt.toZModPow a) = (γ i).val.map Int.cast

def VariationExists : Prop :=
  ∀ m k : ℕ, ∃ C : ℕ, ∀ (D : ℕ) (t : Fin (m + 1) → ℂ) (G : Finset ℂ), 2 ≤ D →
    AlgebraicIndependent ℚ t → G.card ≤ k → (∀ c ∈ G, IsSmall t D c) →
    ∃ σ : ℂ ≃+* ℂ, FixesAlgebraic σ ∧ ∀ (g n : ℕ) (Ω : Fin n → Mat g ℂ),
      (∀ i, IsPeriodMatrix (Ω i) ∧ moduli (Ω i) ⊆ σ '' G) →
      ∃ (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) (X : Type) (_ : TopologicalSpace X)
        (_ : MulAction Γ X) (V : Variation (D ^ (C + 1)) Γ X) (x : X), V.period x = Ω ∧
        IsMonodromyGroup (geometricGalois (σ ∘ t) (σ '' G)) Ω Γ ∧
        ∀ i, (∀ y, V.period y i = Ω i) → IsVarietyOver (Set.range (Fin.tail (σ ∘ t))) (Ω i)

section torsion
variable {g l : ℕ} [Fact l.Prime] {Ω Ω' : Mat g ℂ} {β₀ : Quarter g} {σ : ℂ ≃+* ℂ} {U : GL (Fin (g + g)) ℤ}
  (hU : Transforms U Ω' Ω) (hΩ : IsPeriodMatrix Ω) (h0 : null Ω β₀ ≠ 0)
include hU hΩ h0

theorem isTateMatrix_of_transforms (h : ∀ N m β, σ (torsionRatio Ω β₀ N m β) = torsionRatio Ω' β₀ N m β) :
    IsTateMatrix σ Ω Ω (U.val.map (Int.cast : ℤ → ℤ_[l])) := fun a m m' e => by
  obtain ⟨c, hc⟩ := hU.exists_smul h0 (h (l ^ a) m)
  obtain ⟨d, hd⟩ := Varieties.torsionPoint_congr (N := l ^ a) (m := U.val *ᵥ m) (m' := m') hΩ fun i => by
    simpa [Matrix.mulVec, dotProduct] using (congrFun e i).symm
  exact ⟨c * d, by rw [hc, hd, mul_smul]⟩

theorem map_eq_of_transforms {γ} (hγ : IsTateMatrix (l := l) σ Ω Ω γ) {a : ℕ} (h : ∀ j β,
    σ (torsionRatio Ω β₀ (l ^ (a + 1)) (Pi.single j 1) β) = torsionRatio Ω' β₀ (l ^ (a + 1)) (Pi.single j 1) β) :
    γ.map (PadicInt.toZModPow a) = U.val.map Int.cast := Matrix.ext fun i j => by
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
    congrFun (mulVec_eq_of_carries hΩ hΩ hγ (hU.exists_smul h0 (h j))) i

end torsion

section curve
variable {K Y : Type} [Field K] [Algebra K ℂ] [Countable K] [CharZero K] [TopologicalSpace Y] {p : Y → ℂ}
  {Z G : Finset ℂ} {g n D : ℕ} {v : Fin n → Y → Quarter g → ℂ} {β₀ : Fin n → Quarter g} {q : Y × (Fin n → Mat g ℂ)}
  [ConnectedSpace (periodSurface v q)] (hX : IsUnbranched Z fun x : periodSurface v q => p x.1.1)
  (hτ : IsHolomorphic (fun x : periodSurface v q => p x.1.1) fun x => x.1.2) (h1 : ∀ i y, v i y (β₀ i) = 1)
  [T2Space Y]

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
  refine fun l _ => ⟨fun γ hγ => ?_, fun σ hσ a => ?_⟩
  · lift γ to monodromyGroup v q using hγ
    obtain ⟨σ, hσ⟩ := hX.exists_ringEquiv (x := x) (y := γ⁻¹ • x) hx hx
    refine ⟨σ, (mem_fixingSubgroup_iff _).2 ?_, fun i =>
      isTateMatrix_of_transforms (law (smul_inv_smul γ x) i) (hΩ i) (h0 i) fun N m β => hσ _ (tors i N m β)⟩
    rintro c ((rfl | hc) | hc)
    · exact hσ _ self_mem_algebraicFunctions
    · exact (congrArg σ (val ⟨c, hc⟩)).symm.trans ((hσ _ (he ⟨c, hc⟩)).trans (val ⟨c, hc⟩))
    · exact hσ _ (const_mem_algebraicFunctions hc)
  replace hσ : ∀ c ∈ _, σ c = c := (mem_fixingSubgroup_iff _).1 hσ
  obtain ⟨y, hy, h⟩ := hX.exists_forall_eq_conjugate (x := x) hx (fun c hc => hσ c (.inr hc)) (hσ _ (.inl (.inl rfl)))
    (f := Sum.elim (fun c y => e c y.1.1) fun (j : Fin n × Fin (g + g) × Quarter g) y =>
      torsionRatio (y.1.2 j.1) (β₀ j.1) (l ^ (a + 1)) (Pi.single j.2.1 1) j.2.2)
    (Sum.forall.2 ⟨he, fun j => tors ..⟩)
  obtain ⟨γ, hγ⟩ := exists_smul_eq h1 ((sep y.1.1).2 ⟨hy, fun c =>
    (h (.inl c)).trans ((congrArg σ (val c)).trans (hσ c (.inl (.inr c.2))))⟩)
  refine ⟨γ, γ.2, fun i => map_eq_of_transforms (law hγ i) (hΩ i) (h0 i) (Varieties.isTateMatrix_tate l (hΩ i)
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

end curve

open Polynomial IntermediateField in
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

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
