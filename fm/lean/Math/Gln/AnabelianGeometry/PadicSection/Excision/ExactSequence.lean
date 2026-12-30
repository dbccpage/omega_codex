import Gln.AnabelianGeometry.PadicSection.Excision.Berkovich
import Gln.AnabelianGeometry.PadicSection.Excision.CharacteristicPolynomial

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z W W' : X.Cover} {x₀ : BerkovichPoint X} {l d : ℕ}
  [Fact l.Prime] {γ σ ρ : X.Galois} {y : X.Ω} {P Q : Polynomial ℚ_[l]}

namespace Sequence

theorem eventually_apply_eq (σ : X.Galois) (y : X.Ω) : ∀ᶠ ρ in 𝓝 σ, ρ y = σ y := by
  filter_upwards [((stabilizer_isOpen_of_isIntegral y).preimage (continuous_const_mul σ⁻¹)).mem_nhds
    (x := σ) (by simp)] with ρ h
  exact σ.symm_apply_eq.1 h

theorem apply_eq_of_pow_eq_one (hl : p < l) (hγ : IsProElement l γ) {ζ : X.Ω} (hζ : ζ ^ p = 1) :
    γ ζ = ζ := by
  have hp := (Fact.out : p.Prime).one_lt
  by_cases h1 : ζ = 1
  · simp [h1]
  have prim : IsPrimitiveRoot ζ p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hζ h1)
  obtain ⟨n, hn⟩ := (Tendsto.eventually hγ (eventually_apply_eq 1 ζ)).exists
  have h : (γ ^ (p - 1)) ζ = ζ := by
    rw [← prim.autToPow_spec X.F, map_pow, ZMod.units_pow_card_sub_one_eq_one]
    simp [ZMod.val_one]
  exact (MulAction.period_eq_one_iff (m := γ) (a := ζ)).1 <| Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_of_lt_prime (n := p - 1) (p := l) (by omega) (by omega) Fact.out).pow_left n)
    (MulAction.pow_smul_eq_iff_period_dvd.1 hn) (MulAction.pow_smul_eq_iff_period_dvd.1 h)

theorem smul_mem (hσ : σ ∈ W.fixingSubgroup) : σ • x₀ ∈ pointsOver W x₀.ring :=
  mem_pointsOver_iff.2 ⟨σ, hσ, rfl⟩

theorem exists_relative (hW : W ≤ W') (c : X.cohomology l W') (u : X.Galois → ℚ_[l])
    (hu : ContinuousOn u W.fixingSubgroup)
    (right : ∀ σ ∈ W.fixingSubgroup, ∀ δ ∈ decomposition W x₀.ring, u (σ * δ) = u σ)
    (left : ∀ ρ ∈ W'.fixingSubgroup, ∀ σ ∈ W.fixingSubgroup, u (ρ * σ) = c.1 ρ + u σ) :
    ∃ τ : relativeCohomology l W' (pointsOver W x₀.ring) x₀,
      ∀ σ ∈ W.fixingSubgroup, τ.1 (σ • x₀) = u σ - u 1 := by
  let π (σ : W.fixingSubgroup) : BerkovichPoint X := σ.1 • x₀
  let τ := Function.extend π (fun σ => u σ - u 1) 0
  have hτ (σ : X.Galois) (hσ : σ ∈ W.fixingSubgroup) : τ (σ • x₀) = u σ - u 1 := by
    refine Function.FactorsThrough.extend_apply (f := π) (fun a b h => ?_) 0 ⟨σ, hσ⟩
    have := right a a.2 (a.1⁻¹ * b) (mem_decomposition.2 ⟨(a⁻¹ * b).2, by
      rw [← BerkovichPoint.ring_smul, mul_smul, inv_smul_eq_iff.2 h.symm]⟩)
    simpa using this.symm
  refine ⟨⟨τ, ?_, fun x hx => Function.extend_apply' _ _ _ fun ⟨σ, h⟩ => hx (h ▸ smul_mem σ.2),
    by simpa using hτ 1 (one_mem _), c, c.2, fun ρ hρ x hx => ?_⟩, hτ⟩
  · have : CompactSpace W.fixingSubgroup :=
      isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed W).isCompact
    have q : IsQuotientMap fun σ => (⟨π σ, smul_mem σ.2⟩ : pointsOver W x₀.ring) :=
      .of_surjective_continuous (fun x => by
        obtain ⟨σ, hσ, h⟩ := mem_pointsOver_iff.1 x.2
        exact ⟨⟨σ, hσ⟩, Subtype.ext h⟩) ((continuous_subtype_val.smul continuous_const).subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict, q.continuous_iff]
    exact ((hu.comp_continuous continuous_subtype_val Subtype.prop).sub continuous_const).congr
      fun σ => (hτ σ σ.2).symm
  · obtain ⟨σ, hσ, rfl⟩ := mem_pointsOver_iff.1 hx
    rw [smul_smul, hτ _ (mul_mem (le_iff_fixingSubgroup_le.1 hW hρ) hσ), hτ σ hσ, left ρ hρ σ hσ,
      add_sub_assoc]

theorem relative_ext {τ τ' : relativeCohomology l W' (pointsOver W x₀.ring) x₀}
    (h : ∀ σ ∈ W.fixingSubgroup, τ.1 (σ • x₀) = τ'.1 (σ • x₀)) : τ = τ' := by
  ext x
  by_cases hx : x ∈ pointsOver W x₀.ring
  · obtain ⟨σ, hσ, rfl⟩ := mem_pointsOver_iff.1 hx
    exact h σ hσ
  · rw [τ.2.2.1 x hx, τ'.2.2.1 x hx]

theorem cohomology_ext {c c' : X.cohomology l W} (h : ∀ σ ∈ W.fixingSubgroup, c.1 σ = c'.1 σ) :
    c = c' := by
  ext σ
  by_cases hσ : σ ∈ W.fixingSubgroup
  · exact h σ hσ
  · rw [c.2.2.1 σ hσ, c'.2.2.1 σ hσ]

variable (l W W' x₀) in
theorem exists_forget :
    ∃ f : relativeCohomology l W' (pointsOver W x₀.ring) x₀ →ₗ[ℚ_[l]] X.cohomology l W',
      ∀ τ, ∀ σ ∈ W'.fixingSubgroup, (f τ).1 σ = τ.1 (σ • x₀) ∧
        ∀ x ∈ pointsOver W x₀.ring, τ.1 (σ • x) = (f τ).1 σ + τ.1 x := by
  choose c hc h using fun τ : relativeCohomology l W' (pointsOver W x₀.ring) x₀ => τ.2.2.2.2
  have key τ σ (hσ : σ ∈ W'.fixingSubgroup) : c τ σ = τ.1 (σ • x₀) := by
    rw [h τ σ hσ x₀ fun _ _ hf => hf, τ.2.2.2.1, add_zero]
  exact ⟨⟨⟨fun τ => ⟨c τ, hc τ⟩, fun _ _ => cohomology_ext fun σ hσ => by simp [key _ σ hσ]⟩,
    fun _ _ => cohomology_ext fun σ hσ => by simp [key _ σ hσ]⟩, fun τ σ hσ => ⟨key τ σ hσ, h τ σ hσ⟩⟩

section Kummer
variable (hW : X.geometric ≤ W) (hy : IsSplitKummer W x₀.ring γ y)
include hW hy

theorem exists_apply_eq (hσ : σ ∈ W.fixingSubgroup) :
    ∃ ζ, ζ ^ p = 1 ∧ σ y = ζ * y ∧ ∀ ρ ∈ W.fixingSubgroup, ρ ζ = ζ := by
  have h : (σ y / y) ^ p = 1 := by
    rw [div_pow, ← map_pow, mem_iff_forall_fixed.1 hy.pow_mem σ hσ, div_self (pow_ne_zero _ hy.ne_zero)]
  exact ⟨_, h, (div_mul_cancel₀ _ hy.ne_zero).symm, mem_iff_forall_fixed.1
    (hW (mem_geometric_of_isAlgebraic (isAlgebraic_of_pow_eq_one (NeZero.ne p) h)))⟩

theorem apply_apply (hρ : ρ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup) (hσ : σ ∈ W.fixingSubgroup) :
    ρ (σ y) = σ y := by
  obtain ⟨ζ, -, h, hζ⟩ := exists_apply_eq hW hy hσ
  rw [h, map_mul, hζ ρ (mem_fixingSubgroup_sup_simple.1 hρ).1, (mem_fixingSubgroup_sup_simple.1 hρ).2]

theorem mul_inv_mem (hσ : σ ∈ W.fixingSubgroup) (hρ : ρ ∈ W.fixingSubgroup) (h : σ y = ρ y) :
    σ * ρ⁻¹ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup := by
  obtain ⟨ζ, -, e, hζ⟩ := exists_apply_eq hW hy (inv_mem hρ)
  refine mem_fixingSubgroup_sup_simple.2 ⟨mul_mem hσ (inv_mem hρ), ?_⟩
  rw [AlgEquiv.mul_apply, e, map_mul, hζ σ hσ, h, ← hζ ρ hρ, ← map_mul, ← e]
  exact ρ.apply_symm_apply y

theorem conj_mem (hσ : σ ∈ W.fixingSubgroup) (hρ : ρ ∈ decomposition W x₀.ring) :
    σ * ρ * σ⁻¹ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup :=
  mul_inv_mem hW hy (mul_mem hσ hρ.1) hσ (congrArg σ (hy.split ρ hρ))

theorem conj_apply (hl : p < l) (hγ : IsProElement l γ) (hσ : σ ∈ W.fixingSubgroup) :
    (γ⁻¹ * σ * γ) y = σ y := by
  obtain ⟨ζ, hζ, h, -⟩ := exists_apply_eq hW hy hσ
  refine γ.symm_apply_eq.2 (show σ (γ y) = _ from ?_)
  rw [h, map_mul, apply_eq_of_pow_eq_one hl hγ hζ, ← div_mul_cancel₀ (γ y) hy.ne_zero, map_mul,
    mem_iff_forall_fixed.1 hy.stable σ hσ, h, mul_left_comm]

theorem exists_conjugates : ∃ O : Finset X.Ω, (∀ z, z ∈ O ↔ ∃ σ ∈ W.fixingSubgroup, σ y = z) ∧
    (y ∈ W → O.card = 1) ∧ (y ∉ W → O.card = p) := by
  classical
  by_cases h : y ∈ W
  · refine ⟨{y}, fun z => ?_, by simp, by simp [h]⟩
    rw [Finset.mem_singleton]
    exact ⟨fun e => ⟨1, one_mem _, e.symm⟩, fun ⟨σ, hσ, e⟩ => e ▸ mem_iff_forall_fixed.1 h σ hσ⟩
  obtain ⟨σ, hσ, hne⟩ := not_forall₂.1 (mt mem_iff_forall_fixed.2 h)
  obtain ⟨ζ, hζ, e, fixed⟩ := exists_apply_eq hW hy hσ
  have prim : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hζ fun h1 => hne (by rw [e, h1, one_mul]))
  have pow (i : ℕ) : (σ ^ i) y = ζ ^ i * y := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, fixed _ (pow_mem hσ i), ih]; ring
  refine ⟨(Finset.range p).image (ζ ^ · * y), fun z => ?_, (absurd · h), fun _ => ?_⟩
  · rw [Finset.mem_image]
    refine ⟨fun ⟨i, _, hi⟩ => ⟨σ ^ i, pow_mem hσ i, (pow i).trans hi⟩, ?_⟩
    rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨ξ, hξ, e', -⟩ := exists_apply_eq hW hy hρ
    obtain ⟨i, hi, rfl⟩ := prim.eq_pow_of_pow_eq_one hξ
    exact ⟨i, Finset.mem_range.2 hi, e'.symm⟩
  · rw [Finset.card_image_of_injOn (prim.injOn_pow_mul hy.ne_zero), Finset.card_range]

theorem exists_relative_of_function (a : X.Ω → ℚ_[l]) :
    ∃ τ : relativeCohomology l (W ⊔ X.F⟮y⟯) (pointsOver W x₀.ring) x₀,
      ∀ σ ∈ W.fixingSubgroup, τ.1 (σ • x₀) = a (σ y) - a y :=
  exists_relative le_sup_left 0 (fun σ => a (σ y))
    (((IsLocallyConstant.iff_eventually_eq _).2 (eventually_apply_eq · y)).comp a).continuous.continuousOn
    (fun σ _ δ hδ => by simp [hy.split δ hδ]) fun ρ hρ σ hσ => by simp [apply_apply hW hy hρ hσ]

theorem exists_relative_of_eq_zero (c : X.cohomology l (W ⊔ X.F⟮y⟯))
    (hc : ∀ σ ∈ W.fixingSubgroup, ∀ δ ∈ decomposition W x₀.ring, c.1 (σ * δ * σ⁻¹) = 0) :
    ∃ τ : relativeCohomology l (W ⊔ X.F⟮y⟯) (pointsOver W x₀.ring) x₀,
      ∀ σ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup, τ.1 (σ • x₀) = c.1 σ := by
  choose! r hr hry using fun z (h : ∃ σ ∈ W.fixingSubgroup, σ y = z) => h
  have mem σ (hσ : σ ∈ W.fixingSubgroup) : σ * (r (σ y))⁻¹ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup :=
    mul_inv_mem hW hy hσ (hr _ ⟨σ, hσ, rfl⟩) (hry _ ⟨σ, hσ, rfl⟩).symm
  let u (σ : X.Galois) := c.1 (σ * (r (σ y))⁻¹)
  have left ρ (hρ : ρ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup) σ (hσ : σ ∈ W.fixingSubgroup) :
      u (ρ * σ) = c.1 ρ + u σ := by
    simp only [u, AlgEquiv.mul_apply, apply_apply hW hy hρ hσ, mul_assoc]
    exact c.2.2.2.1 _ hρ _ (mem σ hσ)
  have cont : Continuous fun σ : X.Galois => σ * (r (σ y))⁻¹ := continuous_id.mul
    (((IsLocallyConstant.iff_eventually_eq _).2 (eventually_apply_eq · y)).comp r).continuous.inv
  obtain ⟨τ, hτ⟩ := exists_relative (x₀ := x₀) le_sup_left c u (c.2.1.comp cont.continuousOn mem)
    (fun σ hσ δ hδ => by simpa [hc σ hσ δ hδ] using left _ (conj_mem hW hy hσ hδ) σ hσ) left
  exact ⟨τ, fun σ hσ => by
    rw [hτ σ (mem_fixingSubgroup_sup_simple.1 hσ).1, sub_eq_iff_eq_add, ← left σ hσ 1 (one_mem _), mul_one]⟩

end Kummer
end Sequence

open Sequence in
theorem exists_hasRelativeCharpoly (hl : p < l) (hγ : γ ∈ decomposition Z x₀.ring)
    (hpro : IsProElement l γ) (hy : IsSplitKummer (Z ⊔ X.geometric) x₀.ring γ y)
    (hQ : Annihilates (decomposition (Z ⊔ X.geometric) x₀.ring) γ d Q)
    (hP : X.HasCharpoly l (Z ⊔ X.geometric ⊔ X.F⟮y⟯) γ P) (hd : P.natDegree ≤ d) :
    ∃ R b : Polynomial ℚ_[l], b.Monic ∧ b ∣ Q ^ d ∧
      HasRelativeCharpoly (Z ⊔ X.geometric ⊔ X.F⟮y⟯) (pointsOver (Z ⊔ X.geometric) x₀.ring) x₀ γ R ∧
      (y ∈ Z ⊔ X.geometric → R * b = P) ∧
      (y ∉ Z ⊔ X.geometric → R * b = (.X - 1) ^ (p - 1) * P) := by
  classical
  have hW : X.geometric ≤ Z ⊔ X.geometric := le_sup_right
  have hV (x : BerkovichPoint X) := smul_mem_pointsOver_of_smul_eq (x := x) (inv_mem hγ).1 (inv_mem hγ).2
  have conj σ (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup) :
      γ⁻¹ * σ * γ ∈ (Z ⊔ X.geometric).fixingSubgroup := by
    rw [mem_fixingSubgroup_sup] at hσ ⊢
    exact ⟨mul_mem (mul_mem (inv_mem hγ).1 hσ.1) hγ.1, Subgroup.Normal.conj_mem' inferInstance _ hσ.2 γ⟩
  generalize Z ⊔ X.geometric = W at *
  have conj' σ (hσ : σ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup) : γ⁻¹ * σ * γ ∈ (W ⊔ X.F⟮y⟯).fixingSubgroup := by
    rw [mem_fixingSubgroup_sup_simple] at hσ ⊢
    exact ⟨conj σ hσ.1, (conj_apply hW hy hl hpro hσ.1).trans hσ.2⟩
  have hx : γ • x₀ = x₀ := BerkovichPoint.ring_injective ((x₀.ring_smul γ).trans hγ.2)
  obtain ⟨_, T, hT, rfl⟩ := hP
  rw [LinearMap.charpoly_natDegree] at hd
  obtain ⟨f, hf⟩ := exists_forget W (W ⊔ X.F⟮y⟯) x₀ l
  obtain ⟨S, hS⟩ : ∃ S : Module.End ℚ_[l] (relativeCohomology l (W ⊔ X.F⟮y⟯) (pointsOver W x₀.ring) x₀),
      ∀ τ x, (S τ).1 x = τ.1 (γ⁻¹ • x) := by
    refine ⟨(LinearMap.funLeft _ _ (γ⁻¹ • ·)).restrict fun τ hτ => ⟨?_, fun x h => hτ.2.1 _ (mt (hV x).1 h),
      (congrArg τ (inv_smul_eq_iff.2 hx.symm)).trans hτ.2.2.1, _, (T (f ⟨τ, hτ⟩)).2, fun σ hσ x h => ?_⟩,
      fun _ _ => rfl⟩
    · exact hτ.1.comp (continuous_const_smul γ⁻¹).continuousOn fun x => (hV x).2
    · simpa [hT, mul_smul] using (hf ⟨τ, hτ⟩ _ (conj' σ hσ)).2 _ ((hV x).2 h)
  have hS' τ (σ : X.Galois) : (S τ).1 (σ • x₀) = τ.1 ((γ⁻¹ * σ * γ) • x₀) := by
    rw [hS, mul_smul, hx, mul_smul]
  have ker τ (hτ : f τ = 0) {σ ρ} (hσ : σ ∈ W.fixingSubgroup) (hρ : ρ ∈ W.fixingSubgroup)
      (h : σ y = ρ y) : τ.1 (σ • x₀) = τ.1 (ρ • x₀) := by
    simpa [hτ, mul_smul] using (hf τ _ (mul_inv_mem hW hy hσ hρ h)).2 _ (Sequence.smul_mem hρ)
  obtain ⟨O, hO, card₁, card₂⟩ := exists_conjugates hW hy
  choose r hr hry using fun z : O.erase y => (hO z).1 (Finset.mem_of_mem_erase z.2)
  have e : f.ker ≃ₗ[ℚ_[l]] (O.erase y → ℚ_[l]) := by
    refine .ofBijective ⟨⟨fun τ z => τ.1.1 (r z • x₀), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      ⟨(injective_iff_map_eq_zero _).2 fun τ h => Subtype.ext (relative_ext fun σ hσ => ?_), fun a => ?_⟩
    · by_cases h1 : σ y = y
      · exact (ker τ τ.2 hσ (one_mem _) h1).trans τ.1.2.2.2.1
      · let z : O.erase y := ⟨σ y, Finset.mem_erase.2 ⟨h1, (hO _).2 ⟨σ, hσ, rfl⟩⟩⟩
        exact (ker τ τ.2 hσ (hr z) (hry z).symm).trans (congrFun h z)
    · obtain ⟨τ, hτ⟩ := exists_relative_of_function hW hy fun z =>
        if h : z ∈ O.erase y then a ⟨z, h⟩ else 0
      refine ⟨⟨τ, cohomology_ext fun σ hσ => ?_⟩, funext fun z => (hτ _ (hr z)).trans ?_⟩
      · rw [(hf τ σ hσ).1, hτ σ (mem_fixingSubgroup_sup_simple.1 hσ).1, (mem_fixingSubgroup_sup_simple.1 hσ).2, sub_self]
        rfl
      · simp only [hry, z.2, Finset.notMem_erase, ↓reduceDIte, sub_zero]
  have := e.symm.finiteDimensional
  have coker c : Polynomial.aeval T Q c ∈ f.range := by
    refine (exists_relative_of_eq_zero hW hy (Polynomial.aeval T Q c) fun σ hσ => ?_).imp
      fun τ hτ => cohomology_ext fun σ hσ => (hf τ σ hσ).1.trans (hτ σ hσ)
    refine hQ _ T ⟨⟨fun c δ => c.1 (σ * δ * σ⁻¹), fun _ _ => rfl⟩, fun _ _ => rfl⟩ hd
      (fun c => ⟨c.2.1.comp (by fun_prop) fun δ => conj_mem hW hy hσ, fun δ hδ δ' hδ' => ?_⟩)
      (fun c δ hδ => ?_) c
    · simpa using c.2.2.2.1 _ (conj_mem hW hy hσ hδ) _ (conj_mem hW hy hσ hδ')
    · have h := mul_inv_mem hW hy (conj σ hσ) hσ (conj_apply hW hy hl hpro hσ)
      have h₁ := c.2.2.2.1 _ (conj' _ (conj_mem hW hy hσ hδ)) _ h
      have h₂ := c.2.2.2.1 _ h _ (conj_mem hW hy hσ (ρ := γ⁻¹ * δ * γ)
        ⟨conj δ hδ.1, mul_mem (mul_mem (inv_mem hγ).2 hδ.2) hγ.2⟩)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hT, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel_left] at h₁ h₂ ⊢
      linear_combination h₂ - h₁
  obtain ⟨fin, b, hb, hbQ, h⟩ := exists_charpoly_mul_eq (S := S) f
    (fun τ => cohomology_ext fun σ hσ => by rw [(hf _ σ hσ).1, hT, (hf τ _ (conj' σ hσ)).1, hS'])
    (fun τ hτ => relative_ext fun σ hσ =>
      (hS' τ σ).trans (ker τ hτ (conj σ hσ) hσ (conj_apply hW hy hl hpro hσ))) coker
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Finset.card_erase_of_mem ((hO y).2 ⟨1, one_mem _, rfl⟩)] at h
  exact ⟨_, b, hb, hbQ.trans (pow_dvd_pow Q hd), ⟨fin, S, hS, rfl⟩,
    fun hy => by simpa [card₁ hy] using h, fun hy => by rwa [card₂ hy] at h⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
