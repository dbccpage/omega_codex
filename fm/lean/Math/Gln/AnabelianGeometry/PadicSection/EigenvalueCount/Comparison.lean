import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Statements
import Gln.AnabelianGeometry.PadicSection.Basic.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open SectionsAndComplements.FunctionField₂ Filter Topology Polynomial Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {l : ℕ} {S K Z₀ Z Z' : X.Cover}
  {y : ValuationSubring X.Ω → X.Ω} {z v η : ValuationSubring X.Ω}

def proLApproximants (l : ℕ) (A : Set (ValuationSubring X.Ω)) (δ : X.Galois) : Set X.Galois :=
  {γ | IsProElement l γ ∧ SameOnConstants X γ δ ∧ ∃ η ∈ A, IsPlace X.k η ∧ γ • η = η}

theorem isProElement_galois_pow {γ : X.Galois} (h : IsProElement l γ) (n : ℕ) :
    IsProElement l (γ ^ n) := by
  simpa only [IsProElement, one_pow, pow_right_comm γ n] using Tendsto.pow h n

theorem pow_mem_closure_proLApproximants {A : Set (ValuationSubring X.Ω)} {δ : X.Galois}
    (h : δ ∈ closure (proLApproximants l A δ)) (n : ℕ) :
    δ ^ n ∈ closure (proLApproximants l A (δ ^ n)) := by
  refine map_mem_closure (f := (· ^ n)) (continuous_pow n) h ?_
  rintro γ ⟨hγ, hc, η, hA, hη, hfix⟩
  refine ⟨isProElement_galois_pow hγ n, restrictConstants_eq_iff.1 ?_, η, hA, hη,
    (MulAction.stabilizer X.Galois η).pow_mem hfix n⟩
  rw [map_pow, map_pow, restrictConstants_eq_iff.2 hc]

theorem notMem_universalCover_of_family (hy : X.IsConvolutionFamily z Z₀ y) (hη : IsPlace X.k η) :
    y η ∉ X.universalCover := by
  intro h
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm, hd, -⟩ := hy.divisor η hη η hη
  obtain ⟨n, hn⟩ := exists_hasOrder hη h (ne_zero_pow hp.ne_zero (hm.ne_zero hη))
  obtain rfl := hm.unique (hn.pow p) hη
  exact hp.not_dvd_one (mod_cast (dvd_sub_right (dvd_mul_right _ n)).1 (hd (mem_fibre_self _ _)))

variable [Fact l.Prime]

theorem eq_of_hasCharpoly {γ : X.Galois} {P Q : ℚ_[l][X]} (hP : X.HasCharpoly l Z γ P)
    (hQ : X.HasCharpoly l Z γ Q) : P = Q := by
  obtain ⟨_, T, hT, rfl⟩ := hP
  obtain ⟨_, U, hU, rfl⟩ := hQ
  congr 1
  ext c σ
  rw [hT, hU]

theorem ne_zero_of_hasCharpoly {γ : X.Galois} {P : ℚ_[l][X]} (hP : X.HasCharpoly l Z γ P) : P ≠ 0 := by
  obtain ⟨_, T, -, rfl⟩ := hP
  exact T.charpoly_monic.ne_zero

structure IsConvolutionCharpoly (y : ValuationSubring X.Ω → X.Ω) (Z : X.Cover)
    (Q : K.fixingSubgroup → ℚ_[l][X]) : Prop where
  ne_zero : ∀ δ, Q δ ≠ 0
  natDegree_le : ∃ d, ∀ δ, (Q δ).natDegree ≤ d
  continuous : ∀ x, Continuous fun δ => (Q δ).eval x
  hasCharpoly : ∀ (η : ValuationSubring X.Ω) (δ : K.fixingSubgroup) (γ : X.Galois),
    IsPlace X.k η → δ.1 • η = η → IsProElement l δ.1 → γ ∈ Z.fixingSubgroup → IsProElement l γ →
    SameOnConstants X γ δ → ∃ P, X.HasCharpoly l (Z ⊔ X.geometric) γ P ∧
      X.HasCharpoly l (Z ⊔ X.geometric ⊔ X.F⟮y η⟯) γ (P * Q δ)

theorem exists_isConvolutionCharpoly (hy : X.IsConvolutionFamily z Z₀ y) (hl : l ≡ 1 [MOD p])
    (h₀ : Z₀ ≤ Z) (hZ : X.IsEtale Z) (hK : Z ⊓ X.geometric = K) {L : Filter K.fixingSubgroup}
    (h : ∀ R : X.TwistedLocalSystem l K z, ∀ᶠ δ in L, p ∣ (R.ρ δ).charpoly.rootMultiplicity 1) :
    ∃ Q : K.fixingSubgroup → ℚ_[l][X], IsConvolutionCharpoly y Z Q ∧
      ∀ᶠ δ in L, p ∣ (Q δ).rootMultiplicity 1 := by
  classical
  subst hK
  obtain ⟨m, R, hR⟩ := hy.cohomology l Z hl h₀ hZ
  have hne (δ) : ∏ i, ((R i).ρ δ).charpoly ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (Matrix.charpoly_monic _).ne_zero
  refine ⟨fun δ => ∏ i, ((R i).ρ δ).charpoly,
    ⟨hne, ⟨∑ i, (R i).rank, fun δ => (natDegree_prod_le _ _).trans (by simp)⟩, fun x => ?_, hR⟩, ?_⟩
  · simp only [eval_prod, Matrix.eval_charpoly]
    exact continuous_finsetProd _ fun i _ => (continuous_const.sub (R i).continuous).matrix_det
  · filter_upwards [eventually_all.2 fun i => h (R i)] with δ hδ
    rw [← count_roots, roots_prod _ _ (hne δ), Multiset.count_bind]
    exact Finset.dvd_sum fun i _ => by simpa only [count_roots] using hδ i

theorem rootMultiplicity_of_excision {P P' b b' : ℚ_[l][X]} {n : ℕ} (hP' : P' ≠ 0)
    (hb : b.eval 1 ≠ 0) (hb' : b'.eval 1 ≠ 0) (h : P' * b = (.X - 1) ^ n * P ^ 2 * b') :
    P'.rootMultiplicity 1 = n + 2 * P.rootMultiplicity 1 := by
  have h₁ : P' * b ≠ 0 := mul_ne_zero hP' (by rintro rfl; simp at hb)
  rw [sq, ← C_1] at h
  have h₂ := h ▸ h₁
  have h₃ := left_ne_zero_of_mul h₂
  have := congrArg (rootMultiplicity 1) h
  rw [rootMultiplicity_mul h₁, rootMultiplicity_mul h₂, rootMultiplicity_mul h₃,
    rootMultiplicity_mul (right_ne_zero_of_mul h₃), rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero hb, rootMultiplicity_eq_zero hb'] at this
  omega

theorem rootMultiplicity_of_mem_closure {Q Q' : K.fixingSubgroup → ℚ_[l][X]} {δ : K.fixingSubgroup}
    {γ : X.Galois} {T : Finset X.Ω} (hy : X.IsConvolutionFamily z Z₀ y) (hl : l ≡ 1 [MOD p])
    (h₀ : Z₀ ≤ Z) (hZ : Z ≤ Z') (hZ' : X.IsEtale Z') (hK : K ≤ X.geometric) (hv : X.IsPadic v)
    (hT : ∀ t ∈ T, t ∈ v) (hE : X.ExcisionFormula Z Z' v) (hQ : IsConvolutionCharpoly y Z Q)
    (hQ' : IsConvolutionCharpoly y Z' Q') (hγ' : γ ∈ Z'.fixingSubgroup) (hγl : IsProElement l γ)
    (hγδ : SameOnConstants X γ δ) (hγv : γ • v = v) (hn : X.IsNoninertial δ)
    (hδ : δ.1 ∈ closure (proLApproximants l {η | SplitsOver X Z₀ T (y η)} δ)) :
    (Q' δ).rootMultiplicity 1 = p - 1 + 2 * (Q δ).rootMultiplicity 1 := by
  have hγ := IntermediateField.fixingSubgroup_antitone hZ hγ'
  have hle := sup_le_sup_right h₀ X.geometric
  have hγn : X.IsNoninertial γ := by
    obtain ⟨n, ζ, hn, hζ, h⟩ := hn
    exact ⟨n, ζ, hn, hζ, hγδ ζ (isAlgebraic_of_pow_eq_one (by rintro rfl; simp at hn) hζ) ▸ h⟩
  have same {ε} (h : SameOnConstants X ε δ) : SameOnConstants X γ ε :=
    fun a ha => (hγδ a ha).trans (h a ha).symm
  replace hδ : δ ∈ closure (Subtype.val ⁻¹' proLApproximants l {η | SplitsOver X Z₀ T (y η)} δ) := by
    refine closure_subtype.2 (closure_mono ?_ hδ)
    exact fun ε hε => ⟨⟨ε, fun f => (eqOn_geometric hε.2.1 (hK f.2)).trans (δ.2 f)⟩, hε, rfl⟩
  obtain ⟨ε, hεl, hεδ, η, -, hη, hεη⟩ := Set.Nonempty.of_closure ⟨δ, hδ⟩
  obtain ⟨P, hP, -⟩ := hQ.hasCharpoly η ε γ hη hεη hεl hγ hγl (same hεδ)
  obtain ⟨P', hP', -⟩ := hQ'.hasCharpoly η ε γ hη hεη hεl hγ' hγl (same hεδ)
  obtain ⟨d, hd⟩ := hQ.natDegree_le
  obtain ⟨d', hd'⟩ := hQ'.natDegree_le
  obtain ⟨B, hB, hE⟩ := hE l γ (P.natDegree + d + (P'.natDegree + d')) hl hγ' hγl hγn hγv
  have old : P'.rootMultiplicity 1 = 0 + 2 * P.rootMultiplicity 1 := by
    obtain ⟨b, hb, b', hb', h, -⟩ := hE 1 P P' one_ne_zero (by simp) (by simp) (by simp)
      (by simpa using hP) (by simpa using hP') (by omega) (by omega)
    exact rootMultiplicity_of_excision (ne_zero_of_hasCharpoly hP') (hB b hb) (hB b' hb')
      (by simpa using h (one_mem _))
  have limit : δ ∈ ⋃ b ∈ B, ⋃ b' ∈ B, ⋂ x : ℚ_[l], {ε : K.fixingSubgroup |
      (P' * Q' ε * b).eval x = ((Polynomial.X - 1) ^ (p - 1) * (P * Q ε) ^ 2 * b').eval x} := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun b _ => isClosed_biUnion_finset fun b' _ =>
      isClosed_iInter fun x => ?_) hδ
    · rintro ε ⟨hεl, hεδ, η, hs, hη, hεη⟩
      obtain ⟨P₁, h₁, hW⟩ := hQ.hasCharpoly η ε γ hη hεη hεl hγ hγl (same hεδ)
      obtain ⟨P₂, h₂, hW'⟩ := hQ'.hasCharpoly η ε γ hη hεη hεl hγ' hγl (same hεδ)
      obtain rfl := eq_of_hasCharpoly hP h₁
      obtain rfl := eq_of_hasCharpoly hP' h₂
      have hram := notMem_universalCover_of_family hy hη
      have hγη : γ • η ∈ X.fibre X.geometric η := by
        refine mem_fibre_iff_smul.2 ⟨γ * ε.1⁻¹, restrictConstants_eq_one.1 ?_, ?_⟩
        · rw [map_mul, map_inv, restrictConstants_eq_iff.2 (same hεδ), mul_inv_cancel]
        · rw [mul_smul, inv_smul_eq_iff.2 hεη.symm]
      obtain ⟨b, hb, b', hb', -, h⟩ := hE (y η) _ _ (fun h => hram (h ▸ zero_mem _))
        (hle (hy.pow_mem η hη))
        (hle (hy.equivariant η hη γ (IntermediateField.fixingSubgroup_antitone h₀ hγ) hγη))
        (fun σ hσ => hs v hv hT σ (IntermediateField.fixingSubgroup_antitone hle hσ)) hW hW'
        (natDegree_mul_le.trans (by have := hd ε; omega))
        (natDegree_mul_le.trans (by have := hd' ε; omega))
      specialize h fun h => hram (sup_le (hZ.trans hZ'.le) X.geometric_le_universalCover h)
      simp only [Set.mem_iUnion, Set.mem_iInter]
      exact ⟨b, hb, b', hb', fun x => congrArg (eval x) h⟩
    · simp only [eval_mul, eval_pow]
      exact isClosed_eq (((hQ'.continuous x).const_mul _).mul_const _)
        (((((hQ.continuous x).const_mul _).pow 2).const_mul _).mul_const _)
  simp only [Set.mem_iUnion, Set.mem_iInter] at limit
  obtain ⟨b, hb, b', hb', h⟩ := limit
  have hne := mul_ne_zero (ne_zero_of_hasCharpoly hP') (hQ'.ne_zero δ)
  have new := rootMultiplicity_of_excision hne (hB b hb) (hB b' hb') (Polynomial.funext h)
  rw [rootMultiplicity_mul hne,
    rootMultiplicity_mul (mul_ne_zero (ne_zero_of_hasCharpoly hP) (hQ.ne_zero δ))] at new
  omega

end MainClauses.AnabelianReciprocity.PadicSection.Count
