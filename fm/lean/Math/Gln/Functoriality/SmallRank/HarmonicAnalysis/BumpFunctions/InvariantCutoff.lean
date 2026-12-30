import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ParametricIntegrals
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
section
open Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
theorem cut_gen {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    {Γ : Subgroup H} (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {𝒦 : Subgroup H} (hK : IsCompact (𝒦 : Set H)) (h₀ : H) :
    ∃ χ : H → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ γ ∈ Γ, ∀ x, χ (γ * x) = χ x) ∧ (∀ k ∈ 𝒦, ∀ x, χ (x * k) = χ x) ∧ 0 < χ h₀ ∧
      ∃ Q, IsCompact Q ∧ ∀ x, χ x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q := by
  obtain ⟨b, b1, -, bs, bI⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := h₀)) isClosed_empty (Set.disjoint_empty _)
  set β : H → ℝ := fun x => sSup ((fun k => b (x * k)) '' (𝒦 : Set H)) with hβ
  have bd : ∀ x, BddAbove ((fun k => b (x * k)) '' (𝒦 : Set H)) := fun x => ⟨1, by
    rintro _ ⟨k, -, rfl⟩; exact (bI _).2⟩
  have ne : ∀ x, ((fun k => b (x * k)) '' (𝒦 : Set H)).Nonempty := fun x => ⟨_, 1, 𝒦.one_mem, rfl⟩
  have le : ∀ x, ∀ k ∈ 𝒦, b (x * k) ≤ β x := fun x k hk => le_csSup (bd x) ⟨k, hk, rfl⟩
  have β0 : ∀ x, 0 ≤ β x := fun x => (bI (x * 1)).1.trans (le x 1 𝒦.one_mem)
  have βc : Continuous β := hK.continuous_sSup (f := fun x k => b (x * k)) (by
    show Continuous fun p : H × H => b (p.1 * p.2)
    exact b.continuous.comp (continuous_fst.mul continuous_snd))
  have βr : ∀ k ∈ 𝒦, ∀ x, β (x * k) = β x := fun k hk x => by
    simp only [hβ]
    congr 1
    ext t
    constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨k * l, 𝒦.mul_mem hk hl, by simp [mul_assoc]⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨k⁻¹ * l, 𝒦.mul_mem (𝒦.inv_mem hk) hl, by simp [mul_assoc]⟩
  have βs : ∀ x, β x ≠ 0 → ∃ k ∈ 𝒦, x * k ∈ tsupport b := fun x hx => by
    by_contra hh
    push Not at hh
    refine hx (le_antisymm (csSup_le (ne x) ?_) (β0 x))
    rintro _ ⟨k, hk, rfl⟩
    exact (image_eq_zero_of_notMem_tsupport (hh k hk)).le
  set Q₀ : Set H := tsupport b * 𝒦 with hQ₀
  have Qc : IsCompact Q₀ := bs.isCompact.mul hK
  have βQ : ∀ x, β x ≠ 0 → x ∈ Q₀ := fun x hx => by
    obtain ⟨k, hk, h⟩ := βs x hx
    exact ⟨_, h, k⁻¹, 𝒦.inv_mem hk, by simp⟩
  have fin : ∀ N : Set H, IsCompact N → {γ : Γ | ∃ x ∈ N, β (γ.1 * x) ≠ 0}.Finite := fun N hN => by
    refine ((hΓ _ (Qc.mul hN.inv)).preimage Subtype.val_injective.injOn).subset ?_
    rintro γ ⟨x, hx, h⟩
    exact ⟨⟨_, βQ _ h, x⁻¹, Set.inv_mem_inv.2 hx, by simp⟩, γ.2⟩
  have lf : LocallyFinite fun γ : Γ => Function.support fun x => β (γ.1 * x) := fun x₀ => by
    obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds x₀
    exact ⟨N, hN, (fin N cN).subset fun γ ⟨x, hx, hN'⟩ => ⟨x, hN', hx⟩⟩
  refine ⟨fun x => ∑ᶠ γ : Γ, β (γ.1 * x), continuous_finsum (fun γ => βc.comp (continuous_const.mul continuous_id)) lf,
    fun x => finsum_nonneg fun γ => β0 _, fun γ hγ x => ?_, fun k hk x => ?_, ?_, Q₀, Qc, fun x hx => ?_⟩
  · show ∑ᶠ t : Γ, β (t.1 * (γ * x)) = ∑ᶠ t : Γ, β (t.1 * x)
    rw [← finsum_comp_equiv (Equiv.mulRight (⟨γ, hγ⟩ : Γ)) (f := fun t : Γ => β (t.1 * x))]
    exact finsum_congr fun t => by simp [mul_assoc]
  · show ∑ᶠ t : Γ, β (t.1 * (x * k)) = ∑ᶠ t : Γ, β (t.1 * x)
    simp only [← mul_assoc, βr k hk]
  · have fs : (Function.support fun t : Γ => β (t.1 * h₀)).Finite :=
      (fin {h₀} isCompact_singleton).subset fun t ht => ⟨h₀, rfl, ht⟩
    have h1 := single_le_finsum (1 : Γ) fs (fun t => β0 _)
    have h2 := le h₀ 1 𝒦.one_mem
    have h3 : b (h₀ * 1) = 1 := by simpa using b1 (Set.mem_singleton h₀)
    simp only [OneMemClass.coe_one, one_mul] at h1
    show 0 < ∑ᶠ t : Γ, β (t.1 * h₀)
    linarith
  · have : ∃ t : Γ, β (t.1 * x) ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hx (finsum_eq_zero_of_forall_eq_zero hh)
    obtain ⟨t, ht⟩ := this
    exact ⟨t.1⁻¹, Γ.inv_mem t.2, _, βQ _ ht, by simp⟩
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section P
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def IsPerp (V : Submodule ℂ E) (x ψ : E) : Prop := ψ ∈ Vᗮ ∧ x - ψ ∈ Vᗮᗮ
theorem exists_P (V : Submodule ℂ E) (x : E) : ∃ ψ, IsPerp V x ψ := by
  have : CompleteSpace Vᗮ := (Submodule.isClosed_orthogonal V).completeSpace_coe
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := Vᗮ) x
  exact ⟨y, hy, by rw [e, add_sub_cancel_left]; exact hz⟩
theorem IsPerp.uniq {V : Submodule ℂ E} {x ψ ψ' : E} (h : IsPerp V x ψ) (h' : IsPerp V x ψ') : ψ = ψ' := by
  have a : ψ - ψ' ∈ Vᗮ := sub_mem h.1 h'.1
  have b : ψ - ψ' ∈ Vᗮᗮ := by
    have := sub_mem h'.2 h.2
    simpa using this
  have := (Submodule.mem_orthogonal _ _).1 b _ a
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
theorem IsPerp.add {V : Submodule ℂ E} {x x' ψ ψ' : E} (h : IsPerp V x ψ) (h' : IsPerp V x' ψ') : IsPerp V (x + x') (ψ + ψ') :=
  ⟨add_mem h.1 h'.1, by
    have := add_mem h.2 h'.2
    rwa [show x - ψ + (x' - ψ') = x + x' - (ψ + ψ') by abel] at this⟩
theorem IsPerp.smul {V : Submodule ℂ E} {x ψ : E} (h : IsPerp V x ψ) (c : ℂ) : IsPerp V (c • x) (c • ψ) :=
  ⟨Submodule.smul_mem _ c h.1, by
    have := Submodule.smul_mem _ c h.2
    rwa [smul_sub] at this⟩
theorem isPerp_zero (V : Submodule ℂ E) : IsPerp V 0 0 := ⟨zero_mem _, by simp⟩
theorem isPerp_zero_of_mem {V : Submodule ℂ E} {x : E} (h : x ∈ V) : IsPerp V x 0 :=
  ⟨zero_mem _, by simpa using Submodule.le_orthogonal_orthogonal V h⟩
structure IsAdjointPairPreserving (V : Submodule ℂ E) (A B : E → E) : Prop where
  adj : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ
  mA : ∀ v ∈ V, A v ∈ V
  mB : ∀ v ∈ V, B v ∈ V
theorem IsAdjointPairPreserving.symm {V : Submodule ℂ E} {A B : E → E} (h : IsAdjointPairPreserving V A B) : IsAdjointPairPreserving V B A :=
  ⟨fun x y => by rw [← inner_conj_symm, ← h.adj, inner_conj_symm], h.mB, h.mA⟩
theorem IsAdjointPairPreserving.perp {V : Submodule ℂ E} {A B : E → E} (h : IsAdjointPairPreserving V A B) {w : E} (hw : w ∈ Vᗮ) : A w ∈ Vᗮ :=
  (Submodule.mem_orthogonal' _ _).2 fun u hu => by
    rw [h.adj]
    exact (Submodule.mem_orthogonal' _ _).1 hw _ (h.mB u hu)
theorem IsAdjointPairPreserving.map_mem_orthogonal_orthogonal {V : Submodule ℂ E} {A B : E → E} (h : IsAdjointPairPreserving V A B) {w : E} (hw : w ∈ Vᗮᗮ) : A w ∈ Vᗮᗮ :=
  (Submodule.mem_orthogonal' _ _).2 fun u hu => by
    rw [h.adj]
    exact (Submodule.mem_orthogonal' _ _).1 hw _ (h.symm.perp hu)
theorem IsAdjointPairPreserving.isPerp {V : Submodule ℂ E} {A B : E → E} (h : IsAdjointPairPreserving V A B) (hl : ∀ x y, A (x - y) = A x - A y) {x ψ : E}
    (hproj : IsPerp V x ψ) : IsPerp V (A x) (A ψ) :=
  ⟨h.perp hproj.1, by rw [← hl]; exact h.map_mem_orthogonal_orthogonal hproj.2⟩
end P
section M
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Type} [Fintype J] [DecidableEq J]
abbrev FiniteHilbertPower (J E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J] := PiLp 2 fun _ : J => E
def matOp (M : Matrix J J ℂ) (T : E →L[ℂ] E) (x : FiniteHilbertPower J E) : FiniteHilbertPower J E :=
  WithLp.toLp 2 fun P => ∑ Q, M P Q • T (x Q)
@[simp] theorem mOp_apply (M : Matrix J J ℂ) (T : E →L[ℂ] E) (x : FiniteHilbertPower J E) (P : J) : matOp M T x P = ∑ Q, M P Q • T (x Q) := rfl
theorem inner_hc (x y : FiniteHilbertPower J E) : ⟪x, y⟫_ℂ = ∑ P, ⟪x P, y P⟫_ℂ := PiLp.inner_apply x y
theorem mOp_sub (M : Matrix J J ℂ) (T : E →L[ℂ] E) (x y : FiniteHilbertPower J E) : matOp M T (x - y) = matOp M T x - matOp M T y := by
  ext P
  simp [smul_sub, Finset.sum_sub_distrib]
theorem mOp_adj (M : Matrix J J ℂ) {T T' : E →L[ℂ] E} (h : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ) (x y : FiniteHilbertPower J E) :
    ⟪matOp M T x, y⟫_ℂ = ⟪x, matOp M.conjTranspose T' y⟫_ℂ := by
  simp only [inner_hc, mOp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  simp
end M
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section B
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

abbrev QuotientL2Space : Type := HS (hSig0 g)
abbrev rightTranslateL2 (h : g.H) : QuotientL2Space g →L[ℂ] QuotientL2Space g := π0 (hSig0 g) h
abbrev L2CochainSpace (ι : Type) [Fintype ι] [LinearOrder ι] (g : Glob G Gf) : Type := FiniteHilbertPower (Finset ι) (QuotientL2Space g)
theorem r0_adj (h : g.H) (x y : QuotientL2Space g) : ⟪rightTranslateL2 g h x, y⟫_ℂ = ⟪x, rightTranslateL2 g h⁻¹ y⟫_ℂ := by
  have e := ((lTwoClosureRep (hSig0 g) g.hD).ρ h).inner_map_map x (rightTranslateL2 g h⁻¹ y)
  have e2 : (lTwoClosureRep (hSig0 g) g.hD).ρ h (rightTranslateL2 g h⁻¹ y) = y := by
    show π0 (hSig0 g) h (π0 (hSig0 g) h⁻¹ y) = y
    rw [← π0_mul (hSig0 g) g.hD, mul_inv_cancel, π0_one (hSig0 g) g.hD]
  rw [e2] at e
  exact e
theorem r0_mul (h h' : g.H) (x : QuotientL2Space g) : rightTranslateL2 g (h * h') x = rightTranslateL2 g h (rightTranslateL2 g h' x) := π0_mul (hSig0 g) g.hD h h' x
theorem r0_one (x : QuotientL2Space g) : rightTranslateL2 g 1 x = x := π0_one (hSig0 g) g.hD x
def IsL2ClassOfForm (X : L2CochainSpace ι g) (c : Frm G Gf ι) : Prop :=
  ∀ P, ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = X P ∧ ∀ x, φ.1 x = c (g.e x) P
theorem e_mem {γ : g.H} (h : γ ∈ g.Γ) : g.e γ ∈ latticeImage g := Subgroup.mem_map_of_mem _ h
theorem exists_R0 {c : Frm G Gf ι} (hc : Continuous c) (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (hb : IsBoundedForm₂ c) :
    ∃ X : L2CochainSpace ι g, IsL2ClassOfForm g X c := by
  obtain ⟨C, hC⟩ := hb
  have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have m : ∀ P, (fun x => c (g.e x) P) ∈ C2S g.Γ g.μ g.D ∅ := fun P => by
    have ct : Continuous fun x => c (g.e x) P := (continuous_apply P).comp (hc.comp g.e.continuous)
    refine ⟨ct, fun γ hγ x => ?_, ?_, fun U hU => hU.elim⟩
    · show c (g.e (γ * x)) P = c (g.e x) P
      rw [map_mul, hi _ (e_mem g hγ)]
    · exact MemLp.of_bound ct.aestronglyMeasurable C (.of_forall fun x => (norm_le_pi_norm _ P).trans (hC _))
  exact ⟨WithLp.toLp 2 fun P => jH (hSig0 g) ⟨_, m P⟩, fun P => ⟨⟨_, m P⟩, rfl, fun _ => rfl⟩⟩
theorem IsL2ClassOfForm.uniq {X X' : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (h' : IsL2ClassOfForm g X' c) : X = X' := by
  ext P
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  rw [← a, ← a', show φ = φ' from Subtype.ext (funext fun x => (b x).trans (b' x).symm)]
theorem IsL2ClassOfForm.inj {X : L2CochainSpace ι g} {c c' : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (h' : IsL2ClassOfForm g X c') : c = c' := by
  funext x
  ext P
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  have := hilbertEmbedding_injective (hSig0 g) g.hD (a.trans a'.symm)
  have e := congrFun (congrArg Subtype.val this) (g.e.symm x)
  rw [b, b'] at e
  simpa using e
theorem inner_R0 {X X' : L2CochainSpace ι g} {c c' : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (h' : IsL2ClassOfForm g X' c') : ⟪X', X⟫_ℂ = formInnerProduct₂ g c c' := by
  rw [inner_hc, formInnerProduct₂]
  choose φ a b using h
  choose φ' a' b' using h'
  have i : ∀ P, Integrable (fun x => (φ P).1 x * conj ((φ' P).1 x)) (g.μ.restrict g.D) := fun P =>
    ((φ P).2.2.2.1).integrable_mul ((φ' P).2.2.2.1).star
  rw [integral_finsetSum _ fun P _ => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [← a, ← a', inner_toL2_eq_setIntegral]
    simp only [b, b']
  · refine (i P).congr (.of_forall fun x => ?_)
    simp only [b, b']
theorem R0_mOp {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (M : Matrix (Finset ι) (Finset ι) ℂ) (j : g.H) :
    IsL2ClassOfForm g (matOp M (rightTranslateL2 g j) X) fun x P => ∑ Q, M P Q * c (x * g.e j) Q := by
  intro P
  choose φ a b using h
  refine ⟨∑ Q, M P Q • rtL (hSig0 g) j (φ Q), ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, mOp_apply, ← a]
    exact Finset.sum_congr rfl fun Q _ => by rw [π0_j (hSig0 g) g.hD]
  · rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Q _ => ?_
    show M P Q * (φ Q).1 (x * j) = _
    rw [b, map_mul]
theorem isL2ClassOfForm_rightTranslate {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (j : g.H) :
    IsL2ClassOfForm g (matOp 1 (rightTranslateL2 g j) X) fun x => c (x * g.e j) := by
  have := R0_mOp g h 1 j
  convert this using 2
  funext P
  simp [Matrix.one_apply]
theorem e_j1' (z : G) : g.e (g.j1 z) = (z, 1) := g.e.apply_symm_apply _
theorem e_j2' (s : Gf) : g.e (g.j2 s) = (1, s) := g.e.apply_symm_apply _
def matL (M : Matrix (Finset ι) (Finset ι) ℂ) (j : g.H) : L2CochainSpace ι g →ₗ[ℂ] L2CochainSpace ι g where
  toFun := matOp M (rightTranslateL2 g j)
  map_add' x y := by ext P; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext P; simp [Finset.smul_sum, smul_comm c]
@[simp] theorem matL_apply₂ (M : Matrix (Finset ι) (Finset ι) ℂ) (j : g.H) (x : L2CochainSpace ι g) : matL g M j x = matOp M (rightTranslateL2 g j) x := rfl
theorem inner_matL_left (M : Matrix (Finset ι) (Finset ι) ℂ) (j : g.H) (x y : L2CochainSpace ι g) :
    ⟪matL g M j x, y⟫_ℂ = ⟪x, matL g M.conjTranspose j⁻¹ y⟫_ℂ := mOp_adj M (r0_adj g j) x y
end B
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section C
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

def IsOpenLevelForm (Γ : Subgroup (G × Gf)) (c : Frm G Gf ι) : Prop :=
  ∃ U : Subgroup Gf, IsOpen (U : Set Gf) ∧ Form S Γ (ArithmeticGroupCohomology.Level.triv ℂ U) c
def IsCompactTestForm (Γ : Subgroup (G × Gf)) (c : Frm G Gf ι) : Prop := IsOpenLevelForm S Γ c ∧ HasCompactSupportMod Γ c
def TestFormDifferentialSpan : Submodule ℂ (L2CochainSpace ι g) := Submodule.span ℂ {X | ∃ b, IsCompactTestForm S (latticeImage g) b ∧ IsL2ClassOfForm g X (dExt S b)}
variable {S g}
theorem open_triv (hl : HasCompactOpenSubgroupBasis Gf) {U : Subgroup Gf} (hU : IsOpen (U : Set Gf)) : OpenLev (ArithmeticGroupCohomology.Level.triv ℂ U) := by
  refine ⟨fun u => by show ‖((1 : ℂˣ) : ℂ)‖ = 1; simp, ?_⟩
  obtain ⟨J, a, b, c⟩ := hl _ (hU.mem_nhds U.one_mem)
  exact ⟨J, a, b, c, fun u hu => rfl⟩
theorem form_le {Γ : Subgroup (G × Gf)} {U U' : Subgroup Gf} (h : U' ≤ U) {c : Frm G Gf ι}
    (hc : Form S Γ (ArithmeticGroupCohomology.Level.triv ℂ U) c) : Form S Γ (ArithmeticGroupCohomology.Level.triv ℂ U') c :=
  ⟨⟨hc.1.eqK, hc.1.inv, fun u x => hc.1.lev ⟨u.1, h u.2⟩ x⟩, hc.2⟩
section cl
variable (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf)
include hC hl
theorem IsOpenLevelForm.cont {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (h : IsOpenLevelForm S Γ c) : Continuous c := by
  obtain ⟨U, hU, hc⟩ := h
  exact (hC G A ι κ Gf S hl Γ _).2.2.1 (open_triv hl hU) c ⟨hc.1, fun y => (hc.2 y).cont⟩
theorem IsOpenLevelForm.d {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (h : IsOpenLevelForm S Γ c) : IsOpenLevelForm S Γ (dExt S c) ∧ IsOpenLevelForm S Γ (dCod S c) := by
  obtain ⟨U, hU, hc⟩ := h
  have := (hC G A ι κ Gf S hl Γ _).2.1 c hc
  exact ⟨⟨U, hU, this.1⟩, ⟨U, hU, this.2.1⟩⟩
theorem IsCompactTestForm.d {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (h : IsCompactTestForm S Γ c) : IsCompactTestForm S Γ (dExt S c) ∧ IsCompactTestForm S Γ (dCod S c) := by
  obtain ⟨⟨U, hU, hc⟩, hs⟩ := h
  have := (hC G A ι κ Gf S hl Γ _).2.1 c hc
  have e := this.2.2.2.2.1 hs
  exact ⟨⟨⟨U, hU, this.1⟩, e.1⟩, ⟨⟨U, hU, this.2.1⟩, e.2⟩⟩
theorem dExt_dExt_and_dCod_dCod_eq_zero {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (h : IsOpenLevelForm S Γ c) : dExt S (dExt S c) = 0 ∧ dCod S (dCod S c) = 0 := by
  obtain ⟨U, hU, hc⟩ := h
  have := (hC G A ι κ Gf S hl Γ _).2.1 c hc
  exact ⟨this.2.2.1, this.2.2.2.1⟩
theorem IsCompactTestForm.bdd {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (h : IsCompactTestForm S Γ c) : IsBoundedForm₂ c := by
  obtain ⟨Q, hQ, hs⟩ := h.2
  obtain ⟨U, hU, hc⟩ := h.1
  obtain ⟨C, hC'⟩ := hQ.exists_bound_of_continuousOn (IsOpenLevelForm.cont hC hl h.1).continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases e : c x = 0
  · rw [e, norm_zero]; exact le_max_right _ _
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := hs x e
    rw [hc.1.inv γ hγ q]
    exact (hC' q hq).trans (le_max_left _ _)
theorem inner_dExt_eq_inner_dCod {c c' : Frm G Gf ι} (h : IsOpenLevelForm S (latticeImage g) c) (h' : IsOpenLevelForm S (latticeImage g) c')
    (hs : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') : formInnerProduct₂ g (dExt S c) c' = formInnerProduct₂ g c (dCod S c') := by
  obtain ⟨U, hU, hc⟩ := h
  obtain ⟨U', hU', hc'⟩ := h'
  have o : IsOpen ((U ⊓ U' : Subgroup Gf) : Set Gf) := by
    rw [Subgroup.coe_inf]; exact hU.inter hU'
  exact ((hC G A ι κ Gf S hl (latticeImage g) _).2.2.2 g rfl (open_triv hl o)).1 c c' (form_le inf_le_left hc)
    (form_le inf_le_right hc') hs
theorem IsCompactTestForm.exists_isL2ClassOfForm {c : Frm G Gf ι} (h : IsCompactTestForm S (latticeImage g) c) : ∃ X : L2CochainSpace ι g, IsL2ClassOfForm g X c := by
  obtain ⟨U, hU, hc⟩ := h.1
  exact exists_R0 g (IsOpenLevelForm.cont hC hl h.1) hc.1.inv (IsCompactTestForm.bdd hC hl h)
end cl
theorem span_perp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : Set E} {x : E}
    (h : ∀ v ∈ s, ⟪v, x⟫_ℂ = 0) : x ∈ (Submodule.span ℂ s)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
theorem mem_orthogonal_differentialSpan_of_dCod_eq_zero (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {X' : L2CochainSpace ι g} {c' : Frm G Gf ι} (hx : IsL2ClassOfForm g X' c') (hc : IsOpenLevelForm S (latticeImage g) c')
    (hd : dCod S c' = 0) : X' ∈ (TestFormDifferentialSpan S g)ᗮ := by
  refine span_perp ?_
  rintro _ ⟨b, hb, hX⟩
  rw [inner_eq_zero_symm, inner_R0 g hX hx, inner_dExt_eq_inner_dCod hC hl hb.1 hc (.inl hb.2), hd]
  simp [formInnerProduct₂]
theorem cod_perp (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {X' : L2CochainSpace ι g} {b : Frm G Gf ι} (hb : IsCompactTestForm S (latticeImage g) b)
    (hx : IsL2ClassOfForm g X' (dCod S b)) : X' ∈ (TestFormDifferentialSpan S g)ᗮ := by
  refine span_perp ?_
  rintro _ ⟨b', hb', hX⟩
  rw [inner_eq_zero_symm, inner_R0 g hX hx, ← inner_dExt_eq_inner_dCod hC hl (IsCompactTestForm.d hC hl hb').1.1 hb.1 (.inr hb.2), (dExt_dExt_and_dCod_dCod_eq_zero hC hl hb'.1).1]
  simp [formInnerProduct₂]
theorem dExt_sh (z₀ : G) (hz : ∀ y, z₀ * y = y * z₀) (s : Gf) (c : Frm G Gf ι) (x : G × Gf) :
    dExt S (fun x => c (x.1 * z₀, x.2 * s)) x = dExt S c (x.1 * z₀, x.2 * s) := by
  have e : ∀ i, dRight S (S.Y i) (fun x => c (x.1 * z₀, x.2 * s)) x = dRight S (S.Y i) c (x.1 * z₀, x.2 * s) := fun i => by
    simp only [dRight]
    congr 1
    funext t
    rw [mul_assoc, ← hz, mul_assoc]
  simp only [dExt, e]
theorem IsCompactTestForm.sh {Γ : Subgroup (G × Gf)} {b : Frm G Gf ι} (h : IsCompactTestForm S Γ b) (z₀ : G) (hz : ∀ y, z₀ * y = y * z₀) (s : Gf) :
    IsCompactTestForm S Γ fun x => b (x.1 * z₀, x.2 * s) := by
  obtain ⟨⟨U, hU, hc⟩, Q, hQ, hs⟩ := h
  refine ⟨⟨U.comap (MulAut.conj s⁻¹).toMonoidHom, hU.preimage (by
    show Continuous fun u => s⁻¹ * u * s⁻¹⁻¹
    fun_prop), ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩⟩, ?_⟩
  · have := hc.1.eqK k hk (x.1 * z₀, x.2 * s)
    have e : x.1 * k * z₀ = x.1 * z₀ * k := by rw [mul_assoc, ← hz k, mul_assoc]
    show _ *ᵥ b (x.1 * k * z₀, x.2 * s) = _
    rw [e]; exact this
  · have := hc.1.inv γ hγ (x.1 * z₀, x.2 * s)
    have e : ((γ * x).1 * z₀, (γ * x).2 * s) = γ * (x.1 * z₀, x.2 * s) := Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
    show b ((γ * x).1 * z₀, (γ * x).2 * s) = _
    rw [e]; exact this
  · have hu : s⁻¹ * u.1 * s⁻¹⁻¹ ∈ U := u.2
    rw [inv_inv] at hu
    have := hc.1.lev ⟨_, hu⟩ (x.1 * z₀, x.2 * s)
    have e : x.2 * s * (s⁻¹ * u.1 * s) = x.2 * u.1 * s := by group
    simp only [e] at this
    exact this
  · exact (hc.2 (y * s)).shR z₀
  · refine ⟨(fun q => q * (z₀, s)⁻¹) '' Q, hQ.image (continuous_id.mul continuous_const), fun x hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, e⟩ := hs _ hx
    refine ⟨γ, hγ, _, ⟨q, hq, rfl⟩, ?_⟩
    rw [← mul_assoc, ← e]
    exact Prod.ext (by simp) (by simp)
def degreePart (m : ℕ) (c : Frm G Gf ι) : Frm G Gf ι := fun x P => if P.card = m then c x P else 0
theorem dRight_degreePart (m : ℕ) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (Z : S.g) (x : G × Gf) (Q : Finset ι) :
    dRight S Z (degreePart m c) x Q = if Q.card = m then dRight S Z c x Q else 0 := by
  have h : HasDerivAt (fun t => c (x.1 * S.ex Z t, x.2)) (dRight S Z c x) 0 := (hc x.2).hR Z x.1
  have h2 : HasDerivAt (fun t => degreePart m c (x.1 * S.ex Z t, x.2)) (fun Q => if Q.card = m then dRight S Z c x Q else 0) 0 := by
    refine hasDerivAt_pi.2 fun Q => ?_
    by_cases e : Q.card = m
    · simpa [degreePart, e] using hasDerivAt_pi.1 h Q
    · simpa [degreePart, e] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  exact congrFun h2.deriv Q
theorem dExt_degreePart (m : ℕ) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (x : G × Gf) (P : Finset ι) :
    dExt S (degreePart m c) x P = if P.card = m + 1 then dExt S c x P else 0 := by
  simp only [dExt, Finset.sum_apply, Matrix.mulVec, dotProduct, dRight_degreePart m hc]
  split_ifs with e
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Q _ => ?_
    by_cases z : eps ℂ i P Q = 0
    · simp [z]
    · have := eps_deg i P Q z
      rw [if_pos (by omega)]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun Q _ => ?_
    by_cases z : eps ℂ i P Q = 0
    · simp [z]
    · have := eps_deg i P Q z
      rw [if_neg (by omega), mul_zero]
theorem dExt_deg0 {c : Frm G Gf ι} (x : G × Gf) (P : Finset ι) (hP : P.card = 0) : dExt S c x P = 0 := by
  simp only [dExt, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun Q _ => ?_
  by_cases z : eps ℂ i P Q = 0
  · simp [z]
  · have := eps_deg i P Q z
    omega
theorem IsCompactTestForm.degreePart (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {Γ : Subgroup (G × Gf)} {b : Frm G Gf ι} (h : IsCompactTestForm S Γ b) (m : ℕ) : IsCompactTestForm S Γ (degreePart m b) := by
  obtain ⟨⟨U, hU, hc⟩, Q, hQ, hs⟩ := h
  refine ⟨⟨U, hU, ((hC G A ι κ Gf S hl Γ _).2.1 b hc).2.2.2.2.2.2.1 m⟩, Q, hQ, fun x hx => hs x fun e => hx ?_⟩
  funext P
  simp [CodifferentialOrthogonal.degreePart, e]
theorem map_mem_testFormDifferentialSpan {T : L2CochainSpace ι g →ₗ[ℂ] L2CochainSpace ι g} (h : ∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (dExt S b) → T X ∈ TestFormDifferentialSpan S g) :
    ∀ v ∈ TestFormDifferentialSpan S g, T v ∈ TestFormDifferentialSpan S g := fun v hv => by
  have : (TestFormDifferentialSpan S g).map T ≤ TestFormDifferentialSpan S g := (Submodule.map_span_le _ _ _).2 (by rintro _ ⟨b, hb, hX⟩; exact h _ b hb hX)
  exact this ⟨v, hv, rfl⟩
theorem gen_mem {X : L2CochainSpace ι g} {b : Frm G Gf ι} (h : IsCompactTestForm S (latticeImage g) b) (hX : IsL2ClassOfForm g X (dExt S b)) : X ∈ TestFormDifferentialSpan S g :=
  Submodule.subset_span ⟨b, h, hX⟩
theorem isAdjointPairPreserving_rightTranslate_central (z₀ : G) (hz : ∀ y, z₀ * y = y * z₀) (s : Gf) :
    IsAdjointPairPreserving (TestFormDifferentialSpan S g) (matOp 1 (rightTranslateL2 g (g.e.symm (z₀, s)))) (matOp 1 (rightTranslateL2 g (g.e.symm (z₀, s))⁻¹)) := by
  have key : ∀ (z₀ : G) (hz : ∀ y, z₀ * y = y * z₀) (s : Gf), ∀ v ∈ TestFormDifferentialSpan S g, matL g 1 (g.e.symm (z₀, s)) v ∈ TestFormDifferentialSpan S g :=
    fun z₀ hz s => map_mem_testFormDifferentialSpan fun X b hb hX => gen_mem (hb.sh z₀ hz s) (by
      have := isL2ClassOfForm_rightTranslate g hX (g.e.symm (z₀, s))
      rw [g.e.apply_symm_apply] at this
      have e : dExt S (fun x => b (x.1 * z₀, x.2 * s)) = fun x => dExt S b (x * (z₀, s)) := funext fun x => dExt_sh z₀ hz s b x
      rw [e]; exact this)
  have inv : (g.e.symm (z₀, s))⁻¹ = g.e.symm (z₀⁻¹, s⁻¹) := by
    rw [← map_inv]; rfl
  refine ⟨fun x y => ?_, key z₀ hz s, ?_⟩
  · have := inner_matL_left g 1 (g.e.symm (z₀, s)) x y
    simpa using this
  · rw [inv]
    refine key z₀⁻¹ (fun y => ?_) s⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_assoc, mul_inv_cancel, mul_one]
end C
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section D
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
theorem R0_zero : IsL2ClassOfForm g (0 : L2CochainSpace ι g) (0 : Frm G Gf ι) := fun P => ⟨0, map_zero _, fun _ => rfl⟩
theorem IsL2ClassOfForm.add {X X' : L2CochainSpace ι g} {c c' : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (h' : IsL2ClassOfForm g X' c') : IsL2ClassOfForm g (X + X') (c + c') := fun P => by
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  exact ⟨φ + φ', by rw [map_add, a, a']; rfl, fun x => by show φ.1 x + φ'.1 x = _; rw [b, b']; rfl⟩
theorem IsL2ClassOfForm.smul {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (s : ℂ) : IsL2ClassOfForm g (s • X) (s • c) := fun P => by
  obtain ⟨φ, a, b⟩ := h P
  exact ⟨s • φ, by rw [map_smul, a]; rfl, fun x => by show s • φ.1 x = _; rw [b]; rfl⟩
theorem mOp_one (j : g.H) (x : L2CochainSpace ι g) (P : Finset ι) : matOp 1 (rightTranslateL2 g j) x P = rightTranslateL2 g j (x P) := by
  simp [Matrix.one_apply]
def cochainHeckeHom : Gf →* Module.End ℂ (L2CochainSpace ι g) where
  toFun s := matL g 1 (g.j2 s)
  map_one' := by
    ext x P
    simp only [matL_apply₂, mOp_one, map_one]
    rw [r0_one]; rfl
  map_mul' a b := by
    ext x P
    simp only [matL_apply₂, mOp_one, map_mul, Module.End.mul_apply]
    rw [r0_mul]
def cochainHeckeAlgebraHom : MonoidAlgebra ℂ Gf →ₐ[ℂ] Module.End ℂ (L2CochainSpace ι g) := MonoidAlgebra.lift ℂ _ Gf cochainHeckeHom
theorem hL_zero : cochainHeckeAlgebraHom (g := g) (ι := ι) (0 : MonoidAlgebra ℂ Gf) = 0 := map_zero _
theorem cochainHeckeAlgebraHom_add (t t' : MonoidAlgebra ℂ Gf) : cochainHeckeAlgebraHom (g := g) (ι := ι) (t + t') = cochainHeckeAlgebraHom t + cochainHeckeAlgebraHom t' := map_add _ _ _
theorem cochainHeckeAlgebraHom_single (s : Gf) (a : ℂ) : cochainHeckeAlgebraHom (g := g) (ι := ι) (MonoidAlgebra.single s a) = a • matL g 1 (g.j2 s) := by
  simp [cochainHeckeAlgebraHom, MonoidAlgebra.lift_single]; rfl
theorem heckeAction_add_left (t t' : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ (t + t') c = heckeAction₂ t c + heckeAction₂ t' c := by
  funext x; simp [heckeAction₂, map_add]
theorem heckeAction_single_eq_smul (s : Gf) (a : ℂ) (c : Frm G Gf ι) : heckeAction₂ (MonoidAlgebra.single s a) c = a • fun x => c (x * (1, s)) := by
  funext x
  have e : x * (1, s) = (x.1, x.2 * s) := Prod.ext (by simp) rfl
  simp [heckeAction₂, ArithmeticGroupCohomology.transl_single, e]
theorem isL2ClassOfForm_hecke {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (t : MonoidAlgebra ℂ Gf) : IsL2ClassOfForm g (cochainHeckeAlgebraHom t X) (heckeAction₂ t c) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero =>
    rw [hL_zero]
    have : heckeAction₂ (0 : MonoidAlgebra ℂ Gf) c = 0 := by funext x; simp [heckeAction₂]
    rw [this]; exact R0_zero
  | add a b ha hb => rw [cochainHeckeAlgebraHom_add, heckeAction_add_left]; exact ha.add hb
  | single s a =>
    rw [cochainHeckeAlgebraHom_single, heckeAction_single_eq_smul]
    have := (isL2ClassOfForm_rightTranslate g h (g.j2 s)).smul a
    rwa [e_j2'] at this
theorem isPerp_cochainHeckeAlgebraHom {x ψ : L2CochainSpace ι g} (hproj : IsPerp (TestFormDifferentialSpan S g) x ψ) (t : MonoidAlgebra ℂ Gf) : IsPerp (TestFormDifferentialSpan S g) (cochainHeckeAlgebraHom t x) (cochainHeckeAlgebraHom t ψ) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => rw [hL_zero]; exact isPerp_zero _
  | add a b ha hb => rw [cochainHeckeAlgebraHom_add]; exact ha.add hb
  | single s a =>
    rw [cochainHeckeAlgebraHom_single]
    exact ((isAdjointPairPreserving_rightTranslate_central (S := S) (g := g) 1 (by simp) s).isPerp (mOp_sub _ _) hproj).smul a
theorem conjTranspose_cpx_Lam (a : Matrix ι ι ℝ) : (complexify₂ (Lam a)).conjTranspose = complexify₂ (Lam aᵀ) := by
  ext P Q
  simp [Matrix.conjTranspose_apply, Lam_transpose]
theorem matOp_compact_eq_self_of_equivariant {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) {k : G} (hk : ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ c (x.1 * k, x.2) = c x) :
    matOp (complexify₂ (Lam (S.adp k))) (rightTranslateL2 g (g.j1 k)) X = X := by
  refine IsL2ClassOfForm.uniq g (R0_mOp g h _ _) ?_
  convert h using 1
  funext x P
  have := congrFun (hk x) P
  have e : x * (k, (1 : Gf)) = (x.1 * k, x.2) := Prod.ext rfl (by simp)
  rw [e_j1', e]
  simpa [Matrix.mulVec, dotProduct] using this
theorem isAdjointPairPreserving_compact (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {k : G} (hk : k ∈ S.K) :
    IsAdjointPairPreserving (TestFormDifferentialSpan S g) (matOp (complexify₂ (Lam (S.adp k))) (rightTranslateL2 g (g.j1 k))) (matOp (complexify₂ (Lam (S.adp k⁻¹))) (rightTranslateL2 g (g.j1 k⁻¹))) := by
  have key : ∀ k ∈ S.K, ∀ v ∈ TestFormDifferentialSpan S g, matL g (complexify₂ (Lam (S.adp k))) (g.j1 k) v ∈ TestFormDifferentialSpan S g := fun k hk =>
    map_mem_testFormDifferentialSpan fun X b hb hX => by
      obtain ⟨U, hU, hc⟩ := (IsCompactTestForm.d hC hl hb).1.1
      have := matOp_compact_eq_self_of_equivariant (S := S) hX (k := k) (hc.1.eqK k hk)
      show matOp _ _ X ∈ _
      rw [this]; exact gen_mem hb hX
  refine ⟨fun x y => ?_, key k hk, key _ (S.K.inv_mem hk)⟩
  have := inner_matL_left g (complexify₂ (Lam (S.adp k))) (g.j1 k) x y
  rw [conjTranspose_cpx_Lam, ← S.adp_inv_eq_transpose hk, ← map_inv] at this
  exact this
def dgMat (k : ℕ) : Matrix (Finset ι) (Finset ι) ℂ := Matrix.diagonal fun P => if P.card = k then 1 else 0
theorem isL2ClassOfForm_degreePart {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (k : ℕ) : IsL2ClassOfForm g (matOp (dgMat k) (rightTranslateL2 g 1) X) (degreePart k c) := by
  have := R0_mOp g h (dgMat k) 1
  convert this using 1
  funext x P
  simp [dgMat, degreePart, Matrix.diagonal_apply]
theorem isAdjointPairPreserving_degreeProjection (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (k : ℕ) : IsAdjointPairPreserving (TestFormDifferentialSpan S g) (matOp (dgMat k) (rightTranslateL2 g 1)) (matOp (dgMat k) (rightTranslateL2 g 1)) := by
  have key : ∀ v ∈ TestFormDifferentialSpan S g, matL g (dgMat k) 1 v ∈ TestFormDifferentialSpan S g := map_mem_testFormDifferentialSpan fun X b hb hX => by
    have h1 := isL2ClassOfForm_degreePart hX k
    show matOp _ _ X ∈ _
    cases k with
    | zero =>
      have : degreePart 0 (dExt S b) = 0 := by
        funext x P
        by_cases e : P.card = 0
        · simp [degreePart, e, dExt_deg0 x P e]
        · simp [degreePart, e]
      rw [this] at h1
      rw [IsL2ClassOfForm.uniq g h1 R0_zero]; exact zero_mem _
    | succ m =>
      have : degreePart (m + 1) (dExt S b) = dExt S (degreePart m b) := by
        funext x P
        rw [dExt_degreePart m hb.1.choose_spec.2.2]
        rfl
      rw [this] at h1
      exact gen_mem (IsCompactTestForm.degreePart hC hl hb m) h1
  refine ⟨fun x y => ?_, key, key⟩
  have := inner_matL_left g (dgMat k) 1 x y
  have e : (dgMat (ι := ι) k).conjTranspose = dgMat k := by
    ext P Q
    simp only [dgMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : P = Q
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e, inv_one] at this
  exact this
end D
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section E
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
structure IsComp (S : Sym G A ι κ) (g : Glob G Gf) {r : ℕ} (z : CentralDirections S r) (K₀ : Subgroup Gf) {T : Type}
    (t : T → MonoidAlgebra ℂ Gf) (θ : T → ℂ) (k : ℕ) (ψ : L2CochainSpace ι g) : Prop where
  lev : ∀ u ∈ K₀, matOp 1 (rightTranslateL2 g (g.j2 u)) ψ = ψ
  cen : ∀ j s, matOp 1 (rightTranslateL2 g (g.j1 (S.ex (z.Z j) s))) ψ = ψ
  eqK : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q))) (rightTranslateL2 g (g.j1 q)) ψ = ψ
  deg : ∀ P : Finset ι, P.card ≠ k → ψ P = 0
  hk : ∀ x, cochainHeckeAlgebraHom (t x) ψ = θ x • ψ
  od : ∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (dExt S b) → ⟪X, ψ⟫_ℂ = 0
  orthogonalCodifferential : ∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (dCod S b) → ⟪X, ψ⟫_ℂ = 0
theorem exists_psi (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {r : ℕ} (z : CentralDirections S r) {K₀ : Subgroup Gf} (hK : IsOpen (K₀ : Set Gf))
    {T : Type} (t : T → MonoidAlgebra ℂ Gf) (θ : T → ℂ) (k : ℕ) {c c' : Frm G Gf ι}
    (hc : Form S (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ K₀) c) (hb : ∀ j s (x : G × Gf), c (x.1 * S.ex (z.Z j) s, x.2) = c x)
    (hd : HasDegree₂ k c) (hcl : dExt S c = 0) (hcs : HasCompactSupportMod (latticeImage g) c)
    (hc' : IsOpenLevelForm S (latticeImage g) c') (hcs' : HasCompactSupportMod (latticeImage g) c') (hcc : dCod S c' = 0) (hne : formInnerProduct₂ g c c' ≠ 0)
    (he : ∀ x, ∃ b, IsCompactTestForm S (latticeImage g) b ∧ heckeAction₂ (t x) c - θ x • c = dExt S b) :
    ∃ (ψ x₀ X' : L2CochainSpace ι g), IsL2ClassOfForm g x₀ c ∧ IsL2ClassOfForm g X' c' ∧ IsComp S g z K₀ t θ k ψ ∧ ⟪X', ψ⟫_ℂ ≠ 0 ∧ ⟪ψ, x₀⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
  have tc : IsCompactTestForm S (latticeImage g) c := ⟨⟨K₀, hK, hc⟩, hcs⟩
  obtain ⟨x₀, hx⟩ := IsCompactTestForm.exists_isL2ClassOfForm hC hl tc
  obtain ⟨X', hX'⟩ := IsCompactTestForm.exists_isL2ClassOfForm hC hl (S := S) (g := g) (c := c') ⟨hc', hcs'⟩
  obtain ⟨ψ, hproj⟩ := exists_P (TestFormDifferentialSpan S g) x₀
  have fix : ∀ {A B : L2CochainSpace ι g → L2CochainSpace ι g}, IsAdjointPairPreserving (TestFormDifferentialSpan S g) A B → (∀ x y, A (x - y) = A x - A y) → A x₀ = x₀ → A ψ = ψ :=
    fun hs hl' hA => by
      have := hs.isPerp hl' hproj
      rw [hA] at this
      exact this.uniq hproj
  have pX : X' ∈ (TestFormDifferentialSpan S g)ᗮ := mem_orthogonal_differentialSpan_of_dCod_eq_zero hC hl hX' hc' hcc
  have q : ∀ W ∈ (TestFormDifferentialSpan S g)ᗮ, ⟪W, x₀⟫_ℂ = ⟪W, ψ⟫_ℂ := fun W hW => by
    have := (Submodule.mem_orthogonal _ _).1 hproj.2 W hW
    rw [inner_sub_right, sub_eq_zero] at this
    exact this
  refine ⟨ψ, x₀, X', hx, hX', ⟨fun u hu => ?_, fun j s => ?_, fun q' hq => ?_, fun P hP => ?_, fun x => ?_,
    fun X b hb hX => ?_, fun X b hb hX => ?_⟩, ?_, ?_⟩
  · refine fix (isAdjointPairPreserving_rightTranslate_central 1 (by simp) u) (mOp_sub _ _) (IsL2ClassOfForm.uniq g (isL2ClassOfForm_rightTranslate g hx _) ?_)
    convert hx using 1
    funext y
    rw [e_j2']
    have := hc.1.lev ⟨u, hu⟩ y
    have e : y * (1, u) = (y.1, y.2 * u) := Prod.ext (by simp) rfl
    rw [e, this]
    show ((1 : ℂˣ) : ℂ) • c y = c y
    simp
  · refine fix (isAdjointPairPreserving_rightTranslate_central (S.ex (z.Z j) s) (z.comm j s) 1) (mOp_sub _ _) (IsL2ClassOfForm.uniq g (isL2ClassOfForm_rightTranslate g hx _) ?_)
    convert hx using 1
    funext y
    rw [show g.e (g.j1 (S.ex (z.Z j) s)) = _ from e_j1' g _]
    have e : y * (S.ex (z.Z j) s, (1 : Gf)) = (y.1 * S.ex (z.Z j) s, y.2) := Prod.ext rfl (by simp)
    rw [e, hb]
  · exact fix (isAdjointPairPreserving_compact hC hl hq) (mOp_sub _ _) (matOp_compact_eq_self_of_equivariant hx (hc.1.eqK q' hq))
  · have h1 : matOp (dgMat k) (rightTranslateL2 g 1) ψ = ψ := fix (isAdjointPairPreserving_degreeProjection hC hl k) (mOp_sub _ _) (IsL2ClassOfForm.uniq g (isL2ClassOfForm_degreePart hx k) (by
      convert hx using 1
      funext y P
      by_cases e : P.card = k
      · simp [degreePart, e]
      · simp [degreePart, e, hd y P e]))
    rw [← h1]
    simp [dgMat, Matrix.diagonal_apply, hP]
  · obtain ⟨b, hb', e⟩ := he x
    have r1 : IsL2ClassOfForm g (cochainHeckeAlgebraHom (t x) x₀ + (-θ x) • x₀) (dExt S b) := by
      have := (isL2ClassOfForm_hecke hx (t x)).add (hx.smul (-θ x))
      rwa [show heckeAction₂ (t x) c + (-θ x) • c = dExt S b from by rw [← e, sub_eq_add_neg, neg_smul]] at this
    have p2 := ((isPerp_cochainHeckeAlgebraHom hproj (t x)).add (hproj.smul (-θ x))).uniq (isPerp_zero_of_mem (gen_mem hb' r1))
    rw [neg_smul] at p2
    exact add_neg_eq_zero.1 p2
  · exact (Submodule.mem_orthogonal _ _).1 hproj.1 X (gen_mem hb hX)
  · rw [← q X (cod_perp hC hl hb hX), inner_R0 g hx hX, ← inner_dExt_eq_inner_dCod hC hl tc.1 hb.1 (.inl hcs), hcl]
    simp [formInnerProduct₂]
  · rw [← q X' pX, inner_R0 g hx hX']; exact hne
  · exact q ψ hproj.1
end E
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section F
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S}
def incl (v : g.π.E) : QuotientL2Space g := ⟨v.1, by
  refine Submodule.topologicalClosure_mono ?_ v.2
  rintro _ ⟨φ, rfl⟩
  exact ⟨⟨φ.1, φ.2.1, φ.2.2.1, φ.2.2.2.1, fun _ h => h.elim⟩, rfl⟩⟩
theorem incl_add (v w : g.π.E) : incl g (v + w) = incl g v + incl g w := rfl
theorem incl_smul (c : ℂ) (v : g.π.E) : incl g (c • v) = c • incl g v := rfl
theorem incl_inner (v w : g.π.E) : ⟪incl g v, incl g w⟫_ℂ = ⟪v, w⟫_ℂ := rfl
theorem incl_norm (v : g.π.E) : ‖incl g v‖ = ‖v‖ := rfl
theorem incl_cont : Continuous (incl g) := Isometry.continuous (Isometry.of_dist_eq fun a b => rfl)
theorem inclusion_classMap_eq (φ : C2S g.Γ g.μ g.D g.𝒩) :
    incl g (jH (hSig g) φ) = jH (hSig0 g) ⟨φ.1, φ.2.1, φ.2.2.1, φ.2.2.2.1, fun _ h => h.elim⟩ := rfl
theorem incl_rho (j : g.H) (v : g.π.E) : incl g (g.π.ρ j v) = rightTranslateL2 g j (incl g v) := by
  refine (denseRange_jH (hSig g)).induction_on (p := fun v => incl g (g.π.ρ j v) = rightTranslateL2 g j (incl g v)) v
    (isClosed_eq ((incl_cont g).comp (g.π.ρ j).continuous) ((rightTranslateL2 g j).continuous.comp (incl_cont g))) fun φ => ?_
  show incl g (π0 (hSig g) j (jH (hSig g) φ)) = _
  rw [π0_j (hSig g) g.hD, inclusion_classMap_eq, inclusion_classMap_eq]
  have := π0_j (hSig0 g) g.hD j (⟨φ.1, φ.2.1, φ.2.2.1, φ.2.2.2.1, fun _ h => h.elim⟩ : C2S g.Γ g.μ g.D ∅)
  exact this.symm
theorem incl_closed : IsClosed (Set.range (incl g)) :=
  (Isometry.of_dist_eq fun a b => rfl : Isometry (incl g)).isClosedEmbedding.isClosed_range
def smoothingOp (a : G → ℂ) (v : QuotientL2Space g) : QuotientL2Space g := ∫ z, a z • rightTranslateL2 g (g.j1 z) v ∂g.μG
theorem r0_cont (v : QuotientL2Space g) : Continuous fun z : G => rightTranslateL2 g (g.j1 z) v := (π0_cont (hSig0 g) g.hD v).comp (j1_cont g)
variable {g}
theorem integrable_smul_rightTranslateL2 {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (v : QuotientL2Space g) :
    Integrable (fun z => a z • rightTranslateL2 g (g.j1 z) v) g.μG :=
  have := g.hG
  (ha.smul (r0_cont g v)).integrable_of_hasCompactSupport ca.smul_right
theorem smoothingOp_add {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (v w : QuotientL2Space g) :
    smoothingOp g a (v + w) = smoothingOp g a v + smoothingOp g a w := by
  simp only [smoothingOp, map_add, smul_add]
  exact integral_add (integrable_smul_rightTranslateL2 ha ca v) (integrable_smul_rightTranslateL2 ha ca w)
theorem smoothingOp_smul (s : ℂ) (a : G → ℂ) (v : QuotientL2Space g) : smoothingOp g a (s • v) = s • smoothingOp g a v := by
  simp only [smoothingOp, map_smul, smul_comm (a _) s]
  exact integral_smul s _
theorem map_smoothingOp_of_comm {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (T : QuotientL2Space g →L[ℂ] QuotientL2Space g)
    (h : ∀ z v, T (rightTranslateL2 g (g.j1 z) v) = rightTranslateL2 g (g.j1 z) (T v)) (v : QuotientL2Space g) : T (smoothingOp g a v) = smoothingOp g a (T v) := by
  rw [smoothingOp, ← ContinuousLinearMap.integral_comp_comm T (integrable_smul_rightTranslateL2 ha ca v)]
  simp only [map_smul, h, smoothingOp]
theorem j1_mul_j2_comm (z : G) (s : Gf) : g.j1 z * g.j2 s = g.j2 s * g.j1 z := by
  apply g.e.injective
  rw [map_mul, map_mul, e_j1', e_j2']
  exact Prod.ext (by simp) (by simp)
theorem rightTranslateL2_j2_smoothingOp {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (s : Gf) (v : QuotientL2Space g) :
    rightTranslateL2 g (g.j2 s) (smoothingOp g a v) = smoothingOp g a (rightTranslateL2 g (g.j2 s) v) :=
  map_smoothingOp_of_comm ha ca _ (fun z v => by rw [← r0_mul, ← r0_mul, j1_mul_j2_comm]) v
theorem exists_continuous_eq_smoothingOp {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf))
    (Jc : IsCompact (J : Set Gf)) {W : QuotientL2Space g} (hW : ∀ k ∈ J, rightTranslateL2 g (g.j2 k) W = W) :
    ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = smoothingOp g a W := by
  obtain ⟨f, hf⟩ := exists_cut g Jo Jc
  have hα := continuous_tensor_testFunction g ha hf.cutoffProperty.1.continuous
  have hs := hasCompactSupport_ten g ca hf.cutoffProperty.2
  obtain ⟨m, e⟩ := ev_mem (hSig0 g) g.hD g.disc hα hs W
  refine ⟨⟨_, m⟩, e.trans ?_⟩
  refine split_int g ha ca hf.cutoffProperty.1.continuous hf.cutoffProperty.2 hf.one (r0_cont g W) fun z k hk => ?_
  show π0 (hSig0 g) (g.e.symm (z, k)) W = rightTranslateL2 g (g.j1 z) W
  rw [e_symm]
  show rightTranslateL2 g (g.j1 z * g.j2 k) W = _
  rw [r0_mul, hW k (hf.sup k hk)]
def Bump (S : Sym G A ι κ) (μ : Measure G) : Prop := ∀ U ∈ 𝓝 (1 : G), ∃ a : G → ℝ, IsLocallySmoothRestriction S.toLG a ∧ HasCompactSupport a ∧
  (∀ x, 0 ≤ a x) ∧ ∫ x, a x ∂μ = 1 ∧ (∀ x, a x ≠ 0 → x ∈ U) ∧ ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x
theorem continuous_ofReal_comp {a : G → ℝ} (h : Continuous a) : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp h
theorem hasCompactSupport_ofReal_comp {a : G → ℝ} (h : HasCompactSupport a) : HasCompactSupport fun x => (a x : ℂ) :=
  h.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
theorem mem_of_isClosed_of_smoothingOp_mem (hB : Bump S g.μG) {Z : Set (QuotientL2Space g)} (hZ : IsClosed Z) {W : QuotientL2Space g}
    (h : ∀ a : G → ℝ, Continuous a → HasCompactSupport a → smoothingOp g (fun x => (a x : ℂ)) W ∈ Z) : W ∈ Z := by
  refine hZ.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  have hn := π0_near (hSig0 g) g.hD W (δ / 2) (by positivity)
  have tt : Tendsto g.j1 (𝓝 1) (𝓝 1) := by simpa using (j1_cont g).tendsto 1
  have : ∀ᶠ z in 𝓝 (1 : G), ‖rightTranslateL2 g (g.j1 z) W - W‖ ≤ δ / 2 := tt.eventually hn
  obtain ⟨a, a1, a2, a3, a4, a5, -⟩ := hB _ this
  refine ⟨_, h a a1.cont a2, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have := g.hG
  exact (near (a1.cont.integrable_of_hasCompactSupport a2) a3 a4 (integrable_smul_rightTranslateL2 (continuous_ofReal_comp a1.cont) (hasCompactSupport_ofReal_comp a2) W) fun x hx => a5 x hx).trans_lt (by linarith)
end F
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section G
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {μ : Measure G} [IsTwoSidedHaarMeasure μ]
theorem hasCompactSupport_leftDeriv₂ {a : G → ℂ} (ca : HasCompactSupport a) (Z) : HasCompactSupport (dL S.toLG Z a) :=
  HasCompactSupport.intro ca.isCompact fun z hz => dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hz) Z
theorem mem_tsupport_of_leftDeriv_ne_zero {a : G → ℂ} (Z) {z : G} (hz : dL S.toLG Z a z ≠ 0) : z ∈ tsupport a := by
  by_contra h
  exact hz (dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 h) Z)
theorem sc_rep {C N : Set G} (hC : IsCompact C) (hN : IsCompact N) {f : G → ℂ} (hf : Continuous f) :
    ∃ (Q : Set G) (c : G → ℂ), IsCompact Q ∧ Continuous c ∧ HasCompactSupport c ∧ ∀ a : G → ℂ, Continuous a →
      (∀ z, a z ≠ 0 → z ∈ C) → ∀ x ∈ N, ∫ z, a z * f (x * z) ∂μ = ∫ h in Q, (c h * a (x⁻¹ * h)) * f h ∂μ := by
  obtain ⟨κ', f1, -, f2, f3⟩ := exists_continuous_one_zero_of_isCompact (hN.mul hC) isClosed_empty (Set.disjoint_empty _)
  refine ⟨tsupport κ', fun h => (κ' h : ℂ), f2, Complex.continuous_ofReal.comp κ'.continuous,
    HasCompactSupport.intro f2 fun h hh => by simp [image_eq_zero_of_notMem_tsupport hh], fun a ha hs x hx => ?_⟩
  have key : ∀ h, a (x⁻¹ * h) * f h = ((κ' h : ℂ) * a (x⁻¹ * h)) * f h := fun h => by
    by_cases z : a (x⁻¹ * h) = 0
    · simp [z]
    · have : κ' h = 1 := f1 ⟨x, hx, x⁻¹ * h, hs _ z, by simp⟩
      simp [this]
  rw [← integral_mul_left_eq_self (fun z => a z * f (x * z)) x⁻¹]
  simp only [mul_inv_cancel_left]
  simp only [key]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport κ') fun h hh => by
    simp [image_eq_zero_of_notMem_tsupport hh]]
theorem sc_loc {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {f : G → ℂ} (hf : Continuous f) (x0 : G) :
    ∃ I : G → ℂ, IsLocallySmoothRestriction S.toLG I ∧ (∀ᶠ x in 𝓝 x0, ∫ z, a z * f (x * z) ∂μ = I x) ∧
      ∀ Z, rightLieDerivative₂ S.toLG Z I x0 = -∫ z, dL S.toLG Z a z * f (x0 * z) ∂μ := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds x0
  obtain ⟨Q, c, hQ, cc, cs, rep⟩ := sc_rep (μ := μ) ca.isCompact cN hf
  have hφ : IsLocallySmoothRestriction S.toLG fun u => a u⁻¹ := ha.inv
  have hproj : Continuous fun h : G => h⁻¹ := continuous_inv
  have Gd := SmoothParametricIntegrals.good_all (ν := μ.restrict Q) hφ cc cs hproj hf.measurable (hf.continuousOn.integrableOn_compact hQ)
  refine ⟨_, Gd.sm, ?_, fun Z => ?_⟩
  · filter_upwards [hN] with x hx
    rw [rep a ha.cont (fun z hz => subset_tsupport _ hz) x hx]
    simp [intW, mul_inv_rev]
  · rw [Gd.dr, rep (dL S.toLG Z a) (ha.dL Z).cont (fun z hz => mem_tsupport_of_leftDeriv_ne_zero Z hz) x0 (mem_of_mem_nhds hN), rightDerivParametricIntegral, ← integral_neg]
    refine integral_congr_ae (.of_forall fun h => ?_)
    have e : rightLieDerivative₂ S.toLG Z (fun x => (fun u => a u⁻¹) (h⁻¹ * x)) x0 = -dL S.toLG Z a (x0⁻¹ * h) := by
      rw [← dR_mul_left Z _ x0 (φ := fun u => a u⁻¹), dR_comp_inv]
      simp
    simp only [e]
    ring
theorem smooth_integral_mul_translate {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {f : G → ℂ} (hf : Continuous f) :
    IsLocallySmoothRestriction S.toLG fun x => ∫ z, a z * f (x * z) ∂μ := fun x0 => by
  obtain ⟨I, h1, h2, -⟩ := sc_loc (μ := μ) ha ca hf x0
  obtain ⟨F, a1, a2⟩ := h1 x0
  exact ⟨F, a1, by filter_upwards [h2, a2] with x b c using b.trans c⟩
theorem rightDeriv_integral_mul_translate {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {f : G → ℂ} (hf : Continuous f) (Z) (x0 : G) :
    rightLieDerivative₂ S.toLG Z (fun x => ∫ z, a z * f (x * z) ∂μ) x0 = -∫ z, dL S.toLG Z a z * f (x0 * z) ∂μ := by
  obtain ⟨I, h1, h2, h3⟩ := sc_loc (μ := μ) ha ca hf x0
  rw [← h3]
  have c : ContinuousAt (fun t => x0 * S.toLG.ex Z t) 0 := (continuous_const.mul (S.toLG.ex_cont Z)).continuousAt
  have c' : Tendsto (fun t => x0 * S.toLG.ex Z t) (𝓝 0) (𝓝 x0) := by simpa [S.toLG.ex_zero] using c.tendsto
  exact EventuallyEq.deriv_eq (c'.eventually h2)
theorem integration_by_parts_left_derivative {a u : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (hu : IsLocallySmoothRestriction S.toLG u) (Z) :
    ∫ z, dL S.toLG Z a z * u z ∂μ = -∫ z, a z * dL S.toLG Z u z ∂μ := by
  have h := integral_dR_mul_eq_neg S μ (a := fun z => a z⁻¹) (u := fun z => u z⁻¹) ha.inv (ca.comp_homeomorph (Homeomorph.inv G)) hu.inv Z
  simp only [dR_comp_inv] at h
  have e1 := integral_inv_eq_self (fun z => dL S.toLG Z a z * u z) μ
  have e2 := integral_inv_eq_self (fun z => a z * dL S.toLG Z u z) μ
  rw [← e1, ← e2]
  simp only [neg_mul, mul_neg, integral_neg, neg_neg] at h
  exact neg_eq_iff_eq_neg.1 h
end G
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section H
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {μ : Measure G} [IsTwoSidedHaarMeasure μ]
def convForm (μ : Measure G) (a : G → ℂ) (φ : Frm G Gf ι) : Frm G Gf ι := fun x P => ∫ z, a z * φ (x.1 * z, x.2) P ∂μ
def DfOp (S : Sym G A ι κ) (M : ι → Matrix (Finset ι) (Finset ι) ℂ) (c : Frm G Gf ι) : Frm G Gf ι :=
  fun x => ∑ i, M i *ᵥ dRight S (S.Y i) c x
def exteriorDerivSymbol (ι : Type) [Fintype ι] [LinearOrder ι] : ι → Matrix (Finset ι) (Finset ι) ℂ := fun i => eps ℂ i
def codifferentialSymbol (ι : Type) [Fintype ι] [LinearOrder ι] : ι → Matrix (Finset ι) (Finset ι) ℂ := fun i => -(eps ℂ i)ᵀ
theorem Df_E (c : Frm G Gf ι) : DfOp S (exteriorDerivSymbol ι) c = dExt S c := rfl
theorem Df_C (c : Frm G Gf ι) : DfOp S (codifferentialSymbol ι) c = dCod S c := by
  funext x
  simp [DfOp, codifferentialSymbol, dCod, Matrix.neg_mulVec, Finset.sum_neg_distrib]
variable {a : G → ℂ} {φ : Frm G Gf ι}
theorem smth_convForm (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (hφ : ∀ y, Continuous fun x => φ (x, y)) :
    IsSmoothForm₂ S (convForm μ a φ) := fun y =>
  IsLocallySmoothRestriction.pi fun P => smooth_integral_mul_translate (μ := μ) ha ca (f := fun z => φ (z, y) P) ((continuous_apply P).comp (hφ y))
theorem dRight_convForm (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (hφ : ∀ y, Continuous fun x => φ (x, y)) (Z : S.g)
    (x : G × Gf) (P : Finset ι) : dRight S Z (convForm μ a φ) x P = -∫ z, dL S.toLG Z a z * φ (x.1 * z, x.2) P ∂μ := by
  have h := (smth_convForm (μ := μ) ha ca hφ x.2).hR Z x.1
  have h1 := (hasDerivAt_pi.1 h P).deriv
  refine h1.symm.trans ?_
  exact rightDeriv_integral_mul_translate (μ := μ) ha ca (f := fun z => φ (z, x.2) P) ((continuous_apply P).comp (hφ x.2)) Z x.1
theorem DfOp_convForm (M : ι → Matrix (Finset ι) (Finset ι) ℂ) (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    (hφ : ∀ y, Continuous fun x => φ (x, y)) (x : G × Gf) (P : Finset ι) :
    DfOp S M (convForm μ a φ) x P = ∑ i, ∑ Q, M i P Q * -∫ z, dL S.toLG (S.Y i) a z * φ (x.1 * z, x.2) Q ∂μ := by
  simp only [DfOp, Finset.sum_apply, Matrix.mulVec, dotProduct, dRight_convForm ha ca hφ]
theorem isCompactTestForm_convForm {Γ : Subgroup (G × Gf)} {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    (hk : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) (hφ : ∀ y, Continuous fun x => φ (x, y))
    (he : IsEquivariantForm₃ S Γ (ArithmeticGroupCohomology.Level.triv ℂ J) φ) (hs : HasCompactSupportMod Γ φ) : IsCompactTestForm S Γ (convForm μ a φ) := by
  have ii : ∀ (y : Gf) (w : G) (Q : Finset ι), Integrable (fun z => a z * φ (w * z, y) Q) μ := fun y w Q =>
    (ha.cont.mul ((continuous_apply Q).comp ((hφ y).comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport ca.mul_right
  refine ⟨⟨J, Jo, ⟨fun k hk' x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, smth_convForm ha ca hφ⟩, ?_⟩
  · funext P
    simp only [Matrix.mulVec, dotProduct, convForm]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun Q _ => (ii _ _ Q).const_mul _]
    have e : ∀ z, ∑ Q, complexify₂ (Lam (S.adp k)) P Q * (a z * φ (x.1 * k * z, x.2) Q) =
        (fun w => a w * φ (x.1 * w, x.2) P) (k * (z * k⁻¹)) := fun z => by
      have h := congrFun (he.eqK k hk' (x.1 * (k * z * k⁻¹), x.2)) P
      simp only [Matrix.mulVec, dotProduct] at h
      have e1 : x.1 * (k * z * k⁻¹) * k = x.1 * k * z := by group
      rw [e1] at h
      show _ = a (k * (z * k⁻¹)) * φ (x.1 * (k * (z * k⁻¹)), x.2) P
      rw [show k * (z * k⁻¹) = k * z * k⁻¹ by group, hk k hk' z, ← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q _ => by ring
    simp only [e]
    rw [integral_mul_right_eq_self (fun z => (fun w => a w * φ (x.1 * w, x.2) P) (k * z)) k⁻¹,
      integral_mul_left_eq_self (fun w => a w * φ (x.1 * w, x.2) P) k]
  · funext P
    simp only [convForm]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have := congrFun (he.inv γ hγ (x.1 * z, x.2)) P
    have e : ((γ * x).1 * z, (γ * x).2) = γ * (x.1 * z, x.2) := Prod.ext (by simp [mul_assoc]) (by simp)
    show a z * φ ((γ * x).1 * z, (γ * x).2) P = _
    rw [e, this]
  · funext P
    show ∫ z, a z * φ (x.1 * z, x.2 * u.1) P ∂μ = ((1 : ℂˣ) : ℂ) • ∫ z, a z * φ (x.1 * z, x.2) P ∂μ
    have : ∀ z, φ (x.1 * z, x.2 * u.1) = φ (x.1 * z, x.2) := fun z => by
      exact (he.lev u (x.1 * z, x.2)).trans (by show ((1 : ℂˣ) : ℂ) • φ (x.1 * z, x.2) = _; simp)
    simp [this]
  · obtain ⟨Q, hQ, h⟩ := hs
    refine ⟨(fun p : (G × Gf) × G => (p.1.1 * p.2⁻¹, p.1.2)) '' (Q ×ˢ tsupport a), (hQ.prod ca.isCompact).image (by fun_prop), fun x hx => ?_⟩
    have : ∃ P, convForm μ a φ x P ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hx (funext hh)
    obtain ⟨P, hP⟩ := this
    have : ∃ z, a z * φ (x.1 * z, x.2) P ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hP (by simp [convForm, hh])
    obtain ⟨z, hz⟩ := this
    have n1 : φ (x.1 * z, x.2) ≠ 0 := fun e => hz (by rw [e]; simp)
    obtain ⟨γ, hγ, q, hq, e⟩ := h _ n1
    refine ⟨γ, hγ, _, ⟨(q, z), ⟨hq, subset_tsupport _ (left_ne_zero_of_mul hz)⟩, rfl⟩, ?_⟩
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_mul, Prod.snd_mul] at e1 e2
    exact Prod.ext (by simp only [Prod.fst_mul]; rw [← mul_assoc, ← e1]; simp) (by simpa using e2)
end H
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section I
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
def negLeftDeriv (S : Sym G A ι κ) (a : G → ℂ) (i : ι) : G → ℂ := fun z => -dL S.toLG (S.Y i) a z
def smoothedDifferentialOrCodifferential (S : Sym G A ι κ) (M : ι → Matrix (Finset ι) (Finset ι) ℂ) (a : G → ℂ) (X : L2CochainSpace ι g) : L2CochainSpace ι g :=
  WithLp.toLp 2 fun P => ∑ i, ∑ Q, M i P Q • smoothingOp g (negLeftDeriv S a i) (X Q)
@[simp] theorem Bop_apply (M : ι → Matrix (Finset ι) (Finset ι) ℂ) (a : G → ℂ) (X : L2CochainSpace ι g) (P : Finset ι) :
    smoothedDifferentialOrCodifferential S M a X P = ∑ i, ∑ Q, M i P Q • smoothingOp g (negLeftDeriv S a i) (X Q) := rfl
theorem continuous_negLeftDeriv {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (i : ι) : Continuous (negLeftDeriv S a i) := ((ha.dL (S.Y i)).cont).neg
theorem hasCompactSupport_negLeftDeriv {a : G → ℂ} (ca : HasCompactSupport a) (i : ι) : HasCompactSupport (negLeftDeriv S a i) := (hasCompactSupport_leftDeriv₂ ca (S.Y i)).neg
theorem R0_Bop (M : ι → Matrix (Finset ι) (Finset ι) ℂ) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    {X : L2CochainSpace ι g} {φ : Frm G Gf ι} (hX : IsL2ClassOfForm g X φ) (hφ : ∀ y, Continuous fun x => φ (x, y)) :
    IsL2ClassOfForm g (smoothedDifferentialOrCodifferential S M a X) (DfOp S M (convForm g.μG a φ)) := by
  have := g.hG
  intro P
  choose φ' a' b' using hX
  choose m e using fun (i : ι) Q => integral_smul_rep_jH_eq_jH_conv (hSig0 g) g.hD g.μG (j1_cont g) (continuous_negLeftDeriv (S := S) ha i) (hasCompactSupport_negLeftDeriv ca i) (φ' Q)
  refine ⟨∑ i, ∑ Q, M i P Q • ⟨_, m i Q⟩, ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, Bop_apply, ← e, ← a']
    rfl
  · rw [DfOp_convForm M ha ca hφ, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Q _ => ?_
    show M i P Q * ∫ z, negLeftDeriv S a i z * (φ' Q).1 (x * g.j1 z) ∂g.μG = _
    congr 1
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [negLeftDeriv, b', e_j1, neg_mul]
def adjointDensity (α : G → ℂ) : G → ℂ := fun z => conj (α z⁻¹)
theorem aS_cont {α : G → ℂ} (h : Continuous α) : Continuous (adjointDensity α) :=
  Complex.continuous_conj.comp (h.comp continuous_inv)
theorem aS_cs {α : G → ℂ} (h : HasCompactSupport α) : HasCompactSupport (adjointDensity α) :=
  (h.comp_homeomorph (Homeomorph.inv G)).comp_left (g := conj) (by simp)
theorem inner_smoothingOp_left {α : G → ℂ} (hα : Continuous α) (cα : HasCompactSupport α) (v w : QuotientL2Space g) :
    ⟪smoothingOp g α v, w⟫_ℂ = ⟪v, smoothingOp g (adjointDensity α) w⟫_ℂ := by
  have := g.hG
  rw [← inner_conj_symm, smoothingOp, smoothingOp, ← integral_inner (integrable_smul_rightTranslateL2 hα cα v), ← integral_inner (integrable_smul_rightTranslateL2 (aS_cont hα) (aS_cs cα) w),
    ← integral_conj, ← integral_inv_eq_self _ g.μG]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [inner_smul_right, map_mul, adjointDensity, map_inv, inner_conj_symm]
  rw [r0_adj, inv_inv]
def SmoothedDifferentialAdjoint (S : Sym G A ι κ) (M : ι → Matrix (Finset ι) (Finset ι) ℂ) (a : G → ℂ) (ψ : L2CochainSpace ι g) : L2CochainSpace ι g :=
  WithLp.toLp 2 fun Q => ∑ i, ∑ P, conj (M i P Q) • smoothingOp g (adjointDensity (negLeftDeriv S a i)) (ψ P)
theorem Bop_adj (M : ι → Matrix (Finset ι) (Finset ι) ℂ) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    (X ψ : L2CochainSpace ι g) : ⟪smoothedDifferentialOrCodifferential S M a X, ψ⟫_ℂ = ⟪X, SmoothedDifferentialAdjoint S M a ψ⟫_ℂ := by
  simp only [inner_hc, Bop_apply, SmoothedDifferentialAdjoint, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_smoothingOp_left (continuous_negLeftDeriv (S := S) ha _) (hasCompactSupport_negLeftDeriv ca _)]
  refine Eq.trans Finset.sum_comm (Eq.trans ?_ Finset.sum_comm)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
theorem rightTranslateL2_j1_smoothingOp {α : G → ℂ} (hα : Continuous α) (cα : HasCompactSupport α) (k : G) (v : QuotientL2Space g) :
    rightTranslateL2 g (g.j1 k) (smoothingOp g α v) = smoothingOp g (fun z => α (k⁻¹ * z * k)) (rightTranslateL2 g (g.j1 k) v) := by
  have := g.hG
  rw [smoothingOp, ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_rightTranslateL2 hα cα v), smoothingOp]
  set F : G → QuotientL2Space g := fun w => α w • rightTranslateL2 g (g.j1 k) (rightTranslateL2 g (g.j1 w) v) with hF
  have e : ∀ z, α (k⁻¹ * z * k) • rightTranslateL2 g (g.j1 z) (rightTranslateL2 g (g.j1 k) v) = (fun y => F (k⁻¹ * y)) (z * k) := fun z => by
    simp only [hF]
    rw [← r0_mul, ← r0_mul, ← map_mul, ← map_mul, mul_assoc]
    simp
  have e1 : ∀ x, rightTranslateL2 g (g.j1 k) (α x • rightTranslateL2 g (g.j1 x) v) = F x := fun x => map_smul _ _ _
  simp only [e, e1]
  exact (integral_mul_left_eq_self (μ := g.μG) F k⁻¹).symm.trans (integral_mul_right_eq_self (μ := g.μG) (fun y => F (k⁻¹ * y)) k).symm
theorem smoothingOp_sum {I : Type} [Fintype I] (c : I → ℂ) {α : I → G → ℂ} (hα : ∀ l, Continuous (α l))
    (cα : ∀ l, HasCompactSupport (α l)) (v : QuotientL2Space g) :
    smoothingOp g (fun z => ∑ l, c l * α l z) v = ∑ l, c l • smoothingOp g (α l) v := by
  simp only [smoothingOp, Finset.sum_smul, mul_smul]
  have i : ∀ l, Integrable (fun z => c l • α l z • rightTranslateL2 g (g.j1 z) v) g.μG := fun l => (integrable_smul_rightTranslateL2 (hα l) (cα l) v).smul (c l)
  rw [integral_finsetSum _ fun l _ => i l]
  exact Finset.sum_congr rfl fun l _ => integral_smul _ _
theorem smoothingOp_sum_smul {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) {I : Type} (s : Finset I) (c : I → ℂ) (v : I → QuotientL2Space g) :
    smoothingOp g a (∑ l ∈ s, c l • v l) = ∑ l ∈ s, c l • smoothingOp g a (v l) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [smoothingOp]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, smoothingOp_add ha ca, smoothingOp_smul, ih]
theorem negLeftDeriv_conj {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (hk : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {k : G} (hK : k ∈ S.K) (i : ι) (z : G) :
    negLeftDeriv S a i (k⁻¹ * z * k) = ∑ l, ((S.adp k l i : ℝ) : ℂ) * negLeftDeriv S a l z := by
  have hW : (S.Y i).1 * S.toLG.r k⁻¹ = S.toLG.r k⁻¹ * ∑ l, S.adp k l i • (S.Y l).1 := by
    have h := S.adjointNoncompactEq k hK i
    have e : S.toLG.r k⁻¹ * S.toLG.r k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e' : S.toLG.r k * S.toLG.r k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc (S.Y i).1 * S.toLG.r k⁻¹ = S.toLG.r k⁻¹ * (S.toLG.r k * (S.Y i).1) * S.toLG.r k⁻¹ := by
          rw [← mul_assoc, e, one_mul]
      _ = _ := by
          have h' : S.toLG.r k * (S.Y i).1 = (∑ l, S.adp k l i • (S.Y l).1) * S.toLG.r k := h
          rw [h', mul_assoc, mul_assoc, e', mul_one]
  have h1 := dL_mul_right (φ := a) (L := S.toLG) (S.Y i) k (k⁻¹ * z)
  have h2 := (ha.shR k).dL_mul_left_eq_sum k⁻¹ hW z
  have h3 : (fun y => (fun y => a (y * k)) (k⁻¹ * y)) = a := by
    funext y
    have := hk k⁻¹ (S.K.inv_mem hK) y
    simpa using this
  simp only [h3] at h2
  simp only [negLeftDeriv]
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.real_smul]; ring
theorem sum_alg {E J : Type} [AddCommGroup E] [Module ℂ E] [Fintype J] [DecidableEq J] (L : Matrix J J ℂ) (M : ι → Matrix J J ℂ)
    (c : ι → ι → ℂ) (cochainHeckeHom : ∀ l, ∑ i, c l i • (L * M i) = M l * L) (Y Z : ι → J → E) (hZ : ∀ i R, Z i R = ∑ l, c l i • Y l R) (P : J) :
    ∑ Q, L P Q • ∑ i, ∑ R, M i Q R • Z i R = ∑ l, ∑ Q, M l P Q • ∑ R, L Q R • Y l R := by
  have e1 : ∑ Q, L P Q • ∑ i, ∑ R, M i Q R • Z i R = ∑ i, ∑ R, (L * M i) P R • Z i R := by
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
  have e2 : ∑ l, ∑ Q, M l P Q • ∑ R, L Q R • Y l R = ∑ l, ∑ R, (M l * L) P R • Y l R := by
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [e1, e2]
  simp only [← cochainHeckeHom, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, hZ, Finset.smul_sum, smul_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm) (Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun l _ => ?_))
  refine Eq.trans Finset.sum_comm ?_
  simp only [mul_comm]
theorem Bop_K {M : ι → Matrix (Finset ι) (Finset ι) ℂ} {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    (hk : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {k : G} (hK : k ∈ S.K)
    (cochainHeckeHom : ∀ l, ∑ i, ((S.adp k l i : ℝ) : ℂ) • (complexify₂ (Lam (S.adp k)) * M i) = M l * complexify₂ (Lam (S.adp k))) (X : L2CochainSpace ι g) :
    smoothedDifferentialOrCodifferential S M a (matOp (complexify₂ (Lam (S.adp k))) (rightTranslateL2 g (g.j1 k)) X) = matOp (complexify₂ (Lam (S.adp k))) (rightTranslateL2 g (g.j1 k)) (smoothedDifferentialOrCodifferential S M a X) := by
  ext P
  have c1 := fun i => continuous_negLeftDeriv (S := S) ha i
  have c2 := fun i => hasCompactSupport_negLeftDeriv (S := S) ca i
  have e := sum_alg (E := QuotientL2Space g) (complexify₂ (Lam (S.adp k))) M (fun l i => ((S.adp k l i : ℝ) : ℂ)) cochainHeckeHom
    (fun l R => smoothingOp g (negLeftDeriv S a l) (rightTranslateL2 g (g.j1 k) (X R))) (fun i R => rightTranslateL2 g (g.j1 k) (smoothingOp g (negLeftDeriv S a i) (X R))) (fun i R => by
      rw [rightTranslateL2_j1_smoothingOp (c1 i) (c2 i)]
      simp only [negLeftDeriv_conj ha hk hK]
      exact smoothingOp_sum _ c1 c2 _) P
  simp only [Bop_apply, mOp_apply, smoothingOp_sum_smul (c1 _) (c2 _), map_sum, map_smul]
  exact e.symm
end I
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section K
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
theorem bdd_of {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (hc : Continuous c) (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) (hs : HasCompactSupportMod Γ c) : IsBoundedForm₂ c := by
  obtain ⟨Q, hQ, h⟩ := hs
  obtain ⟨C, hC'⟩ := hQ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases e : c x = 0
  · rw [e, norm_zero]; exact le_max_right _ _
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := h x e
    rw [hi γ hγ q]
    exact (hC' q hq).trans (le_max_left _ _)
theorem inner_matOp_compact_left {k : G} (hk : k ∈ S.K) (x y : L2CochainSpace ι g) :
    ⟪matOp (complexify₂ (Lam (S.adp k))) (rightTranslateL2 g (g.j1 k)) x, y⟫_ℂ = ⟪x, matOp (complexify₂ (Lam (S.adp k⁻¹))) (rightTranslateL2 g (g.j1 k⁻¹)) y⟫_ℂ := by
  have := inner_matL_left g (complexify₂ (Lam (S.adp k))) (g.j1 k) x y
  rw [conjTranspose_cpx_Lam, ← S.adp_inv_eq_transpose hk, ← map_inv] at this
  exact this
def IsCompactEquivariantSymbol (S : Sym G A ι κ) (M : ι → Matrix (Finset ι) (Finset ι) ℂ) : Prop := ∀ k ∈ S.K, ∀ l,
  ∑ i, ((S.adp k l i : ℝ) : ℂ) • (complexify₂ (Lam (S.adp k)) * M i) = M l * complexify₂ (Lam (S.adp k))
theorem Bad_K {M : ι → Matrix (Finset ι) (Finset ι) ℂ} (cochainHeckeHom : IsCompactEquivariantSymbol S M) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    (hk : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {ψ : L2CochainSpace ι g} (hψ : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q))) (rightTranslateL2 g (g.j1 q)) ψ = ψ)
    {k : G} (hK : k ∈ S.K) : matOp (complexify₂ (Lam (S.adp k))) (rightTranslateL2 g (g.j1 k)) (SmoothedDifferentialAdjoint S M a ψ) = SmoothedDifferentialAdjoint S M a ψ := by
  have hK' := S.K.inv_mem hK
  refine ext_inner_right ℂ fun X => ?_
  rw [inner_matOp_compact_left hK, ← inner_conj_symm, ← Bop_adj M ha ca, Bop_K ha ca hk hK' (cochainHeckeHom _ hK'), inner_matOp_compact_left hK', inv_inv, hψ k hK, Bop_adj M ha ca,
    inner_conj_symm]
theorem Bad_lev {M : ι → Matrix (Finset ι) (Finset ι) ℂ} {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {ψ : L2CochainSpace ι g} {u : Gf}
    (hu : matOp 1 (rightTranslateL2 g (g.j2 u)) ψ = ψ) : matOp 1 (rightTranslateL2 g (g.j2 u)) (SmoothedDifferentialAdjoint S M a ψ) = SmoothedDifferentialAdjoint S M a ψ := by
  ext P
  have e : ∀ Q, rightTranslateL2 g (g.j2 u) (ψ Q) = ψ Q := fun Q => by
    conv_rhs => rw [← hu]
    exact (mOp_one _ ψ Q).symm
  rw [mOp_one]
  simp only [SmoothedDifferentialAdjoint, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [rightTranslateL2_j2_smoothingOp (aS_cont (continuous_negLeftDeriv ha i)) (aS_cs (hasCompactSupport_negLeftDeriv ca i)), e]
end K
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section L
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
theorem int_R0 {X X' : L2CochainSpace ι g} {c c' : Frm G Gf ι} (h : IsL2ClassOfForm g X c) (h' : IsL2ClassOfForm g X' c') :
    Integrable (fun x => ∑ P, c (g.e x) P * conj (c' (g.e x) P)) (g.μ.restrict g.D) := by
  refine integrable_finsetSum _ fun P _ => ?_
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  refine ((φ.2.2.2.1).integrable_mul (φ'.2.2.2.1).star).congr (.of_forall fun x => ?_)
  simp only [Pi.star_apply, Pi.mul_apply, b, b']
  rfl
theorem Bad_rep {M : ι → Matrix (Finset ι) (Finset ι) ℂ} {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (Jc : IsCompact (J : Set Gf)) {ψ : L2CochainSpace ι g}
    (hu : ∀ u ∈ J, matOp 1 (rightTranslateL2 g (g.j2 u)) ψ = ψ) (P : Finset ι) :
    ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = SmoothedDifferentialAdjoint S M a ψ P := by
  have e : ∀ Q, ∀ k ∈ J, rightTranslateL2 g (g.j2 k) (ψ Q) = ψ Q := fun Q k hk => by
    conv_rhs => rw [← hu k hk]
    exact (mOp_one _ ψ Q).symm
  choose f hf using fun (i : ι) Q => exists_continuous_eq_smoothingOp (aS_cont (continuous_negLeftDeriv (S := S) ha i)) (aS_cs (hasCompactSupport_negLeftDeriv ca i)) Jo Jc (e Q)
  refine ⟨∑ i, ∑ Q, conj (M i Q P) • f i Q, ?_⟩
  simp only [map_sum, map_smul, hf]
  rfl
theorem Bad_zero {M : ι → Matrix (Finset ι) (Finset ι) ℂ} (cochainHeckeHom : IsCompactEquivariantSymbol S M) {a : G → ℂ}
    (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a)
    (hk : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (Jc : IsCompact (J : Set Gf))
    {ψ : L2CochainSpace ι g} (hu : ∀ u ∈ J, matOp 1 (rightTranslateL2 g (g.j2 u)) ψ = ψ)
    (hψ : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q))) (rightTranslateL2 g (g.j1 q)) ψ = ψ)
    (ho : ∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (DfOp S M b) → ⟪X, ψ⟫_ℂ = 0) : SmoothedDifferentialAdjoint S M a ψ = 0 := by
  set y := SmoothedDifferentialAdjoint S M a ψ with hy
  choose φ hφ using Bad_rep (M := M) ha ca Jo Jc hu
  set f : Frm G Gf ι := fun x P => (φ P).1 (g.e.symm x) with hf
  have hR : IsL2ClassOfForm g y f := fun P => ⟨φ P, hφ P, fun x => by simp [hf]⟩
  have fc : Continuous f := continuous_pi fun P => (φ P).2.1.comp g.e.symm.continuous
  have fi : ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x := by
    rintro _ ⟨γ, hγ, rfl⟩ x
    funext P
    have := (φ P).2.2.1 γ hγ (g.e.symm x)
    show (φ P).1 (g.e.symm (g.e γ * x)) = (φ P).1 (g.e.symm x)
    rw [map_mul, g.e.symm_apply_apply]
    exact this
  have fK : ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ f (x.1 * k, x.2) = f x := fun k hK x => by
    have h1 := R0_mOp g hR (complexify₂ (Lam (S.adp k))) (g.j1 k)
    rw [hy, Bad_K cochainHeckeHom ha ca hk hψ hK, ← hy] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g h1 hR) x
    rw [← h2]
    funext P
    simp only [Matrix.mulVec, dotProduct, e_j1']
    exact Finset.sum_congr rfl fun Q _ => by rw [show x * (k, (1 : Gf)) = (x.1 * k, x.2) from Prod.ext rfl (by simp)]
  have fJ : ∀ u ∈ J, ∀ x : G × Gf, f (x.1, x.2 * u) = f x := fun u hU x => by
    have h1 := isL2ClassOfForm_rightTranslate g hR (g.j2 u)
    rw [show matOp 1 (rightTranslateL2 g (g.j2 u)) y = y from Bad_lev ha ca (hu u hU)] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g h1 hR) x
    rw [← h2, e_j2']
    rw [show x * ((1 : G), u) = (x.1, x.2 * u) from Prod.ext (by simp) rfl]
  have key : ∀ h₀ : g.H, ∀ P, f (g.e h₀) P = 0 := fun h₀ => by
    have cpK : IsCompact (((S.K.prod J).comap g.e.toMulEquiv.toMonoidHom : Subgroup g.H) : Set g.H) := by
      have : (((S.K.prod J).comap g.e.toMulEquiv.toMonoidHom : Subgroup g.H) : Set g.H) = g.e.symm '' ((S.K : Set G) ×ˢ (J : Set Gf)) := by
        ext x
        simp only [Subgroup.coe_comap, Set.mem_preimage, Subgroup.coe_prod]
        constructor
        · exact fun h => ⟨_, h, g.e.symm_apply_apply x⟩
        · rintro ⟨p, hproj, rfl⟩
          show g.e (g.e.symm p) ∈ _
          rwa [g.e.apply_symm_apply]
      rw [this]
      exact (S.cpt.prod Jc).image g.e.symm.continuous
    obtain ⟨χ, c1, c2, c3, c4, c5, Q, hQ, c6⟩ := cut_gen g.disc cpK h₀
    have := g.hG
    set φc : Frm G Gf ι := fun x => (χ (g.e.symm x) : ℂ) • f x with hc'
    have χK : ∀ k ∈ S.K, ∀ x : G × Gf, χ (g.e.symm (x.1 * k, x.2)) = χ (g.e.symm x) := fun k hK x => by
      have := c4 (g.j1 k) (by
        show g.e (g.j1 k) ∈ S.K.prod J
        rw [e_j1']; exact ⟨hK, J.one_mem⟩) (g.e.symm x)
      rw [← this]
      congr 1
      apply g.e.injective
      rw [map_mul, e_j1', g.e.apply_symm_apply, g.e.apply_symm_apply]
      exact Prod.ext rfl (by simp)
    have χJ : ∀ u ∈ J, ∀ x : G × Gf, χ (g.e.symm (x.1, x.2 * u)) = χ (g.e.symm x) := fun u hU x => by
      have := c4 (g.j2 u) (by
        show g.e (g.j2 u) ∈ S.K.prod J
        rw [e_j2']; exact ⟨S.K.one_mem, hU⟩) (g.e.symm x)
      rw [← this]
      congr 1
      apply g.e.injective
      rw [map_mul, e_j2', g.e.apply_symm_apply, g.e.apply_symm_apply]
      exact Prod.ext (by simp) rfl
    have χΓ : ∀ γ ∈ latticeImage g, ∀ x : G × Gf, χ (g.e.symm (γ * x)) = χ (g.e.symm x) := by
      rintro _ ⟨γ, hγ, rfl⟩ x
      show χ (g.e.symm (g.e γ * x)) = _
      rw [map_mul, g.e.symm_apply_apply]
      exact c3 γ hγ _
    have hcc : Continuous φc := ((Complex.continuous_ofReal.comp (c1.comp g.e.symm.continuous))).smul fc
    have hcy : ∀ y, Continuous fun x => φc (x, y) := fun y => hcc.comp (continuous_id.prodMk continuous_const)
    have hci : ∀ γ ∈ latticeImage g, ∀ x, φc (γ * x) = φc x := fun γ hγ x => by
      simp only [hc', χΓ γ hγ, fi γ hγ]
    have he : IsEquivariantForm₃ S (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ J) φc := ⟨fun k hK x => by
      simp only [hc', Matrix.mulVec_smul, χK k hK, fK k hK], hci, fun u x => by
      show φc (x.1, x.2 * u.1) = ((1 : ℂˣ) : ℂ) • φc x
      simp only [hc', χJ u.1 u.2, fJ u.1 u.2]
      simp⟩
    have hs : HasCompactSupportMod (latticeImage g) φc := by
      refine ⟨g.e '' Q, hQ.image g.e.continuous, fun x hx => ?_⟩
      have n : χ (g.e.symm x) ≠ 0 := fun e => hx (by simp [hc', e])
      obtain ⟨γ, hγ, q, hq, e⟩ := c6 _ n
      refine ⟨g.e γ, e_mem g hγ, g.e q, ⟨q, hq, rfl⟩, ?_⟩
      rw [← map_mul, ← e, g.e.apply_symm_apply]
    obtain ⟨Xc, hX⟩ := exists_R0 g hcc hci (bdd_of hcc hci hs)
    have tb := isCompactTestForm_convForm (μ := g.μG) Jo ha ca hk hcy he hs
    have h0 := ho _ _ tb (R0_Bop M ha ca hX hcy)
    rw [Bop_adj M ha ca, ← hy, inner_R0 g hR hX, formInnerProduct₂] at h0
    set N : g.H → ℝ := fun h => ∑ P, χ h * ‖f (g.e h) P‖ ^ 2 with hN
    have eN : ∀ h, ∑ P, f (g.e h) P * conj (φc (g.e h) P) = ((N h : ℝ) : ℂ) := fun h => by
      simp only [hN, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [hc', g.e.symm_apply_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [mul_left_comm, Complex.mul_conj']
    have I := int_R0 hR hX
    simp only [eN] at I h0
    have N0 : ∀ h, 0 ≤ N h := fun h => Finset.sum_nonneg fun P _ => mul_nonneg (c2 h) (by positivity)
    have hNi : Integrable N (g.μ.restrict g.D) := by simpa using I.re
    have z : ∫ x in g.D, N x ∂g.μ = 0 := by
      rw [integral_complex_ofReal] at h0
      exact_mod_cast h0
    have ae := (integral_eq_zero_iff_of_nonneg N0 hNi).1 z
    have Nc : Continuous N := continuous_finsetSum _ fun P _ => c1.mul
      (((continuous_apply P).comp (fc.comp g.e.continuous)).norm.pow 2)
    have Fz := SymplecticTransfer.WhittakerL2Bounds.zero_of_norm g.hD (f := fun h => ((Real.sqrt (N h) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp Nc.sqrt) (fun γ hγ h => by
        have : N (γ * h) = N h := by
          simp only [hN, c3 γ hγ, map_mul, fi _ (e_mem g hγ)]
        simp only [this]) (by
        refine (lintegral_congr_ae (ae.mono fun h hh => ?_)).trans lintegral_zero
        simp [show N h = 0 from hh])
    have z1 := congrFun Fz h₀
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at z1
    have z2 := (Real.sqrt_eq_zero (N0 h₀)).1 z1
    have z3 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => mul_nonneg (c2 h₀) (by positivity)).1 z2
    intro P
    have z4 := z3 P (Finset.mem_univ _)
    simpa [c5.ne'] using z4
  have : f = 0 := by
    funext x
    ext P
    have := key (g.e.symm x) P
    simpa using this
  ext P
  rw [← hφ P, show φ P = 0 from Subtype.ext (funext fun x => ?_), map_zero]
  · rfl
  · have := congrFun (congrFun this (g.e x)) P
    simpa [hf] using this
end L
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section N
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
theorem smooth_matrixCoefficient_of_smoothVector₂ {v : g.π.E} (hv : S.SmV g.π1 v) (w : g.π.E) : IsLocallySmoothRestriction S.toLG fun z => ⟪w, g.π1.ρ z v⟫_ℂ := fun x => by
  obtain ⟨F, h1, h2⟩ := hv x
  exact ⟨fun a => ⟪w, F a⟫_ℂ, ((innerSL ℂ w).restrictScalars ℝ).contDiff.comp h1, by filter_upwards [h2] with y hy; rw [hy]⟩
theorem leftDeriv_matrixCoefficient_one {v : g.π.E} (hv : S.SmV g.π1 v) (w : g.π.E) (Z : S.g) :
    dL S.toLG Z (fun z => ⟪w, g.π1.ρ z v⟫_ℂ) 1 = ⟪w, S.DL g.π1 Z v⟫_ℂ := by
  have h := SmoothVectorEstimates.hD0 (S := S) (π := g.π1) (v := v) hv Z
  have h2 := SmoothVectorEstimates.cL (innerSL ℂ w) h
  simp only [dL, mul_one]
  exact h2.deriv
theorem inner_incl_smoothingOp {α : G → ℂ} (hα : Continuous α) (cα : HasCompactSupport α) (w v : g.π.E) :
    ⟪incl g w, smoothingOp g α (incl g v)⟫_ℂ = ∫ z, α z * ⟪w, g.π1.ρ z v⟫_ℂ ∂g.μG := by
  rw [smoothingOp, ← integral_inner (integrable_smul_rightTranslateL2 hα cα _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [inner_smul_right, ← incl_rho]
  rfl
theorem weak_eq (hB : Bump S g.μG) {M : ι → Matrix (Finset ι) (Finset ι) ℂ} {ψ : L2CochainSpace ι g}
    (hz : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) → ∀ X : L2CochainSpace ι g,
      ⟪smoothedDifferentialOrCodifferential S M (fun x => (a x : ℂ)) X, ψ⟫_ℂ = 0)
    {w : Finset ι → g.π.E} (hw : ∀ P, ψ P = incl g (w P)) {u : Finset ι → g.π.E} (hu : ∀ P, S.SmV g.π1 (u P)) :
    ∑ P, ⟪w P, ∑ j, ∑ Q, M j P Q • S.DL g.π1 (S.Y j) (u Q)⟫_ℂ = 0 := by
  have := g.hG
  set Gc : Finset ι → Finset ι → G → ℂ := fun P Q z => ⟪w P, g.π1.ρ z (u Q)⟫_ℂ with hG
  have gs : ∀ P Q, IsLocallySmoothRestriction S.toLG (Gc P Q) := fun P Q => smooth_matrixCoefficient_of_smoothVector₂ (hu Q) _
  set Hc : G → ℂ := fun z => ∑ P, ∑ j, ∑ Q, M j P Q * dL S.toLG (S.Y j) (Gc P Q) z with hH
  have hc : Continuous Hc := continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun Q _ =>
    continuous_const.mul ((gs P Q).dL _).cont
  have e0 : ∑ P, ⟪w P, ∑ j, ∑ Q, M j P Q • S.DL g.π1 (S.Y j) (u Q)⟫_ℂ = Hc 1 := by
    simp only [hH, inner_sum, inner_smul_right, hG, leftDeriv_matrixCoefficient_one (hu _)]
  have key : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) →
      ∫ z, (a z : ℂ) * Hc z ∂g.μG = 0 := fun a a1 a2 a3 => by
    have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
    have cc := hasCompactSupport_ofReal_comp a2
    set X : L2CochainSpace ι g := WithLp.toLp 2 fun Q => incl g (u Q) with hX
    have hXQ : ∀ Q, X Q = incl g (u Q) := fun _ => rfl
    have h := hz a a1 a2 a3 X
    rw [inner_eq_zero_symm, inner_hc] at h
    have e1 : ∀ P j Q, ⟪incl g (w P), smoothingOp g (negLeftDeriv S (fun x => (a x : ℂ)) j) (incl g (u Q))⟫_ℂ =
        ∫ z, (a z : ℂ) * dL S.toLG (S.Y j) (Gc P Q) z ∂g.μG := fun P j Q => by
      rw [inner_incl_smoothingOp (continuous_negLeftDeriv ac j) (hasCompactSupport_negLeftDeriv cc j)]
      simp only [negLeftDeriv, neg_mul, integral_neg]
      rw [integration_by_parts_left_derivative ac cc (smooth_matrixCoefficient_of_smoothVector₂ (hu Q) _), neg_neg]
    simp only [Bop_apply, hw, hXQ, inner_sum, inner_smul_right, e1] at h
    have ii : ∀ P j Q, Integrable (fun z => (a z : ℂ) * (M j P Q * dL S.toLG (S.Y j) (Gc P Q) z)) g.μG := fun P j Q =>
      ((continuous_ofReal_comp a1.cont).mul (continuous_const.mul ((gs P Q).dL _).cont)).integrable_of_hasCompactSupport cc.mul_right
    simp only [hH, Finset.mul_sum]
    rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun Q _ => ii P j Q]
    refine Eq.trans (Finset.sum_congr rfl fun P _ => ?_) h
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun Q _ => ii P j Q]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun Q _ => ii P j Q]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [mul_left_comm (a _ : ℂ) (M j P Q)]
    exact integral_const_mul _ _
  rw [e0]
  by_contra hne
  have pos : 0 < ‖Hc 1‖ := norm_pos_iff.2 hne
  have tt : Tendsto (fun z => ‖Hc z - Hc 1‖) (𝓝 1) (𝓝 0) := by simpa using ((hc.tendsto 1).sub_const (Hc 1)).norm
  have near1 : ∀ᶠ z in 𝓝 (1 : G), ‖Hc z - Hc 1‖ ≤ ‖Hc 1‖ / 2 := tt.eventually (eventually_le_nhds (half_pos pos))
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := hB _ near1
  have n := near (a1.cont.integrable_of_hasCompactSupport a2) a3 a4
    ((continuous_ofReal_comp a1.cont).smul hc |>.integrable_of_hasCompactSupport (hasCompactSupport_ofReal_comp a2).smul_right) fun x hx => a5 x hx
  simp only [smul_eq_mul, key a a1 a2 a6, zero_sub, norm_neg] at n
  linarith
end N
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section O
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
open WedgeContractionCliffordRelations BasicFormProjection
theorem adp_mulVec_row_eq_single {k : G} (hk : k ∈ S.K) (l : ι) : (S.adp k) *ᵥ (fun i => S.adp k l i) = Pi.single l 1 := by
  have ao : S.adp k * (S.adp k)ᵀ = 1 := mul_eq_one_comm.1 (S.adjointP_orthogonal k hk)
  funext m
  have := congrFun (congrFun ao m) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, this]
theorem isCompactEquivariantSymbol_exteriorDeriv (S : Sym G A ι κ) : IsCompactEquivariantSymbol S (exteriorDerivSymbol ι) := fun k hk l => by
  have e2 : ∑ i, ((S.adp k l i : ℝ) : ℂ) • (complexify₂ (Lam (S.adp k)) * eps ℂ i) = complexify₂ (Lam (S.adp k)) * wd fun i => S.adp k l i := by
    simp only [wd, Finset.mul_sum, mul_smul_comm]
  show ∑ i, ((S.adp k l i : ℝ) : ℂ) • (complexify₂ (Lam (S.adp k)) * eps ℂ i) = eps ℂ l * complexify₂ (Lam (S.adp k))
  rw [e2, L_w, adp_mulVec_row_eq_single hk]
  congr 1
  simp [wd, Pi.single_apply]
theorem isCompactEquivariantSymbol_codifferential (S : Sym G A ι κ) : IsCompactEquivariantSymbol S (codifferentialSymbol ι) := fun k hk l => by
  have e2 : ∑ i, ((S.adp k l i : ℝ) : ℂ) • (complexify₂ (Lam (S.adp k)) * -(eps ℂ i)ᵀ) = -(complexify₂ (Lam (S.adp k)) * contr fun i => S.adp k l i) := by
    simp only [contr, Finset.mul_sum, mul_smul_comm, mul_neg, smul_neg, Finset.sum_neg_distrib]
  show ∑ i, ((S.adp k l i : ℝ) : ℂ) • (complexify₂ (Lam (S.adp k)) * -(eps ℂ i)ᵀ) = -(eps ℂ l)ᵀ * complexify₂ (Lam (S.adp k))
  rw [e2, L_c _ (S.adjointP_orthogonal k hk), adp_mulVec_row_eq_single hk, neg_mul]
  congr 2
  simp [contr, Pi.single_apply]
structure IsHarmonicCochain (S : Sym G A ι κ) (g : Glob G Gf) (J : Subgroup Gf) (ψ : L2CochainSpace ι g) : Prop where
  lev : ∀ u ∈ J, matOp 1 (rightTranslateL2 g (g.j2 u)) ψ = ψ
  eqK : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q))) (rightTranslateL2 g (g.j1 q)) ψ = ψ
  od : ∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (dExt S b) → ⟪X, ψ⟫_ℂ = 0
  harmonicOrthogonalCodifferential : ∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (dCod S b) → ⟪X, ψ⟫_ℂ = 0
theorem weak_all (hB : Bump S g.μG) {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (Jc : IsCompact (J : Set Gf)) {ψ : L2CochainSpace ι g}
    (h : IsHarmonicCochain S g J ψ) {w : Finset ι → g.π.E} (hw : ∀ P, ψ P = incl g (w P)) {u : Finset ι → g.π.E} (hu : ∀ P, S.SmV g.π1 (u P)) :
    ∑ P, inner ℂ (w P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
    ∑ P, inner ℂ (w P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 := by
  have hz : ∀ M, IsCompactEquivariantSymbol S M → (∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (DfOp S M b) → ⟪X, ψ⟫_ℂ = 0) →
      ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) → ∀ X : L2CochainSpace ι g,
      ⟪smoothedDifferentialOrCodifferential S M (fun x => (a x : ℂ)) X, ψ⟫_ℂ = 0 := fun M cochainHeckeHom ho a a1 a2 a3 X => by
    have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
    rw [Bop_adj M ac (hasCompactSupport_ofReal_comp a2), Bad_zero cochainHeckeHom ac (hasCompactSupport_ofReal_comp a2) (fun k hk x => by simp only [a3 k hk x]) Jo Jc h.lev h.eqK ho, inner_zero_right]
  have e1 := weak_eq hB (hz (exteriorDerivSymbol ι) (isCompactEquivariantSymbol_exteriorDeriv S) h.od) hw hu
  have e2 := weak_eq hB (hz (codifferentialSymbol ι) (isCompactEquivariantSymbol_codifferential S) fun X b hb hX => h.harmonicOrthogonalCodifferential X b hb (by rwa [Df_C] at hX)) hw hu
  constructor
  · refine Eq.trans (Finset.sum_congr rfl fun P _ => ?_) e1
    congr 1
    simp [Finset.sum_apply, matrixTensorOperator, exteriorDerivSymbol]
  · have : ∀ P, (∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P = -∑ j, ∑ Q, codifferentialSymbol ι j P Q • S.DL g.π1 (S.Y j) (u Q) := fun P => by
      simp [Finset.sum_apply, matrixTensorOperator, codifferentialSymbol]
    simp only [this, inner_neg_right, Finset.sum_neg_distrib, e2, neg_zero]
def inclL2LinearMap : g.π.E →ₗ[ℂ] QuotientL2Space g where
  toFun := incl g
  map_add' := incl_add g
  map_smul' := incl_smul g
theorem incl_inj : Function.Injective (incl g) := fun a b h => by
  have := congrArg (fun x : QuotientL2Space g => x.1) h
  exact Subtype.ext this
theorem mem_Sm_of_isHarmonicCochain {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) {ψ : L2CochainSpace ι g} (h : IsHarmonicCochain S g J ψ) {w : Finset ι → g.π.E}
    (hw : ∀ P, ψ P = incl g (w P)) (P : Finset ι) : w P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2 := by
  refine Filter.mem_of_superset (Jo.mem_nhds J.one_mem) fun s hs => incl_inj ?_
  rw [incl_rho, ← hw]
  have := congrArg (fun x : L2CochainSpace ι g => x P) (h.lev s hs)
  simp only [mOp_one] at this
  exact this
theorem harmonic_fixed_K {J : Subgroup Gf} {ψ : L2CochainSpace ι g} (h : IsHarmonicCochain S g J ψ) {w : Finset ι → g.π.E}
    (hw : ∀ P, ψ P = incl g (w P)) {k : G} (hk : k ∈ S.K) :
    matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap w = w := by
  funext P
  apply incl_inj
  have := congrArg (fun x : L2CochainSpace ι g => x P) (h.eqK k hk)
  simp only [mOp_apply, hw] at this
  rw [← this]
  show inclL2LinearMap _ = _
  simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun Q _ => ?_
  congr 1
  exact incl_rho g _ _
end O
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section R
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
open Matrix FirstOrderOperators WedgeContractionCliffordRelations BasicFormProjection BasicFormExactness
theorem eps_H (i : ι) : (eps ℂ i)ᴴ = (eps ℂ i)ᵀ := by
  ext P Q
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  show star (if i ∉ P ∧ Q = insert i P then (-1 : ℂ) ^ (P.filter (· < i)).card else 0) =
    (if i ∉ P ∧ Q = insert i P then (-1 : ℂ) ^ (P.filter (· < i)).card else 0)
  split_ifs <;> simp
theorem wd_H (v : ι → ℝ) : (wd v)ᴴ = contr v := by
  simp only [wd, contr, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, eps_H]
  simp
theorem contr_H (v : ι → ℝ) : (contr v)ᴴ = wd v := by
  rw [← wd_H, Matrix.conjTranspose_conjTranspose]
variable {r : ℕ}
theorem P_herm (z : Fin r → ι → ℝ) (j : Fin r) : (P z j)ᴴ = P z j := by
  simp only [P, Matrix.conjTranspose_mul, wd_H, contr_H]
theorem conjTranspose_list_prod_projections {z : Fin r → ι → ℝ} (o : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0) (l : List (Fin r)) :
    ((l.map (P z)).prod)ᴴ = (l.map (P z)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, ih, P_herm]
    exact (commute_list_prod_P (fun j => P_P o j a) l).eq
theorem proj_H {z : Fin r → ι → ℝ} (o : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0) : (proj z)ᴴ = proj z := conjTranspose_list_prod_projections o _
theorem keyT {z : Fin r → ι → ℝ} (o : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0) (i : ι) :
    (eps ℂ i)ᵀ * proj z = proj z * (eps ℂ i)ᵀ - ∑ j, z j i • (proj z * contr (z j)) := by
  have := congrArg Matrix.conjTranspose (key o i)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, proj_H o,
    eps_H, wd_H, star_trivial] using this
def horizontalProjection (z : CentralDirections S r) (c : Frm G Gf ι) : Frm G Gf ι := fun x => proj z.z *ᵥ c x
variable (z : CentralDirections S r) {c : Frm G Gf ι}
theorem smth_hproj (hc : IsSmoothForm₂ S c) : IsSmoothForm₂ S (horizontalProjection z c) := fun y => (hc y).comp (mvL (proj z.z)).contDiff
theorem dRight_hp (hc : IsSmoothForm₂ S c) (Z : S.g) (x : G × Gf) : dRight S Z (horizontalProjection z c) x = proj z.z *ᵥ dRight S Z c x :=
  rightDeriv_mulVec (hc x.2) _ Z x.1
theorem sum_central_dRight_eq_zero (hc : IsSmoothForm₂ S c) (hz : ∀ j s (x : G × Gf), c (x.1 * S.ex (z.Z j) s, x.2) = c x) (x : G × Gf) (j : Fin r) :
    ∑ l, z.z j l • dRight S (S.Y l) c x = 0 := by
  have h := dR_eq_sum_smul_basis (hc x.2) (z.Z j) (z.z j) (z.hZ j) x.1
  have e : UnitaryBaseChange.rightLieDerivative₂ S.toLG (z.Z j) (fun w => c (w, x.2)) x.1 = 0 := by
    have : (fun t => c (x.1 * S.ex (z.Z j) t, x.2)) = fun _ => c x := funext fun t => hz j t x
    show deriv (fun t => c (x.1 * S.ex (z.Z j) t, x.2)) 0 = 0
    rw [this]; simp
  rw [e] at h
  exact h.symm
theorem dExt_hp (hc : IsSmoothForm₂ S c) (hz : ∀ j s (x : G × Gf), c (x.1 * S.ex (z.Z j) s, x.2) = c x) (x : G × Gf) :
    dExt S (horizontalProjection z c) x = proj z.z *ᵥ dExt S c x := by
  have h0 : ∀ j, ∑ l, z.z j l • (proj z.z *ᵥ dRight S (S.Y l) c x) = 0 := fun j => by
    have := congrArg (fun v => proj z.z *ᵥ v) (sum_central_dRight_eq_zero z hc hz x j)
    simp only [mv_sum, real_smul_eq_ofReal_smul, Matrix.mulVec_smul, Matrix.mulVec_zero] at this
    simpa only [real_smul_eq_ofReal_smul] using this
  have a := alg z.orth fun i => dRight S (S.Y i) c x
  simp only [h0, smul_zero, Finset.sum_const_zero, sub_zero] at a
  simp only [dExt, dRight_hp z hc]
  exact a
theorem dCod_hp (hc : IsSmoothForm₂ S c) (hz : ∀ j s (x : G × Gf), c (x.1 * S.ex (z.Z j) s, x.2) = c x) (x : G × Gf) :
    dCod S (horizontalProjection z c) x = proj z.z *ᵥ dCod S c x := by
  simp only [dCod, dRight_hp z hc]
  rw [Matrix.mulVec_neg, mv_sum]
  congr 1
  have e : ∀ i, (eps ℂ i)ᵀ *ᵥ (proj z.z *ᵥ dRight S (S.Y i) c x) = proj z.z *ᵥ ((eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c x) -
      ∑ j, z.z j i • ((proj z.z * contr (z.z j)) *ᵥ dRight S (S.Y i) c x) := fun i => by
    rw [Matrix.mulVec_mulVec, keyT z.orth i, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
  simp only [e, Finset.sum_sub_distrib]
  have e2 : ∑ i, ∑ j, z.z j i • ((proj z.z * contr (z.z j)) *ᵥ dRight S (S.Y i) c x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrArg (fun v => (proj z.z * contr (z.z j)) *ᵥ v) (sum_central_dRight_eq_zero z hc hz x j)
    simp only [mv_sum, real_smul_eq_ofReal_smul, Matrix.mulVec_smul, Matrix.mulVec_zero] at this
    simpa only [real_smul_eq_ofReal_smul] using this
  rw [e2, sub_zero]
theorem heck_hproj_comm (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ t (horizontalProjection z c) = horizontalProjection z (heckeAction₂ t c) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => funext x; simp [heckeAction₂, horizontalProjection]
  | add a b ha hb =>
    rw [heckeAction_add_left, heckeAction_add_left, ha, hb]
    funext x
    simp [horizontalProjection, Matrix.mulVec_add]
  | single s a =>
    rw [heckeAction_single_eq_smul, heckeAction_single_eq_smul]
    funext x
    simp [horizontalProjection, Matrix.mulVec_smul]
theorem hasDegree_horizontalProjection {k : ℕ} (h : HasDegree₂ k c) : HasDegree₂ k (horizontalProjection z c) := fun x P hP => by
  have cm : Commute (proj z.z) (prj k) := proj_comm fun j => P_prj j k
  show (proj z.z *ᵥ c x) P = 0
  rw [← prj_fix (h x), Matrix.mulVec_mulVec, cm.eq, ← Matrix.mulVec_mulVec]
  exact prj_zero _ hP
theorem hp_contr (j : Fin r) (x : G × Gf) : contr (z.z j) *ᵥ horizontalProjection z c x = 0 := by
  show contr (z.z j) *ᵥ (proj z.z *ᵥ c x) = 0
  rw [Matrix.mulVec_mulVec, contr_proj z.orth, Matrix.zero_mulVec]
theorem proj_comm_K {q : G} (hq : q ∈ S.K) : Commute (proj z.z) (complexify₂ (Lam (S.adp q))) :=
  proj_Lam (S.adp q) (S.adjointP_orthogonal q hq) fun j => adp_mulVec_eq_self_of_commute S hq _ (by
    rw [← z.hZ j]; exact comm_lie S _ fun t => (z.comm j t q).symm)
theorem R0_hp {X : L2CochainSpace ι g} (h : IsL2ClassOfForm g X c) : IsL2ClassOfForm g (matOp (proj z.z) (rightTranslateL2 g 1) X) (horizontalProjection z c) := by
  have := R0_mOp g h (proj z.z) 1
  convert this using 1
  funext x P
  simp [horizontalProjection, Matrix.mulVec, dotProduct]
end R
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
