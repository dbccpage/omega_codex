import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.PadicGroups.Characters.LinearIndependence
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
instance instB : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
instance instLocalGroupGL : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.gl_borel
instance unimodular_haar_GL : SimpleTraceFormula.IsTwoSidedHaarMeasure (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear _
def TraceVanishesWithoutFixedVectors (J : Subgroup (GLv (Fin N) w)) (f : GLv (Fin N) w → ℂ) : Prop :=
  ∀ ρ : Rp (GLv (Fin N) w), ρ.Good → trK ρ f ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ J
structure IsStableTestFunctionClass (P : (GLv (Fin N) w → ℂ) → Prop) : Prop where
  zero : P 0
  left : ∀ f g, P f → P fun x => f (g⁻¹ * x)
  lin : ∀ f f' (c : ℂ), IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → P f → P f' → P (c • f + f')
  avg : ∀ f, IsLocallyConstantCompactSupport₂ f → P f → ∃ f', IsCompactConjugationInvariant f' ∧ P f' ∧ ∀ ρ : Rp (GLv (Fin N) w), SymplecticTransfer.Admis ρ.π → trK ρ f' = trK ρ f
theorem ex_left {P : (GLv (Fin N) w → ℂ) → Prop} (hP : IsStableTestFunctionClass P) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (pf : P f)
    (r : MonoidAlgebra ℂ (GLv (Fin N) w)) : ∃ h, IsLocallyConstantCompactSupport₂ h ∧ P h ∧ ∀ ρ : Rp (GLv (Fin N) w), SymplecticTransfer.Smooth ρ.π →
      SimpleTraceFormula.opR (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) ρ h = ρ.π.asAlgebraHom r *
        SimpleTraceFormula.opR (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) ρ f := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact ⟨_, SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left hf g, hP.left f g pf, fun ρ hs => by
      rw [SimpleTraceFormula.SmoothConvolutionOperator.op_left hs hf, Representation.asAlgebraHom_of]⟩
  | add a b ha hb =>
    obtain ⟨a', a1, a3, a2⟩ := ha
    obtain ⟨b', b1, b3, b2⟩ := hb
    exact ⟨_, SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin a1 b1 1, hP.lin _ _ 1 a1 b1 a3 b3, fun ρ hs => by
      rw [SimpleTraceFormula.SmoothConvolutionOperator.op_lin hs a1 b1, a2 ρ hs, b2 ρ hs, one_smul, map_add, add_mul]⟩
  | smul c a ha =>
    obtain ⟨a', a1, a3, a2⟩ := ha
    exact ⟨_, SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin a1 SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero c, hP.lin _ _ c a1 SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero a3 hP.zero, fun ρ hs => by
      rw [SimpleTraceFormula.SmoothConvolutionOperator.op_lin hs a1 SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero, a2 ρ hs, SimpleTraceFormula.SmoothConvolutionOperator.op_zero hs, add_zero, map_smul, smul_mul_assoc]⟩
def repIsoSetoid₂ {ι : Type} (σ : ι → Rp (GLv (Fin N) w)) : Setoid ι where
  r i j := AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ j)
  iseqv := ⟨fun i => ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩, fun ⟨e, h⟩ => ⟨e.symm, fun g y => e.injective (by simp [h])⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', fun g y => by simp [h, h']⟩⟩
theorem one_place {P : (GLv (Fin N) w → ℂ) → Prop} (hP : IsStableTestFunctionClass P) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (σ : ι → Rp (GLv (Fin N) w)) (g : ∀ i, (σ i).Good) {J : Subgroup (GLv (Fin N) w)} (ho : IsOpen (J : Set (GLv (Fin N) w)))
    {f₀ : GLv (Fin N) w → ℂ} (l₀ : IsLocallyConstantCompactSupport₂ f₀) (b₀ : BiInv J f₀) (p₀ : P f₀)
    (h : ∀ f, IsCompactConjugationInvariant f → P f → TraceVanishesWithoutFixedVectors J f → ∑ i, c i * trK (σ i) f = 0) (i₀ : ι) :
    (∑ i with AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ i₀), c i) * trK (σ i₀) f₀ = 0 := by
  have ad := fun i => SimpleTraceFormula.adm_gl (g i)
  let Q := Quotient (repIsoSetoid₂ σ)
  let r : Q → Rp (GLv (Fin N) w) := fun q => σ q.out
  have gr : ∀ q, (r q).Good := fun q => g _
  have ar : ∀ q, SymplecticTransfer.Admis (r q).π := fun q => ad _
  have hn : ∀ k k', AutomorphicRepresentationsGL.IsIsomorphicRep (r k) (r k') → k = k' := fun k k' e => by
    have : Quotient.mk (repIsoSetoid₂ σ) (Quotient.out k) = Quotient.mk (repIsoSetoid₂ σ) (Quotient.out k') := Quotient.sound e
    simpa using this
  have fd := fun q => SymplecticTransfer.LB.fd_adm (ar q) ho
  let q₀ : Q := Quotient.mk (repIsoSetoid₂ σ) i₀
  obtain ⟨ra, hr⟩ := SimpleTraceFormula.SmoothConvolutionOperator.dens_fam r (fun k => (gr k).2) hn q₀ fun k => SymplecticTransfer.LB.fx (r k).π J
  obtain ⟨h₀, hl, hp, e⟩ := ex_left hP l₀ p₀ ra
  obtain ⟨f', cf, pf, ef⟩ := hP.avg h₀ hl hp
  have lv : TraceVanishesWithoutFixedVectors J f' := fun ρ gρ hne => by
    have a := SimpleTraceFormula.adm_gl gρ
    rw [ef ρ a] at hne
    by_contra hfx
    apply hne
    have z : SimpleTraceFormula.opR (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) ρ f₀ = 0 := LinearMap.ext fun y => by
      by_contra ne
      exact hfx ⟨_, ne, fun k hk => (SimpleTraceFormula.SmoothConvolutionOperator.op_mem gρ.1 l₀ b₀ y) k hk⟩
    rw [trK, SimpleTraceFormula.trR, e ρ gρ.1, z, mul_zero]; exact SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_zero
  have e' : ∀ q, trK (r q) h₀ = if q = q₀ then trK (r q) f₀ else 0 := fun q => by
    have : SimpleTraceFormula.opR (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) (r q) h₀ =
        if q = q₀ then SimpleTraceFormula.opR (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) (r q) f₀ else 0 := LinearMap.ext fun y => by
      rw [e _ (gr q).1, Module.End.mul_apply, hr q _ (SimpleTraceFormula.SmoothConvolutionOperator.op_mem (gr q).1 l₀ b₀ y)]
      split_ifs <;> rfl
    rw [trK, SimpleTraceFormula.trR, this]
    split_ifs
    · rfl
    · exact SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_zero
  have tiso : ∀ (i) (F : GLv (Fin N) w → ℂ), IsLocallyConstantCompactSupport₂ F → trK (σ i) F = trK (r (Quotient.mk (repIsoSetoid₂ σ) i)) F := fun i F hF =>
    SimpleTraceFormula.SmoothConvolutionOperator.tr_iso (g i).1 (Setoid.symm' (repIsoSetoid₂ σ) (Quotient.mk_out (s := repIsoSetoid₂ σ) i)) hF
  have := h f' cf pf lv
  have e2 : ∀ i, c i * trK (σ i) f' = if AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ i₀) then c i * trK (σ i₀) f₀ else 0 := fun i => by
    rw [ef _ (ad i), tiso i _ hl, e']
    by_cases a : AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ i₀)
    · have b : Quotient.mk (repIsoSetoid₂ σ) i = q₀ := Quotient.sound a
      rw [if_pos b, if_pos a, b, tiso i₀ _ l₀]
    · have b : ¬ Quotient.mk (repIsoSetoid₂ σ) i = q₀ := fun q => a (Quotient.exact q)
      rw [if_neg b, if_neg a, mul_zero]
  simp only [e2] at this
  rw [← Finset.sum_filter, ← Finset.sum_mul] at this
  exact this
theorem many (S : Finset (Pl E)) (P : ∀ w : Pl E, (GLv (Fin N) w → ℂ) → Prop) (hP : ∀ w ∈ S, IsStableTestFunctionClass (P w))
    (J : ∀ w : Pl E, Subgroup (GLv (Fin N) w)) (ho : ∀ w ∈ S, IsOpen (J w : Set (GLv (Fin N) w)))
    (f₀ : ∀ w : Pl E, GLv (Fin N) w → ℂ) (l₀ : ∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f₀ w)) (b₀ : ∀ w ∈ S, BiInv (J w) (f₀ w)) (p₀ : ∀ w ∈ S, P w (f₀ w)) :
    ∀ {ι : Type} [Fintype ι] (z : ι → ℂ) (σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)), (∀ i, ∀ w ∈ S, (σ i w).Good) →
    (∀ f : ∀ w : Pl E, GLv (Fin N) w → ℂ, (∀ w ∈ S, IsCompactConjugationInvariant (f w) ∧ P w (f w) ∧ TraceVanishesWithoutFixedVectors (J w) (f w)) →
      ∑ i, z i * ∏ w ∈ S, trK (σ i w) (f w) = 0) →
    ∀ i₀, (∑ i with ∀ w ∈ S, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w), z i) * ∏ w ∈ S, trK (σ i₀ w) (f₀ w) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ z σ _ h i₀
    simpa using h (fun w => 0) (by simp)
  | insert u S hu ih =>
    intro ι _ z σ g h i₀
    have sub : ∀ w ∈ S, w ∈ insert u S := fun w hw => Finset.mem_insert_of_mem hw
    have um : u ∈ insert u S := Finset.mem_insert_self _ _
    have step := ih (fun w hw => hP w (sub w hw)) (fun w hw => ho w (sub w hw)) (fun w hw => l₀ w (sub w hw))
      (fun w hw => b₀ w (sub w hw)) (fun w hw => p₀ w (sub w hw))
      (fun i => (if AutomorphicRepresentationsGL.IsIsomorphicRep (σ i u) (σ i₀ u) then z i else 0) * trK (σ i₀ u) (f₀ u)) σ (fun i w hw => g i w (sub w hw)) (fun f cf => by
      have := one_place (hP u um) (fun i => z i * ∏ w ∈ S, trK (σ i w) (f w)) (fun i => σ i u) (fun i => g i u um) (ho u um)
        (l₀ u um) (b₀ u um) (p₀ u um) (fun φ c1 c2 c3 => by
          have := h (Function.update f u φ) (fun w hw => by
            by_cases e : w = u
            · subst e; simpa using ⟨c1, c2, c3⟩
            · simpa [Function.update_of_ne e] using cf w ((Finset.mem_insert.1 hw).resolve_left e))
          rw [← this]
          refine Finset.sum_congr rfl fun i _ => ?_
          have e : ∏ w ∈ S, trK (σ i w) (Function.update f u φ w) = ∏ w ∈ S, trK (σ i w) (f w) :=
            Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hu)]
          rw [Finset.prod_insert hu, Function.update_self, e]
          ring) i₀
      refine Eq.trans ?_ this
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring) i₀
    rw [Finset.prod_insert hu, ← mul_assoc]
    rw [Finset.sum_filter] at step
    refine Eq.trans ?_ step
    congr 1
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.forall_mem_insert]
    by_cases a : AutomorphicRepresentationsGL.IsIsomorphicRep (σ i u) (σ i₀ u) <;> by_cases b : ∀ w ∈ S, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w) <;> simp [a, b]
end
end UnitaryTraceFormula.CharacterIndependence
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def congruenceSubgroupIndicator (w : Pl E) (N m : ℕ) (g : GLv (Fin N) w) : ℂ := if g ∈ PrincipalCongruenceSubgroup₆ w N m then 1 else 0
theorem ind_eq (J : Subgroup (GLv (Fin N) w)) : (fun g => if g ∈ J then (1 : ℂ) else 0) = doubleCosetIndicator₄ J 1 := by
  funext g
  have : (∃ a ∈ J, ∃ b ∈ J, g = a * 1 * b) ↔ g ∈ J :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => by rw [e, mul_one]; exact mul_mem ha hb, fun h => ⟨g, h, 1, one_mem _, by simp⟩⟩
  simp only [doubleCosetIndicator₄]; exact if_congr this.symm rfl rfl
theorem isOpen_and_isCompact_Km (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) ∧ IsCompact (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := hO E w N
  obtain ⟨o, -, c, d⟩ := h6 m
  exact ⟨o, h3.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) (fun g hg => ((c g).1 hg).1)⟩
theorem congruenceSubgroupIndicator_locallyConstant (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsLocallyConstantCompactSupport₂ (congruenceSubgroupIndicator w N m) := by
  obtain ⟨o, c⟩ := isOpen_and_isCompact_Km (w := w) hO N m
  have : congruenceSubgroupIndicator w N m = doubleCosetIndicator₄ (PrincipalCongruenceSubgroup₆ w N m) 1 := ind_eq _
  rw [this]; exact SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact o c
theorem congruenceSubgroupIndicator_conj_invariant (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsCompactConjugationInvariant (congruenceSubgroupIndicator w N m) := by
  refine ⟨congruenceSubgroupIndicator_locallyConstant hO N m, fun k hk x => ?_⟩
  obtain ⟨-, -, -, -, -, h6, -⟩ := hO E w N
  obtain ⟨-, -, -, d⟩ := h6 m
  have : k * x * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m ↔ x ∈ PrincipalCongruenceSubgroup₆ w N m :=
    ⟨fun h => by simpa [mul_assoc] using d k⁻¹ (inv_mem hk) _ h, fun h => d k hk _ h⟩
  simp only [congruenceSubgroupIndicator, this]
theorem ind_bi (N m : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N m) (congruenceSubgroupIndicator w N m) := fun k hk x => by
  simp only [congruenceSubgroupIndicator, Subgroup.mul_mem_cancel_left _ hk, Subgroup.mul_mem_cancel_right _ hk, and_self]
theorem one_bi (N : ℕ) : BiInv (Kw w N) (one w N) := fun k hk x => by
  simp only [one, Subgroup.mul_mem_cancel_left _ hk, Subgroup.mul_mem_cancel_right _ hk, and_self]
theorem bi_mono {J J' : Subgroup (GLv (Fin N) w)} (h : J ≤ J') {f : GLv (Fin N) w → ℂ} (b : BiInv J' f) : BiInv J f :=
  fun k hk x => b k (h hk) x
theorem one_biInvariant_level_one (hO : LocalOrbitalIntegralBasics) (N : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N 1) (one w N) := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := hO E w N
  exact bi_mono (by rw [← h5]; exact (h6 0).2.1) (one_bi N)
theorem one_biInvariant_level_zero (hO : LocalOrbitalIntegralBasics) (N : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N 0) (one w N) := by
  obtain ⟨-, -, -, -, h5, -⟩ := hO E w N
  rw [h5]; exact one_bi N
end loc
section ex
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {ι : Type} {c : ι → ℂ}
  {σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)} {S T : Finset (Pl E)} {lam : Pl E → Multiset ℂ}
theorem in_iff {i : ι} : (auxiliaryDatum ι c σ).In W S lam i ↔ ∀ w ∈ W.W, w ∉ S → (σ i w).Sph ∧ AutomorphicTensorProduct.sat (σ i w) = lam w := by
  refine forall₃_congr fun w _ _ => ?_
  show (if (σ i w).Sph then some (AutomorphicTensorProduct.sat (σ i w)) else none) = _ ↔ _
  split_ifs with h <;> simp [h]
theorem sph_one (ok : (auxiliaryDatum ι c σ).Ok W ∅) {i : ι} {w : Pl E} (hw : w ∈ W.W) (h : (σ i w).Sph) : trK (σ i w) (one w N) = 1 := by
  have e : (auxiliaryDatum ι c σ).s i w = some (AutomorphicTensorProduct.sat (σ i w)) := if_pos h
  exact (ok.sph i w hw (by simp) _ e).2.2.1
theorem term_eq_prod_local_trace (ok : (auxiliaryDatum ι c σ).Ok W ∅) {i : ι} (hi : (auxiliaryDatum ι c σ).In W S lam i) (hT : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W)
    {τ : ProductTestFunction₅ E N} (hτ : ∀ w ∈ W.W, w ∉ S → τ.f w = one w N) :
    (auxiliaryDatum ι c σ).tm W i τ = ∏ w ∈ T, trK (σ i w) (τ.f w) := by
  refine finprod_cond_eq_prod_of_cond_iff _ fun {x} hx => ⟨fun hw => ?_, fun h => ((hT x).1 h).2⟩
  by_contra hn
  have hs : x ∉ S := fun h => hn ((hT x).2 ⟨h, hw⟩)
  exact hx (by rw [hτ x hw hs]; exact sph_one ok hw ((in_iff.1 hi x hw hs).1))
theorem part_eq (ok : (auxiliaryDatum ι c σ).Ok W ∅) (hT : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W) {τ : ProductTestFunction₅ E N}
    (hτ : ∀ w ∈ W.W, w ∉ S → τ.f w = one w N) (J : Finset ι) (hJ : ∀ i ∈ J, (auxiliaryDatum ι c σ).In W S lam i)
    (hJ' : ∀ i, (auxiliaryDatum ι c σ).In W S lam i → c i ≠ 0 → (∀ w ∈ T, trK (σ i w) (τ.f w) ≠ 0) → i ∈ J) :
    (auxiliaryDatum ι c σ).part W S lam τ = ∑ i ∈ J, c i * ∏ w ∈ T, trK (σ i w) (τ.f w) := by
  have e : (auxiliaryDatum ι c σ).part W S lam τ = ∑ i ∈ J, (auxiliaryDatum ι c σ).c i * (auxiliaryDatum ι c σ).tm W i τ :=
    finsum_cond_eq_sum_of_cond_iff _ fun {x} hx => ⟨fun hi => by
      refine hJ' x hi (left_ne_zero_of_mul hx) fun w hw h0 => ?_
      have := right_ne_zero_of_mul hx
      rw [term_eq_prod_local_trace ok hi hT hτ] at this
      exact this (Finset.prod_eq_zero hw h0), fun h => hJ x h⟩
  rw [e]
  exact Finset.sum_congr rfl fun i hi => by rw [show (auxiliaryDatum ι c σ).c i = c i from rfl, term_eq_prod_local_trace ok (hJ i hi) hT hτ]
def LevelIndices (ok : (auxiliaryDatum ι c σ).Ok W ∅) (m : Pl E → ℕ) (S T : Finset (Pl E)) (lam : Pl E → Multiset ℂ) : Finset ι :=
  (ok.fin (fun w => if w ∈ T then m w else 0) ((T.finite_toSet.subset fun w hw => by
    by_contra h; exact hw (if_neg h)) : _)).toFinset.filter fun i => (auxiliaryDatum ι c σ).In W S lam i
end ex
end UnitaryTraceFormula.CharacterIndependence
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CharacterIndependence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {ι κ : Type} {c : ι → ℂ}
  {σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)} {S T : Finset (Pl E)} {lam : Pl E → Multiset ℂ}
theorem rex_in_of_mem_JJ {ok : (auxiliaryDatum ι c σ).Ok W ∅} {m : Pl E → ℕ} {i : ι} (h : i ∈ LevelIndices ok m S T lam) : (auxiliaryDatum ι c σ).In W S lam i :=
  (Finset.mem_filter.1 h).2
theorem coeff_ne_zero_of_mem_JJ {ok : (auxiliaryDatum ι c σ).Ok W ∅} {m : Pl E → ℕ} {i : ι} (h : i ∈ LevelIndices ok m S T lam) : c i ≠ 0 :=
  ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 h).1).1
theorem mem_levelIndices (hN : 0 < N) (hO : LocalOrbitalIntegralBasics) (hH : HeckePreservesSpherical) (lo : LocalTraceProperties) (ok : (auxiliaryDatum ι c σ).Ok W ∅) (hT : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W)
    (m : Pl E → ℕ) {i : ι} (hi : (auxiliaryDatum ι c σ).In W S lam i) (hc : c i ≠ 0) (g : ∀ w ∈ T, (σ i w).Good)
    (hf : ∀ w ∈ T, AutomorphicRepresentationsGL.Fixes (σ i w) (PrincipalCongruenceSubgroup₆ w N (m w))) : i ∈ LevelIndices ok m S T lam := by
  refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨hc, fun w hw => ?_⟩, hi⟩
  by_cases h : w ∈ T
  · refine ⟨congruenceSubgroupIndicator w N (m w), congruenceSubgroupIndicator_conj_invariant hO _ _, ?_, ?_⟩
    · rw [if_pos h]; exact ind_bi _ _
    · obtain ⟨-, -, -, -, h5, -⟩ := lo hO hH E N w hN (σ i w) (g w h)
      obtain ⟨r, r0, e, hp⟩ := h5 (m w)
      have e' : trK (σ i w) (congruenceSubgroupIndicator w N (m w)) = r := e
      show trK (σ i w) (congruenceSubgroupIndicator w N (m w)) ≠ 0
      rw [e']; exact_mod_cast (hp (hf w h)).ne'
  · have hs : w ∉ S := fun q => h ((hT w).2 ⟨q, hw⟩)
    refine ⟨one w N, (hO E w N).2.2.2.1, ?_, ?_⟩
    · rw [if_neg h]; exact one_biInvariant_level_zero hO N
    · show trK (σ i w) (one w N) ≠ 0
      rw [sph_one ok hw (in_iff.1 hi w hw hs).1]; exact one_ne_zero
theorem core (hN : 0 < N) (hO : LocalOrbitalIntegralBasics) (hH : HeckePreservesSpherical) (lo : LocalTraceProperties)
    (ps : ∀ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) →
      (∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) → ∀ i ∈ s, r i = 0 ∨ Z i = 0)
    (a : ι → ℕ) (b : κ → ℂ) (π : κ → ∀ w : Pl E, Rp (GLv (Fin N) w))
    (oa : (auxiliaryDatum ι (fun i => (a i : ℂ)) σ).Ok W ∅) (ob : (auxiliaryDatum κ b π).Ok W ∅) (ap : ∀ i, 0 < a i)
    (ga : ∀ i, ∀ w ∈ W.W, (σ i w).Good) (gb : ∀ j, ∀ w ∈ W.W, (π j w).Good) {Dc : ℂ} (hD : Dc ≠ 0)
    (hT : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W) {u : Pl E} (hu : u ∈ T)
    (P : ∀ w : Pl E, (GLv (Fin N) w → ℂ) → Prop) (hP : ∀ w ∈ T.erase u, IsStableTestFunctionClass (P w))
    (hI : ∀ τ : ProductTestFunction₅ E N, IsRegularUnitOutside W S u τ → (∀ w ∈ T.erase u, P w (τ.f w)) →
      Dc * (auxiliaryDatum ι (fun i => (a i : ℂ)) σ).part W S lam τ = (auxiliaryDatum κ b π).part W S lam τ)
    {i₀ : ι} (hin : (auxiliaryDatum ι (fun i => (a i : ℂ)) σ).In W S lam i₀) (sph : (σ i₀ u).Sph)
    (m : Pl E → ℕ) (f₀ : ∀ w : Pl E, GLv (Fin N) w → ℂ) (l₀ : ∀ w ∈ T.erase u, IsLocallyConstantCompactSupport₂ (f₀ w))
    (b₀ : ∀ w ∈ T.erase u, BiInv (PrincipalCongruenceSubgroup₆ w N (m w)) (f₀ w)) (p₀ : ∀ w ∈ T.erase u, P w (f₀ w))
    (t₀ : ∀ w ∈ T.erase u, trK (σ i₀ w) (f₀ w) ≠ 0)
    (fk : ℕ → GLv (Fin N) u → ℂ) (hk : ∀ k, IsCompactConjugationInvariant (fk k) ∧ SupportedOnRegularSemisimple (fk k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u N 1) (fk k))
    (hZ : ∀ ρ : Rp (GLv (Fin N) u), ρ.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → Z ≠ 0) ∧
      ∀ k, trK ρ (fk k) = (Z.map (· ^ (k + 1))).sum) :
    ∃ j, b j ≠ 0 ∧ (auxiliaryDatum κ b π).In W S lam j ∧ ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π j w) (σ i₀ w) := by
  by_contra hno
  have uS : u ∈ S := ((hT u).1 hu).1
  have uW : u ∈ W.W := ((hT u).1 hu).2
  have tW : ∀ w ∈ T, w ∈ W.W := fun w hw => ((hT w).1 hw).2
  have te : ∀ w ∈ T.erase u, w ∈ T ∧ w ≠ u := fun w hw => ⟨Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  let m₁ : Pl E → ℕ := Function.update m u 1
  have m₁u : m₁ u = 1 := Function.update_self ..
  have m₁w : ∀ w ∈ T.erase u, m₁ w = m w := fun w hw => Function.update_of_ne (te w hw).2 ..
  let JA := LevelIndices oa m₁ S T lam
  let JB := LevelIndices ob m₁ S T lam
  choose Z z0 zs ze using fun i => hZ (σ i u) (ga i u uW)
  let sg : (↥JA ⊕ ↥JB) → ∀ w : Pl E, Rp (GLv (Fin N) w) := Sum.elim (fun i => σ i.1) (fun j => π j.1)
  have lvl : ∀ w ∈ T.erase u, ∀ ρ : Rp (GLv (Fin N) w), ρ.Good → trK ρ (f₀ w) ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N (m w)) := fun w hw ρ g h0 => by
    obtain ⟨-, -, -, h4, -⟩ := lo hO hH E N w hN ρ g
    exact h4 _ _ (l₀ w hw) (b₀ w hw) h0
  have fixu : ∀ ρ : Rp (GLv (Fin N) u), ρ.Good → ∀ k, trK ρ (fk k) ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ u N 1) := fun ρ g k h0 => by
    obtain ⟨-, -, -, h4, -⟩ := lo hO hH E N u hN ρ g
    exact h4 _ _ (hk k).1.1 (hk k).2.2 h0
  have i₀A : i₀ ∈ JA := mem_levelIndices hN hO hH lo oa hT m₁ hin (by exact_mod_cast (ap i₀).ne') (fun w hw => ga _ _ (tW w hw)) fun w hw => by
    by_cases e : w = u
    · subst e
      rw [m₁u]
      obtain ⟨-, -, -, h4, -⟩ := lo hO hH E N w hN (σ i₀ w) (ga _ _ uW)
      exact h4 1 _ (hO E w N).2.2.2.1.1 (one_biInvariant_level_one hO N) (by rw [sph_one oa uW sph]; exact one_ne_zero)
    · have h' := Finset.mem_erase.2 ⟨e, hw⟩
      rw [m₁w w h']; exact lvl w h' _ (ga _ _ (tW w hw)) (t₀ w h')
  have key : ∀ k : ℕ, ∑ i ∈ JA with ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w),
      (((a i : ℝ)) : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0 := fun k => by
    let z : (↥JA ⊕ ↥JB) → ℂ := Sum.elim (fun i => Dc * a i.1 * trK (σ i.1 u) (fk k)) (fun j => -(b j.1 * trK (π j.1 u) (fk k)))
    have hyp : ∀ f : ∀ w : Pl E, GLv (Fin N) w → ℂ, (∀ w ∈ T.erase u, IsCompactConjugationInvariant (f w) ∧ P w (f w) ∧ TraceVanishesWithoutFixedVectors (PrincipalCongruenceSubgroup₆ w N (m w)) (f w)) →
        ∑ i, z i * ∏ w ∈ T.erase u, trK (sg i w) (f w) = 0 := fun f hf => by
      let F : ∀ w : Pl E, GLv (Fin N) w → ℂ := Function.update (fun w => if w ∈ T.erase u then f w else one w N) u (fk k)
      have Fu : F u = fk k := Function.update_self ..
      have FT : ∀ w ∈ T.erase u, F w = f w := fun w hw => by
        rw [show F w = _ from Function.update_of_ne (te w hw).2 ..]; exact if_pos hw
      have Fo : ∀ w, w ∉ T → F w = one w N := fun w hw => by
        have e : w ≠ u := fun q => hw (q ▸ hu)
        rw [show F w = _ from Function.update_of_ne e ..]; exact if_neg fun q => hw (te w q).1
      have cF : ∀ w, IsCompactConjugationInvariant (F w) := fun w => by
        by_cases e : w = u
        · subst e; rw [Fu]; exact (hk k).1
        by_cases h : w ∈ T.erase u
        · rw [FT w h]; exact (hf w h).1
        · have : w ∉ T := fun q => h (Finset.mem_erase.2 ⟨e, q⟩)
          rw [Fo w this]; exact (hO E w N).2.2.2.1
      let τ : ProductTestFunction₅ E N := ⟨F, cF, Filter.eventually_cofinite.2 (T.finite_toSet.subset fun w hw => by
        by_contra q; exact hw (Fo w q))⟩
      have gt : IsRegularUnitOutside W S u τ := ⟨by show SupportedOnRegularSemisimple (F u); rw [Fu]; exact (hk k).2.1, fun w hw hs => Fo w fun q => hs ((hT w).1 q).1⟩
      have id' := hI τ gt fun w hw => by show P w (F w); rw [FT w hw]; exact (hf w hw).2.1
      have lvF : ∀ w ∈ T, ∀ ρ : Rp (GLv (Fin N) w), ρ.Good → trK ρ (F w) ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N (m₁ w)) := fun w hw ρ g h0 => by
        by_cases e : w = u
        · subst e; rw [m₁u]; rw [Fu] at h0; exact fixu ρ g k h0
        · have h' := Finset.mem_erase.2 ⟨e, hw⟩
          rw [m₁w w h']; rw [FT w h'] at h0; exact (hf w h').2.2 ρ g h0
      have pA := part_eq oa hT gt.2 JA (fun i h => rex_in_of_mem_JJ h) (fun i hi hc ht =>
        mem_levelIndices hN hO hH lo oa hT m₁ hi hc (fun w hw => ga i w (tW w hw)) fun w hw => lvF w hw _ (ga i w (tW w hw)) (ht w hw))
      have pB := part_eq ob hT gt.2 JB (fun i h => rex_in_of_mem_JJ h) (fun i hi hc ht =>
        mem_levelIndices hN hO hH lo ob hT m₁ hi hc (fun w hw => gb i w (tW w hw)) fun w hw => lvF w hw _ (gb i w (tW w hw)) (ht w hw))
      have sp : ∀ ρ : ∀ w : Pl E, Rp (GLv (Fin N) w), ∏ w ∈ T, trK (ρ w) (τ.f w) =
          trK (ρ u) (fk k) * ∏ w ∈ T.erase u, trK (ρ w) (f w) := fun ρ => by
        rw [← Finset.mul_prod_erase T _ hu]
        show trK (ρ u) (F u) * _ = _
        rw [Fu]
        exact congrArg _ (Finset.prod_congr rfl fun w hw => by show trK (ρ w) (F w) = _; rw [FT w hw])
      rw [pA, pB] at id'
      simp only [sp] at id'
      rw [Fintype.sum_sum_type]
      simp only [z, sg, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort JA (fun i => Dc * a i * trK (σ i u) (fk k) * ∏ w ∈ T.erase u, trK (σ i w) (f w)),
        Finset.sum_coe_sort JB (fun j => -(b j * trK (π j u) (fk k)) * ∏ w ∈ T.erase u, trK (π j w) (f w))]
      have e1 : ∑ i ∈ JA, Dc * a i * trK (σ i u) (fk k) * ∏ w ∈ T.erase u, trK (σ i w) (f w) =
          Dc * ∑ i ∈ JA, (a i : ℂ) * (trK (σ i u) (fk k) * ∏ w ∈ T.erase u, trK (σ i w) (f w)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ j ∈ JB, -(b j * trK (π j u) (fk k)) * ∏ w ∈ T.erase u, trK (π j w) (f w) =
          -∑ j ∈ JB, b j * (trK (π j u) (fk k) * ∏ w ∈ T.erase u, trK (π j w) (f w)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2, id']; ring
    have M := many (T.erase u) P hP (fun w => PrincipalCongruenceSubgroup₆ w N (m w)) (fun w hw => (isOpen_and_isCompact_Km hO N _).1) f₀ l₀ b₀ p₀ z sg (by
      rintro (i | j) w hw
      · exact ga _ _ (tW w (te w hw).1)
      · exact gb _ _ (tW w (te w hw).1)) hyp (Sum.inl ⟨i₀, i₀A⟩)
    have M' := (mul_eq_zero.1 M).resolve_right (Finset.prod_ne_zero_iff.2 t₀)
    rw [Finset.sum_filter, Fintype.sum_sum_type] at M'
    simp only [z, sg, Sum.elim_inl, Sum.elim_inr] at M'
    have e0 : ∑ j : ↥JB, (if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π j.1 w) (σ i₀ w) then -(b j.1 * trK (π j.1 u) (fk k)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hno ⟨j.1, coeff_ne_zero_of_mem_JJ j.2, rex_in_of_mem_JJ j.2, h⟩
    have M3 : (∑ i : ↥JA, if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i.1 w) (σ i₀ w) then Dc * a i.1 * trK (σ i.1 u) (fk k) else 0) +
        ∑ j : ↥JB, (if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π j.1 w) (σ i₀ w) then -(b j.1 * trK (π j.1 u) (fk k)) else 0) = 0 :=
      Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl)) M'
    rw [e0, add_zero, Finset.sum_coe_sort JA (fun i => if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w) then
      Dc * a i * trK (σ i u) (fk k) else 0), ← Finset.sum_filter] at M3
    have e3 : Dc * ∑ i ∈ JA with ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w),
        (((a i : ℝ)) : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0 := by
      rw [Finset.mul_sum, ← M3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ze i k]; push_cast; ring
    exact (mul_eq_zero.1 e3).resolve_left hD
  have := ps ι _ (fun i => (a i : ℝ)) Z (fun i _ => ⟨by positivity, z0 i⟩) key i₀
    (Finset.mem_filter.2 ⟨i₀A, fun w _ => ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩⟩)
  rcases this with e | e
  · have := ap i₀
    simp only [Nat.cast_eq_zero] at e
    omega
  · exact zs i₀ sph e
end UnitaryTraceFormula.CharacterIndependence
end
end
