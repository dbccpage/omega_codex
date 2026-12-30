import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.FiniteImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.LayerScalar
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.RankOneFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.Extension

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
theorem trace_middle_homology {K r : Type} [Field K] [Fintype r] [DecidableEq r] {h : ℕ} {ξ : Fin h ⊕ Fin h → K} (o : Fin h) (x0 : ξ (.inl o) ≠ 0) {s : Matrix (Fin h ⊕ Fin h) r K} {π : Matrix r (Fin h ⊕ Fin h) K} (b1 : π * s = 1) (b2 : π *ᵥ ξ = 0)
    (b3 : ∀ w, mu ξ w = 0 ↔ ∃ t : K, w = s *ᵥ (π *ᵥ w) + t • ξ) {J : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} {m : K} (j1 : J *ᵥ ξ = ξ) (j2 : ∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) : (π * J * s).trace = J.trace - 1 - m := by
  have s0 : symplecticRow ξ ᵥ* s = 0 := funext fun k => by
    have := (b3 (s *ᵥ Pi.single k 1)).2 ⟨0, by rw [mulVec_mulVec _ π, b1, one_mulVec, zero_smul, add_zero]⟩
    rwa [mu_eq_symplecticRow_dotProduct, dotProduct_mulVec, dotProduct_single_one] at this
  have x1 : symplecticRow ξ ⬝ᵥ ξ = 0 := (mu_eq_symplecticRow_dotProduct ξ ξ).symm.trans ((b3 ξ).2 ⟨1, by simp [b2]⟩)
  simp only [mu_eq_symplecticRow_dotProduct] at b3 j2
  obtain ⟨u, hu⟩ : ∃ u, symplecticRow ξ ⬝ᵥ u = 1 := ⟨Pi.single (.inr o) (ξ (.inl o))⁻¹, by simp [symplecticRow, x0]⟩
  generalize symplecticRow ξ = μ at *
  have jm : μ ᵥ* J = m • μ := funext fun k => by
    have := j2 (Pi.single k 1)
    rwa [dotProduct_mulVec, dotProduct_single_one, dotProduct_single_one] at this
  choose t ht using fun j => (b3 (Pi.single j 1 - μ j • u)).1 (by simp [hu])
  have one : (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) = s * π * (1 - vecMulVec u μ) + vecMulVec ξ t + vecMulVec u μ := Matrix.ext fun i j => by
    have a := congrFun (ht j) i
    have b : (s * π * (1 - vecMulVec u μ) : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) i j = (s *ᵥ π *ᵥ (Pi.single j 1 - μ j • u)) i := by
      rw [mulVec_mulVec, mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [one_apply, Pi.single_apply, vecMulVec_apply, mul_comm]
    simp only [Matrix.add_apply, b, vecMulVec_apply, one_apply]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at a
    linear_combination a
  have t1 : ξ ⬝ᵥ t = 1 := by
    have := congrFun (congrArg (· *ᵥ ξ) one) (.inl o)
    simp only [one_mulVec, add_mulVec, ← mulVec_mulVec, sub_mulVec, vecMulVec_mulVec, x1, MulOpposite.op_zero, zero_smul, sub_zero, b2, mulVec_zero, zero_add, add_zero, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at this
    rw [dotProduct_comm]
    exact (mul_eq_left₀ x0).1 this.symm
  have := congrArg (fun M => (J * M).trace) one
  simp only [mul_one, mul_add, trace_add, mul_vecMulVec, trace_vecMulVec, j1, t1] at this
  rw [dotProduct_comm, j2, hu, Matrix.mul_assoc s, ← Matrix.mul_assoc J, trace_mul_comm, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, ← vecMul_vecMul, jm, smul_vecMul, s0, smul_zero, show vecMulVec u (0 : r → K) = 0 from Matrix.ext fun _ _ => mul_zero _, sub_zero] at this
  rw [this, Matrix.mul_assoc]; ring
variable {p : ℕ} [Fact p.Prime]
section
variable {h : ℕ} (Φ : OrderValuationLatticeBasis p h)
theorem gi : Function.Injective (ge p h) := IsFractionRing.injective _ _
theorem gn {a : SurfacePowerSeriesRing p h} (n : a ≠ 0) : ge p h a ≠ 0 := (map_ne_zero_iff _ gi).2 n
theorem xn (i) : (X i : SurfacePowerSeriesRing p h) ≠ 0 := fun z => by simpa using congrArg (coeff (.single i 1)) z
theorem valuation_lt_one_iff_constantCoeff_eq_zero (a : SurfacePowerSeriesRing p h) : Φ.R.valuation (ge p h a) < 1 ↔ constantCoeff a = 0 := by
  by_cases a0 : a = 0
  · simp [a0]
  have o1 : (1 : SurfacePowerSeriesRing p h).order = 0 := by_contra fun n => by simpa using order_ne_zero_iff_constCoeff_eq_zero.1 n
  rw [← order_ne_zero_iff_constCoeff_eq_zero, Ne, ← nonpos_iff_eq_zero, ← o1, ← Φ.val 1 a a0, ← Φ.R.valuation_le_one_iff, map_one, one_div, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (gn a0))), not_le]
theorem ps (v) : Φ.π *ᵥ Φ.s *ᵥ v = v := by rw [mulVec_mulVec, Φ.bas.1, one_mulVec]
theorem so (v) : mu (ge p h ∘ X) (Φ.s *ᵥ v) = 0 := (Φ.bas.2.2 _).2 ⟨0, by rw [ps, zero_smul, add_zero]⟩
end
variable {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem pro (Y : ClosedProPSurfaceGroup p) : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
theorem mem_homologyTrivialAutomorphisms_iff {k : MulAut Y.Q} : k ∈ HomologyTrivialAutomorphisms p O ↔ Continuous k ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l := by
  refine ⟨fun m => ?_, fun m => Subgroup.subset_closure m⟩
  induction m using Subgroup.closure_induction with
  | mem _ m => exact m
  | one => exact ⟨continuous_id, fun _ _ => rfl⟩
  | mul a b _ _ u v => exact ⟨u.1.comp v.1, fun l o => (congrArg (· ∘ b) (u.2 l o)).trans (v.2 l o)⟩
  | inv a _ u => exact ⟨u.1.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv), fun l o => funext fun y => (congrFun (u.2 l o) (a⁻¹ y)).symm.trans (by simp)⟩
theorem hom_comp_conj_eq {l : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom O l) {q : Y.Q} (m : q ∈ O) : l ∘ MulAut.conj q = l := funext fun y => by
  show l (q * y * q⁻¹) = l y
  by_cases e : y ∈ O
  · have a := o.2.2 _ (mul_mem (mul_mem m e) (inv_mem m)) _ m
    rw [inv_mul_cancel_right, o.2.2 _ m _ e] at a
    linear_combination -a
  · rw [o.2.1 y e, o.2.1 _ fun z => e (by rwa [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m] at z)]
theorem conj_mem_tg {q : Y.Q} (m : q ∈ O) : MulAut.conj q ∈ HomologyTrivialAutomorphisms p O := mem_homologyTrivialAutomorphisms_iff.2 ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun _ o => hom_comp_conj_eq o m⟩
theorem inner_le_homologyTrivialAutomorphisms_top : In Y.Q ≤ HomologyTrivialAutomorphisms p ⊤ := by rintro _ ⟨q, rfl⟩; exact conj_mem_tg trivial
theorem layer_property_of_as {T} (H : IR.ForallSurfaceGroupAutomorphisms T) (G : Subgroup (MulAut Y.Q)) (a : In Y.Q ≤ G) (b : G ≤ HomologyTrivialAutomorphisms p ⊤) : T p Y.Q G := H p Y.Q Y.g Y.a Y.b G Y.odd (pro Y) Y.sf a fun k m => ⟨(mem_homologyTrivialAutomorphisms_iff.1 (b m)).1, by
  have : ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, (l (k y)).toAdd = (l y).toAdd := fun l c y => IR.padicInt_to_padicComplex_injective (congrFun ((mem_homologyTrivialAutomorphisms_iff.1 (b m)).2 (fun y => zC p (l y).toAdd)
    ⟨IR.continuous_padicInt_to_padicComplex₂.comp (continuous_toAdd.comp c), fun _ n => absurd trivial n, fun _ _ _ _ => by simp⟩) y)
  intro l l' c c'
  simp only [om, Function.comp_apply, this l c, this l' c']⟩
def ContinuousMulAut (Y : ClosedProPSurfaceGroup p) : Subgroup (MulAut Y.Q) where
  carrier := {s | Continuous s}
  mul_mem' {s _} u v := Continuous.comp (g := s) u v
  one_mem' := continuous_id
  inv_mem' {s} u := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := s.toEquiv) u
def rs (c : IsOpenCharacteristicSubgroup O) : ContinuousMulAut Y →* MulAut O where
  toFun k :=
    { toFun := fun v => ⟨k.1 v, c.2 k k.2 _ v.2⟩
      invFun := fun v => ⟨k⁻¹.1 v, c.2 _ k⁻¹.2 _ v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      map_mul' := fun u v => Subtype.ext (by simp) }
  map_one' := rfl
  map_mul' _ _ := rfl
theorem continuous_rs₃ (c : IsOpenCharacteristicSubgroup O) (k) : Continuous (rs c k) := (Continuous.comp k.2 continuous_subtype_val).subtype_mk _
def rt (c : IsOpenCharacteristicSubgroup O) : HomologyTrivialAutomorphisms p O →* MulAut O := (rs c).comp (Subgroup.inclusion fun _ m => (mem_homologyTrivialAutomorphisms_iff.1 m).1)
def pc (Φ : OrderValuationLatticeBasis p h) (x : Fin h ⊕ Fin h → O) (z : O → SurfacePowerSeriesRing p h) : Fin (2 * h - 2) → LayerCoefficientField p h := Φ.π *ᵥ (ge p h ∘ z ∘ x)
variable (c : IsOpenCharacteristicSubgroup O) (u : IsUniversalSurfaceCharacter x χ)
include c u
theorem fx : (∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) ∧ (∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev →
    ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) ∧ (∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ) ∧
    ∀ (I : Type) [Finite I] (ψ : O →* MvPowerSeries I ℤ_[p]), Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃! ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ := by
  obtain ⟨f1, f2, f3, f4⟩ := layer_property_of_as IR.foxVectorStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top O h x χ c u
  refine ⟨f1, f2, fun ψ k => ?_, f4⟩
  obtain ⟨e, a, b⟩ := f3 ((TrivSqZeroExt.inlHom _ _).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp k)
  exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] _ _).toRingHom.comp e, TrivSqZeroExt.continuous_fst.comp a, MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun b y)⟩
theorem zw (w) : mu X w = 0 ↔ ∃ z ∈ ContinuousTwistedCocycles χ, z ∘ x = w := (fx c u).2.1 _ (.id _) continuous_id w
theorem character_eq_iff_forall_hom_eq (y z : O) : (χ z = χ y ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l z = l y) ∧ (χ z = χ y ↔ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l z = l y) := by
  obtain ⟨-, k, -⟩ := layer_property_of_as (IR.surfaceFoxMatrixProducts_of IR.foxVectorStatement_holds) _ le_rfl inner_le_homologyTrivialAutomorphisms_top O h x χ c u
  have d : χ (z * y⁻¹) = 1 ↔ χ z = χ y := ⟨fun e => by rw [← inv_mul_cancel_right z y, map_mul, e, one_mul], fun e => by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one]⟩
  refine ⟨by rw [← d, (k _).2.1]; simp only [map_mul, map_inv, mul_inv_eq_one], d.symm.trans ((k _).2.2.trans (forall₂_congr fun l o => ?_))⟩
  have := o.2.2 _ (z * y⁻¹).2 _ y.2
  rw [← Subgroup.coe_mul, inv_mul_cancel_right] at this
  rw [this, add_eq_right]
theorem character_rt_eq (k y) : χ (rt c k y) = χ y := (character_eq_iff_forall_hom_eq c u _ _).2.2 fun l o => congrFun ((mem_homologyTrivialAutomorphisms_iff.1 k.2).2 l o) y
theorem rt_mem_to {G : Subgroup (MulAut Y.Q)} {k : HomologyTrivialAutomorphisms p O} (m : k.1 ∈ G) : ⇑(rt c k) ∈ HomologyTrivialStabilizer₂ p (cs G) O := ⟨⟨_, ⟨k, m, rfl⟩, fun _ => rfl⟩, fun l o y => (character_eq_iff_forall_hom_eq c u _ _).1.1 (character_rt_eq c u k y) l o⟩
theorem comp_rt_mem_zc (k) {R : Type} [CommRing R] [TopologicalSpace R] {ev : SurfacePowerSeriesRing p h →+* R} {z} (m : z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) : z ∘ rt c k ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
  IR.comp_mem_continuousTwistedCocycles₂ (continuous_rs₃ c _) (map_mul _) (fun y => congrArg ev (character_rt_eq c u k y)) m
variable (Φ : OrderValuationLatticeBasis p h)
theorem mu_cocycle_eq_zero {z} (m : z ∈ ContinuousTwistedCocycles χ) : mu (ge p h ∘ X) (ge p h ∘ z ∘ x) = 0 := by rw [IR.tt_mu, (zw c u _).2 ⟨z, m, rfl⟩, map_zero]
theorem matrix_eq_of_mulVec_pc_eq (τ : RingAut (LayerCoefficientField p h)) {n : Type} {M M' : Matrix n _ (LayerCoefficientField p h)} (e : ∀ z ∈ ContinuousTwistedCocycles χ, M *ᵥ (τ ∘ pc Φ x z) = M' *ᵥ (τ ∘ pc Φ x z)) : M = M' := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (SurfacePowerSeriesRing p h)) (Φ.s *ᵥ Pi.single j 1)
  choose w hw using hd
  have hw : ge p h ∘ w = ge p h d • Φ.s *ᵥ Pi.single j 1 := funext fun i => (hw i).trans (Algebra.smul_def _ _)
  obtain ⟨z, m, rfl⟩ := (zw c u w).1 (gi (by rw [← IR.tt_mu, hw, mu_eq_symplecticRow_dotProduct, dotProduct_smul, ← mu_eq_symplecticRow_dotProduct, so, smul_zero, map_zero]))
  have := e z m
  rw [pc, hw, mulVec_smul, ps, show τ ∘ (ge p h d • Pi.single j 1) = τ (ge p h d) • Pi.single j 1 from funext fun i => by simp [Pi.single_apply, apply_ite τ, -algebraMap_smul], mulVec_smul, mulVec_smul] at this
  exact smul_right_injective _ ((map_ne_zero τ).2 (gn (nonZeroDivisors.coe_ne_zero d))) this
theorem cocycle_class_semilinear_action {γ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h} {τ : LayerCoefficientField p h →+* LayerCoefficientField p h} (e : ∀ a, τ (ge p h a) = ge p h (γ a)) {k : O → O} {J : Matrix _ _ (SurfacePowerSeriesRing p h)} (f : ∀ i, IsSurfaceFoxVector x χ (k (x i)) (J i)) (g : ∀ y, γ (χ (k y)) = χ y) {z} (m : z ∈ ContinuousTwistedCocycles χ) :
    (Φ.π * (J.map γ).map (ge p h) * Φ.s.map τ) *ᵥ (τ ∘ pc Φ x z) = pc Φ x (γ ∘ z ∘ k) := by
  have a : ∀ z ∈ ContinuousTwistedCocycles χ, (J.map γ).map (ge p h) *ᵥ (τ ∘ ge p h ∘ z ∘ x) = ge p h ∘ (γ ∘ z ∘ k) ∘ x := fun z m => funext fun i => by
    simp only [Function.comp_apply, f i _ (.id _) continuous_id z m, e, map_sum, map_mul, mulVec, dotProduct, map_apply, RingHom.id_apply]
  have b := a _ (IR.character_sub_one_mem_Zc u.2.2.1)
  rw [show (fun y => χ y - 1) ∘ x = X from funext fun i => by simp [u.2.2.2], show (γ ∘ (fun y => χ y - 1) ∘ k) ∘ x = X from funext fun i => by simp [g, u.2.2.2]] at b
  obtain ⟨t, w⟩ := (Φ.bas.2.2 _).1 (mu_cocycle_eq_zero c u m)
  have d : Φ.s.map τ *ᵥ (τ ∘ pc Φ x z) = τ ∘ ge p h ∘ z ∘ x - τ t • τ ∘ ge p h ∘ X := funext fun i => by
    rw [← RingHom.map_mulVec, pc, eq_sub_of_add_eq w.symm]
    simp [-algebraMap_smul]
  rw [← mulVec_mulVec, ← mulVec_mulVec, d, mulVec_sub, mulVec_smul, a z m, b, mulVec_sub, mulVec_smul, Φ.bas.2.1, smul_zero, sub_zero, pc]
omit u in
theorem act (L : LayerMatrixData p O) (k) {z} (m : z ∈ ContinuousTwistedCocycles L.χ) : (L.ρ k⁻¹).1 *ᵥ pc L.Φ L.x z = pc L.Φ L.x (z ∘ rt c k) := by
  choose α a _ using (fx c L.uv).1
  rw [L.mat k (fun i => rt c k (L.x i)) (of fun i => α _) fun i => ⟨rfl, a _⟩]
  exact cocycle_class_semilinear_action c L.uv L.Φ (γ := .id _) (τ := .id _) (fun _ => rfl) (J := of fun i => α (rt c k (L.x i))) (fun _ => a _) (character_rt_eq c L.uv k) m
omit u in
theorem tr (L : LayerMatrixData p O) (k) {J t δ} (j : IsSurfaceCohomologyMatrix L.x L.χ (rt c k) J t δ) : (L.ρ k⁻¹).1.trace = ge p _ t := by
  obtain ⟨j1, -, m, -, m2, rfl, -⟩ := j
  rw [L.mat k (fun i => rt c k (L.x i)) J fun i => ⟨rfl, j1 i⟩, trace_middle_homology ⟨0, zero_lt_two.trans_le L.uv.2.1.1⟩ (gn (xn _)) L.Φ.bas.1 L.Φ.bas.2.1 L.Φ.bas.2.2 (funext fun i => ?_) (IR.s1_mu _ m2), ← AddMonoidHom.map_trace,
    map_sub, map_sub, map_one]
  have := j1 i _ (.id _) continuous_id (fun y => L.χ y - 1) (IR.character_sub_one_mem_Zc L.uv.2.2.1)
  simp only [character_rt_eq c L.uv, L.uv.2.2.2, add_sub_cancel_left, RingHom.id_apply] at this
  rw [← RingHom.map_mulVec]
  exact congrArg (ge p _) this.symm
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
