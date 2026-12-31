import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.GenericPointData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LayerMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.ContinuousAutomorphismTrace

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]} {T N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]}
  {L L' : (Q → ℂ_[p]) → Q → ℂ_[p]} {x : Q → ℂ_[p]} (f : ∀ v, IsZeroExtendedHom U (Φ v) ∧ ∀ i, Φ v (z i) = v i) (l : ∀ v, L (Φ v) = Φ (T *ᵥ v))
include f l
theorem t4_c1 {a M} (r : t4R x a 1 z L M) : c0 (of (M ∘ z)) = T := toLin'.injective (LinearMap.ext fun v => funext fun i => by
  have := (r (z i)).2.1 (Φ v ∘ Subtype.val) (mem_continuousTwistedCocycles_iff₂.2 ⟨(f v).1.1.comp continuous_subtype_val, fun y w => by simpa using (f v).1.2.2 _ y.2 _ w.2⟩)
  rw [show Function.extend Subtype.val (Φ v ∘ Subtype.val) 0 = Φ v from funext fun y => (em (y ∈ U)).elim (fun o => Subtype.val_injective.extend_apply _ _ (⟨y, o⟩ : U)) fun o =>
    (Function.extend_apply' _ _ _ fun ⟨w, e⟩ => o (e ▸ w.2)).trans ((f v).1.2.1 y o).symm, l, (f _).2] at this
  simp only [Function.comp, (f v).2] at this
  exact this.symm)
theorem exists_plane_of_vector (l' : ∀ v, L' (Φ v) = Φ (N *ᵥ v)) (hx : IsZeroExtendedHom U x) {β : ℂ_[p]} {v} {m : ℕ} (o : (T - β • 1) ^ m *ᵥ v = 0) (n0 : Φ (N *ᵥ v) = (1 - β) • x) (n1 : ∀ i : ℕ, N *ᵥ (T - β • 1) ^ (i + 1) *ᵥ v = 0) :
    ∃ a, t4P U x a ∧ (∀ n, L (fun y => (a y).coeff n) = fun y => (β • a y + (a y).derivative).coeff n) ∧ (∀ n, L' (fun y => (a y).coeff n) = fun y => (Polynomial.C ((1 - β) * x y)).coeff n) ∧ cf 0 0 1 ∘ (PlaneCharacter x a 1 ∘ z - 1) = v := by
  obtain ⟨a, a1, a2⟩ : ∃ a : Q → Polynomial ℂ_[p], (∀ y, (a y).natDegree ≤ m) ∧ ∀ n y, (a y).coeff n = Φ ((n.factorial : ℂ_[p])⁻¹ • (T - β • 1) ^ n *ᵥ v) y :=
    ⟨fun y => ∑ n ∈ Finset.range m, .monomial n (Φ ((n.factorial : ℂ_[p])⁻¹ • (T - β • 1) ^ n *ᵥ v) y), fun y => Polynomial.natDegree_sum_le_of_forall_le _ _ fun n k => (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.1 k).le, fun n y => by
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      exact ite_eq_left_iff.2 fun k => by rw [← pow_sub_mul_pow _ (not_lt.1 k), ← mulVec_mulVec, o]; simp⟩
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative]
  refine ⟨a, ⟨hx, ⟨m, a1⟩, fun n => by simp only [a2]; exact (f _).1⟩, fun n => ?_, fun n => ?_, funext fun i => by simp [cf_Ex_eq, a2, (f _).2, show cf 0 0 1 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by simp [cf, coeff_one]]⟩ <;> simp only [a2]
  · have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
    have := (Nat.cast_ne_zero (R := ℂ_[p])).2 n.factorial_ne_zero
    refine (l _).trans (funext fun y => ?_)
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Nat.factorial_succ]
    simp only [mulVec_smul, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast; field_simp; ring
  refine (l' _).trans (funext fun y => ?_)
  cases n with
  | zero => simp [n0]
  | succ n => simp [mulVec_smul, n1, -mulVec_mulVec, Polynomial.coeff_one]
end
theorem t4_of (_ : LogarithmsOnPolynomialFunctions) (_ : CocyclesFromFoxValues) (ta : TA) (tb : SecondPlaneStatement) (fd : ExistsWeightOneDerivation) (go : ExistsGoodGeneratorPoint) (l3 : L3) : T4 := by
  unfold L3 VirtuallySolubleAction.ForAllGroupRingPairs at l3
  intro p _ Y G S s sG q e φ cp SG sm h1 hq he φ1 ju w1 mv U cr D DG ug po
  by_contra nm
  obtain ⟨h, z, χ, u⟩ := PowerSeriesLayers.CharacteristicOpenLayers.layer_property_of_as universalStatement_holds _ le_rfl PowerSeriesLayers.CharacteristicOpenLayers.inner_le_homologyTrivialAutomorphisms_top U cr.1
  obtain ⟨Φ, T, N, N', a, m, x, f, f', n1, t1, t2, c, a1, a2, a3, x1, x2⟩ := exists_layer_matrix_fixed_vector p Y G S s sG q e φ cp SG sm h1 hq he φ1 ju w1 mv U cr D DG ug nm h z χ u
  have e0 : e ≠ 0 := fun o => by simp [o] at φ1
  have ag : ∀ T, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Y.Q G := fun T H => by
    obtain ⟨-, E, _, _, _, _, κ, ct, rfl⟩ := cp
    exact PowerSeriesLayers.CharacteristicOpenLayers.layer_property_of_as H _ le_rfl PowerSeriesLayers.CharacteristicOpenLayers.inner_le_homologyTrivialAutomorphisms_top E κ ct fun g => sm _ ⟨g, rfl⟩
  have K := ag _ t4_k U (fun k o => cr.2 k (sm k o).1) h z χ u
  have f1 := fun v => And.intro (f v).1 (f v).2.1
  have lt v : lw (.single s e⁻¹) (Φ v) = Φ (T *ᵥ v) := by simp [lw, (f v).2.2.1, e0]
  have ta' : T *ᵥ N *ᵥ a = -(N *ᵥ a) := by
    have := congrArg (· *ᵥ a) c
    have b := a3 0
    simp only [zero_smul, sub_zero, zero_add, pow_one] at b
    simpa only [sub_mulVec, ← mulVec_mulVec, b, zero_sub, neg_eq_iff_eq_neg] using this
  have hx := (f (N *ᵥ a)).1
  have x0 : Φ (N *ᵥ a) ≠ 0 := fun o => a2 (funext fun i => ((f _).2.1 i).symm.trans (congrFun o _))
  have xs : lg s (Φ (N *ᵥ a)) = -e • Φ (N *ᵥ a) := by rw [(f _).2.2.1, ta', map_neg, smul_neg, neg_smul]
  have sD := fun k o => sm k (DG o)
  obtain ⟨d, d1, d2, k, d3⟩ := fd p Y S s e φ U D x _ (sm s sG) φ1 cr ju ug sD po x1 hx x0 xs x2 N' n1 (fun l o => by
    rw [← f' l o, br, (f _).2.2.1, (f _).2.2.2, (f _).2.2.1, map_smul, (f _).2.2.2, ← smul_sub, ← map_sub, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, c]) (8 * h + 8)
  have wn (n : ℕ) (l : n ≤ 8 * h + 8) : WeightOneNearLine (.single s e⁻¹) d U (Φ (N *ᵥ a)) n := ⟨k, fun t a b c e f g i j k y m => (pow_dvd_pow X l).trans (d3 t a b c e f g i j k y m)⟩
  have dG : ∀ k ∈ d.support, k ∈ G := fun k o => sup_le DG ((Subgroup.map_le_range _ _).trans cp.1) (d1 k o)
  have su : ∀ k ∈ (Finsupp.single s e⁻¹).support ∪ d.support, k ∈ G := fun k o => (Finset.mem_union.1 o).elim (fun o => Finset.mem_singleton.1 (Finsupp.support_single_subset o) ▸ sG) (dG k)
  have ld v : lw d (Φ v) = Φ (N *ᵥ v) := (d2 _ (f v).1).trans (f v).2.2.2
  obtain ⟨t, ht, tn, tx, g⟩ := go p Y S s e φ U D x _ (sm s sG) φ1 cr ju ug sD po x1 hx x0 xs x2 mv d d1 (wn 1 (by omega))
  obtain ⟨Ω, _, _, j, j', j0, j1, L⟩ := ag _ l3 _ d U su cr.1 _ hx t ht tx
  clear l3
  have h1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have y1 : lw (.single s e⁻¹) (Φ (N *ᵥ a)) = -Φ (N *ᵥ a) := by rw [lt, ta', map_neg]
  have y2 : lw d (Φ (N *ᵥ a)) = 0 := (d2 _ hx).trans ((Submodule.span_le (p := (LinearMap.applyₗ (Φ (N *ᵥ a))).ker)).2 (by
    rintro _ ⟨k, o, m, -, rfl⟩
    have : (pb k - 1) (Φ (N *ᵥ a)) = 0 := sub_eq_zero.2 (by rw [x1]; exact congrArg (algebraMap ℚ_[p] ℂ_[p] ∘ ·) (x2 k o))
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (show _ = 0 by rw [pow_succ, LinearMap.applyₗ_apply_apply, Module.End.mul_apply, this, map_zero])) n1)
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_plane_of_vector f1 lt ld hx a1 (by simp) a3
  obtain ⟨A1, B1, r1, r2, o1⟩ := exists_data_at_point_of_plane K b1 h1 su (.inl rfl) y1 y2 b2 b3 (wn _ le_rfl) fun _ _ => rfl
  obtain ⟨A2, B2, r3, r4, o2⟩ := exists_data_at_point_of_plane K b1 ht su (.inl rfl) y1 y2 b2 b3 (wn _ le_rfl) tx
  have O : GeneratorValueData.O1 ⟨PlaneCharacter (Φ (N *ᵥ a)) b 1 ∘ z - 1, of (A1 ∘ z), of (B1 ∘ z)⟩ := by
    unfold GeneratorValueData.O1
    rw [t4_c1 f1 lt r1, t4_c1 f1 ld r2, t4_x0]
    exact ⟨funext fun _ => sub_self _, fun o => a2 (funext fun i => by simpa [cf_Ex_eq, (f _).2.1, show cf 1 0 0 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by simp [cf, coeff_one]] using congrFun o i), eq_add_of_sub_eq' c, fun u v => ⟨t1 u v, t2 u v⟩⟩
  have g1 := t4_go K b1 ht tn e0 sG dG r3 r4 g
  have q1 := point_data_eq_at_one_and_generic_point K b1 ht tn r1 r2 r3 r4 (L b b1.2.1 b1.2.2)
  obtain ⟨y, n, z1, z2, z3⟩ := t4_sec t1 t2 c a1 fun u => by simpa only [t4_c1 f1 ld r2, b4] using ta _ Ω j j' h _ _ j0 j1 o1 o2 O g1 q1 u
  obtain ⟨b', c1, c2, c3, c4⟩ := exists_plane_of_vector f1 lt ld hx z1 (by simpa using congrArg Φ (z2 0)) fun i => z2 _
  obtain ⟨A3, B3, r5, r6, o3⟩ := exists_data_at_point_of_plane K c1 h1 su (.inr rfl) y1 y2 c2 c3 (wn 2 (by omega)) fun _ _ => rfl
  obtain ⟨A4, B4, r7, r8, o4⟩ := exists_data_at_point_of_plane K c1 ht su (.inr rfl) y1 y2 c2 c3 (wn 2 (by omega)) tx
  have := tb _ Ω j j' h _ _ j0 j1 o1 o2 O g1 q1 _ _ o3 o4 ((t4_c1 f1 lt r5).trans (t4_c1 f1 lt r1).symm) ((t4_c1 f1 ld r6).trans (t4_c1 f1 ld r2).symm)
    (t4_q0 K b1 h1 r1 r2 r5 r6) (t4_q0 K b1 ht r3 r4 r7 r8) (point_data_eq_at_one_and_generic_point K c1 ht tn r5 r6 r7 r8 (L b' c1.2.1 c1.2.2))
  exact z3 (by simpa only [b4, c4] using this)
end ProPGrothendieck.SO.F
