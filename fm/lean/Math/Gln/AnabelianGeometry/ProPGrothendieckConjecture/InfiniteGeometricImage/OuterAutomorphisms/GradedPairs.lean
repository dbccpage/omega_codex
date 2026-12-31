import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LengthBoundStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOfCharacter.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.SO.H
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc cb ntL)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
section
variable {C V V' : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup V'] [Module C V'] (W : ℕ → Submodule C V)
def hhA : Subalgebra C (End C V × End C V) where
  carrier := {A | ∀ i l, (l ∈ W i → A.1 l ∈ W i ∧ A.2 l ∈ W i) ∧ (l ∈ W (i + 1) → A.2 l - A.1 l ∈ W i)}
  mul_mem' := fun {A B} a b i l => ⟨fun m => ⟨((a i _).1 ((b i l).1 m).1).1, ((a i _).1 ((b i l).1 m).2).2⟩, fun m => by
    simpa using add_mem ((a i _).1 ((b i l).2 m)).2 ((a i _).2 ((b _ l).1 m).1)⟩
  add_mem' := fun {A B} a b i l => ⟨fun m => ⟨add_mem ((a i l).1 m).1 ((b i l).1 m).1, add_mem ((a i l).1 m).2 ((b i l).1 m).2⟩, fun m => by
    simpa [add_sub_add_comm] using add_mem ((a i l).2 m) ((b i l).2 m)⟩
  algebraMap_mem' := fun c i l => ⟨fun m => ⟨(W i).smul_mem c m, (W i).smul_mem c m⟩, fun _ => by simp⟩
variable {W}
theorem gradedPair_mem_comap (L : V' →ₗ[C] V) {A A' B B'} (h : (A, A') ∈ hhA W) (a : ∀ c, L (B c) = A (L c)) (a' : ∀ c, L (B' c) = A' (L c)) : (B, B') ∈ hhA fun i => (W i).comap L := fun i l => by
  simpa only [Submodule.mem_comap, map_sub, a, a'] using h i (L l)
theorem trace_eq_of_mem_gradedPairs [Module.Finite C V] {r} (a : W 0 = ⊥) (b : W r = ⊤) {A A'} (h : (A, A') ∈ hhA W) : LinearMap.trace C V A' = LinearMap.trace C V A := by
  have : ∀ i, ∀ l ∈ W i, ((A' - A) ^ i) l = 0 := fun i => by
    induction i with
    | zero => exact fun l m => (Submodule.mem_bot C).1 (a ▸ m)
    | succ i t => exact fun l m => by rw [pow_succ]; exact t _ ((h i l).2 m)
  rw [← sub_eq_zero, ← map_sub]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨r, LinearMap.ext fun l => this r l (b ▸ trivial)⟩).eq_zero
end
variable {p : ℕ} [Fact p.Prime]
theorem outerLog_eq_log_and_log_exists {X : Fr p} (e : X.E) : SurfaceGroupOuterActions.ActionLogarithm e = lg (X.κ e) ∧ leG p (X.κ e) := by
  have a : SurfaceGroupOuterActions.ActionLogarithm e = lg (X.κ e) := by funext f q; simp only [SurfaceGroupOuterActions.ActionLogarithm, lg, map_pow]
  refine ⟨a, fun φ ⟨c, N, d, n, h⟩ => ?_⟩
  obtain ⟨u, v, -⟩ := SurfaceGroupOuterActions.C.action_pow_pow_sub_norm_bound SurfaceGroupOuterActions.an_holds₂ n.1 ⟨c, h⟩ e
  exact a ▸ ⟨u, fun y => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η o => (v η o).mono fun k t => by simpa [dist_eq_norm] using t y⟩
theorem trace_bc_mul_pow_invariant {X : Fr p} {e u : X.E} {Θ} (op : SurfaceGroupOuterActions.IsInducedOperator Θ (SurfaceGroupOuterActions.ActionLogarithm e)) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O} (t : SurfaceGroupOuterActions.TransformsBy ρ φ) (h : SurfaceGroupOuterActions.IsHomBasisExtendedByZero O φ) (cr : IsOpenCharacteristicSubgroup O) {n r : ℕ} (n0 : n ≠ 0) {W : ℕ → Submodule ℂ_[p] X.F} (a : W 0 = ⊥)
    (b : ∀ l, l ∈ W r ↔ IsZeroExtendedHom O l) (c : ∀ q i, ∀ l ∈ W i, l ∘ MulAut.conj q ∈ W i) (d : (LinearMap.funLeft _ _ (X.κ (e ^ n)), LinearMap.funLeft _ _ (X.κ (u⁻¹ * e ^ n * u))) ∈ hhA W) (q) (j : ℕ) :
    (bc (ρ (X.j (X.κ u q))) * Θ ι ρ ^ j).trace = (bc (ρ (X.j q)) * Θ ι ρ ^ j).trace := by
  obtain ⟨-, -, -, -, -, inj, ho, -⟩ := SurfaceGroupOuterActions.C.layerCohomology_holds.2 p X ι ρ φ O t h
  let R : X.E →* Matrix ι ι ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ
  have r1 : ∀ x c, ntL φ (toLin' (R x⁻¹) c) = ntL φ c ∘ X.κ x := fun x c => funext fun y => by
    change cb φ (bc _ *ᵥ c) y = cb φ c _
    simp only [cb, SurfaceGroupOuterActions.bc_mulVec_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul, ← inv_inv x, (t.2 k).2, inv_inv]; simp only [mul_comm]
  have l1 : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (R e⁻¹ ^ p ^ k - 1)) atTop (𝓝 (Θ ι ρ)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => by
    have := ((ntL φ).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 inj)).isInducing.tendsto_nhds_iff (f := fun k' : ℕ => toLin' (((p : ℂ_[p]) ^ k')⁻¹ • (R e⁻¹ ^ p ^ k' - 1)) (Pi.single k 1)) (l := atTop)
      (y := Θ ι ρ *ᵥ Pi.single k 1) |>.2 (tendsto_pi_nhds.2 fun y => by
        have := ((outerLog_eq_log_and_log_exists e).2 _ ⟨((ho _).1 ⟨Pi.single k 1, rfl⟩).1, O, 2, cr, (matrixLog_ho ((ho _).1 ⟨_, rfl⟩)).2⟩).2 y
        rw [← (outerLog_eq_log_and_log_exists e).1, op ι ρ φ t] at this
        refine this.congr fun k' => ?_
        rw [Function.comp, ← map_pow R, inv_pow, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, r1, toLin'_one, map_pow]; rfl)
    simpa only [toLin'_apply, mulVec_single_one, col_apply] using tendsto_pi_nhds.1 this i
  have l2 : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (R (e ^ n)⁻¹ ^ p ^ k - 1)) atTop (𝓝 ((n : ℂ_[p]) • Θ ι ρ)) := by
    have := l1.mul (tendsto_finsetSum (Finset.range n) fun i _ => (tendsto_sub_nhds_zero_iff.1 (le_lim l1)).pow i)
    simp only [one_pow, Finset.sum_const, Finset.card_range, mul_smul_comm, mul_one, smul_mul_assoc, mul_geom_sum] at this
    rw [Nat.cast_smul_eq_nsmul]
    exact this.congr fun k => by rw [← inv_pow e, map_pow, pow_right_comm]
  let S := (hhA fun i => (W i).comap (ntL φ)).comap ((toLinAlgEquiv' (R := ℂ_[p]) (n := ι)).toAlgHom.prodMap toLinAlgEquiv'.toAlgHom)
  have e1 : R u⁻¹ * R u = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have cj : ∀ (A : Matrix ι ι ℂ_[p]) (k : ℕ), (R u⁻¹ * A * R u) ^ k = R u⁻¹ * A ^ k * R u := fun A k => Units.conj_pow' ⟨R u, R u⁻¹, mul_eq_one_comm.1 e1, e1⟩ A k
  have m1 : (R (e ^ n)⁻¹, R (u⁻¹ * e ^ n * u)⁻¹) ∈ S := gradedPair_mem_comap _ d (r1 _) (r1 _)
  have m2 := S.smul_mem (S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto (l2.prodMk_nhds ((l2.const_mul (R u⁻¹)).mul_const (R u))) (.of_forall fun k => by
    have := S.smul_mem (sub_mem (pow_mem m1 (p ^ k)) (one_mem S)) ((p : ℂ_[p]) ^ k)⁻¹
    rw [show R (u⁻¹ * e ^ n * u)⁻¹ = R u⁻¹ * R (e ^ n)⁻¹ * R u by simp only [_root_.mul_inv_rev, inv_inv, map_mul, mul_assoc], Prod.pow_mk, cj] at this
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e1]
    exact this)) (n : ℂ_[p])⁻¹
  simp only [Prod.smul_mk, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ (Nat.cast_ne_zero.2 n0 : (n : ℂ_[p]) ≠ 0)] at m2
  have m3 : (R (X.j q⁻¹)⁻¹, R (X.j q⁻¹)⁻¹) ∈ S := gradedPair_mem_comap (A := LinearMap.funLeft _ _ (X.κ (X.j q⁻¹))) _ (fun i l => ⟨fun m => and_self_iff.2 (by rw [(X.inn 1 _).2.1]; exact c _ i l m), fun _ => by simp⟩) (r1 _) (r1 _)
  have := trace_eq_of_mem_gradedPairs (W := fun i => (W i).comap (ntL φ)) (r := r) (by rw [a]; exact LinearMap.ker_eq_bot.2 inj) (eq_top_iff.2 fun c _ => (b _).2 ((ho _).1 ⟨c, rfl⟩)) (S.mul_mem m3 (pow_mem m2 j))
  rw [map_inv X.j, inv_inv] at this
  refine .trans ?_ ((trace_toLin'_eq _).symm.trans (this.trans (trace_toLin'_eq _)))
  change (R _ * _).trace = (R _ * (_ * _ * _) ^ j).trace
  rw [cj, (X.inn _ _).1, map_mul, map_mul, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem tj_single_inv_pow_mul {s : MulAut Y.Q} {m : ℕ} (g : leG p (s ^ p ^ m)) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {ψ} (l : ψ ∈ FiniteOrderCharacters₂ p U) (e) (j) :
    P.tj (.single s 1) (((p : ℂ_[p]) ^ m)⁻¹ * e) j ψ = ((p : ℂ_[p]) ^ m)⁻¹ ^ j * P.tj (.single (s ^ p ^ m) 1) e j ψ := by
  have cr := fun W => exists_Cr_subgroup_subset_open (W := W) (fun N o _ => Y.pro ⟨N, o⟩) Y.sf
  have T := fun (c : ContinuousTwistedCocycles ψ) => (g _ (Pq_odE_of_mem_cocycles cr o l c.2)).2
  choose B b1 b2 using fun c : ContinuousTwistedCocycles ψ => exists_cocycle_log_extensionByZero cr g o l c.2
  have b3 : ∀ c (y : U), B c y = lg (s ^ p ^ m) (odE U c.1) y := fun c y => by rw [b2, extensionByZero_coe]
  have ex : ∀ (a : ℂ_[p]) (c c' : U → ℂ_[p]) y, odE U (a • c + c') y = a * odE U c y + odE U c' y := fun a c c' y => by
    by_cases w : y ∈ U
    · exact (extensionByZero_coe _ ⟨y, w⟩).trans (by rw [extensionByZero_coe c ⟨y, w⟩, extensionByZero_coe c' ⟨y, w⟩]; rfl)
    · simp [extensionByZero_of_not_mem _ w]
  have li : ∀ (a : ℂ_[p]) c c', B (a • c + c') = a • B c + B c' := fun a c c' => funext fun y => by
    rw [Pi.add_apply, Pi.smul_apply, b3, b3, b3]
    exact tendsto_nhds_unique (T _ y) ((((T c y).const_mul a).add (T c' y)).congr fun n => by rw [Submodule.coe_add, Submodule.coe_smul, ex, ex]; ring)
  have z : B 0 = 0 := by simpa using li (-1) 0 0
  let A : End ℂ_[p] (ContinuousTwistedCocycles ψ) := ⟨⟨fun c => ⟨B c, b1 c⟩, fun c c' => Subtype.ext (by simpa using li 1 c c')⟩, fun a c => Subtype.ext (by simpa [z] using li a c 0)⟩
  have E : ∀ k (A : End ℂ_[p] (ContinuousTwistedCocycles ψ)), (∀ c (y : U), (A c).1 y = lg k (odE U c.1) y) → (Classical.epsilon fun A : End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = lw (.single k 1) (Function.extend (↑) c.1 0) y.1) = A := fun k A h => by
    replace h : ∀ c (y : U), (A c).1 y = lw (.single k 1) (Function.extend (↑) c.1 0) y.1 := fun c y => (h c y).trans (by simp [lw]; rfl)
    exact LinearMap.ext fun c => Subtype.ext (funext fun y => (Classical.epsilon_spec (p := fun A : End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = lw (.single k 1) (Function.extend (↑) c.1 0) y.1) ⟨A, h⟩ c y).trans (h c y).symm)
  rw [P.tj, P.tj, E _ A b3, E s (((p : ℂ_[p]) ^ m)⁻¹ • A) fun c y => (congrArg (_ * ·) (b3 c y)).trans (((tendsto_add_atTop_iff_nat m).1 (((T c y).const_mul _).congr fun n => by
    rw [← pow_mul, ← pow_add, add_comm m, pow_add (p : ℂ_[p])]; ring)).limUnder_eq).symm, smul_pow, map_smul, mul_pow]
  split_ifs <;> simp [mul_sub]
theorem nd_of_relIndex_ne_zero {G G' : Subgroup (MulAut Y.Q)} (i : G'.relIndex G ≠ 0) {x} (h : HoldsForPowersOnAllLayers p G' x) : HoldsForPowersOnAllLayers p G x := ⟨h.1, fun O n a b => by
  obtain ⟨P, -, u, v⟩ := h.2 O n a b
  exact ⟨P ⊓ G, inf_le_right, by rw [Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_ne_zero_trans u i, fun k w => v k w.1⟩⟩
theorem apply_mem_iff_of_cr {O : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) {k : MulAut Y.Q} (h : Continuous k) (y) : k y ∈ O ↔ y ∈ O :=
  ⟨fun m => by simpa using c.2 k⁻¹ (h.homeoOfEquivCompactToT2 (f := k.toEquiv)).continuous_symm _ m, c.2 k h y⟩
theorem Nn_mono_of_cr {G : Subgroup (MulAut Y.Q)} (g : ∀ k ∈ G, Continuous k) {O U : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) (d : IsOpenCharacteristicSubgroup U) (le : U ≤ O) : HomologyTrivialStabilizer p G U ≤ HomologyTrivialStabilizer p G O := fun k m => by
  classical
  obtain ⟨a, b, e⟩ := mem_nn_iff.1 m
  refine mem_nn_iff.2 ⟨a, apply_mem_iff_of_cr c (g k a), fun l h => funext fun y => ?_⟩
  by_cases w : y ∈ O
  swap
  · exact (h.2.1 _ (mt (apply_mem_iff_of_cr c (g k a) y).1 w)).trans (h.2.1 _ w).symm
  have := U.quotient_finite_of_isOpen d.1
  obtain ⟨r, r0, -, t⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite y
  have pw : ∀ y ∈ O, ∀ r : ℕ, l (y ^ r) = r * l y := fun y w r => by
    induction r with
    | zero => simpa using h.2.2 1 O.one_mem 1 O.one_mem
    | succ r i => rw [pow_succ, h.2.2 _ (pow_mem w r) _ w, i]; push_cast; ring
  have := congrFun (e ((U : Set Y.Q).indicator l) ⟨IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen d.1, d.1⟩ h.1, fun y e => Set.indicator_of_notMem e l, fun y e z e' => by
    simp [e, e', mul_mem e e', h.2.2 y (le e) z (le e')]⟩) (y ^ r)
  rw [Function.comp, Set.indicator_of_mem ((b _).2 t), Set.indicator_of_mem t, map_pow, pw _ w, pw _ (c.2 k (g k a) y w)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 r0.ne') this
end ProPGrothendieck.SO.H
