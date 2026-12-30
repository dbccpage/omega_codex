import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part03

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Module LieAlgebra ProPGrothendieck.IR
open ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers (ContinuousMulAut CongruenceAutSubgroup exists_characteristicOpen_le normal_of_characteristicOpen hom_comp_conj_eq power_mem_aux)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {C X : Type} [Field C] [AddCommGroup X] [Module C X] (M : Submodule C (End C X))
def ivC : Submodule C (End C X) where
  carrier := {A | ∀ S : Finset X, ∃ B ∈ M, ∀ φ ∈ S, A φ = B φ}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ => rfl⟩
  add_mem' a b S := let ⟨_, u, v⟩ := a S; let ⟨_, u', v'⟩ := b S; ⟨_, add_mem u u', fun φ m => congrArg₂ (· + ·) (v φ m) (v' φ m)⟩
  smul_mem' c _ a S := let ⟨_, u, v⟩ := a S; ⟨_, M.smul_mem c u, fun φ m => congrArg (c • ·) (v φ m)⟩
variable {M} {A A' : End C X}
theorem exists_mem_eq_on_fg_of_mem_ivC (m : A ∈ ivC M) {Z : Submodule C X} (f : Z.FG) : ∃ B ∈ M, ∀ φ ∈ Z, A φ = B φ := let ⟨S, e⟩ := f; (m S).imp fun _ h => ⟨h.1, fun _ k => LinearMap.eqOn_span h.2 (e ▸ k)⟩
theorem invariantForm_cl (m : A ∈ M) : A ∈ ivC M := fun _ => ⟨A, m, fun _ _ => rfl⟩
theorem commutator_mem_ivC_of_span {s : Set (End C X)} (h : ∀ a ∈ s, ∀ b ∈ s, a * b - b * a ∈ ivC M) (m : A ∈ ivC (Submodule.span C s)) (m' : A' ∈ ivC (Submodule.span C s)) : A * A' - A' * A ∈ ivC M := fun S => by
  obtain ⟨B, u, v⟩ := m (S ∪ S.image A')
  obtain ⟨B', u', v'⟩ := m' (S ∪ S.image A)
  have : Submodule.map₂ (LinearMap.mul C _ - (LinearMap.mul C _).flip) (Submodule.span C s) (Submodule.span C s) ≤ ivC M := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨a, i, b, j, rfl⟩
    exact h a i b j
  refine (this (Submodule.apply_mem_map₂ _ u u') S).imp fun D w => ⟨w.1, fun φ k => Eq.trans ?_ (w.2 φ k)⟩
  show A (A' φ) - A' (A φ) = B (B' φ) - B' (B φ)
  rw [v _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ k)), v' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ k)), v _ (Finset.mem_union_left _ k), v' _ (Finset.mem_union_left _ k)]
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)}
variable (G) in
def hasLogarithms : Prop := G ≤ ContinuousMulAut Y ∧ ∀ S : Finset (Y.Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Y.Q → ℂ_[p])) (ρ L : G → Module.End ℂ_[p] W), (∀ φ ∈ S, φ ∈ W) ∧ FiniteDimensional ℂ_[p] W ∧ (∀ φ ∈ W, IsPolynomialAlongLayer φ) ∧
  (∀ k φ, (ρ k φ).1 = φ.1 ∘ k.1 ∧ (L k φ).1 = lg k.1 φ.1 ∧ ∀ y, Filter.Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ.1 ((k.1 ^ p ^ n) y) - φ.1 y)) Filter.atTop (nhds (lg k.1 φ.1 y))) ∧ (∀ k k', L k * L k' - L k' * L k ∈ Submodule.span ℚ_[p] (Set.range L)) ∧
  ∀ (O : Subgroup Y.Q) (θ : G →₀ ℂ_[p]), IsOpen (O : Set Y.Q) → (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → (θ.sum fun k a => a • lg k.1 l) = 0) → (θ.sum fun k a => a • L k) ∈ Submodule.span ℂ_[p] (L '' {k | k.1 ∈ HomologyTrivialStabilizer p G O})
variable (h : hasLogarithms G)
def ivP : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {φ | IsPolynomialAlongLayer φ}
  zero_mem' := let ⟨_, _, _, _, _, w, _⟩ := h.2 ∅ (by simp); w _ (zero_mem _)
  add_mem' {a b} u v := let ⟨_, _, _, s, _, w, _⟩ := h.2 {a, b} (by simpa using And.intro u v); w _ (add_mem (s a (by simp)) (s b (by simp)))
  smul_mem' c a u := let ⟨W, _, _, s, _, w, _⟩ := h.2 {a} (by simpa using u); w _ (W.smul_mem c (s a (by simp)))
theorem polynomial_of_mem_image_val (S : Finset (ivP h)) : ∀ φ ∈ S.image Subtype.val, IsPolynomialAlongLayer φ := Finset.forall_mem_image.2 fun φ _ => φ.2
def ivΛ (k : MulAut Y.Q) : End ℂ_[p] (ivP h) := if m : k ∈ G then
  { toFun := fun φ => ⟨lg k φ, let ⟨_, _, L, s, _, w, e, _⟩ := h.2 _ (polynomial_of_mem_image_val h {φ}); (e ⟨k, m⟩ ⟨φ, s _ (by simp)⟩).2.1 ▸ w _ (L _ _).2⟩
    map_add' := fun a b => Subtype.ext (by
      obtain ⟨_, _, L, s, _, w, e, _⟩ := h.2 _ (polynomial_of_mem_image_val h {a, b})
      simpa only [Submodule.coe_add, fun φ => (e ⟨k, m⟩ φ).2.1] using congrArg Subtype.val (map_add (L ⟨k, m⟩) ⟨a, s _ (by simp)⟩ ⟨b, s _ (by simp)⟩))
    map_smul' := fun c a => Subtype.ext (by
      obtain ⟨_, _, L, s, _, w, e, _⟩ := h.2 _ (polynomial_of_mem_image_val h {a})
      simpa only [Submodule.coe_smul, RingHom.id_apply, fun φ => (e ⟨k, m⟩ φ).2.1] using congrArg Subtype.val (map_smul (L ⟨k, m⟩) c ⟨a, s _ (by simp)⟩)) } else 0
def logarithmOperatorSpan (K : Subgroup (MulAut Y.Q)) : Submodule ℂ_[p] (End ℂ_[p] (ivP h)) := Submodule.span ℂ_[p] (ivΛ h '' K)
variable {h} {k : MulAut Y.Q} {K : Subgroup (MulAut Y.Q)}
theorem logarithmOperator_val_eq_lg (m : k ∈ G) (φ : ivP h) : (ivΛ h k φ).1 = lg k φ := by rw [ivΛ, dif_pos m]; rfl
theorem tendsto_logarithmOperator (m : k ∈ G) (φ : ivP h) : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (φ.1 ∘ ⇑(k ^ p ^ n) - φ.1)) atTop (nhds (ivΛ h k φ).1) := by
  obtain ⟨_, _, L, s, _, w, e, _⟩ := h.2 _ (polynomial_of_mem_image_val h {φ})
  rw [logarithmOperator_val_eq_lg m]
  exact tendsto_pi_nhds.2 (e ⟨k, m⟩ ⟨φ, s _ (by simp)⟩).2.2
theorem exists_logarithmOperatorSpan_of_mem_span {W : Submodule ℂ_[p] (Y.Q → ℂ_[p])} {L : G → End ℂ_[p] W} (e : ∀ k φ, (L k φ).1 = lg k.1 φ.1) {X} (m : X ∈ Submodule.span ℂ_[p] (L '' {k | k.1 ∈ K})) :
    ∃ B ∈ logarithmOperatorSpan h K, ∀ (φ : ivP h) (m : φ.1 ∈ W), (X ⟨φ, m⟩).1 = B φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨k, m, rfl⟩ := m; exact ⟨_, Submodule.subset_span ⟨k, m, rfl⟩, fun φ _ => (e _ _).trans (logarithmOperator_val_eq_lg k.2 φ).symm⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => rfl⟩
  | add _ _ _ _ a b => exact let ⟨_, u, v⟩ := a; let ⟨_, u', v'⟩ := b; ⟨_, add_mem u u', fun φ m => congrArg₂ (· + ·) (v φ m) (v' φ m)⟩
  | smul c _ _ a => exact let ⟨_, u, v⟩ := a; ⟨_, Submodule.smul_mem _ c u, fun φ m => congrArg (c • ·) (v φ m)⟩
variable (h) in
def logarithmLieAlgebra : LieSubalgebra ℂ_[p] (End ℂ_[p] (ivP h)) :=
  { ivC (logarithmOperatorSpan h G) with
    lie_mem' := commutator_mem_ivC_of_span (by
      rintro _ ⟨k, m, rfl⟩ _ ⟨k', m', rfl⟩ S
      obtain ⟨_, _, L, s, _, w, e, b, _⟩ := h.2 _ (polynomial_of_mem_image_val h S)
      refine (exists_logarithmOperatorSpan_of_mem_span (K := G) (fun k φ => (e k φ).2.1) (Submodule.span_mono (Set.range_subset_iff.2 fun k => Set.mem_image_of_mem L k.2) (Submodule.span_le_restrictScalars ℚ_[p] ℂ_[p] _ (b ⟨k, m⟩ ⟨k', m'⟩)))).imp fun B u =>
        ⟨u.1, fun φ j => Subtype.ext (Eq.trans ?_ (u.2 φ (s _ (Finset.mem_image_of_mem _ j))))⟩
      simp only [LinearMap.sub_apply, End.mul_apply, Submodule.coe_sub, logarithmOperator_val_eq_lg m, logarithmOperator_val_eq_lg m', fun k φ => (e k φ).2.1]) }
theorem linearCombination_logarithmOperator_eq_lw {θ : MulAut Y.Q →₀ ℂ_[p]} (m : ∀ k ∈ θ.support, k ∈ G) (φ : ivP h) : (Finsupp.linearCombination ℂ_[p] (ivΛ h) θ φ).1 = lw θ φ := by
  simp only [Finsupp.linearCombination_apply, lw, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun k o => congrArg (θ k • ·) (logarithmOperator_val_eq_lg (m k o) φ)
theorem exists_logCombination_of_mem_logarithmOperatorSpan (l : K ≤ G) {B} (m : B ∈ logarithmOperatorSpan h K) : ∃ θ : MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ θ.support, k ∈ K) ∧ ∀ φ, (B φ).1 = lw θ φ := by
  obtain ⟨θ, a, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 m
  exact ⟨θ, a, linearCombination_logarithmOperator_eq_lw fun k o => l (a o)⟩
theorem exists_logarithmLieAlgebra_eq_logCombination {θ : MulAut Y.Q →₀ ℂ_[p]} (m : ∀ k ∈ θ.support, k ∈ G) : ∃ A : logarithmLieAlgebra h, ∀ φ, (A.1 φ).1 = lw θ φ :=
  ⟨⟨_, invariantForm_cl ((Finsupp.mem_span_image_iff_linearCombination _).2 ⟨θ, m, rfl⟩)⟩, linearCombination_logarithmOperator_eq_lw m⟩
theorem lie_val_eq_br {A B : logarithmLieAlgebra h} {S T} (a : ∀ φ, (A.1 φ).1 = S φ.1) (b : ∀ φ, (B.1 φ).1 = T φ.1) (φ) : (⁅A, B⁆.1 φ).1 = br S T φ.1 := by
  rw [br, ← a, ← b, ← a, ← b]; rfl
variable {N U : Subgroup Y.Q}
include h in
theorem eventually_pow_prime_pow_mem_congruence_kernel (c : IsOpenCharacteristicSubgroup N) (m : k ∈ G) : ∀ᶠ n in atTop, k ^ p ^ n ∈ CongruenceAutSubgroup N := by
  have := normal_of_characteristicOpen c
  have := N.quotient_finite_of_isOpen c.1
  have := QuotientGroup.discreteTopology c.1
  have : ∀ x : Y.Q, ∀ᶠ n in atTop, (((k ^ p ^ n) x : Y.Q) : Y.Q ⧸ N) = x := fun x => by
    let φ : ivP h := ⟨fun y => if (y : Y.Q ⧸ N) = x then 1 else 0, (continuous_of_discreteTopology (f := fun y : Y.Q ⧸ N => if y = x then (1 : ℂ_[p]) else 0)).comp QuotientGroup.continuous_mk, N, 1, c, fun l e o => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
      funext y
      simp [SurfaceGroupOuterActions.IteratedDifference₂, (QuotientGroup.eq_one_iff a).2 (o a (by simp))]⟩
    have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p1).mul (tendsto_pi_nhds.1 (tendsto_logarithmOperator m φ) x)
    rw [zero_mul] at this
    refine (this.eventually_ne (neg_ne_zero.2 one_ne_zero).symm).mono fun n q => by_contra fun o => q ?_
    simp only [φ, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, if_neg o, if_true, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℂ_[p]) ≠ 0)), zero_sub]
  refine (eventually_all.2 fun q : Y.Q ⧸ N => this q.out).mono fun n q y => QuotientGroup.eq.1 ?_
  rw [← QuotientGroup.out_eq' (y : Y.Q ⧸ N), ← q, QuotientGroup.eq, ← map_inv, ← map_mul]
  exact c.2 _ (h.1 (pow_mem m _)) _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)
theorem logarithmLieAlgebra_pair_mem_of_isClosed (c : IsOpenCharacteristicSubgroup N) {M : Submodule ℂ_[p] ((Y.Q → ℂ_[p]) × (Y.Q → ℂ_[p]))} (cl : IsClosed {x | x ∈ M}) {φ φ' : ivP h} (s : ∀ k ∈ CongruenceAutSubgroup N, (φ.1 ∘ k, φ'.1 ∘ k) ∈ M) (A : logarithmLieAlgebra h) : ((A.1 φ).1, (A.1 φ').1) ∈ M := by
  obtain ⟨B, u, v⟩ := A.2 {φ, φ'}
  rw [v φ (by simp), v φ' (by simp)]
  refine (Submodule.span_le (p := M.comap (((ivP h).subtype ∘ₗ LinearMap.applyₗ φ).prod ((ivP h).subtype ∘ₗ LinearMap.applyₗ φ')))).2 ?_ u
  rintro _ ⟨k, m, rfl⟩
  exact cl.mem_of_tendsto ((tendsto_logarithmOperator m φ).prodMk_nhds (tendsto_logarithmOperator m φ')) ((eventually_pow_prime_pow_mem_congruence_kernel (h := h) c m).mono fun n o => M.smul_mem _ (sub_mem (s _ o) (s 1 (one_mem _))))
theorem logarithmLieAlgebra_apply_mem_of_isClosed (c : IsOpenCharacteristicSubgroup N) {M : Submodule ℂ_[p] (Y.Q → ℂ_[p])} (cl : IsClosed {x | x ∈ M}) {φ : ivP h} (s : ∀ k ∈ CongruenceAutSubgroup N, φ.1 ∘ k ∈ M) (A : logarithmLieAlgebra h) : (A.1 φ).1 ∈ M :=
  logarithmLieAlgebra_pair_mem_of_isClosed c (M := M.comap (LinearMap.fst _ _ _)) (cl.preimage continuous_fst) (φ' := φ) s A
theorem apply_mem_iff_of_mem_Ko (l : N ≤ U) (m : k ∈ CongruenceAutSubgroup N) (y) : k y ∈ U ↔ y ∈ U := by
  rw [← inv_mem_iff, ← mul_mem_cancel_left (inv_mem (l (m y))), mul_inv_rev, inv_inv, mul_inv_cancel_right, inv_mem_iff]
theorem logarithmLieAlgebra_eqOn_of_eqOn_open (o : IsOpen (U : Set Y.Q)) {φ φ' : ivP h} (e : ∀ y ∈ U, φ.1 y = φ'.1 y) (A : logarithmLieAlgebra h) : ∀ y ∈ U, (A.1 φ).1 y = (A.1 φ').1 y := fun y m => by
  obtain ⟨N, l, c⟩ := exists_characteristicOpen_le o
  exact logarithmLieAlgebra_pair_mem_of_isClosed c (φ := φ) (φ' := φ') (M := LinearMap.eqLocus (LinearMap.proj (φ := fun _ => ℂ_[p]) y ∘ₗ LinearMap.fst _ _ _) (LinearMap.proj (φ := fun _ => ℂ_[p]) y ∘ₗ LinearMap.snd _ _ _)) (isClosed_eq ((continuous_apply y).comp continuous_fst) ((continuous_apply y).comp continuous_snd))
    (fun k j => e _ ((apply_mem_iff_of_mem_Ko l j y).2 m)) A
def zeroExtendedCocycles₂ (ψ : U →* ℂ_[p]) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {φ | (∀ x ∉ U, φ x = 0) ∧ ∀ u v : U, φ (u * v) = φ u + ψ u * φ v}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' a b := ⟨fun x o => by simp [a.1 x o, b.1 x o], fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  smul_mem' c _ a := ⟨fun x o => by simp [a.1 x o], fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩
variable {ψ ψ' : U →* ℂ_[p]}
theorem comp_mem_zeroExtendedCocycles (s : ∀ y, k y ∈ U ↔ y ∈ U) (e : ∀ y z : U, z = k y → ψ' z = ψ y) {φ} (m : φ ∈ zeroExtendedCocycles₂ ψ') : φ ∘ k ∈ zeroExtendedCocycles₂ ψ :=
  ⟨fun x o => m.1 _ (mt (s x).1 o), fun u v => by rw [← e u ⟨_, (s u).2 u.2⟩ rfl]; exact (congrArg φ (map_mul k _ _)).trans (m.2 ⟨_, (s u).2 u.2⟩ ⟨_, (s v).2 v.2⟩)⟩
theorem homomorphism_iff_mem_zeroExtendedCocycles_one {l : Y.Q → ℂ_[p]} : IsZeroExtendedHom U l ↔ Continuous l ∧ l ∈ zeroExtendedCocycles₂ (1 : U →* ℂ_[p]) := and_congr_right' (and_congr_right' (by simp))
variable (o : IsOpen (U : Set Y.Q)) (c : ψ ∈ FiniteOrderCharacters₂ p U)
include o c
theorem exists_Cr_preserving_zeroExtendedCocycles : ∃ N, IsOpenCharacteristicSubgroup N ∧ (∀ y ∈ N, ∃ m : y ∈ U, ψ ⟨y, m⟩ = 1) ∧ ∀ k ∈ CongruenceAutSubgroup N, ∀ φ ∈ zeroExtendedCocycles₂ ψ, φ ∘ k ∈ zeroExtendedCocycles₂ ψ := by
  obtain ⟨N, l, r⟩ := exists_characteristicOpen_le (U := ψ.ker.map U.subtype) (o.isOpenMap_subtype_val _ (IsLocallyConstant.isOpen_fiber c 1))
  refine ⟨N, r, fun y m => let ⟨z, a, b⟩ := l m; b ▸ ⟨z.2, a⟩, fun k m φ => comp_mem_zeroExtendedCocycles (apply_mem_iff_of_mem_Ko (l.trans (Subgroup.map_subtype_le _)) m) fun y z e => ?_⟩
  obtain ⟨w, a, b⟩ := l (m y)
  rw [show y = z * w from Subtype.ext (by rw [Subgroup.coe_mul, e, show w.1 = _ from b, mul_inv_cancel_left]), map_mul, show ψ w = 1 from a, mul_one]
theorem Pq_of_mem_zeroExtendedCocycles {φ} (t : Continuous φ) (m : φ ∈ zeroExtendedCocycles₂ ψ) : IsPolynomialAlongLayer φ := by
  obtain ⟨N, r, s, -⟩ := exists_Cr_preserving_zeroExtendedCocycles o c
  refine ⟨t, N, 2, r, fun l e w => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 e
  obtain ⟨i, -⟩ := s a (w a (by simp))
  obtain ⟨j, j'⟩ := s b (w b (by simp))
  funext y
  show φ (b * (a * y)) - φ (a * y) - (φ (b * y) - φ y) = 0
  by_cases u : y ∈ U
  · linear_combination m.2 ⟨b, j⟩ ⟨_, mul_mem i u⟩ - m.2 ⟨b, j⟩ ⟨y, u⟩ + (φ (a * y) - φ y) * j'
  · simp [m.1, u, mul_mem_cancel_left i, mul_mem_cancel_left j]
variable (h) in
def cocycleLieSubmodule : LieSubmodule ℂ_[p] (logarithmLieAlgebra h) (ivP h) :=
  { (zeroExtendedCocycles₂ ψ).comap (ivP h).subtype with
    lie_mem := fun {A φ} m => let ⟨_, r, _, s⟩ := exists_Cr_preserving_zeroExtendedCocycles o c; logarithmLieAlgebra_apply_mem_of_isClosed r (M := zeroExtendedCocycles₂ ψ) (by
      show IsClosed {φ : Y.Q → ℂ_[p] | _ ∧ _}
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (continuous_apply x) continuous_const).inter (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop))) (fun k j => s k j _ m) A }
theorem exists_cocycleLieSubmodule_equiv_cocycles : ∃ r : cocycleLieSubmodule h o c ≃ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ, ∀ φ y, (r φ).1 y = φ.1.1 y := by
  refine ⟨LinearEquiv.ofBijective ⟨⟨fun φ => ⟨fun y => φ.1.1 y, mem_continuousTwistedCocycles_iff₂.2 ⟨φ.1.2.1.comp continuous_subtype_val, φ.2.2⟩⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ⟨fun a b e => Subtype.ext (Subtype.ext (funext fun y => ?_)), fun f => ?_⟩, fun _ _ => rfl⟩
  · by_cases u : y ∈ U
    exacts [congrFun (congrArg Subtype.val e) ⟨y, u⟩, (a.2.1 y u).trans (b.2.1 y u).symm]
  have m : (fun y => if h : y ∈ U then f.1 ⟨y, h⟩ else 0) ∈ zeroExtendedCocycles₂ ψ := ⟨fun x h => dif_neg h, fun x y => by simp only [dif_pos x.2, dif_pos y.2, dif_pos (mul_mem x.2 y.2)]; exact (mem_continuousTwistedCocycles_iff₂.1 f.2).2 x y⟩
  refine ⟨⟨⟨_, Pq_of_mem_zeroExtendedCocycles o c (continuous_iff_continuousAt.2 fun y => ?_) m⟩, m⟩, Subtype.ext (funext fun y => dif_pos y.2)⟩
  by_cases h : y ∈ U
  · exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ((mem_continuousTwistedCocycles_iff₂.1 f.2).1.congr fun z => by simp)) (o.mem_nhds h)
  · exact ContinuousOn.continuousAt (continuousOn_const.congr fun z hz => dif_neg hz) ((U.isClosed_of_isOpen o).isOpen_compl.mem_nhds h)
instance cocycleLieSubmoduleFiniteDimensional : FiniteDimensional ℂ_[p] (cocycleLieSubmodule h o c) := by
  obtain ⟨n, x, χ, u⟩ := PowerSeriesLayers.CharacteristicOpenLayers.layer_property_of_as universalStatement_holds _ le_rfl PowerSeriesLayers.CharacteristicOpenLayers.inner_le_homologyTrivialAutomorphisms_top U o
  obtain ⟨r, -⟩ := exists_cocycleLieSubmodule_equiv_cocycles (h := h) o c
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  refine .of_injective (LinearMap.funLeft _ _ x ∘ₗ (ContinuousTwistedCocycles ψ).subtype ∘ₗ r.toLinearMap) ((injective_iff_map_eq_zero _).2 fun φ e => r.map_eq_zero_iff.1 (Subtype.ext (funext fun y => ?_)))
  obtain ⟨a, b⟩ := mem_continuousTwistedCocycles_iff₂.1 (r φ).2
  have z : (r φ).1 1 = 0 := by simpa using b 1 1
  exact SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ (PowerSeriesLayers.CharacteristicOpenLayers.pro Y) o) u.2.1 ⟨⟨⟨{y | (r φ).1 y = 0}, fun {s t} (i : _ = _) (j : _ = _) => (b s t).trans (by rw [i, j, mul_zero, add_zero])⟩, z⟩, fun {s} (i : _ = _) => by simpa [z, i] using (b s⁻¹ s).symm⟩
    (isClosed_eq a continuous_const) (by rintro (i | i) <;> exact congrFun e _) y
omit o c in
theorem ix_eq_trace_comp_self {e f : MulAut Y.Q →₀ ℂ_[p]} {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (r : V ≃ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ) (ι : V → Y.Q → ℂ_[p]) (s : ∀ φ (y : U), (r φ).1 y = ι φ y) (z : ∀ φ, ∀ y ∉ U, ι φ y = 0)
    (X : End ℂ_[p] V) (a : ∀ φ, ι (X φ) = br (lw e) (lw f) (ι φ)) : ix e f ψ = LinearMap.trace _ _ (X ∘ₗ X) := by
  have x : ∀ φ, Function.extend (Subtype.val : U → Y.Q) (r φ).1 0 = ι φ := fun φ => funext fun y => by
    by_cases u : y ∈ U
    · exact (Subtype.val_injective.extend_apply _ _ (⟨y, u⟩ : U)).trans (s _ _)
    · exact (Function.extend_apply' _ _ _ fun ⟨w, q⟩ => u (q ▸ w.2)).trans (z φ y u).symm
  have t : ∀ (d : ContinuousTwistedCocycles ψ) (y : U), (r.conj X d).1 y = br (lw e) (lw f) (Function.extend (↑) d.1 0) y.1 := fun d y => by
    rw [LinearEquiv.conj_apply_apply, s, a, ← x, r.apply_symm_apply]
  have u := Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = br (lw e) (lw f) (Function.extend (↑) c.1 0) y.1) ⟨_, t⟩
  rw [ix, LinearMap.ext fun d => Subtype.ext (funext fun y => (u d y).trans (t d y).symm), sq, End.mul_eq_comp, ← LinearEquiv.conj_comp, LinearMap.trace_conj']
theorem ix_eq_traceForm_cocycleLieSubmodule {e f : MulAut Y.Q →₀ ℂ_[p]} {A : logarithmLieAlgebra h} (a : ∀ φ, (A.1 φ).1 = br (lw e) (lw f) φ.1) : ix e f ψ = LieModule.traceForm ℂ_[p] (logarithmLieAlgebra h) (cocycleLieSubmodule h o c) A A :=
  (exists_cocycleLieSubmodule_equiv_cocycles (h := h) o c).elim fun r s => (ix_eq_trace_comp_self r (·.1.1) s (fun φ => φ.2.1) (LieModule.toEnd ℂ_[p] (logarithmLieAlgebra h) (cocycleLieSubmodule h o c) A) fun φ => a φ.1).trans (LieModule.traceForm_apply_apply _ _ _ A A).symm
end ProPGrothendieck.VirtuallySolubleAction
