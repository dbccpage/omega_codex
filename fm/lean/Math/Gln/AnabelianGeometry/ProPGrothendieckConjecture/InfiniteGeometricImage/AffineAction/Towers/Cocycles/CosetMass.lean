import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TowerStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.SO.A.B
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
def hhM (N A : Subgroup G) (f : G → ℤ_[p]) (x : G) : ℤ_[p] := ∑ᶠ q : G ⧸ N, if x⁻¹ * q.out ∈ A then f q.out else 0
theorem apply_quotient_out_of_right_invariant {R : Type} {N : Subgroup G} {F : G → R} (inv : ∀ x, ∀ v ∈ N, F (x * v) = F x) (a : G) : F ((a : G ⧸ N).out) = F a := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul N a
  rw [e]
  exact inv _ _ h.2
theorem finsum_coset_mul_left_of_invariant {N : Subgroup G} {F : G → ℤ_[p]} (inv : ∀ x, ∀ v ∈ N, F (x * v) = F x) (y : G) : ∑ᶠ q : G ⧸ N, F (y * q.out) = ∑ᶠ q : G ⧸ N, F q.out := by
  refine Eq.trans (finsum_congr fun q => ?_) (finsum_comp_equiv (MulAction.toPerm y : Equiv.Perm (G ⧸ N)) (f := fun q => F q.out))
  have e : (MulAction.toPerm y : Equiv.Perm (G ⧸ N)) q = ((y * q.out : G) : G ⧸ N) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [e, apply_quotient_out_of_right_invariant inv]
theorem cosetMass_mul_mem (N : Subgroup G) {A : Subgroup G} (f : G → ℤ_[p]) (x : G) {a : G} (h : a ∈ A) : hhM N A f (x * a) = hhM N A f x :=
  finsum_congr fun q => by rw [mul_inv_rev, mul_assoc, A.mul_mem_cancel_left (A.inv_mem h)]
theorem cosetMass_translate {N A : Subgroup G} (le : N ≤ A) {f : G → ℤ_[p]} (inv : ∀ x, ∀ v ∈ N, f (x * v) = f x) (x y : G) : hhM N A (fun u => f (y⁻¹ * u)) x = hhM N A f (y⁻¹ * x) := by
  have := finsum_coset_mul_left_of_invariant (N := N) (F := fun u => if x⁻¹ * u ∈ A then f (y⁻¹ * u) else 0) (fun u v h => by
    simp only [← mul_assoc, A.mul_mem_cancel_right (le h)]
    rw [mul_assoc y⁻¹, ← mul_assoc, inv _ _ h]) y
  rw [hhM, ← this]
  exact finsum_congr fun q => by simp only [mul_inv_rev, inv_inv, inv_mul_cancel_left, mul_assoc]
theorem cosetMass_add (N A : Subgroup G) [Finite (G ⧸ N)] (f g : G → ℤ_[p]) (x : G) : hhM N A (fun u => f u + g u) x = hhM N A f x + hhM N A g x := by
  rw [hhM, hhM, hhM, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun q => by split_ifs <;> simp
theorem cosetMass_self {N : Subgroup G} {f : G → ℤ_[p]} (inv : ∀ x, ∀ v ∈ N, f (x * v) = f x) (y : G) : hhM N N f y = f y := by
  rw [hhM, finsum_eq_single _ (y : G ⧸ N) fun q ne => if_neg fun h => ne ?_, if_pos (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), apply_quotient_out_of_right_invariant inv]
  rw [← QuotientGroup.out_eq' q]
  exact (QuotientGroup.eq.2 h).symm
theorem finsum_coset_partition (N : Subgroup G) [Finite (G ⧸ N)] {ι : Type} [Finite ι] (Pk : ι → G → Prop) (P : G → Prop) (f : G → ℤ_[p]) (h : ∀ u, (P u → ∃! k, Pk k u) ∧ (¬ P u → ∀ k, ¬ Pk k u)) :
    ∑ᶠ k, ∑ᶠ q : G ⧸ N, (if Pk k q.out then f q.out else 0) = ∑ᶠ q : G ⧸ N, if P q.out then f q.out else 0 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (G ⧸ N)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hP : P q.out
  · obtain ⟨k0, h0, hu⟩ := (h _).1 hP
    rw [Finset.sum_eq_single k0 (fun k _ ne => if_neg fun hk => ne (hu k hk)) (by simp), if_pos h0, if_pos hP]
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun k _ => if_neg ((h _).2 hP k)
theorem existsUnique_coset_out_inv_mul_mem {A B : Subgroup G} (le : B ≤ A) (a : G) : (a ∈ A → ∃! v : A ⧸ B.subgroupOf A, (v.out : G)⁻¹ * a ∈ B) ∧ (a ∉ A → ∀ v : A ⧸ B.subgroupOf A, (v.out : G)⁻¹ * a ∉ B) := by
  refine ⟨fun h => ⟨((⟨a, h⟩ : A) : A ⧸ B.subgroupOf A), ?_, fun v hv => ?_⟩, fun h v hv => h ?_⟩
  · have := QuotientGroup.eq (s := B.subgroupOf A).1 (QuotientGroup.out_eq' ((⟨a, h⟩ : A) : A ⧸ B.subgroupOf A))
    exact this
  · rw [← QuotientGroup.out_eq' v]
    exact QuotientGroup.eq (s := B.subgroupOf A).2 hv
  · have := A.mul_mem v.out.2 (le hv)
    rwa [mul_inv_cancel_left] at this
theorem cosetMass_eq_finsum_cosetMass (N : Subgroup G) [Finite (G ⧸ N)] {A B : Subgroup G} (le : B ≤ A) [Finite (A ⧸ B.subgroupOf A)] (f : G → ℤ_[p]) (x : G) : hhM N A f x = ∑ᶠ v : A ⧸ B.subgroupOf A, hhM N B f (x * v.out) := by
  refine (finsum_coset_partition N (fun (v : A ⧸ B.subgroupOf A) u => (x * v.out)⁻¹ * u ∈ B) (fun u => x⁻¹ * u ∈ A) f fun u => ?_).symm
  simp only [mul_inv_rev, mul_assoc]
  exact existsUnique_coset_out_inv_mul_mem le _
theorem finsum_coset_eq_cosetMass {N A : Subgroup G} [Finite (G ⧸ N)] (le : N ≤ A) [Finite (A ⧸ N.subgroupOf A)] {f : G → ℤ_[p]} (inv : ∀ x, ∀ v ∈ N, f (x * v) = f x) (x : G) : ∑ᶠ v : A ⧸ N.subgroupOf A, f (x * v.out) = hhM N A f x := by
  rw [cosetMass_eq_finsum_cosetMass N le]
  exact finsum_congr fun v => (cosetMass_self inv _).symm
theorem continuous_cosetMass (N A : Subgroup G) [Finite (G ⧸ N)] {T : Type} [TopologicalSpace T] {f : T → G → ℤ_[p]} (h : ∀ u, Continuous (f · u)) (x : G) : Continuous fun w => hhM N A (f w) x := by
  have := Fintype.ofFinite (G ⧸ N)
  simp only [hhM, finsum_eq_sum_of_fintype]
  exact continuous_finsetSum _ fun q _ => by split_ifs; exacts [h _, continuous_const]
omit [Group G] in
theorem continuous_finsum_eval {ι : Type} [Finite ι] (j : ℕ) (r : ι → G) : Continuous fun μ : ℕ → G → ℤ_[p] => ∑ᶠ v, μ j (r v) := by
  have := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  exact continuous_finsetSum _ fun v _ => (continuous_apply (r v)).comp (continuous_apply j)
variable {V : ℕ → Subgroup G} {z : G → ℕ → G → ℤ_[p]} (hm : ∀ y, IsChainMeasure₂ V (z y)) (hz : ∀ y y' i x, z (y * y') i x = z y i x + z y' i (y⁻¹ * x))
include hm hz
theorem cosetMass_cocycle_mul {j : ℕ} [Finite (G ⧸ V j)] {A : Subgroup G} (le : V j ≤ A) (y y' x : G) : hhM (V j) A (z (y * y') j) x = hhM (V j) A (z y j) x + hhM (V j) A (z y' j) (y⁻¹ * x) := by
  rw [← cosetMass_translate le (fun u v h => (hm y' j u).1 v h), ← cosetMass_add]
  exact congrArg (fun f => hhM (V j) A f x) (funext fun u => hz _ _ _ _)
theorem cosetMass_conj_one {j : ℕ} [Finite (G ⧸ V j)] {A : Subgroup G} (le : V j ≤ A) (r g : G) (h : r⁻¹ * g⁻¹ * r ∈ A) : hhM (V j) A (z (r⁻¹ * g * r) j) 1 = hhM (V j) A (z g j) r := by
  have z1 : hhM (V j) A (z 1 j) 1 = 0 := by
    have := cosetMass_cocycle_mul hm hz le 1 1 1
    simpa using this
  have a := cosetMass_cocycle_mul hm hz le r⁻¹ (g * r) 1
  have b := cosetMass_cocycle_mul hm hz le g r r
  have d := cosetMass_cocycle_mul hm hz le r⁻¹ r 1
  have e : hhM (V j) A (z r j) (g⁻¹ * r) = hhM (V j) A (z r j) r := by
    have := cosetMass_mul_mem (V j) (z r j) r h
    rwa [show r * (r⁻¹ * g⁻¹ * r) = g⁻¹ * r by group] at this
  rw [inv_inv, mul_one] at a d
  rw [inv_mul_cancel, z1] at d
  rw [mul_assoc, a, b, e]
  linear_combination -d
theorem exists_coboundary_of_floor_classes_vanish [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (c : IsOpenNormalChain p V) (k : ∀ i, ∀ v ∈ V i, z v i 1 = 0) : ∃ μ, IsChainMeasure₂ V μ ∧ ∀ y i x, z y i x = μ i (y⁻¹ * x) - μ i x := by
  obtain ⟨-, -, an, no, -⟩ := c
  have fq : ∀ n, Finite (G ⧸ V n) := fun n => Subgroup.quotient_finite_of_isOpen _ (no n).2
  have fi : ∀ n, (V n).FiniteIndex := fun n => Subgroup.finiteIndex_of_finite_quotient
  have n1 : ∀ n u, ∀ v ∈ V n, -z (u * v) n (u * v) = -z u n u := fun n u v h => by
    have t := (hm v n 1).1 v h
    rw [one_mul, k n v h] at t
    rw [hz, inv_mul_cancel_left, (hm u n u).1 v h, t, add_zero]
  have n2 : ∀ n y u, z y n u + -z u n u = -z (y⁻¹ * u) n (y⁻¹ * u) := fun n y u => by
    have := hz y (y⁻¹ * u) n u
    rw [mul_inv_cancel_left] at this
    rw [this]
    ring
  let A : ℕ → Set (ℕ → G → ℤ_[p]) := fun n => {μ | ∀ i ≤ n, (∀ x, ∀ v ∈ V i, μ i (x * v) = μ i x) ∧ (∀ y x, z y i x = μ i (y⁻¹ * x) - μ i x) ∧
    ∀ j, i ≤ j → j ≤ n → ∀ x, μ i x = ∑ᶠ v : V i ⧸ (V j).subgroupOf (V i), μ j (x * v.out)}
  have mem : ∀ n, (fun i x => hhM (V n) (V i) (fun u => -z u n u) x) ∈ A n := fun n i hi => by
    refine ⟨fun x v h => cosetMass_mul_mem _ _ _ h, fun y x => ?_, fun j ij _ x => cosetMass_eq_finsum_cosetMass (V n) (an.antitone ij) _ _⟩
    show z y i x = hhM (V n) (V i) (fun u => -z u n u) (y⁻¹ * x) - hhM (V n) (V i) (fun u => -z u n u) x
    rw [(hm y i x).2 n hi, finsum_coset_eq_cosetMass (an.antitone hi) (fun u v h => (hm y n u).1 v h), ← cosetMass_translate (an.antitone hi) (n1 n), eq_sub_iff_add_eq, ← cosetMass_add]
    exact congrArg (fun f => hhM (V n) (V i) f x) (funext fun u => n2 n y u)
  have cl : ∀ n, IsClosed (A n) := fun n => by
    simp only [A, Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun x => isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq ((continuous_apply _).comp (continuous_apply i)) ((continuous_apply _).comp (continuous_apply i))
    · exact isClosed_iInter fun y => isClosed_iInter fun x => isClosed_eq continuous_const (by fun_prop)
    · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_eq ((continuous_apply _).comp (continuous_apply i)) (continuous_finsum_eval j _)
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n μ h i hi => ⟨(h i (by omega)).1, (h i (by omega)).2.1, fun j ij jn => (h i (by omega)).2.2 j ij (by omega)⟩) (fun n => ⟨_, mem n⟩) (cl 0).isCompact cl
  rw [Set.mem_iInter] at hμ
  exact ⟨μ, fun i x => ⟨(hμ i i le_rfl).1 x, fun j ij => (hμ j i ij).2.2 j ij le_rfl x⟩, fun y i x => (hμ i i le_rfl).2.1 y x⟩
end
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection t0_op t0_le frattiniTowerStep_succ_le) in
theorem mainStatement_of_hypotheses : RelativeTowerConditionsStatement := by
  intro p _ Y X O _ dp nn z hm hc hz hH
  obtain ⟨oO, ch, -⟩ := dp
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := SO.V.profinite_of_isClosed₃ (O.isClosed_of_isOpen oO)
  refine exists_coboundary_of_floor_classes_vanish hm hz ch fun i v hv => ?_
  have no := ch.2.2.2.1
  have an := ch.2.2.1
  have oU := t0_op (X := X) oO i
  have lU := t0_le (X := X) (V := O) i
  obtain ⟨l, hl, el⟩ := IR.exists_extension_of_additive_on_open oU (fun y : FrattiniTowerStep X O i => z ⟨y.1, lU y.2⟩ i 1) ((hc i 1).comp (continuous_subtype_val.subtype_mk _)) fun a b => by
    have := hz ⟨a.1, lU a.2⟩ ⟨b.1, lU b.2⟩ i 1
    rw [mul_one, ← one_mul (⟨a.1, lU a.2⟩ : O)⁻¹, (hm _ i 1).1 _ (inv_mem (show (⟨a.1, lU a.2⟩ : O) ∈ RelativeTowerStep X O i from a.2))] at this
    exact this
  have nm : C.IsUniversalNormForm (FrattiniTowerIntersection X O) (FrattiniTowerStep X O i) l := by
    intro O' lO' oO' lH
    have dir : Antitone fun j => (FrattiniTowerStep X O j : Set Y.Q) := antitone_nat_of_succ_le fun j => SetLike.coe_subset_coe.2 (frattiniTowerStep_succ_le j)
    obtain ⟨j0, hj0⟩ : ∃ j, (FrattiniTowerStep X O j : Set Y.Q) ⊆ O' := CompatibilityTheory.exists_subset_nhds_of_isCompact' (V := fun j => (FrattiniTowerStep X O j : Set Y.Q))
      dir.directed_ge (fun j => ((FrattiniTowerStep X O j).isClosed_of_isOpen (t0_op oO j)).isCompact)
      (fun j => (FrattiniTowerStep X O j).isClosed_of_isOpen (t0_op oO j)) fun x hx => oO'.mem_nhds (lH (Subgroup.mem_iInf.2 (Set.mem_iInter.1 hx)))
    obtain ⟨j, ij, le⟩ : ∃ j, i ≤ j ∧ RelativeTowerStep X O j ≤ O'.subgroupOf O := ⟨max i j0, le_max_left _ _, fun u h => hj0 (an.antitone (le_max_right i j0) h)⟩
    have : Finite (O ⧸ RelativeTowerStep X O j) := Subgroup.quotient_finite_of_isOpen _ (no j).2
    have : (RelativeTowerStep X O j).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have := SO.V.finiteIndex_of_isOpen_subgroup oO'
    obtain ⟨l', hl', el'⟩ := IR.exists_extension_of_additive_on_open oO' (fun w : O' => hhM (RelativeTowerStep X O j) (O'.subgroupOf O) (z ⟨w.1, lU (lO' w.2)⟩ j) 1)
      ((continuous_cosetMass _ _ (fun u => hc j u) 1).comp (continuous_subtype_val.subtype_mk _)) fun a b => by
        have := cosetMass_cocycle_mul hm hz le ⟨a.1, lU (lO' a.2)⟩ ⟨b.1, lU (lO' b.2)⟩ 1
        rw [mul_one, ← one_mul (⟨a.1, lU (lO' a.2)⟩ : O)⁻¹, cosetMass_mul_mem _ _ _ (inv_mem (show (⟨a.1, lU (lO' a.2)⟩ : O) ∈ O'.subgroupOf O from a.2))] at this
        exact this
    refine ⟨l', ⟨hl, hl', fun g hg => ?_⟩, fun y hy => ?_⟩
    · have gO : g ∈ O' := by simpa using hg 1 (one_mem _)
      refine (el ⟨g, lO' gO⟩).trans ?_
      change z ⟨g, lU (lO' gO)⟩ i 1 = ∑ᶠ q : FrattiniTowerStep X O i ⧸ O'.subgroupOf (FrattiniTowerStep X O i), l' ((q.out : Y.Q)⁻¹ * g * q.out)
      rw [(hm _ i 1).2 j ij, finsum_coset_eq_cosetMass (an.antitone ij) (fun u v h => (hm _ j u).1 v h)]
      refine (finsum_coset_partition (RelativeTowerStep X O j) (fun (q : FrattiniTowerStep X O i ⧸ O'.subgroupOf (FrattiniTowerStep X O i)) u => (⟨q.out.1, lU q.out.2⟩ : O)⁻¹ * u ∈ O'.subgroupOf O) (fun u => (1 : O)⁻¹ * u ∈ RelativeTowerStep X O i) _ fun u => ?_).symm.trans (finsum_congr fun q => ?_)
      · simpa [Subgroup.mem_subgroupOf] using existsUnique_coset_out_inv_mul_mem lO' u.1
      · refine (cosetMass_conj_one hm hz le ⟨q.out.1, lU q.out.2⟩ ⟨g, lU (lO' gO)⟩ ?_).symm.trans (el' ⟨_, hg _ q.out.2⟩).symm
        have := O'.inv_mem (hg _ q.out.2)
        simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
    · rw [el' ⟨y, lH hy⟩, hH ⟨y, lU (lO' (lH hy))⟩ (Subgroup.mem_iInf.2 fun n => Subgroup.mem_iInf.1 hy n)]
      simp [hhM]
  have e := el ⟨v.1, hv⟩
  rw [nn _ lU oU (iInf_le _ i) l nm] at e
  exact e.symm
end ProPGrothendieck.SO.A.B
