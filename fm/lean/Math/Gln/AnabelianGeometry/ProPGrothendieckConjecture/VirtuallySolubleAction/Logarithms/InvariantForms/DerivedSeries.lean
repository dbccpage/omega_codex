import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.TraceForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.Conjugation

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
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {h : hasLogarithms G} {k : MulAut Y.Q} {N U : Subgroup Y.Q} {ψ ψ' : U →* ℂ_[p]}
theorem one_mem_finiteOrderCharacters₃ : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
theorem Pq_comp_continuous (c : Continuous k) {φ : Y.Q → ℂ_[p]} (m : IsPolynomialAlongLayer φ) : IsPolynomialAlongLayer (φ ∘ k) := by
  obtain ⟨a, N, n, r, s⟩ := m
  have e : ∀ l, SurfaceGroupOuterActions.IteratedDifference₂ l (φ ∘ k) = SurfaceGroupOuterActions.IteratedDifference₂ (l.map k) φ ∘ k := fun l => by
    induction l with
    | nil => rfl
    | cons x l i => funext y; simp [SurfaceGroupOuterActions.IteratedDifference₂, i]
  exact ⟨a.comp c, N, n, r, fun l u w => by rw [e, s _ (by simpa using u) (List.forall_mem_map.2 fun y j => r.2 k c y (w y j))]; rfl⟩
variable (h) in
def actionOnFunctions : ContinuousMulAut Y →* End ℂ_[p] (ivP h) := ⟨⟨fun k => ⟨⟨fun φ => ⟨φ.1 ∘ k⁻¹.1, Pq_comp_continuous k⁻¹.2 φ.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl⟩
theorem conj_mem_logarithmLieAlgebra (k : ContinuousMulAut Y) (n : ∀ g ∈ G, k.1 * g * k.1⁻¹ ∈ G) (A : logarithmLieAlgebra h) : actionOnFunctions h k * A.1 * actionOnFunctions h k⁻¹ ∈ logarithmLieAlgebra h := fun S => by
  obtain ⟨B, u, v⟩ := A.2 (S.image (actionOnFunctions h k⁻¹))
  refine ⟨actionOnFunctions h k * B * actionOnFunctions h k⁻¹, (Submodule.span_le (p := (logarithmOperatorSpan h G).comap (LinearMap.mulRight _ (actionOnFunctions h k⁻¹) ∘ₗ LinearMap.mulLeft _ (actionOnFunctions h k)))).2 ?_ u, fun φ m => congrArg (actionOnFunctions h k) (v _ (Finset.mem_image_of_mem _ m))⟩
  rintro _ ⟨g, m, rfl⟩
  refine Submodule.subset_span ⟨_, n g m, LinearMap.ext fun φ => Subtype.ext (funext fun y => ?_)⟩
  show _ = (ivΛ h g _).1 _
  rw [logarithmOperator_val_eq_lg m, logarithmOperator_val_eq_lg (n g m)]
  simp [lg, conj_pow, actionOnFunctions]
theorem comp_eq_of_mem_homologyTrivialStabilizer (m : k ∈ HomologyTrivialStabilizer p G U) : (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ k = l := by
  obtain ⟨-, m⟩ := m
  induction m using Subgroup.closure_induction with
  | mem _ m => exact m
  | one => exact ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
  | mul a b _ _ u v => exact ⟨fun y => (u.1 _).trans (v.1 y), fun l o => (congrArg (· ∘ b) (u.2 l o)).trans (v.2 l o)⟩
  | inv a _ u => exact ⟨fun y => (u.1 _).symm.trans (by simp), fun l o => funext fun y => (congrFun (u.2 l o) (a⁻¹ y)).symm.trans (by simp)⟩
theorem logCombination_eq_zero_of_homologyTrivialStabilizer {a : MulAut Y.Q →₀ ℂ_[p]} (m : ∀ k ∈ a.support, k ∈ HomologyTrivialStabilizer p G U) {l : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom U l) : lw a l = 0 := Finset.sum_eq_zero fun k j => funext fun y => by
  have : ∀ n : ℕ, l ((k ^ n) y) = l y := fun n => congrFun ((comp_eq_of_mem_homologyTrivialStabilizer (pow_mem (m k j) n)).2 l o) y
  simp [lg, this, tendsto_const_nhds.limUnder_eq]
variable (o : IsOpen (U : Set Y.Q)) (c : ψ ∈ FiniteOrderCharacters₂ p U) {A B : logarithmLieAlgebra h}
theorem mem_ker_cocycleLieSubmodule_iff : A ∈ LieModule.ker ℂ_[p] (logarithmLieAlgebra h) (cocycleLieSubmodule h o c) ↔ ∀ φ : ivP h, φ.1 ∈ zeroExtendedCocycles₂ ψ → (A.1 φ).1 = 0 :=
  (LieModule.mem_ker _ _ _ _).trans ⟨fun a φ m => congrArg (·.1.1) (a ⟨φ, m⟩), fun a φ => Subtype.ext (Subtype.ext (a φ φ.2))⟩
variable (h) in
abbrev homomorphismAnnihilatorIdeal : LieIdeal ℂ_[p] (logarithmLieAlgebra h) := LieModule.ker ℂ_[p] (logarithmLieAlgebra h) (cocycleLieSubmodule h o one_mem_finiteOrderCharacters₃)
theorem cocycleLieSubmodule_fg : (cocycleLieSubmodule h o c).toSubmodule.FG := Module.Finite.iff_fg.1 (cocycleLieSubmoduleFiniteDimensional o c)
theorem mem_ivC_of_mem_annihilatorIdeal (m : A ∈ homomorphismAnnihilatorIdeal h o) : A.1 ∈ ivC (logarithmOperatorSpan h (HomologyTrivialStabilizer p G U)) := fun S => by
  obtain ⟨B, u, v⟩ := exists_mem_eq_on_fg_of_mem_ivC A.2 ((cocycleLieSubmodule_fg o one_mem_finiteOrderCharacters₃).sup (Submodule.fg_span S.finite_toSet))
  rw [logarithmOperatorSpan, Set.image_eq_range] at u
  obtain ⟨θ, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 u
  replace v : ∀ φ ∈ (cocycleLieSubmodule h o one_mem_finiteOrderCharacters₃).toSubmodule ⊔ Submodule.span ℂ_[p] (S : Set (ivP h)), (A.1 φ).1 = θ.sum fun k a => a • lg k.1 φ := fun φ j => by
    simp only [v φ j, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg (θ k • ·) (logarithmOperator_val_eq_lg k.2 φ)
  obtain ⟨_, _, L, s, _, w, e, _, b⟩ := h.2 _ (polynomial_of_mem_image_val h S)
  refine (exists_logarithmOperatorSpan_of_mem_span (fun k φ => (e k φ).2.1) (b U θ o fun l j => have j' := (homomorphism_iff_mem_zeroExtendedCocycles_one.1 j).2
    (v ⟨l, Pq_of_mem_zeroExtendedCocycles o one_mem_finiteOrderCharacters₃ j.1 j'⟩ (Submodule.mem_sup_left j')).symm.trans ((mem_ker_cocycleLieSubmodule_iff o _).1 m _ j'))).imp fun B u => ⟨u.1, fun φ j => Subtype.ext (Eq.trans ?_ (u.2 φ (s _ (Finset.mem_image_of_mem _ j))))⟩
  simp only [v φ (Submodule.mem_sup_right (Submodule.subset_span j)), Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun k _ => congrArg (θ k • ·) (e k ⟨φ, _⟩).2.1.symm
theorem triple_iff_mem_homomorphismAnnihilatorIdeal {e f : MulAut Y.Q →₀ ℂ_[p]} (a : ∀ φ, (A.1 φ).1 = lw e φ.1) (b : ∀ φ, (B.1 φ).1 = lw f φ.1) : S3 (HomologyTrivialStabilizer p G U) e f ↔ ⁅⁅A, B⁆, A⁆ - 2 • A ∈ homomorphismAnnihilatorIdeal h o ∧ ⁅⁅A, B⁆, B⁆ + 2 • B ∈ homomorphismAnnihilatorIdeal h o := by
  have a' : ∀ φ, ((⁅⁅A, B⁆, A⁆ - 2 • A).1 φ).1 = br (br (lw e) (lw f)) (lw e) φ - 2 • lw e φ := fun φ => by rw [← lie_val_eq_br (lie_val_eq_br a b) a, ← a]; rfl
  have b' : ∀ φ, ((⁅⁅A, B⁆, B⁆ + 2 • B).1 φ).1 = br (br (lw e) (lw f)) (lw f) φ + 2 • lw f φ := fun φ => by rw [← lie_val_eq_br (lie_val_eq_br a b) b, ← b]; rfl
  refine ⟨fun s => ?_, fun s S m => ?_⟩
  · simp only [mem_ker_cocycleLieSubmodule_iff, a', b', ← forall_and]
    intro φ m
    obtain ⟨x, y, i, j⟩ := s {φ.1} fun _ q => Finset.mem_singleton.1 q ▸ φ.2
    have q := homomorphism_iff_mem_zeroExtendedCocycles_one.2 ⟨φ.2.1, m⟩
    rw [(j φ (by simp)).1, (j φ (by simp)).2, logCombination_eq_zero_of_homologyTrivialStabilizer (fun k w => i k (Finset.mem_union_left _ w)) q, logCombination_eq_zero_of_homologyTrivialStabilizer (fun k w => i k (Finset.mem_union_right _ w)) q]
    simp
  obtain ⟨_, u, v⟩ := mem_ivC_of_mem_annihilatorIdeal o s.1 (S.subtype _)
  obtain ⟨_, u', v'⟩ := mem_ivC_of_mem_annihilatorIdeal o s.2 (S.subtype _)
  obtain ⟨x, i, j⟩ := exists_logCombination_of_mem_logarithmOperatorSpan inf_le_left u
  obtain ⟨y, i', j'⟩ := exists_logCombination_of_mem_logarithmOperatorSpan inf_le_left u'
  refine ⟨x, y, fun k w => (Finset.mem_union.1 w).elim (i k) (i' k), fun φ w => ?_⟩
  rw [← j ⟨φ, m φ w⟩, ← j' ⟨φ, m φ w⟩, ← v _ (Finset.mem_subtype.2 w), ← v' _ (Finset.mem_subtype.2 w), a', b']
  simp
include o c in
theorem exists_zeroExtendedCocycle_eq {d} (m : d ∈ ContinuousTwistedCocycles ψ) : ∃ φ : ivP h, φ.1 ∈ zeroExtendedCocycles₂ ψ ∧ ∀ y : U, φ.1 y = d y :=
  (exists_cocycleLieSubmodule_equiv_cocycles (h := h) o c).elim fun r s => (r.surjective ⟨d, m⟩).elim fun φ e => ⟨φ.1, φ.2, fun y => (s φ y).symm.trans (congrArg (·.1 y) e)⟩
theorem derivedSeries_annihilatorIdeal_le_ker (t : IsUnipotentOnCocycles ⁅HomologyTrivialStabilizer p G U, HomologyTrivialStabilizer p G U⁆ ψ) : ∃ d, derivedSeriesOfIdeal ℂ_[p] _ d (homomorphismAnnihilatorIdeal h o) ≤ LieModule.ker ℂ_[p] (logarithmLieAlgebra h) (cocycleLieSubmodule h o c) := by
  obtain ⟨N, r, -, s⟩ := exists_Cr_preserving_zeroExtendedCocycles o c
  refine exists_derivedSeriesOfIdeal_le_ker (cocycleLieSubmodule h o c) (ivP h).subtype Subtype.val_injective ((actionOnFunctions h).comp (Subgroup.inclusion (show HomologyTrivialStabilizer p G U ⊓ CongruenceAutSubgroup N ≤ _ from fun k m => h.1 m.1.1))) (fun k φ => s _ (inv_mem k.2.2) _) (fun k m φ j => ?_) ?_ _
    fun A m => exists_mem_eq_on_fg_of_mem_ivC (mem_ivC_of_mem_annihilatorIdeal o m) (cocycleLieSubmodule_fg o c)
  · have m' := Subgroup.mem_map_of_mem (Subgroup.subtype _) (inv_mem m)
    rw [Subgroup.map_subtype_commutator] at m'
    have f := (comp_eq_of_mem_homologyTrivialStabilizer k⁻¹.2.1).1
    refine (t _ (Subgroup.commutator_mono inf_le_left inf_le_left m') (fun y => ⟨_, (f y).2 y.2⟩) (fun _ => rfl) (fun y => φ.1 y) (mem_continuousTwistedCocycles_iff₂.2 ⟨φ.2.1.comp continuous_subtype_val, j.2⟩)).imp fun n q => ?_
    replace j := j.1
    induction n generalizing φ with
    | zero => exact Subtype.ext (funext fun y => if u : y ∈ U then congrFun q ⟨y, u⟩ else j y u)
    | succ n i => exact i _ q fun y u => sub_eq_zero.2 ((j _ (mt (f y).1 u)).trans (j y u).symm)
  rintro _ ⟨k, m, rfl⟩
  exact ⟨_, fun n => actionOnFunctions h (⟨k ^ p ^ n, h.1 (pow_mem m.1 _)⟩ : ContinuousMulAut Y)⁻¹, (eventually_pow_prime_pow_mem_congruence_kernel (h := h) r m.1).mono fun n q => ⟨(⟨_, pow_mem m _, q⟩ : ↥(HomologyTrivialStabilizer p G U ⊓ CongruenceAutSubgroup N))⁻¹, rfl⟩, tendsto_logarithmOperator m.1⟩
variable (o' : IsOpen (N : Set Y.Q)) (l : N ≤ U)
include l
theorem homomorphismAnnihilatorIdeal_le : homomorphismAnnihilatorIdeal h o' ≤ homomorphismAnnihilatorIdeal h o := fun A m => (mem_ker_cocycleLieSubmodule_iff o _).2 fun φ j => funext fun y => by
  have q : IsZeroExtendedHom U (A.1 φ).1 := homomorphism_iff_mem_zeroExtendedCocycles_one.2 ⟨(A.1 φ).2.1, (cocycleLieSubmodule h o one_mem_finiteOrderCharacters₃).lie_mem (x := A) j⟩
  by_cases w : y ∈ U
  swap
  · exact q.2.1 y w
  obtain ⟨n, n0, s⟩ := power_mem_aux o' y
  obtain ⟨t, t1, t2⟩ := IR.exists_extension_of_continuous_additive₂ o' (f := fun y => φ.1 y) (φ.2.1.comp continuous_subtype_val) fun a b => (homomorphism_iff_mem_zeroExtendedCocycles_one.2 ⟨φ.2.1, j⟩).2.2 _ (l a.2) _ (l b.2)
  have t3 := (homomorphism_iff_mem_zeroExtendedCocycles_one.1 t1).2
  have := logarithmLieAlgebra_eqOn_of_eqOn_open o' (φ := φ) (φ' := ⟨t, Pq_of_mem_zeroExtendedCocycles o' one_mem_finiteOrderCharacters₃ t1.1 t3⟩) (fun y w => (t2 ⟨y, w⟩).symm) A _ s
  exact (smul_eq_zero.1 ((tt_hp q w n).symm.trans (this.trans (congrFun ((mem_ker_cocycleLieSubmodule_iff o' _).1 m _ t3) _)))).resolve_left n0
theorem derivedSeries_annihilatorIdeal_le_annihilatorIdeal (cm : ⁅U, U⁆ ≤ N) (t : ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles ⁅HomologyTrivialStabilizer p G U, HomologyTrivialStabilizer p G U⁆ ψ) : ∃ d, derivedSeriesOfIdeal ℂ_[p] _ d (homomorphismAnnihilatorIdeal h o) ≤ homomorphismAnnihilatorIdeal h o' := by
  have cm' : ∀ y z : U, y * z * y⁻¹ * z⁻¹ ∈ N.subgroupOf U := fun y z => cm (Subgroup.commutator_mem_commutator y.2 z.2)
  have : (N.subgroupOf U).Normal := ⟨fun z m y => by simpa using mul_mem (cm' y z) m⟩
  have o2 : IsOpen (N.subgroupOf U : Set U) := o'.preimage continuous_subtype_val
  obtain ⟨e, ix⟩ := proP_of_isOpen_subgroup₅ (PowerSeriesLayers.CharacteristicOpenLayers.pro Y) o _ o2 inferInstance
  have i0 : (N.subgroupOf U).index ≠ 0 := ix ▸ pow_ne_zero _ hp.out.ne_zero
  let : CommGroup (U ⧸ N.subgroupOf U) := ⟨QuotientGroup.mk_surjective.forall₂.2 fun y z => commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff _).2 (cm' y z))⟩
  have := Nat.finite_of_card_ne_zero i0
  have := QuotientGroup.discreteTopology o2
  let ψ (j : U ⧸ N.subgroupOf U →* ℂ_[p]ˣ) : U →* ℂ_[p] := ((Units.coeHom _).comp j).comp (QuotientGroup.mk' _)
  have c : ∀ j, ψ j ∈ FiniteOrderCharacters₂ p U := fun j => (IsLocallyConstant.of_discrete ((Units.coeHom _).comp j)).comp_continuous QuotientGroup.continuous_mk
  obtain ⟨_, or⟩ := sum_characters_orthogonality (p := p) (A := U ⧸ N.subgroupOf U)
  choose d hd using fun j => derivedSeries_annihilatorIdeal_le_ker (h := h) o (c j) (t _ (c j))
  refine ⟨Finset.univ.sup d, fun A m => (mem_ker_cocycleLieSubmodule_iff o' _).2 fun φ q => funext fun y => ?_⟩
  by_cases w : y ∈ N
  swap
  · exact ((cocycleLieSubmodule h o' one_mem_finiteOrderCharacters₃).lie_mem (x := A) q).1 y w
  obtain ⟨b, k, a, s⟩ := sh_holds U ℂ_[p] (N.subgroupOf U) _ 1 ψ (.mk0 _ (Nat.cast_ne_zero.2 i0)) o2 continuous_const rfl i0 (fun j y m => by simp [ψ, (QuotientGroup.eq_one_iff y).2 m])
    (fun y => ⟨fun m => (or y).1 ((QuotientGroup.eq_one_iff y).2 m), fun m => (or y).2 (mt (QuotientGroup.eq_one_iff y).1 m)⟩) (fun y => φ.1 y)
    (mem_continuousTwistedCocycles_iff₂.2 ⟨φ.2.1.comp (continuous_subtype_val.comp continuous_subtype_val), fun y z => q.2 ⟨_, y.2⟩ ⟨_, z.2⟩⟩)
  simp only [one_mul] at k
  choose r r1 r2 using fun j => exists_zeroExtendedCocycle_eq (h := h) o (c j) (k j)
  have z := fun j => (mem_ker_cocycleLieSubmodule_iff o _).1 (hd j (derivedSeriesOfIdeal_antitone _ (Finset.le_sup (Finset.mem_univ j)) m)) _ (r1 j)
  refine (logarithmLieAlgebra_eqOn_of_eqOn_open o' (φ' := ∑ j, r j) (fun y w => (s ⟨⟨y, l w⟩, w⟩).trans ?_) A y w).trans (by simp only [map_sum, Submodule.coe_sum, z, Finset.sum_const_zero])
  simp only [MonoidHom.one_apply, sub_self, mul_zero, add_zero, Submodule.coe_sum, Finset.sum_apply, ← r2]
omit l in
theorem exists_derivedSeries_annihilatorIdeal_le_ker_cocycle (r : IsOpenCharacteristicSubgroup N) (t : IsTriangularOnAllLayers p G N) (l : U ≤ N) : ∃ d, derivedSeriesOfIdeal ℂ_[p] _ d (homomorphismAnnihilatorIdeal h r.1) ≤ LieModule.ker ℂ_[p] (logarithmLieAlgebra h) (cocycleLieSubmodule h o c) := by
  obtain ⟨L, rfl, s, b⟩ := PowerSeriesLayers.CharacteristicOpenLayers.exists_chain_of_layers r
  obtain ⟨n, q⟩ := PowerSeriesLayers.CharacteristicOpenLayers.exists_subset_of_iInter_subset_of_isOpen (fun n => (L n).isClosed_of_isOpen (s n).1.1) (fun n => (s n).2.1) o (by rw [← Subgroup.coe_iInf, b]; exact bot_le (a := U))
  obtain ⟨d, hd⟩ : ∃ d, derivedSeriesOfIdeal ℂ_[p] _ d (homomorphismAnnihilatorIdeal h r.1) ≤ homomorphismAnnihilatorIdeal h (s n).1.1 := by
    clear q
    induction n with
    | zero => exact ⟨0, le_rfl⟩
    | succ n i =>
      obtain ⟨d, hd⟩ := i
      obtain ⟨e, he⟩ := derivedSeries_annihilatorIdeal_le_annihilatorIdeal (h := h) (s n).1.1 (s (n + 1)).1.1 (s n).2.1 (s n).2.2 (t _ (antitone_nat_of_succ_le (fun n => (s n).2.1) n.zero_le) (s n).1.1)
      exact ⟨e + d, (derivedSeriesOfIdeal_add _ e d).trans_le ((derivedSeriesOfIdeal_mono hd e).trans he)⟩
  obtain ⟨e, he⟩ := derivedSeries_annihilatorIdeal_le_ker (h := h) o c (t U l o ψ c)
  exact ⟨e + d, (derivedSeriesOfIdeal_add _ e d).trans_le ((derivedSeriesOfIdeal_mono (hd.trans (homomorphismAnnihilatorIdeal_le o _ q)) e).trans he)⟩
end ProPGrothendieck.VirtuallySolubleAction
