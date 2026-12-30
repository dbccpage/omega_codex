import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.UnitLogarithm

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Multiplicative ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
open MulAut (conj)
open ProPGrothendieck.VirtuallySolubleAction (AdK IsPolynomialAlongLayer)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} (H : AdK p G) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q))
theorem j2_h0 : IsZeroExtendedHom O (0 : Y.Q → ℂ_[p]) := ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ => (add_zero _).symm⟩
theorem form_sub₂ {l l' : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (h' : IsZeroExtendedHom O l') : IsZeroExtendedHom O (l - l') := Ho_of_mem_span (sub_mem (Submodule.subset_span h) (Submodule.subset_span h'))
include H o
theorem j2_z {k : MulAut Y.Q} (m : k ∈ G) : lg k (0 : Y.Q → ℂ_[p]) = 0 := by
  have := (natural_operator_log H m).sm (l := 0) 0 o j2_h0
  simpa using this
theorem form_iterate_log {k : MulAut Y.Q} (m : k ∈ G) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (j : ℕ) : IsZeroExtendedHom O ((lg k)^[j] l) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact (natural_operator_log H m).ho o ih
theorem log_form_sub {k : MulAut Y.Q} (m : k ∈ G) {l l' : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (h' : IsZeroExtendedHom O l') : lg k (l - l') = lg k l - lg k l' := by
  have a := (natural_operator_log H m).ad o h (gr_hs (-1) h')
  rw [(natural_operator_log H m).sm (-1) o h'] at a
  simpa [sub_eq_add_neg] using a
theorem j2_blk {t s : MulAut Y.Q} (mt : t ∈ G) {L M : ℂ_[p]} {k : ℕ} (bk : LongBlocksRootsSpan t s L M k) {g f : Y.Q → ℂ_[p]} (hg : IsZeroExtendedHom O g) (e : f = lg t g) (n : lg t f = 0)
    (r : ∀ y, IsRootDifference (zpowers t) O y → f y = 0) : f = 0 := by
  obtain ⟨k0, -, -, B⟩ := bk
  have z := j2_z H o mt
  have key : ∀ j, j < k → ∃ g', IsZeroExtendedHom O g' ∧ f = (lg t)^[j + 1] g' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨g, hg, e⟩
    | succ j ih =>
      intro hj
      obtain ⟨g', h', e'⟩ := ih (by omega)
      have a : (lg t)^[k] g' = 0 := by
        obtain ⟨d, rfl⟩ : ∃ d, k = d + (j + 2) := ⟨k - (j + 2), by omega⟩
        rw [Function.iterate_add_apply, show (lg t)^[j + 2] g' = lg t ((lg t)^[j + 1] g') from Function.iterate_succ_apply' _ _ _, ← e', n]
        exact Function.iterate_fixed z d
      obtain ⟨l', hl', el⟩ := (B O o g' h').2.2.2 a
      refine ⟨l', hl', ?_⟩
      rw [e', Function.iterate_succ_apply, el, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  obtain ⟨g', h', e'⟩ := key (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at e'
  rw [e']
  exact (B O o g' h').2.2.1 fun y hy => by rw [← e']; exact r y hy
omit H in
theorem conj_stabilizes_of_mem {c : Y.Q} (hc : c ∈ O) : IsOpenInvariant (conj c) O := ⟨o, fun z => ((O.le_normalizer hc) z).symm⟩
omit H o in
theorem exists_comp_sub_eq_log_of_unipotent {u : MulAut Y.Q} (cu : Continuous u) (ke : IsOpenInvariant u O) {N' : Module.End ℂ_[p] (Y.Q → ℂ_[p])} (h : IsUnipotentLogarithm O u N') {g : Y.Q → ℂ_[p]} (hg : IsZeroExtendedHom O g) : ∃ g₁, IsZeroExtendedHom O g₁ ∧ g ∘ u - g = N' g₁ := by
  obtain ⟨m, z, rfl⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · have : g = 0 := by simpa using z g hg
    exact ⟨0, j2_h0, by simp [this]⟩
  obtain ⟨E, hE⟩ : ∃ E : Module.End ℂ_[p] (Y.Q → ℂ_[p]), E = pb u - 1 := ⟨_, rfl⟩
  rw [← hE] at z ⊢
  have hoE : ∀ {l}, IsZeroExtendedHom O l → IsZeroExtendedHom O (E l) := fun {l} hl => by rw [hE]; exact form_sub₂ (isForm_comp_of_isOpenInvariant hl cu ke) hl
  have hoP : ∀ (i : ℕ) {l}, IsZeroExtendedHom O l → IsZeroExtendedHom O ((E ^ i) l) := fun i => by
    induction i with
    | zero => intro l hl; exact hl
    | succ i ih => intro l hl; rw [pow_succ', Module.End.mul_apply]; exact hoE (ih hl)
  obtain ⟨B, hB⟩ : ∃ B : Module.End ℂ_[p] (Y.Q → ℂ_[p]), B = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • E ^ i := ⟨_, rfl⟩
  have hoB : ∀ {l}, IsZeroExtendedHom O l → IsZeroExtendedHom O (B l) := fun {l} hl => by
    rw [hB, LinearMap.sum_apply]
    exact Ho_of_mem_span (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hoP i hl)))
  have EB : ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • E ^ (i + 1) = E * B := by
    rw [hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, pow_succ']
  have sj : ∀ (d : ℕ) (g : Y.Q → ℂ_[p]), IsZeroExtendedHom O g → (E ^ d) g = 0 → ∃ g₁, IsZeroExtendedHom O g₁ ∧ B g₁ = g := by
    intro d
    induction d with
    | zero => intro g _ e; exact ⟨0, j2_h0, by simpa using e.symm⟩
    | succ d ih =>
      intro g hg e
      obtain ⟨g₃, h₃, e₃⟩ := ih (g - B g) (form_sub₂ hg (hoB hg)) (by
        rw [map_sub, sub_eq_zero, hB, LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
        · simp
        · intro i _ i0
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
          rw [LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_add, show d + (i + 1) = i + (d + 1) by omega, pow_add, Module.End.mul_apply, e, map_zero, smul_zero]
        · intro a; exact absurd (Finset.mem_range.2 m0) a)
      exact ⟨g + g₃, hom_on_subgroup_add hg h₃, by rw [map_add, e₃]; abel⟩
  obtain ⟨g₁, h₁, e₁⟩ := sj m g hg (z g hg)
  refine ⟨g₁, h₁, ?_⟩
  rw [EB, Module.End.mul_apply, e₁, hE]
  rfl
omit H o in
theorem exists_pow_eq_pow_mul_conj_of_eq_mul_conj {T u : MulAut Y.Q} {c : Y.Q} (hc : c ∈ O) (hu : u = T * conj c) (kT : IsOpenInvariant T O) (j : ℕ) : ∃ d ∈ O, u ^ j = T ^ j * conj d := by
  induction j with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ j ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨T⁻¹ d * c, mul_mem ((kT.inv.2 d).2 hd) hc, ?_⟩
    rw [pow_succ, e, hu, pow_succ]
    exact MulEquiv.ext fun y => by simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, mul_assoc]
omit H o in
theorem j2_cmp {T u : MulAut Y.Q} {c : Y.Q} (hc : c ∈ O) (hu : u = T * conj c) (cT : Continuous T) (kT : IsOpenInvariant T O) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) (j : ℕ) : l ∘ ⇑(u ^ j) = l ∘ ⇑(T ^ j) := by
  obtain ⟨d, hd, e⟩ := exists_pow_eq_pow_mul_conj_of_eq_mul_conj hc hu kT j
  rw [e]
  exact congrArg (· ∘ ⇑(conj d)) rfl |>.trans (form_comp_conj (isForm_comp_of_isOpenInvariant hl (continuous_coe_pow cT j) (kT.pow j)) hd)
omit H o in
theorem lg_eq_of_eq_mul_conj {T u : MulAut Y.Q} {c : Y.Q} (hc : c ∈ O) (hu : u = T * conj c) (cT : Continuous T) (kT : IsOpenInvariant T O) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) : lg u l = lg T l := funext fun y => by
  have k : ∀ a : ℕ, l ((u ^ p ^ a) y) = l ((T ^ p ^ a) y) := fun a => congrFun (j2_cmp hc hu cT kT hl _) y
  simp only [lg, k]
omit H o in
theorem j2_ker {u : MulAut Y.Q} {l : Y.Q → ℂ_[p]} (h : l ∘ u = l) : lg u l = 0 := funext fun y => by
  have k : ∀ a : ℕ, l ((u ^ p ^ a) y) = l y := fun a => congrFun (comp_pow_eq_of_comp_eq h _) y
  simp only [lg, k, sub_self, mul_zero]
  exact tendsto_const_nhds.limUnder_eq
theorem j2_lt {t u : MulAut Y.Q} (ct : Continuous t) (pwf : ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (t ^ m) φ = (m : ℂ_[p]) • lg t φ) {n : ℕ} {c : Y.Q} (hc : c ∈ O) (hu : u = t ^ n * conj c) (ke : IsOpenInvariant u O)
    {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) : lg u l = (n : ℂ_[p]) • lg t l := by
  have kT : IsOpenInvariant (t ^ n) O := by
    have : t ^ n = u * (conj c)⁻¹ := by rw [hu, mul_inv_cancel_right]
    rw [this]
    exact ke.mul (conj_stabilizes_of_mem o hc).inv
  exact (lg_eq_of_eq_mul_conj hc hu (continuous_coe_pow ct n) kT hl).trans (pwf l n (growth_property_of_homomorphism H o hl))
theorem j2_c1 {t s u : MulAut Y.Q} (mt : t ∈ G) (ct : Continuous t) (pwf : ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (t ^ m) φ = (m : ℂ_[p]) • lg t φ) {L M : ℂ_[p]} {k : ℕ} (bk : LongBlocksRootsSpan t s L M k) {n : ℕ} (n0 : n ≠ 0)
    {c : Y.Q} (hc : c ∈ O) (hu : u = t ^ n * conj c) (cu : Continuous u) (ke : IsOpenInvariant u O) {N' : Module.End ℂ_[p] (Y.Q → ℂ_[p])} (lgN : IsUnipotentLogarithm O u N') {g f : Y.Q → ℂ_[p]} (hg : IsZeroExtendedHom O g) (e : f = g ∘ u - g) (fu : f ∘ u = f)
    (r : ∀ y, IsRootDifference (zpowers t) O y → f y = 0) : f = 0 := by
  have hf : IsZeroExtendedHom O f := e ▸ form_sub₂ (isForm_comp_of_isOpenInvariant hg cu ke) hg
  have n1 : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
  obtain ⟨g₁, h₁, e₁⟩ := exists_comp_sub_eq_log_of_unipotent cu ke lgN hg
  have a := SO.P.log_pow_form_eq_smul lgN 1 h₁
  rw [pow_one, one_smul, j2_lt H o ct pwf hc hu ke h₁, ← (natural_operator_log H mt).sm _ o h₁] at a
  refine j2_blk H o mt bk (gr_hs (n : ℂ_[p]) h₁) (e.trans (e₁.trans a.symm)) ?_ r
  have b := j2_lt H o ct pwf hc hu ke hf
  rw [j2_ker fu] at b
  exact (smul_eq_zero.1 b.symm).resolve_left n1
omit H o in
theorem j2_sep {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q} (b : IsDualBasisOfForms O l x) {u : MulAut Y.Q} (cu : Continuous u) (ke : IsOpenInvariant u O) {f : Y.Q → ℂ_[p]} (hf : IsZeroExtendedHom O f)
    (nf : ∀ g, IsZeroExtendedHom O g → f ≠ g ∘ u - g) : ∃ c : I → ℂ_[p], (∀ g, IsZeroExtendedHom O g → ∑ j, c j * (g (u (x j)) - g (x j)) = 0) ∧ ∑ j, c j * f (x j) ≠ 0 := by
  let R : Submodule ℂ_[p] (I → ℂ_[p]) := Submodule.span ℂ_[p] {v | ∃ g, IsZeroExtendedHom O g ∧ v = fun j => g (u (x j)) - g (x j)}
  have all : ∀ v ∈ R, ∃ g, IsZeroExtendedHom O g ∧ v = fun j => g (u (x j)) - g (x j) := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, j2_h0, by ext; simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨g, hg, rfl⟩ := a
      obtain ⟨g', hg', rfl⟩ := b
      exact ⟨g + g', hom_on_subgroup_add hg hg', by ext j; simp only [Pi.add_apply]; ring⟩
    | smul r _ _ a =>
      obtain ⟨g, hg, rfl⟩ := a
      exact ⟨r • g, gr_hs r hg, by ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  have nm : (fun j => f (x j)) ∉ R := fun h => by
    obtain ⟨g, hg, e⟩ := all _ h
    refine nf g hg (funext fun y => ?_)
    rw [b.2 f hf y, b.2 _ (form_sub₂ (isForm_comp_of_isOpenInvariant hg cu ke) hg) y]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (congrFun e j)
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nm inferInstance
  refine ⟨fun i => φ fun j => if i = j then 1 else 0, fun g hg => ?_, ?_⟩
  · have k : φ (fun j => g (u (x j)) - g (x j)) = 0 := (Submodule.eq_bot_iff _).1 h2 _ ⟨_, Submodule.subset_span ⟨g, hg, rfl⟩, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ] at k
    simpa [mul_comm] using k
  · rw [LinearMap.pi_apply_eq_sum_univ] at h1
    simpa [mul_comm] using h1
theorem range_iterate_lg_stable {k : MulAut Y.Q} (m : k ∈ G) : ∃ d : ℕ, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ j, ∃ l', IsZeroExtendedHom O l' ∧ (lg k)^[d] l = (lg k)^[j] l' := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  let V : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := Submodule.span ℂ_[p] {l | IsZeroExtendedHom O l}
  have fd : FiniteDimensional ℂ_[p] V := by
    have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun i => zC p ∘ l i)
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 fun f hf => ?_ : V ≤ Submodule.span ℂ_[p] (Set.range fun i => zC p ∘ l i))
    rw [show f = ∑ i, f (x i) • (zC p ∘ l i) from funext fun y => by rw [b.2 f hf y]; simp [mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let S : Module.End ℂ_[p] V :=
    { toFun := fun v => ⟨lg k v.1, Submodule.subset_span ((natural_operator_log H m).ho o (Ho_of_mem_span v.2))⟩
      map_add' := fun a b => Subtype.ext ((natural_operator_log H m).ad o (Ho_of_mem_span a.2) (Ho_of_mem_span b.2))
      map_smul' := fun r a => Subtype.ext ((natural_operator_log H m).sm r o (Ho_of_mem_span a.2)) }
  have it : ∀ (j : ℕ) (v : V), ((S ^ j) v).1 = (lg k)^[j] v.1 := fun j => by
    induction j with
    | zero => intro v; rfl
    | succ j ih => intro v; rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
  obtain ⟨d, hd⟩ := IsArtinian.monotone_stabilizes S.iterateRange
  refine ⟨d, fun f hf j => ?_⟩
  have mem : (S ^ d) ⟨f, Submodule.subset_span hf⟩ ∈ LinearMap.range (S ^ (d + j)) := by
    have := hd (d + j) (Nat.le_add_right _ _)
    change LinearMap.range (S ^ d) = LinearMap.range (S ^ (d + j)) at this
    rw [← this]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := mem
  refine ⟨((S ^ d) v).1, Ho_of_mem_span ((S ^ d) v).2, ?_⟩
  exact (it d ⟨f, Submodule.subset_span hf⟩).symm.trans ((congrArg Subtype.val hv.symm).trans (by rw [add_comm, pow_add, Module.End.mul_apply, it]))
end ProPGrothendieck.SO.A.B
