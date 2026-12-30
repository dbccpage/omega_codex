import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)}
variable (p G) in
def AdK : Prop := (∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (L : G → Module.End ℂ_[p] W), (∀ φ ∈ S, φ ∈ W) ∧ (∀ φ ∈ W, IsPolynomialAlongLayer φ) ∧
  ∀ k φ, (L k φ).1 = lg k.1 φ.1 ∧ ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ.1 ((k.1 ^ p ^ n) y) - φ.1 y)) atTop (𝓝 (lg k.1 φ.1 y))) ∧
  ∀ U : Subgroup Q, IsOpen (U : Set Q) → (∃ N ≤ U, IsOpenCharacteristicSubgroup N) ∧ U.index ≠ 0 ∧ ∀ ψ : U →* ℂ_[p], FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)
theorem ad_k (h : LogarithmsOnPolynomialFunctions) : ForAllFrattiniTrivialCompactGroups fun p _ _ _ _ _ G => AdK p G := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ c s
  refine ⟨fun S m => ?_, fun U o => ?_⟩
  · obtain ⟨W, ρ, L, u, -, v, w, -⟩ := h p Q g a b G h1 h2 h3 h4 h5 E κ c s S m
    exact ⟨W, L, u, v, fun k φ => (w k φ).2⟩
  have := U.quotient_finite_of_isOpen o
  refine ⟨?_, U.index_ne_zero_of_finite, fun ψ => ?_⟩
  · have := Subgroup.finiteIndex_of_finite_quotient (H := U)
    have o' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (U.isClosed_of_isOpen o))
    have := QuotientGroup.discreteTopology o'
    let H := {t : Q →* Q ⧸ U.normalCore // Continuous t}
    have : Finite H := Finite.of_injective (fun t : H => (t.1 ∘ a, t.1 ∘ b)) fun t t' e => Subtype.ext (MonoidHom.ext
      (SurfaceGroupOuterActions.M.mk_dense h2 h3 (t.1.eqLocus t'.1) (isClosed_eq t.2 t'.2) (by rintro (i | i); exacts [congrFun (congrArg Prod.fst e) i, congrFun (congrArg Prod.snd e) i])))
    exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1 (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩)),
      by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => (isOpen_discrete {1}).preimage q.2, fun k c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp k.toMonoidHom, t.2.comp c⟩⟩
  obtain ⟨_, x, _, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  exact i1_fd (x ∘ finSumFinEquiv.symm) (by rw [finSumFinEquiv.symm.surjective.range_comp]; exact (ub_of_uv h2 u).2.2.2.2.2) ψ
variable (H : AdK p G)
def adP : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {φ | IsPolynomialAlongLayer φ}
  add_mem' {a b} u v := by
    obtain ⟨W, -, m, q, -⟩ := H.1 {a, b} (by simpa using ⟨u, v⟩)
    exact q _ (add_mem (m a (by simp)) (m b (by simp)))
  zero_mem' := by
    obtain ⟨W, -, -, q, -⟩ := H.1 ∅ (by simp)
    exact q _ W.zero_mem
  smul_mem' t a u := by
    obtain ⟨W, -, m, q, -⟩ := H.1 {a} (by simpa using u)
    exact q _ (W.smul_mem t (m a (by simp)))
theorem ad_l0 {K M : Type} [Field K] [AddCommGroup M] [Module K M] {W : Submodule K M} (L : Module.End K W) (l : M → M) (h : ∀ φ, (L φ).1 = l φ.1) {a b} (u : a ∈ W) (v : b ∈ W) (t : K) :
    l a ∈ W ∧ l (a + b) = l a + l b ∧ l (t • a) = t • l a := by
  have i : ∀ c (s : c ∈ W), l c = (L ⟨c, s⟩).1 := fun c s => (h ⟨c, s⟩).symm
  rw [i a u, i b v, i _ (add_mem u v), i _ (W.smul_mem t u)]
  exact ⟨(L _).2, congrArg Subtype.val (map_add L ⟨a, u⟩ ⟨b, v⟩), congrArg Subtype.val (map_smul L t ⟨a, u⟩)⟩
omit [IsTopologicalGroup Q] in
include H in
theorem ad_lin {k} (m : k ∈ G) {a b : Q → ℂ_[p]} (u : IsPolynomialAlongLayer a) (v : IsPolynomialAlongLayer b) (t : ℂ_[p]) : IsPolynomialAlongLayer (lg k a) ∧ lg k (a + b) = lg k a + lg k b ∧ lg k (t • a) = t • lg k a := by
  obtain ⟨W, L, n, q, w⟩ := H.1 {a, b} (by simpa using ⟨u, v⟩)
  exact (ad_l0 (L ⟨k, m⟩) (lg k) (fun φ => (w ⟨k, m⟩ φ).1) (n a (by simp)) (n b (by simp)) t).imp_left (q _)
theorem exists_end_eq_log {k} (m : k ∈ G) : ∃ L : Module.End ℂ_[p] (adP H), ∀ φ, (L φ).1 = lg k φ.1 :=
  ⟨⟨⟨fun φ => ⟨lg k φ.1, (ad_lin H m φ.2 φ.2 0).1⟩, fun a b => Subtype.ext (ad_lin H m a.2 b.2 0).2.1⟩, fun t a => Subtype.ext (ad_lin H m a.2 a.2 t).2.2⟩, fun _ => rfl⟩
theorem exists_end_eq_logCombination {e : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ e.support, k ∈ G) : ∃ L : Module.End ℂ_[p] (adP H), ∀ φ, (L φ).1 = lw e φ.1 := by
  choose! L h using fun k => exists_end_eq_log H (k := k)
  refine ⟨∑ k ∈ e.support, e k • L k, fun φ => ?_⟩
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun k n => by rw [LinearMap.smul_apply, Submodule.coe_smul, h k (m k n)]
theorem exists_end_eq_bracket_logCombination {e f : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ e.support ∪ f.support, k ∈ G) : ∃ B : Module.End ℂ_[p] (adP H), ∀ φ, (B φ).1 = br (lw e) (lw f) φ.1 := by
  obtain ⟨a, u⟩ := exists_end_eq_logCombination H fun k n => m k (Finset.mem_union_left _ n)
  obtain ⟨b, v⟩ := exists_end_eq_logCombination H fun k n => m k (Finset.mem_union_right _ n)
  exact ⟨a * b - b * a, fun φ => by simp [br, u, v]⟩
include H
theorem ad_tend {k} (m : k ∈ G) {φ : Q → ℂ_[p]} (q : IsPolynomialAlongLayer φ) (y) : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ ((k ^ p ^ n) y) - φ y)) atTop (𝓝 (lg k φ y)) := by
  obtain ⟨W, L, n, -, w⟩ := H.1 {φ} (by simpa using q)
  exact (w ⟨k, m⟩ ⟨_, n _ (by simp)⟩).2 y
theorem ad_ev {k} (m : k ∈ G) {O : Subgroup Q} (o : IsOpen (O : Set Q)) (y) : ∀ᶠ n : ℕ in atTop, (k ^ p ^ n) y * y⁻¹ ∈ O := by
  obtain ⟨N, le, c⟩ := (H.2 O o).1
  let φ : Q → ℂ_[p] := fun z => if z * y⁻¹ ∈ N then 1 else 0
  have i : ∀ n ∈ N, ∀ z, φ (n * z) = φ z := fun n u z => by simp only [φ, mul_assoc, N.mul_mem_cancel_left u]
  have q : IsPolynomialAlongLayer φ := ⟨IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq φ).2 fun x => by
      filter_upwards [(c.1.preimage (continuous_mul_const x⁻¹)).mem_nhds (show x * x⁻¹ ∈ N by simp)] with z u
      simpa using i _ u x), N, 1, c, fun l a b => by
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 a
    exact funext fun z => sub_eq_zero.2 (i n (b n (by simp)) z)⟩
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p1).mul (ad_tend H m q y)
  filter_upwards [t.eventually_ne (show _ ≠ -1 by simp)] with n u
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ p0)] at u
  by_contra z
  exact u (by simp [φ, mt (@le _) z])
theorem ad_loc {k} (m : k ∈ G) {O : Subgroup Q} (o : IsOpen (O : Set Q)) {φ φ' : Q → ℂ_[p]} {y} (h : ∀ n ∈ O, φ (n * y) - φ y = φ' (n * y) - φ' y) : lg k φ y = lg k φ' y := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [ad_ev H m o y] with n u
  have := h _ u
  rw [inv_mul_cancel_right] at this
  rw [this]
theorem ad_lc {k} (m : k ∈ G) {O : Subgroup Q} (o : IsOpen (O : Set Q)) {φ : Q → ℂ_[p]} {y} (h : ∀ n ∈ O, φ (n * y) = φ y) : lg k φ y = 0 :=
  (ad_loc H m o (φ' := 0) fun n u => by simp [h n u]).trans (Tendsto.limUnder_eq (by simp))
theorem logCombination_congr_on_open_subgroup {e : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ e.support, k ∈ G) {O : Subgroup Q} (o : IsOpen (O : Set Q)) {φ φ' : Q → ℂ_[p]} (h : ∀ y ∈ O, φ y = φ' y) : ∀ y ∈ O, lw e φ y = lw e φ' y := fun y u => by
  simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun k n => by rw [ad_loc H (m k n) o fun n v => by rw [h _ u, h _ (mul_mem v u)]]
theorem ad_w0 {e : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ e.support, k ∈ G) {O : Subgroup Q} (o : IsOpen (O : Set Q)) {φ : Q → ℂ_[p]} (h : ∀ n ∈ O, ∀ y, φ (n * y) = φ y) : lw e φ = 0 :=
  Finset.sum_eq_zero fun k n => (congrArg (e k • ·) (funext fun y => ad_lc H (m k n) o fun n v => h n v y : lg k φ = 0)).trans (smul_zero _)
variable {e f : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ e.support ∪ f.support, k ∈ G)
include m
theorem bracket_logCombination_congr_on_open_subgroup {O : Subgroup Q} (o : IsOpen (O : Set Q)) {φ φ' : Q → ℂ_[p]} (h : ∀ y ∈ O, φ y = φ' y) : ∀ y ∈ O, br (lw e) (lw f) φ y = br (lw e) (lw f) φ' y := fun y u => by
  have a := fun k n => m k (Finset.mem_union_left _ n)
  have b := fun k n => m k (Finset.mem_union_right _ n)
  simp only [br, Pi.sub_apply]
  rw [logCombination_congr_on_open_subgroup H a o (logCombination_congr_on_open_subgroup H b o h) y u, logCombination_congr_on_open_subgroup H b o (logCombination_congr_on_open_subgroup H a o h) y u]
theorem ad_b0 {O : Subgroup Q} (o : IsOpen (O : Set Q)) {φ : Q → ℂ_[p]} (h : ∀ n ∈ O, ∀ y, φ (n * y) = φ y) : br (lw e) (lw f) φ = 0 := by
  have a := fun k n => m k (Finset.mem_union_left _ n)
  have b := fun k n => m k (Finset.mem_union_right _ n)
  rw [br, ad_w0 H a o h, ad_w0 H b o h, ad_w0 H a o fun _ _ _ => rfl, ad_w0 H b o fun _ _ _ => rfl, sub_zero]
omit H m
theorem continuous_and_map_mul_of_mem_cocycles {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} {c : V → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction m using Submodule.span_induction with
  | mem _ a => exact a
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul t _ _ a => exact ⟨a.1.const_smul t, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩
variable {U : Subgroup Q} (ψ : U →* ℂ_[p])
def adX : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {φ | Continuous φ ∧ (∀ y ∉ U, φ y = 0) ∧ ∀ u v : U, φ (u * v) = φ u + ψ u * φ v}
  add_mem' a b := ⟨a.1.add b.1, fun y n => by simp [a.2.1 y n, b.2.1 y n], fun u v => by simp only [Pi.add_apply, a.2.2, b.2.2]; ring⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun y n => by simp [a.2.1 y n], fun u v => by simp only [Pi.smul_apply, a.2.2, smul_eq_mul]; ring⟩
variable {ψ} (o : IsOpen (U : Set Q))
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem ad_e1 (c : U → ℂ_[p]) (y : U) : Function.extend (↑) c (0 : Q → ℂ_[p]) y.1 = c y := Subtype.val_injective.extend_apply _ _ _
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem ad_e0 (c : U → ℂ_[p]) {y} (n : y ∉ U) : Function.extend (↑) c (0 : Q → ℂ_[p]) y = 0 := Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n (e ▸ z.2)
include o
theorem ad_ex {c} (m : c ∈ ContinuousTwistedCocycles ψ) : Function.extend (↑) c (0 : Q → ℂ_[p]) ∈ adX ψ := by
  refine ⟨continuousOn_univ.1 ?_, fun y => ad_e0 c, fun u v => by rw [ad_e1, ad_e1, ← (continuous_and_map_mul_of_mem_cocycles m).2]; exact ad_e1 c (u * v)⟩
  rw [← Set.union_compl_self (U : Set Q)]
  exact .union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 ((continuous_and_map_mul_of_mem_cocycles m).1.congr fun y => (ad_e1 c y).symm)) (continuousOn_const.congr fun y => ad_e0 c) o (U.isClosed_of_isOpen o).isOpen_compl
omit [IsTopologicalGroup Q] in
theorem isOpen_map_ker_of_finiteOrderCharacter (z : ψ ∈ FiniteOrderCharacters₂ p U) : IsOpen (ψ.ker.map U.subtype : Set Q) := o.isOpenMap_subtype_val _ (z {1})
omit [IsTopologicalGroup Q] o in
theorem ad_xn {φ} (x : φ ∈ adX ψ) {n} (u : n ∈ ψ.ker.map U.subtype) (y) : φ (n * y) - φ y = if y ∈ U then φ n else 0 := by
  obtain ⟨n, u, rfl⟩ := u
  split_ifs with v
  · have := x.2.2 n ⟨y, v⟩
    rw [show ψ n = 1 from u, one_mul] at this
    exact sub_eq_of_eq_add this
  · exact sub_eq_zero.2 ((x.2.1 _ (mt (U.mul_mem_cancel_left n.2).1 v)).trans (x.2.1 y v).symm)
include H
theorem indexOperator_aux_le_of_finiteOrder (z : ψ ∈ FiniteOrderCharacters₂ p U) : adX ψ ≤ adP H := fun φ x => by
  obtain ⟨N, le, c⟩ := (H.2 _ (isOpen_map_ker_of_finiteOrderCharacter o z)).1
  refine ⟨x.1, N, 2, c, fun l a b => ?_⟩
  obtain ⟨n, n', rfl⟩ := List.length_eq_two.1 a
  funext y
  change φ (n' * (n * y)) - φ (n * y) - (φ (n' * y) - φ y) = 0
  rw [ad_xn x (le (b n' (by simp))), ad_xn x (le (b n' (by simp))), U.mul_mem_cancel_left (Subgroup.map_subtype_le _ (le (b n (by simp)))), sub_self]
theorem log_mem_of_finiteOrderCharacter (z : ψ ∈ FiniteOrderCharacters₂ p U) {k} (m : k ∈ G) {φ} (x : φ ∈ adX ψ) : lg k φ ∈ adX ψ := by
  have q := indexOperator_aux_le_of_finiteOrder H o z x
  obtain ⟨L, h⟩ := exists_end_eq_log H m
  refine ⟨(h ⟨φ, q⟩ ▸ (L _).2 : lg k φ ∈ adP H).1, fun y n => ad_lc H m (isOpen_map_ker_of_finiteOrderCharacter o z) fun a u => sub_eq_zero.1 ((ad_xn x u y).trans (if_neg n)), fun u v => ?_⟩
  refine tendsto_nhds_unique (ad_tend H m q _) (((ad_tend H m q u).add ((ad_tend H m q v).const_mul (ψ u))).congr' ?_)
  filter_upwards [ad_ev H m (isOpen_map_ker_of_finiteOrderCharacter o z) u, ad_ev H m o v] with n ⟨a, s, r⟩ t
  have r' : (k ^ p ^ n) u = (a * u : U) := eq_mul_of_mul_inv_eq r.symm
  have := x.2.2 (a * u) ⟨_, (U.mul_mem_cancel_right (inv_mem v.2)).1 t⟩
  rw [map_mul ψ, show ψ a = 1 from s, one_mul] at this
  rw [map_mul, r', this, x.2.2 u v]
  ring
theorem logCombination_mem_of_finiteOrderCharacter (z : ψ ∈ FiniteOrderCharacters₂ p U) {e : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ e.support, k ∈ G) {φ} (x : φ ∈ adX ψ) : lw e φ ∈ adX ψ :=
  sum_mem fun k n => (adX ψ).smul_mem _ (log_mem_of_finiteOrderCharacter H o z (m k n) x)
include m in
theorem ad_op (z : ψ ∈ FiniteOrderCharacters₂ p U) : ∃ A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ), ix e f ψ = LinearMap.trace _ _ (A ^ 2) ∧ ∀ c y, (A c).1 y = br (lw e) (lw f) (Function.extend (↑) c.1 0) y.1 := by
  refine ⟨_, rfl, Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = br (lw e) (lw f) (Function.extend (↑) c.1 0) y.1) ?_⟩
  obtain ⟨B, h⟩ := exists_end_eq_bracket_logCombination H m
  have a := fun k n => m k (Finset.mem_union_left _ n)
  have b := fun k n => m k (Finset.mem_union_right _ n)
  let E : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] adP H := (Function.ExtendByZero.linearMap ℂ_[p] (Subtype.val : U → Q) ∘ₗ (ContinuousTwistedCocycles ψ).subtype).codRestrict _ fun c => indexOperator_aux_le_of_finiteOrder H o z (ad_ex o c.2)
  refine ⟨(LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : U → Q) ∘ₗ (adP H).subtype ∘ₗ B ∘ₗ E).codRestrict _ fun c => ?_, fun c y => congrFun (h (E c)) y⟩
  have x : (B (E c)).1 ∈ adX ψ := h _ ▸ sub_mem (logCombination_mem_of_finiteOrderCharacter H o z a (logCombination_mem_of_finiteOrderCharacter H o z b (ad_ex o c.2))) (logCombination_mem_of_finiteOrderCharacter H o z b (logCombination_mem_of_finiteOrderCharacter H o z a (ad_ex o c.2)))
  exact Submodule.subset_span ⟨x.1.comp continuous_subtype_val, x.2.2⟩
end ProPGrothendieck.VirtuallySolubleAction
