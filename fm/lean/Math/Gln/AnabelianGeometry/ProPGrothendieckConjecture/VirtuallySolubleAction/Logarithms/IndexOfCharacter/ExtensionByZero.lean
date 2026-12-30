import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOfCharacter.IntegralFunctions

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_Cr_subgroup_subset_open {g} {a b : Fin g → Q} (hQ : ProP p Q) (sf : IsProPSurfaceGroup p a b) {W : Set Q} (o : IsOpen W) (m : 1 ∈ W) : ∃ N : Subgroup Q, IsOpenCharacteristicSubgroup N ∧ (N : Set Q) ⊆ W := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := N.isNormal'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  have f : {t : Q →* Q ⧸ N.toSubgroup | Continuous t}.Finite := .of_finite_image (f := fun t => t ∘ Sum.elim a b) (Set.toFinite _) fun t c t' c' e =>
    MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense hQ sf (t.eqLocus t') (isClosed_eq c c') (congrFun e))
  refine ⟨⨅ t ∈ {t : Q →* Q ⧸ N.toSubgroup | Continuous t}, t.ker, ⟨?_, fun k c u h => ?_⟩, fun u h => hN ?_⟩
  · simp only [Subgroup.coe_iInf]
    exact f.isOpen_biInter fun t c => (isOpen_discrete {1}).preimage c
  · simp only [Subgroup.mem_iInf] at h ⊢
    exact fun t d => h (t.comp k.toMonoidHom) (Continuous.comp (g := t) d c)
  · simp only [SetLike.mem_coe, Subgroup.mem_iInf] at h
    exact (QuotientGroup.eq_one_iff u).1 (h (QuotientGroup.mk' _) QuotientGroup.continuous_mk)
variable {U : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
theorem cocycle_determined_by_values_on_generators (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) : (∀ y, ∃ α : _ → SurfacePowerSeriesRing p h, ∑ i, α i * X i = χ y - 1 ∧ ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c y = ∑ i, ev (α i) * c (x i)) ∧
    ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w := by
  obtain ⟨f1, f2, -⟩ := t_conj_range_of_uv foxVectorStatement_holds p2 hQ u
  have z : ∀ {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} {c}, c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) → c ∘ Subtype.val ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp (χ.comp (⊤ : Subgroup U).subtype)) := fun m =>
    Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 _ _⟩
  refine ⟨fun y => (f1 ⟨y, trivial⟩).imp fun α k => ⟨k.2, fun ev c d m => k.1 _ ev c _ (z m)⟩, fun ev c w => (f2 _ ev c w).trans ⟨fun ⟨d, m, e⟩ => ⟨fun y => d ⟨y, trivial⟩, ?_, e⟩, fun ⟨d, m, e⟩ => ⟨_, z m, e⟩⟩⟩
  exact Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp (continuous_id.subtype_mk _), fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 ⟨a, trivial⟩ ⟨b, trivial⟩⟩
abbrev odE (U : Subgroup Q) : (U → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p] := Function.ExtendByZero.linearMap _ (↑)
def isMatrixOfScaledOperator (x : Fin h ⊕ Fin h → U) (ψ : U →* ℂ_[p]) (t : ℂ_[p]) (T : (Q → ℂ_[p]) → Q → ℂ_[p]) (N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]) : Prop :=
  ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ c' ∈ ContinuousTwistedCocycles ψ, T (odE U c) = odE U c' ∧ t • c' ∘ x = N *ᵥ c ∘ x
section
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem extensionByZero_coe (c : U → ℂ_[p]) (y : U) : odE U c y = c y := Subtype.val_injective.extend_apply _ _ _
theorem extensionByZero_of_not_mem (c : U → ℂ_[p]) {y} (n : y ∉ U) : odE U c y = 0 := Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n (e ▸ z.2)
end
section
omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
variable (cr : ∀ W : Set Q, IsOpen W → 1 ∈ W → ∃ N : Subgroup Q, IsOpenCharacteristicSubgroup N ∧ (N : Set Q) ⊆ W)
include cr
theorem Pq_odE_of_mem_cocycles (o : IsOpen (U : Set Q)) {ψ : U →* ℂ_[p]} (l : ψ ∈ FiniteOrderCharacters₂ p U) {c} (m : c ∈ ContinuousTwistedCocycles ψ) : IsPolynomialAlongLayer (odE U c) := by
  obtain ⟨N, n, s⟩ := cr _ (o.isOpenMap_subtype_val _ (IsLocallyConstant.isOpen_fiber l 1)) ⟨1, map_one ψ, rfl⟩
  have k : ∀ b ∈ N, ∀ z, odE U c (b * z) - odE U c z = if z ∈ U then odE U c b else 0 := fun b hb z => by
    obtain ⟨b, e, rfl⟩ := s hb
    split_ifs with z0
    · rw [show odE U c (b * z) = _ from extensionByZero_coe c (b * ⟨z, z0⟩), show odE U c z = _ from extensionByZero_coe c ⟨z, z0⟩, extensionByZero_coe c b, (continuous_and_cocycle_of_mem_Zc₂ m).2, show ψ b = 1 from e]; ring
    · rw [extensionByZero_of_not_mem c z0, extensionByZero_of_not_mem c (mt (U.mul_mem_cancel_left b.2).1 z0), sub_zero]
  refine ⟨continuousOn_univ.1 (Set.union_compl_self (U : Set Q) ▸ ContinuousOn.union_of_isClosed (continuousOn_iff_continuous_domRestrict.2 ((continuous_and_cocycle_of_mem_Zc₂ m).1.congr fun y => (extensionByZero_coe c y).symm))
    (continuousOn_const.congr fun y => extensionByZero_of_not_mem c) (U.isClosed_of_isOpen o) o.isClosed_compl), N, 2, n, fun l e q => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 e
  obtain ⟨a, -, rfl⟩ := s (q a (by simp))
  funext y
  simp only [SurfaceGroupOuterActions.IteratedDifference₂, k b (q b (by simp)), U.mul_mem_cancel_left a.2, sub_self, Pi.zero_apply]
variable {k : MulAut Q} (cv : ∀ φ : Q → ℂ_[p], IsPolynomialAlongLayer φ → Continuous (lg k φ) ∧ ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ ((k ^ p ^ n) y) - φ y)) atTop (𝓝 (lg k φ y)))
include cv
theorem eventually_pow_prime_pow_apply_mem_open {W : Set Q} (o : IsOpen W) {y} (m : y ∈ W) : ∀ᶠ n in atTop, (k ^ p ^ n) y ∈ W := by
  obtain ⟨N, n, s⟩ := cr ((· * y) ⁻¹' W) (o.preimage (by fun_prop)) (by simpa using m)
  have c : IsClopen ((· * y⁻¹) ⁻¹' (N : Set Q)) := IsClopen.preimage ⟨N.isClosed_of_isOpen n.1, n.1⟩ (by fun_prop)
  have t := (cv _ ⟨c.continuous_indicator (continuous_const (y := (1 : ℂ_[p]))), N, 1, n, fun l e q => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
    funext z
    simp [SurfaceGroupOuterActions.IteratedDifference₂, Set.indicator_apply, mul_assoc, N.mul_mem_cancel_left (q a (by simp))]⟩).2 y
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (by rw [MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))).mul t
  refine (this.eventually_ne (b₂ := -1) (by simp)).mono fun j e => by_contra fun r => e ?_
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ p0), Set.indicator_of_notMem fun v => r (by simpa using s v), Set.indicator_of_mem (by simp)]; simp
theorem exists_cocycle_log_extensionByZero (o : IsOpen (U : Set Q)) {ψ : U →* ℂ_[p]} (l : ψ ∈ FiniteOrderCharacters₂ p U) {c} (m : c ∈ ContinuousTwistedCocycles ψ) : ∃ c' ∈ ContinuousTwistedCocycles ψ, lg k (odE U c) = odE U c' := by
  obtain ⟨c1, c2⟩ := cv _ (Pq_odE_of_mem_cocycles cr o l m)
  generalize lg k (odE U c) = φ at c1 c2 ⊢
  refine ⟨φ ∘ (↑), Submodule.subset_span ⟨c1.comp continuous_subtype_val, fun a b => tendsto_nhds_unique_of_eventuallyEq (c2 _) ((c2 a).add ((c2 b).const_mul (ψ a))) ?_⟩, funext fun y => ?_⟩
  · filter_upwards [eventually_pow_prime_pow_apply_mem_open cr cv (o.isOpenMap_subtype_val _ (IsLocallyConstant.isOpen_fiber l (ψ a))) ⟨a, rfl, rfl⟩, eventually_pow_prime_pow_apply_mem_open cr cv o b.2] with j ⟨a', e, e'⟩ v
    rw [extensionByZero_coe, extensionByZero_coe, extensionByZero_coe, Subgroup.coe_mul, map_mul, ← e', show odE U c (a' * (k ^ p ^ j) b) = _ from extensionByZero_coe c (a' * ⟨_, v⟩), show odE U c ((k ^ p ^ j) b) = _ from extensionByZero_coe c ⟨_, v⟩, extensionByZero_coe c a', (continuous_and_cocycle_of_mem_Zc₂ m).2, (continuous_and_cocycle_of_mem_Zc₂ m).2, show ψ a' = ψ a from e]
    ring
  · by_cases n : y ∈ U
    · exact (extensionByZero_coe (φ ∘ (↑)) ⟨y, n⟩).symm
    · rw [extensionByZero_of_not_mem _ n]
      exact tendsto_nhds_unique_of_eventuallyEq (c2 y) tendsto_const_nhds ((eventually_pow_prime_pow_apply_mem_open cr cv (U.isClosed_of_isOpen o).isOpen_compl n).mono fun j v => by simp only [extensionByZero_of_not_mem c n, extensionByZero_of_not_mem c v]; simp)
end
end ProPGrothendieck.VirtuallySolubleAction
