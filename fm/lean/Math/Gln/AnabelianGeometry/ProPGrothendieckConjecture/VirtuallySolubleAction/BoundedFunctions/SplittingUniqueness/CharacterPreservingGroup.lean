import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
theorem gram_snd_eq_zero_on_radical {A F ι T : Type} [CommRing A] [IsDomain A] [Field F] (g : T → A →+* F) (hg : ∀ a, (∀ t, g t a = 0) → a = 0) (N : Set ι) (n : ℕ) : ∀ (B : ι → ι → A) (f₀ : A), f₀ ≠ 0 →
    (∀ t, g t f₀ ≠ 0 → ∃ W : Submodule F (N → F), FiniteDimensional F W ∧ finrank F W < n ∧ ∀ k ∈ N, (fun k' : N => g t (B k k')) ∈ W) →
    ∃ f ≠ 0, ∀ e : A →+* DualNumber F, (e f).fst ≠ 0 → ∀ (s s' : Finset ι) (a a' : ι → F), ↑s ⊆ N → ↑s' ⊆ N → (∀ k' ∈ N, ∑ k ∈ s, a k * (e (B k k')).fst = 0) →
      (∀ k ∈ N, ∑ k' ∈ s', a' k' * (e (B k k')).fst = 0) → ∑ k ∈ s, ∑ k' ∈ s', a k * a' k' * (e (B k k')).snd = 0 := by
  induction n with
  | zero => exact fun B f n h => (n (hg f fun t => by_contra fun o => let ⟨_, _, l, _⟩ := h t o; l.not_ge (Nat.zero_le _))).elim
  | succ n ih =>
    intro B f f0 h
    by_cases z : ∀ k ∈ N, ∀ k' ∈ N, B k k' = 0
    · exact ⟨1, one_ne_zero, fun e _ s s' a a' m m' _ _ => Finset.sum_eq_zero fun k o => Finset.sum_eq_zero fun k' o' => by simp [z k (m o) k' (m' o')]⟩
    push Not at z
    obtain ⟨i, mi, j, mj, d⟩ := z
    obtain ⟨f', n', H⟩ := ih (fun k k' => B i j * B k k' - B k j * B i k') (f * B i j) (mul_ne_zero f0 d) fun t o => by
      rw [map_mul] at o
      obtain ⟨W, _, l, w⟩ := h t (left_ne_zero_of_mul o)
      refine ⟨W ⊓ LinearMap.ker (LinearMap.proj ⟨j, mj⟩), inferInstance, (finrank_lt_finrank_of_lt (inf_lt_left.2 fun q => right_ne_zero_of_mul o (q (w i mi)))).trans_le (by omega), fun k m => ⟨?_, by simp [mul_comm]⟩⟩
      exact Set.mem_of_eq_of_mem (by ext; simp) (sub_mem (smul_mem W (g t (B i j)) (w k m)) (smul_mem W (g t (B k j)) (w i mi)))
    refine ⟨B i j * f', mul_ne_zero d n', fun e o s s' a a' m m' u v => ?_⟩
    rw [map_mul, TrivSqZeroExt.fst_mul] at o
    have := H e (right_ne_zero_of_mul o) s s' a a' m m' (fun k' q => by
      rw [show (0 : F) = (e (B i j)).fst * ∑ k ∈ s, a k * (e (B k k')).fst - (e (B i k')).fst * ∑ k ∈ s, a k * (e (B k j)).fst by simp [u k' q, u j mj], Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp; ring) fun k q => by
      rw [show (0 : F) = (e (B i j)).fst * ∑ k' ∈ s', a' k' * (e (B k k')).fst - (e (B k j)).fst * ∑ k' ∈ s', a' k' * (e (B i k')).fst by simp [v k q, v i mi], Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp; ring
    rw [Finset.sum_congr rfl (g := fun k => (e (B i j)).fst * ∑ k' ∈ s', a k * a' k' * (e (B k k')).snd - a k * (e (B k j)).fst * ∑ k' ∈ s', a' k' * (e (B i k')).snd) fun k q => ?_,
      Finset.sum_sub_distrib, ← Finset.sum_mul, u j mj, zero_mul, sub_zero, ← Finset.mul_sum] at this
    · exact (mul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul o)
    rw [← add_zero (_ - _), show (0 : F) = a k * (e (B i j)).snd * ∑ k' ∈ s', a' k' * (e (B k k')).fst - a k * (e (B k j)).snd * ∑ k' ∈ s', a' k' * (e (B i k')).fst by simp [v k (m q), v i mi]]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [map_sub, map_mul, TrivSqZeroExt.snd_sub, DualNumber.snd_mul]; ring
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ : Pt p V} {S T : Submodule ℂ_[p] (V → ℂ_[p])}
theorem exists_cn_ge_of_lt [FiniteDimensional ℂ_[p] T] (s : IsStableCocycleSubmodule N ψ S) (t : IsStableCocycleSubmodule N ψ T) (l : S < T) : ∃ S', S ≤ S' ∧ IsSimpleStep₃ N ψ S' T := by
  obtain ⟨S', ⟨a, b, c⟩, m⟩ := (measure fun W : Submodule ℂ_[p] (V → ℂ_[p]) => finrank ℂ_[p] T - finrank ℂ_[p] W).wf.has_min {W | S ≤ W ∧ IsStableCocycleSubmodule N ψ W ∧ W < T} ⟨S, le_rfl, s, l⟩
  refine ⟨S', a, b, t, c, fun W w o q => by_contra fun n => m W ⟨a.trans o.le, w, q.lt_of_ne n⟩ ?_⟩
  have := finiteDimensional_of_le q
  have := finrank_lt_finrank_of_lt o
  have := finrank_mono q
  show finrank ℂ_[p] T - finrank ℂ_[p] W < finrank ℂ_[p] T - finrank ℂ_[p] S'
  omega
omit [TopologicalSpace V] in
theorem comp_sub_mem_yk {k} (m : k ∈ N) {c} (n : c ∈ T) : c ∘ k - c ∈ yk N ψ T := mem_sup_right (subset_span ⟨k, m, c, n, rfl⟩)
theorem st_of_yk_le (t : IsStableCocycleSubmodule N ψ T) (a : yk N ψ T ≤ S) (b : S ≤ T) : IsStableCocycleSubmodule N ψ S := ⟨le_sup_left.trans a, b.trans t.2.1, fun k m c n => by simpa using add_mem (a (comp_sub_mem_yk m (b n))) n⟩
variable (ψ T) in
def tvB : Submodule ℂ_[p] (IR.TwistedFirstCohomology ψ) := (T.submoduleOf (ContinuousTwistedCocycles ψ)).map (mkQ _)
theorem quotient_mk_mem_iff_of_coboundaries_le (b : TwistedCoboundaries ψ ≤ T) (c : ContinuousTwistedCocycles ψ) : Submodule.Quotient.mk c ∈ tvB ψ T ↔ c.1 ∈ T := by
  have := SetLike.ext_iff.1 (comap_map_mkQ ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)) (T.submoduleOf (ContinuousTwistedCocycles ψ))) c
  rw [sup_of_le_right (show (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) ≤ T.submoduleOf (ContinuousTwistedCocycles ψ) from comap_mono b)] at this
  exact this
theorem pow_eq_zero_on_tvB_of_flag [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (hB : IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ)) (r : ℕ) : ∀ T, IsStableCocycleSubmodule N ψ T → finrank ℂ_[p] T < r → ∃ (P : End ℂ_[p] (IR.TwistedFirstCohomology ψ)) (μ n : ℕ), μ < r ∧ LinearMap.trace _ _ P = μ ∧ (∀ x, P x ∈ tvB ψ T) ∧
    ∀ (D M : End ℂ_[p] (IR.TwistedFirstCohomology ψ)) (c : ℂ_[p]), (∀ S' S, IsSimpleStep₃ N ψ S' S → ∀ x ∈ tvB ψ S, M x - (if yk N ψ S ≤ S' then c else 0) • x ∈ tvB ψ S') → (∀ x ∈ tvB ψ T, D x = M x - c • P x) → ∀ x ∈ tvB ψ T, (D ^ n) x = 0 := by
  induction r with
  | zero => exact fun _ _ l => (l.not_ge (Nat.zero_le _)).elim
  | succ r ih =>
    intro T t l
    have := finiteDimensional_of_le t.2.1
    by_cases z : ∃ S, IsSimpleStep₃ N ψ S T
    swap
    · refine ⟨0, 0, 0, r.succ_pos, by simp, fun _ => zero_mem _, fun _ _ _ _ _ => ?_⟩
      rintro _ ⟨c, m, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (by_contra fun n => z ((exists_cn_ge_of_lt hB t (t.1.lt_of_ne fun e => n (e.ge m))).imp fun _ => And.right))
    obtain ⟨S, h⟩ := z
    obtain ⟨P, μ, n, a, b, d, H⟩ := ih S h.1 ((finrank_lt_finrank_of_lt h.2.2.1).trans_le (by omega))
    have le : tvB ψ S ≤ tvB ψ T := map_mono (comap_mono h.2.2.1.le)
    obtain ⟨Q, ν, q1, q2, q3, q4, q5⟩ : ∃ (Q : End ℂ_[p] (IR.TwistedFirstCohomology ψ)) (ν : ℕ), ν ≤ 1 ∧ LinearMap.trace _ _ Q = ν ∧ (∀ x, Q x ∈ tvB ψ T) ∧ (∀ x ∈ tvB ψ S, Q x = 0) ∧
        ∀ x ∈ tvB ψ T, (if yk N ψ T ≤ S then (1 : ℂ_[p]) else 0) • x - Q x ∈ tvB ψ S := by
      split_ifs with y
      swap
      · exact ⟨0, 0, zero_le_one, by simp, fun _ => zero_mem _, fun _ _ => rfl, by simp⟩
      obtain ⟨c, c1, c2⟩ := SetLike.exists_of_lt h.2.2.1
      let x : IR.TwistedFirstCohomology ψ := Submodule.Quotient.mk ⟨c, t.2.1 c1⟩
      obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (x := x) (mt (quotient_mk_mem_iff_of_coboundaries_le h.1.1 _).1 c2) inferInstance
      have f3 : ∀ x ∈ tvB ψ S, f x = 0 := fun x m => f2.le (mem_map_of_mem m)
      have e : S ⊔ span _ {c} ≤ T := sup_le h.2.2.1.le ((span_singleton_le_iff_mem _ _).2 c1)
      refine ⟨f.smulRight ((f x)⁻¹ • x), 1, le_rfl, by simp [f1], fun _ => smul_mem _ _ (smul_mem _ _ ((quotient_mk_mem_iff_of_coboundaries_le t.1 _).2 c1)), fun x m => by simp [f3 x m], ?_⟩
      rintro _ ⟨w, m, rfl⟩
      obtain ⟨s, s1, _, s2, s3⟩ := mem_sup.1 ((h.2.2.2 _ (st_of_yk_le t (y.trans le_sup_left) e) (left_lt_sup.2 (mt (span_singleton_le_iff_mem _ _).1 c2)) e).ge m)
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 s2
      have s4 := (quotient_mk_mem_iff_of_coboundaries_le h.1.1 ⟨s, h.1.2.1 s1⟩).2 s1
      rw [show mkQ _ w = Submodule.Quotient.mk ⟨s, h.1.2.1 s1⟩ + a • x from congrArg (mkQ _) (Subtype.ext s3.symm)]
      simpa [f3 _ s4, smul_smul, f1] using s4
    refine ⟨P + Q, μ + ν, n + 1, by omega, by simp [b, q2], fun x => add_mem (le (d x)) (q3 x), fun D M c g e x m => ?_⟩
    rw [pow_succ]
    refine H D M c g (fun x m => by simp [e x (le m), q4 x m]) _ ?_
    convert sub_mem (add_mem (g S T h x m) (smul_mem _ c (q5 x m))) (smul_mem _ c (d x)) using 1
    rw [e x m]; split_ifs <;> simp [smul_sub] <;> abel
variable (p N) in
def hbN : Prop := ∃ Γ : Subgroup (MulAut V), N = (↑) '' (Γ : Set (MulAut V)) ∧ ∀ k ∈ Γ, Continuous k ∧ (∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (k y) = ψ y) ∧ ∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y
theorem point_comp_eq_of_hbN (h : hbN p N) (c : Continuous ψ) {k} (m : k ∈ N) (y) : ψ (k y) = ψ y := by
  obtain ⟨Γ, rfl, h⟩ := h
  obtain ⟨k, m, rfl⟩ := m
  exact (h k m).2.1 ψ c y
theorem bc_le_zc_of_continuous (c : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := (span_singleton_le_iff_mem _ _).2 (character_sub_one_mem_Zc c)
theorem st_bc_of_hbN (h : hbN p N) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ) := ⟨le_rfl, bc_le_zc_of_continuous c, fun _ m _ n => (comp_eq_self_of_mem_bc (point_comp_eq_of_hbN h c m) n).symm ▸ n⟩
theorem stable_cocycles_of_characterPreserving (h : hbN p N) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (ContinuousTwistedCocycles ψ) := ⟨bc_le_zc_of_continuous c, le_rfl, fun k m d n => by
  have f := point_comp_eq_of_hbN h c m
  obtain ⟨Γ, rfl, h⟩ := h
  obtain ⟨k, m, rfl⟩ := m
  exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 n).1.comp (h k m).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 n).2, f]⟩⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
omit [T2Space Q] in
theorem exists_cr_le_of_isOpen₂ (hQ : ProP p Q) {a b : Fin h → Q} (s : IsProPSurfaceGroup p a b) (o : IsOpen (O : Set Q)) : ∃ N ≤ O, IsOpenCharacteristicSubgroup N := by
  have := O.quotient_finite_of_isOpen o
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (O.isClosed_of_isOpen o)))
  let H := {t : Q →* Q ⧸ O.normalCore // Continuous t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ Sum.elim a b) fun t t' e => Subtype.ext (MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense hQ s (t.1.eqLocus t'.1) (isClosed_eq t.2 t'.2) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1 (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => (isOpen_discrete {1}).preimage q.2, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp c⟩⟩
theorem mvPowerSeries_eq_zero_of_eval_eq_zero {I : Type} [Finite I] (f : MvPowerSeries I ℤ_[p]) (h : ∀ e : {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p] // Continuous e}, e.1 f = 0) : f = 0 := MvPowerSeries.ext fun d => by
  have := seriesVanishingAtTorsionPoints_holds p I Unit (fun _ => f) 1 (fun e c _ => by simpa using h ⟨e, c⟩) d
  exact Subtype.ext (show PadicInt.Coe.ringHom _ = 0 by simpa [zC] using this)
theorem th_of_eval_ne_zero (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {f : SurfacePowerSeriesRing p h} (n : f ≠ 0) {R : Pt p O → Prop} (H : ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → e f ≠ 0 → R (e.toMonoidHom.comp χ)) : HoldsOffThinSet R := by
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  have q : ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → E (e.toMonoidHom.comp χ) = e := fun e c => ringHom_ext_of_character (ub_of_uv hQ u) (k _ (c.comp u.2.2.1)).1 c (k _ (c.comp u.2.2.1)).2
  obtain ⟨e, o⟩ := not_forall.1 (mt (mvPowerSeries_eq_zero_of_eval_eq_zero f) n)
  exact ⟨fun ψ => E ψ f, (mem_bf_iff_exists_finsupp (ub_of_uv hQ u) _).2 ⟨.single f 1, fun e c => by simp [-RingHom.toMonoidHom_eq_coe, q e c]⟩, ⟨e.1.toMonoidHom.comp χ, trivial, e.2.comp u.2.2.1, by rwa [← q e.1 e.2] at o⟩,
    fun ψ _ c n => (MonoidHom.ext (k ψ c).2 : (E ψ).toMonoidHom.comp χ = ψ) ▸ H _ (k ψ c).1 n⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem comp_ne_one_of_eval_X_ne_zero (u : IsUniversalSurfaceCharacter x χ) {i} {e : SurfacePowerSeriesRing p h →+* ℂ_[p]} (n : e (X i) ≠ 0) : e.toMonoidHom.comp χ ≠ 1 := fun o => n (by simpa [u.2.2.2] using DFunLike.congr_fun o (x i))
theorem mvPowerSeries_X_ne_zero {I : Type} (i : I) : (X i : MvPowerSeries I ℤ_[p]) ≠ 0 := fun o => by simpa [coeff_X] using congrArg (coeff (.single i 1)) o
theorem exists_series_trace_eq_of_characterPreserving (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {N} (H : hbN p N) {k} (m : k ∈ N) : ∃ t : SurfacePowerSeriesRing p h, ∀ (R : Type) [CommRing R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : SurfacePowerSeriesRing p h →+* R),
    Continuous e → (∃ i, IsUnit (e (X i))) → ∃ A, IsActionOnCohomology (e.toMonoidHom.comp χ) k A ∧ LinearMap.trace _ _ A = e t := by
  obtain ⟨Γ, rfl, H⟩ := H
  obtain ⟨k, m, rfl⟩ := m
  have := (ub_of_uv hQ u).1
  let G : Subgroup (MulAut O) :=
    { carrier := {k | Continuous k ∧ Continuous ⇑(k⁻¹) ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}
      mul_mem' := fun a b => ⟨a.1.comp b.1, b.2.1.comp a.2.1, fun l c y => (a.2.2 l c _).trans (b.2.2 l c y)⟩
      one_mem' := ⟨continuous_id, continuous_id, fun _ _ _ => rfl⟩
      inv_mem' := fun {k} a => ⟨a.2.1, a.1, fun l c y => by simpa using (a.2.2 l c (k⁻¹ y)).symm⟩ }
  obtain ⟨⟨J, t, δ, j⟩, w⟩ := foxMatrixStatement_of_foxVector foxVectorStatement_holds p O h _ _ G p2 (ub_of_uv hQ u).2.2.1 u.2.1 (by
      rintro _ ⟨q, rfl⟩
      exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, show Continuous fun y => q⁻¹ * y * q by fun_prop, fun l _ y => by simp⟩) (fun k m => ⟨m.1, fun l l' c c' => by simp [om, m.2.2 l c, m.2.2 l' c']⟩) ⊤ h _ _
    ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ (t_conj_range_of_uv (T := fun _ _ _ _ _ _ _ _ x χ => IsUniversalSurfaceCharacter x χ) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => u) p2 hQ u) (fun y => ⟨k y, trivial⟩)
    ⟨⟨_, ⟨k, ⟨(H k m).1, (H _ (inv_mem m)).1, (H k m).2.2⟩, rfl⟩, fun _ => rfl⟩, fun l c y => (H k m).2.2 (l.comp (Subgroup.topEquiv (G := O)).symm.toMonoidHom) (c.comp (continuous_id.subtype_mk fun _ => trivial)) y⟩
  refine ⟨t, fun R _ _ _ _ _ e c n => ?_⟩
  obtain ⟨-, A, a, b, -⟩ := w J t δ j R e ((e.toMonoidHom.comp χ).comp (Subgroup.subtype ⊤)) c rfl n
  generalize e.toMonoidHom.comp χ = ψ at *
  let E : ContinuousTwistedCocycles ψ ≃ₗ[R] ContinuousTwistedCocycles (ψ.comp (Subgroup.subtype ⊤)) :=
    { toFun c := ⟨c.1 ∘ Subtype.val, comp_val_top_mem_cocycles_iff.2 c.2⟩, invFun c := ⟨fun y => c.1 ⟨y, trivial⟩, comp_val_top_mem_cocycles_iff.1 c.2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
  let F : IR.TwistedFirstCohomology ψ ≃ₗ[R] IR.TwistedFirstCohomology (ψ.comp (Subgroup.subtype ⊤)) := Submodule.Quotient.equiv _ _ E (Submodule.ext fun w => (mem_map_equiv _).trans (mem_span_singleton.trans (.trans
    (exists_congr fun s => ⟨fun e => congrArg (· ∘ Subtype.val) e, fun e => funext fun y => congrFun e ⟨y, trivial⟩⟩) mem_span_singleton.symm)))
  refine ⟨F.symm.conj A, fun c => ?_, by rw [LinearMap.trace_conj', b]⟩
  obtain ⟨d, d1, d2⟩ := a (E c)
  exact ⟨E.symm d, funext fun y => congrFun d1 ⟨y, trivial⟩, F.symm_apply_eq.2 d2⟩
end
theorem eventually_commutator_of_eventually : ForAllGroupsAndSublayers fun p _ Q _ _ _ G U₀ U => (∀ K ≤ HomologyTrivialStabilizer p G U, hbN p (rs K U)) ∧ ∀ W ≤ U₀, IsOpen (W : Set Q) → ∀ R, HoldsForDeepGroups p G U R → HoldsForDeepGroups p G U fun N => ∃ K ≤ HomologyTrivialStabilizer p G U ⊓ HomologyTrivialStabilizer p G W, N = rs ⁅K, K⁆ U ∧ R (rs K U) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o
  have ke := deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9
  refine ⟨fun K l => ?_, fun W l w R ⟨O, d, c, H⟩ => ?_⟩
  · obtain ⟨O, l', c⟩ := exists_cr_le_of_isOpen₂ hQ h3 o
    obtain ⟨r, e, k⟩ := ((ke U le o).2 O l' c).2.2 K l
    refine ⟨r.range, by rw [e, MonoidHom.coe_range, ← Set.range_comp]; rfl, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine ⟨(k s).1, (k s).2.2, fun t d y => ?_⟩
    obtain ⟨l', h', f⟩ := exists_extension_of_additive_on_open o (fun y : U => zC p (t y).toAdd) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp d)) fun _ _ => by simp
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (((f (r s y)).symm.trans ((congrArg l' ((k s).2.1 y)).trans (congrFun ((mem_nn_iff.1 (l s.2)).2.2 l' h') y))).trans (f y)))
  · obtain ⟨O', l', c'⟩ := exists_cr_le_of_isOpen₂ hQ h3 (O := U ⊓ W) (o.inter w)
    refine ⟨_, d + 1, cr_inf₂ c c', fun T t e m n => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 (d.succ_pos.trans_le m)
    have t' := (t.trans inf_le_right).trans l'
    exact ⟨_, (dr_le_self e).trans (le_inf ((ke U le o).2 T (t'.trans inf_le_left) n).1 ((ke W l w).2 T (t'.trans inf_le_right) n).1), by rw [dr_succ], H T (t.trans inf_le_left) e (by omega) n⟩
end ProPGrothendieck.VirtuallySolubleAction
