import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LogarithmsOnLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem derivedGroup_cocycle_lemma {l : Y.Q → ℂ_[p]} : PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l ↔ Continuous l ∧ ∀ a b, l (a * b) = l a + l b := by simp [PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair, continuous_one]
def fdM : Subgroup (MulAut Y.Q) where
  carrier := {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}
  one_mem' := ⟨continuous_id, by simp, fun u _ => ⟨1, trivial, fun l z => by simpa using Or.inr (by simpa using ((derivedGroup_cocycle_lemma Y).1 z).2 1 1)⟩⟩
  mul_mem' {a b} s t := ⟨s.1.comp t.1, by simp, fun u _ => let ⟨v, _, h⟩ := s.2.2 u trivial; let ⟨w, _, k⟩ := t.2.2 u trivial; ⟨v * a w, trivial, fun l z => by
    have := k (l ∘ a) ((derivedGroup_cocycle_lemma Y).2 ⟨((derivedGroup_cocycle_lemma Y).1 z).1.comp s.1, fun x y => by simp [((derivedGroup_cocycle_lemma Y).1 z).2]⟩)
    rw [((derivedGroup_cocycle_lemma Y).1 z).2]; exact this.trans (by simp [h l z]; ring)⟩⟩
  inv_mem' {a} s := ⟨C.continuous_inv_mulAut_of_t2 s.1, by simp, fun u _ => let ⟨v, _, h⟩ := s.2.2 (a⁻¹ u) trivial; ⟨v⁻¹, trivial, fun l z => by
    have := h l z
    have e := ((derivedGroup_cocycle_lemma Y).1 z).2 v v⁻¹
    have o := ((derivedGroup_cocycle_lemma Y).1 z).2 1 1
    simp at this e o ⊢
    linear_combination -this + p * e - p * o⟩⟩
theorem fd_in (q : Y.Q) : MulAut.conj q ∈ fdM Y := ⟨show Continuous fun z => q * z * q⁻¹ by fun_prop, by simp, fun u _ => ⟨1, trivial, fun l z => by
  have e := ((derivedGroup_cocycle_lemma Y).1 z).2 q q⁻¹
  have o := ((derivedGroup_cocycle_lemma Y).1 z).2 1 1
  rw [mul_inv_cancel] at e
  rw [mul_one] at o
  simp only [MulAut.conj_apply, ((derivedGroup_cocycle_lemma Y).1 z).2]
  linear_combination -e + (p - 1) * o⟩⟩
variable {Y}
def fdQ (k : MulAut Y.Q) (n : ℕ) : End ℂ_[p] (Y.Q → ℂ_[p]) := ((p : ℂ_[p]) ^ n)⁻¹ • (pb (k ^ p ^ n) - 1)
variable (Y) in
def fdC : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {f | ∀ k ∈ fdM Y, ∃ g, Tendsto (fdQ k · f) atTop (𝓝 g)}
  zero_mem' k _ := ⟨0, by simp⟩
  add_mem' a b k m := (a k m).elim fun _ a => (b k m).elim fun _ b => ⟨_, by simpa using a.add b⟩
  smul_mem' c _ a k m := (a k m).elim fun _ a => ⟨_, by simpa using a.const_smul c⟩
variable {k g : MulAut Y.Q} {f f' : Y.Q → ℂ_[p]} {W : Submodule ℂ_[p] (Y.Q → ℂ_[p])}
theorem log_eq_of_tendsto (h : Tendsto (fdQ k · f) atTop (𝓝 f')) : lg k f = f' := funext fun y => (tendsto_pi_nhds.1 h y).limUnder_eq
theorem fd_t (h : f ∈ fdC Y) (m : k ∈ fdM Y) : Tendsto (fdQ k · f) atTop (𝓝 (lg k f)) := (h k m).elim fun _ t => log_eq_of_tendsto t ▸ t
theorem fd_L (le : W ≤ fdC Y) (st : ∀ k ∈ fdM Y, ∀ f ∈ W, lg k f ∈ W) : ∃ L : MulAut Y.Q → End ℂ_[p] W, ∀ k ∈ fdM Y, ∀ f, (L k f).1 = lg k f := by
  choose! L h using fun k (m : k ∈ fdM Y) => show ∃ L : End ℂ_[p] W, ∀ f, (L f).1 = lg k f from ⟨⟨⟨fun f => ⟨_, st k m _ f.2⟩, fun a b => Subtype.ext (log_eq_of_tendsto (by simpa using (fd_t (le a.2) m).add (fd_t (le b.2) m)))⟩,
    fun c a => Subtype.ext (log_eq_of_tendsto (by simpa using (fd_t (le a.2) m).const_smul c))⟩, fun _ => rfl⟩
  exact ⟨L, h⟩
theorem fd_cl (c : IsClosed (W : Set (Y.Q → ℂ_[p]))) (h : f ∈ fdC Y) (m : k ∈ fdM Y) (s : ∀ n : ℕ, f ∘ ⇑(k ^ n) - f ∈ W) : lg k f ∈ W := c.mem_of_tendsto (fd_t h m) (.of_forall fun _ => W.smul_mem _ (s _))
variable (W) in
def fdW : Prop := W ≤ fdC Y ∧ FiniteDimensional ℂ_[p] W ∧ ∀ k ∈ fdM Y, W ≤ W.comap (pb k)
theorem fdW.lg (w : fdW W) (k) (m : k ∈ fdM Y) (f) (h : f ∈ W) : lg k f ∈ W := have := w.2.1; fd_cl W.closed_of_finiteDimensional (w.1 h) m fun n => sub_mem (w.2.2 _ (pow_mem m n) h) h
variable (Y) in
def fdG : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {f | ∃ W, fdW W ∧ f ∈ W}
  zero_mem' := ⟨⊥, ⟨bot_le, inferInstance, fun _ _ => bot_le⟩, rfl⟩
  add_mem' := fun ⟨A, a, u⟩ ⟨B, b, v⟩ => ⟨A ⊔ B, ⟨sup_le a.1 b.1, have := a.2.1; have := b.2.1; inferInstance, fun k m => sup_le ((a.2.2 k m).trans (Submodule.comap_mono le_sup_left)) ((b.2.2 k m).trans (Submodule.comap_mono le_sup_right))⟩, Submodule.add_mem_sup u v⟩
  smul_mem' := fun c _ ⟨A, a, u⟩ => ⟨A, a, A.smul_mem c u⟩
theorem fd_gc : fdG Y ≤ fdC Y := fun _ ⟨_, a, u⟩ => a.1 u
theorem fdW.cv (w : fdW W) (m : g ∈ fdM Y) {a : ℕ → W} {b : W} (t : Tendsto a atTop (𝓝 b)) : Tendsto (fun n => pb (g ^ p ^ n) (a n)) atTop (𝓝 b) := by
  have := w.2.1
  let e := finBasis ℂ_[p] W
  have u i : Tendsto (fun n => pb (g ^ p ^ n) (e i).1) atTop (𝓝 (e i).1) := by
    simpa using (le_lim (p := p) (f := fun n => pb (g ^ p ^ n) (e i).1 - (e i).1) (fd_t (w.1 (e i).2) m)).add_const (e i).1
  have k (l : End ℂ_[p] (Y.Q → ℂ_[p])) (a : W) : l a = ∑ i, e.coord i a • l (e i).1 := by
    conv_lhs => rw [← e.sum_repr a]
    simp [-Basis.sum_repr]
  rw [show b.1 = _ from k 1 b]
  exact (tendsto_finsetSum Finset.univ fun i _ => (((e.coord i).continuous_of_finiteDimensional.tendsto b).comp t).smul (u i)).congr fun n => (k _ _).symm
theorem log_conj_eq_pullback (g k : MulAut Y.Q) (f : Y.Q → ℂ_[p]) : lg (g * k * g⁻¹) f = pb g⁻¹ (lg k (pb g f)) := funext fun y => by simp [lg, conj_pow, LinearMap.funLeft_apply]
theorem tendsto_log_conj_sub_bracket (h : f ∈ fdG Y) (m : g ∈ fdM Y) (o : k ∈ fdM Y) : Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ • (lg (g ^ p ^ n * k * (g ^ p ^ n)⁻¹) f - lg k f)) atTop (𝓝 (br (lg k) (lg g) f)) := by
  obtain ⟨W, w, h⟩ := h
  have := w.2.1
  obtain ⟨L, e⟩ := fd_L w.1 w.lg
  let q (n : ℕ) (f : W) : W := ((p : ℂ_[p]) ^ n)⁻¹ • (⟨_, w.2.2 _ (pow_mem m (p ^ n)) f.2⟩ - f)
  have t f : Tendsto (q · f) atTop (𝓝 (L g f)) := tendsto_subtype_rng.2 (by rw [e g m]; exact fd_t (w.1 f.2) m)
  convert w.cv (inv_mem m) ((((L k).continuous_of_finiteDimensional.tendsto _).comp (t ⟨f, h⟩)).sub (t (L k ⟨f, h⟩))) using 2 with n
  · ext y; simp [q, e k o, log_conj_eq_pullback, LinearMap.funLeft_apply]; ring
  · ext y; simp [e k o, e g m, br]
theorem fd_ad (h : f ∈ fdG Y) (m : g ∈ fdM Y) (o : k ∈ fdM Y) {c : MulAut Y.Q} (e : ∀ N : ℕ, f ∘ ⇑(c ^ N) = f ∘ ⇑(k ^ N * g ^ N)) : lg c f = lg k f + lg g f := by
  obtain ⟨W, w, h⟩ := h
  refine log_eq_of_tendsto (((w.cv m (a := fun n => ⟨fdQ k n f, W.smul_mem _ (sub_mem (w.2.2 _ (pow_mem o _) h) h)⟩) (b := ⟨_, w.lg k o f h⟩) (tendsto_subtype_rng.2 (fd_t (w.1 h) o))).add (fd_t (w.1 h) m)).congr fun n => funext fun y => ?_)
  have := congrFun (e (p ^ n)) y
  simp [fdQ, LinearMap.funLeft_apply] at this ⊢
  rw [this]; ring
theorem pullback_pow₃ (k : MulAut Y.Q) (n : ℕ) : pb k ^ n = pb (k ^ n) := n.rec rfl fun n i => by rw [pow_succ', i, pow_succ]; rfl
theorem fd_log {m : ℕ} (h : ((pb k - 1) ^ m) f = 0) : lg k f = (∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb k - 1) ^ (i + 1)) f := by
  have p0 (n : ℕ) : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have t (i : ℕ) : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (p ^ n).choose (i + 1)) atTop (𝓝 ((-1) ^ i / (i + 1))) := by
    induction i with
    | zero => simp [p0]
    | succ i ih =>
      have i0 (i : ℕ) : (i + 1 : ℂ_[p]) ≠ 0 := Nat.cast_add_one_ne_zero i
      convert (ih.mul ((le_lim (p := p) (f := fun n => (p : ℂ_[p]) ^ n) (a := 1) (by simp [p0])).sub_const (i + 1))).div_const ((i + 1 : ℕ) + 1) using 2 with n
      · rw [eq_div_iff (i0 _), mul_assoc, mul_assoc, ← Nat.cast_succ, ← Nat.cast_mul, Nat.choose_succ_right_eq]
        rcases le_or_gt (i + 1) (p ^ n) with l | l
        · simp [l]
        · simp [Nat.choose_eq_zero_of_lt l]
      · have := i0 i; congr 1; field_simp; ring
  rw [LinearMap.sum_apply]
  refine log_eq_of_tendsto ((tendsto_finsetSum _ fun i _ => (t i).smul_const _).congr fun n => ?_)
  simp only [mul_smul, ← Finset.smul_sum]
  refine congrArg _ ?_
  generalize p ^ n = N
  rw [← pullback_pow₃, show pb k ^ N = (pb k - 1 + 1) ^ N by simp, (Commute.one_right _).add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right, LinearMap.sum_apply, ← nsmul_eq_mul', LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  exact (Finset.sum_subset (Finset.range_mono (le_max_left m N)) fun i _ l => by rw [← pow_sub_mul_pow _ (show m ≤ i + 1 by simp at l; omega), End.mul_apply, h, map_zero, smul_zero]).trans
    (Finset.sum_subset (Finset.range_mono (le_max_right m N)) fun i _ l => by rw [Nat.choose_eq_zero_of_lt (by simp at l; omega), zero_smul]).symm
theorem exists_subspace_mem_iff {N : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup N) (c : ℕ) : ∃ W, fdW W ∧ ∀ f, f ∈ W ↔ lgP N c f := by
  obtain ⟨d, F, L, -, a, b, -⟩ := exists_logarithms_on_level_span_nilpotent (E := Unit) (κ := 1) (C.proP_surfaceGroup Y) Y.sf continuous_snd (fun _ => (fdM Y).one_mem) (fdM Y).one_mem (one_mem _) cr c fun _ => ⟨1, one_ne_zero, 1, fun f _ => sub_self f⟩
  refine ⟨F.range, ⟨?_, inferInstance, fun k m f o => (a _).1 ⟨((a f).2 o).1.comp m.1, fun l u v => (SurfaceGroupOuterActions.A.a2_pre k.toMonoidHom l f).trans ?_⟩⟩, fun f => (a f).symm⟩
  · rintro _ ⟨x, rfl⟩ k m
    exact ⟨_, tendsto_pi_nhds.2 (b k m x)⟩
  · exact congrArg (· ∘ k) (((a f).2 o).2 _ (by simpa using u) (List.forall_mem_map.2 fun y t => cr.2 k m.1 y (v y t)))
theorem mem_derivedGroup_functions_of (h : IsPolynomialAlongLayer f) : f ∈ fdG Y := let ⟨u, _, c, cr, v⟩ := h; (exists_subspace_mem_iff cr c).imp fun _ w => ⟨w.1, (w.2 f).2 ⟨u, v⟩⟩
def fdR (S : Set Y.Q) : End ℂ_[p] (Y.Q → ℂ_[p]) := ⟨⟨S.indicator, Set.indicator_add' S⟩, fun c f => Set.indicator_const_smul S c f⟩
variable {S : Set Y.Q} (s : ∀ k ∈ fdM Y, ∀ y, k y ∈ S ↔ y ∈ S)
include s
theorem pullback_restrict_comm (m : k ∈ fdM Y) (f) : pb k (fdR S f) = fdR S (pb k f) := funext fun y => by classical simp [fdR, Set.indicator_apply, LinearMap.funLeft_apply, s k m]
theorem log_restrict_comm (m : k ∈ fdM Y) (f) : lg k (fdR S f) = fdR S (lg k f) := funext fun y => by
  by_cases o : y ∈ S
  · simp [lg, fdR, o, s _ (pow_mem m _)]
  · simpa [lg, fdR, o, s _ (pow_mem m _)] using tendsto_const_nhds.limUnder_eq
theorem fdW.r (w : fdW W) : fdW (W.map (fdR S)) := by
  have := w.2.1
  refine ⟨?_, inferInstance, ?_⟩
  · rintro _ ⟨f, h, rfl⟩ k m
    classical
    exact ⟨_, (((continuous_pi fun y => Continuous.if_const (y ∈ S) (continuous_apply y) continuous_const : Continuous (fdR S)).tendsto _).comp (fd_t (w.1 h) m)).congr fun n => by simp [fdQ, pullback_restrict_comm s (pow_mem m _)]⟩
  · rintro k m _ ⟨f, h, rfl⟩
    exact ⟨_, w.2.2 k m h, (pullback_restrict_comm s m f).symm⟩
end ProPGrothendieck.SO.F
