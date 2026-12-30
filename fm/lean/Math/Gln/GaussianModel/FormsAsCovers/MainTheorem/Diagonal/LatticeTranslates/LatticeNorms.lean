import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.QuotientTranslates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology Tests.Filtration Transport
open Grand.Limit (Divisors IsConvex)
open Robustness (SameDegrees)
open Robustness.ExactTestTheory (IsAlong HasDeep relabel)
open FormsAsCovers.Summit.Model (Shift)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H h q : (convex P).Convex}

theorem along_of_thick {R : Type} [Ring R] [BigLength R] {E : (X.self.all.axes q).Mod R} (large : IsLarge q.1)
    (thick : Infinity.Thickness.Thick (fun t => eqn X.self.all (t • (convex P).polar q)) E) : IsAlong E := fun h g _ pos => by
  let p := (convex P).polar q
  obtain ⟨K, pK, le⟩ : ∃ K > (0 : ℝ), g.1 ≤ K • q.1 := by
    obtain ⟨⟨k, c, -⟩, e, pe, big⟩ := And.intro g.2 large
    obtain ⟨M, le⟩ := Divisors.exists_le c
    refine ⟨|M| * e + |k| + 1, by positivity, fun x => ?_⟩
    have a := le_of_abs_le (le x); have b := big x; have z := large.nonneg x
    dsimp at a b z ⊢; nlinarith [Divisors.majorant_pos x, le_abs_self M, abs_nonneg M, neg_le_abs k]
  have lim := thick.comp (by simpa using Filter.TendstoNhdsWithinIoi.const_mul pK (tendsto_id (x := 𝓝[>] 0)) : Tendsto (K * ·) (𝓝[>] 0) (𝓝[>] 0))
  simp only [loss_eq_sum]
  refine Finset.sum_const_zero (s := .range (d + 1)) (M := ℝ) |>.subst (motive := fun x => Tendsto _ (𝓝[>] 0) (𝓝 x)) (tendsto_finsetSum _ fun n _ => ?_)
  have ample := IsAmple.polar (A := X.self.all.rich q)
  obtain ⟨k, x, y⟩ := (tendsto_natCast_atTop_atTop.eventually ((ample.eventually (n • h)).and (ample.eventually (K • p - g)))).exists
  refine squeeze_zero' (.of_forall fun _ => (isSize_lossAt ..).nonneg _) ?_ (by simpa only [mul_zero, add_zero] using (lim.const_mul (cost d k)).add (lim.const_mul (cost d (k + k))))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨pt, small⟩
  have u : 1 ∈ X.self.all.sec ↑(t • g) := X.self.all.one (smul_nonneg pt.le pos)
  have v : 1 ∈ X.self.all.sec ↑(t • (K • p - g)) := X.self.all.one (smul_nonneg pt.le (sub_nonneg.2 le))
  refine (lossAt_factor (t := X.self.all.of (t • (K • p - g)) 1) (a' := n • h - t • (K • p - g)) (b' := n • h + (K * t) • p)
    (by rw [add_sub_cancel_left]; exact of_mem ..) (by rw [sub_sub_cancel]; exact of_mem ..)).trans ?_
  rw [← of_mul v u (g'' := (K * t) • p) (by module), ← of_mul u v (g'' := (K * t) • p) (by module), one_mul, show n • h + t • g = n • h - t • (K • p - g) + (K * t) • p by module,
    Function.comp, ← size_polar, Robustness.Hodge.size_res]
  exact add_le_add (cost_lossAt_le_const_mul_loss ample.nef x ..) (cost_lossAt_le_const_mul_loss ample.nef ((x.sub ((y.smul pt.le).of_le y.nef small)).congr (by module) rfl) ..)

variable (X) in
def IsFull (t : Deg H →₀ ℝ) (m : SameDegrees H q id) : Prop := ∃ p : Deg H, p.1 = q.1 ∧
  ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes H).Mod R⦄, IsAlong E → |PartialClassEmbedding.value t E| ≤ size p E

theorem value_mapDomain_eq_value_cx {R : Type} [Ring R] [BigLength R] (t : Deg H →₀ ℝ) (m : SameDegrees H q id) (E : (X.self.all.axes q).Mod R) :
    PartialClassEmbedding.value (t.mapDomain ((Shift.refl X.self).deg m)) E = PartialClassEmbedding.value t (((Shift.refl X.self).cx m).obj E) := by
  rw [PartialClassEmbedding.value, PartialClassEmbedding.value, Shift.chi_directImage]; exact Finsupp.sum_mapDomain_index (h := fun a t => t * E.obj.chi a) (by simp) (by simp [add_mul])

variable {t : Deg H →₀ ℝ} {m : SameDegrees H q id}

def IsFull.test (full : IsFull X t m) (large : IsLarge q.1) : PartialClassEmbedding.Test (X.self.all.axes q) where
  rich := X.self.all.rich q
  t := t.mapDomain ((Shift.refl X.self).deg m)
  γ := (convex P).polar q
  ξ t := eqn X.self.all (t • (convex P).polar q)
  powers := ⟨fun _ => rfl, by rw [zero_smul]; exact of_one, fun x y => (congrArg _ (one_mul 1).symm).trans
    (of_mul (X.self.all.one (smul_nonneg y large.nonneg)) (X.self.all.one (smul_nonneg x large.nonneg)) (by module))⟩
  bound E thick := let ⟨p, e, k⟩ := full
    value_mapDomain_eq_value_cx t m E ▸ (k (Shift.isAlong_cx _ m (along_of_thick large thick))).trans_eq ((Shift.size_directImage ..).trans ((congrArg (size · E) (Subtype.ext e)).trans (size_polar E)))
  z := eqn X.self.all ((convex P).polar q)
  irrelevant := (X.self.all.rich q).irrelevant 1 one_pos _ (by rw [one_smul]; exact of_mem ..)

theorem IsFull.plain (full : IsFull X t m) (large : IsLarge q.1) : (full.test large).IsPlain :=
  ⟨value_of (X.self.all.one large.nonneg), fun _ p => value_of (X.self.all.one (smul_nonneg p.le large.nonneg))⟩

theorem IsFull.differs {ρ s} {n : SameDegrees H h id} (old : IsFull X t n) (new : IsFull X (s⁻¹ • (t.mapDomain (relabel ρ) - t)) m) (x y) (ne : s ≠ 0)
    (stable : ∀ a : Deg H, a.1 ∘ ρ ∈ Deg H) (mean : q.1 = (2⁻¹ : ℝ) • h.1 + (2⁻¹ : ℝ) • h.1 ∘ ρ) : Differs (old.test x) ρ s (new.test y) := by
  refine ⟨mean, ⟨new.plain y, rfl⟩, fun χ => ?_⟩
  have sum {h} (t : Deg (P := P) h →₀ ℝ) (f : _ → ℝ) : t.sum (fun a t => t * f a) = Finsupp.linearCombination ℝ f t := rfl
  simp only [sum, test, Finsupp.linearCombination_mapDomain, map_smul, map_sub, smul_eq_mul, mul_inv_cancel_left₀ ne, Function.comp_def (g := relabel ρ), relabel, stable, dite_true]
  rfl

theorem hasDeepNorm {I κ : Type} {l : Filter I} {H q : I → (convex P).Convex} {t : ∀ i, Deg (H i) →₀ ℝ} {m : ∀ i, SameDegrees (H i) (q i) id} (full : ∀ i, IsFull X (t i) (m i))
    (large : ∀ i, IsLarge (q i).1) {p : ∀ i, Deg (H i)} (e : ∀ i, (p i).1 = (q i).1) {z : ∀ i, κ → Deg (q i)} (pos : ∀ i k, 0 ≤ (z i k).1) {a}
    (k : HasDeep X l p (fun i => .range (z i · |>.1)) (fun i => ∑ g ∈ (t i).support, t i g • .proj g) a) : HasDeepNorm X l (fun i => (full i).test (large i)) z a := by
  intro 𝒰 le R _ _ _ Q deep ε pε
  have eq (i) : (Shift.refl X.self).deg (m i) (p i) = (convex P).polar (q i) := Subtype.ext (e i)
  refine (k (s := id) le R (E := fun i => ((Shift.refl X.self).cx (m i)).obj (Q i)) (fun ε p => (deep ε p).mono fun θ h => h.mono fun i h => h.2.trans' ?_)
    ((deep 1 one_pos).exists.choose_spec.mono fun i h => Shift.belongs_directImage _ _ (Z' := .range (z i · |>.1))
      ⟨h.1.1, fun _ ⟨g, ⟨y, k⟩, e⟩ => h.1.2 _ ⟨g, ⟨y, Subtype.ext k⟩, e⟩, nofun⟩ (Set.forall_mem_range.2 fun y => ⟨pos i y, y, rfl⟩)) ε pε).mono fun i h => ?_
  · exact add_le_add ((Shift.thinOf_cx_le ..).trans (congrArg (Robustness.Hodge.thinOf · θ _) (eq i)).le) (by rw [Shift.size_directImage]; exact (congrArg (θ * size · _) (eq i)).le)
  rw [Shift.size_directImage] at h
  exact le_of_eq_of_le (congrArg _ ((value_mapDomain_eq_value_cx ..).trans (by simp [PartialClassEmbedding.value]))) (h.trans (congrArg (a * size · _ + ε) (eq i)).le)

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
