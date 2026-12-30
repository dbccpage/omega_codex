import Gln.GaussianModel.AllRanks.Descent.PeriodicStepCost
import Gln.GaussianModel.AllRanks.Descent.GaussianMarks
import Gln.GaussianModel.AllRanks.Descent.Models
import Gln.GaussianModel.AllRanks.Descent.Periods
import Gln.GaussianModel.AllRanks.Line.TranslationGroups
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology MeasureTheory
open GaussianFoundations.Integers (constants)
open Maass.Line (Problem count)

theorem eq_of_mem_arc {m a b : ℕ} {t} (p : a < m) (q : b < m) (i : t ∈ arc m a) (j : t ∈ arc m b) : a = b := by
  have pm : (0 : ℝ) < m := by norm_cast; omega
  have inside {k} (l : k < m) : Set.Ioo (k / m : ℝ) ((k + 1) / m) ⊆ .Ico 0 (0 + 1) :=
    Set.Ioo_subset_Ico_self.trans (Set.Ico_subset_Ico (by positivity) (by rw [zero_add, div_le_one pm]; exact_mod_cast l))
  obtain ⟨t, x, rfl⟩ := i
  obtain ⟨u, y, e⟩ := j
  obtain rfl := (AddCircle.coe_eq_coe_iff_of_mem_Ico (inside q y) (inside p x)).1 e
  have h₁ := (div_lt_div_iff_of_pos_right pm).1 (x.1.trans y.2)
  have h₂ := (div_lt_div_iff_of_pos_right pm).1 (y.1.trans x.2)
  norm_cast at h₁ h₂; omega

variable {k L : Lin} [Tensor k] [World L] {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasureSpace V]

def HasSlabs (B S : Set V) : Prop := ∀ m > 0, ∃ γ ∈ S, ∃ (χ : V →+ UnitAddCircle) (U : Set V), IsOpen U ∧ volume U = .ofReal (1 / (m : ℕ)) ∧
  ∀ i < m, ∀ u ∈ U, i • γ + u ∈ B ∧ χ (i • γ + u) ∈ arc m i

variable [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

def HasMany (j : SitedFieldEmbedding (constants L).lin k) (T : {w : ℝ // 0 < w} → Divisor (Shift V) V → k.Sub Unit) (B : Set V) (n R : ℕ) (c : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (E : I → Divisor (Shift V) V) (X : I → (constants L).lin.Sub Unit) (Y : V → L.Sub Unit),
    (Set.range Y).Finite → (∀ u, Neutral (Y u)) → Tilts Y n R c → (∀ i u, 0 < E i u → E i u ≤ 1 ∧ u ∈ B ∧ Y u = (constants L).incl (X i)) →
      c / 5 ≤ (solFormula ⟨5 / 8, by norm_num⟩ E X).rank j T

variable [NoncompactSpace V] [Complete k] [IsRich k] [Motives.HasReadings L] {C : Curve k (Shift V) V} {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type}
  [MulAction (Shift V) P] [Points (Shift V) P] {C' : Curve Ω (Shift V) P} {e : C.Ext C'} {v : C'.Var}

theorem IsModel.exists_moving {T B S n} {j : SitedFieldEmbedding (constants L).lin k} (h : IsModel C T) (above : IsOver e v) (many : ∀ c > 0, ∃ R, HasMany j T B n R c)
    (slabs : HasSlabs B S) : ∃ γ ∈ S, ∃ M : Problem (constants L).lin (Shift V) V, Finite M ∧
      shift γ ∉ periods v (v.markedStep (pushed e (Prod.map id (j ·) '' M)) ⊤ (5 / 8)) := by
  obtain ⟨c, pc, marks⟩ := exists_marks L n
  obtain ⟨R, many⟩ := many c pc
  obtain ⟨Z, tilt⟩ := marks (c / 8) (by positivity) R
  obtain ⟨γ, mem, χ, U, o, vol, slab⟩ := slabs _ Z.pos
  have pm : (0 : ℝ) < Z.arcs := by simpa using Z.pos
  obtain ⟨β, mass, supp⟩ : ∃ β : Divisor (Shift V) V, β.mass = 7 / 8 / Z.arcs ∧ ∀ u, 0 < β u → β u ≤ 1 ∧ u ∈ U := by
    obtain ⟨K, sub, comp, big⟩ := o.exists_lt_isCompact (μ := volume) (r := .ofReal (7 / 8 / Z.arcs))
      (vol ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; norm_num))
    obtain ⟨ψ, one, supp, le⟩ := exists_profile (G := Shift V) comp o sub
    have l : 7 / 8 / Z.arcs ≤ ψ.mass := (ENNReal.ofReal_le_ofReal_iff ψ.mass_nonneg).1 (big.le.trans
      (ψ.mass_eq_integral ▸ ψ.integrable.measure_le_integral (.of_forall ψ.nonneg) fun u i => (one u i).ge))
    have p : 0 < ψ.mass := lt_of_lt_of_le (by positivity) l
    have z : 0 ≤ 7 / 8 / Z.arcs / ψ.mass := by positivity
    refine ⟨(7 / 8 / Z.arcs / ψ.mass) • ψ.about 0, by simp [z, p.ne'], fun u q => ?_⟩
    simp only [Divisor.smul_apply, max_eq_left z, about_shift, sub_zero] at q ⊢
    exact ⟨(mul_le_of_le_one_right z (le _)).trans ((div_le_one p).2 l), supp (right_ne_zero_of_mul q.ne')⟩
  have key {i u} (m : i ∈ Z.good) (p : 0 < (shift γ ^ i • β) u) : (shift γ ^ i • β) u ≤ 1 ∧ u ∈ B ∧ χ u ∈ arc Z.arcs i :=
    (supp _ p).imp_right fun h => by simpa [← zpow_natCast, -map_add] using slab i (Finset.mem_range.1 (Z.subset m)) _ h
  choose X hX using fun i => (constants L).exists_incl (Z.neutral_mark i)
  refine ⟨γ, mem, periodic (shift γ) β Z.good X, inferInstance, fun t => ?_⟩
  have lo := many Z.good (fun i => shift γ ^ i.1 • β) (X ·) (fun u => Z.toFun (χ u)) (Z.finite.subset (Set.range_comp_subset_range χ _)) (fun _ => Z.neutral _)
    (tilt.comp χ) fun i u p => (key i.2 p).imp_right (.imp_right fun m => (Z.eq_mark i i.2 _ m).trans (hX i).symm)
  have eq := h.count_eq (fun i : Z.good => shift γ ^ i.1 • β) (X ·) j ⟨5 / 8, by norm_num⟩
  have k := above.isMarking (Prod.map id (j ·) '' periodic (shift γ) β Z.good X)
  have per := (mem_periods (v.bdl_stepm_of_field k (Class.top _) (5 / 8)).1).1 t
  rw [show (Set.range fun i : Z.good => (shift γ ^ i.1 • β, j (X i))) = Prod.map id (j ·) '' periodic (shift γ) β Z.good X by rw [← Set.range_comp]; rfl,
    ← count_pushed (e := e)] at eq
  rw [show pushed e (Prod.map id (j ·) '' periodic (shift γ) β Z.good X) = periodic (shift γ) (β.push e.pt e.injective) Z.good fun i => e.emb (j (X i)) by
    simp [pushed, ← Set.range_comp, Function.comp_def]] at k per eq
  have hi := count_le_of_tr (ρ := Z.arcs / 8) (δ := Z.arcs * (c / 8)) k (above.div β) (fun i m l m' n => by
      rw [Function.onFun, ← Divisor.push_translate, ← Divisor.push_translate, disjoint_iff, ← Divisor.push_inf, (Divisor.disjoint_def.2 fun u => ?_).eq_bot]
      · simp
      by_contra! z
      exact n (eq_of_mem_arc (Finset.mem_range.1 (Z.subset m)) (Finset.mem_range.1 (Z.subset m')) (key m (Divisor.apply_pos.2 z.1)).2.2 (key m' (Divisor.apply_pos.2 z.2)).2.2))
    (by positivity) (by positivity) (fun Y _ => by
      have := Z.balanced (PartialFieldEmb.ofLin (e.emb.comp j)).toPartialRankEmbedding Y
      have z i : (PartialFieldEmb.ofLin (e.emb.comp j)) (Z.mark i) = e.emb (j (X i)) := by simp [← hX]
      simp only [← z]; exact this.trans_eq (by ring))
    (by rw [Divisor.mass_push, mass, ← mul_div_assoc, le_div_iff₀ pm]; linarith [Z.card]) per
  rw [eq, Divisor.mass_push, mass, mul_right_comm, mul_div_cancel₀ _ pm.ne'] at hi
  dsimp only at hi; linarith

end Grand.Descent
