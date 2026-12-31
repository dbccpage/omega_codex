import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FibrePart02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

private theorem move (completionFactA : Cnn) {I : Type} [Finite I] (a : PlaneConfiguration I) (x u v : PuncturedLine a)
    (h : ∀ w, ∃ g ∈ DiscretePathClasses x x, fw a g = w) (w : FreeGroup I) : ∃ g ∈ DiscretePathClasses u v, fw a g = w := by
  have := ((completionFactA I).2.2.2.2 a).1
  obtain ⟨p⟩ := PathConnectedSpace.joined u x
  obtain ⟨q⟩ := PathConnectedSpace.joined x v
  obtain ⟨g, hg, e⟩ := h ((fw a (discretePathClass q))⁻¹ * w * (fw a (discretePathClass p))⁻¹)
  exact ⟨discretePathClass q * (g * discretePathClass p), mul_mem_discretePathClasses ⟨q, rfl⟩ (mul_mem_discretePathClasses hg ⟨p, rfl⟩), by
    rw [map_mul, map_mul, e]; group⟩

private theorem real (hFrV : FrV) (completionFactA : Cnn) (hUBas : UBas) {I : Type} [Finite I] (a : PlaneConfiguration I)
    (c : I → ℕ) (n : ℕ) (hc : ∀ i, a.1 i = c i) (hn : ∀ i, c i < n) (u : PuncturedLine a) :
    ∀ w, ∃ g ∈ DiscretePathClasses u u, fw a g = w := by
  let y : PuncturedLine a := ⟨(n : ℝ), fun ⟨i, h⟩ => (hn i).ne (by rw [hc] at h; exact_mod_cast h)⟩
  refine move completionFactA a y u u fun w => ?_
  rw [← (hUBas _).1 y]
  change w ∈ (DiscreteFundamentalGroup y).map (fw a)
  have C : ∀ m : ℕ, m ≤ n → (xp a ((m - 1 / 2 : ℝ) : ℂ))⁻¹ * xp a (n : ℝ) ∈ (DiscreteFundamentalGroup y).map (fw a) :=
    fun m hm => by
      have : (m : ℝ) ≤ n := by exact_mod_cast hm
      obtain ⟨g, hg, e⟩ := exists_loop_freeWord_eq_prefixWord hFrV a (fun i => by simp [hc]) y (m - 1 / 2) n rfl
        (by linarith) fun i h => by
          rw [hc, Complex.natCast_re] at h
          have : (2 * c i + 1 : ℝ) = 2 * m := by linarith
          have : 2 * c i + 1 = 2 * m := by exact_mod_cast this
          omega
      exact ⟨g, Subgroup.subset_closure hg, e⟩
  have lt : ∀ k (m : ℕ), lx (a.1 k) < lx ((m - 1 / 2 : ℝ) : ℂ) ↔ c k < m := fun k m => by
    rw [lex_lt_lex_iff, hc, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [lt_irrefl, and_false, or_false]
    constructor
    · intro h
      have : (c k : ℝ) < m := by linarith
      exact_mod_cast this
    · intro h
      have : (c k + 1 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  induction w using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => exact one_mem _
  | of i =>
    have := mul_mem (C (c i) (hn i).le) (inv_mem (C (c i + 1) (hn i)))
    rw [prefixWord_eq_mul_of a (((c i : ℕ) - 1 / 2 : ℝ) : ℂ) (((c i + 1 : ℕ) - 1 / 2 : ℝ) : ℂ) i (fun k hk => by
      have : c k ≠ c i := fun e => hk (a.2 (by rw [hc, hc, e]))
      rw [lt, lt]; omega) (by rw [lt]; omega) (by rw [lt]; omega)] at this
    convert this using 1
    group
  | inv_of i h => exact inv_mem h
  | mul _ _ h k => exact mul_mem h k

theorem fibre_free_discrete_of (hFrB : FrB) (hFrV : FrV) (braidThirdLemma : BraidGroupFact3) (discreteFibrationVariant_holds : DiscreteFibrationVariant) (completionFactA : Cnn) (hFrC : FrC) (hHol : Hol) (hRk : BraidGroupFact1) (hUBas : UBas) :
    FreenessFact2 := by
  intro I _ a u v
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let e' : Option I ≃ Fin (n + 1) := e.optionCongr.trans (finSuccEquiv n).symm
  have inj : ∀ (a : PlaneConfiguration I) (u v : PuncturedLine a), ∀ g ∈ DiscretePathClasses u v, ∀ h ∈ DiscretePathClasses u v,
      FreeGroup.lift (fun i => xl n (rk e a i)) (fw a g) =
        FreeGroup.lift (fun i => xl n (rk e a i)) (fw a h) → g = h := fun a u v g hg h hh q => by
    have F := discreteFibrationVariant_holds I a u v
    refine F.2.1 hg hh ((braidThirdLemma _ n e' _ _).2.1 (F.1 hg).1 (F.1 hh).1 ?_)
    rw [hFrB I n e e' a u v g hg _ _ rfl rfl, hFrB I n e e' a u v h hh _ _ rfl rfl, q]
  refine ⟨mapsTo_univ _ _, fun g hg h hh q => inj a u v g hg h hh (by rw [q]),
    fun w _ => move completionFactA a u u v (fun w => ?_) w⟩
  have ho := (hRk _ _ e' (lineToConf a u)).1
  have fb := fun g hg => hFrB I n e e' a u u g hg _ _ rfl rfl
  obtain ⟨o, oe⟩ : ∃ o, rk e' (lineToConf a u) = o := ⟨_, rfl⟩
  rw [oe] at ho fb
  have oi : ∀ s t, (((o s).1 : ℕ) : ℂ) = ((o t).1 : ℕ) → s = t := fun s t h =>
    o.injective (Fin.ext (by exact_mod_cast h))
  let b : PlaneConfiguration I := ⟨fun i => ((o (some i)).1 : ℕ), fun i j h => Option.some.inj (oi _ _ h)⟩
  let x : PuncturedLine b := ⟨((o none).1 : ℕ), fun ⟨i, h⟩ => by cases oi _ _ h⟩
  have hb : IsRk (lineToConf b x) o := fun s t => by
    have : ∀ s, (lineToConf b x).1 s = ((o s).1 : ℕ) := fun s => by cases s <;> rfl
    rw [this, this, lex_lt_lex_iff]
    simp
  have r1 : rk e' (lineToConf b x) = o := ((hRk _ _ e' _).2 _ hb).symm
  have r2 : rk e b = rk e a := (hRk _ _ e a).2 _ fun i j =>
    ((hRk _ _ e b).1 i j).trans ((hb (some i) (some j)).symm.trans (ho _ _))
  have on := real hFrV completionFactA hUBas b (fun i => (o (some i)).1) (n + 1) (fun _ => rfl)
    (fun i => (o _).2) x
  obtain ⟨τ, hτ, t1⟩ := (braidThirdLemma _ n e' (lineToConf b x) (lineToConf a u)).2.2
    (show (1 : Br n) ∈ _ from by
      change braidPermutation n 1 = _
      rw [map_one, mo, r1, oe, Equiv.symm_trans_self]; rfl)
  obtain ⟨g0, h0, rfl⟩ := on w
  obtain ⟨m1, m2⟩ := (discreteFibrationVariant_holds I b x x).1 h0
  obtain ⟨g, hg, q⟩ := (discreteFibrationVariant_holds I a u u).2.2 (show τ * (umap (lineToConf b) g0 * τ⁻¹) ∈ _ from
    ⟨mul_mem_discretePathClasses hτ (mul_mem_discretePathClasses m1 (inv_mem_discretePathClasses hτ)), by
      rw [map_mul, map_mul, m2, one_mul, map_inv, mul_inv_cancel]⟩)
  refine ⟨g, hg, ?_⟩
  obtain ⟨g1, h1, e1⟩ := on (fw a g)
  rw [← e1, inj b x x g1 h1 g0 h0]
  have k := fb g hg
  rw [q, map_mul, map_mul, map_inv, t1, hFrB I n e e' b x x g0 h0 _ _ rfl rfl, r1, one_mul,
    inv_one, mul_one, mul_left_inj, mul_right_inj] at k
  rw [k, e1, r2]

end PadicSections.GrothendieckTeichmullerTheory.T
