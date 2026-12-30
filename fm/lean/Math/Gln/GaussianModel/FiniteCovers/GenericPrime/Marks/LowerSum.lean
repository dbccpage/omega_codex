import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.MeanOfCopies
import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.TopBox
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Induction

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Cost Real Set Plane.Band
open Cost.Marks (dim dim_pos DigitLevel value form Rounds Ready Ladder marks toW cellIn_flag)
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {T : Target P} {G : Gauss P.c.C}
  [Fact (G.sites ⊆ P.sitesᶜ)] {a n n₀ t k : ℕ} {S : Finset Nat.Primes} {x c c₀ c₁ ε R : ℝ} {ζ : Z → ℂ}

theorem exists_start (d : ℕ) (sc : T.Scale x) (ladder : Ladder G T a t n₀ c₀ ε) (st : Stepwise ζ) (r : ∀ z ∈ T.zone R, Rounds a k n (T.χ z) (ζ z))
    (top : ∀ M : Model G (DigitLevel a n), ∃ (Y : T.B.BandFlag) (y : Z → L.SubspaceFlag), T.FunctionalBoundedBy c₁ Y ∧ Y.LawSupportedIn (Icc (-c₁) c₁) ∧
      T.Imitates x R (fun z => box M t (ζ z)) Y ∧ CellIn P.IsSubspaceOfW y ∧ d2 Y (T.B.cells y) ≤ ε ∧
        ∀ z, T.B.ψ z ≠ 0 → Fits P S 1 ε (y z) fun ω => box M t (ζ (z * (P.θ ω)⁻¹)))
    (ne : S.Nonempty) (inside : ∀ q ∈ S, log q + 1 ≤ R ∧ ∀ᵐ v ∂placesOver P.D q, P.θ (q, v) ∈ T.H) (wide : 1 ≤ R) (mem : ε ∈ Icc 0 1)
    (lc : c₀ ≤ c ∧ √(dim a) * (|c₁| + 1) ≤ c ∧ 2 ≤ c) (lt : c ≤ t ^ 2) (lx : t ^ 2 ≤ x) (lk : x ≤ 2 ^ k) (pt : 0 < t)
    (le : 100 * (k + 1) ≤ n₀ ∧ t ≤ 2 * n₀ ∧ 2 * n₀ ≤ n) (long : 2 * (4 * carryEntropy a 2 + 2 * carryEntropy a 4) ≤ ε ^ 2 * t) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (m : _) (M : Model G (States Ω a n n₀ d)) (X : _),
      Ready T M (rungs n d m) x (c + c) (t ^ 2 + t ^ 2 + 1) X ∧ ‖X‖ ≤ c + c ∧ Follows S (5 * (ε + √(dim a) * ε) + ε) X
        fun z ω => (√t)⁻¹ • M.flag fun s => both t (T.χ z) (T.χ (P.θ ω)) (m.get s.1.1 ()) (s.1.2 ()) := by
  obtain ⟨Ω, _, _, M₀, m, Y₀, uses, cheap, size, firm, near⟩ := ladder Unit
  obtain ⟨M, rfl⟩ := M₀.exists_extend (Lens.fst.trans .fst : Lens (States Ω a n n₀ d) Ω)
  have zone {z} (o : T.B.ψ z ≠ 0) : z ∈ T.zone R := (Cost.Marks.mem_target o).imp_right (·.trans wide)
  have near := near k (by omega) ζ st fun z o => (r z (zone o)).mono (by omega)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at near
  have cell := cellIn_flag (P := P) st (M.restrict (Lens.fst.trans .fst)) (√t)⁻¹ fun ζ s => marks t ζ (m.get s)
  obtain ⟨Y₁, y, obj56, scores, imitates, fit⟩ := top (M.restrict ((Lens.fst.trans .snd).trans (.apply ())))
  have size' : Size (|c₁| + 1) Y₁ := .size_of_lawSupportedIn (by simp) (by positivity) (Filter.Eventually.mono scores fun s h => by grind)
  have d1 : (1 : ℝ) ≤ dim a := mod_cast dim_pos a
  have t1 : (1 : ℝ) ≤ t := mod_cast pt
  have r₀ : Ready T M (rungs n d m) x c (t ^ 2) Y₀ := .of_stable_chain sc uses (cheap.mono lc.1) size firm ⟨lt.trans lx, lx⟩ (by linarith [lc.2.2])
    (fun _ _ _ => rfl) id (fun _ => 0) (by simp) fun q => by simp only [pow_zero, one_smul]; rfl
  have r₁ := ((Ready.of_imitates (M := M) (ζ := ζ) (c := (√(dim a * t))⁻¹) (rungs n d m) imitates obj56 size' (by simp)
    (fun z h => ⟨r z h, congrArg _ (M.flag_congr (k := fun s => words (2 ^ t) (monom (ζ z)⁻¹ * value (s.1.2 ()))) fun _ _ => by
      simp [funext_iff, Cost.Marks.box, Cost.Marks.word, words, word, rungs, Unique.forall_iff])⟩) wide (by positivity)
    (by rw [Fintype.card_unit, Nat.cast_one, mul_one, inv_pow, sq_sqrt (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith))
    ⟨by linarith [sc.two_le], lk⟩ le).smul (sqrt_nonneg (dim a))).mono sc (c' := c)
      (le_trans (by gcongr; linarith [le_abs_self c₁]) lc.2.1) (lc.2.1.trans lt)
  refine ⟨Ω, ‹_›, ‹_›, m, M, _, r₀.add sc r₁ ⟨lt.trans lx, lx, lt.trans lx, lx⟩,
    (GaussianFoundations.Flag.norm_add_le ..).trans (add_le_add ?_ ((size'.smul (sqrt_nonneg _)).norm_le.trans lc.2.1)),
    ((Follows.const ne cell near).add (Follows.smul ⟨y, fit.1, (Tests.dist_le_d2 (by simp) _ _).trans fit.2.1, fit.2.2⟩ (sqrt_nonneg _))).congr mem.1 (fun _ _ => M.constW_flag _ _) fun z o q hq => ?_⟩
  · have := (T.B.fibred.norm_cellFlag (toW cell)).trans_le (meanOver_le (c := 1) T.B.profile T.B.pos (cell.1.comp (‖·‖ ^ 2)) (.of_forall fun z _ => by
      rw [GaussianFoundations.Flag.norm_smul _ (by positivity), Model.norm_flag, mul_pow, inv_pow, sq_sqrt (by simp), sq_sqrt (ent_nonneg _)]
      exact inv_mul_le_one_of_le₀ ((ent_le_card _).trans (by rw [Cost.Marks.logb_words]; simp)) (by simp)))
    have one := abs_le_one_iff_mul_self_le_one.2 ((sq _).symm.trans_le this)
    linarith [(abs_le.1 ((abs_norm_sub_le _ _).trans near)).2, (abs_le.1 one).2, mem.2, lc.2.2]
  filter_upwards [(inside q hq).2] with v h
  have r' := r (z * (P.θ (q, v))⁻¹) ⟨mul_mem (zone o).1 (inv_mem h), by
    have := (Cost.Marks.mem_target o).2; have := (inside q hq).1; have := log_natCast_nonneg q
    simp only [Z.pos_mul, Z.pos_inv, P.pos_θ]; grind⟩
  rw [show T.χ (z * (P.θ (q, v))⁻¹) = T.χ z / T.χ (P.θ (q, v)) by
    rw [eq_div_iff (Cost.Marks.chi_ne h), ← T.mul _ (mul_mem (zone o).1 (inv_mem h)), inv_mul_cancel_right]] at r'
  refine le_of_eq_of_le (congrArg (d2 · _) ?_) (Cost.Marks.d2_gap M (gap_both (t := t) ((r z (zone o)).mono (by omega : n₀ ≤ n)) r' (by omega) (by omega)
    (fun s : States Ω a n n₀ d => m.get s.1.1 ()) (·.1.2 ())) mem.1 long)
  rw [box, GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), sqrt_mul (by simp), mul_inv, mul_inv_cancel_left₀ (by positivity),
    ← GaussianFoundations.Flag.smul_add (h := by positivity)]
  refine congrArg _ (((M.restrict .fst).flag_add_of_info (info_fst_snd (fun s => marks t (ζ z) (m.get s))
    fun s : Unit → DigitLevel a n => words (2 ^ t) (monom (ζ (z * (P.θ (q, v))⁻¹))⁻¹ * value (s ())))).trans ?_)
  rw [M.flag_restrict]
  exact M.flag_congr fun _ _ => by simp [funext_iff, marks, Cost.Marks.word, word, Unique.forall_iff]

end FiniteCoverTheory.Generic.Marks
