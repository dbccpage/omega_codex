import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.MeanOfCopies
import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.LevelRemoval
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Transfer

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Cost Real Set Plane.Band Filter
open Cost.Marks (DigitLevel value form form_origin Below adds get_adds controlledGate NearlyFixedByThinTranslations shift remove d2_unit)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) (G : Gauss P.c.C)
  [Fact (G.sites ⊆ P.sitesᶜ)] (a : ℕ)

def TopRungConclusion (S : Finset Nat.Primes) (t t' n : ℕ) (c ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (M : Model G Ω) (l : Lens Ω (Unit → DigitLevel a n)) (n₀ : ℕ) (x : Ω → DigitLevel a n₀) (Y : T.B.BandFlag),
    (∀ v s, x (l.set v s) = x s) ∧ NearlyFixedByThinTranslations T M l Y ∧ T.FunctionalBoundedBy c Y ∧ ‖Y‖ ≤ c ∧ Follows S ε Y (goal T M t t' x (l.get · ()))

theorem finish [P.HasInfinity] : ∃ C ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ {S t t' c ε δ}, TopRungConclusion T G a S t t' n c ε → S.Nonempty → 1 ≤ c → t ≤ n →
    (∀ q ∈ S, Below n ((q : ℝ) ^ a)) → 0 ≤ δ → 49 * (2 + carryEntropy 0 2 + carryEntropy 0 2) ≤ δ ^ 2 * t' →
    ∀ {A : Type} [Fintype A] [Nonempty A] (M : Model G A) (φ : A → Z → ℝ), Fintype.card A ≤ 2 ^ n ^ 2 → (∀ s, T.IsPolynomial a (2 ^ n) (-φ s ·)) →
      (∀ z, T.B.ψ z ≠ 0 → ∀ q ∈ S, t ≤ ent (fun s => word (2 ^ t) ((q : ℝ) ^ a * φ s z)) + 2) →
      ∃ Y, T.FunctionalBoundedBy (C * c) Y ∧ ‖Y‖ ≤ C * c ∧ Follows S (25 * ε + δ) Y fun z ω => (√t')⁻¹ • M.flag fun s => word (2 ^ t) ((ω.1 : ℝ) ^ a * φ s z) := by
  obtain ⟨C, pC, transfer⟩ := Cost.Marks.transfer G T a
  obtain ⟨B, centre⟩ := exists_centres Z
  refine ⟨1 + C, by linarith, ?_⟩
  filter_upwards [transfer, eventually_ge_atTop (B + 200)] with n transfer big
  rintro S t t' c ε δ ⟨Ω, _, _, M', l, n₀, x, Y, low, firm, cheap, norm, f⟩ ne one lt size p long A _ _ M φ card poly full
  obtain ⟨N, rfl⟩ := M'.exists_extend (Lens.fst (B := A))
  obtain ⟨r, fine, near⟩ := centre 2 (162 * n)
  let k (z : Z) (s : A) (_ : Unit) := ⌊2 ^ (200 * n : ℤ) * -φ s z⌋
  have err (z) (o : T.B.ψ z ≠ 0) (s i) : Below (-160 * n) (2 ^ (-200 * n : ℤ) * k (r z) s i - -φ s z) := by
    have m := (Cost.Marks.mem_target o).2
    have near := near z (by push_cast; linarith)
    have := (Z.abs_pos_sub_le _ _).trans (near.trans (pow_le_one₀ (by norm_num) (by norm_num)))
    have lip : Below (-161 * n) (-φ s (r z) - -φ s z) := ⟨((poly s).lipschitz _ _ (by linarith [abs_sub_abs_le_abs_sub (Z.pos (r z)) (Z.pos z)])
      (by linarith)).trans (by grw [near, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← Cost.Marks.two_add]; exact Cost.Marks.two_le_two)⟩
    refine (lip.sub ((Below.zpow (-200 * n)).mul (.floor (2 ^ (200 * n : ℤ) * -φ s (r z))))).congr ?_
    have : (2 : ℝ) ^ (-200 * n : ℤ) * 2 ^ (200 * n : ℤ) = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
    linear_combination -φ s (r z) * this
  have cheap := transfer (φ := fun s _ z => -φ s z) ((fine.comp k).mono (by simp) (by norm_cast; nlinarith)) firm cheap norm one (by simpa)
    (fun s _ => poly s) err
  let g := shift N (adds l) (P := P) ((fine.1.comp k).comp fun k s i => Pi.single origin (k s i))
  have const {y : L.SubspaceFlag} (h : y.In P.ConstW) : Follows S 0 (T.B.cells fun _ => y) fun _ _ => y := .const ne (.const h) (by simp)
  have last : Follows S (5 * (5 * (ε + 0) + 0) + δ) (remove (√t')⁻¹ N (g • Y))
      fun z ω => (√t')⁻¹ • (N.restrict .snd).flag fun s => word (2 ^ t) ((ω.1 : ℝ) ^ a * φ s z) := by
    refine (((f.gate g).add (const (N.constW_flag Prod.fst _))).add (const (N.constW_neg Prod.snd _))).congr p
      (fun _ _ => Model.constW_flag _ _ _) fun z o q mem => .of_forall fun v => ?_
    have e₁ : N.flag Prod.fst = (N.restrict .fst).total 1 := (N.restrict .fst).flag_of_injective Function.injective_id
    have e₂ : N.neg Prod.snd = (N.restrict .fst).total (-1) := by
      rw [← Model.neg_const _ (), N.neg_restrict]; exact N.neg_congr (by simp)
    have e (s : Ω × A) : Lens.fst.get ((controlledGate fun s => adds l fun i => Pi.single origin (k (r z) s i)).symm s) =
        adds l (fun i => Pi.single origin (-k (r z) s.2 i)) s.1 := by
      simp only [Pi.single_neg]; exact (Equiv.congr_fun (AddChar.map_neg_eq_inv (adds l) _) _).symm
    rw [Cost.Marks.shift_apply, goal, aut_smul, N.flag_restrict .fst, N.gate_smul_flag_eq_flag_comp_symm, ← GaussianFoundations.Flag.smul_add (h := by positivity),
      ← GaussianFoundations.Flag.smul_add (h := by positivity), e₁, e₂]
    refine d2_unit (d2_remove (b := 2 + carryEntropy 0 2) N (y := fun s => (q : ℝ) ^ a * total (T.χ z) (x s) (l.get s ()))
      (le_add_of_nonneg_of_le zero_le_two (ent_word_of_close 0 fun s => ?_)) ?_) (by norm_num) p (by linarith)
    · obtain ⟨i, h⟩ := form_origin (T.χ z) (l.get s.1 ()) (-k (r z) s.2 ())
      refine ⟨q ^ a * i, le_of_eq_of_le (congrArg abs ?_) (norm_le_unit ((size q mem).mul (err z o s.2 ()).neg) t)⟩
      rw [e, total, get_adds, h, Cost.Marks.adds_apply, low, total]; push_cast; ring
    · rw [Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two]; linarith [full z o q mem, carryEntropy_nonneg 0 zero_le_two]
  obtain ⟨τ, mem, conj⟩ := Cost.Marks.exists_conj (P := P) (N.restrict .snd) M
  let h : P.Gates := ⟨fun _ => τ, .const τ, fun _ => mem⟩
  refine ⟨h • remove (√t')⁻¹ N (g • Y), ((Cost.Marks.bounded_remove_register N cheap).bounded_smul_of_gate_const fun _ _ => rfl).mono (by linarith), ?_, ?_⟩
  · grw [norm_gate_smul, Cost.Marks.norm_remove N (by positivity), norm_gate_smul]; nlinarith
  · simpa only [h, aut_smul, conj] using (last.gate h).mono (ε' := 25 * ε + δ) (by linarith)

end FiniteCoverTheory.Generic.Marks
