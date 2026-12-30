import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.Part01
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N N' : B.HDiv ka K} {φ f F u : Fam ka K k → Om}

theorem sum_range_shift_of_periodic (p : ℤ → Om) (e : ℕ) (h : ∀ d, p (d + e) = p d) (s : ℤ) : ∑ d ∈ Finset.range e, p (d + s) = ∑ d ∈ Finset.range e, p d := by
  have st : ∀ s : ℤ, ∑ d ∈ Finset.range e, p (d + (s + 1)) = ∑ d ∈ Finset.range e, p (d + s) := fun s => by
    have a := (Finset.sum_range_succ (fun d : ℕ => p (d + s)) e).symm.trans (Finset.sum_range_succ' _ e)
    simp only [add_comm (e : ℤ), h, Nat.cast_zero, zero_add, add_left_inj] at a
    rw [a]
    exact Finset.sum_congr rfl fun d _ => by congr 1; push_cast; ring
  induction s using Int.induction_on with
  | zero => simp
  | succ n ih => rw [st, ih]
  | pred n ih => rw [← st, ← ih]; simp

def PeriodPairingVanishes (e : ℕ) (u : Fam ka K k → Om) : Prop := ∃ N, IsLeftRightInvariantOfLevel ⊤ N u ∧ ∑ d ∈ Finset.range e, DegreeClassIntegral N d u = 0

theorem ad_of_onS {S : Finset (P ka K)} {h : Fam ka K k} (hh : IsSupportedOnPlaces₂ S h) : IsAdelicFamily h :=
  S.finite_toSet.subset fun V hV => by_contra fun e => hV (by rw [hh V e]; exact one_mem _)

theorem span_translates_apply_mul_eq_mul {S : Finset (P ka K)} (hf : f ∈ Submodule.span Om {f | ∃ h : Fam ka K k, IsSupportedOnPlaces₂ S h ∧ f = fun g => φ (g * h)})
    {y : Fam ka K k} {a : Om} (c : ∀ h, IsSupportedOnPlaces₂ S h → y * h = h * y) (e : ∀ g, IsAdelicFamily g → φ (g * y) = a * φ g) : ∀ g, IsAdelicFamily g → f (g * y) = a * f g := by
  intro g hg
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨h, hh, rfl⟩ := hf
    simp only [mul_assoc, c h hh]
    rw [← mul_assoc, e _ (adelic_mul hg (ad_of_onS hh))]
  | zero => simp
  | add f f' _ _ p q => simp [p, q, mul_add]
  | smul b f _ p => simp [p, mul_left_comm]

variable (g0 : G0) (fs : CuspFormsFiniteSupport) (lv : MassLevelChange) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {e : ℕ}
include g0 fr
theorem cuspForm_right_translate (h : IsCuspFormWithoutCentralCharacter N φ) {y} (ay : IsAdelicFamily y) : ∃ N', IsCuspFormWithoutCentralCharacter N' fun g => φ (g * y) := by
  obtain ⟨N', a, -, b⟩ := (((g0 ka K Om gen K0 om ψ k fr).2.2 N h.1).2.2.1 y ay).2
  refine ⟨N', h.1.trans a, fun g hg γ => ?_, fun g x hg hx => ?_, fun j a b g hg => ?_⟩
  · simp only [mul_assoc, h.2.1 _ (adelic_mul hg ay)]
  · simpa [mul_assoc] using h.2.2.1 _ _ (adelic_mul hg ay) (b x hx)
  · simpa only [mul_assoc] using h.2.2.2 j a b _ (adelic_mul hg ay)

include fs lv
theorem sum_itg_eq_zero_of_periodPairingVanishes (h : IsCuspFormWithoutCentralCharacter N' φ) (z : PeriodPairingVanishes e (φ * F)) (au : IsLeftRightInvariantOfLevel ⊤ N (φ * F)) : ∑ d ∈ Finset.range e, DegreeClassIntegral N d (φ * F) = 0 := by
  obtain ⟨M, am, z⟩ := z
  obtain ⟨a, ha, e1⟩ := exists_itg_add_level_eq_mul g0 fs fr lv h au am.1
  obtain ⟨b, -, e2⟩ := exists_itg_add_level_eq_mul g0 fs fr lv h am au.1
  refine (mul_eq_zero_iff_left ha).1 ?_
  rw [Finset.mul_sum]
  simp only [← e1, add_comm N M, e2, ← Finset.mul_sum, z, mul_zero]

theorem periodPairingVanishes_linear_combination (h : IsCuspFormWithoutCentralCharacter N' φ) (z : PeriodPairingVanishes e (φ * F)) (z' : PeriodPairingVanishes e (φ * f)) (a b : Om) (hu : ∀ g, IsAdelicFamily g → u g = a * F g + b * f g) :
    PeriodPairingVanishes e (φ * u) := by
  obtain ⟨M, am, -⟩ := id z
  obtain ⟨M', am', -⟩ := id z'
  have a1 : IsLeftRightInvariantOfLevel ⊤ (N' + (M + M')) (φ * F) := add_comm (M + M') N' ▸ au_top_add_level (au_top_add_level am am'.1) h.1
  have a2 : IsLeftRightInvariantOfLevel ⊤ (N' + (M + M')) (φ * f) := add_comm (M + M') N' ▸ add_comm M' M ▸ au_top_add_level (au_top_add_level am' am.1) h.1
  refine ⟨N' + (M + M'), ⟨a1.1, fun g hg γ hγ y hy => ?_⟩, ?_⟩
  · have p := a1.2 g hg γ hγ y hy
    have q := a2.2 g hg γ hγ y hy
    rw [Pi.mul_apply, Pi.mul_apply] at p q ⊢
    rw [hu g hg, hu _ (adelic_mul (adelic_mul ((g0 ka K Om gen K0 om ψ _ fr).2.1 γ).1 hg) (ad_of_forall_mem_Kx fun V => (hy V).1))]
    linear_combination a * p + b * q
  · have p := sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr h z a1
    have q := sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr h z' a2
    rw [mul_comm] at p q ⊢
    simp [degreeClassIntegral_linear_combination fs fr (cuspForm_level_add h (add_nonneg am.1 am'.1)) ![F, f] ![a, b] (φ := u) (by simpa using hu), Finset.sum_add_distrib, ← Finset.mul_sum, p, q]

theorem periodPairingVanishes_of_mem_span (h : IsCuspFormWithoutCentralCharacter N' φ) {s : Set (Fam ka K k → Om)} (hs : ∀ f ∈ s, PeriodPairingVanishes e (φ * f)) (hf : f ∈ Submodule.span Om s) : PeriodPairingVanishes e (φ * f) := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hs f hf
  | zero => exact ⟨0, ⟨le_rfl, by simp⟩, by simp [DegreeClassIntegral]⟩
  | add f f' _ _ p q => exact periodPairingVanishes_linear_combination g0 fs lv fr h p q 1 1 (by simp)
  | smul b f _ p => exact periodPairingVanishes_linear_combination g0 fs lv fr h p p b 0 (by simp)

theorem periodPairingVanishes_translate (m0 : M0) (h : IsCuspFormWithoutCentralCharacter N' φ) (pe : HasPeriodicDegreeIntegrals N e (φ * F)) (z : ∑ d ∈ Finset.range e, DegreeClassIntegral N d (φ * F) = 0) {y} (ay : IsAdelicFamily y) :
    PeriodPairingVanishes e fun g => (φ * F) (g * y) := by
  have := fr.2.2.1
  obtain ⟨-, au, pe⟩ := pe
  obtain ⟨g1, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, gS, gI⟩ := gN N au.1
  obtain ⟨M, a, -, b⟩ := (gS y ay).2
  obtain ⟨gJ', -, gS', gI'⟩ := gN M (au.1.trans a)
  obtain ⟨M', a', -, b'⟩ := (gS' y⁻¹ ((AdelicSubgroup ka K k).inv_mem ay)).2
  obtain ⟨gJ'', ri, -⟩ := gN M' ((au.1.trans a).trans a')
  obtain ⟨s, hs, -⟩ := (g1 y y ay ay).2.1
  have am : IsLeftRightInvariantOfLevel ⊤ M fun g => (φ * F) (g * y) := ⟨au.1.trans a, fun g hg γ hγ x hx => by
    simpa only [mul_assoc, mul_inv_cancel_left] using au.2 _ (adelic_mul hg ay) γ hγ _ (b x hx)⟩
  have le : AdelicCongruenceSubgroup k M ≤ MulAut.conj y • AdelicCongruenceSubgroup k N := fun x hx => Subgroup.mem_pointwise_smul_iff_inv_smul_mem.2 (by simpa using (gJ _).2 (b x ((gJ' x).1 hx)))
  have r2 : (AdelicCongruenceSubgroup k M).relIndex (MulAut.conj y • AdelicCongruenceSubgroup k N) ≠ 0 := fun e => by
    replace e := Subgroup.relIndex_eq_zero_of_le_left (H := MulAut.conj y • AdelicCongruenceSubgroup k M') (by
      rintro _ ⟨x, hx, rfl⟩
      simpa using (gJ' _).2 (b' x ((gJ'' x).1 hx))) e
    rw [Subgroup.relIndex_pointwise_smul] at e
    exact ri (Subgroup.relIndex_eq_zero_of_le_right (fun y hy => ((gN 0 le_rfl).1 y).2 fun V => cong_zero_of_mem_Kx ((gJ y).1 hy V).1) e)
  refine ⟨M, am, ?_⟩
  rw [← sum_range_shift_of_periodic (fun d => DegreeClassIntegral N d (φ * F)) e pe s] at z
  rw [← mul_zero ((AdelicCongruenceSubgroup k M).relIndex (MulAut.conj y • AdelicCongruenceSubgroup k N) : Om), ← z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have H := (m0 _ Om _ _ _ 0 (finiteSupport_degree_part_cusp_mul g0 fs fr h au (d + s))).2.2.2 1 y
  rw [map_one, one_smul] at H
  rw [(gI _ _ au).2, (gI' _ _ am).2, ← H.2, ← ((lv _ Om _ _ _ le r2 _).1 H.1).2]
  congr 1
  funext g
  rw [inv_one, one_mul, cut, cut]
  refine if_congr ⟨fun a => ⟨adelic_mul a.1 ay, isDeg_mul_add₂ a.2 hs⟩, fun a => ?_⟩ rfl rfl
  have := g1 _ _ a.1 ay
  simpa using And.intro this.1 (this.2.2 _ _ a.2 hs)
end PadicSections.G.FunctionFieldLanglands.B2
