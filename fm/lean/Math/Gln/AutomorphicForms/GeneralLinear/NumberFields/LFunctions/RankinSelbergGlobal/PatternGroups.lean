import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.CharacterMeans

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Patterns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top GeneralLinearForms.Growth.RootExchange₄

section
variable {R : Type} [CommRing R] {M m : ℕ} {E F D : ℕ → ℕ → Prop} {u f : GL (Fin M) R} {Z : Matrix (Fin M) (Fin M) R}
structure IsEntryPattern (E : ℕ → ℕ → Prop) : Prop where
  tr a b c : E a b → E b c → E a c
  pos : ∃ p : ℕ → ℕ, ∀ a b, E a b → p a < p b
structure IsPatternIdeal (E F : ℕ → ℕ → Prop) : Prop where
  le a b : F a b → E a b
  l a b c : E a b → F b c → F a c
  r a b c : F a b → E b c → F a c
theorem IsEntryPattern.of_ideal₂ (h : IsEntryPattern E) (i : IsPatternIdeal E F) : IsEntryPattern F := ⟨fun _ _ _ x y => i.l _ _ _ (i.le _ _ x) y, h.pos.imp fun _ e a b x => e a b (i.le _ _ x)⟩
theorem IsEntryPattern.self (h : IsEntryPattern E) : IsPatternIdeal E E := ⟨fun _ _ => id, h.tr, h.tr⟩
theorem supportedOn_neg₂ (h : HasEntriesSupportedIn E Z) : HasEntriesSupportedIn E (-Z) := fun a b c => by simp [h a b c]
variable (R M) in
def grp (E : ℕ → ℕ → Prop) : Subgroup (GL (Fin M) R) := .closure {u | HasEntriesSupportedIn E (u.val - 1)}
theorem to_grp (h : HasEntriesSupportedIn E (u.val - 1)) : u ∈ grp R M E := Subgroup.subset_closure h
theorem grp_mono (h : ∀ a b : Fin M, F a b → E a b) : grp R M F ≤ grp R M E := Subgroup.closure_mono fun _ s a b c => s a b fun d => c (h a b d)
theorem IsEntryPattern.mem (h : IsEntryPattern E) (hu : u ∈ grp R M E) : HasEntriesSupportedIn E (u.val - 1) := by
  induction hu using Subgroup.closure_induction with
  | mem _ s => exact s
  | one => intro a b _; simp
  | mul x y _ _ s t =>
    rw [Units.val_mul, show x.val * y.val - 1 = (x.val - 1) * (y.val - 1) + (x.val - 1) + (y.val - 1) by noncomm_ring]
    exact ((s.mul t h.tr).add s).add t
  | inv x _ s =>
    obtain ⟨p, hp⟩ := h.pos
    have : IsTrans (Fin M) fun c a => E a c := ⟨fun _ _ _ x y => h.tr _ _ _ y x⟩
    have : Std.Irrefl fun c a : Fin M => E a c := ⟨fun a x => lt_irrefl _ (hp _ _ x)⟩
    intro a b
    induction a using (Finite.wellFounded_of_trans_of_irrefl fun c a : Fin M => E a c).induction with
    | _ a ih =>
      intro c
      rw [show x⁻¹.val - 1 = -(x.val - 1) - (x.val - 1) * (x⁻¹.val - 1) by simp only [mul_sub, sub_mul, Units.mul_inv]; noncomm_ring, Matrix.sub_apply, supportedOn_neg₂ s a b c,
        mul_apply, Finset.sum_eq_zero, sub_zero]
      intro d _
      by_cases e : E a d
      · rw [ih d e fun y => c (h.tr _ _ _ e y), mul_zero]
      · rw [s a d e, zero_mul]
theorem patternElement_mem_patternGroup (e : IsSquareZeroPattern D) (h : HasEntriesSupportedIn D Z) (le : ∀ a b, D a b → E a b) : el Z ∈ grp R M E := to_grp (by rw [onePlus_val (h.zero h e), add_sub_cancel_left]; exact h.mono le)
theorem IsEntryPattern.cj (h : IsEntryPattern E) (i : IsPatternIdeal E F) (l : ∀ a b c, E a b → D b c → F a c) (r : ∀ a b c, D a b → E b c → F a c) (hu : u ∈ grp R M E) (s : HasEntriesSupportedIn D Z) :
    HasEntriesSupportedIn F (u.val * Z * u⁻¹.val - Z) := by
  have a := h.mem hu
  have b := h.mem (inv_mem hu)
  rw [show u.val * Z * u⁻¹.val - Z = (u.val - 1) * Z * (u⁻¹.val - 1) + (u.val - 1) * Z + Z * (u⁻¹.val - 1) by noncomm_ring]
  exact (((a.mul s l).mul b i.r).add (a.mul s l)).add (s.mul b r)
theorem IsEntryPattern.normal (h : IsEntryPattern E) (i : IsPatternIdeal E F) : ∀ u ∈ grp R M E, ∀ f ∈ grp R M F, u * f * u⁻¹ ∈ grp R M F := fun u hu f hf => to_grp (by
  have a := (h.of_ideal₂ i).mem hf
  have := (h.cj i i.l i.r hu a).add a
  rwa [sub_add_cancel, mul_sub, sub_mul, mul_one, Units.mul_inv] at this)
theorem IsEntryPattern.comm (h : IsEntryPattern E) (i : IsPatternIdeal E F) (e : IsSquareZeroPattern D) (le : ∀ a b, D a b → E a b) (l : ∀ a b c, E a b → D b c → F a c) (r : ∀ a b c, D a b → E b c → F a c)
    (hu : u ∈ grp R M E) (s : HasEntriesSupportedIn D Z) : u * el Z * u⁻¹ * (el Z)⁻¹ ∈ grp R M F := to_grp (by
  have a := h.cj i l r hu s
  have z := s.zero s e
  convert a.add (supportedOn_neg₂ (a.mul (s.mono le) i.r)) using 1
  simp only [Units.val_mul, onePlus_val z, show (el Z)⁻¹.val = 1 - Z from onePlus_inv z, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, Units.mul_inv, z]
  abel)
theorem IsEntryPattern.gen (h : IsEntryPattern E) (i : IsPatternIdeal E F) (e : IsSquareZeroPattern D) (le : ∀ a b, D a b → E a b) (c : ∀ a b, E a b → F a b ∨ D a b) (hu : u ∈ grp R M E) :
    ∃ x, u * (el (maskedMatrix D x))⁻¹ ∈ grp R M F := by
  refine ⟨fun p => (u.val - 1) p.1 p.2, to_grp ?_⟩
  have a := h.mem hu
  generalize hZ : maskedMatrix D (fun p => (u.val - 1) p.1 p.2) = Z
  have s : HasEntriesSupportedIn D Z := hZ ▸ supported_mask _ _
  rw [Units.val_mul, show (el Z)⁻¹.val = 1 - Z from onePlus_inv (s.zero s e), show u.val * (1 - Z) - 1 = u.val - 1 - Z + -((u.val - 1) * Z) by noncomm_ring]
  refine HasEntriesSupportedIn.add (fun a' b' n => ?_) (supportedOn_neg₂ (a.mul s fun x y z p q => (c _ _ p).elim (fun p => i.r _ _ _ p (le _ _ q)) fun p => (e _ _ _ p q).elim))
  rw [← hZ, Matrix.sub_apply, maskedMatrix, of_apply]
  split_ifs with d
  · exact sub_self _
  · rw [a _ _ fun p => (c _ _ p).elim n d, sub_zero]
theorem sup_eq (u : GL (Fin M) R) : sup m u = ∑ a : Fin M, ∑ b : Fin M, if m ≤ a.val ∧ a.val + 1 = b.val then (u.val - 1) a b else 0 := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [Matrix.sub_apply, one_apply_ne (fun e => by omega), sub_zero]
  · rfl
theorem IsEntryPattern.sup_mul (h : IsEntryPattern E) (s : ∀ a c, m ≤ a → E a c → E c (a + 1) → False) (hu : u ∈ grp R M E) (hf : f ∈ grp R M E) : sup m (u * f) = sup m u + sup m f := by
  have := (h.mem hu).mul (F := fun a b => ¬(m ≤ a ∧ a + 1 = b)) (h.mem hf) fun a b c x y z => s a b z.1 x (z.2 ▸ y)
  simp only [sup_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Units.val_mul, show u.val * f.val - 1 = (u.val - 1) * (f.val - 1) + (u.val - 1) + (f.val - 1) by noncomm_ring]
  split_ifs with e
  · rw [Matrix.add_apply, Matrix.add_apply, this a b (not_not.2 e), zero_add]
  · simp
theorem superdiagonalSum_patternElement_eq_entry (e : IsSquareZeroPattern D) (s : HasEntriesSupportedIn D Z) (a b : Fin M) (h : m ≤ a.val ∧ a.val + 1 = b.val) (o : ∀ c, m ≤ c → D c (c + 1) → c = a) : sup m (el Z) = Z a b := by
  rw [sup_eq, onePlus_val (s.zero s e), add_sub_cancel_left, Finset.sum_eq_single a _ (by simp), Finset.sum_eq_single b _ (by simp), if_pos h]
  · exact fun c _ d => if_neg fun x => d (Fin.ext (by omega))
  · refine fun c _ d => Finset.sum_eq_zero fun c' _ => ?_
    split_ifs with x
    exacts [s _ _ fun y => d (Fin.ext (o _ x.1 (x.2 ▸ y))), rfl]
theorem superdiagonalSum_patternElement_eq_zero (e : IsSquareZeroPattern D) (s : HasEntriesSupportedIn D Z) (o : ∀ c, m ≤ c → ¬D c (c + 1)) : sup m (el Z) = 0 := by
  rw [sup_eq, onePlus_val (s.zero s e), add_sub_cancel_left]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
  split_ifs with x
  exacts [s _ _ fun y => o _ x.1 (x.2 ▸ y), rfl]
end

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {M : ℕ} {E F : ℕ → ℕ → Prop} {χ : G k M → ℂ}
structure Good (U V : Subgroup (G k M)) (χ : G k M → ℂ) (L : AdelicBoundedContinuous k M →L[ℂ] AdelicBoundedContinuous k M) : Prop where
  nrm φ : ‖L φ‖ ≤ ‖φ‖
  rt y φ g : L (RightTranslationOperator₂ y φ) g = L φ (g * y)
  mean (φ : AdelicBoundedContinuous k M) : Mean V χ φ (L φ)
  eqv (φ : AdelicBoundedContinuous k M) : IsInvariantRationalUnipotentFromRow M φ → Eqv V χ (L φ)
  fix (φ : AdelicBoundedContinuous k M) : IsInvariantRationalUnipotentFromRow M φ → ∀ γ g, rat γ ∈ U → L φ (rat γ * g) = L φ g
  uniq (φ : AdelicBoundedContinuous k M) : IsInvariantRationalUnipotentFromRow M φ → ∀ T : Law k M, (∀ x, T.a x ∈ U) → Eqv U χ (T.app χ φ) → T.app χ (L φ) = T.app χ φ
theorem Good.eq {U L φ'} (h : Good U U χ L) (c : IsUnitaryCharacterOn₂ U χ) {φ : AdelicBoundedContinuous k M} (i : IsInvariantRationalUnipotentFromRow M φ) (a : Mean U χ φ φ') (b : Eqv U χ φ') : φ' = L φ := by
  obtain ⟨T, t, rfl⟩ := a
  rw [← h.uniq φ i T t b, app_eqv c (h.eqv φ i) t]
theorem IsUnitaryCharacterOn₂.mono {U V : Subgroup (G k M)} (h : IsUnitaryCharacterOn₂ U χ) (e : V ≤ U) : IsUnitaryCharacterOn₂ V χ := ⟨h.cont, h.nrm, fun _ a _ b => h.mul _ (e a) _ (e b)⟩
omit [AdeleTopologyProperties k] in
theorem el_map_algebraMap_eq_rat {Z : Matrix (Fin M) (Fin M) k} (h : Z * Z = 0) : el (Z.map (algebraMap k (Ad k))) = rat (el Z) := (onePlus_map _ h).symm

theorem chain (h : IsEntryPattern E) (c : IsUnitaryCharacterOn₂ (grp _ M E) χ) (hr : ∀ γ, χ (rat γ) = 1) (F : Finset (ℕ × ℕ)) :
    IsPatternIdeal E (fun a b => (a, b) ∈ F) → ∃ L, Good (grp _ M E) (grp _ M fun a b => (a, b) ∈ F) χ L := by
  induction F using Finset.strongInduction with
  | _ F ih =>
  intro i
  rcases F.eq_empty_or_nonempty with rfl | ne
  · refine ⟨.id _ _, fun _ => le_rfl, fun _ _ _ => rfl, fun _ => .refl c, fun φ _ u hu g => ?_, fun φ a γ g _ => a γ g ((reductionTheory_matrix_holds k M).z0 γ).2.2.2.2.1, fun _ _ _ _ _ => rfl⟩
    obtain rfl : u = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun a b => (h.of_ideal₂ i).mem hu a b (by simp)))
    rw [c.one, one_mul, one_mul]
  obtain ⟨p, hp⟩ := h.pos
  obtain ⟨α, hα, mn⟩ := F.exists_min_image (fun x => (p x.2 : ℤ) - p x.1) ne
  have l : ∀ a b c, E a b → (b, c) ∈ F → (a, c) ∈ F.erase α := fun a b c x y => Finset.mem_erase.2 ⟨by
    rintro rfl; have := mn _ y; have := hp _ _ x; simp only at *; omega, i.l _ _ _ x y⟩
  have r : ∀ a b c, (a, b) ∈ F → E b c → (a, c) ∈ F.erase α := fun a b c x y => Finset.mem_erase.2 ⟨by
    rintro rfl; have := mn _ x; have := hp _ _ y; simp only at *; omega, i.r _ _ _ x y⟩
  have i' : IsPatternIdeal E fun a b => (a, b) ∈ F.erase α := ⟨fun a b x => i.le _ _ (Finset.mem_of_mem_erase x), fun _ _ _ x y => l _ _ _ x (Finset.mem_of_mem_erase y),
    fun _ _ _ x y => r _ _ _ (Finset.mem_of_mem_erase x) y⟩
  obtain ⟨L, hL⟩ := ih _ (Finset.erase_ssubset hα) i'
  have dF : ∀ a b, (a, b) = α → (a, b) ∈ F := fun _ _ e => e ▸ hα
  have ab : IsSquareZeroPattern fun a b => (a, b) = α := fun a b c x y => by
    have := hp _ _ (i.le _ _ (dF _ _ x)); obtain rfl : a = b := congrArg Prod.fst (x.trans y.symm); omega
  have ca := continuous_el_mask (k := k) (M := M) ab
  have FE : grp (Ad k) M (fun a b => (a, b) ∈ F) ≤ grp _ M E := grp_mono fun _ _ => i.le _ _
  have FF : grp (Ad k) M (fun a b => (a, b) ∈ F.erase α) ≤ grp _ M fun a b => (a, b) ∈ F := grp_mono fun _ _ => Finset.mem_of_mem_erase
  have aF := fun x : Fin M × Fin M → Ad k => patternElement_mem_patternGroup ab (supported_mask _ x) dF
  obtain ⟨S, s1, s2⟩ := op _ _ ca (continuous_conj.comp (c.cont.comp ca)) fun x => by simp [c.nrm]
  have s3 : ∀ φ, ⇑(S.comp L φ) = (cube _ ca).app χ (L φ) := fun φ => funext (s2 _)
  have sw := fun (φ : AdelicBoundedContinuous k M) (a : IsInvariantRationalUnipotentFromRow M φ) u hu x => (hL.eqv φ a).swap c (u := u) hu (FE (aF x))
    (h.comm i' ab (fun _ _ x => i.le _ _ (dF _ _ x)) (fun _ _ _ x y => l _ _ _ x (dF _ _ y)) (fun _ _ _ x y => r _ _ _ (dF _ _ x) y) hu (supported_mask _ x))
  refine ⟨S.comp L, fun φ => (s1 _).trans (hL.nrm φ), fun y φ g => by simp only [s3, cube_app, hL.rt, mul_assoc], fun φ => ((hL.mean φ).mono FF).trans (c.mono FE) ⟨_, aF, s3 φ⟩,
    fun φ a => ?_, fun φ a γ g e => ?_, fun φ a T t e => ?_⟩
  · have i2 : IsPatternIdeal (fun a b => (a, b) ∈ F) fun a b => (a, b) ∈ F.erase α :=
      ⟨fun _ _ => Finset.mem_of_mem_erase, fun _ _ _ x => i'.l _ _ _ (i.le _ _ x), fun _ _ _ x y => i'.r _ _ _ x (i.le _ _ y)⟩
    rw [s3]
    refine (hL.eqv φ a).step (c.mono FE) (L φ).continuous ca FF ((h.of_ideal₂ i).normal i2) aF (fun x y => by rw [mask_add₂, onePlus_add₂ ab (supported_mask _ _) (supported_mask _ _)])
      (fun u => (h.of_ideal₂ i).gen i2 ab dF fun a b x => by rw [Finset.mem_erase]; tauto) fun ξ => ?_
    have e := (congrArg el (mask_map₂ (algebraMap k (Ad k)) ξ)).symm.trans (el_map_algebraMap_eq_rat ((supported_mask _ ξ).zero (supported_mask _ ξ) ab))
    exact ⟨(congrArg χ e).trans (hr _), fun g => (congrArg (fun u => L φ (u * g)) e).trans (hL.fix φ a _ g (e ▸ FE (aF _)))⟩
  · simp only [s3, cube_app, ← sw φ a _ e, hL.fix φ a _ _ e]
  · rw [s3, app_comm (S := cube _ ca) (φ := L φ) c fun x y g => (sw φ a _ (t x) y g).symm, hL.uniq φ a T t e, app_eqv (T := cube _ ca) c e fun x => FE (aF x)]

theorem exists_good (h : IsEntryPattern E) (i : IsPatternIdeal E F) (c : IsUnitaryCharacterOn₂ (grp _ M E) χ) (hr : ∀ γ, χ (rat γ) = 1) : ∃ L, Good (grp _ M E) (grp _ M F) χ L := by
  have e1 : grp (Ad k) M E = grp _ M fun a b => E a b ∧ a < M ∧ b < M := le_antisymm (grp_mono fun a b x => ⟨x, a.2, b.2⟩) (grp_mono fun _ _ x => x.1)
  have e2 : grp (Ad k) M F = grp _ M fun a b => (a, b) ∈ (Finset.range M ×ˢ Finset.range M).filter fun p => F p.1 p.2 :=
    le_antisymm (grp_mono fun a b x => by simpa using x) (grp_mono fun _ _ x => by simpa using x)
  rw [e1] at c ⊢; rw [e2]
  refine chain ⟨fun _ _ _ x y => ⟨h.tr _ _ _ x.1 y.1, x.2.1, y.2.2⟩, h.pos.imp fun _ e _ _ x => e _ _ x.1⟩ c hr _ ⟨?_, ?_, ?_⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exacts [fun _ _ x => ⟨i.le _ _ x.2, x.1⟩, fun _ _ _ x y => ⟨⟨x.2.1, y.1.2⟩, i.l _ _ _ x.1 y.2⟩, fun _ _ _ x y => ⟨⟨x.1.1, y.2.2⟩, i.r _ _ _ x.2 y.1⟩]

end GeneralLinearForms.Pairs.Patterns
