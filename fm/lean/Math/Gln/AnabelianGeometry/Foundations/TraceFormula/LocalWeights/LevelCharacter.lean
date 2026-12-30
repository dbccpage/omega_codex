import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.FiniteDimension
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {π : Kˣ}

theorem exists_characters_sum_eq_relIndex_mul_indicator [CharZero Om] [IsAlgClosed Om] {G : Type} [Group G] (H A B Y : Subgroup G) (χ : G → Om) (hB : B ≤ H) (hA : A ≤ H)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hd : ∀ g ∈ H, ∃ a ∈ A, ∃ b ∈ B, g = a * b) (hY : ∀ y ∈ Y, y ∈ B ∧ χ y = 1) (hi : Y.relIndex H ≠ 0)
    (hm : ∀ a ∈ B, ∀ b ∈ B, χ (a * b) = χ a * χ b) (hn : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B ∧ χ (a * b * a⁻¹) = χ b) :
    ∃ (I : Type) (_ : Fintype I) (Θ : I → G → Om), (∀ i, (∀ a ∈ H, ∀ b ∈ H, Θ i (a * b) = Θ i a * Θ i b) ∧ (∀ b ∈ B, Θ i b = χ b) ∧ ∀ g ∈ H, IsOfFinOrder (Θ i g)) ∧
      ∀ g ∈ H, ∑ i, Θ i g = if g ∈ B then (B.relIndex H : Om) * χ g else 0 := by
  let c : B →* Omˣ := MonoidHom.toHomUnits ⟨⟨fun b => χ b, (hY 1 (one_mem _)).2⟩, fun a b => hm _ a.2 _ b.2⟩
  have hc' : ∀ b, (c b : Om) = χ b := fun _ => rfl
  have mz : ∀ b : B, b.1 ∈ c.ker.map B.subtype ↔ c b = 1 := fun b => Subgroup.mem_map_iff_mem (f := B.subtype) Subtype.val_injective
  obtain ⟨Q, _, f, f1, f2⟩ := exists_commGroup_map_mul_eq_one_iff_mem H A B (c.ker.map B.subtype) (Subgroup.map_subtype_le _) hB hA hc (fun g hg b hb => by
    obtain ⟨a, ha, d, hd, rfl⟩ := hd g hg
    obtain ⟨p, q⟩ := hn a ha _ (mul_mem (mul_mem hd hb) (inv_mem hd))
    have e : c ⟨_, p⟩ = c (⟨d, hd⟩ * ⟨b, hb⟩ * ⟨d, hd⟩⁻¹) := Units.ext q
    have := (mz (⟨b, hb⟩⁻¹ * ⟨_, p⟩)).2 (by simp only [map_mul, map_inv, e]; simp)
    simpa [mul_assoc] using this) hd
  let F := (MonoidHom.mk' (fun g : H => f g) fun a b => f1 _ a.2 _ b.2).rangeRestrict
  have Fs : Function.Surjective F := MonoidHom.rangeRestrict_surjective _
  have Fk : ∀ g : H, F g = 1 ↔ g.1 ∈ c.ker.map B.subtype := fun g => Subtype.ext_iff.trans (f2 g g.2)
  clear_value F
  generalize (MonoidHom.mk' (fun g : H => f g) fun a b => f1 _ a.2 _ b.2).range = R at F Fs Fk
  have : Finite R := by
    have : F.ker.FiniteIndex := ⟨fun e => hi (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le (H := Y.subgroupOf H) fun y hy =>
      (Fk y).2 ((mz ⟨y, (hY _ hy).1⟩).2 (Units.ext (hY _ hy).2))))⟩
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective F Fs).toEquiv
  have : NeZero (Monoid.exponent R : Om) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let E := (F.comp (Subgroup.inclusion hB)).rangeRestrict
  obtain ⟨t, ht⟩ := MonoidHom.domRestrict_surjective Om _ (E.liftOfSurjective (MonoidHom.rangeRestrict_surjective _) ⟨c, fun b hb => (mz b).1 ((Fk _).1 (congrArg Subtype.val hb))⟩)
  have t1 : ∀ b : B, t (F ⟨b, hB b.2⟩) = c b := fun b => (DFunLike.congr_fun ht (E b)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ b)
  have mB : ∀ g : H, F g ∈ (F.comp (Subgroup.inclusion hB)).range ↔ g.1 ∈ B := fun g => ⟨fun ⟨b, e⟩ => by
    have := Subgroup.map_subtype_le _ ((Fk ((Subgroup.inclusion hB b)⁻¹ * g)).1 (by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel _))
    exact (B.mul_mem_cancel_left (inv_mem b.2)).1 this, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  clear ht E
  generalize (F.comp (Subgroup.inclusion hB)).range = S at mB
  have : Finite (R →* Omˣ) := Nat.finite_of_card_ne_zero (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne')
  have := Fintype.ofFinite (MonoidHom.domRestrictHom S Omˣ).ker
  have k1 : ∀ i : (MonoidHom.domRestrictHom S Omˣ).ker, ∀ s ∈ S, i.1 s = 1 := fun i s hs => DFunLike.congr_fun (MonoidHom.mem_ker.1 i.2) ⟨s, hs⟩
  have tb : ∀ (i : (MonoidHom.domRestrictHom S Omˣ).ker) b (hb : b ∈ B), ((t * i.1) (F ⟨b, hB hb⟩) : Om) = χ b := fun i b hb => by
    rw [MonoidHom.mul_apply, k1 i _ ((mB _).2 hb), mul_one, t1 ⟨b, hb⟩, hc']
  refine ⟨_, this, fun i g => if h : g ∈ H then (t * i.1) (F ⟨g, h⟩) else 1, fun i => ⟨fun a ha b hb => ?_, fun b hb => ?_, fun g hg => ?_⟩, fun g hg => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← Units.val_mul, ← map_mul]; rfl
  · simp only [dif_pos (hB hb), tb i b hb]
  · simp only [dif_pos hg]
    exact ((Units.coeHom Om).comp (t * i.1)).isOfFinOrder (isOfFinOrder_of_finite _)
  · simp only [dif_pos hg]
    split_ifs with h
    · simp only [tb _ g h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, CommGroup.card_domRestrictHom_ker, ← Subgroup.index, ← S.index_comap_of_surjective Fs, show S.comap F = B.subgroupOf H from Subgroup.ext mB]
      rfl
    · obtain ⟨j, j1⟩ := not_forall.1 (mt (CommGroup.forall_monoidHom_apply_eq_one_iff Om S (F ⟨g, hg⟩)).1 (mt (mB _).1 h))
      obtain ⟨j1, j2⟩ := _root_.Classical.not_imp.1 j1
      refine eq_zero_of_mul_eq_self_left (b := (j (F ⟨g, hg⟩) : Om)) (fun e => j2 (Units.ext e)) ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ⟨j, MonoidHom.ext fun s => j1 s s.2⟩) _ _ fun i => by simp [mul_left_comm]

def SuperdiagonalLevelCharacter (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (π : Kˣ) (m : ℕ) (x : P ka K) (h : GL (Fin (k + 1)) K) : Om :=
  ψ (om (Pi.single x ((∑ i : Fin k, h.val i.castSucc i.succ) / (π : K) ^ (2 * m))))
variable {h h' u : GL (Fin (k + 1)) K}
theorem superdiagonalLevelCharacter_eq_one_of_cong (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hK : K0 x = 0) (un : B.IsUnif x (π : K)) (hh : Cong x (2 * m) h) : SuperdiagonalLevelCharacter om ψ π m x h = 1 := by
  rw [SuperdiagonalLevelCharacter, differential_single_eq_zero_of_integral fr hK, AddChar.map_zero_eq_one]
  rw [map_div₀, map_pow, div_le_one₀ (pow_pos (valuation_units_pos _ _) _)]
  refine Valuation.map_sum_le _ fun i _ => ?_
  have := hh.2 _ un i.castSucc i.succ
  norm_cast at this
  simpa [(Fin.castSucc_lt_succ (i := i)).ne] using this

theorem superdiagonalLevelCharacter_mul (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hK : K0 x = 0) (un : B.IsUnif x (π : K)) (hh : Cong x m h) (hh' : Cong x m h') :
    SuperdiagonalLevelCharacter om ψ π m x (h * h') = SuperdiagonalLevelCharacter om ψ π m x h * SuperdiagonalLevelCharacter om ψ π m x h' := by
  have e : (h * h').val = h.val + h'.val + ((h.val - 1) * (h'.val - 1) - 1) := by rw [Units.val_mul]; noncomm_ring
  simp only [SuperdiagonalLevelCharacter, e, Matrix.add_apply, Finset.sum_add_distrib, add_div, Pi.single_add, map_add, AddChar.map_add_eq_mul]
  rw [differential_single_eq_zero_of_integral fr hK (y := (∑ i : Fin k, (_ * _ - 1 : Matrix _ _ K) _ _) / _), AddChar.map_zero_eq_one, mul_one]
  rw [map_div₀, map_pow, div_le_one₀ (pow_pos (valuation_units_pos _ _) _)]
  refine Valuation.map_sum_le _ fun i _ => ?_
  have := mul_mem_boundedValuationMatrices (V := x) (hh.2 _ un) (hh'.2 _ un) i.castSucc i.succ
  rw [zpow_natCast, ← pow_add, ← two_mul] at this
  simpa [(Fin.castSucc_lt_succ (i := i)).ne] using this

theorem superdiagonalLevelCharacter_eq_mul_of_add (e : u.val + 1 = h.val + h'.val) : SuperdiagonalLevelCharacter om ψ π m x u = SuperdiagonalLevelCharacter om ψ π m x h * SuperdiagonalLevelCharacter om ψ π m x h' := by
  have : ∀ i : Fin k, u.val i.castSucc i.succ = h.val i.castSucc i.succ + h'.val i.castSucc i.succ := fun i => by
    simpa [(Fin.castSucc_lt_succ (i := i)).ne] using congrFun₂ e i.castSucc i.succ
  simp only [SuperdiagonalLevelCharacter, this, Finset.sum_add_distrib, add_div, Pi.single_add, map_add, AddChar.map_add_eq_mul]

theorem sum_superdiagonal_eq_trace_lw_mul (y : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : ∑ i : Fin k, y i.castSucc i.succ = (lw (k + 1) K * y).trace := by
  simp only [trace, diag, mul_apply, lw, of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, (Nat.succ_ne_zero _).symm, if_false, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.castSucc (fun b _ e => by rw [if_neg fun q => e (Fin.ext (by simpa using q.symm)), zero_mul]) (by simp)]
  simp

theorem superdiagonalLevelCharacter_conj {C : NonUnitalMatrixSubalgebra ka K (k + 1)} (hc : ∀ y ∈ C, Commute y (lw (k + 1) K)) (hu : u ∈ OnePlusExtendedSubalgebra (one ka K) C) (h) : SuperdiagonalLevelCharacter om ψ π m x (u * h * u⁻¹) = SuperdiagonalLevelCharacter om ψ π m x h := by
  have : Commute u.val (lw (k + 1) K) := by
    refine Subgroup.closure_induction (p := fun (g : GL (Fin (k + 1)) K) _ => Commute g.val (lw (k + 1) K)) (fun g hg => ?_) (Commute.one_left _) (fun a b _ _ p q => p.mul_left q) (fun a _ p => p.units_inv_left) hu
    have : g.val - 1 ∈ C.toSubmodule := Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hy) hg
    simpa using (hc _ this).add_left (Commute.one_left _)
  simp only [SuperdiagonalLevelCharacter, sum_superdiagonal_eq_trace_lw_mul, Units.val_mul]
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc (lw _ _), ← this.eq, mul_assoc, Units.inv_mul_cancel_left]

def IwahoriRadical (x : P ka K) (f : Fin k → Fin k) : NonUnitalMatrixSubalgebra ka K k where
  carrier := {y | ∀ a b, y a b ∈ x.1 ∧ (f b ≤ f a → x.1.valuation (y a b) < 1)}
  zero_mem' := fun a b => by simp
  add_mem' := fun p q a b => ⟨add_mem (p a b).1 (q a b).1, fun e => Valuation.map_add_lt _ ((p a b).2 e) ((q a b).2 e)⟩
  smul_mem' := fun c y p a b => by
    rw [Matrix.smul_apply, Algebra.smul_def, map_mul]
    exact ⟨mul_mem (x.2.1 c) (p a b).1, fun e => (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff _).2 (x.2.1 c))).trans_lt ((p a b).2 e)⟩
  mul_mem' := fun {y z} p q a b => by
    rw [mul_apply]
    refine ⟨sum_mem fun c _ => mul_mem (p a c).1 (q c b).1, fun e => Valuation.map_sum_lt _ one_ne_zero fun c _ => ?_⟩
    rw [map_mul]
    rcases le_total (f c) (f a) with r | r
    · exact (mul_le_of_le_one_right' ((x.1.valuation_le_one_iff _).2 (q c b).1)).trans_lt ((p a c).2 r)
    · exact (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff _).2 (p a c).1)).trans_lt ((q c b).2 (e.trans r))

theorem nil_of_le_iwahoriRadical (f : Fin k → Fin k) {J : NonUnitalMatrixSubalgebra ka K k} (h : J ≤ IwahoriRadical x f) : Nil x J := fun y hy => by
  have p := h hy
  have i : y ∈ BoundedValuationMatrices k x 1 := fun a b => (x.1.valuation_le_one_iff _).2 (p a b).1
  have : ∀ j a b, (f b).1 < f a + j → x.1.valuation ((y ^ j) a b) < 1 := fun j => by
    induction j with
    | zero => intro a b e; rw [pow_zero, one_apply_ne (by rintro rfl; omega)]; simp
    | succ j ih =>
      intro a b e
      rw [pow_succ, mul_apply]
      refine Valuation.map_sum_lt _ one_ne_zero fun c _ => ?_
      rw [map_mul]
      by_cases r : f b ≤ f c
      · exact (mul_le_of_le_one_left' (by simpa using pow_mem_boundedValuationMatrices i j a c)).trans_lt ((p c b).2 r)
      · exact (mul_le_of_le_one_right' (i c b)).trans_lt (ih a c (by omega))
  exact ⟨fun a b => (p a b).1, fun a b => this k a b (by omega)⟩

theorem mem_iwahoriRadical_of_mem_boundedValuationMatrices (f : Fin k → Fin k) (un : B.IsUnif x (π : K)) {N : ℤ} (hN : 1 ≤ N) {y} (h : y ∈ BoundedValuationMatrices k x (x.1.valuation (π : K) ^ N)) : y ∈ IwahoriRadical x f := fun a b =>
  have := (h a b).trans_lt (zpow_lt_one₀ (valuation_units_pos _ _) un.1 hN)
  ⟨(x.1.valuation_le_one_iff _).1 this.le, fun _ => this⟩

theorem mem_JJ_one_iff_sub_one_mem (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : B.IsUnif x (π : K)) {N J} (hJ : IsNilpotentLevelSubalgebra x N J) : h ∈ OnePlusExtendedSubalgebra (one ka K) J ↔ h.val - 1 ∈ J :=
  ⟨fun hh => mem_of_matrixBaseChangeHom_mem_constantExtensionSpan (X := one ka K) (local_hyp_one_of_isUnif fr un).ok (S := J.toSubmodule) (sub_one_mem_constantExtensionSpan_of_mem_JJ (local_hyp_one_of_isUnif fr un) hJ hh), mem_onePlusExtendedSubalgebra_one_of_sub_one_mem⟩
theorem mem_Kx_of_mem_JJ_one (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : B.IsUnif x (π : K)) {N J} (hJ : IsNilpotentLevelSubalgebra x N J) (hh : h ∈ OnePlusExtendedSubalgebra (one ka K) J) : h ∈ Kx (k + 1) x :=
  mem_Kx_of_sub_one_mem_constantExtensionSpan (local_hyp_one_of_isUnif fr un) hJ.2.1 (sub_one_mem_constantExtensionSpan_of_mem_JJ (local_hyp_one_of_isUnif fr un) hJ hh) rfl
theorem mem_Kb_one_iff_cong (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : B.IsUnif x (π : K)) {N} (hN : 0 ≤ N) : h ∈ Kb (one ka K) x N ↔ Cong x N h :=
  ((br ka K (one ka K) ℚ (k + 1) (local_hyp_one_of_isUnif fr un).ok (by omega) x _ hN).1 h).trans ⟨fun H => H x rfl, fun H _ e => ov_one_iff.1 e ▸ H⟩
theorem relIndex_Kb_onePlusExtendedSubalgebra_ne_zero (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : B.IsUnif x (π : K)) {N} {J : NonUnitalMatrixSubalgebra ka K (k + 1)} (hJ : IsNilpotentLevelSubalgebra x N J) : (Kb (one ka K) x N).relIndex (OnePlusExtendedSubalgebra (one ka K) J) ≠ 0 := fun e =>
  (br ka K (one ka K) ℚ (k + 1) (local_hyp_one_of_isUnif fr un).ok (by omega) x _ (zero_le_one.trans hJ.1)).2.2.2 (Subgroup.relIndex_eq_zero_of_le_right
    (fun _ hh => Subgroup.subset_closure fun _ e => ov_one_iff.1 e ▸ cong_zero_of_mem_Kx₂ (mem_Kx_of_mem_JJ_one fr un hJ hh)) e)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
