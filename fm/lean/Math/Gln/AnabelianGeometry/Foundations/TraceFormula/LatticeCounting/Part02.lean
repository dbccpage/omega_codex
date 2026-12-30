import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.MobiusSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.PlaceCycle
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V W : P X.kb X.L}
  {δ c d u : G X k}

theorem isIntegralAbove_mul (h : IsIntegralAbove₂ X x c) (h' : IsIntegralAbove₂ X x d) : IsIntegralAbove₂ X x (c * d) := fun W hW => isIntegralAtPlace_mul (h W hW) (h' W hW)
theorem mem_kb_zero_iff_it : u ∈ Kb X x 0 ↔ IsIntegralAbove₂ X x u ∧ IsIntegralAbove₂ X x u⁻¹ :=
  mem_level_zero_iff_forall_over.trans ⟨fun h => ⟨fun W hW => (mem_kx_iff_isIntegralAtPlace.1 (h W hW)).1, fun W hW => (mem_kx_iff_isIntegralAtPlace.1 (h W hW)).2⟩,
    fun h W hW => mem_kx_iff_isIntegralAtPlace.2 ⟨h.1 W hW, h.2 W hW⟩⟩

def IsInTwistedSupport (X : Ce ka K) (x : P ka K) (δ : G X k) (V : P X.kb X.L) (c : G X k) : Prop :=
  IsIntegralAbove₂ X x (c⁻¹ * δ * tg X c) ∧ IsUnitAwayFromPlace X x δ V c

theorem inv_mul_out_mem_level_zero (c : G X k) : c⁻¹ * (c : G X k ⧸ Kb X x 0).out ∈ Kb X x 0 := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm

theorem isInTwistedSupport_of_integral (h : IsUnitAwayFromPlace X x δ V c) (h' : IsIntegralMatrixAtPlace V (c⁻¹ * δ * tg X c)) : IsInTwistedSupport X x δ V c :=
  ⟨fun W hW => by
    by_cases e : W = V
    · exact e ▸ h'
    · exact (mem_kx_iff_isIntegralAtPlace.1 (h W hW e)).1, h⟩

variable (H : IsPlaceCycleAbove X x t V)
include H

theorem isInTwistedSupport_of_inv_mul_mem (h : c⁻¹ * d ∈ Kb X x 0) (hc : IsInTwistedSupport X x δ V c) : IsInTwistedSupport X x δ V d := by
  have e : d⁻¹ * δ * tg X d = (c⁻¹ * d)⁻¹ * (c⁻¹ * δ * tg X c) * tg X (c⁻¹ * d) := by rw [map_mul, map_inv]; group
  have h' := tg_mem_kb_zero H h
  refine ⟨?_, fun W hW e' => ?_⟩ <;> rw [e]
  · exact isIntegralAbove_mul (isIntegralAbove_mul (mem_kb_zero_iff_it.1 h).2 hc.1) (mem_kb_zero_iff_it.1 h').1
  · exact mul_mem (mul_mem (inv_mem (mem_level_zero_iff_forall_over.1 h W hW)) (hc.2 W hW e')) (mem_level_zero_iff_forall_over.1 h' W hW)

theorem sp_iff_isInTwistedSupport : InLegSupport X x δ V (c : G X k ⧸ Kb X x 0) ↔ IsInTwistedSupport X x δ V c :=
  ⟨isInTwistedSupport_of_inv_mul_mem H (by simpa using inv_mem (inv_mul_out_mem_level_zero c)), isInTwistedSupport_of_inv_mul_mem H (inv_mul_out_mem_level_zero c)⟩

theorem columnLattice_le_iff_isIntegralAbove (hc : IsUnitAwayFromPlace X x δ V c) (hd : IsUnitAwayFromPlace X x δ V d) : ColumnLattice V d ≤ ColumnLattice V c ↔ IsIntegralAbove₂ X x (c⁻¹ * d) := by
  rw [columnLattice_le_iff_isIntegralAtPlace]
  refine ⟨fun h W hW => ?_, fun h => h V H.hV⟩
  obtain ⟨i, hi⟩ := H.orb W hW
  induction i generalizing W with
  | zero => exact (show W = V from hi) ▸ h
  | succ i ih =>
    by_cases e : W = V
    · exact e ▸ h
    have e1 : c⁻¹ * d = (c⁻¹ * δ * tg X c) * tg X (c⁻¹ * d) * (d⁻¹ * δ * tg X d)⁻¹ := by rw [map_mul, map_inv]; group
    rw [e1]
    exact isIntegralAtPlace_mul (isIntegralAtPlace_mul (mem_kx_iff_isIntegralAtPlace.1 (hc W hW e)).1 ((isIntegralAtPlace_tg_iff H).2 (ih _ (ov_pl_iterate_of_comap H.pc hW 1) hi)))
      (mem_kx_iff_isIntegralAtPlace.1 (hd W hW e)).2

variable {φ : (Fin k → X.L) ≃+ (Fin k → X.L)} (hφ : ∀ v, φ v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg] v)
include hφ

theorem map_columnLattice_mem_iff_twist_le (h : IsUnitAwayFromPlace X x δ V c) (N : Submodule V.1 (Fin k → X.L)) :
    (∀ v ∈ ColumnLattice V c, φ v ∈ N) ↔ ColumnLattice V (δ * tg X c) ≤ N := by
  refine ⟨fun h1 v hv => ?_, fun h1 v hv => h1 (by rw [hφ]; exact (iterate_gcd_mem_columnLattice_iff H h v).2 hv)⟩
  obtain ⟨v, rfl⟩ := φ.surjective v
  exact h1 v ((iterate_gcd_mem_columnLattice_iff H h v).1 (hφ v ▸ hv))

theorem columnLattice_stable_of_isInTwistedSupport (h : IsInTwistedSupport X x δ V c) : ∀ v ∈ ColumnLattice V c, φ v ∈ ColumnLattice V c :=
  (map_columnLattice_mem_iff_twist_le H hφ h.2 _).2 (columnLattice_le_iff_isIntegralAtPlace.2 (by rw [← mul_assoc]; exact h.1 V H.hV))

theorem exists_isInTwistedSupport_eq_columnLattice (hB : ClosureApproximationDescent) (hk : 1 ≤ k) (L : Lo.Lat V.1 φ) : ∃ c, IsInTwistedSupport X x δ V c ∧ L.1 = ColumnLattice V c := by
  obtain ⟨h, hh⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top H.H.ok.2.2.1 L.1 L.2.1 L.2.2.1
  let u : ExtendedMatrixFamily X k := fun W => if hW : ∃ i, (pl X)^[i] W = V then (fun g => δ * tg X g)^[Nat.find hW] h else 1
  obtain ⟨c, hc⟩ := (hB ka K X ℚ k H.H.ok hk x 0 le_rfl).2.1 u
  have hV : u V = h := by
    have : ∃ i, (pl X)^[i] V = V := ⟨0, rfl⟩
    simp only [u, dif_pos this]
    rw [(Nat.find_eq_zero this).2 rfl]; rfl
  have hL : L.1 = ColumnLattice V c := hh.trans (columnLattice_eq_of_inv_mul_mem (hV ▸ (hc V H.hV).1)).symm
  have hO : IsUnitAwayFromPlace X x δ V c := fun W hW e => by
    have hW' : liesOverPlace₄ X x (pl X W) := ov_pl_iterate_of_comap H.pc hW 1
    have : u W = δ * tg X (u (pl X W)) := by
      simp only [u, dif_pos (H.orb W hW), dif_pos (H.orb _ hW')]
      rw [Nat.find_comp_succ (H.orb W hW) (H.orb _ hW') e, iterate_succ_apply']; rfl
    have h1 := mul_mem (hc W hW).1 (inv_mem ((tg_mem_kx_iff H).2 (hc _ hW').1))
    rw [this, map_mul, map_inv] at h1
    simpa [mul_assoc] using h1
  refine ⟨c, isInTwistedSupport_of_integral hO ?_, hL⟩
  rw [mul_assoc, ← columnLattice_le_iff_isIntegralAtPlace, ← map_columnLattice_mem_iff_twist_le H hφ hO, ← hL]
  exact L.2.2.2

omit H hφ in
theorem place_deg_ne_zero_of_extension (hX : X.IsValidConstantExtension) (x : P ka K) : x.deg ≠ 0 := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  have := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField (CharP.char_is_prime ka (ringChar ka)) hX.2.1 x
  omega

omit H hφ in
theorem latticeCounting_lemma_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → SubspaceSumOverFiniteField → OnePlaceLegFormula := by
  intro h0 hB _ hQ ka K _ _ _ X Om _ _ k hX hk x γ δ V j j₀ hj₀ hP hd hV hj π φ hπ hφ
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  have := hX.1
  have hx := place_deg_ne_zero_of_extension hX x
  have hu := H.H.up V hV
  have hj0 : 0 < j := by
    have : 0 < j * (X.n * V.deg) := by rw [← mul_assoc, ← hj]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  have hc := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg (CharP.char_is_prime X.kb (ringChar X.kb)) hX.2.2.1 V
  have : Finite (IsLocalRing.ResidueField V.1) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Nat.card_pos.ne')
  have hD : ∀ c, IsUnitAwayFromPlace X x δ V c → V.1.valuation (c⁻¹ * δ * tg X c).val.det < 1 := fun c h => by
    rw [valuation_det_twistedConj_eq_zpow H h hP hd hj hx]; exact zpow_lt_one₀ (valuation_unif_pos₃ hu) hu.1 hj0
  have key : ∀ c, InLegSupport X x δ V c → ∃ M : Matrix (Fin k) (Fin k) V.1, M.map V.1.subtype = (c.out⁻¹ * δ * tg X c.out).val ∧
      (lo X x 0 δ (lg X x V j) c : Om) = ((∏ i ∈ Finset.Ico 1 (k - (M.map (IsLocalRing.residue V.1)).rank),
        (1 - (Nat.card (IsLocalRing.ResidueField V.1) : ℤ) ^ i) : ℤ) : Om) := fun c h => by
    have h1 : ∃ M : Matrix (Fin k) (Fin k) V.1, M.map V.1.subtype = (c.out⁻¹ * δ * tg X c.out).val ∧ ∀ s, B.IsUnif V s →
        V.1.valuation (c.out⁻¹ * δ * tg X c.out).val.det = V.1.valuation s ^ j :=
      ⟨fun a b => ⟨_, h.1 V hV a b⟩, rfl, fun s hs => by
        rw [valuation_det_twistedConj_eq_zpow H h.2 hP hd hj hx, le_antisymm (hs.2 _ hu.1) (hu.2 _ hs.1)]⟩
    refine ⟨h1.choose, h1.choose_spec.1, ?_⟩
    rw [lo, lg, if_pos h.2, fj, if_pos hj0.le, fp, dif_pos h1, hc]
    simp [pow_mul]
  let F : {c // InLegSupport X x δ V c} → Lo.Lat V.1 φ := fun c => ⟨ColumnLattice V c.1.out, columnLattice_fg, span_columnLattice_eq_top, columnLattice_stable_of_isInTwistedSupport H hφ c.2⟩
  have hF : Bijective F := by
    refine ⟨fun c c' e => Subtype.ext ?_, fun L => ?_⟩
    · have e : ColumnLattice V c.1.out = ColumnLattice V c'.1.out := congrArg Subtype.val e
      rw [← c.1.out_eq', ← c'.1.out_eq']
      exact QuotientGroup.eq.2 (mem_kb_zero_iff_it.2 ⟨(columnLattice_le_iff_isIntegralAbove H c.2.2 c'.2.2).1 e.ge, by simpa using (columnLattice_le_iff_isIntegralAbove H c'.2.2 c.2.2).1 e.le⟩)
    · obtain ⟨c, h1, h2⟩ := exists_isInTwistedSupport_eq_columnLattice H hφ hB hk L
      exact ⟨⟨c, (sp_iff_isInTwistedSupport H).2 h1⟩, Subtype.ext (h2.trans (columnLattice_eq_of_inv_mul_mem (mem_level_zero_iff_forall_over.1 (inv_mul_out_mem_level_zero c) V hV))).symm⟩
  refine ⟨fun c => ⟨fun h => ?_, fun h => ?_⟩, Equiv.ofBijective F hF, fun c => ⟨fun v => Iff.rfl, ?_, fun c' => columnLattice_le_iff_isIntegralAbove H c.2.2 c'.2.2, ?_⟩⟩
  · rw [lo, lg, ne_eq, ite_eq_right_iff, Classical.not_imp, fj, if_pos hj0.le, fp, dite_eq_right_iff] at h
    obtain ⟨⟨M, hM, -⟩, -⟩ := not_forall.1 h.2
    exact isInTwistedSupport_of_integral h.1 fun a b => hM ▸ (M a b).2
  · obtain ⟨M, -, hM⟩ := key c h
    rw [hM, Int.cast_ne_zero]
    refine Finset.prod_ne_zero_iff.2 fun i hi => (sub_neg.2 (one_lt_pow₀ ?_ (by have := (Finset.mem_Ico.1 hi).1; omega))).ne
    exact_mod_cast Finite.one_lt_card
  · by_contra! h
    refine (hD _ c.2.2).ne (valuation_det_eq_one_of_mem_kx (mem_kx_iff_isIntegralAtPlace.2 ⟨c.2.1 V hV, ?_⟩))
    have : ColumnLattice V c.1.out ≤ ColumnLattice V (δ * tg X c.1.out) := fun v hv => by
      have := (iterate_gcd_mem_columnLattice_iff H c.2.2 _).2 (h v hv)
      rwa [← hφ, φ.apply_symm_apply] at this
    simpa [mul_assoc] using columnLattice_le_iff_isIntegralAtPlace.1 this
  · obtain ⟨M, h1, h2⟩ := key c.1 c.2
    rw [h2, moebius_sum_lattices_eq_prod hQ hX.2.2.1 π hπ φ _ c.1.out _ rfl M h1 (hD _ c.2.2) fun N => by
      rw [map_columnLattice_mem_iff_twist_le H hφ c.2.2, mul_assoc, mul_inv_cancel_left]]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
