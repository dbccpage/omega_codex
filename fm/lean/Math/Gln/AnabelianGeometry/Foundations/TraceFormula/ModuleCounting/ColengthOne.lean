import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.AdelesAndModules
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)} {Om : Type} [Field Om]

def IsColengthOne (V : P ka K) (c : GL (Fin k) K) : Prop := IsIntegralMatrixAtPlace V c ∧ ∀ t, B.IsUnif V t → V.1.valuation c.val.det = V.1.valuation t

theorem adjugate_eq_zero_of_rank_add_two_le {F : Type} [Field F] (M : Matrix (Fin k) (Fin k) F) (h : M.rank + 2 ≤ k) : M.adjugate = 0 := by
  ext i j
  rw [adjugate_apply, Matrix.zero_apply]
  by_contra e
  have h1 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit e))
  rw [rank_eq_finrank_span_row] at h h1
  have h2 : Submodule.span F (Set.range (M.updateRow j (Pi.single i 1)).row) ≤ Submodule.span F (Set.range M.row) ⊔ Submodule.span F {Pi.single i 1} := by
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    by_cases c : a = j
    · subst c; exact Or.inr (by simp [Matrix.row])
    · exact Or.inl ⟨a, by simp [Matrix.row, updateRow_ne c]⟩
  have h3 := (Submodule.finrank_mono h2).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [finrank_span_singleton (by simp), h1, Fintype.card_fin] at h3
  omega

theorem hecke_one_eq_ite_colengthOne (hF : B.IsFunField ka K) (V : P ka K) (c : GL (Fin k) K) : (fj V 1 c : Om) = if IsColengthOne V c then 1 else 0 := by
  rw [fj, if_pos zero_le_one, fp]
  split_ifs with h h' h'
  · obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = M at h1
    refine Finset.prod_eq_one fun i hi => ?_
    exfalso
    have h3 : (M.map (IsLocalRing.residue V.1)).rank + 2 ≤ k := by have := Finset.mem_Ico.1 hi; omega
    have h4 := adjugate_eq_zero_of_rank_add_two_le _ h3
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF V
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, residue_mapMatrix_eq_zero_iff, RingHom.map_adjugate, RingHom.mapMatrix_apply, h1] at h4
    choose Y hY using fun a b => (V.1.valuation_le_iff _ _).1 (ht.2 _ (h4 a b))
    have h5 : c.val.adjugate = t • V.1.subtype.mapMatrix (Matrix.of Y) := by ext a b; simp [← hY, mul_comm]
    have h6 := congrArg (fun y => V.1.valuation (det y)) h5
    simp only [det_adjugate, det_smul, map_mul, map_pow, h'.2 t ht, Fintype.card_fin, ← RingHom.map_det] at h6
    have h7 : V.1.valuation t ^ ((k - 1 : ℕ) : ℤ) ≤ V.1.valuation t ^ (k : ℤ) := by
      rw [zpow_natCast, zpow_natCast, h6]; exact mul_le_of_le_one_right' (V.1.valuation_le_one _)
    rw [PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht] at h7
    omega
  · obtain ⟨M, h1, h2⟩ := h
    exact (h' ⟨fun a b => h1 ▸ (M a b).2, by simpa using h2⟩).elim
  · exact (h ⟨fun a b => ⟨_, h'.1 a b⟩, rfl, by simpa using h'.2⟩).elim
  · rfl

theorem fj_neg_one_eq_fj_one_inv (V : P ka K) (c : GL (Fin k) K) : (fj V (-1) c : Om) = fj V 1 c⁻¹ := by simp [fj]

theorem isColengthOne_mul_mul_iff {V : P ka K} {c u w : GL (Fin k) K} (hu : u ∈ Kx k V) (hw : w ∈ Kx k V) : IsColengthOne V (u * c * w) ↔ IsColengthOne V c := by
  have : ∀ {c u w : GL (Fin k) K}, u ∈ Kx k V → w ∈ Kx k V → IsColengthOne V c → IsColengthOne V (u * c * w) := fun hu hw h =>
    ⟨isIntegralAtPlace_mul (isIntegralAtPlace_mul (mem_kx_iff_isIntegralAtPlace.1 hu).1 h.1) (mem_kx_iff_isIntegralAtPlace.1 hw).1, fun t ht => by
      simp only [Units.val_mul, det_mul, map_mul, valuation_det_eq_one_of_mem_kx hu, valuation_det_eq_one_of_mem_kx hw, h.2 t ht, one_mul, mul_one]⟩
  exact ⟨fun h => by simpa [mul_assoc] using this (inv_mem hu) (inv_mem hw) h, this hu hw⟩

theorem scalar_mul_comm_gl (a : Kˣ) (g : GL (Fin k) K) : sc k a * g = g * sc k a :=
  Units.ext (Matrix.scalar_commute (a : K) (fun _ => Commute.all _ _) g.val)

theorem columnLattice_det_mul_le {V : P ka K} {g c : GL (Fin k) K} (h : IsIntegralMatrixAtPlace V c) : ColumnLattice V (sc k (GeneralLinearGroup.det c) * g) ≤ ColumnLattice V (g * c) := by
  rw [columnLattice_le_iff_isIntegralAtPlace, scalar_mul_comm_gl, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let U : Matrix (Fin k) (Fin k) V.1 := fun a b => ⟨_, h a b⟩
  have : (c⁻¹ * sc k (GeneralLinearGroup.det c)).val = V.1.subtype.mapMatrix U.adjugate := by
    rw [RingHom.map_adjugate, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, show V.1.subtype.mapMatrix U = c.val from rfl, mul_adjugate]
    simp [sc, smul_eq_diagonal_mul]
  exact fun a b => this ▸ (U.adjugate a b).2

variable (H : PlacesAboveFinite X T) {g g' : ExtendedMatrixFamily X k}
include H

theorem colengthOne_bijOn_submodules (hg : IsAdelicFamily g) {V} (h1 : V.deg = 1) (hV : ¬ liesOverSet X T V) : Set.BijOn (fun c : G X k ⧸ Kx k V => FamilyModule T (g * Pi.mulSingle V c.out)) {c | IsColengthOne V c.out}
    {M' | M' ≤ FamilyModule T g ∧ ix X T M' (FamilyModule T g) = Nat.card X.kb ∧ ∀ a : RegularFunctionsOff X T, V.1.valuation a.1 < 1 → ∀ v ∈ FamilyModule T g, a • v ∈ M'} := by
  have := H.fin
  have ad : ∀ c, IsAdelicFamily (g * Pi.mulSingle V c) := fun c => B2.adelic_mul hg (B2.adelic_mulSingle _ _)
  have e1 : ∀ c, (g * Pi.mulSingle V c : ExtendedMatrixFamily X k) V = g V * c := fun c => by simp
  have e2 : ∀ c, ∀ W ≠ V, (g * Pi.mulSingle V c : ExtendedMatrixFamily X k) W = g W := fun c W e => by simp [e]
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
  have e3 : ∀ c : G X k, IsIntegralMatrixAtPlace V c → ∀ r : ℤ, V.1.valuation c.val.det = V.1.valuation t ^ r →
      ix X T (FamilyModule T (g * Pi.mulSingle V c)) (FamilyModule T g) = Nat.card X.kb ^ r.toNat := fun c hc r hr => by
    have h2 : IsIntegralMatrixAtPlace V ((g V)⁻¹ * (g V * c)) := by simpa using hc
    rw [index_familyModule_eq_relIndex H (ad c) hV (e1 c ▸ columnLattice_le_iff_isIntegralAtPlace.2 h2) (e2 c), e1, columnLattice_relIndex H.F ht h2 r (by rwa [inv_mul_cancel_left]), h1, mul_one]
  refine ⟨fun c hc => ⟨fun v hv W hW => ?_, by simpa using e3 _ hc.1 1 (by simpa using hc.2 t ht), fun a ha v hv W hW => ?_⟩, fun c _ c' _ e => ?_, fun M ⟨m1, m2, m3⟩ => ?_⟩
  · by_cases e : W = V
    · subst e; exact columnLattice_le_iff_isIntegralAtPlace.2 (by simpa using hc.1) (hv W hW)
    · exact e2 _ W e ▸ hv W hW
  · by_cases e : W = V
    · subst e; rw [e1]
      exact columnLattice_det_mul_le hc.1 (smul_mem_columnLattice_sc_mul_of_valuation_le ((ht.2 _ ha).trans (hc.2 t ht).ge) (hv W hW))
    · rw [e2 _ W e]; exact (FamilyModule T g).smul_mem a hv W hW
  · have := (familyModule_eq_iff H (ad _) (ad _)).1 e V hV
    rw [← c.out_eq, ← c'.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  obtain ⟨u, hu, -, rfl⟩ := exists_eq_familyModule_of_index_ne_zero H hg m1 (m2.trans_ne Nat.card_pos.ne')
  have h2 := (familyModule_le_iff H hg hu).1 m1
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) ((g V)⁻¹ * u V)
  have h3 : FamilyModule T (g * Pi.mulSingle V ((g V)⁻¹ * u V * h)) = FamilyModule T u := by
    refine (familyModule_eq_iff H (ad _) hu).2 fun W hW => ?_
    by_cases e : W = V
    · subst e; simp [mul_assoc]
    rw [e2 _ W e]
    obtain ⟨b, hb, b1, b2⟩ := exists_approx_at_place_small_elsewhere H hW (Finsupp.single V 1 + Finsupp.single W 1)
      (fun U _ => add_nonneg (Finsupp.single_nonneg.2 zero_le_one U) (Finsupp.single_nonneg.2 zero_le_one U)) 1 (one_mem _)
    obtain ⟨s, hs⟩ := exists_isUnif_of_isFunField₂ H.F W
    have b3 : W.1.valuation b = 1 := by
      rw [← sub_sub_cancel 1 b]
      exact Valuation.map_one_sub_of_lt _ ((b1 s hs).trans_lt (by simpa [e] using hs.1))
    have b4 : V.1.valuation b < 1 := (b2 V hV (Ne.symm e) t ht).trans_lt (by simpa [e] using ht.1)
    have b0 : b ≠ 0 := by rintro rfl; simp at b3
    refine inv_mul_mem_kx_of_columnLattice_eq (le_antisymm ((columnLattice_le_sc_mul_of_valuation_eq_one (a := Units.mk0 b b0) b3).trans ?_) (h2 W hW))
    refine (familyModule_le_iff H hu (B2.adelic_mul (isAdelicFamily_const H.F (sc k (Units.mk0 b b0))) hg)).1 (fun v hv => ?_) W hW
    rw [← smul_inv_smul₀ b0 v] at hv ⊢
    exact m3 ⟨b, hb⟩ b4 _ fun U hU => (smul_mem_columnLattice_sc_mul_iff (a := Units.mk0 b b0)).1 (hv U hU)
  refine ⟨(((g V)⁻¹ * u V : G X k) : G X k ⧸ Kx k V), ?_, by simp only [hh, h3]⟩
  have h4 := isIntegralAtPlace_mul (columnLattice_le_iff_isIntegralAtPlace.1 (h2 V hV)) (mem_kx_iff_isIntegralAtPlace.1 h.2).1
  obtain ⟨r, hr⟩ := IdeleDivisorExistence.ord_ex H.F V _ (Matrix.isUnits_det_units ((g V)⁻¹ * u V * h.1)).ne_zero
  have h5 := e3 _ h4 r (hr t ht)
  rw [h3, m2, eq_comm, Nat.pow_eq_self_iff Finite.one_lt_card] at h5
  obtain rfl : r = 1 := by omega
  rw [Set.mem_ofPred_eq, hh]
  exact ⟨h4, by simpa only [zpow_one] using hr⟩

theorem finite_isColengthOne_cosets {V} (h1 : V.deg = 1) (hV : ¬ liesOverSet X T V) : {c : G X k ⧸ Kx k V | IsColengthOne V c.out}.Finite := by
  have := H.fin
  have hg : IsAdelicFamily (1 : ExtendedMatrixFamily X k) := B2.ad_of_forall_mem_Kx fun _ => one_mem _
  exact (colengthOne_bijOn_submodules H hg h1 hV).finite_iff_finite.2 ((finite_submodules_of_index H hg Nat.card_pos.ne').subset fun M h => ⟨h.1, h.2.1⟩)

theorem hk_one_eq_cn_singleton {s V} {φ : ExtendedMatrixFamily X k → Om} {f : AffineRingSubmodule X T k → Om} {M} (h1 : V.deg = 1) (hV : ¬ liesOverSet X T V) (h : ∀ g M, IsModuleOfFamily X T s g M → φ g = f M)
    (hM : IsModuleOfFamily X T s g M) : hk V 1 φ g = cn X T [V] M f := by
  obtain ⟨a, b, rfl⟩ := mo_iff_ad_and_eq_familyModule.1 hM
  refine Eq.trans ?_ (finsum_mem_eq_of_bijOn _ (colengthOne_bijOn_submodules H a h1 hV) fun c _ => h (g * Pi.mulSingle V c.out) _
    (mo_iff_ad_and_eq_familyModule.2 ⟨B2.adelic_mul a (B2.adelic_mulSingle _ _), fun W hW => ?_, rfl⟩))
  · refine finsum_congr fun c => ?_
    rw [hecke_one_eq_ite_colengthOne H.F, finsum_eq_if]; simp
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (by rintro rfl; exact hV hW), mul_one, b W hW]

omit H in
theorem moduleHeckeComparison_of_adelesAndModules : E0 → AdelicFamilyFactOverPlaceSet → ModuleHeckeComparison := fun h _ _ _ _ _ _ _ _ _ _ _ hX _ _ _ _ _ _ _ _ hT h1 hV e hM =>
  hk_one_eq_cn_singleton (placesAboveFinite_of_nonempty h hX hT) h1 hV e hM
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
