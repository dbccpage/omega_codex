import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.FiniteDimension
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K} {A : Sat ka K Om} {η : Om}
abbrev IsHeckeRootBoundFrame (F : AdditiveCharacterFrame ka K Om) : Prop := WhittakerTranslateFrame F.gen (F.D - (2 * F.m) • FunctionFieldLFunctionRoots.fD F.S) F.om F.ψ F.pi F.sq
theorem k0 {V} (h : V ∉ F.S) (h0 : F.D V = 0) : (F.D - (2 * F.m) • FunctionFieldLFunctionRoots.fD F.S) V = 0 := by
  simp [FunctionFieldLFunctionRoots.fD, h0, Finsupp.finset_sum_apply, Finsupp.single_apply, h]
def Cen (φ : Fam ka K k → Om) : Prop := ∃ M, 1 ≤ M ∧ ∀ g z, IsAdelicFamily g → IsAdelicFamily z → z ∈ Subgroup.center (Fam ka K k) → φ (z ^ M * g) = φ g
theorem ad_pow {z : Fam ka K k} (h : IsAdelicFamily z) (n : ℕ) : IsAdelicFamily (z ^ n) := Set.Finite.subset h fun _ hV e => hV (pow_mem e n)
theorem ec_and_cen_of_dat {R} {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) : IsCuspidalEigenformOrZero F.sq R A φ ∧ Cen φ := by
  rcases h.2.1 with rfl | h1
  · exact ⟨isCuspidalEigenformOrZero_zero _ _, 1, le_rfl, fun _ _ _ _ _ => rfl⟩
  · have ⟨N, a, _, c⟩ := h1
    exact ⟨⟨h.1, Or.inr ⟨⟨by omega, φ, h1⟩, N, isC0_of_isFiniteOrderCuspForm₂ a, fun V hV => c V fun e => hV (mem_valuationSubring_set_iff.1 e)⟩⟩, a.2.2.2.1⟩
theorem eq_zero_or_eig_of_ec_of_cen {R} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero F.sq R A φ) (hc : Cen φ) : φ = 0 ∨ Eig F.sq (pl R) φ A := by
  by_cases e : φ = 0
  · exact Or.inl e
  obtain ⟨-, N, a, b⟩ := h.2.resolve_left e
  obtain ⟨g, hg⟩ := Function.ne_iff.1 e
  exact Or.inr ⟨N, ⟨a.1, a.2.1, a.2.2.1, hc, a.2.2.2⟩, ⟨g, by_contra fun n => hg (h.1 g n), hg⟩, fun V hV => b V fun e => hV (mem_valuationSubring_set_iff.2 e)⟩
theorem dat_lin (E : IsHeckeRootBoundFrame F) {R} {φ φ' : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) (h' : Dat F R A η φ') (c : Om) : Dat F R A η (c • φ + φ') := by
  have e := E.ec_smul_add (ec_and_cen_of_dat h).1 (ec_and_cen_of_dat h').1 c
  obtain ⟨M, m1, m2⟩ := (ec_and_cen_of_dat h).2
  obtain ⟨M', m1', m2'⟩ := (ec_and_cen_of_dat h').2
  refine ⟨e.1, eq_zero_or_eig_of_ec_of_cen e ⟨M * M', Nat.mul_pos m1 m1', fun g z a b d => ?_⟩, fun g u hu => ?_, fun b g hb => ?_⟩
  · have i := m2 g _ a (ad_pow b M') (pow_mem d _)
    have j := m2' g _ a (ad_pow b M) (pow_mem d _)
    rw [← pow_mul] at i j
    rw [mul_comm M'] at i
    simp [i, j]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * h.2.2.1 g u hu + h'.2.2.1 g u hu
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * h.2.2.2 b g hb + h'.2.2.2 b g hb
theorem dat_zero {R} : Dat F R A η (0 : Fam ka K (k + 1) → Om) := ⟨fun _ _ => rfl, Or.inl rfl, by simp, by simp⟩
def EigenformDataSubmodule (E : IsHeckeRootBoundFrame F) (k : ℕ) (R : Finset (P ka K)) (A : Sat ka K Om) (η : Om) : Submodule Om (Fam ka K (k + 1) → Om) where
  carrier := {φ | Dat F R A η φ}
  zero_mem' := dat_zero
  add_mem' := fun ha hb => by simpa using dat_lin E ha hb 1
  smul_mem' := fun c a ha => by simpa using dat_lin E ha dat_zero c
theorem eigenformDataSubmodule_translate (E : IsHeckeRootBoundFrame F) {R} (hx : x ∈ R) (hv : x ≠ F.v) (h0 : F.D x = 0) : Tr x (EigenformDataSubmodule E k R A η) := by
  intro φ h u
  have e := E.ec_right_translate (ec_and_cen_of_dat h).1 (onS_mulSingle_of_mem hx u)
  obtain ⟨M, m1, m2⟩ := (ec_and_cen_of_dat h).2
  refine ⟨e.1, eq_zero_or_eig_of_ec_of_cen e ⟨M, m1, fun g z a b d => ?_⟩, fun g w hw => ?_, fun b g hb => ?_⟩
  · simpa only [mul_assoc] using m2 _ z (ad_mul a (ad_single x u)) b d
  · have := h.2.2.1 (g * Pi.mulSingle x u) w hw
    rwa [mul_assoc, single_comm (Pi.mulSingle_eq_of_ne hv _), ← mul_assoc] at this
  · have := h.2.2.2 b (g * Pi.mulSingle x u) hb
    rwa [mul_assoc, single_comm ((hb.1 x hv).trans (by rw [h0]; exact diagonalPow_zero₂ _)), ← mul_assoc] at this
theorem div_zpow_mem_of_valuation_le {V : P ka K} {π : Kˣ} {a : K} {n : ℤ} (h : V.1.valuation a ≤ V.1.valuation π ^ n) : a / (π : K) ^ n ∈ V.1 := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_zpow₀]
  exact div_le_one_of_le₀ h zero_le'
theorem dat_lvl (E : IsHeckeRootBoundFrame F) (ok : F.IsAdmissibleAdditiveCharacterFrame) (hv : x ≠ F.v) {φ : Fam ka K (k + 1) → Om} (h : Dat F {F.v, x} A η φ)
    (hx : ∀ g u, rK x u = 1 → φ (g * Pi.mulSingle x (iK x u)) = φ g) (g u : Fam ka K (k + 1)) (ag : IsAdelicFamily g) (hu : IsInPrincipalCongruenceLevel (lvl F x) u) : φ (g * u) = φ g := by
  rcases (ec_and_cen_of_dat h).1.2 with rfl | ⟨-, N, h1, h2⟩
  · rfl
  let w : Fam ka K (k + 1) := fun V => if V ∈ ({F.v, x} : Finset _) then 1 else u V
  have e : u = w * Pi.mulSingle F.v (u F.v) * Pi.mulSingle x (u x) := by
    ext1 V
    by_cases a : V = x
    · subst a; simp [w, hv]
    · by_cases b : V = F.v
      · subst b; simp [w, a]
      · simp [w, a, b]
  have hw : IsInPrincipalCongruenceLevel N w := fun V => by
    simp only [w]
    split_ifs with a
    · exact cong_one _ _
    · have := hu V
      rw [(h2 V a).1]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at a
      simpa [lvl, a.1, a.2] using this
  have cx : Cong x 1 (u x) := by simpa [lvl, hv] using hu x
  have cv : Cong F.v 2 (u F.v) := by simpa [lvl, hv.symm] using hu F.v
  obtain ⟨⟨y, hy⟩, cx⟩ := cx
  have r : rK x y = 1 := by
    rw [← sub_eq_zero]
    ext i j
    have a : (rK x y - 1) i j = IsLocalRing.residue x.1 ((y.val - 1) i j) := by
      by_cases e : i = j <;> simp [one_apply, e]
    have b : ((u x).val - 1) i j = ((y.val - 1) i j : x.1) := by
      rw [← hy]; by_cases e : i = j <;> simp [one_apply, e]
    rw [a, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← b]
    exact (cx _ (E.un x) i j).trans_lt (by simpa using (E.un x).1)
  have dvv : ∀ n : ℤ, n ≤ 2 → ∀ i j, ((u F.v).val - 1) i j / (F.pi F.v : K) ^ n ∈ F.v.1 := fun n hn i j => div_zpow_mem_of_valuation_le ((cong_mono (E.un _) hn cv).2 _ (E.un _) i j)
  have t := h.2.2.1 (g * w) (u F.v) fun a b => dvv _ (by split_ifs <;> simp) a b
  obtain ⟨-, ψ', hF, hψ⟩ := E.loc F.v
  have p : ∀ a ∈ F.v.1, F.ps F.v a = 1 := fun a ha => by
    have := hψ a
    rw [k0 ok.2.2.2.2.1 ok.2.2.2.2.2.1, zpow_zero, div_one, hF.2.2.2.2.1 a ha] at this
    exact this.symm
  rw [p _ (add_mem ?_ (by simpa using dvv 2 le_rfl _ _)), mul_one] at t
  · rw [e, ← mul_assoc, ← mul_assoc, ← hy, hx _ _ r, t, h1.2.2.1 g w ag hw]
  · rw [Lo.sd, Finset.sum_div]
    exact sum_mem fun i _ => by simpa [(Fin.castSucc_lt_succ).ne] using dvv 1 (by norm_num) i.castSucc i.succ

theorem vecMul_rK_bijective (u : GL (Fin k) x.1) : Function.Bijective fun y => vecMul y (rK x u) :=
  Function.bijective_iff_has_inverse.2 ⟨fun y => vecMul y (rK x u⁻¹), fun y => by simp [← rK_mul, rK_one], fun y => by simp [← rK_mul, rK_one]⟩
theorem mv_bij (u : GL (Fin k) x.1) : Function.Bijective (mulVec (rK x u)) :=
  Function.bijective_iff_has_inverse.2 ⟨mulVec (rK x u⁻¹), fun y => by simp [← rK_mul, rK_one], fun y => by simp [← rK_mul, rK_one]⟩
theorem fourierTransform_mem_submodule [Finite (Lo.κ x.1)] {C : Submodule Om (Fam ka K (k + 1) → Om)} {f : ResidueVectorForm Om x k} (h : ∀ y, (fun g => f g y) ∈ C) (s y) : (fun g => Cv.FT F x s f g y) ∈ C := by
  have := Fintype.ofFinite (Lo.κ x.1)
  have : (fun g => Cv.FT F x s f g y) = ∑ ξ, residueAdditiveCharacter F x (((s : ℤ) : Lo.κ x.1) * (y ⬝ᵥ ξ)) • fun g => f g ξ := by
    ext g; simp [Cv.FT, finsum_eq_sum_of_fintype]
  rw [this]
  exact C.sum_mem fun _ _ => C.smul_mem _ (h _)
theorem fourierTransform_mem_rowEquivariantSubmodule [Finite (Lo.κ x.1)] {C : Submodule Om (Fam ka K (k + 1) → Om)} (hA : ∀ φ ∈ C, (∀ g, ∀ h ∈ Kx _ x, φ (g * Pi.mulSingle x h) = φ g) → φ = 0)
    {f : ResidueVectorForm Om x k} (h : f ∈ ResidueVectorFormsWithValuesIn x C) (s) : Cv.FT F x s f ∈ RowEquivariantSubmodule x C := by
  have e : ∀ g u y, Cv.FT F x s f (g * Pi.mulSingle x (iK x u)) (vecMul y (rK x u)) = Cv.FT F x s f g y := fun g u y =>
    finsum_eq_of_bijective _ (mv_bij u) fun ξ => by rw [h.1.2, dotProduct_mulVec]
  refine ⟨⟨congrFun (hA _ (fourierTransform_mem_submodule h.2 s 0) ?_), e⟩, fourierTransform_mem_submodule h.2 s⟩
  rintro g _ ⟨u, rfl⟩
  simpa using e g u 0
theorem ft_mem_YM_of_mem_YP [Finite (Lo.κ x.1)] {C : Submodule Om (Fam ka K (k + 1) → Om)} (hA : ∀ φ ∈ C, (∀ g, ∀ h ∈ Kx _ x, φ (g * Pi.mulSingle x h) = φ g) → φ = 0)
    {f : ResidueVectorForm Om x k} (h : f ∈ RowEquivariantSubmodule x C) (s) : Cv.FT F x s f ∈ ResidueVectorFormsWithValuesIn x C := by
  have e : ∀ g u y, Cv.FT F x s f (g * Pi.mulSingle x (iK x u)) y = Cv.FT F x s f g (mulVec (rK x u) y) := fun g u y =>
    (finsum_eq_of_bijective _ (vecMul_rK_bijective u) fun ξ => by rw [h.1.2, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]).symm
  refine ⟨⟨congrFun (hA _ (fourierTransform_mem_submodule h.2 s 0) ?_), e⟩, fourierTransform_mem_submodule h.2 s⟩
  rintro g _ ⟨u, rfl⟩
  simpa using e g u 0
theorem jj (E : IsHeckeRootBoundFrame F) {C : Submodule Om (Fam ka K (k + 1) → Om)} (hC : Tr x C) {f : ResidueVectorForm Om x k} (h : f ∈ ResidueVectorFormsWithValuesIn x C) : ResidueVectorTransform F x f ∈ RowEquivariantSubmodule x C ∧ (ResidueVectorTransform F x f = 0 → f = 0) := by
  obtain ⟨-, ψ', hF, -⟩ := E.loc x
  have ex := fun g => (E.p.ch K x.1 _ Om ψ' k hF).1 _ ((forall_ym_lc_iff_lYm f).2 h.1 g)
  have a : ∀ g J, Lo.IsResidueFunctionTransform x.1 (F.pi x) (lc x f g) J → ResidueVectorTransform F x f g = J 1 := fun g J hJ => by
    rw [ResidueVectorTransform, dif_pos (ex g).exists, (ex g).unique (ex g).exists.choose_spec hJ]
  have l : LYp x (ResidueVectorTransform F x f) := (forall_yp_lc_iff_lYp _).1 fun g => by
    obtain ⟨J, hJ⟩ := (ex g).exists
    have : lc x (ResidueVectorTransform F x f) g = J := funext fun c => by
      rw [lc, a _ (fun c' => J (c * c')) ⟨(forall_ym_lc_iff_lYm f).2 h.1 _, ⟨fun _ => hJ.2.1.1 _, fun c' u y => by simpa only [mul_assoc] using hJ.2.1.2 (c * c') u y⟩,
        fun c' => by simpa only [lc, mul_assoc, Pi.mulSingle_mul] using hJ.2.2 (c * c')⟩, mul_one]
    exact this ▸ hJ.2.1
  have b : ∀ g, ResidueVectorTransform F x f g (Pi.single (Fin.last k) 1) = f (g * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1))) (Pi.single (Fin.last k) 1) := fun g => by
    obtain ⟨J, hJ⟩ := (ex g).exists
    rw [a g J hJ, hJ.2.2, one_mul, lc]
  refine ⟨⟨l, fun y => ?_⟩, fun z => ?_⟩
  · by_cases e : y = 0
    · simp only [e, l.1]; exact C.zero_mem
    · obtain ⟨u, rfl⟩ := row_tr y e (Fin.last k)
      simp only [vecMul_reduction_eq_translate_of_lYp l, b]
      exact hC _ (hC _ (h.2 _) _) _
  · ext g y
    by_cases e : y = 0
    · rw [e, h.1.1]; rfl
    · obtain ⟨u, rfl⟩ := col_tr y e (Fin.last k)
      have := b (g * Pi.mulSingle x (iK x u) * (Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1)))⁻¹)
      rw [inv_mul_cancel_right, z, h.1.2] at this
      exact this.symm
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
