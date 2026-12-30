import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerDecay
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2
def tI (R : Type) [CommRing R] : GL (Fin k) R →* GL (Fin k) R where
  toFun c := ⟨(c⁻¹).valᵀ, c.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one], by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp only [_root_.mul_inv_rev, Units.val_mul, transpose_mul]
theorem transposeInverse_transposeInverse₃ {R : Type} [CommRing R] (c : GL (Fin k) R) : tI R (tI R c) = c := by ext1; rfl
theorem familyTransposeInverse_apply (g : Fam ka K k) (V) : dv g V = tI K (g V) := by
  have : ((g V)⁻¹.valᵀ).det ≠ 0 := (tI K (g V)).det_ne_zero
  ext1
  rw [dv, gl, dif_pos this]; rfl
theorem familyTransposeInverse_mul (g h : Fam ka K k) : dv (g * h) = dv g * dv h := by ext1 V; simp [familyTransposeInverse_apply]
theorem familyTransposeInverse_involutive (g : Fam ka K k) : dv (dv g) = g := by ext1 V; simp [familyTransposeInverse_apply, transposeInverse_transposeInverse₃]
variable {x : P ka K}
theorem dv_mulSingle (c : GL (Fin k) K) : dv (Pi.mulSingle x c : Fam ka K k) = Pi.mulSingle x (tI K c) := by
  ext1 V
  by_cases h : V = x
  · subst h; simp [familyTransposeInverse_apply]
  · simp [familyTransposeInverse_apply, h]
theorem tI_iK_comm (h : GL (Fin k) x.1) : tI K (iK x h) = iK x (tI _ h) := by ext1; rfl
theorem tI_mem_Kx {h : GL (Fin k) K} (hh : h ∈ Kx k x) : tI K h ∈ Kx k x := by
  obtain ⟨u, rfl⟩ := hh
  exact ⟨_, (tI_iK_comm u).symm⟩
theorem isAdelicFamily_dv {g : Fam ka K k} (h : IsAdelicFamily g) : IsAdelicFamily (dv g) := Set.Finite.subset h fun V hV e => hV (familyTransposeInverse_apply g V ▸ tI_mem_Kx e)
theorem rK_mul (a b : GL (Fin k) x.1) : rK x (a * b) = rK x a * rK x b := Matrix.map_mul
theorem rK_one : rK x (1 : GL (Fin k) x.1) = 1 := by simp [rK]
theorem rK_tI_eq_transpose_inv (a : GL (Fin k) x.1) : rK x (tI _ a) = (rK x a⁻¹)ᵀ := rfl
theorem red_mul {a b : GL (Fin k) K} (ha : Lo.Int x.1 a) (hb : Lo.Int x.1 b) : (a * b).val.map (red x) = a.val.map (red x) * b.val.map (red x) := by
  ext i j
  exact congrFun (red_vecMul (a.val i) b.val (ha i) hb).2 j
def dualResidueVectorForm (f : ResidueVectorForm Om x k) : ResidueVectorForm Om x k := fun g => f (dv g)
theorem dY_involutive (f : ResidueVectorForm Om x k) : dualResidueVectorForm (dualResidueVectorForm f) = f := by ext g; simp [dualResidueVectorForm, familyTransposeInverse_involutive]
theorem lYp_dY_of_lYm {f : ResidueVectorForm Om x k} (h : LYm x f) : LYp x (dualResidueVectorForm f) := ⟨fun _ => h.1 _, fun g u y => by
  simp only [dualResidueVectorForm, familyTransposeInverse_mul, dv_mulSingle, tI_iK_comm, h.2, rK_tI_eq_transpose_inv, mulVec_transpose, vecMul_vecMul, ← rK_mul, mul_inv_cancel, rK_one, vecMul_one]⟩
theorem lYm_dY_of_lYp {f : ResidueVectorForm Om x k} (h : LYp x f) : LYm x (dualResidueVectorForm f) := ⟨fun _ => h.1 _, fun g u y => by
  simp only [dualResidueVectorForm, familyTransposeInverse_mul, dv_mulSingle, tI_iK_comm]
  rw [← h.2 (dv g) (tI _ u), rK_tI_eq_transpose_inv, vecMul_transpose, mulVec_mulVec, ← rK_mul, inv_mul_cancel, rK_one, one_mulVec]⟩
def dC (C : Submodule Om (Fam ka K k → Om)) : Submodule Om (Fam ka K k → Om) := C.comap (LinearMap.funLeft Om Om dv)
theorem tr_dC_of_tr {C : Submodule Om (Fam ka K k → Om)} (h : Tr x C) : Tr x (dC C) := fun φ hφ u => by
  have := h _ hφ (tI K u)
  change (fun g => φ (dv (g * _))) ∈ C at this
  simp only [familyTransposeInverse_mul, dv_mulSingle, transposeInverse_transposeInverse₃] at this
  exact this
theorem dY_mem_YP_dC_of_mem_YM {C : Submodule Om (Fam ka K (k + 1) → Om)} {f : ResidueVectorForm Om x k} (h : f ∈ ResidueVectorFormsWithValuesIn x C) : dualResidueVectorForm f ∈ RowEquivariantSubmodule x (dC C) :=
  ⟨lYp_dY_of_lYm h.1, fun y => by
    change (fun g => dualResidueVectorForm (dualResidueVectorForm f) g y) ∈ C
    rw [dY_involutive]; exact h.2 y⟩
theorem dY_mem_YM_of_mem_YP_dC {C : Submodule Om (Fam ka K (k + 1) → Om)} {f : ResidueVectorForm Om x k} (h : f ∈ RowEquivariantSubmodule x (dC C)) : dualResidueVectorForm f ∈ ResidueVectorFormsWithValuesIn x C := ⟨lYm_dY_of_lYp h.1, h.2⟩
theorem finite_YP_dC_of_finite_YM (C : Submodule Om (Fam ka K (k + 1) → Om)) [Module.Finite Om (ResidueVectorFormsWithValuesIn x C)] : Module.Finite Om (RowEquivariantSubmodule x (dC C)) :=
  Module.Finite.of_injective (⟨⟨fun f => ⟨dualResidueVectorForm f.1, dY_mem_YM_of_mem_YP_dC f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : RowEquivariantSubmodule x (dC C) →ₗ[Om] ResidueVectorFormsWithValuesIn x C) fun a b e =>
    Subtype.ext (by rw [← dY_involutive a.1, ← dY_involutive b.1]; exact congrArg (fun z => dualResidueVectorForm z.1) e)
theorem Rm_eq_dY_heckeSumOnFamilies (F : AdditiveCharacterFrame ka K Om) (n : ℕ) {f : ResidueVectorForm Om x k} (hf : LYm x f) : ResidueFormHeckeOperator F x n f = dualResidueVectorForm (HeckeSumOnFamilies x (Lo.Len x.1 (F.pi x) · n) (dualResidueVectorForm f)) := by
  ext g y
  let σ : GL (Fin (k + 1)) K ⧸ Kx _ x → GL (Fin (k + 1)) K ⧸ Kx _ x := fun c => QuotientGroup.mk (tI K (Quotient.out c))
  have hσ : Function.Involutive σ := by
    intro c
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Kx _ x) (tI K (Quotient.out c))
    simp only [σ, hu, map_mul, transposeInverse_transposeInverse₃]
    rw [QuotientGroup.mk_mul_of_mem _ (tI_mem_Kx u.2), QuotientGroup.out_eq']
  symm
  simp only [dualResidueVectorForm, HeckeSumOnFamilies, ResidueFormHeckeOperator, lc, familyTransposeInverse_mul, familyTransposeInverse_involutive, dv_mulSingle]
  refine finsum_eq_of_bijective σ hσ.bijective fun c => ?_
  obtain ⟨⟨_, u, rfl⟩, hu⟩ := QuotientGroup.mk_out_eq_mul (Kx _ x) (tI K (Quotient.out c))
  have hu' : iK x u ∈ Kx _ x := ⟨u, rfl⟩
  simp only [σ, hu]
  generalize Quotient.out c = c
  have e : Lo.Len x.1 (F.pi x) c n ↔ Lo.Len x.1 (F.pi x) (tI K c)⁻¹ n :=
    and_congr ⟨fun h a b => h b a, fun h a b => h b a⟩ (by rw [← det_transpose]; rfl)
  rw [_root_.mul_inv_rev]
  refine finsum_congr_Prop (propext (e.trans ⟨fun q => ((biinvariant_length _ n _ q).2 _ (inv_mem hu')).1, fun q => ?_⟩)) fun q => ?_
  · simpa only [mul_inv_cancel_left] using ((biinvariant_length _ n _ q).2 _ hu').1
  · rw [Pi.mulSingle_mul, ← mul_assoc, hf.2, mulVec_mulVec, ← map_red_iK_eq_rK, ← red_mul (int_K hu') q.1, mul_inv_cancel_left, ← mulVec_transpose]
    rfl
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}
theorem WhittakerTranslateFrame.ec_inv_comp_dv (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} (hS : S.Nonempty) {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq S A φ) : IsCuspidalEigenformOrZero sq S A.inv fun g => φ (dv g) := by
  refine ⟨fun g hg => h.1 _ fun e => hg (familyTransposeInverse_involutive g ▸ isAdelicFamily_dv e), ?_⟩
  rcases h.2 with rfl | ⟨hc, N, h1, h2⟩
  · exact Or.inl rfl
  exact Or.inr ⟨(E.p.r0 ka K Om gen K0 om ψ _ E.fr sq S A E.sq hS hc).1, N, (E.p.dv ka K Om gen K0 om ψ _ E.fr N 0 φ).1 h1, fun V hV => ⟨(h2 V hV).1,
    (E.p.tw ka K Om gen K0 om ψ _ E.fr sq N φ φ V _ E.sq (au_top_of_isC0_of_adelic_cst E.cst h1) (h2 V hV).1 (h2 V hV).2).2.2.2.2 (E.cusp_ne hc hV).2⟩⟩
theorem WhittakerTranslateFrame.dC_le_ES_inv (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} (hS : S.Nonempty) {C : Submodule Om (Fam ka K (k + 1) → Om)} (h : C ≤ E.CuspidalEigenspace k S A) : dC C ≤ E.CuspidalEigenspace k S A.inv := fun φ hφ => by
  have := E.ec_inv_comp_dv hS (h hφ)
  simp only [LinearMap.funLeft_apply, familyTransposeInverse_involutive] at this
  exact this

theorem WhittakerTranslateFrame.fin (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A V} (hV : V ∉ S) {N : B.HDiv ka K} (hN : 0 ≤ N) (Y : Submodule Om (ResidueVectorForm Om x k))
    (h : ∀ f ∈ Y, ∀ y, IsCuspidalEigenformOrZero sq S A (fun g => f g y) ∧ ∀ g u, IsAdelicFamily g → IsInPrincipalCongruenceLevel N u → f (g * u) y = f g y) : Module.Finite Om Y := by
  obtain ⟨-, ψ', hF, -⟩ := E.loc x
  have := hF.1
  have g0 := E.p.g0 ka K Om gen K0 om ψ (k + 1) E.fr
  let e : ℤ := (k + 1 : ℕ) * V.deg
  have he : 0 < e := by have := E.deg V; positivity
  have hX := (Set.finite_Ico 0 e).biUnion fun d _ => E.p.fs ka K Om gen K0 om ψ (k + 1) E.fr N d
  have := hX.to_subtype
  refine Module.Finite.of_injective ((LinearMap.funLeft Om _ (fun c : hX.toFinset => Quot.out c.1)).comp Y.subtype) ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
  ext g y
  obtain ⟨h0, hK⟩ := h f f.2 y
  rcases h0.2 with e0 | ⟨hc, N', h1, h2⟩
  · exact congrFun e0 g
  by_cases ag : IsAdelicFamily g
  swap
  · exact h0.1 g ag
  have c0 : IsCuspFormWithoutCentralCharacter N fun g => f.1 g y := ⟨hN, h1.2.1, hK, h1.2.2.2⟩
  have base : ∀ d ∈ Set.Ico 0 e, ∀ g, IsAdelicFamily g → IsDeg g d → f.1 g y = 0 := by
    intro d hd g ag dg
    by_contra hne
    have inv : ∀ a b, Relation.EqvGen (fun g g' : Fam ka K (k + 1) => ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g' = FunctionFieldLanglands.cst γ * g * h) a b →
        ((IsAdelicFamily a ∧ IsDeg a d ∧ f.1 a y ≠ 0) ↔ (IsAdelicFamily b ∧ IsDeg b d ∧ f.1 b y ≠ 0)) := by
      have one : ∀ a γ h, IsInPrincipalCongruenceLevel N h → (IsAdelicFamily a ∧ IsDeg a d ∧ f.1 a y ≠ 0) → (IsAdelicFamily (FunctionFieldLanglands.cst γ * a * h) ∧ IsDeg (FunctionFieldLanglands.cst γ * a * h) d ∧ f.1 (FunctionFieldLanglands.cst γ * a * h) y ≠ 0) := by
        intro a γ u hu ha
        have i := ((g0.2.2 N hN).2.2.2 d _ (au_top_of_isC0_of_adelic_cst E.cst c0)).1 a (FunctionFieldLanglands.cst γ) (Subgroup.subset_closure ⟨γ, trivial, rfl⟩) u (((g0.2.2 N hN).1 u).2 hu)
        rw [cut, cut, if_pos (⟨ha.1, ha.2.1⟩ : IsAdelicFamily a ∧ IsDeg a d)] at i
        split_ifs at i with j
        · exact ⟨j.1, j.2, i ▸ ha.2.2⟩
        · exact absurd i.symm ha.2.2
      intro a b hab
      induction hab with
      | rel a b r =>
        obtain ⟨γ, u, hu, rfl⟩ := r
        refine ⟨one a γ u hu, fun hb => ?_⟩
        have := one _ γ⁻¹ u⁻¹ (((g0.2.2 N hN).1 _).1 (inv_mem (((g0.2.2 N hN).1 u).2 hu))) hb
        rwa [show FunctionFieldLanglands.cst γ⁻¹ * (FunctionFieldLanglands.cst γ * a * u) * u⁻¹ = a by ext1 V; simp [FunctionFieldLanglands.cst, mul_assoc]] at this
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
    have := (inv _ _ (Quot.eqvGen_exact (Quot.out_eq (Quot.mk _ g)))).2 ⟨ag, dg, hne⟩
    exact this.2.2 (congrFun (congrFun hf ⟨Quot.mk _ g, hX.mem_toFinset.2 (Set.mem_biUnion hd ⟨this.1, this.2.1, _, c0, this.2.2⟩)⟩) y)
  let z : Fam ka K (k + 1) := Pi.mulSingle V (Lo.pw (pi V) 1)
  have az : IsAdelicFamily z := ad_single _ _
  have hz : ∀ g, IsAdelicFamily g → f.1 (g * z) y = (A V).prod * f.1 g y :=
    ((E.p.tw ka K Om gen K0 om ψ _ E.fr sq N' _ 0 V _ E.sq (au_top_of_isC0_of_adelic_cst E.cst h1) (h2 V hV).1 (h2 V hV).2).2.2.1 _ (E.un V)).1
  have p0 : (A V).prod ≠ 0 := Multiset.prod_ne_zero (E.cusp_ne hc hV).2
  have dz : IsDeg z e := ⟨Finsupp.single V (k + 1 : ℕ), Finsupp.sum_single_index (by simp), fun U t ht => by
    by_cases i : U = V
    · subst i; rw [unif_eq ht (E.un U), Finsupp.single_eq_same, zpow_natCast]; simp [z, Lo.pw]
    · simp [z, i]⟩
  have dz' : IsDeg z⁻¹ (0 - e) := by
    have := (g0.1 _ z (g0.2.1 1).1 az).2.2 _ _ (g0.2.1 1).2 dz
    rwa [show (FunctionFieldLanglands.cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul] at this
  have per : Function.Periodic (fun d => ∀ g, IsAdelicFamily g → IsDeg g d → f.1 g y = 0) e := fun d => propext ⟨fun H g ag dg => by
      have := H (g * z) (ad_mul ag az) (by simpa using (g0.1 g _ ag (ad_inv az)).2.2 _ _ dg dz')
      rw [hz g ag] at this
      exact (mul_eq_zero.1 this).resolve_left p0, fun H g ag dg => by
      have := hz _ (ad_mul ag (ad_inv az))
      rw [H _ (ad_mul ag (ad_inv az)) (by simpa using (g0.1 g _ ag az).2.2 _ _ dg dz)] at this
      simpa using this⟩
  obtain ⟨d, hd⟩ := (g0.1 g g ag ag).2.1.exists
  obtain ⟨d', hd', i⟩ := per.exists_mem_Ico₀ he d
  exact (i.mpr (base d' hd')) g ag hd
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
