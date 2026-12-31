import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.SplitOverAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.PointsSeparateElements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.PointCountEqRank
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishingAndRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.KernelIffTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompactSmall
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTrivialKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.ClosedImmersionBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianEtaleLocalTrivialization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.LocalThetaStructureOfSymmetric
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem cl_tensorPower_pullback (φ : Hom X Y) {M : Y.A.Modules} (hM : Inv M) (c : ℕ) :
    cl (tp (pb (Hom.m φ) M) c) (invertible_tensorPower (invertible_pullback _ hM) c) = c • pbc (Hom.m φ) (cl M hM) := by
  rw [cl_tensorPower (invertible_pullback _ hM), cl_pullback₂]

theorem sameCl_tensorPower_pullback_iff (φ : Hom X Y) {M : Y.A.Modules} (hM : Inv M) {N : X.A.Modules} (hN : Inv N)
    (c c' : ℕ) : SameCl X (tp (pb (Hom.m φ) M) c') (tp N c) ↔ ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x y : X.Pt t),
      c' • bil (cl M hM) (Hom.app φ t x) (Hom.app φ t y) = c • bil (cl N hN) x y := by
  rw [sameCl_iff (invertible_tensorPower (invertible_pullback _ hM) c') (invertible_tensorPower hN c), cl_tensorPower_pullback φ hM, cl_tensorPower hN]
  simp only [bil_nsmul, bil_picPullback_eq_bil_app]

theorem hom_app_id {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem oLinear_id {T : Type} [CommRing T] {O : Type} [Ring O] {X : AbS T g} (i : O →+* End X) :
    IsOrderLinearHom i i (Hom.id X) := fun b => Hom.ext' (by
  simp only [Hom.comp_m]; exact (Category.comp_id _).trans (Category.id_comp _).symm)

theorem oLinear_comp {T : Type} [CommRing T] {O : Type} [Ring O] {X : AbS T g} {Y : AbS T g'} {Z : AbS T g''}
    {i : O →+* End X} {j : O →+* End Y} {k : O →+* End Z} {φ : Hom X Y} {ψ : Hom Y Z}
    (h1 : IsOrderLinearHom i j φ) (h2 : IsOrderLinearHom j k ψ) : IsOrderLinearHom i k (Hom.comp ψ φ) := fun b => by
  have e1 := congrArg Hom.m (h1 b); have e2 := congrArg Hom.m (h2 b)
  simp only [Hom.comp_m] at e1 e2 ⊢
  apply Hom.ext'; simp only [Hom.comp_m]
  rw [← Category.assoc, e1, Category.assoc, e2, Category.assoc]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem rel_refl (p : InfiniteLevelPoint₂ D s) : Rel 1 p p := by
  refine ⟨1, 1, 1, Hom.id p.X, one_pos, one_pos, one_pos, oLinear_id p.i, ?_, fun y => ?_⟩
  · rw [sameCl_tensorPower_pullback_iff _ p.inv p.inv]; intro T t x y; simp [hom_app_id]
  · rw [hom_app_id, one_smul, one_smul]

theorem rel_trans {δ δ' : D.G} {p p' p'' : InfiniteLevelPoint₂ D s} (h1 : Rel δ p p') (h2 : Rel δ' p' p'') :
    Rel (δ * δ') p p'' := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h1
  obtain ⟨m', d, d', φ', hm', hd, hd', hφ', hL', hη'⟩ := h2
  refine ⟨m * m', d * c, d' * c', Hom.comp φ' φ, Nat.mul_pos hm hm', Nat.mul_pos hd hc,
    Nat.mul_pos hd' hc', oLinear_comp hφ hφ', ?_, fun y => ?_⟩
  · rw [sameCl_tensorPower_pullback_iff _ p''.inv p.inv]
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    rw [sameCl_tensorPower_pullback_iff _ p''.inv p'.inv] at hL'
    intro T t x y
    rw [Hom.comp_app, Hom.comp_app, mul_comm d' c', mul_smul, hL', smul_comm, hL, ← mul_smul]
  · rw [Hom.comp_app, mul_smul, hη, map_nsmul, map_nsmul, hη', ← map_nsmul, mul_smul]

end UnitaryShimuraModels.HeckeRelationCalculus
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem app_sub (u v : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (u - v) t x = Hom.app u t x - Hom.app v t x := map_sub (Pt.res Y x.1 x.2) u.1 v.1

theorem app_nsmul_hom (n : ℕ) (u : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • u) t x = n • Hom.app u t x := map_nsmul (Pt.res Y x.1 x.2) n u.1

theorem ptDet (rig : Rigid) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {X : AbS Ω g} {Y : AbS Ω g'}
    (u v : Hom X Y) (h : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → Hom.app u _ x = Hom.app v _ x) : u = v := by
  rw [← sub_eq_zero]
  refine rig.2.1 Ω g g' X Y (u - v) 2 Nat.prime_two (by norm_num) fun n x hx => ?_
  rw [app_sub, sub_eq_zero]; exact h x _ (pow_pos two_pos n) hx

theorem ker_of_sameCl {T₀ : Type} [CommRing T₀] {X : AbS T₀ g} {Y : AbS T₀ g'} (φ : Hom X Y) {L : X.A.Modules}
    {L' : Y.A.Modules} (hL : Inv L) (hL' : Inv L') (t c c' : ℕ) (hK : KEq X L t)
    (h : SameCl X (tp (pb (Hom.m φ) L') c') (tp L c)) (T : Type) [CommRing T] [Algebra T₀ T] (x : X.P T)
    (hx : Hom.app φ _ x = 0) : (t * c) • x = 0 := by
  rw [mul_smul, ← hK, inK_iff_pairing_eq_zero hL]
  intro T' ψ y
  rw [sameCl_tensorPower_pullback_iff φ hL' hL] at h
  rw [map_nsmul, bil_nsmul_right, ← h, Hom.app_res, hx, map_zero, bil_zero_right, smul_zero]

end UnitaryShimuraModels.HeckeRelationCalculus
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {g g' : ℕ}

theorem spec_etale_ext {Ω : Type} [Field Ω] [IsAlgClosed Ω] (B : Type) [CommRing B] [Algebra Ω B]
    [Module.Finite Ω B] [Algebra.Etale Ω B] {W : SmallScheme₄} (a b : Sp B ⟶ W)
    (h : ∀ χ : B →ₐ[Ω] Ω, spm χ.toRingHom ≫ a = spm χ.toRingHom ≫ b) : a = b := by
  have hfin := (Algebra.Etale.finite_and_bijective_lift_pi_algHom_of_isAlgClosed Ω B Ω).1
  have : Finite (B →ₐ[Ω] Ω) := Finite.of_equiv _ (WithConv.equiv (B →ₐ[Ω] Ω))
  have : Fintype (B →ₐ[Ω] Ω) := Fintype.ofFinite _
  let ev : B →ₐ[Ω] ((B →ₐ[Ω] Ω) → Ω) := Pi.algHom Ω _ fun χ => χ
  have inj : Function.Injective ev := fun x y hxy =>
    Algebra.Etale.eq_of_forall_algHom_apply_eq (Ω := Ω) fun χ => congrFun hxy χ
  have hdim : Module.finrank Ω B = Module.finrank Ω ((B →ₐ[Ω] Ω) → Ω) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Algebra.Etale.natCard_algHom_eq_finrank_of_isAlgClosed]
  have bij : Function.Bijective ev :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := ev.toLinearMap)).1 inj⟩
  let e : B ≃+* ((B →ₐ[Ω] Ω) → Ω) := RingEquiv.ofBijective ev.toRingHom bij
  let R : (B →ₐ[Ω] Ω) → CommRingCat := fun _ => CommRingCat.of Ω
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (RingEquiv.toCommRingCatIso e).isIso_hom
  have : Epi (sigmaSpec R ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) := inferInstance
  refine (cancel_epi (sigmaSpec R ≫ Spec.map (CommRingCat.ofHom e.toRingHom))).1 (Sigma.hom_ext _ _ fun χ => ?_)
  have k : Sigma.ι (fun i => Spec (R i)) χ ≫ sigmaSpec R ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
      spm χ.toRingHom := by
    rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]; rfl
  simp only [← Category.assoc] at k ⊢
  rw [k, h χ]

theorem kill_all {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {X : AbS Ω g} {Y : AbS Ω g'} (φ : Hom X Y)
    (m : ℕ) (hm : 0 < m) (h : ∀ x : X.P Ω, m • x = 0 → Hom.app φ _ x = 0) {T : SmallScheme₄} (t : T ⟶ Sp Ω)
    (x : X.Pt t) (hx : m • x = 0) : Hom.app φ t x = 0 := by
  have hu : IsUnit ((m : ℕ) : Ω) := (Nat.cast_ne_zero.2 hm.ne').isUnit
  obtain ⟨B, _, _, _, _, ι, hι, _, hB⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit
      X.L X.comm X.bundle g X.dim m hm hu
  have key : ι ≫ Hom.m φ = spm (algebraMap Ω B) ≫ e0 Y := by
    refine spec_etale_ext (Ω := Ω) B _ _ fun χ => ?_
    have hχ : (spm χ.toRingHom ≫ ι) ≫ X.f = spm (algebraMap Ω Ω) := by
      rw [Category.assoc, hι, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; exact χ.comp_algebraMap
    let xχ : X.P Ω := ⟨spm χ.toRingHom ≫ ι, hχ⟩
    have h0 : m • xχ = 0 := (hB _ _ xχ).2 ⟨_, rfl⟩
    have h1 := congrArg Subtype.val (h xχ h0)
    rw [Hom.app_val, zero_val] at h1
    rw [← Category.assoc, h1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3; exact χ.comp_algebraMap.symm
  obtain ⟨z, hz⟩ := (hB T t x).1 hx
  apply Subtype.ext
  rw [Hom.app_val, zero_val, ← hz, Category.assoc, key, ← Category.assoc,
    show spm (algebraMap Ω B) = ι ≫ X.f from hι.symm, ← Category.assoc, hz, x.2]

theorem hfac (isog : IsogOf) (fac : Factor) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {X : AbS Ω g} {Y : AbS Ω g'} (φ : Hom X Y) (m : ℕ) (hm : 0 < m)
    (h : ∀ x : X.P Ω, m • x = 0 → Hom.app φ _ x = 0) : ∃! θ : Hom X Y, Hom.comp θ (m • Hom.id X) = φ := by
  have hi : IsIsog (m • Hom.id X) :=
    (isog Ω g X X (m • Hom.id X) (Hom.id X) m hm (Hom.ext' (Category.comp_id _))).1
  refine fac Ω g g g' X X Y (m • Hom.id X) φ hi fun T _ _ x hx => ?_
  rw [app_nsmul_id] at hx
  exact kill_all φ m hm h _ x hx

end UnitaryShimuraModels.HeckeRelationCalculus
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl

def IsogCrit : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X Y : AbS Ω g)
  (φ : Hom X Y) (c : ℕ), 0 < c → (∀ (T : Type) [CommRing T] [Algebra Ω T] (x : X.P T), Hom.app φ _ x = 0 →
    c • x = 0) → (∀ (y : Y.P Ω) (n : ℕ), 0 < n → n • y = 0 → ∃ x, Hom.app φ _ x = y) → IsIsog φ

theorem oLinear_app_comm {T₀ : Type} [CommRing T₀] {O : Type} [Ring O] {g g' : ℕ} {X : AbS T₀ g} {Y : AbS T₀ g'}
    {i : O →+* End X} {j : O →+* End Y} {φ : Hom X Y} (h : IsOrderLinearHom i j φ) (b : O) {T : SmallScheme₄} (t : T ⟶ Sp T₀)
    (x : X.Pt t) : Hom.app φ t (Hom.app (End.h (i b)) t x) = Hom.app (End.h (j b)) t (Hom.app φ t x) := by
  rw [← Hom.comp_app, h b, Hom.comp_app]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem div_nsmul (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem exists_quasiInverse_of_marking (ic : IsogCrit) (isog : IsogOf) (fac : Factor) {δ : D.G} {p p' : InfiniteLevelPoint₂ D s} {m c c' : ℕ}
    {φ : Hom p.X p'.X} (hm : 0 < m) (hc : 0 < c) (hL : SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c))
    (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) :
    ∃ ψ : Hom p'.X p.X, Hom.comp ψ φ = c • Hom.id p.X ∧ Hom.comp φ ψ = c • Hom.id p'.X := by
  have hk := ker_of_sameCl φ p.inv p'.inv 1 c c' p.ker hL
  have hi : IsIsog φ := ic Ω D.g p.X p'.X φ c hc (fun T _ _ x hx => by simpa using hk T x hx) fun y n hn hy => by
    obtain ⟨z, rfl⟩ := p'.μ.surj y n hn hy
    exact ⟨_, by rw [hη, div_nsmul m hm]⟩
  obtain ⟨ψ, hψ, -⟩ := fac Ω D.g D.g D.g p.X p'.X p.X φ (c • Hom.id p.X) hi fun T _ _ x hx => by
    rw [app_nsmul_id]; simpa using hk T x hx
  exact ⟨ψ, hψ, (isog Ω D.g p.X p'.X φ ψ c hc hψ).2⟩

theorem oLinear_quasiInverse (rig : Rigid) {δ : D.G} {p p' : InfiniteLevelPoint₂ D s} {m c : ℕ} (hm : 0 < m) {φ : Hom p.X p'.X}
    {ψ : Hom p'.X p.X} (hφ : IsOrderLinearHom p.i p'.i φ) (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y))
    (h1 : Hom.comp ψ φ = c • Hom.id p.X) : IsOrderLinearHom p'.i p.i ψ := fun b => by
  have e : ∀ w : p.X.P Ω, Hom.app ψ _ (Hom.app φ _ w) = c • w := fun w => by
    rw [← Hom.comp_app, h1, app_nsmul_id]
  refine ptDet rig _ _ fun x n hn hx => ?_
  obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
  rw [← div_nsmul m hm y, ← hη, Hom.comp_app, Hom.comp_app, ← oLinear_app_comm hφ, e, e, map_nsmul]

theorem rel_inv (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) {δ : D.G} {p p' : InfiniteLevelPoint₂ D s}
    (h : Rel δ p p') : Rel δ⁻¹ p' p := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
  obtain ⟨ψ, h1, h2⟩ := exists_quasiInverse_of_marking ic isog fac hm hc hL hη
  have hψ := oLinear_quasiInverse rig hm hφ hη h1
  have e : ∀ w : p.X.P Ω, Hom.app ψ _ (Hom.app φ _ w) = c • w := fun w => by
    rw [← Hom.comp_app, h1, app_nsmul_id]
  have e2 : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) w, Hom.app φ t (Hom.app ψ t w) = c • w := fun t w => by
    rw [← Hom.comp_app, h2, app_nsmul_id]
  refine ⟨c, m ^ 2 * c' * c ^ 2, c, m • ψ, hc, by positivity, hc, fun b => ?_, ?_, fun y => ?_⟩
  · apply Subtype.ext
    show Hom.app (m • ψ) _ (p'.i b).1 = Hom.app (End.h (p.i b)) _ (m • ψ).1
    rw [app_nsmul_hom, AddSubgroup.coe_nsmul, map_nsmul]
    exact congrArg (m • ·) (congrArg Subtype.val (hψ b))
  · rw [sameCl_tensorPower_pullback_iff _ p.inv p'.inv]
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    intro T t u v
    have key : c • bil (cl p.L p.inv) (Hom.app ψ t u) (Hom.app ψ t v) = (c' * c * c) • bil (cl p'.L p'.inv) u v := by
      rw [← hL, e2, e2, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul]
    rw [app_nsmul_hom, app_nsmul_hom, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul,
      show c * m * m = (m * m) * c by ring, mul_smul, key, smul_smul]
    congr 1; ring
  · rw [app_nsmul_hom, ← map_nsmul (Hom.app ψ _), ← map_nsmul p'.μ.η, ← hη, e, smul_inv_smul, map_nsmul]

end UnitaryShimuraModels.HeckeRelationCalculus
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
noncomputable section
namespace UnitaryShimuraModels.LevelStructurePoints
open AbS UnitaryShimuraModels.Cl
def PolarisationKernelFinite : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 : A.Modules) (_ : Scheme.Modules.IsInvertible 𝓛) (_ : KernelTrivial f L 𝓛),
    (kernelPts f L 𝓛).Finite
def EulerCharacteristicProperty : Prop := ∀ (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (_ : AbelianSchemePropertyBundle K f) (𝒦 : A.OrderedAffineCover)
    (𝓛 : A.Modules) (_ : Scheme.Modules.IsInvertible 𝓛) (_ : KernelTrivial f L 𝓛),
    ((OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦) ^ 2 = 1
def HCl : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (_ : Scheme.Modules.IsInvertible 𝓛₀) (_ : KernelTrivial f L 𝓛₀)
    (_ : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (_ : 4 ≤ n) (𝓝 : A.Modules) (_ : 𝓝 ≅ 𝓛₀.tensorPow n),
    Scheme.Modules.ClosedImmersionBySections 𝓝 f
def HEt : Prop := ∀ {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle S f)
    (g : ℕ) (_ : ∀ s : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (n : ℕ) (_ : 0 < n) (_ : IsUnit ((n : ℕ) : S))
    (δ : Fin g → ℕ) (_ : ∀ i, δ i = n),
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S') (_ : Module.FaithfullyFlat S S') (_ : Algebra.Etale S S')
      (x : PolarisedAbelianScheme.typeGroup δ → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S S'))) f),
      (x 0 = L.one _ ∧ ∀ h h' : PolarisedAbelianScheme.typeGroup δ, x (h + h') = L.mul _ (x h) (x h')) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k) (h h' : PolarisedAbelianScheme.typeGroup δ),
        Spec.map (CommRingCat.ofHom sk) ≫ (x h).1 = Spec.map (CommRingCat.ofHom sk) ≫ (x h').1 → h = h') ∧
      (∀ (R : Type) [CommRing R] [Algebra S' R]
        (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap S' R).comp (algebraMap S S')))) f),
        L.nsmul _ n y = L.one _ ↔
          ∃ (m : ℕ) (r : Fin m → R), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ h : PolarisedAbelianScheme.typeGroup δ,
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r j)))) ≫ y.1 =
              Spec.map (CommRingCat.ofHom ((algebraMap R (Localization.Away (r j))).comp (algebraMap S' R))) ≫ (x h).1)

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g : ℕ} {X : AbS Ω g} {M : X.A.Modules}

theorem pos_sec (hM : Inv M) (h : Pos X M) :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom X.f M ⊤
    0 < Module.finrank Ω Γ(M, ⊤) := by
  have := X.bundle.proper
  have h1 := h Ω (RingHom.id Ω)
  rwa [Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections Ω X.f M hM] at h1

theorem h0_pow (H1 : PolarisationKernelFinite) (hM : Inv M) (hK : KernelTrivial X.f X.L M) (hp : Pos X M) (n : ℕ) (hn : 0 < n)
    (N : X.A.Modules) (e : N ≅ M.tensorPow n) :
    (∀ (𝒰 : X.A.OrderedAffineCover) (i : ℕ), Subsingleton ((OModulePresheaf.ofModules X.f N).HSucc 𝒰 i)) ∧
    (letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom X.f N ⊤
     letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom X.f M ⊤
     Module.finrank Ω Γ(N, ⊤) = n ^ g * Module.finrank Ω Γ(M, ⊤)) := by
  have := X.bundle.smooth
  have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
  exact subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow Ω X.f X.L
    X.comm X.bundle g M hM (H1 Ω X.f X.L M hM hK) (pos_sec hM hp) n hn N e

theorem h0_one (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (hM : Inv M) (hK : KernelTrivial X.f X.L M) (hp : Pos X M) :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom X.f M ⊤
    Module.finrank Ω Γ(M, ⊤) = 1 := by
  have := X.bundle.proper
  have : CompactSpace X.A := QuasiCompact.compactSpace_of_compactSpace X.f
  obtain ⟨𝒦⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace X.A
  have h1 := (h0_pow H1 hM hK hp 1 one_pos M (Scheme.Modules.tensorPowOneIso M).symm).1 𝒦
  have h2 := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc X.f M M (Iso.refl _) 𝒦 h1
  have h3 := H2 Ω X.f X.L X.bundle 𝒦 M hM hK
  rw [← h2] at h3
  have key : ∀ a : ℕ, (a : ℤ) ^ 2 = 1 → a = 1 := fun a h => by
    have h4 : a ^ 2 = 1 := by exact_mod_cast h
    exact (Nat.pow_eq_one.1 h4).resolve_right (by norm_num)
  exact key _ h3

theorem finrank_pol (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (hM : Inv M) (hK : KernelTrivial X.f X.L M) (hp : Pos X M) (t : ℕ)
    (ht : 0 < t) (k : Type) [Field k] [IsAlgClosed k] (sk : Ω →+* k) :
    Scheme.Modules.geomFibreH0Finrank X.f (tp M t) k sk = t ^ g - 1 + 1 := by
  have := X.bundle.proper
  have e1 := Scheme.Modules.geomFibreH0Finrank_comp_eq X.f (tp M t) (invertible_tensorPower hM t) Ω k (RingHom.id Ω) sk
  rw [RingHom.comp_id] at e1
  rw [e1, Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections Ω X.f _ (invertible_tensorPower hM t),
    (h0_pow H1 hM hK hp t ht (tp M t) (eqToIso (tensorPow_eq M t).symm)).2, h0_one H1 H2 hM hK hp, mul_one]
  exact (Nat.sub_add_cancel (Nat.pow_pos ht)).symm

theorem very (H3 : HCl) (hM : Inv M) (hK : KernelTrivial X.f X.L M) (hp : Pos X M) (t : ℕ) (ht : 4 ≤ t) :
    Scheme.Modules.ClosedImmersionBySections (tp M t) X.f :=
  H3 Ω X.f X.L X.comm X.bundle M hM hK (pos_sec hM hp) t ht _ (eqToIso (tensorPow_eq M t).symm)

omit [IsAlgClosed Ω] in
theorem ofType (H4 : HEt) {d n : ℕ} (u : PolarisedAbelianScheme g d n Ω) (M : u.A.Modules) (hM : Inv M)
    (hK : KernelTrivial u.f u.L M) (t : ℕ) (ht : 0 < t) (hu : IsUnit ((t : ℕ) : Ω)) (polarization_condition : u.pol = tp M t)
    (δ : Fin g → ℕ) (hδ : ∀ i, δ i = t) : IsOfType δ u := by
  obtain ⟨S', i1, i2, i3, i4, x, hhom, hsep, hmem⟩ := H4 u.L u.comm u.bundle g u.dim_fibre t ht hu δ hδ
  refine ⟨S', i1, i2, i3, i4, x, hhom, hsep, fun R _ _ y => ?_⟩
  have e : u.pol ≅ Scheme.Modules.moduleTensorPower M t ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor u.f u.L)).obj M) 0 :=
    eqToIso polarization_condition ≪≫ (ρ_ _).symm
  exact (memKernel_iff_nsmul_add_eq_one_of_kernelTrivial u.f u.L u.comm u.bundle M hM hK t 0
    (by omega) u.pol e R _ y).trans (hmem R y)
end UnitaryShimuraModels.LevelStructurePoints
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open NumberField
open AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
noncomputable section
namespace UnitaryShimuraModels.LevelStructurePoints
open AbS UnitaryShimuraModels.Cl
def HTh : Prop := ∀ {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (_ : ∏ i, δ i = N + 1) (_ : 3 ≤ n)
    {S : Type} [CommRing S] (_ : IsUnit ((n : ℕ) : S)) (_ : IsUnit ((N + 1 : ℕ) : S))
    (u : PolarisedAbelianScheme g (N + 1) n S) (_ : PolarisedAbelianScheme.RootedSymmetricOfType δ S u),
    PolarisedAbelianScheme.ThetaTypeLocally δ S u

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem tor_pt {X : AbS Ω D.g} (η : D.V →+ X.P Ω) (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ) (n : ℕ) (y : D.V)
    (h : n • y ∈ D.Λ) : n • toId X (η y) = 0 := by
  rw [← map_nsmul, ← map_nsmul, (hker _).2 h, map_zero]

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem mem_e (i : Lev D) (j : Fin (2 * D.g)) : i.n • (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ := by
  have hn' : (i.n : ℚ) ≠ 0 := by
    have := i.hn
    exact_mod_cast (by omega : i.n ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℚ i.n, smul_smul, mul_inv_cancel₀ hn', one_smul]
  exact D.e_mem j

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem pt_eq {X : AbS Ω D.g} (x : X.P Ω) : x.1 ≫ 𝟙 X.A = spm (algebraMap Ω Ω) ≫ (toId X x).1 := by
  have key : ∀ a : Sp Ω ⟶ X.A, a ≫ 𝟙 _ = spm (algebraMap Ω Ω) ≫ a := fun a => by
    rw [specMap_algebraMap_self_eq_id, Category.comp_id, Category.id_comp]
  rw [toId_val]
  exact key x.1

def mkU (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (p : InfiniteLevelPoint₂ D s) (i : Lev D) :
    PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n Ω where
  A := p.X.A
  f := p.X.f
  L := p.X.L
  comm := p.X.comm
  bundle := p.X.bundle
  dim_fibre := p.X.dim
  P := fun j => toId p.X (p.μ.η ((i.n : ℚ)⁻¹ • D.e j))
  P_torsion := fun j => tor_pt p.μ.η p.μ.ker i.n _ (mem_e i j)
  P_indep := fld_indep i.n _ (fun c c' => indep p.μ.η p.μ.ker i.n (by have := i.hn; omega) c c')
  P_span := fld_span i.n (by have := i.hn; omega) _ (fun j => tor_pt p.μ.η p.μ.ker i.n _ (mem_e i j))
    (fun c c' => indep p.μ.η p.μ.ker i.n (by have := i.hn; omega) c c')
  pol := tp p.L i.t
  pol_isInvertible := invertible_tensorPower p.inv i.t
  pol_veryAmple := very H3 p.inv (ktriv p.ker) p.pos i.t i.ht
  pol_finrank := fun k _ _ sk => finrank_pol H1 H2 p.inv (ktriv p.ker) p.pos i.t (by have := i.ht; omega) k sk

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem nrm_tensorPower (hR : RosatiCalculus) (p : InfiniteLevelPoint₂ D s) (t : ℕ) : Nrm p.X p.i (D.a : D.O) (tp p.L t) :=
  ((hR Ω D.g p.X D.O p.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).2.1 _ t p.inv p.nrm

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem rosati_tensorPower₂ (hR : RosatiCalculus) (p : InfiniteLevelPoint₂ D s) (t : ℕ) (ht : 0 < t) : Ros p.X p.i (tp p.L t) :=
  ((hR Ω D.g p.X D.O p.i).2.1 _ t p.inv ht).2 p.ros

theorem theta_mk (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint₂ D s) (i : Lev D) :
    PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin D.g => i.t) Ω (mkU H1 H2 H3 p i) := by
  have ht : 0 < i.t := by have := i.ht; omega
  have hn : 0 < i.n := by have := i.hn; omega
  have hK : KernelTrivial p.X.f p.X.L p.L := ktriv p.ker
  refine H5 (fun _ : Fin D.g => i.t) (by simp [Nat.sub_add_cancel (Nat.pow_pos ht)]) i.hn
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne')) (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))) _
    ⟨(nrm_tensorPower hR p i.t).1, ?_, ?_⟩
  · exact ofType H4 (mkU H1 H2 H3 p i) p.L p.inv hK i.t ht (IsUnit.mk0 _ (Nat.cast_ne_zero.2 ht.ne')) rfl _
      fun _ => rfl
  · exact root (mkU H1 H2 H3 p i) p.L p.inv hK i.t (by omega) ⟨Iso.refl _⟩

def mkN (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint₂ D s) (i : Lev D) :
    NaiveModuliObject₂ i Ω where
  u := mkU H1 H2 H3 p i
  theta := theta_mk H1 H2 H3 H4 H5 hR p i
  ι := p.i
  nrm := nrm_tensorPower hR p i.t
  ros := rosati_tensorPower₂ hR p i.t (by have := i.ht; omega)
  Q := fun r => toId p.X (p.μ.η (i.x r))
  Q_tors := fun r => tor_pt p.μ.η p.μ.ker i.m _ (i.hx r)

theorem levelImage_mkN (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint₂ D s) (i : Lev D) :
    IsImageAtLevel₂ i p (mkN H1 H2 H3 H4 H5 hR p i) := by
  refine ⟨Hom.id p.X, ?_, fun b => Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm), ?_,
    fun j => ?_, fun r => ?_⟩
  · show IsIso (𝟙 p.X.A)
    infer_instance
  · exact locIso _ ((Scheme.Modules.pullbackId _).app _)
  · exact pt_eq _
  · exact pt_eq _

theorem entry (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) : Entry :=
  fun _ _ _ _ _ _ _ _ _ i p => ⟨_, levelImage_mkN H1 H2 H3 H4 H5 hR p i⟩
end UnitaryShimuraModels.LevelStructurePoints
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
theorem exists_levelImage_of_rosatiCalculus₂ (hR : RosatiCalculus) : Entry :=
  LevelStructurePoints.entry (fun k _ _ _ f L M hM hK => Polarisation.kernelPts_finite_of_kernelTrivial k f L M hM hK)
    (fun K _ _ f L hA 𝒦 M hM hK => AbelianSchemePropertyBundle.eulerChar_sq_eq_one_of_kernelTrivial K f L hA 𝒦 M hM hK)
    (fun k _ _ _ f L hc hA M hM hK hp n hn N e =>
      Polarisation.closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos k f L hc hA M hM hK hp n hn N e)
    (fun L hc hA g hd n hn hu δ hδ =>
      AbelianSchemePropertyBundle.exists_etale_typeGroup_nsmul_eq_one_iff_of_isUnit L hc hA g hd n hn hu δ hδ)
    (fun δ _ hδ hn _ _ hn' hd u hu =>
      PolarisedAbelianScheme.thetaTypeLocally_of_rootedSymmetricOfType δ hδ hn hn' hd u hu) hR
end UnitaryShimuraModels
end
end
