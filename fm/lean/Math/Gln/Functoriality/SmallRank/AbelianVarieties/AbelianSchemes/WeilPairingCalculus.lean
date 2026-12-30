import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingBilinear
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingLevelChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingSkewSymmetric
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.LevelRigidity
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.RiemannForm
noncomputable section
namespace UnitaryShimuraModels.Lvc
open AbS RelativeGroupLaw Cl
open FermatProofs.S_AlgebraicGeometry_RiemannForm_isLevelPairingValue_of_isLevelPairingValue_pushPt_of_iso_pullback
variable {k : Type} [Field k] {g g' : ℕ} {X : AbS k g} {Y : AbS k g'}
def W (X : AbS k g) (M : X.A.Modules) (n : ℕ) (x y : X.P k) (c : k) : Prop :=
  IsLevelPairingValue X.f X.L M n x y c
theorem tors {n : ℕ} {x : X.P k} (h : n • x = 0) : n • (AlgPoints.ofPoint x : X.L.AlgPoints X.comm k) = 0 :=
  (AlgPoints.toPoint_nsmul n (AlgPoints.ofPoint x : X.L.AlgPoints X.comm k)).trans h
def toP (x : X.L.AlgPoints X.comm k) : X.P k := AlgPoints.toPoint x
theorem tors' {n : ℕ} {x : X.L.AlgPoints X.comm k} (h : n • x = 0) : n • toP x = 0 :=
  (AlgPoints.toPoint_nsmul n x).symm.trans (congrArg AlgPoints.toPoint h)
theorem W.iso {M N : X.A.Modules} (e : N ≅ M) {n : ℕ} {x y : X.P k} {c : k} (h : W X M n x y c) : W X N n x y c := by
  obtain ⟨hx, β, h⟩ := h
  exact ⟨hx, _, LevelAdjoint29.isConstScalar_sig_conj X.f hx β ((Scheme.Modules.pullback _).mapIso e) e h⟩
theorem W.pb (φ : Hom X Y) {M : Y.A.Modules} {n : ℕ} {x y : X.P k} (hx : n • x = 0) {c : k}
    (h : W Y M n (Hom.app φ _ x) (Hom.app φ _ y) c) : W X (pb (Hom.m φ) M) n x y c := by
  have hh : ∀ {T : Scheme.{0}} (t : T ⟶ Sp k) (P Q : SchemeHomOver t X.f),
      CerednikDrinfeld.QM.mapPt (Hom.m φ) (Hom.over φ) (X.L.mul t P Q) =
        Y.L.mul t (CerednikDrinfeld.QM.mapPt (Hom.m φ) (Hom.over φ) P)
          (CerednikDrinfeld.QM.mapPt (Hom.m φ) (Hom.over φ) Q) := fun t P Q => (Hom.app φ t).map_add' P Q
  have hxP : translation X.f X.L x ≫ X.L.schemeNsmul n = X.L.schemeNsmul n :=
    LevelPairingFunctoriality.Geom.hxA X.L X.comm n _ (tors hx)
  have sN := LevelPairingFunctoriality.Geom.nsmul_comm X.L Y.L _ (Hom.over φ) hh n
  have sP : translation X.f X.L x ≫ Hom.m φ = Hom.m φ ≫ translation Y.f Y.L (Hom.app φ _ x) :=
    LevelPairingFunctoriality.Geom.translation_comp_eq_comp_translation X.L Y.L _ (Hom.over φ) hh x
  have sQ : translation X.f X.L y ≫ Hom.m φ = Hom.m φ ≫ translation Y.f Y.L (Hom.app φ _ y) :=
    LevelPairingFunctoriality.Geom.translation_comp_eq_comp_translation X.L Y.L _ (Hom.over φ) hh y
  obtain ⟨hB, β, h⟩ := h
  have h1 := LevelPairingFunctoriality.Mod.isConstScalar_conj X.f ((LevelPairingFunctoriality.Mod.sq sN).app M)
    (LevelPairingFunctoriality.Mod.isConstScalar_pullback X.f Y.f _ (Hom.over φ) (σ := (LevelAdjoint29.sig hB β).hom) h)
  have h2 := LevelAdjoint29.sig_pullback_hom (Hom.m φ) hxP hB sN sP β
  exact ⟨hxP, _, LevelAdjoint29.isConstScalar_sig_conj X.f hxP _ ((LevelPairingFunctoriality.Mod.sq sQ).app M) (Iso.refl _)
    (h2 ▸ h1)⟩
variable [IsAlgClosed k] [CharZero k] {M N : X.A.Modules} {n : ℕ} {x x' y y' : X.P k} {c c' : k}
theorem W.existsUnique_weilPairing_value (hM : Inv M) (hn : 0 < n) (hx : n • x = 0) (hy : n • y = 0) : ∃! c, W X M n x y c :=
  existsUnique_isLevelPairingValue k X.f X.L X.comm X.bundle M hM n (Nat.cast_ne_zero.2 hn.ne') _ _ (tors hx) (tors hy)
theorem W.swap (hM : Inv M) (hn : 0 < n) (hx : n • x = 0) (hy : n • y = 0) (h : W X M n x y c)
    (h' : W X M n y x c') : c * c' = 1 :=
  mul_eq_one_of_isLevelPairingValue_of_isLevelPairingValue_swap k X.f X.L X.comm X.bundle M hM n
    (Nat.cast_ne_zero.2 hn.ne') _ _ (tors hx) (tors hy) c c' h h'
theorem W.add_right (hM : Inv M) (hn : 0 < n) (hx : n • x = 0) (hy : n • y = 0) (hy' : n • y' = 0)
    (h : W X M n x y c) (h' : W X M n x y' c') : W X M n x (y + y') (c * c') :=
  (isLevelPairingValue_add_left_and_add_right k X.f X.L X.comm X.bundle M hM n
    (Nat.cast_ne_zero.2 hn.ne') _ _ _ _ (tors hx) (tors hx) (tors hy) (tors hy') c c c' h).2 h'
theorem W.nsmul_right (hM : Inv M) (hn : 0 < n) (hx : n • x = 0) (hy : n • y = 0) (h : W X M n x y c) :
    ∀ t : ℕ, W X M n x ((t + 1) • y) (c ^ (t + 1))
  | 0 => by simpa using h
  | t + 1 => by
    rw [succ_nsmul, pow_succ]
    exact W.add_right hM hn hx (by rw [smul_comm, hy, smul_zero]) hy (W.nsmul_right hM hn hx hy h t) h
theorem W.tp (hM : Inv M) (hn : 0 < n) (hx : n • x = 0) (hy : n • y = 0) (h : W X M n x y c) :
    ∀ t : ℕ, W X (tp M (t + 1)) n x y (c ^ (t + 1))
  | 0 => by rw [zero_add, pow_one]; exact h.iso (λ_ M)
  | t + 1 => by
    rw [pow_succ]
    exact isLevelPairingValue_mul_of_iso_tensor k X.f X.L X.comm X.bundle _ (invertible_tensorPower hM (t + 1)) M hM _ ⟨Iso.refl _⟩ n
      (Nat.cast_ne_zero.2 hn.ne') _ _ (tors hx) (tors hy) _ _ (W.tp hM hn hx hy h t) h
theorem W.level {m : ℕ} (hM : Inv M) (hn : 0 < n) (hm : 0 < m) (hx : (n * m) • x = 0) (hy : n • y = 0)
    (h : W X M n (m • x) y c) : W X M (n * m) x y c :=
  isLevelPairingValue_mul_of_isLevelPairingValue_nsmul k X.f X.L X.comm X.bundle M hM n m
    (Nat.cast_ne_zero.2 (Nat.mul_pos hn hm).ne') _ _ (tors hx) (tors hy) c
    (by rw [AlgPoints.toPoint_nsmul]; exact h)
theorem W.root {t : ℕ} (hM : Inv M) (hn : 0 < n) (ht : 0 < t) (hx : (n * t) • x = 0) (hy : (n * t) • y = 0) :
    W X (UnitaryShimuraModels.tp M t) (n * t) x y c ↔ W X M n (t • x) (t • y) c := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hnt := Nat.mul_pos hn ht
  have hx' : n • t.succ • x = 0 := by rw [← mul_smul, hx]
  have hy' : n • t.succ • y = 0 := by rw [← mul_smul, hy]
  obtain ⟨d, hd, -⟩ := W.existsUnique_weilPairing_value hM hnt hx hy
  obtain ⟨e, he, -⟩ := W.existsUnique_weilPairing_value hM hn hx' hy'
  have h1 := W.tp hM hnt hx hy hd t
  have h2 : d ^ (t + 1) = e := (W.existsUnique_weilPairing_value hM hnt hx (by rw [smul_comm, hy, smul_zero])).unique
    (W.nsmul_right hM hnt hx hy hd t) (W.level hM hn ht hx hy' he)
  rw [h2] at h1
  exact ⟨fun h => (W.existsUnique_weilPairing_value (invertible_tensorPower hM _) hnt hx hy).unique h1 h ▸ he, fun h => (W.existsUnique_weilPairing_value hM hn hx' hy').unique he h ▸ h1⟩
theorem W.weilPairing_of_tensorPower_iso {t : ℕ} (hM : Inv M) (hN : Inv N) (hn : 0 < n) (ht : 0 < t) (e : UnitaryShimuraModels.tp N t ≅ UnitaryShimuraModels.tp M t)
    (hx : n • x = 0) (hy : n • y = 0) (h : W X M n x y c) : W X N n x y c := by
  obtain ⟨x, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ t ht x
  obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ t ht y
  rw [← mul_smul] at hx hy
  exact (W.root hN hn ht hx hy).1 (((W.root hM hn ht hx hy).2 h).iso e)
theorem mem_polarisationKernel_iff_weilPairing (hM : Inv M) (hn : 0 < n) (hy : n • y = 0) :
    MemPolarisationKernel X M y ↔ ∀ x : X.P k, n • x = 0 → W X M n y x 1 := by
  have h1 := (Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed k X.f X.L X.comm M hM
    (AlgPoints.ofPoint y)).trans (forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso k X.f X.L
      X.comm X.bundle M hM g X.dim n (Nat.cast_ne_zero.2 hn.ne') _ (tors hy)).symm
  refine h1.trans ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value hM hn hy hx
    have := W.swap hM hn hy hx hc (h _ (tors hx))
    rw [_root_.mul_one] at this; subst this; exact hc
  · obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value hM hn (tors' hx) hy
    have := W.swap hM hn (tors' hx) hy hc (h _ (tors' hx))
    rw [_root_.mul_one] at this; subst this; exact hc
end UnitaryShimuraModels.Lvc
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.Lvc
open AbS Cl
theorem range_le {Ω : Type} [Field Ω] (ζ ζ' : Multiplicative RatModInt →* Ωˣ) (h : Function.Injective ζ)
    (q : Multiplicative RatModInt) : ∃ r, ζ r = ζ' q := by
  obtain ⟨q, rfl⟩ : ∃ a : ℚ, Multiplicative.ofAdd (a : RatModInt) = q := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q)
    exact ⟨a, congrArg Multiplicative.ofAdd ha⟩
  have h1 : IsPrimitiveRoot (ζ (Multiplicative.ofAdd (((1 : ℚ) / q.den : ℚ) : RatModInt))) q.den := by
    have := IsPrimitiveRoot.orderOf (ζ (Multiplicative.ofAdd (((1 : ℚ) / q.den : ℚ) : RatModInt)))
    rwa [orderOf_injective ζ h, orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div q.pos] at this
  have h2 : ζ' (Multiplicative.ofAdd (q : RatModInt)) ^ q.den = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, ← AddCircle.coe_nsmul, (AddCircle.coe_eq_zero_iff _).2 ⟨q.num, by simp⟩]
    simp
  have : NeZero q.den := ⟨q.den_nz⟩
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_mem_rootsOfUnity (mem_rootsOfUnity _ _ |>.2 h2)
  exact ⟨_, (map_pow ζ _ i).trans hi⟩
theorem exists_u {Ω : Type} [Field Ω] (ζ ζ' : Multiplicative RatModInt →* Ωˣ) (h : Function.Injective ζ)
    (h' : Function.Injective ζ') : ∃ u : RatModInt ≃+ RatModInt, ∀ q, ζ (.ofAdd (u q)) = ζ' (.ofAdd q) := by
  choose s hs using range_le ζ ζ' h
  let v : Multiplicative RatModInt →* Multiplicative RatModInt := MonoidHom.mk' s fun a b => h (by rw [map_mul, hs, hs, hs, map_mul])
  have hv : Function.Bijective v := ⟨fun a b e => h' (by rw [← hs, ← hs]; exact congrArg ζ e), fun r => by
    obtain ⟨q, hq⟩ := range_le ζ' ζ h' r
    exact ⟨q, h ((hs q).trans hq)⟩⟩
  exact ⟨MulEquiv.toAdditive (MulEquiv.ofBijective v hv), fun q => hs _⟩
theorem exists_A {O V P : Type} [Ring O] [AddCommGroup V] [Module O V] [AddCommGroup P] (Λ : Submodule O V)
    (f f' : V →+ P) (a : O → P → P) (h : ∀ y, f y = 0 ↔ y ∈ Λ) (h' : ∀ y, f' y = 0 ↔ y ∈ Λ)
    (l : ∀ (b : O) y, f (b • y) = a b (f y)) (l' : ∀ (b : O) y, f' (b • y) = a b (f' y))
    (s : ∀ y, ∃ z, f z = f' y) (s' : ∀ z, ∃ y, f' y = f z) :
    ∃ A : (V ⧸ Λ) ≃ₗ[O] (V ⧸ Λ), ∀ y z, A (Λ.mkQ y) = Λ.mkQ z ↔ f z = f' y := by
  have key : ∀ z z', Λ.mkQ z = Λ.mkQ z' ↔ f z = f z' := fun z z' => by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← h, map_sub, sub_eq_zero]
  choose s hs using s
  let B : V →ₗ[O] V ⧸ Λ :=
    { toFun := fun y => Λ.mkQ (s y)
      map_add' := fun x y => by rw [← map_add, key, map_add, hs, hs, hs, map_add]
      map_smul' := fun b y => by rw [RingHom.id_apply, ← map_smul, key, l, hs, hs, l'] }
  have hB : ∀ y, B y = 0 ↔ y ∈ Λ := fun y => by
    rw [← h', ← hs, h]; exact Submodule.Quotient.mk_eq_zero _
  let C := Λ.liftQ B fun y hy => (hB y).2 hy
  have hC : ∀ y z, C (Λ.mkQ y) = Λ.mkQ z ↔ f z = f' y := fun y z => by
    rw [← hs, eq_comm (a := f z), ← key]; rfl
  refine ⟨LinearEquiv.ofBijective C ⟨?_, fun q => ?_⟩, hC⟩
  · rw [← LinearMap.ker_eq_bot]; exact Λ.ker_liftQ_eq_bot _ _ fun y hy => (hB y).1 hy
  · obtain ⟨z, rfl⟩ := Λ.mkQ_surjective q
    obtain ⟨y, hy⟩ := s' z
    exact ⟨_, (hC y z).2 hy.symm⟩
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem den_one (c : ℚ) (j : Fin (2 * D.g)) (h : c • D.e j ∈ D.Λ) : c.den = 1 := by
  have := D.e_ind c.den (Pi.single j c.num) _ h (by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]) j
  rw [Pi.single_eq_same] at this
  exact c.reduced.symm.eq_one_of_dvd (Int.natCast_dvd.1 this)
theorem sim_one {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) :
    ∃ u : RatModInt ≃+ RatModInt, ∀ y y', D.ψ (a • y) (a • y') = u (D.ψ y y') := by
  obtain ⟨c, u, hc, h⟩ := D.G_sim a
  have key : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    rw [← ha y, D.perf, D.perf]
    refine ⟨fun H y' hy' => ?_, fun H y' hy' => u.injective ?_⟩
    · have := h y (a⁻¹ • y')
      rw [smul_inv_smul] at this
      rw [this, H _ ((ha _).1 (by rwa [smul_inv_smul])), map_zero]
    · rw [← h, H _ ((ha _).2 hy'), map_zero]
  let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 := den_one c j ((key _).2 (D.e_mem j))
  have h2 := den_one c⁻¹ j ((key _).1 (by rw [smul_inv_smul₀ hc.ne']; exact D.e_mem j))
  have h3 : c = 1 := by
    rw [Rat.den_inv_of_ne_zero hc.ne'] at h2
    have := Rat.num_pos.2 hc
    exact Rat.ext (by rw [Rat.num_one]; omega) h1
  exact ⟨u, by simpa [h3] using h⟩
section
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
theorem app_inj (θ : Hom X Y) [IsIso (Hom.m θ)] {T : SmallScheme₄} (t : T ⟶ Sp R) : Function.Injective (Hom.app θ t) :=
  fun _ _ h => Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val h))
theorem app_surj (θ : Hom X Y) [IsIso (Hom.m θ)] {T : SmallScheme₄} (t : T ⟶ Sp R) : Function.Surjective (Hom.app θ t) :=
  fun y => ⟨⟨y.1 ≫ inv (Hom.m θ), by rw [Category.assoc, ← Hom.over θ, IsIso.inv_hom_id_assoc, y.2]⟩,
    Subtype.ext (by simp)⟩
theorem exists_inv (θ : Hom X Y) [IsIso (Hom.m θ)] : ∃ θ' : Hom Y X, Hom.m θ' = inv (Hom.m θ) := by
  let m : X.Pt Y.f := ⟨inv (Hom.m θ), by rw [← Hom.over θ, IsIso.inv_hom_id_assoc]⟩
  have h : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (z : Y.Pt t), Hom.app θ t (Pt.res X z.1 z.2 m) = z :=
    fun t z => Subtype.ext (by simp [m])
  exact ⟨⟨m, fun t x y => app_inj θ t (by rw [map_add, h, h, h])⟩, rfl⟩
theorem app_orderActionOnPoints {O : Type} [Ring O] {i : O →+* End X} {j : O →+* End Y} {θ : Hom X Y} (h : IsOrderLinearHom i j θ) (b : O)
    {T : SmallScheme₄} {t : T ⟶ Sp R} (x : X.Pt t) : Hom.app θ t (orderActionOnPoints i b x) = orderActionOnPoints j b (Hom.app θ t x) := by
  rw [← Hom.comp_app, h b, Hom.comp_app]
theorem isOrderLinearHom_iff {O : Type} [Ring O] {i : O →+* End X} {j : O →+* End Y} {θ : Hom X Y} :
    IsOrderLinearHom i j θ ↔ ∀ b, Hom.m (End.h (i b)) ≫ Hom.m θ = Hom.m θ ≫ Hom.m (End.h (j b)) :=
  ⟨fun h b => congrArg Hom.m (h b), fun h b => Hom.ext' (h b)⟩
def lieTransport (θ : Hom X Y) [IsIso (Hom.m θ)] (d : X.Lie) : Y.Lie where
  V := d.V
  τ T _ _ I h := (Hom.app θ _).comp (d.τ T I h)
  inj T _ _ I h := (app_inj θ _).comp (d.inj T I h)
  range T _ _ I h y := by
    obtain ⟨x, rfl⟩ := app_surj θ _ y
    have e : P.map Y (Ideal.Quotient.mkₐ R I) (Hom.app θ _ x) = Hom.app θ _ (P.map X (Ideal.Quotient.mkₐ R I) x) :=
      (Hom.app_res θ _ _ x).symm
    rw [e, map_eq_zero_iff _ (app_inj θ _), ← d.range T I h]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, app_inj θ _ hv⟩, fun ⟨v, hv⟩ => ⟨v, congrArg (Hom.app θ _) hv⟩⟩
  nat T T' _ _ _ _ u I I' h h' a a' v e := by
    refine (Hom.app_res θ _ _ _).symm.trans ?_
    exact congrArg (Hom.app θ _) (d.nat T T' u I I' h h' a a' v e)
end
theorem kottwitzCondition_of_iso₃ {T : Type} [CommRing T] {s : 𝓞 k →+* T} {X Y : AbS T D.g} {i : D.O →+* End X} {j : D.O →+* End Y}
    (θ : Hom X Y) [IsIso (Hom.m θ)] (h : IsOrderLinearHom i j θ) (K : KottwitzCondition₂ D s X i) : KottwitzCondition₂ D s Y j := by
  obtain ⟨d, Dv, h1, h2⟩ := K
  exact ⟨lieTransport θ d, Dv, fun b T _ _ I hI a v =>
    (app_orderActionOnPoints h b _).symm.trans (congrArg (Hom.app θ _) (h1 b T I hI a v)), h2⟩
end UnitaryShimuraModels.Lvc
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.Lvc
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω]
theorem locallyIso_iff_class_eq {g : ℕ} {X : AbS Ω g} {M N : X.A.Modules} (hM : Inv M) (hN : Inv N) :
    LocallyIsomorphicOnBase X M N ↔ cl M hM = cl N hN :=
  (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).trans cl_eq.symm
theorem lIso_pb_iff_pbc_cl_eq {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'} {m : X.A ⟶ Y.A} {M : Y.A.Modules} {N : X.A.Modules}
    (hM : Inv M) (hN : Inv N) : LocallyIsomorphicOnBase X (pb m M) N ↔ pbc m (cl M hM) = cl N hN := locallyIso_iff_class_eq (invertible_pullback _ hM) hN
theorem nsmul_inv (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
variable {X : AbS Ω D.g} {ι : D.O →+* End X} {L : X.A.Modules} {t : ℕ}
theorem eta_tors (μ : Mark D X ι L t) {m : ℕ} {y : D.V} (h : m • y ∈ D.Λ) : m • μ.η y = 0 := by
  rw [← map_nsmul, μ.ker]; exact h
theorem eta_eq (μ : Mark D X ι L t) {y z : D.V} (h : y - z ∈ D.Λ) : μ.η y = μ.η z := by
  rw [← sub_eq_zero, ← map_sub, μ.ker]; exact h
variable [IsAlgClosed Ω] [CharZero Ω]
theorem mem_polarisationKernel_marking_iff₂ (hL : Inv L) (μ : Mark D X ι L t) (y : D.V) : MemPolarisationKernel X L (μ.η y) ↔ t • μ.η y = 0 := by
  obtain ⟨m, hm, hy⟩ := D.tors y
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  have e : ∀ z, D.ψ ((t * m) • y) z = D.ψ (t • y) (m • z) := fun z => by
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, smul_smul, mul_comm]
  rw [mem_polarisationKernel_iff_weilPairing hL hm (eta_tors μ hy), ← map_nsmul, μ.ker, D.perf]
  refine ⟨fun h z hz => ?_, fun h x hx => ?_⟩
  · have hz' : m • (m : ℚ)⁻¹ • z ∈ D.Λ := by rwa [nsmul_inv m hm]
    have := (W.existsUnique_weilPairing_value hL hm (eta_tors μ hy) (eta_tors μ hz')).unique (hw m y _ hm hy hz') (h _ (eta_tors μ hz'))
    rw [e, nsmul_inv m hm, Units.val_eq_one, map_eq_one_iff ζ hζ] at this
    exact this
  · obtain ⟨z, rfl⟩ := μ.surj x m hm hx
    rw [← map_nsmul, μ.ker] at hx
    have := hw m y z hm hy hx
    rw [e, h _ hx, ofAdd_zero, map_one] at this
    exact this
variable {s : 𝓞 k →+* Ω} {i : Lev D}
theorem t_pos (i : Lev D) : 0 < i.t := by have := i.ht; omega
omit [CharZero Ω] in
theorem torsion_of_mem_polarisationKernel₂ (u : NaiveModuliObject₂ i Ω) (x : u.X.P Ω) (hx : MemPolarisationKernel u.X u.u.pol x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨N, P, hP⟩ := u.u.pol_veryAmple
  have f1 := (Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections Ω u.X.f u.X.L u.X.comm
    u.X.bundle D.g u.X.dim u.u.pol hL ⟨N, P, ((IsClosedImmersion.iff_isFinite_and_mono _).1 hP).1⟩).1
  have f2 : {x : u.X.Pt (𝟙 _) | Polarisation.MemKernel u.X.f u.X.L u.u.pol _ x}.Finite :=
    f1.subset fun x hx => (RosatiCalculusLemmas.mem_kernelPts_iff₂ (X := u.X) hL x).2 hx
  rw [← RosatiCalculusLemmas.specMap_algebraMap_eq_id₂] at f2
  have f3 : (Set.range fun n : ℕ => n • x).Finite :=
    f2.subset (by rintro _ ⟨n, rfl⟩; exact RosatiCalculusLemmas.memKernel_nsmul (X := u.X) hL n x hx)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.1 (finite_multiples.1 f3)
theorem kernelEq_of_admissible (u : NaiveModuliObject₂ i Ω) (h : u.Adm s) : KEq u.X u.u.pol i.t := by
  obtain ⟨-, μ, -⟩ := h
  refine RosatiCalculusLemmas.keq i.t u.u.pol_isInvertible (t_pos i) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨n, hn, h⟩ := torsion_of_mem_polarisationKernel₂ u x hx
    obtain ⟨y, rfl⟩ := μ.surj x n hn h
    exact (mem_polarisationKernel_marking_iff₂ u.u.pol_isInvertible μ y).1 hx
  · obtain ⟨y, rfl⟩ := μ.surj x _ (t_pos i) hx
    exact (mem_polarisationKernel_marking_iff₂ u.u.pol_isInvertible μ y).2 hx
theorem exists_level_of_admissible (bc : AbelianSchemeBaseChangeExists) (u : NaiveModuliObject₂ i Ω) (h : u.Adm s) : ∃ p : InfiniteLevelPoint₂ D s, IsImageAtLevel₂ i p u := by
  have K := kernelEq_of_admissible u h
  obtain ⟨hk, μ, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have ht := t_pos i
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bc Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bc) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have li := (locallyIso_iff_class_eq hL (invertible_tensorPower hM _)).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))
  obtain ⟨ε⟩ := cl_eq.1 li
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => by
    have := u.u.pol_finrank k' sk
    exact (Nat.succ_pos _).trans_eq this.symm
  refine ⟨{ X := u.X, i := u.ι, L := M, inv := hM, ker := K1, nrm := hn, ros := r1 _ _ h₀ hM e ro,
            pos := (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp, kott := hk,
            μ := ⟨μ.η, μ.lin, μ.ker, μ.surj, ?_⟩ }, Hom.id u.X, (inferInstance : IsIso (𝟙 u.X.A)),
    isOrderLinearHom_iff.2 fun b => (Category.comp_id _).trans (Category.id_comp _).symm,
    (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower hM _)).2 ((picPullback_id _).trans li),
    fun j => (Category.comp_id _).trans (h1 j), fun j => (Category.comp_id _).trans (h2 j)⟩
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have a : ∀ z : D.V, m • z ∈ D.Λ → (m * i.t) • (i.t : ℚ)⁻¹ • z ∈ D.Λ := fun z hz => by
    rwa [mul_smul, nsmul_inv _ ht]
  have := (W.root hM hm ht (eta_tors μ (a y hy)) (eta_tors μ (a y' hy'))).1
    (W.iso ε.symm (hw _ _ _ (Nat.mul_pos hm ht) (a y hy) (a y' hy')))
  rw [← map_nsmul, ← map_nsmul, nsmul_inv _ ht, nsmul_inv _ ht, mul_smul, mul_smul, nsmul_inv _ ht,
    map_nsmul D.ψ i.t, AddMonoidHom.nsmul_apply, ← map_nsmul, nsmul_inv _ ht] at this
  rw [one_mul]
  exact this
theorem admissible_of_level {p : InfiniteLevelPoint₂ D s} {u : NaiveModuliObject₂ i Ω} (h : IsImageAtLevel₂ i p u) : u.Adm s := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨ε⟩ := cl_eq.1 ((locallyIso_iff_class_eq (invertible_pullback _ hL) (invertible_tensorPower p.inv _)).1 hp)
  refine ⟨kottwitzCondition_of_iso₃ θ hl p.kott, ⟨(Hom.app θ _).comp p.μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ?_⟩, h1, h2⟩
  · exact (congrArg (Hom.app θ _) (p.μ.lin b y)).trans (app_orderActionOnPoints hl b _)
  · exact (map_eq_zero_iff _ (app_inj θ _)).trans (p.μ.ker y)
  · obtain ⟨x, rfl⟩ := app_surj θ _ x
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn (app_inj θ _ (by rw [map_nsmul, hx, map_zero]))
    exact ⟨y, rfl⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have hx := eta_tors p.μ hy
  have hx' := eta_tors p.μ hy'
  obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value (x := Hom.app θ _ (p.μ.η y)) (y := Hom.app θ _ (p.μ.η y')) hL hm
    (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hx', map_zero])
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (t_pos i).ne'
  have h3 := W.tp p.inv hm hx hx' (hw m y y' hm hy hy') r
  rw [← Nat.succ_eq_add_one, ← hr] at h3
  have := (W.existsUnique_weilPairing_value (invertible_pullback _ hL) hm hx hx').unique (W.pb θ hx hc) (h3.iso ε)
  rw [this, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, one_mul, ← AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← mul_smul] at hc
  exact hc
end UnitaryShimuraModels.Lvc
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}

theorem neg_comm (θ : Hom X Y) :
    Polarisation.negMor X.f X.L ≫ Hom.m θ = Hom.m θ ≫ Polarisation.negMor Y.f Y.L := by
  have h1 := congrArg Subtype.val (map_neg (Hom.app θ X.f) ⟨𝟙 X.A, Category.id_comp _⟩)
  have h2 := congrArg Subtype.val (map_neg (Pt.res Y (Hom.m θ) (Hom.over θ)) ⟨𝟙 Y.A, Category.id_comp _⟩)
  have h3 : Hom.app θ X.f ⟨𝟙 X.A, Category.id_comp _⟩ =
      Pt.res Y (Hom.m θ) (Hom.over θ) ⟨𝟙 Y.A, Category.id_comp _⟩ :=
    Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact h1.trans ((congrArg (fun z => (-z).1) h3).trans h2.symm)

theorem hom_ext_app {u v : Hom X Y} (h : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t), Hom.app u t x = Hom.app v t x) :
    u = v := Hom.ext' (by
  have := congrArg Subtype.val (h X.f ⟨𝟙 X.A, Category.id_comp _⟩)
  simpa using this)

theorem kEq_one_pb_of_iso {θ : Hom X Y} {θ' : Hom Y X} (h : Hom.comp θ θ' = Hom.id Y) (h' : Hom.comp θ' θ = Hom.id X)
    {M : Y.A.Modules} (hM : Inv M) (hK : KEq Y M 1) : KEq X (pb (Hom.m θ) M) 1 := fun T _ _ z => by
  have e : ∀ {T' : SmallScheme₄} (t : T' ⟶ Sp R) (w : Y.Pt t), Hom.app θ t (Hom.app θ' t w) = w := fun t w => by
    rw [← Hom.comp_app, h]; exact Subtype.ext (Category.comp_id _)
  have e' : ∀ {T' : SmallScheme₄} (t : T' ⟶ Sp R) (w : X.Pt t), Hom.app θ' t (Hom.app θ t w) = w := fun t w => by
    rw [← Hom.comp_app, h']; exact Subtype.ext (Category.comp_id _)
  rw [one_smul, inK_iff_pairing_eq_zero (invertible_pullback _ hM)]
  constructor
  · intro H
    have : MemPolarisationKernel Y M (Hom.app θ _ z) := by
      rw [inK_iff_pairing_eq_zero hM]; intro T' ψ y
      rw [← e _ y, ← Hom.app_res, ← bil_picPullback_eq_bil_app]; exact H T' ψ _
    have h0 := (hK T _).1 this
    rw [one_smul] at h0
    rw [← e' _ z, h0, map_zero]
  · rintro rfl T' ψ y; rw [map_zero, bil_zero_right]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem dvd_of_tors {p : InfiniteLevelPoint₂ D s} {a b : ℕ} (hb : 0 < b) (h : ∀ x : p.X.P Ω, b • x = 0 → a • x = 0) : b ∣ a := by
  let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 : b • p.μ.η ((b : ℚ)⁻¹ • D.e j) = 0 := by
    rw [← map_nsmul, div_nsmul b hb, p.μ.ker]; exact D.e_mem j
  have h2 := h _ h1
  rw [← map_nsmul, p.μ.ker, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at h2
  have hden := Lvc.den_one _ j h2
  have hq := Rat.coe_int_num_of_den_eq_one hden
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (a : ℚ) = b * ((a : ℚ) * (b : ℚ)⁻¹).num := by rw [hq]; field_simp
  exact Int.natCast_dvd_natCast.1 ⟨_, by exact_mod_cast e⟩

theorem eq_of_principal {p : InfiniteLevelPoint₂ D s} {M : p.X.A.Modules} (hM : Inv M) (hK : KEq p.X M 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t), a • bil (cl M hM) x y = b • bil (cl p.L p.inv) x y) :
    a = b := by
  refine Nat.dvd_antisymm (dvd_of_tors (p := p) ha fun x hx => ?_) (dvd_of_tors (p := p) hb fun x hx => ?_)
  · have : MemPolarisationKernel p.X p.L (b • x) := by
      rw [inK_iff_pairing_eq_zero p.inv]; intro T ψ y
      rw [map_nsmul, bil_nsmul_right, ← h, ← bil_nsmul_right, ← map_nsmul, hx, map_zero, bil_zero_right]
    simpa using (p.ker Ω _).1 this
  · have : MemPolarisationKernel p.X M (a • x) := by
      rw [inK_iff_pairing_eq_zero hM]; intro T ψ y
      rw [map_nsmul, bil_nsmul_right, h, ← bil_nsmul_right, ← map_nsmul, hx, map_zero, bil_zero_right]
    simpa using (hK Ω _).1 this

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
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem div_hom (isog : IsogOf) (fac : Factor) {p p' : InfiniteLevelPoint₂ D s} {m : ℕ} (hm : 0 < m) (φ : Hom p.X p'.X)
    (hη : ∀ y, Hom.app φ _ (p.μ.η ((1 : D.G) • y)) = p'.μ.η (m • y)) :
    ∃ θ : Hom p.X p'.X, Hom.comp θ (m • Hom.id p.X) = φ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y := by
  obtain ⟨θ, hθ, -⟩ := hfac isog fac φ m hm fun x hx => by
    obtain ⟨z, rfl⟩ := p.μ.surj x m hm hx
    rw [← one_smul D.G z, hη, (p'.μ.ker _).2]
    rw [← map_nsmul, p.μ.ker] at hx; exact hx
  refine ⟨θ, hθ, fun y => ?_⟩
  rw [← div_nsmul m hm y, map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hθ, ← one_smul D.G ((m : ℚ)⁻¹ • y), hη,
    one_smul, div_nsmul m hm]

theorem rel_one_iso (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus)
    {p p' : InfiniteLevelPoint₂ D s} (h : Rel 1 p p') :
    ∃ θ, PObj.IsIsoBy p.toPObj p'.toPObj θ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
  obtain ⟨θ, hθ, hθη⟩ := div_hom isog fac hm φ hη
  obtain ⟨m₂, -, -, φ₂, hm₂, -, -, -, -, hη₂⟩ := rel_inv rig ic isog fac ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩
  rw [inv_one] at hη₂
  obtain ⟨θ', -, hθη'⟩ := div_hom isog fac hm₂ φ₂ hη₂
  have e1 : Hom.comp θ' θ = Hom.id p.X := ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    rw [Hom.comp_app, hθη, hθη', hom_app_id]
  have e2 : Hom.comp θ θ' = Hom.id p'.X := ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
    rw [Hom.comp_app, hθη', hθη, hom_app_id]
  have hiso : IsIso (Hom.m θ) := ⟨⟨Hom.m θ', congrArg Hom.m e1, congrArg Hom.m e2⟩⟩
  have hol : IsOrderLinearHom p.i p'.i θ := fun b => ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have l1 := p.μ.lin b y
    have l2 := p'.μ.lin b y
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, hθη, ← l1, hθη, l2]
  refine ⟨θ, ⟨hiso, hol, ?_⟩, hθη⟩
  have hφθ : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : p.X.Pt t), Hom.app φ t x = m • Hom.app θ t x := fun t x => by
    rw [← hθ, Hom.comp_app, app_nsmul_id, map_nsmul]
  have hbil : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t),
      (c' * m * m) • bil (cl p'.L p'.inv) (Hom.app θ t x) (Hom.app θ t y) = c • bil (cl p.L p.inv) x y := by
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    intro T t x y
    rw [← hL, hφθ, hφθ, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul]
  have hK := kEq_one_pb_of_iso e2 e1 p'.inv p'.ker
  have hcN : c' * m * m = c := eq_of_principal (p := p) (invertible_pullback _ p'.inv) hK (by positivity) hc
    fun T t x y => by rw [cl_pullback₂ _ p'.inv, bil_picPullback_eq_bil_app]; exact hbil T t x y
  have hsc : SameCl p.X (pb (Hom.m θ) p'.L) p.L := by
    refine ((cc Ω D.g D.g p.X p.X).2.2.2.1 _ _ (c' * m * m) (invertible_pullback _ p'.inv) p.inv (by positivity)).1 ?_
    rw [sameCl_tensorPower_pullback_iff θ p'.inv p.inv]; intro T t x y; rw [hbil, hcN]
  have hnrm : Nrm p.X p.i (D.a : D.O) (pb (Hom.m θ) p'.L) := by
    refine ⟨?_, ?_⟩
    · show LocallyIsomorphicOnBase p.X (pb (Polarisation.negMor p.X.f p.X.L) (pb (Hom.m θ) p'.L)) (pb (Hom.m θ) p'.L)
      rw [Lvc.locallyIso_iff_class_eq (invertible_pullback _ (invertible_pullback _ p'.inv)) (invertible_pullback _ p'.inv)]
      have h0 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) p'.inv).1 p'.nrm.1
      change pbc _ (pbc _ (cl p'.L p'.inv)) = pbc _ (cl p'.L p'.inv)
      rw [picPullback_comp, neg_comm, ← picPullback_comp]; exact congrArg _ h0
    · rw [Lvc.locallyIso_iff_class_eq (invertible_pullback _ (invertible_pullback _ p'.inv)) (invertible_pullback _ (invertible_pullback _ p'.inv))]
      have h0 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) (invertible_pullback _ p'.inv)).1 p'.nrm.2
      change pbc _ (pbc _ (cl p'.L p'.inv)) = pbc _ (pbc _ (cl p'.L p'.inv))
      have o1 := congrArg Hom.m (hol (D.a : D.O))
      have o2 := congrArg Hom.m (hol (star (D.a : D.O)))
      simp only [Hom.comp_m] at o1 o2
      rw [picPullback_comp, picPullback_comp, o1, o2, ← picPullback_comp, ← picPullback_comp]; exact congrArg _ h0
  exact ((rc Ω D.g p.X D.O p.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _ (invertible_pullback _ p'.inv) p.inv
    hsc hnrm p.nrm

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

def SimConst : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (δ : D.G) (p p' : InfiniteLevelPoint₂ D s) (m c c' : ℕ) (φ : Hom p.X p'.X) (q : ℚ),
  0 < m → 0 < c → 0 < c' → SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c) →
  (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) → D.Sim δ q → 0 < q → (c : ℚ) * q = m ^ 2 * c'

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem smul_nsmul' (δ : D.G) (n : ℕ) (y : D.V) : δ • (n • y) = n • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) n y

theorem rel_rescale (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (sc : SimConst)
    (δ : D.G) (p p' : InfiniteLevelPoint₂ D s) (m : ℕ) (h : Rel δ p p') (hm : 0 < m) (hΛ : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) :
    ∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ HasQuasiInverse φ ∧ (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) ∧
      ∀ (c : ℚ) (c₁ c₂ : ℕ), D.Sim δ c → 0 < c → 0 < c₂ → (c₁ : ℚ) * c = m ^ 2 * c₂ →
        SameCl p.X (tp (pb (Hom.m φ) p'.L) c₂) (tp p.L c₁) := by
  obtain ⟨m₀, c, c', φ₀, hm₀, hc, hc', hφ₀, hL, hη⟩ := h
  obtain ⟨φ, hφ, -⟩ := hfac isog fac (m • φ₀) m₀ hm₀ fun x hx => by
    obtain ⟨w, rfl⟩ := p.μ.surj x m₀ hm₀ hx
    rw [← map_nsmul, p.μ.ker] at hx
    rw [← smul_inv_smul δ w, app_nsmul_hom, hη, ← map_nsmul, p'.μ.ker, ← smul_nsmul']
    exact hΛ _ hx
  have e : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (z : p.X.Pt t), m₀ • Hom.app φ t z = m • Hom.app φ₀ t z := fun t z => by
    rw [← map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hφ, app_nsmul_hom]
  have hηφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y) := fun y => by
    rw [← div_nsmul m₀ hm₀ y, smul_nsmul', map_nsmul, map_nsmul, e, hη, div_nsmul m₀ hm₀ y, map_nsmul]
  refine ⟨φ, fun b => ptDet rig _ _ fun x n hn hx => ?_, ?_, hηφ, ?_⟩
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    rw [← smul_inv_smul δ y]
    have l1 := p.μ.lin b (δ • δ⁻¹ • y)
    have l2 := p'.μ.lin b (m • δ⁻¹ • y)
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, ← l1, ← D.G_lin, hηφ, hηφ, ← l2, smul_comm]
  · obtain ⟨ψ₀, h1, -⟩ := exists_quasiInverse_of_marking ic isog fac hm₀ hc hL hη
    refine ⟨m₀ • ψ₀, m * c, Nat.mul_pos hm hc, hom_ext_app fun t z => ?_⟩
    rw [Hom.comp_app, app_nsmul_hom, ← map_nsmul, e, map_nsmul, ← Hom.comp_app, h1, app_nsmul_id,
      app_nsmul_id, mul_smul]
  · intro q c₁ c₂ hsim hq hc₂ hc1
    have hsc := sc k D Ω s δ p p' m₀ c c' φ₀ q hm₀ hc hc' hL hη hsim hq
    have hnat : c₂ * m * m * c = m₀ * m₀ * c' * c₁ := by
      have : ((c₂ * m * m * c : ℕ) : ℚ) = ((m₀ * m₀ * c' * c₁ : ℕ) : ℚ) := by
        push_cast
        apply mul_right_cancel₀ hq.ne'
        linear_combination ((c₂ : ℚ) * m * m) * hsc - ((m₀ : ℚ) * m₀ * c') * hc1
      exact_mod_cast this
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    have key : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t), (m₀ * m₀) • bil (cl p'.L p'.inv) (Hom.app φ t x)
        (Hom.app φ t y) = (m * m) • bil (cl p'.L p'.inv) (Hom.app φ₀ t x) (Hom.app φ₀ t y) := by
      intro T t x y
      rw [mul_smul, ← bil_nsmul_right, ← bil_nsmul_left, e, e, bil_nsmul_left, bil_nsmul_right, ← mul_smul]
    have hN : 0 < m₀ * m₀ * c' := by positivity
    refine ((cc Ω D.g D.g p.X p.X).2.2.2.1 _ _ _ (invertible_tensorPower (invertible_pullback _ p'.inv) c₂) (invertible_tensorPower p.inv c₁) hN).1 ?_
    rw [sameCl_iff (invertible_tensorPower (invertible_tensorPower (invertible_pullback _ p'.inv) c₂) _) (invertible_tensorPower (invertible_tensorPower p.inv c₁) _)]
    intro T t x y
    rw [cl_tensorPower (invertible_tensorPower (invertible_pullback _ p'.inv) c₂), cl_tensorPower (invertible_pullback _ p'.inv), cl_tensorPower (invertible_tensorPower p.inv c₁), cl_tensorPower p.inv,
      cl_pullback₂ _ p'.inv]
    simp only [bil_nsmul, bil_picPullback_eq_bil_app, smul_smul]
    rw [show m₀ * m₀ * c' * c₂ = (c' * c₂) * (m₀ * m₀) by ring, mul_smul, key, smul_smul,
      show c' * c₂ * (m * m) = (c₂ * m * m) * c' by ring, mul_smul, hL, smul_smul, hnat]

end UnitaryShimuraModels.HeckeRelationCalculus
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.Lvc
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}
def Mid (i : Lev D) (p p' : InfiniteLevelPoint₂ D s) (α : Hom p.X p'.X) : Prop :=
  IsIso (Hom.m α) ∧ IsOrderLinearHom p.i p'.i α ∧ pbc (Hom.m α) (i.t • cl p'.L p'.inv) = i.t • cl p.L p.inv ∧
    (∀ j, Hom.app α _ (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)) = p'.μ.η ((i.n : ℚ)⁻¹ • D.e j)) ∧
    ∀ r, Hom.app α _ (p.μ.η (i.x r)) = p'.μ.η (i.x r)
theorem iso_iff_mid {p p' : InfiniteLevelPoint₂ D s} {u u' : NaiveModuliObject₂ i Ω} (h : IsImageAtLevel₂ i p u) (h' : IsImageAtLevel₂ i p' u') :
    u.Iso u' ↔ ∃ α, Mid i p p' α := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨θ', hθ', hl', hp', h1', h2'⟩ := h'
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  constructor
  · rintro ⟨φ, hφ, l, q, a1, a2⟩
    obtain ⟨ψ, hψ⟩ := exists_inv θ'
    rw [isOrderLinearHom_iff] at l
    replace q := (lIso_pb_iff_pbc_cl_eq hL' hL).1 q
    have e : Hom.m (Hom.comp ψ (Hom.comp φ θ)) ≫ Hom.m θ' = Hom.m θ ≫ Hom.m φ := by simp [hψ]
    refine ⟨Hom.comp ψ (Hom.comp φ θ), by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
      fun j => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
    · rw [← cancel_mono (Hom.m θ'), Category.assoc, Category.assoc, hl', e, reassoc_of% e, reassoc_of% hl, l]
    · rw [← hp', picPullback_comp, e, ← picPullback_comp, q, hp]
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, reassoc_of% h1, h1']
      exact a1 j
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, reassoc_of% h2, a2, h2']
  · rintro ⟨α, hα, l, q, a1, a2⟩
    obtain ⟨ψ, hψ⟩ := exists_inv θ
    rw [isOrderLinearHom_iff] at l
    have e : Hom.m θ ≫ Hom.m (Hom.comp θ' (Hom.comp α ψ)) = Hom.m α ≫ Hom.m θ' := by simp [hψ]
    refine ⟨Hom.comp θ' (Hom.comp α ψ), by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_,
      (lIso_pb_iff_pbc_cl_eq hL' hL).2 ?_, fun j => ?_, fun j => ?_⟩
    · rw [← cancel_epi (Hom.m θ), ← reassoc_of% hl, e, reassoc_of% e, reassoc_of% l, hl']
    · rw [Hom.comp_m, Hom.comp_m, ← picPullback_comp, ← picPullback_comp, hp', q, ← hp, picPullback_comp, hψ, IsIso.inv_hom_id, picPullback_id]
    · rw [← h1, ← h1']
      refine (Category.assoc _ (Hom.m θ) _).trans ?_
      rw [e, ← a1, Hom.app_val, Category.assoc]
    · rw [← h2, ← h2', Category.assoc, e, ← a2, Hom.app_val, Category.assoc]
variable [IsAlgClosed Ω] [CharZero Ω]
theorem mid_rel {p p' : InfiniteLevelPoint₂ D s} {α : Hom p.X p'.X} (h : Mid i p p' α) : ∃ a ∈ i.K, Rel a p p' := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, 1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm
omit [IsAlgClosed Ω] [CharZero Ω] in
theorem exists_twist (p : InfiniteLevelPoint₂ D s) {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) :
    ∃ μ : Mark D p.X p.i p.L 1, ∀ y, μ.η y = p.μ.η (a • y) := by
  refine ⟨⟨p.μ.η.comp (DistribSMul.toAddMonoidHom D.V a), fun b y => ?_, fun y => (p.μ.ker _).trans (ha y),
    fun x n hn hx => ?_, ?_⟩, fun _ => rfl⟩
  · exact (congrArg p.μ.η (D.G_lin a b y)).trans (p.μ.lin b _)
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    exact ⟨a⁻¹ • y, congrArg p.μ.η (smul_inv_smul a y)⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨v, hv⟩ := sim_one ha
  have e : ∀ (m : ℕ) (y : D.V), m • a • y = a • m • y := fun m y =>
    (map_nsmul (DistribSMul.toAddMonoidHom D.V a) m y).symm
  refine ⟨ζ.comp (AddMonoidHom.toMultiplicative v.toAddMonoidHom), hζ.comp v.injective, fun m y y' hm hy hy' => ?_⟩
  have := hw m (a • y) (a • y') hm (by rwa [e, ha]) (by rwa [e, ha])
  rw [e, hv] at this
  exact this
theorem rel_mid (rc : RelCalc) {p p' : InfiniteLevelPoint₂ D s} {a : D.G} (ha : a ∈ i.K) (h : Rel a p p') : ∃ α, Mid i p p' α := by
  obtain ⟨μ, hμ⟩ := exists_twist p ha.1
  obtain ⟨m, c, c', φ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨θ, ⟨hθ, l, q⟩, e⟩ := (rc k D Ω s).2.2.2.1 { p with μ := μ } p'
    ⟨m, c, c', φ, h1, h2, h3, h4, h5, fun y => by rw [one_smul]; exact (congrArg (Hom.app φ _) (hμ y)).trans (h6 y)⟩
  have fix : ∀ y, a • y - y ∈ D.Λ → Hom.app θ _ (p.μ.η y) = p'.μ.η y := fun y hy =>
    (congrArg (Hom.app θ _) ((hμ y).trans (eta_eq p.μ hy)).symm).trans (e y)
  refine ⟨θ, hθ, l, ?_, fun j => fix _ (ha.2.1 j), fun j => fix _ (ha.2.2 j)⟩
  rw [map_nsmul]
  exact congrArg (i.t • ·) ((lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 q)
end UnitaryShimuraModels.Lvc
open UnitaryShimuraModels.Lvc in
theorem UnitaryShimuraModels.levelStructureCalculus_of_baseChange (bc : UnitaryShimuraModels.AbelianSchemeBaseChangeExists) (rc : UnitaryShimuraModels.RelCalc) : UnitaryShimuraModels.LevelStructureCalculus := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun u => ⟨exists_level_of_admissible bc u, fun ⟨_, h⟩ => admissible_of_level h⟩, kernelEq_of_admissible, fun _ _ _ _ h h' =>
    (iso_iff_mid h h').trans ⟨fun ⟨_, h⟩ => mid_rel h, fun ⟨_, ha, h⟩ => rel_mid rc ha h⟩⟩
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem specMap_algebraMap_self₄ : spm (algebraMap Ω Ω) = 𝟙 _ := by
  rw [Algebra.algebraMap_self]; exact Spec.map_id (CommRingCat.of Ω)

theorem aut_id (rc : RosatiCalculus) (i : Lev D) (a : D.G) (haK : a ∈ i.K) (p : InfiniteLevelPoint₂ D s) (θ : Hom p.X p.X)
    (hiso : IsIso (Hom.m θ)) (hli : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) p.L) p.L)
    (hθ : ∀ y, Hom.app θ _ (p.μ.η y) = p.μ.η (a⁻¹ • y)) : Hom.m θ = 𝟙 _ := by
  obtain ⟨u, θ₀, hiso₀, -, hli₀, hP₀, -⟩ := exists_levelImage_of_rosatiCalculus₂ rc k D Ω s i p
  haveI := hiso₀
  obtain ⟨θ₀', hθ₀'⟩ := Lvc.exists_inv θ₀
  let Θ : Hom u.X u.X := Hom.comp θ₀ (Hom.comp θ θ₀')
  have hΘ : Hom.m Θ = inv (Hom.m θ₀) ≫ Hom.m θ ≫ Hom.m θ₀ := by
    simp only [Θ, Hom.comp_m, hθ₀', Category.assoc]
  have hΘi : IsIso (Hom.m Θ) := by rw [hΘ]; infer_instance
  have he : Hom.m Θ ≫ u.u.f = u.u.f := Hom.over Θ
  have key := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le i.hn
    (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit u.u (@asIso _ _ _ _ (Hom.m Θ) hΘi) he
    (fun {T} t x y => congrArg Subtype.val (Θ.2 t x y)) ?_ ?_
  · have k2 : (Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀ = 𝟙 _ := key
    calc Hom.m θ = Hom.m θ₀ ≫ ((Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀) ≫ Hom.m θ₀' := by
          rw [hθ₀']; simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
      _ = 𝟙 _ := by rw [k2, Category.id_comp, hθ₀', IsIso.hom_inv_id]
  · intro j
    have h1 : (u.u.P j).1 = (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ₀ := by
      rw [hP₀ j, specMap_algebraMap_self₄, Category.id_comp]
    rw [asIso_hom, h1]
    show ((p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ₀) ≫ (Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀ = _
    rw [hθ₀']
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc]
    congr 1
    exact (congrArg Subtype.val (hθ _)).trans (congrArg Subtype.val (Lvc.eta_eq p.μ ((i.K.inv_mem haK).2.1 j)))
  · intro q
    refine ⟨⊤, trivial, ?_⟩
    have polarization_condition := u.u.pol_isInvertible
    have c1 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ polarization_condition) (invertible_tensorPower p.inv i.t)).1 hli₀
    have c2 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p.inv) p.inv).1 hli
    rw [cl_tensorPower p.inv] at c1
    obtain ⟨I⟩ := (cl_eq (h := invertible_pullback (Hom.m Θ) polarization_condition) (h' := polarization_condition)).1 (by
      show pbc ((Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀) (cl u.u.pol polarization_condition) = cl u.u.pol polarization_condition
      have c1' : pbc (Hom.m θ₀) (cl u.u.pol polarization_condition) = i.t • cl p.L p.inv := c1
      have c2' : pbc (Hom.m θ) (cl p.L p.inv) = cl p.L p.inv := c2
      rw [← picPullback_comp, ← picPullback_comp, c1', map_nsmul, c2', ← c1', picPullback_comp, hθ₀', IsIso.inv_hom_id, picPullback_id]
      rfl)
    exact ⟨(Scheme.Modules.pullback _).mapIso I⟩

end UnitaryShimuraModels.HeckeRelationCalculus
end
end
