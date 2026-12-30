import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.ZetaOperatorLift
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CauchySeriesTheta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Trace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
noncomputable section
open scoped Classical ArtinAllFields.EF.MC
namespace ArtinAllFields.EF.Op.BoundaryOperators
open Filter _root_.ArtinAllFields.Cx
open MC (LaurentRing₃ FieldChoices GlobalChoices₂)
open MC.Th (idelicThetaOperator Adm stageThetaOperator)
open MC.MainConjecturePropagation.ThetaPropagation (lmap)
open scoped ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open Sh (Oper)
open EF.Rat.CompressionRigidity.BoundaryValueLift
variable {p n : ℕ} [Fact p.Prime] {R G : Type} [CommRing R] [Algebra ℤ_[p] R] [CommGroup G] [Finite G]

section
variable {K B : Type} [Field K] [NumberField K] {X : Side p K} {L M : Set (Pl K)} [CommRing B] [Algebra ℤ_[p] B] {cl : (Af K)ˣ →* G}

structure Ready (u : ℤ_[p] × ℤ_[p]) (T₁ : G × ℤ → Oper n R X L) (T₂ : G × ℤ → Oper 1 R X L) : Prop where
  left : Joins (fun b => algebraMap ℤ_[p] R (cond b u.1 1)) T₁ true T₂
  right : Joins (fun b => algebraMap ℤ_[p] R (cond b u.2 1)) T₂ true T₁
  fst : Coeffs T₁
  snd : Coeffs T₂
  comm : ∀ x v, (T₂ x * Oper.hecke X L v 1 - Oper.hecke X L v 1 * T₂ x).Null

open EF.Rat in
theorem Ready.lifts [NeZero n] {u} {T₁ : G × ℤ → Oper n R X L} {T₂} (h : Ready u T₁ T₂) (lev : IsLev p L) (nil : IsNilpotent (p : R)) {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn L χ) (s d)
    (x : G × ℤ) {σ : G → ℤ → R} (sc : ∀ g k r, CompressionRigidity.IsSc (CompressionRigidity.move s χ (CompressionRigidity.fl d (T₂ (x.1 / g, x.2 - k)))) r → σ g k = r) :
    ∃ Z, CompressionRigidity.Conv atTop (fun M : ℕ => ∑ᶠ g, ∑ k ∈ Finset.Icc (-M : ℤ) M, σ g k • CompressionRigidity.fl d (T₁ (g, k))) Z ∧
      ∀ ω : (Af K)ˣ →* Rˣ, IsLocallyConstant ω → CompressionRigidity.Lifts ω fun b => algebraMap ℤ_[p] R (cond b (cond (xor s d) u.2 u.1) 1) • CompressionRigidity.move s χ Z := by
  have mv {N} (T : Oper N R X L) : CompressionRigidity.move s χ (CompressionRigidity.fl d T) = CompressionRigidity.move (xor s d) χ T := by cases s <;> cases d <;> simp [CompressionRigidity.move, CompressionRigidity.fl, Oper.flip_flip _ lev nil]
  choose r is using fun x => sc_move lev nil c (h.comm x) (xor s d)
  obtain rfl : σ = fun g k => r (x.1 / g, x.2 - k) := funext₂ fun g k => sc g k _ (mv (N := 1) _ ▸ is _)
  obtain ⟨Z, cv, li⟩ := CompressionRigidity.BoundaryValueLift.lifts h.left h.right h.fst h.snd lev nil c _ is x
  refine ⟨CompressionRigidity.fl d Z, ?_, ?_⟩
  · have _ := Fintype.ofFinite G
    have := conv_move lev nil (χ := 1) (ArtinAllFields.Pat.cls_comp c fun _ => 1) cv d
    simp only [CompressionRigidity.move, AlgHom.comp_apply, Oper.twistBy_one] at this
    simpa only [map_sum, map_smul, win, Finset.sum_product, finsum_eq_sum_of_fintype, Set.Finite.toFinset_univ] using this
  · rw [mv]; generalize xor s d = e at li; cases e <;> exact li

theorem ratio_mul (u : Bool → ℤ_[p]ˣ) (r : R) (b) : algebraMap R (LaurentMonoidAlgebra R G) (algebraMap ℤ_[p] R (cond b (u true / u false).1 1)) * algebraMap R _ (algebraMap _ R (u false).1 * r) =
    algebraMap R _ (algebraMap _ R (u b).1 * r) := by
  rw [← map_mul, ← mul_assoc, ← map_mul]
  cases b
  · rw [cond_false, one_mul]
  · rw [cond_true, ← Units.val_mul, div_mul_cancel]

theorem katz_eq [NeZero n] (κ : X.KroneckerData B) (g : B →+* R) (nil : IsNilpotent (p : R)) (hc : IsClassFn M cl) (le : L ⊆ M) (lev : IsLev p M) :
    katz n L M cl κ g = letter X L M (lC ∘ 1) cl fun s => lC ∘ g ∘ ArtinAllFields.Zeta.kernel κ n n s := funext fun x => by
  have z := zeta_katz (n := n) κ g lev nil
  have co (k) (r : R) : MC.LaurentRing₃.coeff k (lC r) = if k = 0 then r else 0 := HahnSeries.coeff_single.trans (by congr)
  have := Bd.BoundaryCoefficients.zeta_eq (zeta_mul hc z fun q => if x.2 = 0 ∧ q = x.1 then 1 else 0) le
  rw [mul_one] at this
  rw [letter_map hc le z]
  refine this.trans (.trans (congrArg (stageThetaOperator X L M _ · _) ?_) ((MC.Th.zop_smul_eq_comp_mulLeft (zeta_cut hc z x.1) le (.id R) (if x.2 = 0 then 1 else 0)).trans (congrArg _ ?_))) <;>
    ext <;> by_cases h : x.2 = 0 <;> simp [co, h]

variable (X) in
theorem joins_katz (n n' : ℕ) [NeZero n] [NeZero n'] (κ : X.KroneckerData B) : ∃ u, ∀ {R G : Type} [CommRing R] [Algebra ℤ_[p] R] [CommGroup G] [Finite G] (g : B →+* R) {L M} {cl : (Af K)ˣ →* G},
    IsNilpotent (p : R) → IsClassFn M cl → L ⊆ M → IsLev p M → Joins (fun b => algebraMap ℤ_[p] R (cond b u 1)) (katz n L M cl κ g) true (katz n' L M cl κ g) := by
  obtain ⟨w, u, H⟩ := Sh.Oper.hasBd_katz n n' κ
  refine ⟨(u true / u false).1, @fun R G _ _ _ _ g L M cl nil hc le lev => ?_⟩
  have z (n) [NeZero n] := (zeta_katz (n := n) κ g lev nil).map lC
  rw [katz_eq κ g nil hc le lev, katz_eq κ g nil hc le lev]
  have c : IsClassFn M (taut (lC ∘ (1 : (Af K)ˣ → R)) cl) := ArtinAllFields.Pat.cls_comp hc fun q => MonoidAlgebra.of (LaurentRing₃ R) G q * up G (lC 1)
  refine joins_letter hc le (z n) (z (n + n')) (z n') fun _ _ _ _ => ⟨_, (((u false).isUnit.map (algebraMap _ R)).mul (H R g nil).1).map (algebraMap R _), fun b => ?_⟩
  rw [ratio_mul, map_mul, Bd.BoundaryCoefficients.map_padic nil (algebraMap R _), ← Algebra.smul_def]
  exact (H (LaurentMonoidAlgebra R G) ((algebraMap R _).comp g) (zeta_taut hc (z n)).nil).2 b _ _ L M lev le _ 1 _ _ c (fun _ => ⟨c, c⟩) (by simp [taut])

theorem ready_katz (n : ℕ) [NeZero n] (κ : X.KroneckerData B) : ∃ u, ∀ {R G : Type} [CommRing R] [Algebra ℤ_[p] R] [CommGroup G] [Finite G] (g : B →+* R) {L M} {cl : (Af K)ˣ →* G},
    IsNilpotent (p : R) → IsClassFn M cl → L ⊆ M → IsLev p M → IsLev p L → Ready u (katz n L M cl κ g) (katz 1 L M cl κ g) := by
  obtain ⟨u, a⟩ := joins_katz X n 1 κ
  obtain ⟨v, b⟩ := joins_katz X 1 n κ
  refine ⟨(u, v), @fun R G _ _ _ _ g L M cl nil hc le lev l => ?_⟩
  have z (n) [NeZero n] := (zeta_katz (n := n) κ g lev nil).map lC
  refine ⟨a g nil hc le lev, b g nil hc le lev, ?_, ?_, ?_⟩ <;> rw [katz_eq κ g nil hc le lev]
  exacts [coeffs_letter hc le (z n), coeffs_letter hc le (z 1), fun x v => MC.Th.null_zop_commutator_hecke (zeta_cut hc (z 1) x.1) le _ l v 1]
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (a a' : ℕ)

theorem idele_unit {K : IntermediateField ℚ ArtinSoluble.Qb} {A : Type} [NumberField K] [NormedField A] (v w : Pl K) (e : v.adicCompletion K ≃+* A) (h : IsHomeomorph e) (x : Aˣ) (n : ‖x.1‖ = 1) :
    ArtinSoluble.Z.K.Ad.val w (ArtinSoluble.L.Op.idele v (x.map e.symm.toMonoidHom)).1 = 1 := by
  rw [show ∀ y, ArtinSoluble.Z.K.Ad.val w y = Valued.v (ArtinSoluble.L.Op.AdelicRules.ev w y) from fun _ => rfl]
  obtain rfl | ne := eq_or_ne w v; swap
  · rw [ArtinSoluble.L.Op.AdelicRules.ev_idele_ne ne, map_one]
  have := (ArtinSoluble.L.Op.ZetaEigenvalues.norm_iso h (e.symm x)).2.1 (by rwa [e.apply_symm_apply])
  rw [ArtinSoluble.L.Op.AdelicRules.ev_idele]
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.1 this.le) (Valued.toNormedField.one_le_norm_iff.1 this.ge)

set_option maxHeartbeats 800000 in
theorem cen_unit {𝔈 : ArtinSoluble.L.Loc.Curve p} {k : Type} [Field k] [NumberField k] {Q : ArtinSoluble.L.Op.Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P]
    {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, ArtinSoluble.L.Loc.Model 𝔈 (𝒦 v)} (𝔰 : Stage Q K F) (z) : IsSUnit ∅ (𝔰.cen z) := fun w _ => by
  rw [Stage.cen, Units.coe_prod, map_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  have := idele_unit (A := 𝒦 v) (𝔰.X.pl v) w (𝔰.X.iso v) (𝔰.X.homeo v)
  rw [𝔰.X.inc_eq]
  apply this
  exact (ArtinSoluble.L.Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers (F v) (z v))

theorem cen_wildUnits (z) : cen 𝔬 z ∈ EF.Rat.CompressionRigidity.wildUnits p 𝔫.K := by
  have a := part_cen 𝔬 ((cen 𝔬).rangeRestrict z)
  rw [MonoidHom.coe_rangeRestrict] at a
  have b : IsSUnit ∅ (cen 𝔬 z) := letI := 𝔬.alg; cen_unit 𝔬.𝔰 z
  generalize cen 𝔬 z = x at a b
  exact ⟨a, b⟩

theorem signed_rule : ∃ (w : (Witt p)ˣ) (u : Bool → ℤˣ → ℤ_[p]ˣ), ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (τ : 𝔬.Cyc A), IsNilpotent (p : A) → ∀ b,
    ∃ (e : _) (c : ∀ N, [NeZero N] → Ker N N 𝔫.K (LaurentRing₃ A)), (∀ n, c (n + 1) = MC.Th.ker τ n) ∧ ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : LaurentRing₃ A →+* R) {L M U}, Adm 𝔬 L M U →
      Sh.PatchedKunneth.BdRule (a + 1) (a' + 1) 𝔫.X b M (fun N _ => (φ ∘ c N ·)) (fun x => φ (tame 𝔫 A x)) (cen 𝔬) (fun V => φ (cauchyKappaDistribution a a' τ V)) (φ (lC (algebraMap _ A (u b e).1 * algebraMap _ A w.1))) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  obtain ⟨w, u, H⟩ := Sh.PatchedKunneth.bdRule_theta (a + 1) (a' + 1) 𝔬.𝔰 𝔫.X
  refine ⟨w, fun b e => u b * e.map (Int.castRingHom ℤ_[p]).toMonoidHom, fun A _ _ _ τ nil b => ?_⟩
  obtain ⟨e, H⟩ := H _ _ τ.1 b
  refine ⟨e, fun N _ => τ.1.ker 𝔫.X N, fun _ => rfl, fun R _ _ φ L M U h => ?_⟩
  have H := H R φ M (𝔬.isGlobal nil τ h.fin h.X)
  have al : algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A) (algebraMap _ _ w.1) = lC (algebraMap _ A w.1) :=
    (congrArg (HahnSeries.ofPowerSeries ℤ A) (PowerSeries.map_C _ _)).trans (HahnSeries.ofPowerSeries_C _)
  rw [al, Algebra.smul_def, ← Bd.BoundaryCoefficients.map_padic nil (φ.comp lC)] at H
  rw [← show τ.1.tame = tame 𝔫 A from funext fun _ => τ.2 _]
  exact (congrArg _ (by simp [mul_assoc])).mp H

set_option maxHeartbeats 800000

theorem joins_theta : ∃ u : (Bool → ℤˣ) → ℤ_[p], ∀ {R : Type} [CommRing R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] (τ : 𝔬.Cyc R), IsNilpotent (p : R) → ∃ e,
    ∀ {G : Type} [CommGroup G] [Finite G] {L M U} {cl : (Af 𝔫.K)ˣ →* G} {c₁ c₂}, Adm 𝔬 L M U → IsClassFn M cl →
    IsZeta 𝔫.X M (MC.Th.chi τ) c₁ (tame 𝔫 R) ∧ (zetaSite (a + 1) 𝔫.X M (MC.Th.chi τ)).IsExact (c₁ - MC.Th.ker τ a) →
    IsZeta 𝔫.X M (MC.Th.chi τ) c₂ (tame 𝔫 R) ∧ (zetaSite (a' + 1) 𝔫.X M (MC.Th.chi τ)).IsExact (c₂ - MC.Th.ker τ a') →
    Joins (n := a + 1) (n' := a' + 1) (fun b => algebraMap ℤ_[p] R (cond b (u e) 1)) (letter 𝔫.X L M (tame 𝔫 R) cl c₁) true (letter 𝔫.X L M (tame 𝔫 R) cl c₂) := by
  obtain ⟨w, u, H⟩ := signed_rule 𝔬 a a'
  refine ⟨fun e => (u true (e true) / u false (e false)).1, @fun R _ _ _ τ nil => ?_⟩
  choose e c ec H using H R τ nil
  refine ⟨e, @fun G _ _ L M U cl c₁ c₂ h hc k₁ k₂ => joins_letter (n := a + 1) (n' := a' + 1) hc h.le k₁.1 (zeta_tame τ h nil (a + 1 + a')) k₂.1 fun ω₁ ω₂ l₁ l₂ => ?_⟩
  have al (r : R) : algebraMap R (LaurentMonoidAlgebra R G) r = .single 1 (lC r) := rfl
  let χ := both 𝔬 (ω₁.comp (cen 𝔬).range.subtype) (ω₂.comp (cen 𝔬).range.subtype)
  let f (y) : LaurentMonoidAlgebra R G := .single (cl (spot 𝔬 a a' y)) (lC (χ y).1)
  have lχ : IsLocallyConstant χ := lc_both 𝔬 (l₁.comp_continuous continuous_subtype_val) (l₂.comp_continuous continuous_subtype_val)
  have lf : IsLocallyConstant f := (hc.smooth.comp_continuous (continuous_spot 𝔬 a a')).comp₂ lχ fun q r => MonoidAlgebra.single q (lC r.1)
  have d := isUnitDist_kappaDist a a' τ
  have d' : Kron.IsDist .univ fun V => up G (cauchyKappaDistribution a a' τ V) := d.dist.map (up G).toAddMonoidHom
  have un : IsUnit (integ (fun V => up G (cauchyKappaDistribution a a' τ V)) f) := Bd.CentralCharacter₄.isUnit_integ (up G) d.dist d.inv
    (MonoidHom.toHomUnits ⟨⟨f, by simp [f, MonoidAlgebra.one_def]⟩, by simp [f]⟩) lf
  refine ⟨_, ((((u false (e false)).isUnit.map (algebraMap _ R)).mul (w.isUnit.map (algebraMap _ R))).map (algebraMap R _)).mul un, fun b => ?_⟩
  have co := MC.Th.cls_comp hc (MonoidAlgebra.of (LaurentRing₃ R) G)
  replace H := H b (LaurentMonoidAlgebra R G) (up G) h L h.le (fun z => (ω₁ z)⁻¹.map (algebraMap R _).toMonoidHom) (fun z => (ω₂ z)⁻¹.map (algebraMap R _).toMonoidHom)
    (Prod.map id (algebraMap R _) '' EF.Rat.CompressionRigidity.centralCharacterGraph p ω₁) (Prod.map id (algebraMap R _) '' EF.Rat.CompressionRigidity.centralCharacterGraph p ω₂)
    ((l₁.inv.comp (Units.map _)).comp_continuous (continuous_cen 𝔬)) ((l₂.inv.comp (Units.map _)).comp_continuous (continuous_cen 𝔬))
    (fun z => ⟨⟨_, ⟨_, cen_wildUnits 𝔬 z, rfl⟩, rfl⟩, _, ⟨_, cen_wildUnits 𝔬 z, rfl⟩, rfl⟩) _ 1 _ _ co (fun _ => ⟨co, co⟩) (integ (fun V => up G (cauchyKappaDistribution a a' τ V)) f) fun x y => by
      rw [Finset.sum_range_one, mul_comm (integ _ f), ← smul_eq_mul _ (integ _ f), ← Lc.integ_smul d' (isSchwartz_of_isLocallyConstant lf)]
      refine congrArg _ (funext fun z => ?_)
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, al, f, smul_eq_mul, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, mul_one, ← map_mul]
      rw [div_mul_div_comm, div_eq_mul_inv, show χ z = _ from (both_apply ..).trans (mul_inv _ _)]
      simp only [spot, both_apply, powMonoidHom_apply, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.coe_rangeRestrict, Units.val_mul, MonoidHom.comp_apply, Subgroup.coe_subtype]
  simp only [show c b (a + 1 + (a' + 1)) = _ from ec b (a + 1 + a'), ec] at H
  rw [← mul_assoc, ratio_mul fun b => u b (e b)]
  have sy {N} {T U : Oper N (LaurentMonoidAlgebra R G) 𝔫.X L} (k : (U - T).Null) : (T - U).Null := null_via (by rw [sub_self]; exact Oper.null_zero) k
  exact hasBd_congr H (null_smul (sy (whole_congr hc h.le k₁.1 (zeta_tame τ h nil a) k₁.2)) _) (sy (whole_congr hc h.le k₂.1 (zeta_tame τ h nil a') k₂.2))

theorem ready_theta : ∃ u : (Bool → ℤˣ) × (Bool → ℤˣ) → ℤ_[p] × ℤ_[p], ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Algebra (Witt p) R], IsNilpotent (p : R) → ∃ e,
    ∀ {A₁ A₂ G : Type} [CommRing A₁] [Algebra ℤ_[p] A₁] [Algebra (Witt p) A₁] [CommRing A₂] [Algebra ℤ_[p] A₂] [Algebra (Witt p) A₂] [CommGroup G] [Finite G] (φ₁ : A₁ →+* R) (φ₂ : A₂ →+* R),
    IsNilpotent (p : A₁) → IsNilpotent (p : A₂) → φ₁.comp (algebraMap _ _) = algebraMap (Witt p) _ → φ₂.comp (algebraMap _ _) = algebraMap (Witt p) _ →
    ∀ {L M U} {cl : (Af 𝔫.K)ˣ →* G}, Adm 𝔬 L M U → IsClassFn M cl →
    Ready (u e) (fun x : G × ℤ => (idelicThetaOperator 𝔬 A₁ a L M (cl · = x.1) (MC.LaurentRing₃.coeff x.2)).push φ₁ L) fun x => (idelicThetaOperator 𝔬 A₂ 0 L M (cl · = x.1) (MC.LaurentRing₃.coeff x.2)).push φ₂ L := by
  obtain ⟨u, x⟩ := joins_theta 𝔬 a 0
  obtain ⟨v, y⟩ := joins_theta 𝔬 0 a
  refine ⟨Prod.map u v, fun R _ _ _ nil => ?_⟩
  obtain ⟨τ⟩ := 𝔬.nonempty_cyc R nil
  obtain ⟨e, x⟩ := x τ nil
  obtain ⟨e', y⟩ := y τ nil
  refine ⟨(e, e'), ?_⟩
  intro A₁ A₂ G _ _ _ _ _ _ _ _ φ₁ φ₂ n₁ n₂ w₁ w₂ L M U cl h hc
  rw [funext (push_gop_eq_letter w₁ h hc n₁ a), funext (push_gop_eq_letter w₂ h hc n₂ 0)]
  have k₁ := lmap_ker (𝔬.nonempty_cyc A₁ n₁).some τ w₁ h n₁ a
  have k₂ := lmap_ker (𝔬.nonempty_cyc A₂ n₂).some τ w₂ h n₂ 0
  exact ⟨x h hc k₁ k₂, y h hc k₂ k₁, coeffs_letter hc h.le k₁.1, coeffs_letter hc h.le k₂.1, fun x v => MC.Th.null_zop_commutator_hecke (zeta_cut hc k₂.1 x.1) h.le _ h.lev v 1⟩

end ArtinAllFields.EF.Op.BoundaryOperators
