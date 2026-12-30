import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.RankBound
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.h0lvl0n
open ArtinGalois.Fam ArtinGaloisProofs.ComplexRankBound ArtinGaloisProofs.GroupRingAugmentation₂
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

def ball (B : Base) : Subring (Ql B.p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

theorem mem_ball {x : Ql B.p} : x ∈ ball B ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_sub_le_max_of_ultrametric₄ {L : Type} [SeminormedAddCommGroup L] [IsUltrametricDist L] (x y : L) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

def CharacterValueRing (c : Coef B) (χ : Arith D) : Subring (Ql B.p) := (characterValueField₂ c χ).toSubalgebra.toSubring ⊓ ball B

theorem compact_unit (V : IntermediateField ℚ_[B.p] (Ql B.p)) [FiniteDimensional ℚ_[B.p] V] :
    IsCompact {x : Ql B.p | x ∈ V ∧ ‖x‖ ≤ 1} := by
  have : FiniteDimensional ℚ_[B.p] V.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[B.p] V)
  have : ProperSpace V.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[B.p] _
  have h := (isCompact_closedBall (0 : V.toSubalgebra.toSubmodule) 1).image continuous_subtype_val
  convert h using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h1⟩, by simpa using h2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, by simpa using ha⟩

theorem isCompact_characterValueRing (χ : Arith D) (hμ : IsOfFinOrder χ.μ) : IsCompact (CharacterValueRing c χ : Set (Ql B.p)) := by
  have := finiteDimensional_characterValueField c χ hμ
  exact compact_unit (characterValueField₂ c χ)

theorem O_compact (c : Coef B) : CompactSpace c.O := by
  have := c.fin
  refine isCompact_iff_compactSpace.1 ?_
  convert compact_unit c.Ep using 1
  ext x
  exact Oof_mem c

theorem mu_norm (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (g : WeightGroup D) : ‖(χ.μ g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  have : (χ.μ g : Ql B.p) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, show χ.μ g ^ m = 1 from DFunLike.congr_fun h g, Units.val_one]
  exact IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, this⟩)

theorem p_inv : ‖(B.p : Ql B.p)‖ = ((B.p : ℝ)⁻¹) := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p

theorem inv_prime_lt_one₇ : ((B.p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
theorem pinv_nonneg : 0 ≤ ((B.p : ℝ)⁻¹) := by positivity

section gen
variable {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G]

theorem of_sub_one (U : OpenSubgroup G) (g : G) (hg : g ∈ U) :
    ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of O g - 1) = 0 := by
  rw [map_sub, map_one, ArtinSoluble.Iwasawa.proj_of, sub_eq_zero, MonoidAlgebra.one_def]
  congr 1
  exact (QuotientGroup.eq_one_iff g).2 hg

theorem proj_single (U : OpenSubgroup G) (g : G) (a : O) :
    ArtinSoluble.Iwasawa.proj U (algebraMap O _ a * ArtinSoluble.Iwasawa.of O g) = MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a := by
  rw [map_mul, AlgHom.commutes, ArtinSoluble.Iwasawa.proj_of, ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]

theorem proj_surj (U : OpenSubgroup G) (z : ArtinSoluble.Iwasawa.Level O U) :
    ∃ y : ArtinSoluble.Iwasawa O G, ArtinSoluble.Iwasawa.proj U y = z := by
  induction z using ArtinSoluble.Iwasawa.Level.induction with
  | single g a => exact ⟨_, proj_single U g a⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

def iwasawaAugmentation₂ : ArtinSoluble.Iwasawa O G →+* O :=
  (MonoidAlgebra.liftNCRingHom (RingHom.id O) (1 : (G ⧸ (⊤ : OpenSubgroup G).toSubgroup) →* O)
    fun _ _ => Commute.one_right _).comp (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup G)).toRingHom

theorem iwasawaAugmentation_algebraMap_mul_of (g : G) (a : O) : iwasawaAugmentation₂ (algebraMap O _ a * ArtinSoluble.Iwasawa.of O g) = a := by
  simp only [iwasawaAugmentation₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, proj_single]
  simp [MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single]

theorem iwasawaAugmentation_eq_zero_of_proj_eq_zero {U : OpenSubgroup G} (x : ArtinSoluble.Iwasawa O G) (h : ArtinSoluble.Iwasawa.proj U x = 0) : iwasawaAugmentation₂ x = 0 := by
  simp only [iwasawaAugmentation₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← ArtinSoluble.Iwasawa.transition_proj (le_top : U ≤ ⊤), h, map_zero, map_zero]

theorem gen_le {L : Type} [NormedField L] [IsUltrametricDist L] (F : ArtinSoluble.Iwasawa O G →+* L) (κ : O →+* L)
    (U : OpenSubgroup G) (q ρ : ℝ) (hU : ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖F x‖ ≤ q) (hq : q ≤ 1) (hqρ : q ≤ ρ)
    (h1 : ∀ a g, ‖F (algebraMap O _ a * ArtinSoluble.Iwasawa.of O g)‖ ≤ 1)
    (h2 : ∀ a g, ‖F (algebraMap O _ a * ArtinSoluble.Iwasawa.of O g) - κ a‖ ≤ ρ) (x : ArtinSoluble.Iwasawa O G) :
    ‖F x‖ ≤ 1 ∧ ‖F x - κ (iwasawaAugmentation₂ x)‖ ≤ ρ := by
  have key : ∀ z : ArtinSoluble.Iwasawa.Level O U, ∃ y, ArtinSoluble.Iwasawa.proj U y = z ∧ ‖F y‖ ≤ 1 ∧ ‖F y - κ (iwasawaAugmentation₂ y)‖ ≤ ρ := by
    intro z
    induction z using ArtinSoluble.Iwasawa.Level.induction with
    | single g a => exact ⟨_, proj_single U g a, h1 a g, by rw [iwasawaAugmentation_algebraMap_mul_of]; exact h2 a g⟩
    | add x y hx hy =>
      obtain ⟨a, rfl, ha, ha'⟩ := hx
      obtain ⟨b, rfl, hb, hb'⟩ := hy
      refine ⟨a + b, map_add _ _ _, ?_, ?_⟩
      · rw [map_add]; exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)
      · rw [map_add, map_add, map_add, add_sub_add_comm]
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha' hb')
  obtain ⟨y, hy, e1, e2⟩ := key (ArtinSoluble.Iwasawa.proj U x)
  have hd : ArtinSoluble.Iwasawa.proj U (x - y) = 0 := by rw [map_sub, hy, sub_self]
  have e3 := hU _ hd
  rw [map_sub] at e3
  have e4 : iwasawaAugmentation₂ x = iwasawaAugmentation₂ y := sub_eq_zero.1 (by rw [← map_sub]; exact iwasawaAugmentation_eq_zero_of_proj_eq_zero _ hd)
  refine ⟨?_, ?_⟩
  · rw [show F x = (F x - F y) + F y by ring]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (le_trans e3 hq) e1)
  · rw [e4, show F x - κ (iwasawaAugmentation₂ y) = (F x - F y) + (F y - κ (iwasawaAugmentation₂ y)) by ring]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (le_trans e3 hqρ) e2)

end gen

set_option maxHeartbeats 400000 in
theorem mu_sub_lt (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {F : WeightIwasawaAlgebra D c →+* Ql B.p} (hF : IsIwasawaCharacterExtension χ F) (g : WeightGroup D) :
    ‖(χ.μ g : Ql B.p) - 1‖ < 1 := by
  obtain ⟨U, hU⟩ := hF.2.2 1
  obtain ⟨n, hn⟩ := ArtinSoluble.IsFiniteZpModule.pow_mem (p := B.p) U g
  have h1 : ‖(χ.μ g : Ql B.p) ^ B.p ^ n - 1‖ < 1 := by
    have h := hU _ (of_sub_one (O := c.O) U _ hn)
    have e : F (ArtinSoluble.Iwasawa.of c.O (g ^ B.p ^ n)) = (χ.μ g : Ql B.p) ^ B.p ^ n :=
      (hF.2.1 _).trans (by rw [map_pow, Units.val_pow_eq_pow_val])
    have e' : F (ArtinSoluble.Iwasawa.of c.O (g ^ B.p ^ n) - 1) = F (ArtinSoluble.Iwasawa.of c.O (g ^ B.p ^ n)) - 1 :=
      (map_sub F _ _).trans (congrArg _ (map_one F))
    rw [e', e, pow_one] at h
    exact lt_of_le_of_lt h inv_prime_lt_one₇
  have hz1 : (χ.μ g : Ql B.p) - 1 ∈ ball B := sub_mem (le_of_eq (mu_norm χ hμ g)) (one_mem _)
  generalize (χ.μ g : Ql B.p) = z at h1 hz1 ⊢
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq B.fp.out (⟨z - 1, hz1⟩ : ball B) 1 n
  have e := congrArg (fun x : ball B => (x : Ql B.p)) hr
  simp only [Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_one, SubringClass.coe_natCast,
    one_pow, sub_add_cancel, mul_one, one_mul] at e
  obtain ⟨r', hr', e'⟩ : ∃ r' : Ql B.p, ‖r'‖ ≤ 1 ∧ (z - 1) ^ B.p ^ n = (z ^ B.p ^ n - 1) + -((B.p : Ql B.p) * r') := by
    refine ⟨((z - 1) * (r : Ql B.p)), ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ hz1 (norm_nonneg _) r.2
    · linear_combination -e
  by_contra hc
  have h2 : ‖(z - 1) ^ B.p ^ n‖ = 1 := by
    rw [norm_pow, le_antisymm hz1 (not_lt.1 hc), one_pow]
  have h3 : ‖(z - 1) ^ B.p ^ n‖ < 1 := by
    rw [e']
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hr') norm_p_lt
  linarith

theorem exists_rho (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {F : WeightIwasawaAlgebra D c →+* Ql B.p} (hF : IsIwasawaCharacterExtension χ F) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ((B.p : ℝ)⁻¹) ≤ ρ ∧ ∀ g, ‖(χ.μ g : Ql B.p) - 1‖ ≤ ρ := by
  let f := (finite_range χ.μ hμ).toFinset.image fun x => ‖x - 1‖
  let s := insert ((B.p : ℝ)⁻¹) f
  refine ⟨s.max' (Finset.insert_nonempty _ _), le_trans (pinv_nonneg (B := B)) (Finset.le_max' _ _ (Finset.mem_insert_self _ _)), ?_,
    Finset.le_max' _ _ (Finset.mem_insert_self _ _), fun g => Finset.le_max' _ _ (by simp [s, f])⟩
  rw [Finset.max'_lt_iff]
  intro x hx
  simp only [s, f, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_range] at hx
  rcases hx with rfl | ⟨_, ⟨g, rfl⟩, rfl⟩
  · exact inv_prime_lt_one₇
  · exact mu_sub_lt χ hμ hF g

theorem resS_algebraMap_eq_iwasawaAugmentation (x : WeightIwasawaAlgebra D c) : levelAlgebraAugmentation D c 0 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) x) = iwasawaAugmentation₂ x := residueMap_algebraMap₂ x

set_option maxHeartbeats 400000 in
theorem mem_characterValueRing_and_norm_sub_aug_le (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {F : WeightIwasawaAlgebra D c →+* Ql B.p} (hF : IsIwasawaCharacterExtension χ F) (x : WeightIwasawaAlgebra D c) :
    F x ∈ CharacterValueRing c χ ∧ ∀ ρ : ℝ, ((B.p : ℝ)⁻¹) ≤ ρ → (∀ g, ‖(χ.μ g : Ql B.p) - 1‖ ≤ ρ) →
      ‖F x - ((iwasawaAugmentation₂ x : c.O) : Ql B.p)‖ ≤ ρ := by
  obtain ⟨U, hU⟩ := hF.2.2 1
  have ev : ∀ (a : c.O) (g : WeightGroup D), F (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g) = (a : Ql B.p) * χ.μ g :=
    fun a g => (map_mul F _ _).trans (congrArg₂ (· * ·) (hF.1 a) (hF.2.1 g))
  have ha : ∀ a : c.O, ‖(a : Ql B.p)‖ ≤ 1 := fun a => ((Oof_mem c).1 a.2).2
  have h1 : ∀ (a : c.O) (g : WeightGroup D), ‖F (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g)‖ ≤ 1 := fun a g => by
    rw [ev, norm_mul, mu_norm χ hμ g, mul_one]; exact ha a
  refine ⟨⟨extension_mem_characterValueField χ hμ hF x, ?_⟩, fun ρ h0 h => ?_⟩
  · exact (gen_le F (Oof B c.Ep).subtype U _ 1 hU (by rw [pow_one]; exact inv_prime_lt_one₇.le)
      (by rw [pow_one]; exact inv_prime_lt_one₇.le) h1 (fun a g => by
        refine le_trans (norm_sub_le_max_of_ultrametric₄ _ _) (max_le (h1 a g) (ha a))) x).1
  · exact (gen_le F (Oof B c.Ep).subtype U _ ρ hU (by rw [pow_one]; exact inv_prime_lt_one₇.le)
      (by rw [pow_one]; exact h0) h1 (fun a g => by
        show ‖F _ - (a : Ql B.p)‖ ≤ ρ
        rw [ev, ← mul_sub_one, norm_mul]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (ha a)) (h g)) x).2

theorem Dn_zero (d : DiamondGroupModPow D 0) : d = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  haveI : Subsingleton (ZMod (B.p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

theorem algebraMap_levelZero_surjective₂ (x : LevelWeightDiamondAlgebra D c 0) : ∃ a : WeightIwasawaAlgebra D c, algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) a = x := by
  induction x using levelRing_induction_on with
  | single d a =>
    refine ⟨a, ?_⟩
    rw [Dn_zero d, show LevelWeightDiamondAlgebra.of D c (1 : DiamondGroupModPow D 0) = 1 from map_one _, mul_one]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

def aI (D : Datum B) (c : Coef B) (n : ℕ) : Ideal (LevelWeightDiamondAlgebra D c 0) :=
  Ideal.span {(B.p : LevelWeightDiamondAlgebra D c 0) ^ n} ⊔ RingHom.ker (levelAlgebraAugmentation D c 0) ^ n

theorem f0_bounds (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf : EvS χ 0 f0) :
    (∀ x, f0 x ∈ CharacterValueRing c χ) ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, ∀ x ∈ aI D c n, ‖f0 x‖ ≤ ρ ^ n := by
  have hK : ∀ x, f0 x ∈ CharacterValueRing c χ := by
    intro x
    obtain ⟨a, rfl⟩ := algebraMap_levelZero_surjective₂ x
    exact (mem_characterValueRing_and_norm_sub_aug_le χ hμ hf.1 a).1
  refine ⟨hK, ?_⟩
  obtain ⟨ρ, h0, h1, hp, hg⟩ := exists_rho χ hμ hf.1
  refine ⟨ρ, h0, h1, fun n => ?_⟩
  let J : ∀ ε : ℝ, 0 ≤ ε → Ideal (LevelWeightDiamondAlgebra D c 0) := fun ε hε =>
    { carrier := {x | ‖f0 x‖ ≤ ε}
      zero_mem' := by simp [hε]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hy)
      smul_mem' := fun x y hy => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at hy ⊢
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hK x).2) hy }
  have hk : ∀ m : ℕ, RingHom.ker (levelAlgebraAugmentation D c 0) ^ m ≤ J (ρ ^ m) (pow_nonneg h0 m) := by
    intro m
    induction m with
    | zero =>
      intro x _
      show ‖f0 x‖ ≤ ρ ^ 0
      rw [pow_zero]; exact (hK x).2
    | succ m ih =>
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      show ‖f0 (x * y)‖ ≤ ρ ^ (m + 1)
      rw [map_mul, norm_mul, pow_succ]
      refine mul_le_mul (ih hx) ?_ (norm_nonneg _) (pow_nonneg h0 m)
      obtain ⟨a, rfl⟩ := algebraMap_levelZero_surjective₂ y
      have := (mem_characterValueRing_and_norm_sub_aug_le χ hμ hf.1 a).2 ρ hp hg
      rwa [← resS_algebraMap_eq_iwasawaAugmentation, RingHom.mem_ker.1 hy, ZeroMemClass.coe_zero, sub_zero] at this
  show aI D c n ≤ J (ρ ^ n) (pow_nonneg h0 n)
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (hk n)
  show ‖f0 ((B.p : LevelWeightDiamondAlgebra D c 0) ^ n)‖ ≤ ρ ^ n
  rw [map_pow, map_natCast, norm_pow, p_inv]
  exact pow_le_pow_left₀ pinv_nonneg hp n

end ArtinGaloisProofs.h0lvl0n
