import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_T
open ArtinGalois.Fam
open ArtinSoluble.Iwasawa (proj of)

section iw
variable {O : Type} [CommRing O] {G H I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  [CommGroup I] [TopologicalSpace I]

theorem iwasawaAlgebraMap_of₄ (φ : G →* H) (hφ : Continuous φ) (g : G) : iwasawaAlgebraMap (RingHom.id O) φ hφ (of O g) = of O (φ g) := by
  simp [iwasawaAlgebraMap]
  rfl

theorem iwasawaAlgebraMap_alg (φ : G →* H) (hφ : Continuous φ) (a : O) :
    iwasawaAlgebraMap (RingHom.id O) φ hφ (algebraMap O _ a) = algebraMap O _ a := by
  simp [iwasawaAlgebraMap]

theorem iwasawaAlgebraMap_comp (φ : G →* H) (hφ : Continuous φ) (ψ : H →* I) (hψ : Continuous ψ) (χ : G →* I) (hχ : Continuous χ)
    (h : ∀ g, ψ (φ g) = χ g) (x : ArtinSoluble.Iwasawa O G) :
    iwasawaAlgebraMap (RingHom.id O) ψ hψ (iwasawaAlgebraMap (RingHom.id O) φ hφ x) = iwasawaAlgebraMap (RingHom.id O) χ hχ x := by
  have e : (⟨ψ, hψ⟩ : H →ₜ* I).comp ⟨φ, hφ⟩ = ⟨χ, hχ⟩ := ContinuousMonoidHom.ext h
  simp only [iwasawaAlgebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ArtinSoluble.Iwasawa.mapCoeff_id,
    ArtinSoluble.Iwasawa.push_push, e]

theorem proj_iwasawaAlgebraMap₂ (φ : G →* H) (hφ : Continuous φ) (V : OpenSubgroup H) : ∃ U : OpenSubgroup G, ∀ x,
    (proj U x = 0 → proj V (iwasawaAlgebraMap (RingHom.id O) φ hφ x) = 0) ∧
      ∀ (p k : ℕ), proj U x ∈ Ideal.span {((p : ArtinSoluble.Iwasawa.Level O U)) ^ k} →
        proj V (iwasawaAlgebraMap (RingHom.id O) φ hφ x) ∈ Ideal.span {((p : ArtinSoluble.Iwasawa.Level O V)) ^ k} := by
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.exists_level (⟨φ, hφ⟩ : G →ₜ* H) V
  have e : ∀ x, proj V (iwasawaAlgebraMap (RingHom.id O) φ hφ x) = ArtinSoluble.Iwasawa.levelMap O ⟨φ, hφ⟩ U V hU (proj U x) := fun x => by
    simp only [iwasawaAlgebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ArtinSoluble.Iwasawa.mapCoeff_id]
    exact ArtinSoluble.Iwasawa.proj_push _ U V hU x
  refine ⟨U, fun x => ⟨fun h => by rw [e, h, map_zero], fun p k h => ?_⟩⟩
  rw [e, Ideal.mem_span_singleton]
  have := map_dvd (ArtinSoluble.Iwasawa.levelMap O ⟨φ, hφ⟩ U V hU) (Ideal.mem_span_singleton.1 h)
  rwa [map_pow, map_natCast] at this

end iw

variable {B : Base} {D D' : Datum B} (c : Coef B) [CanP] (L : DatumLiesOver D D')

def nuW : WeightGroup D' →* WeightGroup D := (MonoidHom.fst _ _).comp (L.ν.comp (MonoidHom.inl _ _))

theorem continuous_weightGroupMap : Continuous (nuW L) := continuous_fst.comp (L.cont.comp (Continuous.prodMk_left 1))

theorem nu_inl (g : WeightGroup D') : L.ν (g, 1) = (nuW L g, 1) := Prod.ext rfl (nu_snd L g)

def dnMap (n : ℕ) : DiamondGroupModPow D' n →* DiamondGroupModPow D n :=
  MonoidHom.mk' (fun z => Multiplicative.ofAdd fun i => ∑ i' with L.ρ i' = i, Multiplicative.toAdd z i') fun a b => by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    simp [Finset.sum_add_distrib]

def weightAlgebraMap : WeightIwasawaAlgebra D' c →+* WeightIwasawaAlgebra D c := iwasawaAlgebraMap (RingHom.id _) (nuW L) (continuous_weightGroupMap L)

def levelGroupRingMap (n : ℕ) : MonoidAlgebra (WeightIwasawaAlgebra D' c) (DiamondGroupModPow D' n) →+* MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) :=
  MonoidAlgebra.liftNCRingHom ((algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))).comp (weightAlgebraMap c L))
    ((MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)).comp (dnMap L n)) fun _ _ => Commute.all _ _

theorem levelGroupRingMap_single (n : ℕ) (d : DiamondGroupModPow D' n) (a : WeightIwasawaAlgebra D' c) :
    levelGroupRingMap c L n (MonoidAlgebra.single d a) = MonoidAlgebra.single (dnMap L n d) (weightAlgebraMap c L a) := by
  refine (MonoidAlgebra.liftNC_single _ _ _ _).trans ?_
  simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.single_mul_single]

def sig (n : ℕ) : LevelWeightDiamondAlgebra D' c n →+* LevelWeightDiamondAlgebra D c n := levelGroupRingMap c L n

theorem sig_alg (n : ℕ) (a : WeightIwasawaAlgebra D' c) :
    sig c L n (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n) a) = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (weightAlgebraMap c L a) := by
  have := levelGroupRingMap_single c L n 1 a
  rw [map_one] at this
  exact this

theorem sig_of (n : ℕ) (d : DiamondGroupModPow D' n) : sig c L n (LevelWeightDiamondAlgebra.of D' c d) = LevelWeightDiamondAlgebra.of D c (dnMap L n d) := by
  have := levelGroupRingMap_single c L n d 1
  rw [map_one] at this
  exact this

variable (D) in
theorem levelLift_add {n : ℕ} (s t : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) :
    liftLevelToIwasawa D c (n := n) (s + t : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
      liftLevelToIwasawa D c (n := n) s + liftLevelToIwasawa D c (n := n) t := by
  simp only [liftLevelToIwasawa, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

variable (D) in
theorem levelLift_single {n : ℕ} (d : DiamondGroupModPow D n) (a : WeightIwasawaAlgebra D c) :
    liftLevelToIwasawa D c (n := n) (MonoidAlgebra.single d a : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) = inW D c a * of c.O (1, diamondRepresentativeLift d) := by
  unfold liftLevelToIwasawa
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hb]
  · simp

theorem iwasawaAlgebraMap_comm_square {O : Type} [CommRing O] {G H H' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H]
    [TopologicalSpace H] [CommGroup H'] [TopologicalSpace H'] [CommGroup I] [TopologicalSpace I]
    (φ : G →* H) (hφ : Continuous φ) (ψ : H →* I) (hψ : Continuous ψ) (φ' : G →* H') (hφ' : Continuous φ')
    (ψ' : H' →* I) (hψ' : Continuous ψ') (h : ∀ g, ψ (φ g) = ψ' (φ' g)) (x : ArtinSoluble.Iwasawa O G) :
    iwasawaAlgebraMap (RingHom.id O) ψ hψ (iwasawaAlgebraMap (RingHom.id O) φ hφ x) =
      iwasawaAlgebraMap (RingHom.id O) ψ' hψ' (iwasawaAlgebraMap (RingHom.id O) φ' hφ' x) :=
  (iwasawaAlgebraMap_comp φ hφ ψ hψ (ψ.comp φ) (hψ.comp hφ) (fun _ => rfl) x).trans
    (iwasawaAlgebraMap_comp φ' hφ' ψ' hψ' (ψ.comp φ) (hψ.comp hφ) (fun g => (h g).symm) x).symm

theorem weightInclusion_weightAlgebraMap (a : WeightIwasawaAlgebra D' c) : inW D c (weightAlgebraMap c L a) = L.sm c (inW D' c a) := by
  unfold inW weightAlgebraMap DatumLiesOver.sm
  exact iwasawaAlgebraMap_comm_square _ _ _ _ _ _ _ _ (fun g => (nu_inl L g).symm) a

variable (D) in
def levelLiftAddHom (n : ℕ) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+ WeightDiamondIwasawaAlgebra D c :=
  AddMonoidHom.mk' (fun s => liftLevelToIwasawa D c (n := n) s) (levelLift_add D c)

variable (D) in
theorem levelLiftAddHom_single {n : ℕ} (d : DiamondGroupModPow D n) (a : WeightIwasawaAlgebra D c) :
    levelLiftAddHom D c n (MonoidAlgebra.single d a) = inW D c a * of c.O (1, diamondRepresentativeLift d) := levelLift_single D c d a

variable (D) in
theorem small (U : OpenSubgroup (WeightGroup D × Dg D)) : ∃ M, ∀ n, M ≤ n → ∀ x y : Fin D.r → ℤ_[B.p],
    (∀ i, PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (y i)) →
      proj U (of c.O ((1 : WeightGroup D), Multiplicative.ofAdd x)) = proj U (of c.O ((1 : WeightGroup D), Multiplicative.ofAdd y)) := by
  let S : Set (Fin D.r → ℤ_[B.p]) := {x | ((1 : WeightGroup D), Multiplicative.ofAdd x) ∈ U}
  have hS : IsOpen S := U.isOpen'.preimage (continuous_const.prodMk continuous_ofAdd)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS 0 (one_mem U)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt) : ((B.p : ℝ)⁻¹) < 1)
  refine ⟨M, fun n hn x y h => ?_⟩
  have hd : y - x ∈ S := hball <| by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro i
    have h1 : y i - x i ∈ RingHom.ker (PadicInt.toZModPow (p := B.p) n) := by
      rw [RingHom.mem_ker, map_sub, h i, sub_self]
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h1
    refine h1.trans_lt (lt_of_le_of_lt ?_ hM)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_le)) hn
  rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.proj_of]
  refine congrArg (fun q => MonoidAlgebra.single q (1 : c.O)) (QuotientGroup.eq.2 ?_)
  have : (((1 : WeightGroup D), Multiplicative.ofAdd x) : WeightGroup D × Dg D)⁻¹ * ((1 : WeightGroup D), Multiplicative.ofAdd y) =
      ((1 : WeightGroup D), Multiplicative.ofAdd (y - x)) := by
    refine Prod.ext (by simp) ?_
    show (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y = _
    rw [ofAdd_sub, div_eq_mul_inv, mul_comm]
  rw [this]
  exact hd

theorem weightRingMap_of (g : WeightGroup D' × Dg D') : L.sm c (of c.O g) = of c.O (L.ν g) := iwasawaAlgebraMap_of₄ _ _ g

theorem proj_hom {G G' : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
    (f : ArtinSoluble.Iwasawa c.O G' →+* ArtinSoluble.Iwasawa c.O G) (U : OpenSubgroup G) :
    proj U (f 0) = 0 ∧ (∀ a b, proj U (f (a + b)) = proj U (f a) + proj U (f b)) ∧
      ∀ a b, proj U (f (a * b)) = proj U (f a) * proj U (f b) :=
  ⟨by rw [map_zero, map_zero], fun a b => by rw [map_add, map_add], fun a b => by rw [map_mul, map_mul]⟩

theorem key_single (n : ℕ) (U : OpenSubgroup (WeightGroup D × Dg D))
    (hM : ∀ x y : Fin D.r → ℤ_[B.p], (∀ i, PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (y i)) →
      proj U (of c.O ((1 : WeightGroup D), Multiplicative.ofAdd x)) = proj U (of c.O ((1 : WeightGroup D), Multiplicative.ofAdd y)))
    (d : DiamondGroupModPow D' n) (a : WeightIwasawaAlgebra D' c) :
    proj U (inW D c (weightAlgebraMap c L a) * of c.O (1, diamondRepresentativeLift (dnMap L n d))) = proj U (L.sm c (inW D' c a * of c.O (1, diamondRepresentativeLift d))) := by
  refine (map_mul (proj U) _ _).trans (Eq.trans ?_ ((proj_hom c (L.sm c) U).2.2 _ _).symm)
  refine congrArg₂ (· * ·) (congrArg _ (weightInclusion_weightAlgebraMap c L a)) (Eq.trans ?_ (congrArg _ (weightRingMap_of c L _).symm))
  refine Eq.trans ?_ (congrArg (fun g => proj U (of c.O g)) (L.νD _).symm)
  refine hM _ _ fun i => ?_
  simp [dnMap, diamondRepresentativeLift, map_sum]

theorem key' (n : ℕ) (U : OpenSubgroup (WeightGroup D × Dg D))
    (hM : ∀ x y : Fin D.r → ℤ_[B.p], (∀ i, PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (y i)) →
      proj U (of c.O ((1 : WeightGroup D), Multiplicative.ofAdd x)) = proj U (of c.O ((1 : WeightGroup D), Multiplicative.ofAdd y)))
    (s : MonoidAlgebra (WeightIwasawaAlgebra D' c) (DiamondGroupModPow D' n)) :
    proj U (levelLiftAddHom D c n (levelGroupRingMap c L n s)) = proj U (L.sm c (levelLiftAddHom D' c n s)) := by
  induction s using MonoidAlgebra.induction_linear with
  | zero =>
    refine Eq.trans ?_ (Eq.trans (proj_hom c (L.sm c) U).1.symm (congrArg (fun z => proj U (L.sm c z)) (levelLiftAddHom D' c n).map_zero.symm))
    refine (congrArg (fun z => proj U (levelLiftAddHom D c n z)) (levelGroupRingMap c L n).map_zero).trans ?_
    exact (congrArg (proj U) (levelLiftAddHom D c n).map_zero).trans (map_zero _)
  | add a b ha hb =>
    refine Eq.trans ?_ (congrArg (fun z => proj U (L.sm c z)) ((levelLiftAddHom D' c n).map_add a b).symm)
    refine Eq.trans ?_ ((proj_hom c (L.sm c) U).2.1 _ _).symm
    refine (congrArg (fun z => proj U (levelLiftAddHom D c n z)) ((levelGroupRingMap c L n).map_add a b)).trans ?_
    refine (congrArg (proj U) ((levelLiftAddHom D c n).map_add _ _)).trans ((map_add _ _ _).trans ?_)
    exact congrArg₂ (· + ·) ha hb
  | single d a =>
    refine Eq.trans ?_ (congrArg (fun z => proj U (L.sm c z)) (levelLiftAddHom_single D' c d a).symm)
    refine (congrArg (fun z => proj U (levelLiftAddHom D c n z)) (levelGroupRingMap_single c L n d a)).trans ?_
    exact (congrArg (proj U) (levelLiftAddHom_single D c _ _)).trans (key_single c L n U hM d a)

attribute [local irreducible] liftLevelToIwasawa inW weightAlgebraMap DatumLiesOver.sm iwasawaAlgebraMap levelGroupRingMap in
theorem sig_lim_n (n : ℕ) (U : OpenSubgroup (WeightGroup D × Dg D)) (I : Ideal (ArtinSoluble.Iwasawa.Level c.O U))
    (x : WeightDiamondIwasawaAlgebra D' c) (s : LevelWeightDiamondAlgebra D' c n)
    (e : proj U (liftLevelToIwasawa D c (n := n) (levelGroupRingMap c L n s)) = proj U (L.sm c (liftLevelToIwasawa D' c s)))
    (h : proj U (L.sm c (liftLevelToIwasawa D' c s - x)) ∈ I) :
    proj U (liftLevelToIwasawa D c (sig c L n s) - L.sm c x) ∈ I := by
  rw [(L.sm c).map_sub, map_sub] at h
  rw [map_sub]
  rw [← e] at h
  exact h

theorem sig_lim (s' : bS D' c) (x' : WeightDiamondIwasawaAlgebra D' c) (h : IsLimS D' c s' x') :
    IsLimS D c (show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => sig c L n (s' n)) (L.sm c x') := by
  intro U k
  obtain ⟨V, hV⟩ := proj_iwasawaAlgebraMap₂ (O := c.O) L.ν L.cont U
  obtain ⟨M, hM⟩ := small D c U
  refine ((h V k).and (Filter.hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop M))).mono
    fun n hn => ?_
  exact sig_lim_n c L n U _ x' (s' n) (key' c L n U (hM n hn.2) (s' n)) ((hV _).2 B.p k hn.1)

end ArtinGaloisProofs.F8R_T
