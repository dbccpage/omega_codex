import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.IwasawaMapLimit
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} (c : Coef B) [CanP]

def iwasawaMapToLevel (D : Datum B) (n : ℕ) : WeightDiamondIwasawaAlgebra D c →+* Sbr D c n := iwasawaAlgebraMap (integersToCompletedUnramified c) (QuotientGroup.mk' _) QuotientGroup.continuous_mk

theorem iwasawaMapToLevel_of (n : ℕ) (g : WeightGroup D × Dg D) : iwasawaMapToLevel c D n (ArtinSoluble.Iwasawa.of c.O g) = ArtinSoluble.Iwasawa.of c.Br (QuotientGroup.mk g) := by
  simp [iwasawaMapToLevel, iwasawaAlgebraMap]
  rfl

theorem iwasawaMapToLevel_algebraMap (n : ℕ) (o : c.O) : iwasawaMapToLevel c D n (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o) = algebraMap c.Br (Sbr D c n) (integersToCompletedUnramified c o) := by
  simp [iwasawaMapToLevel, iwasawaAlgebraMap]

theorem mk_diamondLift_mul (n : ℕ) (d d' : DiamondGroupModPow D n) : (QuotientGroup.mk ((1 : WeightGroup D), diamondRepresentativeLift (d * d')) : WeightDiamondModPow D n) =
    QuotientGroup.mk ((1 : WeightGroup D), diamondRepresentativeLift d) * QuotientGroup.mk ((1 : WeightGroup D), diamondRepresentativeLift d') := by
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
  have h : ∀ i, ∃ y : ℤ_[B.p],
      -((Multiplicative.toAdd (d * d') i).val : ℤ_[B.p]) + (((Multiplicative.toAdd d i).val : ℤ_[B.p]) + (Multiplicative.toAdd d' i).val) =
        (B.p : ℤ_[B.p]) ^ n * y := by
    intro i
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp [ZMod.natCast_zmod_val]
  choose y hy using h
  refine ⟨(1, Multiplicative.ofAdd y), Prod.ext (by simp) ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  simp only [diamondRepresentativeLift, powMonoidHom_apply, Prod.pow_snd, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  exact (hy i).symm

theorem toBr_eq_iwasawaMapToLevel_liftS (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : toBreveLevelRing D c n s = iwasawaMapToLevel c D n (liftLevelToIwasawa D c s) := rfl

def ofD (n : ℕ) : DiamondGroupModPow D n →* Sbr D c n :=
  { toFun := fun d => ArtinSoluble.Iwasawa.of c.Br (QuotientGroup.mk ((1 : WeightGroup D), diamondRepresentativeLift d) : WeightDiamondModPow D n)
    map_one' := by
      have h : (QuotientGroup.mk ((1 : WeightGroup D), diamondRepresentativeLift (1 : DiamondGroupModPow D n)) : WeightDiamondModPow D n) = 1 := by
        have := mk_diamondLift_mul (D := D) n 1 1
        rw [one_mul] at this
        exact left_eq_mul.1 this
      exact (congrArg (fun g => ArtinSoluble.Iwasawa.of c.Br g) h).trans (ArtinSoluble.Iwasawa.of c.Br).map_one
    map_mul' := fun d d' => (congrArg (fun g => ArtinSoluble.Iwasawa.of c.Br g) (mk_diamondLift_mul n d d')).trans ((ArtinSoluble.Iwasawa.of c.Br).map_mul _ _) }

def brH (n : ℕ) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* Sbr D c n :=
  MonoidAlgebra.liftNCRingHom ((iwasawaMapToLevel c D n).comp (inW D c)) (ofD c n) fun _ _ => Commute.all _ _

theorem liftNCRingHom_single₂ {k R M : Type} [Semiring k] [CommRing R] [Monoid M] (f : k →+* R) (g : M →* R) (h) (d : M) (a : k) :
    MonoidAlgebra.liftNCRingHom f g h (MonoidAlgebra.single d a) = f a * g d :=
  MonoidAlgebra.liftNC_single _ _ d a

attribute [local irreducible] iwasawaMapToLevel liftLevelToIwasawa inW in
theorem toCompletedUnramified_eq_hom (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : toBreveLevelRing D c n s = brH c n s := by
  refine (toBr_eq_iwasawaMapToLevel_liftS c n s).trans ?_
  show iwasawaMapToLevel c D n (ArtinGaloisProofs.F8R_T.levelLiftAddHom D c n s) = brH c n s
  induction s using MonoidAlgebra.induction_linear with
  | zero => exact (congrArg (iwasawaMapToLevel c D n) (ArtinGaloisProofs.F8R_T.levelLiftAddHom D c n).map_zero).trans ((map_zero _).trans (map_zero (brH c n)).symm)
  | add a b ha hb =>
    exact (congrArg (iwasawaMapToLevel c D n) ((ArtinGaloisProofs.F8R_T.levelLiftAddHom D c n).map_add a b)).trans
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add (brH c n) a b).symm))
  | single d a =>
    refine (congrArg (iwasawaMapToLevel c D n) (ArtinGaloisProofs.F8R_T.levelLiftAddHom_single D c d a)).trans ?_
    refine ((iwasawaMapToLevel c D n).map_mul _ _).trans ((congrArg (iwasawaMapToLevel c D n (inW D c a) * ·) (iwasawaMapToLevel_of c n _)).trans ?_)
    exact (liftNCRingHom_single₂ ((iwasawaMapToLevel c D n).comp (inW D c)) (ofD c n) (fun _ _ => Commute.all _ _) d a).symm

theorem matrix_map_toBr_mul {ι κ μ : Type} [Fintype κ] (n : ℕ) (M : Matrix ι κ (LevelWeightDiamondAlgebra D c n)) (N : Matrix κ μ (LevelWeightDiamondAlgebra D c n)) :
    (M * N).map (toBreveLevelRing D c n) = M.map (toBreveLevelRing D c n) * N.map (toBreveLevelRing D c n) := by
  have e : toBreveLevelRing D c n = (brH c n : LevelWeightDiamondAlgebra D c n → Sbr D c n) := funext (toCompletedUnramified_eq_hom c n)
  rw [e]
  exact Matrix.map_mul (f := brH c n)

theorem ker_open (c : Coef B) (hS : WeightRingProperties) (n : ℕ) :
    IsOpen ((powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range : Set (WeightGroup D × Dg D)) := by
  obtain ⟨⟨m, ⟨e⟩⟩, -⟩ := hS B D c
  have hb : IsOpen {z : ℤ_[B.p] | (B.p : ℤ_[B.p]) ^ n ∣ z} := by
    have : {z : ℤ_[B.p] | (B.p : ℤ_[B.p]) ^ n ∣ z} = {z | ‖z‖ < (B.p : ℝ) ^ (1 - (n : ℤ))} := by
      ext z
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
        PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
      rw [show -(n : ℤ) + 1 = 1 - n by ring]
    rw [this]
    exact isOpen_lt continuous_norm continuous_const
  have hm : ∀ k : ℕ, IsOpen {z : Fin k → ℤ_[B.p] | ∀ a, (B.p : ℤ_[B.p]) ^ n ∣ z a} := fun k => by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun a => hb.preimage (continuous_apply (A := fun _ : Fin k => ℤ_[B.p]) a)
  have hset : ((powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range : Set (WeightGroup D × Dg D)) =
      (fun g => Multiplicative.toAdd (e g.1)) ⁻¹' {z | ∀ a, (B.p : ℤ_[B.p]) ^ n ∣ z a} ∩
        (fun g => Multiplicative.toAdd g.2) ⁻¹' {z | ∀ a, (B.p : ℤ_[B.p]) ^ n ∣ z a} := by
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      constructor <;> intro a <;> simp [toAdd_pow, map_pow]
    · rintro ⟨h1, h2⟩
      choose y1 hy1 using h1
      choose y2 hy2 using h2
      refine ⟨(e.symm (Multiplicative.ofAdd y1), Multiplicative.ofAdd y2), Prod.ext ?_ ?_⟩
      · apply e.injective
        apply Multiplicative.toAdd.injective
        funext a
        simp [toAdd_pow, map_pow, hy1]
      · apply Multiplicative.toAdd.injective
        funext a
        simp [toAdd_pow, hy2]
  rw [hset]
  exact ((hm m).preimage (continuous_toAdd.comp (e.continuous.comp continuous_fst))).inter
    ((hm D.r).preimage (continuous_toAdd.comp continuous_snd))

theorem iwasawaAlgebraMap_eq_zero_of_proj_eq_zero {O O' : Type} [CommRing O] [CommRing O'] {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (f : O →+* O') (φ : G →* H) (hφ : Continuous φ) (U : OpenSubgroup G) (hU : ∀ g ∈ U, φ g = 1) (x : ArtinSoluble.Iwasawa O G)
    (hx : ArtinSoluble.Iwasawa.proj U x = 0) : iwasawaAlgebraMap f φ hφ x = 0 := by
  refine ArtinSoluble.Iwasawa.ext fun V => ?_
  let φ' : G →ₜ* H := { toMonoidHom := φ, continuous_toFun := hφ }
  have h : ∀ g ∈ U, φ' g ∈ V := fun g hg => by
    show φ g ∈ V
    rw [hU g hg]; exact one_mem _
  show ArtinSoluble.Iwasawa.proj V (ArtinSoluble.Iwasawa.push O' φ' (ArtinSoluble.Iwasawa.mapCoeff G f x)) = _
  rw [ArtinSoluble.Iwasawa.proj_push φ' U V h, ArtinSoluble.Iwasawa.proj_mapCoeff, hx]
  simp

theorem hom_ext {O C : Type} [CommRing O] [NormedField C] {G : Type} [CommGroup G] [TopologicalSpace G]
    (h g : ArtinSoluble.Iwasawa O G →+* C) (ha : ∀ o, h (algebraMap O _ o) = g (algebraMap O _ o))
    (ho : ∀ a, h (ArtinSoluble.Iwasawa.of O a) = g (ArtinSoluble.Iwasawa.of O a))
    (hc : ∀ ε > 0, ∃ U : OpenSubgroup G, ∀ z, ArtinSoluble.Iwasawa.proj U z = 0 → ‖h z - g z‖ ≤ ε) (x : ArtinSoluble.Iwasawa O G) :
    h x = g x := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨U, hU⟩ := hc ε hε
  have key : ∀ z : ArtinSoluble.Iwasawa.Level O U, ∃ y, ArtinSoluble.Iwasawa.proj U y = z ∧ h y = g y := by
    intro z
    induction z using ArtinSoluble.Iwasawa.Level.induction with
    | single a o =>
      refine ⟨algebraMap O _ o * ArtinSoluble.Iwasawa.of O a, ?_, ?_⟩
      · rw [map_mul, AlgHom.commutes, ArtinSoluble.Iwasawa.proj_of]; simp
      · rw [map_mul, map_mul, ha, ho]
    | add a b ha hb =>
      obtain ⟨y, hy, hye⟩ := ha
      obtain ⟨z, hz, hze⟩ := hb
      exact ⟨y + z, by rw [map_add, hy, hz], by rw [map_add, map_add, hye, hze]⟩
  obtain ⟨y, hy, hye⟩ := key (ArtinSoluble.Iwasawa.proj U x)
  have h1 := hU (x - y) (by rw [map_sub, hy, sub_self])
  rw [map_sub, map_sub, hye, sub_sub_sub_cancel_right] at h1
  linarith

attribute [local irreducible] iwasawaMapToLevel liftLevelToIwasawa inW iwasawaAlgebraMap

theorem exists_level_iwasawaMapToLevel_eq_zero_and_norm_le (hS : WeightRingProperties) (n : ℕ) {χ : Arith D} {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : OpenSubgroup (WeightGroup D × Dg D), ∀ z : WeightDiamondIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U z = 0 → iwasawaMapToLevel c D n z = 0 ∧ ‖g z‖ ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (B.p : ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))
  obtain ⟨U1, hU1⟩ := hg.2.2 k
  let U0 : OpenSubgroup (WeightGroup D × Dg D) := ⟨(powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range, ker_open c hS n⟩
  refine ⟨U0 ⊓ U1, fun z hz => ⟨?_, ?_⟩⟩
  · unfold iwasawaMapToLevel
    exact iwasawaAlgebraMap_eq_zero_of_proj_eq_zero _ _ _ (U0 ⊓ U1) (fun a ha => (QuotientGroup.eq_one_iff a).2 ha.1) z hz
  · refine (hU1 _ ?_).trans ((le_of_eq (by simp [zpow_neg, inv_pow])).trans hk.le)
    exact (ArtinSoluble.Iwasawa.transition_proj (inf_le_right : U0 ⊓ U1 ≤ U1) z).symm.trans
      ((congrArg (ArtinSoluble.Iwasawa.transition c.O (inf_le_right : U0 ⊓ U1 ≤ U1)) hz).trans (map_zero _))

theorem ev_gen {O O2 C : Type} [CommRing O] [CommRing O2] [NormedField C] {G : Type} [CommGroup G] [TopologicalSpace G]
    {S : Type} [CommRing S] (e : S →+* C) (h : ArtinSoluble.Iwasawa O G →+* S) (g : ArtinSoluble.Iwasawa O G →+* O2) (al : O2 →+* C)
    (ha : ∀ o, e (h (algebraMap O _ o)) = al (g (algebraMap O _ o)))
    (ho : ∀ a, e (h (ArtinSoluble.Iwasawa.of O a)) = al (g (ArtinSoluble.Iwasawa.of O a)))
    (hc : ∀ ε > 0, ∃ U : OpenSubgroup G, ∀ z, ArtinSoluble.Iwasawa.proj U z = 0 → h z = 0 ∧ ‖al (g z)‖ ≤ ε) (x : ArtinSoluble.Iwasawa O G) :
    e (h x) = al (g x) := by
  refine hom_ext (e.comp h) (al.comp g) ha ho (fun ε hε => ?_) x
  obtain ⟨U, hU⟩ := hc ε hε
  refine ⟨U, fun z hz => ?_⟩
  simpa [(hU z hz).1] using (hU z hz).2

theorem ev_alg {χ : Arith D} {n : ℕ} {e : Sbr D c n →+* ℂ_[B.p]} (he : IsEvalByCharacter χ n e)
    {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) (o : c.O) :
    e (iwasawaMapToLevel c D n (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o)) = algebraMap (Ql B.p) ℂ_[B.p] (g (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o)) :=
  (congrArg e (iwasawaMapToLevel_algebraMap c n o)).trans ((he.1 _).trans (congrArg (algebraMap (Ql B.p) ℂ_[B.p]) (hg.1 o)).symm)

theorem ev_of {χ : Arith D} {n : ℕ} {e : Sbr D c n →+* ℂ_[B.p]} (he : IsEvalByCharacter χ n e)
    {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) (a : WeightGroup D × Dg D) :
    e (iwasawaMapToLevel c D n (ArtinSoluble.Iwasawa.of c.O a)) = algebraMap (Ql B.p) ℂ_[B.p] (g (ArtinSoluble.Iwasawa.of c.O a)) :=
  (congrArg e (iwasawaMapToLevel_of c n a)).trans ((he.2 a).trans (congrArg (algebraMap (Ql B.p) ℂ_[B.p]) (hg.2.1 a)).symm)

theorem eval_iwasawaMapToLevel (hS : WeightRingProperties) {χ : Arith D} {n : ℕ} {e : Sbr D c n →+* ℂ_[B.p]} (he : IsEvalByCharacter χ n e)
    {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) (x : WeightDiamondIwasawaAlgebra D c) : e (iwasawaMapToLevel c D n x) = algebraMap (Ql B.p) ℂ_[B.p] (g x) :=
  ev_gen (O := c.O) (G := WeightGroup D × Dg D) e (iwasawaMapToLevel c D n) g (algebraMap (Ql B.p) ℂ_[B.p]) (ev_alg c he hg) (ev_of c he hg)
    (fun ε hε => by
      obtain ⟨U, hU⟩ := exists_level_iwasawaMapToLevel_eq_zero_and_norm_le c hS n hg ε hε
      exact ⟨U, fun z hz => ⟨(hU z hz).1, (norm_algebraMap' _ _).le.trans (hU z hz).2⟩⟩) x

theorem eval_toCompletedUnramified_of_form (hS : WeightRingProperties) {χ : Arith D} {n : ℕ} (hn : χ.Lev n) {e : Sbr D c n →+* ℂ_[B.p]} (he : IsEvalByCharacter χ n e)
    {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hf : EvF n χ φ f) (s : LevelWeightDiamondAlgebra D c n) :
    e (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) := by
  obtain ⟨h1, h2⟩ := (hS B D c).2.2.1 χ
  obtain ⟨g, hg, -⟩ := h1
  rw [toBr_eq_iwasawaMapToLevel_liftS]
  rw [eval_iwasawaMapToLevel c hS he hg, ← (h2 n hn).2 g (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) hg hf.1]
  rfl

end ArtinGaloisProofs.F8_blocks
