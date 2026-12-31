import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.CongruenceSubgroup
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalConjugation
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.FiniteOrder
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam ArtinGaloisProofs.NebentypusDeterminant
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem prime_mem_iff_of_liesOver {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) :
    (B.p : 𝓞 D.K) ∈ w.asIdeal ↔ (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  rw [← mem_w_iff h (B.p : 𝓞 D.F), map_natCast]

theorem p_not_mem {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (hv : PlaceLiesAbove w (D.q i n)) : (B.p : 𝓞 D.K) ∉ w.asIdeal :=
  fun h => D.qS i n (D.hS0 _ ((prime_mem_iff_of_liesOver hv).1 h))

theorem i_unique {w : RamanujanSelberg.Pl D.K} {i j : Fin D.r} (hv : PlaceLiesAbove w (D.q i n)) (hv' : PlaceLiesAbove w (D.q j n)) : j = i :=
  congrArg Prod.fst (D.hq (a₁ := (j, n)) (a₂ := (i, n)) (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hv' hv))

variable (f) in
def psi (i : Fin D.r) : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ →* ℂˣ where
  toFun r := Units.map B.iC.toRingHom.toMonoidHom
    (ArtinGaloisProofs.NebentypusLocalLevels.auxiliaryNebentypusAtPoint f (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n r)))))
  map_one' := by
    rw [map_one, toAdd_one, Pi.single_zero, ofAdd_zero, map_one, map_one]
  map_mul' r r' := by
    rw [map_mul (D.lg i n), toAdd_mul, Pi.single_add, ofAdd_add, map_mul, map_mul]

theorem psi_val (hE : EvF n χ φ f) (i : Fin D.r) (r : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) :
    ((psi f i r : ℂˣ) : ℂ) = B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n r))) := by
  show B.iC _ = _
  congr 1
  refine (hE.1.2 _).trans ?_
  unfold Arith.dl diamondRepresentativeLift
  congr 1
  congr 2
  funext j
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

variable {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (hv : PlaceLiesAbove w (D.q i n)) {π : (w.adicCompletion D.K)ˣ}
  (hπ : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ))

def upart (π : (w.adicCompletion D.K)ˣ) (z : w.adicCompletion D.K) : w.adicCompletion D.K :=
  z * (π : w.adicCompletion D.K) ^ WithZero.log (Valued.v z)

include hπ in
theorem v_upart {z : w.adicCompletion D.K} (hz : z ≠ 0) : Valued.v (upart π z) = 1 := by
  unfold upart
  rw [map_mul, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  obtain ⟨a, ha⟩ : ∃ a, Valued.v z = WithZero.exp a := ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)).symm⟩
  rw [ha, WithZero.log_exp, ← WithZero.exp_add, ← WithZero.exp_zero]
  congr 1
  simp

theorem upart_mul {z z' : w.adicCompletion D.K} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    upart π (z * z') = upart π z * upart π z' := by
  unfold upart
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2 hz'),
    zpow_add₀ (Units.ne_zero π)]
  ring

variable (f) in
def residualNebentypusCharacter : w.adicCompletion D.K →*₀ ℂ where
  toFun z := if z = 0 then 0 else ((psi f i (Classical.epsilon (IsResidueClassOf w (D.q i n) (upart π z))) : ℂˣ) : ℂ)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have h1 : upart π (1 : w.adicCompletion D.K) = 1 := by simp [upart]
    have h := eps_mul (x := 1) (x' := 1) (x'' := 1) hv (map_one _) (map_one _) (by simp)
    rw [h1, mul_eq_left.1 h.symm, map_one, Units.val_one]
  map_mul' z z' := by
    by_cases hz : z = 0
    · simp [hz]
    by_cases hz' : z' = 0
    · simp [hz']
    rw [if_neg (mul_ne_zero hz hz'), if_neg hz, if_neg hz', ← Units.val_mul, ← map_mul,
      eps_mul hv (v_upart hπ hz) (v_upart hπ hz') (by rw [upart_mul hz hz', sub_self, map_zero]; exact zero_lt_one)]

theorem chiR_eq_psi_of_wit {z : w.adicCompletion D.K} (hz : Valued.v z = 1) {r : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ}
    (h : IsResidueClassOf w (D.q i n) z r) : residualNebentypusCharacter f hv hπ z = ((psi f i r : ℂˣ) : ℂ) := by
  have h0 : z ≠ 0 := fun e => by simp [e] at hz
  show (if z = 0 then _ else _) = _
  rw [if_neg h0, show upart π z = z by simp [upart, hz], isResidueClassOf_unique hv (Classical.epsilon_spec ⟨r, h⟩) h]

theorem residualNebentypusCharacter_uniformiser : residualNebentypusCharacter f hv hπ (π : w.adicCompletion D.K) = 1 := by
  show (if (π : w.adicCompletion D.K) = 0 then _ else _) = _
  have h1 : upart π (π : w.adicCompletion D.K) = 1 := by simp [upart, hπ]
  have h := eps_mul (x := 1) (x' := 1) (x'' := 1) hv (map_one _) (map_one _) (by simp)
  rw [if_neg (Units.ne_zero π), h1, mul_eq_left.1 h.symm, map_one, Units.val_one]

theorem residualNebentypusCharacter_eq_one {u : w.adicCompletion D.K} (h : Valued.v (u - 1) < 1) : residualNebentypusCharacter f hv hπ u = 1 := by
  have hu : Valued.v u = 1 := by
    rw [← map_one (Valued.v : Valuation (w.adicCompletion D.K) _)]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [map_one])
  have : IsResidueClassOf w (D.q i n) u 1 := ⟨1, by simp, by rwa [show baseToCompletion (D := D) w ((1 : 𝓞 D.F) : D.F) = 1 by rw [toCompletion_integer_eq]; simp]⟩
  rw [chiR_eq_psi_of_wit hv hπ hu this, map_one, Units.val_one]

include hπ in
theorem residualNebentypusCharacter_isChi : ArtinGalois.CyclicBaseChangeInputs.IsChi (x := LocalCorrespondence.lf w) 1 π (residualNebentypusCharacter f hv hπ) :=
  ⟨hπ, residualNebentypusCharacter_uniformiser hv hπ, fun u hu => residualNebentypusCharacter_eq_one hv hπ (lt_of_le_of_lt hu (ArtinGaloisProofs.f43.v_pow_lt (x := LocalCorrespondence.lf w) hπ le_rfl))⟩

def th (w : RamanujanSelberg.Pl D.K) : GL (Fin D.N) (w.adicCompletion D.K) →* GL (Fin D.N) (w.adicCompletion D.K) :=
  if Str D w then MonoidHom.id _ else inverseTransposeHom₄

theorem th_th (g : GL (Fin D.N) (w.adicCompletion D.K)) : th w (th w g) = g := by
  unfold th
  split_ifs
  · rfl
  · exact Units.ext rfl

include hπ in
set_option maxHeartbeats 800000 in
theorem mem_parahoric_iff_theta_mem (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 ↔ th w g ∈ ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (B.b + 1) 1 π := by
  have hv1 : Valued.v (((π : w.adicCompletion D.K)) ^ 1) = WithZero.exp (-((1 : ℕ) : ℤ)) := by rw [pow_one, hπ]; rfl
  have key : ∀ X : GL (Fin D.N) (w.adicCompletion D.K), X ∈ ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (B.b + 1) 1 π ↔
      X ∈ IntegralGeneralLinear₃ D w ∧ ∀ a b : Fin D.N, B.b + 1 ≤ a.val → b.val < B.b + 1 →
        Valued.v (X.val a b) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := fun X => by
    refine ArtinGaloisProofs.f43.mem_parahoricCongruence_iff.trans (and_congr ?_ ?_)
    · exact ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries
    · rw [← hv1]
  by_cases hs : Str D w
  · rw [show th w g = g by simp [th, hs], key]
    simp [BlockCongruenceSubgroup, hs, and_imp]
  · rw [show th w g = inverseTransposeHom₄ g by simp [th, hs], ← inv_mem_iff, key]
    simp only [BlockCongruenceSubgroup, hs, if_false, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hg, hb⟩
      exact ⟨⟨fun a b => hg.1 b a, fun a b => hg.2 b a⟩, fun a b ha hb' => hb b a ⟨hb', ha⟩⟩
    · rintro ⟨hg, hb⟩
      exact ⟨⟨fun a b => hg.1 b a, fun a b => hg.2 b a⟩, fun a b h => hb b a h.2 h.1⟩

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
