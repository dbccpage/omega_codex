import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
open PadicHodge
noncomputable section
namespace ArtinSoluble.L.Blk
variable (p : ℕ) [Fact p.Prime]

def digits : Set (PadicAlgCl p) := {x | ∃ n > 0, x ^ p ^ n = x}

def Unr : Subring (PadicAlgCl p) := (Algebra.adjoin ℤ_[p] (digits p)).toSubring

def weilPairs : Subgroup (PadicAbsoluteGaloisGroup₂ p × Multiplicative ℤ) where
  carrier := {w | ∃ a b : ℕ, w.2.toAdd = a - b ∧ ∀ x ∈ digits p, w.1 x ^ p ^ a = x ^ p ^ b}
  one_mem' := ⟨0, 0, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro v w ⟨a, b, e, h⟩ ⟨c, d, f, k⟩
    refine ⟨a + c, b + d, by simp [e, f]; ring, fun x hx => ?_⟩
    have : w.1 x ∈ digits p := hx.imp fun n hn => ⟨hn.1, by rw [← map_pow, hn.2]⟩
    show v.1 (w.1 x) ^ _ = _
    rw [pow_add, pow_mul, h _ this, pow_right_comm, k x hx, pow_right_comm, ← pow_mul, ← pow_add]
  inv_mem' := by
    rintro w ⟨a, b, e, h⟩
    refine ⟨b, a, by simp [e], fun x hx => w.1.injective ?_⟩
    simp [h x hx]

def Weil : Type := weilPairs p
instance : Group (Weil p) := inferInstanceAs (Group (weilPairs p))
instance : TopologicalSpace (Weil p) := inferInstanceAs (TopologicalSpace (weilPairs p))
instance : IsTopologicalGroup (Weil p) := inferInstanceAs (IsTopologicalGroup (weilPairs p))
instance : T2Space (Weil p) := inferInstanceAs (T2Space (weilPairs p))

variable {p}

def gal : Weil p →ₜ* PadicAbsoluteGaloisGroup₂ p :=
  ⟨(MonoidHom.fst _ _).comp (weilPairs p).subtype, continuous_fst.comp continuous_subtype_val⟩
def degHom : Weil p →ₜ* Multiplicative ℤ :=
  ⟨(MonoidHom.snd _ _).comp (weilPairs p).subtype, continuous_snd.comp continuous_subtype_val⟩
def deg (w : Weil p) : ℤ := (degHom w).toAdd
@[simp] theorem deg_one : deg (1 : Weil p) = 0 := rfl
@[simp] theorem deg_mul (v w : Weil p) : deg (v * w) = deg v + deg w := rfl
@[simp] theorem deg_inv (w : Weil p) : deg w⁻¹ = -deg w := rfl
@[simp] theorem deg_zpow (w : Weil p) (n : ℤ) : deg (w ^ n) = n * deg w := by simp [deg]
@[simp] theorem deg_pow (w : Weil p) (n : ℕ) : deg (w ^ n) = n * deg w := by simp [deg]

def cyc : Weil p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (PadicAlgCl p) p).comp ((MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p)).comp gal.toMonoidHom)

def weil (K : PField p) : Subgroup (Weil p) := K.fixingSubgroup.comap gal.toMonoidHom
def inertia (K : PField p) : Subgroup (Weil p) := weil K ⊓ degHom.toMonoidHom.ker
theorem mem_inertia {K : PField p} {w : Weil p} : w ∈ inertia K ↔ w ∈ weil K ∧ deg w = 0 := Iff.rfl

def weilToGalois {K : PField p} : weil K →ₜ* K.fixingSubgroup where
  toFun w := ⟨gal w.1, w.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (gal.continuous.comp continuous_subtype_val).subtype_mk _

def recip {K : PField p} : weil K →ₜ* Kˣ := Classical.epsilon fun r => ∀ w, artin K (r w) = QuotientGroup.mk (weilToGalois w)

theorem nF_one' : nF (1 : Fl p) = 1 := by simp [nF]

def tiltValuation : Valuation (Fl p) NNReal where
  toFun x := ⟨nF x, norm_nonneg _⟩
  map_zero' := Subtype.ext ((fl1.zero (0 : Fl p)).2 rfl)
  map_one' := Subtype.ext nF_one'
  map_mul' x y := Subtype.ext (fl1.mul x y)
  map_add_le_max' x y := fl1.add x y

def tiltFieldValuation : Valuation (Cfl p) NNReal :=
  tiltValuation.extendToLocalization (S := nonZeroDivisors (Fl p))
    (fun x hx h => nonZeroDivisors.ne_zero hx ((fl1.zero x).1 (congrArg Subtype.val h))) _

instance instNormedFieldCfl : NormedField (Cfl p) := AbsoluteValue.toNormedField
  { toFun x := tiltFieldValuation x
    map_mul' x y := by simp
    nonneg' x := (tiltFieldValuation x).2
    eq_zero' x := by simp
    add_le' x y := by exact_mod_cast (tiltFieldValuation.map_add x y).trans (max_le le_self_add le_add_self) }

instance instIsUltrametricDistCfl : IsUltrametricDist (Cfl p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => tiltFieldValuation.map_add x y

@[simp] theorem norm_algebraMap_tilt (x : Fl p) : ‖algebraMap _ (Cfl p) x‖ = nF x :=
  congrArg NNReal.toReal (show tiltFieldValuation (algebraMap _ (Cfl p) x) = tiltValuation x from
    Valuation.extendToLocalization_apply_map_apply ..)

def tiltGaloisAction : PadicAbsoluteGaloisGroup₂ p →* RingAut (Fl p) where
  toFun g := { σF g with
    invFun := σF g⁻¹
    left_inv x := by simp [← σF_mul, σF_one]
    right_inv x := by simp [← σF_mul, σF_one] }
  map_one' := RingEquiv.ext σF_one
  map_mul' g h := RingEquiv.ext (σF_mul g h)

def tiltGaloisFrobeniusAction : PadicAbsoluteGaloisGroup₂ p × Multiplicative ℤ →* RingAut (Fl p) :=
  tiltGaloisAction.noncommCoprod (zpowersHom _ (frobeniusEquiv (Fl p) p)) fun g _ =>
    Commute.zpow_right (RingEquiv.ext fun x => map_pow (tiltGaloisAction g) x p) _

def tiltFieldGaloisFrobeniusAction : PadicAbsoluteGaloisGroup₂ p × Multiplicative ℤ →* RingAut (Cfl p) :=
  (IsFractionRing.ringEquivOfRingEquivHom (Fl p) (Cfl p)).comp tiltGaloisFrobeniusAction

instance : MulSemiringAction (Weil p) (Cfl p) := MulSemiringAction.compHom _ (tiltFieldGaloisFrobeniusAction.comp (weilPairs p).subtype)

theorem weil_smul_algebraMap_tilt (w : Weil p) (x : Fl p) :
    w • algebraMap _ (Cfl p) x = algebraMap _ _ (σF (gal w) ((frobeniusEquiv (Fl p) p ^ deg w : RingAut _) x)) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (tiltGaloisFrobeniusAction w.1) x

theorem norm_weil_smul (w : Weil p) (x : Cfl p) : ‖w • x‖ = ‖x‖ ^ (p : ℝ) ^ deg w := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 (x : Fl p) : nF (frobeniusEquiv (Fl p) p x) = nF x ^ (p : ℝ) := by
    simp [← norm_algebraMap_tilt, frobenius_def]
  have h (n : ℤ) : ∀ x : Fl p, nF ((frobeniusEquiv (Fl p) p ^ n : RingAut _) x) = nF x ^ (p : ℝ) ^ n := by
    have s (n : ℤ) (x : Fl p) : nF (frobeniusEquiv (Fl p) p x) ^ (p : ℝ) ^ n = nF x ^ (p : ℝ) ^ (n + 1) := by
      rw [h1, ← Real.rpow_mul (show 0 ≤ nF x from norm_nonneg _), zpow_add_one₀ hp, mul_comm]
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [← s, ← ih, zpow_add_one]; rfl
    | pred n ih =>
      intro x
      obtain ⟨x, rfl⟩ := (frobeniusEquiv (Fl p) p).surjective x
      rw [s, ← RingAut.mul_apply, ← zpow_add_one, sub_add_cancel, ih]
  have k (x : Fl p) : ‖w • algebraMap _ (Cfl p) x‖ = ‖algebraMap _ (Cfl p) x‖ ^ (p : ℝ) ^ deg w := by
    rw [weil_smul_algebraMap_tilt, norm_algebraMap_tilt, norm_algebraMap_tilt, ← h, nF, untilt_σF]
    exact norm_σC _ _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) x
  rw [smul_div₀', norm_div, norm_div, k, k, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]

end ArtinSoluble.L.Blk
