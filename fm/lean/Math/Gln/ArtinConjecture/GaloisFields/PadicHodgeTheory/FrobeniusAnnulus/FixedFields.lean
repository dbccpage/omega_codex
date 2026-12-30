import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Circle
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def padicCyclotomicCharacter₄ (g : Γ p) : ℤ_[p]ˣ := cyclotomicCharacter (Qp p) p g.toRingEquiv

def kerEps : Subgroup (Γ p) :=
  MonoidHom.ker ((cyclotomicCharacter (Qp p) p).comp (MulSemiringAction.toRingAut (Γ p) (Qp p)))

theorem mem_kerEps (g : Γ p) : g ∈ kerEps ↔ padicCyclotomicCharacter₄ g = 1 := Iff.rfl

def fixedFieldIntegers (H : Subgroup (Γ p)) : Subring (Fl p) where
  carrier := {x | ∀ g ∈ H, σF g x = x}
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  one_mem' g _ := map_one _
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  zero_mem' g _ := map_zero _
  neg_mem' hx g hg := by rw [map_neg, hx g hg]

abbrev OE : Subring (Fl p) := fixedFieldIntegers (kerEps (p := p))

abbrev OE' (G' : Subgroup (Γ p)) : Subring (Fl p) := fixedFieldIntegers (G' ⊓ kerEps)

def piT (z : Fl p) : Fl p := z - 1

def zr (z : Fl p) (j : ℕ) : Fl p := (iterateFrobeniusEquiv (Fl p) p j).symm z

def VGe (z : Fl p) (k j : ℕ) (x : Fl p) : Prop := piT z ^ k ∣ x ^ p ^ j

def InV (z : Fl p) (x : Fl p) : Prop :=
  ∃ c : ℕ → ℕ, ∀ N : ℕ, piT z ^ N ∣ x - ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n

def IsExp (je : ℕ × ℕ) : Prop := 1 ≤ je.1 ∧ 0 < je.2 ∧ je.2 < p ^ je.1 ∧ ¬ p ∣ je.2

def MemFractionalPowerSpan (z : Fl p) (x : Fl p) : Prop :=
  ∀ N : ℕ, ∃ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → Fl p), (∀ je ∈ S, IsExp (p := p) je ∧ InV z (v je)) ∧
    piT z ^ N ∣ x - ∑ je ∈ S, zr z je.1 ^ je.2 * v je

def IsHat (z : Fl p) (f : ℤ → Fl p) : Prop := ∀ k : ℕ, {n : ℤ | ¬ varpi z ^ k ∣ f n}.Finite

def completedCircleAction (z : Fl p) (g : Γ p) (f : ℤ → Fl p) : ℤ → Fl p :=
  fun n => σF g (f n) * (((ratio z g) ^ n : (Fl p)ˣ) : Fl p)

def completedCircleMulXPow (z : Fl p) (k : ℕ) (f : ℤ → Fl p) : ℤ → Fl p := fun n => varpi z ^ k * f (n - k)

def twistedTruncatedAction (z : Fl p) (c : ℕ) (g : Γ p) (f : ℤ → Fl p) : ℤ → Fl p :=
  ∑ k ∈ Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c + 1),
    (((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c).choose k : Fl p) • completedCircleMulXPow z k (completedCircleAction z g f)

def CongrModVarpiPow (z : Fl p) (c : ℕ) (f f' : ℤ → Fl p) : Prop := ∀ n : ℤ, varpi z ^ c ∣ f n - f' n

def InD (z : Fl p) (H : Subgroup (Γ p)) (f : ℤ → Fl p) : Prop := IsHat z f ∧ ∀ g ∈ H, completedCircleAction z g f = f

def delta (z : Fl p) (c : ℕ) (γ : Γ p) (f : ℤ → Fl p) : ℤ → Fl p := twistedTruncatedAction z c γ f - f

def EpsNear (m : ℕ) (g : Γ p) : Prop := ((padicCyclotomicCharacter₄ g : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ m}

def toHat (x : Circ p) : ℤ → Fl p := fun n => x n

theorem isHat_toHat (z : Fl p) (x : Circ p) : IsHat z (toHat x) := by
  intro k
  refine x.support.finite_toSet.subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq, toHat] at hn
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h; exact hn (h ▸ dvd_zero _)

theorem circleMulXPow_apply (z : Fl p) (k : ℕ) (x : Circ p) (n : ℤ) :
    circleMulXPow z k x n = varpi z ^ k * x (n - k) := by
  unfold circleMulXPow
  rw [show (n : ℤ) = (n - k) + k by ring, Finsupp.mapDomain_apply_of_injective (add_left_injective _)]
  simp

theorem untwistedCircleAction_apply (z : Fl p) (g : Γ p) (x : Circ p) (n : ℤ) :
    untwistedCircleAction z g x n = σF g (x n) * (((ratio z g) ^ n : (Fl p)ˣ) : Fl p) := by
  unfold untwistedCircleAction
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single n]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp

theorem toHat_act (z : Fl p) (c : ℕ) (g : Γ p) (x : Circ p) : toHat (act z c g x) = twistedTruncatedAction z c g (toHat x) := by
  funext n
  unfold ArtinGalois.FrobeniusAnnulusCircle.act twistedTruncatedAction toHat
  rw [Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_apply, Pi.smul_apply, circleMulXPow_apply, untwistedCircleAction_apply]
  rfl

variable (p) in
def Hof (G' : Subgroup (Γ p)) : Subgroup (Γ p) := G' ⊓ kerEps

def CircleCohomologyKilledByX : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) →
  ∀ c : ℕ,
  (∀ y : Γ p → (ℤ → Fl p), (∀ g ∈ Hof p G', IsHat z (y g)) →
    (∀ g₀ ∈ Hof p G', ∀ᶠ g in 𝓝[(Hof p G' : Set (Γ p))] g₀, CongrModVarpiPow z c (y g) (y g₀)) →
    (∀ g ∈ Hof p G', ∀ h ∈ Hof p G', CongrModVarpiPow z c (y (g * h)) (y g + completedCircleAction z g (y h))) →
      ∃ w, IsHat z w ∧ ∀ g ∈ Hof p G', CongrModVarpiPow z c (completedCircleMulXPow z 1 (y g)) (completedCircleAction z g w - w)) ∧
  ∀ x, IsHat z x → (∀ g ∈ Hof p G', CongrModVarpiPow z c (completedCircleAction z g x) x) → ∃ d, InD z (Hof p G') d ∧ CongrModVarpiPow z c (completedCircleMulXPow z 1 x) d

def GammaSubOneOrderAndInverse : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  (∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x) ∧
  (∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0) ∧
  ∀ (x : Fl p) (k : ℕ), MemFractionalPowerSpan z x → piT z ^ (k + p ^ (m - 1)) ∣ x →
    ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x ∧ piT z ^ k ∣ y

def Gap178 : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) →
  ∃ (m : ℕ) (γ : Γ p) (a : ℕ), 2 ≤ m ∧ γ ∈ G' ∧ EpsNear m γ ∧ ¬ EpsNear (m + 1) γ ∧ ∀ c : ℕ,
    (∀ f, InD z (Hof p G') f → CongrModVarpiPow z c (delta z c γ f) 0 → CongrModVarpiPow z c (completedCircleMulXPow z a f) 0) ∧
    ∀ f, InD z (Hof p G') f → ∃ d, InD z (Hof p G') d ∧ CongrModVarpiPow z c (completedCircleMulXPow z a f) (delta z c γ d)

def Desc178 : Prop := (∀ (q : ℕ) [Fact q.Prime], @CircleCohomologyKilledByX q _ ∧ @GammaSubOneOrderAndInverse q _ ∧ @Gap178 q _ ∧ @Open178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], 7 ≤ q → @Circ178 q _

end
end ArtinGalois.CyclotomicTiltDescent
namespace ArtinGalois.PadicHodgeTateDualityStatements
def CircleCohomologyKilledByXAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.CircleCohomologyKilledByX q _
def GammaSubOneOrderInverseAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.GammaSubOneOrderAndInverse q _
def Gap178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Gap178 q _
end ArtinGalois.PadicHodgeTateDualityStatements
