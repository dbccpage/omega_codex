import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.RationalPoints.Main
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable (κ : X.KroneckerData R)

variable (S) in
def ratCap (r : List (FlagBorelPoint n K (ShearedFramedSubspace n K))) (h : AdelicLatticeSpace p n S × MatrixRowPair n K → R) (z : AdelicLatticeSpace p n S × Mat K n n) : R :=
  if k : Allowed (r.map Prod.snd) ∧ z ∈ ratPts n X S then
    integ (κ.c _ (r.map fun x => ((rowVertex (x.1, x.2.1)).1, AmalgamFibre.onRat (k.2.choose⁻¹, 1) x.2.2 + x.2.1.τ))) fun y => h (z.1, z.2, y) else 0

variable [NeZero n]

theorem RationalPointClass.ratCap_eq : ratCap (n := n) S κ = fun r => RationalPointClass.cap X S (κ.c _) (r.map (·, false)) := by
  funext; simp only [RationalPointClass.cap, List.map_map]; rfl

theorem isCocycle_ratCap : ((big n R X).cov X S).IsCocycle (boundedZetaFibre n R X S) (·.1.γ) (·.1.1) (deg K * n) (ratCap S κ) := by
  rw [RationalPointClass.ratCap_eq]; exact RationalPointClass.isCocycle_big n S κ _

variable (n) in
theorem ratCap_pull (lev : IsLev p S) (nil : IsNilpotent (p : R)) : ∃ u : ℤˣ, ∀ (a j) (z : (AmalgamFibre.cover (R := R) X S 1 a .univ).Ch) (la : (Af K)ˣ → R),
    z ∈ DifferentialGrading.X (deg K * n : ℕ) → d z = 0 → IsClassFn S la →
    (∀ a₁, AmalgamFibre.SubLat S a₁ a.1 → Sys.desc _ (AmalgamFibre.val S (a₁, a.2) κ) z = la (X.cls (part Sᶜ (a₁ / a.1)))) →
    ∃ y, Sys.cap _ (boundedZetaFibre n R X S) (·.1.1) (deg K * n) (ratCap S κ) (amalgamPullback R X S a false z) =
      (u : ℤ) • (fib K n n).cls (X.fund n n) (zl X S j) (Sys.of _) ((ratPts n X S).indicator (zetaCorrespondence₃ X S a.1 la)) + d y := by
  have k := κ.cocycle (Fin n)
  obtain ⟨c, h, no, ex⟩ := Kron.AffineCocycles.exists_normal (Kron.AffineCocycles.good_aff ..) k
  refine (RationalPointClass.op_true lev nil h.1 no (deg K * n)).imp fun u H a j z la dg cl hl v => ?_
  obtain ⟨y, e⟩ := H a j z dg
  obtain ⟨w, r⟩ := RationalPointClass.op_homol lev nil k h.1 ex (g := deg K * n) (mul_ne_zero Fintype.card_ne_zero (NeZero.ne n)) cl
  rw [RationalPointClass.ratCap_eq, ← LinearMap.comp_apply, RationalPointClass.op_false lev nil, r, e, ← RationalPointClass.sec_class hl, add_assoc, ← map_add,
    RationalPointClass.sec_congr (F' := fun m => la (X.cls (part Sᶜ (m.out / a.1))))]
  exacts [⟨_, rfl⟩, fun m l => by rw [← v _ l, ParabolicAmalgam.val_eq]; exact (RationalPointClass.desc_vl_of_isExact_sub lev k.1 h.1 ex l cl).symm]

end ArtinAllFields.Zeta.DualThetaLift
