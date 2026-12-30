import Gln.AnabelianGeometry.PadicSection.Index.MattuckIndex
import Gln.AnabelianGeometry.PadicSection.Index.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CharZeroCountTheorem

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

private theorem ncard_cocycles (M : GaloisModel Y) (N : ℕ) :
    ((fun (x : J Y) (γ : M.Γ) => aJ (M.ρ γ) x - x) '' {x | N • x ∈ M.points}).ncard =
      divisionIndex M.points N := by
  let δ : J Y →+ M.Γ → J Y := .mk' (fun x γ => aJ (M.ρ γ) x - x) fun x y => funext fun γ => by
    rw [map_add, add_sub_add_comm, Pi.add_apply]
  have hker : δ.ker = M.points := AddSubgroup.ext fun x =>
    funext_iff.trans (forall_congr' fun _ => sub_eq_zero)
  have h := AddSubgroup.relIndex_ker (K := M.points.comap (nsmulAddMonoidHom N)) (f := δ)
  rw [hker] at h
  rw [divisionIndex, h, ← Nat.card_coe_set_eq]
  rfl

theorem mattuckBound_of (M : GaloisModel Y) {G : Type} [AddCommGroup G] {φ : J Y →+ G}
    (hφ : Function.Injective φ) {U : AddSubgroup G} (hfin : (U.comap φ).relIndex M.points ≠ 0)
    {n : ℕ} (hn : n.Prime) (hU : ∀ x ∈ U, n • x = 0 → x = 0)
    (hg : HasGrowth n (gen (PadicAlgCl p) Y.F * wildDegree M.Γ n) (M.points.map φ ⊓ U)) :
    M.MattuckBound n := by
  intro r
  have hdiv (r : ℕ) : Function.Surjective (nsmulAddMonoidHom (α := J Y) (n ^ r)) :=
    AbsoluteGrothendieck.PicTorsionPairing.picZeroDivisibleCharZero_holds _ Y _ (pow_pos hn.pos r)
  have hcard := ncard_cocycles M (n ^ r)
  rw [← divisionIndex_eq (V := U.comap φ ⊓ M.points) (hdiv r) inf_le_right
    (by rwa [AddSubgroup.inf_relIndex_right]), divisionIndex_pow (pow_one n ▸ hdiv 1)] at hcard
  set Z := (fun (x : J Y) (γ : M.Γ) => aJ (M.ρ γ) x - x) '' {x | n ^ r • x ∈ M.points}
  rcases Z.finite_or_infinite with hZ | hZ
  swap
  · exact hZ.encard_eq ▸ le_top
  have hpos : 0 < Z.ncard := (Set.ncard_pos hZ).2 ⟨_, 0, M.points.nsmul_mem (zero_mem _) _, rfl⟩
  rw [← hZ.cast_ncard_eq, Nat.cast_le, hcard, pow_right_comm, mul_add, mul_comm _ 2]
  rcases eq_or_ne r 0 with rfl | hr
  · rfl
  refine Nat.pow_le_pow_left (pow_le_divisionIndex hn.pos hdiv (fun s => ?_) (fun x hx h => hφ ?_)
    hg.comap (ne_zero_pow hr (hcard ▸ hpos.ne'))) r
  · exact AbsoluteGrothendieck.PicTorsionPairing.picZeroTorsionCountCharZero_holds _ Y _ _ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (Nat.cast_ne_zero.2 (pow_ne_zero s hn.ne_zero))
  · rw [map_zero]
    exact hU _ hx.1 (by rw [← map_nsmul, h, map_zero])

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
