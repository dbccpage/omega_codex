import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.PeriodAtPoint
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Solenoid.Main
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.LatticeCount
open Matrix Ch ArtinAllFields.Cx Lc ArtinAllFields.Bd.LatticeCount₂
open ArtinAllFields.Bd.Sol (SchwartzSpan mem_Sc)
open Kron (IsTest IsDist kuhn)
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)

theorem bigSys_eq (S) :
    bigSys R (scL n n' X S) (leviFib n n' K) = (leviFib n n' K).sys (fun γ (h : LA n n' K → R) a => h ((X.emb γ.1, X.emb γ.2)⁻¹ * a)) (SchwartzSpan R _) := by
  have : (ArtinAllFields.Bd.LatticeCount₂.big (scL n n' X S)).fns R = SchwartzSpan R _ := Submodule.ext fun ψ =>
    .trans ⟨fun h => ⟨h.1, h.2.1, Set.subset_univ _⟩, fun h => ⟨h.1, h.2, fun v (e : v = 1) x => by rw [e, mul_one]⟩⟩ (mem_Sc (h := ψ)).symm
  rw [bigSys, this]
  refine congrArg ((leviFib n n' K).sys · (SchwartzSpan R (LA n n' K))) (funext₃ fun γ ψ x => ?_)
  rw [MonoidHom.comp_apply, MonoidHom.inl_apply, Scal.rep_apply, map_one, mul_one]; rfl

theorem cls_sol {M : Type} [AddCommGroup M] (T : _ → LeviMatrix₃ n n' K → _ → R) (S j f e) (η : _ → _ → M) :
    (parFib n n' K b).cls f (parabolicLattice₂ X b S j) (cup e η fun t => sol X b T ((t.map Vx.g).map (·, j.g))) (fun _ => 1) =
      (parFib n n' K b).cls f (fun z : _ × LA n n' K => (cell X b z.1 z.2 * part S (X.emb j.g)) • (cong p K (n + n') : Set (GA K (n + n'))))
        (cup e η fun t h m => integ (tau X b T ((t.map Vx.g).map (·, j.g)) m) fun w => h (w, m)) fun _ => (1 : R) := by
  have a (x : BlockAdelicParabolic n n' X b) : parabolicLattice₂ X b S j x = (x.1 * part S (X.emb j.g)) • (cong p K (n + n') : Set (GA K (n + n'))) := rfl
  unfold sol
  simp only [Fib.cls, cup, a, parabolicCell_val]

theorem tau_left' {t} {T : _ → LeviMatrix₃ n n' K → _ → R} (hT : IsRadTrace X b t T) (δ) (γ) (h : γ ∈ par (endSub n n' K b)) (s : List _) (m U) (u : IsTest .univ U) :
    tau X b T ((s.map (γ * ·)).map (·, δ)) ((split b γ).2.map X.emb X.emb * m) ((fun w => (split b (rat γ * rad b w)).1) '' U) = tau X b T (s.map (·, δ)) m U := by
  refine .trans ?_ (tau_left hT ⟨γ, h⟩ u)
  rw [show el X (ql b ⟨γ, h⟩) = (split b γ).2.map X.emb X.emb from rfl]
  simp only [List.map_map, Function.comp_def, Prod.mk_mul_mk, one_mul]

theorem exists_class {f : LeviFamily n n' K} (hf : IsLFund X f) {t} (ht : IsTorus (n := n) (n' := n') (K := K) t) : ∃ u : ℤ_[p]ˣ,
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (T : _ → LeviMatrix₃ n n' K → _ → R), IsNilpotent (p : R) → IsRadTrace X b t T → ∀ S j,
    ∃ y, (parFib n n' K b).cls (parFund n n' X b) (parabolicLattice₂ X b S j) (cup (2 * (deg K * (n * n')))
        (fun t => (bigSys R (scL n n' X S) (leviFib n n' K)).of (t.map (leviFlagPair b))) fun t => sol X b T ((t.map Vx.g).map (·, j.g))) (fun _ => 1) =
      algebraMap _ R u.val • (leviFib n n' K).cls f (scL n n' X S).lat (bigSys R (scL n n' X S) (leviFib n n' K)).of 1 + d y := by
  refine (Sol.main X b t _ isTest_integralAdelicVectors (mem_integralAdelicVectors_of_isTorus ht) hf).imp fun u H R _ _ T nil hT S j => ?_
  rw [bigSys_eq, cls_sol]
  exact H R nil (fun s => tau X b T (s.map (·, j.g))) (fun _ => tau_dist hT _) (fun _ => tau_smooth hT nil _)
    (fun s m U t => (ArtinSoluble.Z.K.cob_map _ (tau X b T · m U) s).symm.trans (tau_closed hT _ _ t)) (tau_left' b hT _) (period hT nil ht _) (part S (X.emb j.g))

end ArtinAllFields.EF.Op.Bd.LatticeCount
