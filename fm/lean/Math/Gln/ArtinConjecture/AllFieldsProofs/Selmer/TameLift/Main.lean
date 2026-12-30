import Gln.ArtinConjecture.AllFieldsProofs.Selmer.TameLift.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TameLiftDecompositionGroup
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem jac_map {R A : Type} [CommRing R] [CommRing A] {φ : R →+* A} (hφ : Function.Surjective φ) :
    ∀ a ∈ Ring.jacobson R, φ a ∈ Ring.jacobson A := by
  intro a ha
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at ha ⊢
  intro I hI
  haveI : I.IsMaximal := hI
  exact Ideal.mem_comap.1 (ha (Ideal.comap_isMaximal_of_surjective φ hφ))

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

def HasLocalLift {D : Setting p} {S : D.K.Lev} {L : Dom E} (c : Cmp D.K n L) {m : ℕ}
    (π : MvPowerSeries (Fin m) L →+* U c S) (η : TamePrime D.K → Fin (n + 1) → MvPowerSeries (Fin m) L) (v : TamePrime D.K) : Prop :=
  ∃ y : D.K.G → Mat n (MvPowerSeries (Fin m) L),
    (∀ g ∈ Dec v.1, (y g).map π = (uSol c S).x g) ∧
    (∀ g ∈ Dec v.1, ∀ h ∈ Dec v.1, y (g * h) = y g * y h) ∧
    y (tau v.1) = 1 + ∑ i, η v i • (y (frob v.1) - 1) ^ i.1 ∧
    IsCont (MvPowerSeries (Fin m) L) (fun g : Dec v.1 => y ↑g)

theorem tame_of_hasLocalLift {D : Setting p} {S : D.K.Lev} (L : Dom E) (c : Cmp D.K n L) (hc : ∀ v, IsLift (c v))
    [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f}
    (ht : Smo.Fn ((Ideal.Quotient.mk (RingHom.ker f)).comp π) (RingHom.ker π) t)
    {x : D.K.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime D.K → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime D.K → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (hxc : IsCont (MvPowerSeries (Fin m) L) x) (v : TamePrime D.K) (hloc : HasLocalLift c π η v) :
    ∃ (k : D.K.G → Mat n (U c S ⧸ RingHom.ker f)) (δη : Fin (n + 1) → U c S ⧸ RingHom.ker f),
      IsCont (U c S ⧸ RingHom.ker f) (fun g : Dec v.1 => k ↑g) ∧
      (∀ g h : Dec v.1, (liftProductDefect x ↑g ↑h).map t = k (↑g * ↑h) -
        ((uSol c S).x ↑g).map (Ideal.Quotient.mk (RingHom.ker f)) * k ↑h -
        k ↑g * ((uSol c S).x ↑h).map (Ideal.Quotient.mk (RingHom.ker f))) ∧
      (tameChartDefect x η v).map t + k (tau v.1) - chartLin (((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk (RingHom.ker f)))
        (fun i => Ideal.Quotient.mk (RingHom.ker f) ((uSol c S).η v i)) δη (k (frob v.1)) = 0 := by
  classical
  obtain ⟨y, hyπ, hymul, comp_eq_chart, hyc⟩ := hloc
  have hK : ∀ g : Dec v.1, EntriesMemIdeal₃ (RingHom.ker π) (y ↑g - x ↑g) := fun g i j => by
    rw [RingHom.mem_ker, Matrix.sub_apply, map_sub]
    have h1 := congrArg (fun M => M i j) (hyπ g g.2)
    have h2 := congrArg (fun M => M i j) (hx.x_map g)
    simp only [Matrix.map_apply] at h1 h2
    rw [h1, h2, sub_self]
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (RingHom.ker f)).comp π) :=
    (Ideal.Quotient.mk_surjective).comp hπ
  have hcont : IsCont (U c S ⧸ RingHom.ker f) (fun g : Dec v.1 => (y ↑g - x ↑g).map t) :=
    cont_map ht (jac_map hsurj) (fun g : Dec v.1 => y ↑g - x ↑g) hK
      (isCont_sub hyc (isCont_comp hxc continuous_subtype_val))
  obtain ⟨k, δη, h1, h2, h3⟩ := tame_of_lift L c hc f π ht hx v y hyπ hymul (tau_mem_dec v.1 v.2)
    (frob_mem_dec v.1) comp_eq_chart hcont
  exact ⟨k, 0, h1, h2, h3⟩
end ArtinAllFieldsProofs.TameLiftDecompositionGroup
