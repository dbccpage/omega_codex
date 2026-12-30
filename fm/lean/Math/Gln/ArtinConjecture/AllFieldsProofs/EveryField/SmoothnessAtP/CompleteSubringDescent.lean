import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.TorsionPowerCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CoordinateContinuity
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function Gal

theorem iter_opow {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (a : Mat n R) (i : ℕ) :
    (fun z => triangularAlgebraMul t a z)^[i] 1 = opow t a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    apply (Ot.of t).injective
    rw [Ot.of_algebraMul, Ot.of_opow, Ot.of_opow, pow_succ']

theorem eq_one_of_pow {Λ B R U κ : Type} [CommRing Λ] [CommRing B] [CommRing R] [CommRing U] [Field κ] [CharZero κ] [Algebra B κ]
    [Algebra Λ R] [Algebra Λ U] {f : R →+* U} {res : U →+* κ} {ε : κ →+ R} (sm : Smo.Small Λ B f res ε)
    (z : R) (h1 : f z = 1) {M : ℕ} (M0 : 0 < M) (hM : z ^ M = 1) : z = 1 := by
  obtain ⟨w, hw⟩ := (sm.ker (z - 1)).1 (by rw [map_sub, h1, map_one, sub_self])
  have hz : z = 1 + ε w := by rw [hw]; ring
  have pw (k : ℕ) : z ^ k = 1 + ε (k • w) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have q : ε (k • w) * ε w = 0 := by rw [sm.mul, sm.zero, map_zero, zero_mul, ε.map_zero]
      rw [pow_succ, ih, hz, succ_nsmul, ε.map_add]
      linear_combination q
  have e : ε (M • w) = 0 := by
    have := pw M
    rw [hM] at this
    linear_combination -this
  have w0 : (M : κ) * w = 0 := by rw [← nsmul_eq_mul]; exact sm.inj (e.trans ε.map_zero.symm)
  have w0' : w = 0 := (mul_eq_zero.1 w0).resolve_left (Nat.cast_ne_zero.2 M0.ne')
  rw [hz, w0', ε.map_zero, add_zero]

set_option maxHeartbeats 1000000 in
theorem isSol_desc {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {n : ℕ} {Λ B R U κ : Type} [CommRing Λ] [IsCNL Λ] [CommRing B]
    [CommRing R] [CommRing U] [Field κ] [CharZero κ] [Algebra B κ] [Algebra Λ R] [Algebra Λ U]
    {f : R →+* U} {res : U →+* κ} {ε : κ →+ R} (sm : Smo.Small Λ B f res ε)
    (C : Subalgebra Λ R) [IsCNL C] [IsLocalHom (algebraMap Λ C)] (pC : (p : C) ∈ maximalIdeal C)
    (Pu : Sol D.K n U) (hPu : IsSol S Pu) (PC : Sol D.K n C) (PR : Sol D.K n R) (hPC : PC.map C.val = PR) (hPRf : PR.map f = Pu)
    (δmul : ∀ v g h i, PR.δ v (g * h) i = PR.δ v g i * PR.δ v h i) (δcont : ∀ v i, IsCont Λ fun g => PR.δ v g i)
    (δtors : ∀ (v : WildPrime D.K) (g : Dec v.1) i, ↑g ∈ Tors v.1 → PR.δ v g i = 1)
    (cmul : ∀ v g h, PR.c v (g * h) = groupLaw₂ PR.t (PR.c v g) (PR.c v h)) (cone : ∀ v, PR.c v 1 = 1)
    (ccont : ∀ v a, IsCont Λ fun g => co (PR.c v g) a) (tcont : ∀ j, IsCont Λ fun _ : Unit => PR.t j)
    (xmul : ∀ g h, PR.x (g * h) = groupLaw₂ PR.t (PR.x g) (PR.x h)) (xone : PR.x 1 = 1) (xcont : ∀ a : ElementCoordinate n, IsCont Λ fun g => a.val (PR.x g))
    (xunr : ∀ g ∈ inertiaOff D.K.G S.set, PR.x g = 1)
    (chart : ∀ v : TamePrime D.K, (PR.x (tau v.1)).y = 1 + orderPolyShift PR.t (PR.η v) (PR.x (frob v.1)).y)
    (ηzero : ∀ v : TamePrime D.K, v.1 ∉ S.primes → PR.η v = 0)
    (frame : ∀ (v : WildPrime D.K) (g : Dec v.1), groupLaw₂ PR.t (PR.x g) (PR.j v) = groupLaw₂ PR.t (PR.j v) (PR.c v g)) : IsSol S PC := by
  let ι : C →+* R := C.val.toRingHom
  have elinj {a b : El n C} (h : a.map ι = b.map ι) : a = b :=
    El.ext (Matrix.ext fun i k => Subtype.val_injective (congrArg (fun g : El n R => g.y i k) h))
      (funext fun i => Subtype.val_injective (congrArg (fun g : El n R => g.e i) h))
  have hδ (v : WildPrime D.K) (g : Dec v.1) (i) : ι (PC.δ v g i) = PR.δ v g i := congrArg (fun P : Sol D.K n R => P.δ v g i) hPC
  have ht : ι ∘ PC.t = PR.t := congrArg (fun P : Sol D.K n R => P.t) hPC
  have hc (v : WildPrime D.K) (g : Dec v.1) : (PC.c v g).map ι = PR.c v g := congrArg (fun P : Sol D.K n R => P.c v g) hPC
  have hx (g : D.K.G) : (PC.x g).map ι = PR.x g := congrArg (fun P : Sol D.K n R => P.x g) hPC
  have hη (v : TamePrime D.K) (i) : ι (PC.η v i) = PR.η v i := congrArg (fun P : Sol D.K n R => P.η v i) hPC
  have hj (v : WildPrime D.K) : (PC.j v).map ι = PR.j v := congrArg (fun P : Sol D.K n R => P.j v) hPC
  have fc (v : WildPrime D.K) (g : Dec v.1) : (PR.c v g).map f = Pu.c v g := congrArg (fun P : Sol D.K n U => P.c v g) hPRf
  have ft : f ∘ PR.t = Pu.t := congrArg (fun P : Sol D.K n U => P.t) hPRf
  have tc (v : WildPrime D.K) (j) : IsCont Λ fun _ : Dec v.1 => PR.t j := (tcont j).comp (f := fun _ => ()) continuous_const
  have pcmul (v : WildPrime D.K) (g h : Dec v.1) : PC.c v (g * h) = groupLaw₂ PC.t (PC.c v g) (PC.c v h) :=
    elinj (by rw [hc, map_groupMul, hc, hc, ht]; exact cmul v g h)
  have pcone (v : WildPrime D.K) : PC.c v 1 = 1 := elinj (by rw [hc, El.map_one]; exact cone v)
  refine ⟨⟨fun v i => ⟨fun g h => Subtype.val_injective ?_, ?_, fun g hg => Subtype.val_injective ?_⟩,
    fun v => ⟨pcone v, pcmul v, fun a => ?_⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩, ⟨?_, ?_, ?_⟩, fun g hg => elinj ?_, fun v => ?_, fun v hv => ?_,
    fun v g => elinj ?_⟩
  · show ι _ = ι (_ * _)
    rw [map_mul, hδ, hδ, hδ, δmul]
  · exact Smo.cont_of_sub C ((δcont v i).congr fun g => (hδ v g i).symm)
  · show ι _ = ι 1
    rw [hδ, δtors v g i hg, map_one]
  · exact Smo.cont_of_sub C ((isCont_val (ccont v) a).congr fun g => by
      show ElementCoordinate.val (PR.c v g) a = ι (ElementCoordinate.val (PC.c v g) a); rw [← RankInduction₂.Rep.val_map, hc])
  · let χ : Dec v.1 →* C := ⟨⟨fun g => (toMat PC.t (PC.c v g).y).det, by rw [pcone, El.one_y, toMat_one, Matrix.det_one]⟩,
      fun g h => by simp only; rw [pcmul, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul]⟩
    have e1 (g : Dec v.1) : ι (χ g) = (toMat PR.t (PR.c v g).y).det := by
      show ι (toMat PC.t (PC.c v g).y).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, ht, ← hc]; rfl
    have hχ : IsCont C fun g : Dec v.1 => χ g :=
      Smo.cont_of_sub C ((isCont_det (t := fun _ => PR.t) (tc v) (ccont v)).congr fun g => (e1 g).symm)
    obtain ⟨M, M0, hM⟩ := torsPow (F := D.K) v.1 (C := C) pC χ hχ hg
    refine Subtype.val_injective (eq_one_of_pow sm _ ?_ M0 (by have := congrArg Subtype.val hM; rw [SubmonoidClass.coe_pow] at this; exact this))
    show f (ι (χ g)) = 1
    rw [e1, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, ft, show (PR.c v g).y.map f = (Pu.c v g).y from congrArg El.y (fc v g)]
    exact (hPu.tors v g hg).1
  · let χ : Dec v.1 →* C := ⟨⟨fun g => El.a PC.t (PC.c v g) j, by rw [pcone, a_one]⟩, fun g h => by simp only; rw [pcmul, a_groupMul]⟩
    have e1 (g : Dec v.1) : ι (χ g) = El.a PR.t (PR.c v g) j := by
      show ι (El.a PC.t (PC.c v g) j) = _
      rw [RankInduction₂.Rep.map_a, ht, hc]
    have hχ : IsCont C fun g : Dec v.1 => χ g :=
      Smo.cont_of_sub C ((isCont_a (t := fun _ => PR.t) (tc v) (ccont v) j).congr fun g => (e1 g).symm)
    obtain ⟨M, M0, hM⟩ := torsPow (F := D.K) v.1 (C := C) pC χ hχ hg
    refine Subtype.val_injective (eq_one_of_pow sm _ ?_ M0 (by have := congrArg Subtype.val hM; rw [SubmonoidClass.coe_pow] at this; exact this))
    show f (ι (χ g)) = 1
    rw [e1, RankInduction₂.Rep.map_a, ft, fc]
    exact (hPu.tors v g hg).2 j
  · exact elinj (by rw [hx, El.map_one]; exact xone)
  · exact fun g h => elinj (by rw [hx, map_groupMul, hx, hx, ht]; exact xmul g h)
  · exact fun a => Smo.cont_of_sub C ((xcont a).congr fun g => by
      show ElementCoordinate.val (PR.x g) a = ι (ElementCoordinate.val (PC.x g) a); rw [← RankInduction₂.Rep.val_map, hx])
  · rw [hx, El.map_one]; exact xunr g hg
  · have key : (PC.x (tau v.1)).y.map ι = (1 + orderPolyShift PC.t (PC.η v) (PC.x (frob v.1)).y).map ι := by
      rw [show (PC.x (tau v.1)).y.map ι = (PR.x (tau v.1)).y from congrArg El.y (hx _), chart v, Matrix.map_add ι (map_add ι),
        Matrix.map_one (f := ι) (map_zero ι) (map_one ι), map_orderPolyShift, ht, show (PC.x (frob v.1)).y.map ι = (PR.x (frob v.1)).y from congrArg El.y (hx _),
        show (⇑ι ∘ PC.η v) = PR.η v from funext (hη v)]
    exact Matrix.ext fun a b => Subtype.val_injective (congrArg (fun M : Mat n R => M a b) key)
  · funext i
    exact Subtype.val_injective (show ι _ = ι 0 by rw [hη, ηzero v hv, map_zero]; rfl)
  · rw [map_groupMul, map_groupMul, hx, hj, hc, ht]; exact frame v g

end ArtinAllFieldsProofs.LiftingAtP
