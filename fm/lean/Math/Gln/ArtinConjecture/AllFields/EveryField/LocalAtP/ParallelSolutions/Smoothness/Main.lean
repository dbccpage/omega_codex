import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.UniversalSolutionLifting
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.OffDiagonalEntries
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {O J B : Type} [Fintype J] {d : Exp J n} [CommRing O] [IsScal p O]
  {I : Set (Fin (n + 1))} {𝔭 : Ideal (PlainUniversalRing O D J n)} (h : Std D d H) (lev : D.IsLevel A.set S)
include h

theorem isCNL_quotient_of_le (q : 𝔭.IsPrime) (l : plainSolutionIdeal O d H S ≤ 𝔭) : IsCNL (PlainUniversalRing O D J n ⧸ 𝔭) :=
  have := h.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
  Ser.isCompleteNoetherianLocal_series_quotient q.ne_top

include lev

open Ideal.Quotient in
theorem smoothAt (q : 𝔭.IsPrime) (l : plainSolutionIdeal O d H S ≤ 𝔭) (sep : ∀ v ∈ S.primes, ¬ Wild v → ((atP 𝔭).charpoly d (frob v)).Separable)
    (f : (atP 𝔭).Free d H (PlainUniversalRing O D J n ⧸ 𝔭) S .univ) : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d H) (plainSolutionIdeal O d H S) 𝔭 := by
  have := h.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  have := isCNL_quotient_of_le h q l
  have := h.isCNL_quotient_plainLocalIdeal (O := O)
  have k : RingHom.ker (mkₐ O (plainSolutionIdeal O d H S)) = plainSolutionIdeal O d H S := mkₐ_ker O _
  have le : plainLocalIdeal O D d H ≤ (plainSolutionIdeal O d H S).comap (plainLocalToUniversal O D J n) := fun a m => Ideal.mem_comap.2 (eq_zero_iff_mem.1 (plainLocalIdeal_le h (mkₐ O (plainSolutionIdeal O d H S))
    (lf := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (plainSolutionIdeal O d H S)) mk_surjective).1⟩) k.ge m))
  refine ⟨this, q, l, le, ?_⟩
  rw [← factor_ker l]
  exact jacobian h lev (mkₐ O (plainSolutionIdeal O d H S)) mk_surjective k (mkₐ O (plainLocalIdeal O D d H)) mk_surjective (mkₐ_ker O _).ge
    (Ideal.quotientMap _ (plainLocalToUniversal O D J n).toRingHom le) (fun _ => rfl) (factorₐ O l) (factor_surjective l) (FractionRing (PlainUniversalRing O D J n ⧸ 𝔭)) (P := atP 𝔭) rfl f sep

theorem lift [CommRing B] [Algebra O B] [IsCNL B] [IsDomain B] (κ : Type) [Field κ] [Algebra B κ] [IsFractionRing B κ] (b : PlainUniversalRing O D J n →ₐ[O] B) (ob : Surjective b)
    (P : Pl D J n κ) (eP : P = (uP O D J n).map fun a => algebraMap B κ (b a)) (sep : ∀ v ∈ S.primes, ¬ Wild v → (P.charpoly d (frob v)).Separable)
    (fr : P.Free d H B S (across I)) {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {f : R →ₐ[E.κ] R'} (onto : Surjective f)
    (x : Tay E (PlainUniversalRing O D J n) R') [lx : IsLocalHom x.pt] (e : x.prime = RingHom.ker b) (hx : plainSolutionIdeal O d H S ≤ x.ker)
    {Q : Pl D J n R} (hQ : IsPlainSolution d H E.Λ S Q) (s : Q.Splits d I)
    (r : ∀ g, (prt I 1 (Q.r g)).map f = prt I 1 (x.sol.r g)) (j : ∀ v, (prt I 1 (Q.j v).y).map f = prt I 1 (x.sol.j v).y)
    {L : Loc D.K n R} (hL : IsPlainLocalData d H E.Λ L Q.l) (t : L.t = Q.t) (c : ∀ v g, prt I 1 (L.c v g).y = prt I 1 (Q.c v g).y)
    (eL : L.map f = x.sol.toLoc) (el : f ∘ Q.l = x.sol.l) :
    ∃ y : Tay E (PlainUniversalRing O D J n) R, y.map f = x ∧ plainSolutionIdeal O d H S ≤ y.ker ∧ y.sol.toLoc = L ∧ y.sol.l = Q.l ∧
      (∀ g, ∃ a, prt I 1 (y.sol.r g) = prt I a (Q.r g)) ∧ ∀ v, ∃ a, prt I 1 (y.sol.j v).y = prt I a (Q.j v).y := by
  have ok := h.toOk
  obtain ⟨k, cx⟩ := exists_arithmeticComplexes h
  have : IsLocalHom b := ⟨(IsLocalHom.of_surjective b.toRingHom ob).1⟩
  have l : plainSolutionIdeal O d H S ≤ x.prime := fun a m => RingHom.mem_ker.2 <| FaithfulSMul.algebraMap_injective E.Λ E.κ <| by
    rw [← x.res, RingHom.mem_ker.1 (hx m), map_zero, map_zero]
  have fB := fine_of_le h cx b (l.trans e.le)
  obtain ⟨φ, eφ⟩ : ∃ φ : B →+* E.Λ, ∀ a, φ (b a) = x.pt a :=
    ⟨b.toRingHom.liftOfSurjective ob ⟨x.pt.toRingHom, e.ge⟩, fun a => b.toRingHom.liftOfRightInverse_comp_apply _ _ _ a⟩
  have : IsLocalHom φ := ⟨ob.forall.2 fun a u => (lx.1 a (eφ a ▸ u)).map b⟩
  have inj : Injective ((algebraMap E.Λ E.κ).comp φ) := (FaithfulSMul.algebraMap_injective E.Λ E.κ).comp
    ((injective_iff_map_eq_zero φ).2 (ob.forall.2 fun a z => RingHom.mem_ker.1 (e.le (RingHom.mem_ker.2 (eφ a ▸ z)))))
  have un := isUnobstructedInSubalgebra_of_free (offBlockShape I) ok cx lev fB.pl fB.unr (p_mem b) (F := κ) (fr := by rw [acr_set_eq_across]; subst eP; exact fr) (φ := φ) (inj := inj)
  have e1 : x.sol.map R'.r = ((uP O D J n).map x.pt).map (algebraMap E.Λ E.κ) := congrArg (uP O D J n).map (funext x.res)
  have e2 : ((uP O D J n).map b).map ((algebraMap E.Λ E.κ).comp φ) = x.sol.map R'.r :=
    congrArg (uP O D J n).map (funext fun a => (congrArg (algebraMap E.Λ E.κ) (eφ a)).trans (x.res a).symm)
  have e3 : P.map (IsFractionRing.lift inj : κ →+* E.κ) = x.sol.map R'.r := by
    rw [eP, ← e2]; exact congrArg (uP O D J n).map (funext fun a => IsFractionRing.lift_algebraMap (K := κ) inj (b a))
  have f0 : Fine S H k E.Λ d (x.sol.map R'.r) := by rw [e1]; exact (fine_of_le h cx x.pt l).map ok (Algebra.ofId E.Λ E.κ)
  have hX := (h.jet_iff x).1 hx
  generalize eX : x.sol = X at *
  generalize (uP O D J n).map b = PB at *
  have sL : Split d I L.t Q.l := t ▸ split s
  have sX : Split d I X.t X.l := by rw [← eL, ← el]; exact sL.map f.toRingHom
  have s0 : Split d I (X.map R'.r).t (X.map R'.r).l := sX.map R'.r.toRingHom
  rw [← e2] at s0
  have res {y : Mat n R} {z} (e : (prt I 1 y).map f = prt I 1 z) : prt I 1 (y.map R.r) = prt I 1 (z.map R'.r) :=
    (map_partMatrix R.r.toRingHom).symm.trans (.trans (by rw [← e]; exact Matrix.ext fun _ _ => (Lat.r_map f _).symm) (map_partMatrix R'.r.toRingHom))
  have fQ := f0.of_parts ok cx hQ (split s) (show _ = R'.r ∘ X.t by rw [← eL, ← t]; exact funext fun _ => (Lat.r_map f _).symm)
    (show _ = R'.r ∘ X.l by rw [← el]; exact funext fun _ => (Lat.r_map f _).symm) (fun g => res (r g)) fun v => res (j v)
  obtain ⟨Y, dn⟩ := Task.solve (I := I) (X := X) ok cx (two_unit D (p_mem x.pt)) lev
    (e2 ▸ un (Split.normal (fun i m k a b => (map_eq_zero_iff _ inj).1 ((map_scaledStructureConst₂ _ i m k).symm.trans (s0 i m k a b))) ok))
    (fun v a b => by have := (sep v a b).map (f := (IsFractionRing.lift inj : κ →+* E.κ)); rw [Pl.charpoly, TwistedMatrixFreeness.map_charpoly] at this; rw [← e3]; exact this) onto
    ⟨f0.of_res ok cx hX, fQ, hL, t.symm, eL, el, fun v g => sL.near ok (c v g) (t ▸ hQ.unit_c v g),
      fun g => have e := (map_partMatrix f.toRingHom).symm.trans (r g); sX.near ok e.symm (sX.unit ok e (hX.unit_r ok g)),
      fun v => have e := (map_partMatrix f.toRingHom).symm.trans (j v); sX.near ok e.symm (sX.unit ok e ((f0.of_res ok cx hX).unit v))⟩ sL
  obtain ⟨y, ⟨pt, eY⟩, -⟩ := h.exists_jet x.pt dn.pl (by rw [← map_res f, dn.map, e1])
  have : IsLocalHom y.pt := pt ▸ lx
  rw [← dn.eL, ← dn.el] at sL
  refine ⟨y, (h.exists_jet x.pt hX e1).unique ⟨pt, (congrArg (Pl.map f) eY).trans dn.map⟩ ⟨rfl, eX⟩, ?_⟩
  rw [h.jet_iff, eY]
  exact ⟨dn.pl, dn.eL, dn.el, fun g => sL.of_near ok (dn.r g), fun v => sL.of_near ok (dn.j v)⟩

end ArtinAllFields.EF.LocalAtP.Smo
