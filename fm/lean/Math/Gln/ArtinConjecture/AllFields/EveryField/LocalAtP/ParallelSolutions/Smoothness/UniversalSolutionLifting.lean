import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.SmallExtensionLifting
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {k : LimitField p} {O Λ B R U L J σ : Type} [CommRing Λ] [CommRing B]
  [CommRing R] [CommRing U] [CommRing L] [Fintype J] {d : Exp J n} [CommRing O] [IsCNL B] [IsCNL U] [IsCNL L]

theorem exists_arithmeticComplexes (h : Std D d H) : ∃ k, IsHomomorphismSubgroupPair D H k := h.grp.elim (fun e => ⟨_, .inl ⟨e, rfl⟩⟩) fun e => ⟨_, .inr ⟨e, rfl⟩⟩

theorem dvd_of_res (hp : (p : B) ∈ maximalIdeal B) (m : ℕ) (h : (m : ResidueField B) = 0) : p ∣ m :=
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using (residue_eq_zero_iff _).2 hp)
  (CharP.cast_eq_zero_iff _ p m).1 h

theorem two_unit (D : Setting p) (hp : (p : B) ∈ maximalIdeal B) : IsUnit (2 : B) := by
  by_contra h
  exact D.K.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (dvd_of_res hp 2 ((residue_eq_zero_iff (2 : B)).2 h)))

theorem ser_ext [IsCNL O] (f g : Ser O σ →+* B) (l : IsLocalHom f) (c : ∀ a : O, g (algebraMap _ _ a) = f (algebraMap _ _ a))
    (x : ∀ i, g (Ser.X O i) = f (Ser.X O i)) (a) : g a = f a := by
  let _ := (f.comp (algebraMap O _)).toAlgebra
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => by simpa using (l.1 _ u).map (Ser.const O)⟩
  let F : Ser O σ →ₐ[O] B := ⟨f, fun _ => rfl⟩
  let G : Ser O σ →ₐ[O] B := ⟨g, c⟩
  have lF : IsLocalHom F := ⟨l.1⟩
  have : IsLocalHom G := (Ser.isLocalHom_iff G).2 fun i => show g _ ∈ _ from x i ▸ (Ser.isLocalHom_iff F).1 lF i
  exact DFunLike.congr_fun (Ser.hom_ext G F x) a

variable [IsScal p O] [Algebra O B] [Algebra O U] [Algebra O L]

theorem p_mem (f : Ser O σ →ₐ[O] B) [l : IsLocalHom f] : (p : B) ∈ maximalIdeal B :=
  fun u => IsScal.p_mem (O := O) (by simpa using (l.1 p (by simpa using u)).map (Ser.const O))

theorem fine_of_le (h : Std D d H) (cx : IsHomomorphismSubgroupPair D H k) (f : PlainUniversalRing O D J n →ₐ[O] B) [IsLocalHom f] (l : plainSolutionIdeal O d H S ≤ RingHom.ker f) :
    Fine S H k B d ((uP O D J n).map f) := by
  have s := (h.plainSolutionIdeal_le f).1 l
  have m := Pl.uP_mem f
  generalize (uP O D J n).map f = P at *
  refine ⟨s, (h.toOk.units m).j, cx.unr s h.toOk (residue B) (dvd_of_res (p_mem f)) fun g _ => ?_⟩
  rw [show (P.r g).map (residue B) = (1 : Mat n B).map (residue B) from Matrix.ext fun i k => Ideal.Quotient.eq.2 (m (.inr (.inr (g, i, k))))]
  simp

theorem plainLocalToUniversal_X (i) : plainLocalToUniversal O D J n (Ser.X O i) = Sum.elim (uP O D J n).toLoc.co (uP O D J n).l i :=
  Ser.ev_X (by rintro (i | i); exacts [Pl.uP_mem' (.inl (.loc i)), Pl.uP_mem' (.inr (.inl i))]) i

theorem map_uQ_eq_uP_toLoc : (uQ O D J n).map (plainLocalToUniversal O D J n) = (uP O D J n).toLoc := by
  rw [uQ, Rep.loc_map_of]; simp only [plainLocalToUniversal_X]; exact Rep.loc_of_co _

theorem plainLocalIdeal_le (h : Std D d H) (f : PlainUniversalRing O D J n →ₐ[O] B) [lf : IsLocalHom f] (l : plainSolutionIdeal O d H S ≤ RingHom.ker f) :
    plainLocalIdeal O D d H ≤ RingHom.ker (f.comp (plainLocalToUniversal O D J n)) := by
  have : IsLocalHom (f.comp (plainLocalToUniversal O D J n)) := ⟨fun a u => (lf.1 _ u).of_map (plainLocalToUniversal O D J n) a⟩
  have s := ((h.plainSolutionIdeal_le f).1 l).toIsPlainLocalData
  rw [show ((uP O D J n).map f).toLoc = _ from congrArg (Loc.map f) map_uQ_eq_uP_toLoc.symm] at s
  rw [h.plainLocalIdeal_le]; simp only [AlgHom.comp_apply, plainLocalToUniversal_X]; exact s

variable (S H k Λ) in
theorem exists_trivial [Algebra Λ R] (ok : d.Ok) (t : Fin n → R) (l : J → R) :
    ∃ Q : Pl D J n R, Fine S H k Λ d Q ∧ Q.t = t ∧ Q.l = l ∧ (∀ v g, (Q.c v g).y = 1) ∧ (∀ g, Q.r g = 1) ∧ ∀ v, (Q.j v).y = 1 := by
  refine ⟨⟨⟨⟨⟨0, 1⟩, t, fun _ _ => ⟨1, 0⟩⟩, fun _ => ⟨1, 0⟩, 0, fun _ => ⟨1, 0⟩⟩, l, 1⟩, ⟨?_, fun _ => ok.unit_one, fun _ _ => rfl⟩, by simp⟩
  constructor; constructor
  all_goals simp [Pl.mul, ok.one_mul, ok.star_one, IsCont.const]

theorem jacobian (h : Std D d H) (lev : D.IsLevel A.set S) (u : PlainUniversalRing O D J n →ₐ[O] U) (ou : Surjective u) (ku : RingHom.ker u = plainSolutionIdeal O d H S)
    (w : PlainLocalUniversalRing O D J n →ₐ[O] L) (ow : Surjective w) (kw : plainLocalIdeal O D d H ≤ RingHom.ker w) (g : L →+* U) (gw : ∀ a, g (w a) = u (plainLocalToUniversal O D J n a))
    (φ : U →ₐ[O] B) (oφ : Surjective φ) [IsDomain B] (κ : Type) [Field κ] [Algebra B κ] [IsFractionRing B κ] {P : Pl D J n κ}
    (eP : P = (uP O D J n).map fun a => algebraMap B κ (φ (u a))) (fr : P.Free d H B S .univ)
    (sep : ∀ v ∈ S.primes, ¬ Wild v → (P.charpoly d (frob v)).Separable) : Jacobian g (RingHom.ker φ.toRingHom) := by
  subst eP
  have ok := h.toOk
  obtain ⟨k, cx⟩ := exists_arithmeticComplexes h
  obtain ⟨N, eN⟩ : ∃ N : Shape n, ∀ (R : Type) [CommRing R], N.set R = .univ :=
    ⟨⟨Fin (n + 1) × Fin (n + 1), fun i k => some (i, k), Prod.fst, Prod.snd, fun _ => rfl⟩, fun R _ => Set.eq_univ_of_forall fun m => ⟨fun a => m a.1 a.2, rfl⟩⟩
  have nm {R : Type} [CommRing R] {t : Fin n → R} {l} : N.Normal d t l := by constructor <;> simp [eN]
  have near {R : Type} [CommRing R] {t : Fin n → R} {l x} : Near d N t l x 1 := ⟨x, by simp [eN], ok.mul_one.symm⟩
  have lu : IsLocalHom u := ⟨(IsLocalHom.of_surjective u.toRingHom ou).1⟩
  have lw : IsLocalHom w := ⟨(IsLocalHom.of_surjective w.toRingHom ow).1⟩
  have : IsLocalHom (φ.comp u) := ⟨(IsLocalHom.of_surjective (φ.comp u).toRingHom (oφ.comp ou)).1⟩
  have gO (a : O) : g (algebraMap _ _ a) = algebraMap _ _ a := by simpa using gw (algebraMap _ _ a)
  have fU := fine_of_le h cx u ku.ge
  have fB := fine_of_le (S := S) h cx (φ.comp u) fun a m => by simp [RingHom.mem_ker.1 (ku.ge m)]
  have un := isUnobstructedInSubalgebra_of_free (κ := κ) N ok cx lev fB.pl fB.unr (p_mem (φ.comp u)) nm κ (by rw [eN]; exact fr) (.id B) (IsFractionRing.injective B κ)
  refine EF.Smo.jacobian_of_lift (κ := κ) (ou.forall.2 fun a => ⟨algebraMap _ _ (Ser.const O a), fun h => Ser.sub_const_mem_max a (lu.1 _ (by rwa [map_sub, u.commutes, ← gO]))⟩)
    oφ fun Λ R _ _ _ _ _ j f ε o ej sm => ?_
  have lj : IsLocalHom j := ⟨ow.forall.2 fun a h => ((lu.1 _ (by rw [← gw, ← ej]; exact h.map _)).of_map (plainLocalToUniversal O D J n) a).map w⟩
  let i := (algebraMap Λ R).comp j
  have fi (a) : f (i (w a)) = u (plainLocalToUniversal O D J n a) := (sm.alg _).trans ((ej _).trans (gw a))
  have hL := ((h.plainLocalIdeal_le w).1 kw).map (Λ' := Λ) ok i fun c => (c.localHom j).map (Algebra.linearMap Λ R)
  obtain ⟨Q, fQ, t, l, c1, r1, j1⟩ := exists_trivial S H k Λ ok (((uQ O D J n).map w).map i).t (i ∘ fun a => w (Ser.X O (.inr a)))
  have T : Task S H k Λ d N f ((uP O D J n).map u) Q (((uQ O D J n).map w).map i) :=
    ⟨⟨fU.pl.map (Λ' := Λ) ok (.id U) (EF.Smo.cont_of_onto o).1 fU.unit, fU.unit, fU.unr⟩, fQ, l ▸ hL, t,
      (congrArg (uQ O D J n).map (funext fi)).trans (congrArg (Loc.map u) map_uQ_eq_uP_toLoc), l ▸ funext fun a => (fi _).trans (congrArg u (plainLocalToUniversal_X _)),
      by simp only [c1, near, implies_true], fun g => by simp [r1, near], fun v => by simp [j1, near]⟩
  obtain ⟨Y, y⟩ := T.step ok cx lev (two_unit D (p_mem (φ.comp u)))
    ((IsLocalHom.of_surjective _ o).1 2 (by rw [map_ofNat]; exact two_unit D (p_mem u))) sm nm un sep
  obtain ⟨C, fin, _, lC, uC, mC⟩ := sm.exists_sub o y.pl.fg
  obtain ⟨_, eO⟩ : ∃ _ : Algebra O C, ∀ a, algebraMap O C a = algebraMap Λ C (j (algebraMap O L a)) :=
    ⟨((algebraMap Λ C).comp (j.comp (algebraMap O L))).toAlgebra, fun _ => rfl⟩
  have : IsLocalHom (algebraMap O C) := ⟨fun a h => by rw [eO, ← w.commutes] at h; simpa using (lw.1 _ (lj.1 _ (lC.1 _ h))).map (Ser.const O)⟩
  obtain ⟨Z, eZ⟩ : ∃ Z : Pl D J n C, Z.map C.val = Y := ⟨.of fun a => ⟨Y.co a, mC _ (Submodule.subset_span ⟨a, rfl⟩)⟩, (Pl.map_of _ _).trans Y.of_co⟩
  have fZ (a) : f (C.val (Z.co a)) = u (Ser.X O a) := by rw [← Pl.co_map C.val, eZ, ← Pl.co_map f, y.map, Pl.co_map, uP, Pl.co_of]
  have mZ (a) : Z.co a ∈ maximalIdeal C := fun h => Ser.X_mem (O := O) a (lu.1 _ (fZ a ▸ (h.map C.val).map f))
  have zX (a) : Z.hom O (Ser.X O a) = Z.co a := Ser.ev_X mZ a
  have ez := Pl.map_hom (O := O) mZ
  generalize Z.hom O = z at zX ez
  have : IsLocalHom z := (Ser.isLocalHom_iff z).2 fun a => zX a ▸ mZ a
  have kz : plainSolutionIdeal O d H S ≤ RingHom.ker z := by
    rw [h.plainSolutionIdeal_le, ez]
    exact .of_maps (A := fun _ : Unit => Λ) ok (fun _ => C.val.toRingHom) (fun e => Subtype.ext (e ())) (fun c => EF.Smo.cont_of_sub C (c ())) (ok.units mZ)
      fun _ => show IsPlainSolution d H Λ S (Z.map C.val) from eZ ▸ y.pl
  obtain ⟨s, es⟩ : ∃ s : U →+* C, ∀ a, s (u a) = z a :=
    ⟨u.toRingHom.liftOfSurjective ou ⟨z.toRingHom, ku.le.trans kz⟩, fun a => u.toRingHom.liftOfRightInverse_comp_apply _ _ _ a⟩
  refine ⟨C.val.toRingHom.comp s, C.toSubmodule, Module.Finite.iff_fg.1 fin, fun a => (s a).2, ou.forall.2 fun a => ?_, ow.forall.2 fun a => ?_⟩
  · rw [RingHom.comp_apply, es]
    exact ser_ext u.toRingHom (f.comp (C.val.toRingHom.comp z.toRingHom)) ⟨lu.1⟩ (fun a => by simp [eO, sm.alg, ej, gO]) (fun a => by simpa [zX] using fZ a) a
  rw [RingHom.comp_apply, gw, es]
  refine congrArg Subtype.val (ser_ext ((algebraMap Λ C).comp (j.comp w.toRingHom)) (z.comp (plainLocalToUniversal O D J n)).toRingHom ⟨fun _ h => lw.1 _ (lj.1 _ (lC.1 _ h))⟩
    (fun a => by simp [eO]) (fun a => Subtype.ext ?_) a)
  show C.val (z (plainLocalToUniversal O D J n _)) = i (w _)
  rw [plainLocalToUniversal_X]
  subst ez eZ
  obtain a | a := a
  · have := congr($(y.eL).co a)
    simpa only [Pl.map_toSol, Sol.map_toLoc, Rep.loc_co_map, uQ, Rep.loc_co_of, Sum.elim_inl] using this
  · exact congrFun (y.el.trans l) a

end ArtinAllFields.EF.LocalAtP.Smo
