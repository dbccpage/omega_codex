import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.PureLift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.Lifts.DirectSummands.SmoothStalks.CommutativeAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.Flag
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.ResiduallyTrivialModel
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
import Gln.ArtinConjecture.AllFields.Lifts.HeckeEigensystems.RamifiedClasses
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Algebra
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgePurity
open IsLocalRing Gal ArtinSoluble.CA Function
open ArtinSoluble (IsCont IsFiniteZpModule)
open EisensteinLadder.FlagFilling (IsDef IsTri HasContinuousEntries ch sd centralTwist₂ res_t)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {O A Z R k : Type} [CommRing O] [CommRing A] [CommRing Z] [CommRing R] [Field k]
  [Algebra A R] {t : Fin n → R}

open Sh.ChartCharacters in
theorem eq_pol {κ} (h : IsUni false κ) {a b : El n R} {α β θ θ'} (ta : IsTri true (unipotentConj t κ a) α θ) (tb : IsTri true (unipotentConj t κ b) β θ') (c : groupLaw₂ t a b = groupLaw₂ t b a)
    (u : ∀ i c, i ≠ c → IsUnit (α i - α c)) {q : Polynomial R} (e : ∀ i, β i = q.eval (α i)) : b.y = pol t a.y q := by
  have k (q) : pol t (unipotentConj t κ a).y q ∈ tri n R true ∧ (∀ i, pol t (unipotentConj t κ a).y q i i = q.eval (α i)) ∧ triangularAlgebraMul t κ (pol t (unipotentConj t κ a).y q) = triangularAlgebraMul t (pol t a.y q) κ := by
    induction q using poly_ind with
    | c r => simpa [orderMul_smul, smul_orderMul] using Submodule.smul_mem _ r (EisensteinLadder.FlagFilling.uni_one (n := n) (R := R) (up := true)).1
    | add q r x y => simpa [orderMul_add, add_orderMul, x.2, y.2] using add_mem x.1 y.1
    | x q x =>
      simp only [pol_mul, pol_X, triangularAlgebraMul_mem_triangular t ta.1 x.1, x.2.1, ta.2, Polynomial.eval_mul, Polynomial.eval_X, implies_true, true_and]
      rw [← orderMul_assoc, mul_uconj h, orderMul_assoc, x.2.2, orderMul_assoc]
  have c : Commute (Ot.of t (unipotentConj t κ a).y) (Ot.of t (unipotentConj t κ b).y) := congrArg El.y (show groupLaw₂ t (unipotentConj t κ a) (unipotentConj t κ b) = groupLaw₂ t (unipotentConj t κ b) (unipotentConj t κ a) by
    rw [← h.uconj_gmul_distrib, c, h.uconj_gmul_distrib])
  have c' := (Commute.all Polynomial.X q).map (Polynomial.aeval (Ot.of t (unipotentConj t κ a).y))
  rw [Polynomial.aeval_X] at c'
  have := sub_eq_zero.1 (zero_of_comm (t := t) (m := (unipotentConj t κ b).y - pol t (unipotentConj t κ a).y q) ta.1 (by simpa only [ta.2] using u) (c.sub_right c') fun i l le => sub_eq_zero.2 (by
    obtain rfl | lt := le.eq_or_lt
    · exact (tb.2 l).trans ((e l).trans ((k q).2.1 l).symm)
    · exact (tb.1 i l lt).trans ((k q).1 i l lt).symm))
  exact (unit_uni (t := t) h).mul_right_cancel (show triangularAlgebraMul t b.y κ = triangularAlgebraMul t (pol t a.y q) κ by rw [← mul_uconj h, this, (k q).2.2])

variable (A) in
structure Hom {G : Type} [Group G] [TopologicalSpace G] (t : Fin n → R) (x : G → El n R) : Prop where
  one : x 1 = 1
  mul : ∀ g h, x (g * h) = groupLaw₂ t (x g) (x h)
  cont : ∀ a : ElementCoordinate n, IsCont A fun g => a.val (x g)

variable (S) in
structure IsFlaggedSolution (P : Sol F n R) : Prop where
  w : P.w = 0
  tri : ∀ v g, (P.c v g).y ∈ tri n R (up v.1)
  diag : ∀ v g i, (P.c v g).y i i = P.δ v g i
  η_zero : ∀ v : TamePrime F, v.1 ∉ S.primes → P.η v = 0
  frame : ∀ (v : WildPrime F) (g : Dec v.1), groupLaw₂ P.t (P.x g) (P.j v) = groupLaw₂ P.t (P.j v) (P.c v g)

variable (S A) in
structure Ok (P : Sol F n R) : Prop extends IsFlaggedSolution S P where
  rep : Hom A P.t P.x
  comp : ∀ v, Hom A P.t (P.c v)
  tors : ∀ (v : WildPrime F) (g : Dec v.1), ↑g ∈ Tors v.1 → (∀ i, P.δ v g i = 1) ∧ ∀ j, (P.c v g).e j = 0
  unr : ∀ g ∈ ArtinSoluble.inertiaOff F.G S.set, P.x g = 1
  chart : ∀ v : TamePrime F, (P.x (tau v.1)).y = 1 + orderPolyShift P.t (P.η v) (P.x (frob v.1)).y

variable [IsCNL A]

theorem cont_of [IsCNL Z] [Algebra Z R] (a : A →+* Z) [IsLocalHom a] (e : ∀ x, algebraMap A R x = algebraMap Z R (a x)) {G : Type} [TopologicalSpace G] (f : G → R) (h : IsCont A f) : IsCont Z f := by
  let := a.toAlgebra
  have : IsScalarTower A Z R := .of_algebraMap_eq e
  exact h.extend (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit a)

theorem Ok.isSol [IsCNL Z] [Algebra A Z] [IsLocalHom (algebraMap A Z)] (f : Z →ₐ[A] R) (inj : Injective f.toRingHom) {P : Sol F n Z} (h : Ok S A (P.map f.toRingHom)) : IsSol S P := by
  have I : Injective (El.map (n := n) f.toRingHom) := fun _ _ e => El.ext (Matrix.map_injective inj (congrArg El.y e)) (inj.comp_left (congrArg El.e e))
  have hom {G : Type} [Group G] [TopologicalSpace G] (x : G → El n Z) (h : Hom A (f.toRingHom ∘ P.t) fun g => (x g).map f.toRingHom) : IsHom P.t x :=
    ⟨I (h.one.trans (El.map_one _).symm), fun a b => I ((h.mul a b).trans (map_groupMul ..).symm), fun a =>
      cont_of (algebraMap A Z) (fun _ => rfl) _ (ArtinSoluble.IsCont.of_injective (h := fun g => a.val (x g)) f.toLinearMap inj (by have := h.cont a; simp only [Rep.val_map] at this; exact this))⟩
  have c (v) := hom (P.c v) (h.comp v)
  have tr (v g) : (P.c v g).y ∈ Gal.tri n Z (up v.1) := fun i l o => inj ((h.tri v g i l o).trans (map_zero _).symm)
  have dg (v g i) : (P.c v g).y i i = P.δ v g i := inj (h.diag v g i)
  have t₁ (v g m i) : P.δ v g i = 1 := inj (((h.tors v g m).1 i).trans (map_one _).symm)
  have t₂ (v g m j) : (P.c v g).e j = 0 := inj (((h.tors v g m).2 j).trans (map_zero _).symm)
  refine ⟨⟨fun v i => ⟨fun a b => ?_, ?_, fun g m => t₁ v g m i⟩, c, fun v g m => ⟨?_, fun j => by simp [El.a, minor_tri _ (tr v g), dg, t₁ v g m, t₂ v g m]⟩⟩, hom P.x h.rep,
    fun g m => I ((h.unr g m).trans (El.map_one _).symm), fun v => Matrix.map_injective inj ((h.chart v).trans ?_),
    fun v m => funext fun i => inj ((congrFun (h.η_zero v m) i).trans (map_zero _).symm), fun v g => I ((map_groupMul ..).trans ((h.frame v g).trans (map_groupMul ..).symm))⟩
  · simp only [← dg, (c v).mul, groupMul_y_eq_algebraMul, (triangularAlgebraMul_mem_triangular _ (tr v a) (tr v b)).2]
  · simpa [ElementCoordinate.val, dg] using ((c v).cont (.y i i)).add (.const 1)
  · simp [Matrix.det_eq_sign_charpoly_coeff, charpoly_tri _ (tr v g), dg, t₁ v g m, Polynomial.coeff_zero_eq_eval_zero, ← mul_pow]
  · dsimp only; rw [Matrix.map_add _ (map_add _), map_orderPolyShift, Matrix.map_one _ (map_zero _) (map_one _)]; rfl

theorem Ok.fg {P : Sol F n R} (h : Ok S A P) : (Submodule.span A (Set.range P.co)).FG := by
  have c {G : Type} [TopologicalSpace G] {f : G → R} : IsCont A f → ∀ᶠ s : Finset R in .atTop, ∀ g, f g ∈ Submodule.span A (s : Set R) := fun ⟨_, ⟨s, e⟩, m, _⟩ =>
    (Filter.eventually_ge_atTop s).mono fun _ l g => Submodule.span_mono l (e.ge (m g))
  have o (r : R) := (c (G := Unit) (.const r)).mono fun _ h => h ()
  have all {ι : Type} [Finite ι] {Φ : ι → Finset R → Prop} := (Filter.eventually_all (l := .atTop) (p := Φ)).2
  obtain ⟨s, t, c, x, j, η⟩ := ((all fun j => o (P.t j)).and <| (all fun v => all fun a => c ((h.comp v).cont a)).and <| (all fun a => c (h.rep.cont a)).and <|
    (all fun v => all fun a : ElementCoordinate n => o (a.val (P.j v))).and <|
      (S.finite_primes.preimage (f := (Subtype.val : TamePrime F → _)) Subtype.val_injective.injOn).eventually_all.2 fun v _ => all fun i => o (P.η v i)).exists
  refine Submodule.FG.of_le ⟨s, rfl⟩ (Submodule.span_le.2 (Set.range_subset_iff.2 ?_))
  rintro (((_ | ⟨v, g, i⟩) | _ | _) | _ | ⟨v, i⟩ | _) <;> simp only [Sol.co, Loc.co, Par.co, SetLike.mem_coe, t, c, x, j, h.w, zero_mem]
  · simpa [ElementCoordinate.val, h.diag] using c v (.y i i) g
  · by_cases m : v.1 ∈ S.primes
    exacts [η v (S.mem_primes.1 m) i, by simp [h.η_zero v m]]

variable [IsLocalRing R] [IsArtinianRing R]

theorem Ok.exists_point [IsScal p O] [IsCNL Z] {P : Sol F n R} (h : Ok S A P) (o : O →+* A) (a : A →+* Z) (j : 𝒰 O F n →+* Z) [lj : IsLocalHom j] (ζ : Z →+* ResidueField R)
    (eo : ∀ c, a (o c) = j (algebraMap O _ c)) (ea : ∀ x, residue R (algebraMap A R x) = ζ (a x)) (cov : ∀ r, ∃ x, a x = j r) (e : P.map (residue R) = (uS O F n).map (ζ.comp j)) :
    ∃ f : 𝒰 O F n →+* R, (∀ c, f (algebraMap O _ c) = algebraMap A R (o c)) ∧ (uS O F n).map f = P ∧ (residue R).comp f = ζ.comp j ∧ sols O n S ≤ RingHom.ker f := by
  replace e (c) : residue R (P.co c) = ζ.comp j (Ser.X O c) := by simpa only [Rep.sol_co_map, uS, Rep.sol_co_of] using congrArg (·.co c) e
  obtain ⟨s, hs⟩ := h.fg
  let C : Subalgebra A R := .comap (IsScalarTower.toAlgHom A R (ResidueField R)) ⊥
  have mem (r) : r ∈ C ↔ ∃ x, residue R (algebraMap A R x) = residue R r := (Subalgebra.mem_comap ..).trans Algebra.mem_bot
  have nil (r) (m : r ∈ C) : ∃ x, IsNilpotent (r - algebraMap A R x) := ((mem r).1 m).imp fun _ e => EisensteinLadder.PowerSumMasses.ResiduallyTrivialModel.nil_of_mem (Ideal.Quotient.eq.1 e.symm)
  have sub (B : Subalgebra A R) : (s : Set R) ⊆ B ↔ ∀ c, P.co c ∈ B := by
    rw [← B.coe_toSubmodule, ← Submodule.span_le, hs, Submodule.span_le]; exact Set.range_subset_iff
  have sC := (sub C).2 fun c => (mem _).2 ((cov (Ser.X O c)).imp fun x k => by rw [ea, e, k]; rfl)
  obtain ⟨B, _, _, ι, _, inj, le, ent⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (ι : B →ₐ[A] R), Module.Finite A B ∧ Injective ι ∧ (∀ b, ι b ∈ C) ∧ ∀ c, ∃ b, ι b = P.co c := by
    refine ⟨Algebra.adjoin A (s : Set R), _, _, Subalgebra.val _, Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun r m => ?_, Subtype.val_injective,
      fun b => Algebra.adjoin_le sC b.2, fun c => ⟨⟨_, (sub _).1 Algebra.subset_adjoin c⟩, rfl⟩⟩
    obtain ⟨x, k, z⟩ := nil r (sC m)
    simpa using (show IsIntegral A (r - algebraMap A R x) from ⟨_, Polynomial.monic_X_pow k, by simpa using z⟩).add (isIntegral_algebraMap (x := x))
  have := ι.toRingHom.domain_nontrivial
  obtain ⟨_, _⟩ := EisensteinLadder.PowerSumMasses.ResiduallyTrivialModel.local_of_nil (A := A) (B := B) fun b => (nil _ (le b)).imp fun x m => (IsNilpotent.map_iff inj).1 (by simpa using m)
  choose co hco using ent
  obtain ⟨Y, _, _, π, β, lπ, k, k'⟩ : ∃ (Y : Type) (_ : CommRing Y) (_ : IsCNL Y) (π : Z →+* Y) (β : B →+* Y), IsLocalHom π ∧
      (∀ b z, residue R (ι b) = ζ z → β b = π z) ∧ ∀ b z, β b = π z → residue R (ι b) = ζ z :=
    ⟨ζ.range, _, isCNL_of_surjective_of_nontrivial _ ζ.rangeRestrict_surjective, ζ.rangeRestrict,
      ((residue R).comp ι.toRingHom).codRestrict _ fun b => ((mem _).1 (le b)).elim fun x k => ⟨a x, (ea x).symm.trans k⟩, ζ.rangeRestrict_surjective.isLocalHom, 
      fun _ _ e => Subtype.ext e, fun _ _ => congrArg Subtype.val⟩
  let := ((algebraMap A B).comp o).toAlgebra
  let := ((π.comp j).comp (algebraMap O _)).toAlgebra
  have kc (c) : β (algebraMap O B c) = π (j (algebraMap O _ c)) := k _ _ (by rw [← eo, ← ea, ← ι.commutes]; rfl)
  have kx (c) : β (co c) = π (j (Ser.X O c)) := k _ _ (by rw [hco, e]; rfl)
  have lY : IsLocalHom (algebraMap O Y) := ⟨fun c u => (AnalyticLocalRing.loc (O := O) (B := 𝒰 O F n)).1 c (lj.1 _ (lπ.1 _ u))⟩
  have : IsLocalHom (algebraMap O B) := ⟨fun c u => lY.1 c (by have := u.map β; rwa [kc] at this)⟩
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) co fun c (u : IsUnit _) => Ser.X_mem c (lj.1 _ (lπ.1 _ (kx c ▸ u.map β)))
  let g : 𝒰 O F n →ₐ[O] Y := ⟨π.comp j, fun _ => rfl⟩
  have lg : IsLocalHom g := ⟨fun _ u => lj.1 _ (lπ.1 _ u)⟩
  have eq (r) : g r = β (f r) := AlgHom.congr_fun (Ser.hom_ext g (AlgHom.comp ⟨β, kc⟩ f) fun c => ((congrArg β (hf c)).trans (kx c)).symm) r
  have : IsLocalHom f := ⟨fun r u => lg.1 r (eq r ▸ u.map β)⟩
  have eP : ((uS O F n).map f).map ι.toRingHom = P := by
    rw [uS, Rep.sol_map_of, Rep.sol_map_of]; exact (congrArg Sol.of (funext fun c => (congrArg ι (hf c)).trans (hco c))).trans (Rep.sol_of_co P)
  exact ⟨ι.toRingHom.comp f.toRingHom, fun c => (congrArg ι (f.commutes c)).trans (ι.commutes _), eP, RingHom.ext fun r => k' _ _ (eq r).symm, 
    fun _ m => (congrArg ι ((sols_le_ker f).2 (Ok.isSol ι inj (eP ▸ h)) m)).trans (map_zero ι)⟩

theorem exists_sol [IsCoef p O] {x : ArtinAllFields.Pt O (S.Tor (n + 1)) R} {γ D} (h : IsDef A x γ D) (ap : Apart (x.map (residue R))) {Q : Sol F n (ResidueField R)} (fl : IsFlaggedSolution S Q) (t0 : Q.t = 0)
    (un : ∀ v, IsUnit (Ot.of Q.t (Q.j v).y)) (ex : ∀ g, (D.x g).map (residue R) = Q.x g) (eδ : ∀ v g i, Q.δ v g i = residue R (ch x i (S.loc v.1.place g.1)))
    (η : ∀ v : TamePrime F, v.1 ∈ S.primes → Fin (n + 1) → R) (eη : ∀ v m i, residue R (η v m i) = Q.η v i)
    (u : ∀ v : TamePrime F, v.1 ∈ S.primes → ∀ i c, i ≠ c → IsUnit (ch x i (S.loc v.1.place (frob v.1)) - ch x c (S.loc v.1.place (frob v.1))))
    (ct : ∀ v m i, ch x i (S.loc v.1.place (tau v.1)) = 1 + ∑ l, η v m l * (ch x i (S.loc v.1.place (frob v.1)) - 1) ^ l.1) :
    ∃ P, Ok S A P ∧ P.map (residue R) = Q ∧ (∀ v g i, P.δ v g i = ch x i (S.loc v.1.place g.1)) ∧ ∀ v m, P.η v = η v m ∧
      (toMat P.t (P.x (frob v.1)).y).charpoly = ∏ i, (.X - .C (ch x i (S.loc v.1.place (frob v.1)))) := by
  classical
  have et := (res_t h.t_mem).trans t0.symm
  have sw (v : WildPrime F) : sd v.1 = up v.1 := if_pos v.2
  have tame (v : TamePrime F) (m : v.1 ∈ S.primes) := And.intro (h.uni ⟨_, m⟩) (h.loc ⟨_, m⟩)
  simp only [show ∀ v : TamePrime F, sd v.1 = true from fun v => if_neg v.2] at tame
  choose U V uv vu eU tr using fun v : WildPrime F => exists_frame h ap ⟨v.1, S.mem_primes.2 (S.isLevel.2 v.2)⟩ (J := Q.j v) (by rw [et]; exact un v) (c := Q.c v)
    (fun g => by rw [et, ex, fl.frame]) (by rw [sw]; exact fl.tri v) fun g i => (fl.diag v g i).trans (eδ v g i)
  simp only [sw] at tr
  have co {ρ : F.G → El n R} (c : HasContinuousEntries A ρ) (a : ElementCoordinate n) : IsCont A fun g => a.val (ρ g) := by cases a; exacts [(c.y _ _).sub (.const _), c.e _]
  refine ⟨⟨⟨⟨0, fun v g i => ch x i (S.loc v.1.place g.1)⟩, D.t, fun v g => groupLaw₂ D.t (V v) (groupLaw₂ D.t (D.x g) (U v))⟩, D.x, fun v => if m : v.1 ∈ S.primes then η v m else 0, U⟩,
    ⟨⟨rfl, fun v g => (tr v g g.2).1, fun v g => (tr v g g.2).2, fun v m => dif_neg m, fun v g => ?_⟩, ⟨h.one, h.mul, co h.cont⟩,
      fun v => ⟨by simp [h.one, vu], fun a b => ?_, fun a => (co (.hasContinuousEntries_gmul (.const _) (h.cont.hasContinuousEntries_gmul (.const _) _) _) a).comp continuous_subtype_val⟩, fun v g m => ?_, h.unr, fun v => ?_⟩,
    ?_, fun _ _ _ => rfl, fun v m => ⟨dif_pos m, ?_⟩⟩
  · simp only [← groupMul_assoc _ (U v), uv, one_groupMul]
  · simp only [Subgroup.coe_mul, h.mul, groupMul_assoc]; rw [← groupMul_assoc _ (U v), uv, one_groupMul]
  · have : IsOfFinOrder (S.loc v.1.place g.1) := ArtinAllFields.GaloisLifts.FlatEigensystems.RamifiedClasses.loc_tors m
    exact ⟨h.x_tors _ this, fun j => ((tr v g g.2).e j).trans (by rw [h.θ_tors _ this, mul_zero])⟩
  · dsimp only
    split_ifs with m
    · have dp : Deep v.1 := (h.seed.deep _ (S.mem_primes.1 m)).resolve_left v.2
      rw [eq_pol (q := 1 + ∑ i, η v m i • (.X - 1) ^ i.1) (tame v m).1 ((tame v m).2 _ (frob_mem _)) ((tame v m).2 _ (tau_mem v.2))
        (by rw [← h.mul, ← h.mul, Framed.tau_comm dp]) (u v m) (by simpa [Polynomial.eval_finset_sum] using ct v m)]
      simp [Sh.ChartCharacters.pol, orderPolyShift, opow]
    · simp [h.unr (tau v.1) ⟨v.1.place, mt S.mem_primes.2 m, (isTau_tau v.2).1.1.1⟩, orderPolyShift]
  · refine Sol.ext ((map_zero (residue R)).trans fl.w.symm) (funext₃ fun v g i => (eδ v g i).symm) et (funext₂ fun v g => ?_) (funext ex) (funext₂ fun v i => ?_) (funext eU)
    · show El.map _ (groupLaw₂ ..) = _
      rw [map_groupMul, map_groupMul, ex, eU, et, fl.frame, ← groupMul_assoc, ← eU, ← et, ← map_groupMul, vu, El.map_one, one_groupMul]
    · by_cases m : v.1 ∈ S.primes <;> simp [m, eη, fl.η_zero v]
  · have := (tame v m).2 _ (frob_mem _)
    exact (Sh.ChartCharacters.charpoly_conj (Sh.ChartCharacters.unit_uni (tame v m).1) (h.flag_y _ _).symm).trans (by simp only [charpoly_tri _ this.1, this.2])

theorem et_lift (hp : (p : R) ∈ maximalIdeal R) {f : O →+* Z} (h : PEtale p f) (a : O →+* R) (b : Z →+* _) (e : b.comp f = (residue R).comp a) :
    ∃! g : Z →+* R, g.comp f = a ∧ (residue R).comp g = b :=
  h R _ _ residue_surjective (by rw [ker_residue]; exact (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›) (EisensteinLadder.PowerSumMasses.ResiduallyTrivialModel.nil_of_mem hp) a b e

theorem et_ext (hp : (p : R) ∈ maximalIdeal R) {f : O →+* Z} (h : PEtale p f) {g g' : Z →+* R} (r : ∀ a, residue R (g a) = residue R (g' a)) (e : g.comp f = g'.comp f) : g = g' :=
  (et_lift hp h (g'.comp f) ((residue R).comp g') rfl).unique ⟨e, RingHom.ext r⟩ ⟨rfl, rfl⟩

theorem exists_res [IsLocalRing O] [IsLocalRing Z] (γ : O →+* Z) [IsLocalHom γ] (su : Surjective ((residue Z).comp γ)) (q : O →+* R) [IsLocalHom q] :
    ∃ ρ : Z →+* ResidueField R, IsLocalHom ρ ∧ ∀ a, ρ (γ a) = residue R (q a) :=
  let e := RingEquiv.ofBijective (ResidueField.map γ) ⟨RingHom.injective _, .of_comp (g := residue O) su⟩
  ⟨((ResidueField.map q).comp e.symm.toRingHom).comp (residue Z), inferInstance, fun a => congrArg (ResidueField.map q) (e.symm_apply_apply (residue O a))⟩

theorem root_eq {r : Fin (n + 1) → R} {i a} (u : ∀ c, i ≠ c → IsUnit (r i - r c)) (e : residue R a = residue R (r i)) (z : Polynomial.eval a (∏ i, (.X - .C (r i))) = 0) : a = r i := by
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at z
  rwa [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), IsUnit.mul_left_eq_zero, sub_eq_zero] at z
  exact IsUnit.prod_iff.2 fun c m => .of_map (residue R) _ (by rw [map_sub, e]; exact (u c (Finset.ne_of_mem_erase m).symm).map (residue R))

theorem mem_of_quot [IsLocalRing Z] [IsNoetherianRing Z] {I : Ideal Z} {a : Z}
    (H : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : Z →+* C), Surjective q → I ≤ RingHom.ker q → q a = 0) : a ∈ I := by
  obtain rfl | ne := eq_or_ne I ⊤; · trivial
  obtain ⟨Q, _, _, π, su, rfl⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : Nontrivial Q) (π : Z →+* Q), Surjective π ∧ RingHom.ker π = I :=
    ⟨_, _, Ideal.Quotient.nontrivial_iff.2 ne, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have := IsLocalRing.of_surjective' π su
  have := isNoetherianRing_of_surjective _ _ π su
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Q).ne_top).le (Ideal.mem_iInf.2 fun m => Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  obtain _ | _ := subsingleton_or_nontrivial (Q ⧸ maximalIdeal Q ^ m)
  · exact Subsingleton.elim _ _
  have s := Ideal.Quotient.mk_surjective (I := maximalIdeal Q ^ m)
  have := IsLocalRing.of_surjective' _ s
  have := (isArtinianRing_iff_isNilpotent_maximalIdeal (Q ⧸ maximalIdeal Q ^ m)).2 ⟨m, by rw [← map_maximalIdeal_of_surjective _ s, ← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
  exact H _ ((Ideal.Quotient.mk _).comp π) (s.comp su) fun _ z => congrArg (Ideal.Quotient.mk _) z

theorem is_root (P : Sol F n O) (j : O →+* Z) (φ : Z →+* R) {v} {r : Fin (n + 1) → Z} (e : (P.dat.map j).Q v = ∏ i, (.X - .C (r i - 1))) (i) :
    (toMat (P.map (φ.comp j)).t ((P.map (φ.comp j)).x (frob v.1)).y).charpoly.eval (φ (r i)) = 0 := by
  have : ((P.dat.map j).Q v).eval (r i - 1) = 0 := by rw [e, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [Summands₂.Q_map, Summands₂.Q_dat, ← (Matrix.scalar (Fin (n + 1))).map_one, Matrix.charpoly_sub_scalar] at this
  rw [show toMat (P.map (φ.comp j)).t ((P.map (φ.comp j)).x (frob v.1)).y = (P.mat (frob v.1)).map (φ.comp j) from (map_toMat ..).symm, Matrix.charpoly_map, ← Polynomial.map_map, Polynomial.eval_map_apply, ← φ.map_zero, ← this]
  simp [Polynomial.map_comp]

variable [IsScal p O]

theorem exists_cover {Λ : Type} [CommRing Λ] [IsCNL Λ] [FFinite p Λ] [IsCNL Z] (hp : (p : R) ∈ maximalIdeal R) (c : O →+* Λ) (z : Λ →+* Z) [IsLocalHom z] (j : 𝒰 O F n →+* Z) [lj : IsLocalHom j]
    (k : sols O n S ≤ RingHom.ker j) (ec : ∀ a, z (c a) = j (algebraMap O _ a)) (r : Λ →+* R) (ζ : Z →+* ResidueField R) (e : ∀ a, residue R (r a) = ζ (z a)) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : Algebra A R) (i : Λ →+* A) (a : A →+* Z), IsLocalHom i ∧ IsLocalHom a ∧ (∀ x, algebraMap A R (i x) = r x) ∧ (∀ x, a (i x) = z x) ∧
      (∀ x, residue R (algebraMap A R x) = ζ (a x)) ∧ ∀ r, ∃ x, a x = j r := by
  obtain ⟨Q, _, _, π, j, su, rfl⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : IsCNL Q) (π : 𝒰 O F n →+* Q) (j' : Q →+* Z), Surjective π ∧ j'.comp π = j :=
    ⟨_ ⧸ sols O n S, _, inferInstance, _, Ideal.Quotient.lift _ j k, Ideal.Quotient.mk_surjective, rfl⟩
  have := su.isLocalHom
  have : IsLocalHom j := ⟨su.forall.2 fun _ u => (lj.1 _ u).map π⟩
  obtain ⟨m, q, sq, qC, -⟩ := ArtinAllFields.GaloisLifts.DirectSummands.SmoothStalks.exists_series (r := residue Q) (π.comp (algebraMap O _))
    ((residue_surjective.comp su).forall.2 fun x => ⟨_, (Ideal.Quotient.eq.2 (π.map_sub .. ▸ map_nonunit π _ (Ser.sub_const_mem_max x))).symm⟩)
  have := sq.isLocalHom
  obtain ⟨a, la, aC, aX, -⟩ := NumberedRoots.ps_ex z (fun i => j (q (.X i))) fun i => map_nonunit (j.comp q) _ fun u => by simpa using u.map MvPowerSeries.constantCoeff
  have eq := NumberedRoots.ps_ext (j.comp q) (a.comp (MvPowerSeries.map c)) inferInstance (by simp [aC, qC, ec]) (by simp [aX])
  choose x hx using fun i => residue_surjective (ζ (a (.X i)))
  obtain ⟨g, ⟨g₁, g₂⟩, -⟩ := et_lift hp (.mvPowerSeries p Λ (Fin m)) (MvPolynomial.eval₂Hom r x) (ζ.comp a) (MvPolynomial.ringHom_ext (by simp [aC, e]) (by simp [hx]))
  exact ⟨_, _, {}, g.toAlgebra, MvPowerSeries.C, a, inferInstance, la, fun y => show g _ = _ by simpa using RingHom.congr_fun g₁ (.C y), aC, RingHom.congr_fun g₂,
    fun y => (sq (π y)).elim fun w h => ⟨_, (RingHom.congr_fun eq w).trans (congrArg j h)⟩⟩

theorem unit_j (f : 𝒰 O F n →+* Z) (v) : IsUnit (Ot.of ((uS O F n).map f).t (((uS O F n).map f).j v).y) :=
  (unit_map f).2 (((Ot.isUnit_iff (uS O F n).t).1 (unit_res (m := ((uS O F n).j v).y) (by
    rw [show ((uS O F n).j v).y.map (residue _) = 1 from Matrix.ext fun i l => by
      simp [uS, Sol.of, ElementCoordinate.of, Matrix.one_apply, (residue_eq_zero_iff _).2 (Ser.X_mem (O := O) (σ := SCo F n) _)]]
    exact isUnit_one))).map f)

theorem isFlaggedSolution_map (f : 𝒰 O F n →+* Z) (k : Cond.all O n {} S ≤ RingHom.ker f) : IsFlaggedSolution S ((uS O F n).map f) := by
  have m {r} (h : Cond.Eqn O {} (uS O F n).toLoc r) := k (Ideal.mem_sup_right (Ideal.subset_span h))
  let π := Ideal.Quotient.mkₐ O (sols O n S)
  have : IsLocalHom π := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (sols O n S)) Ideal.Quotient.mk_surjective).1⟩
  have s := (sols_le_ker (S := S) π).1 fun _ => Ideal.Quotient.eq_zero_iff_mem.2
  let g := Ideal.Quotient.lift _ f (le_sup_left.trans k)
  exact ⟨m .w, fun v g i l o => m (.tri v g i l o), fun v g i => (RingHom.sub_mem_ker_iff f).1 (m (.chr v g i)),
    fun v h => funext fun i => (congrArg g (congrFun (s.η_zero v h) i)).trans g.map_zero, fun v x => by
      have := congrArg (El.map g) (s.frame v x)
      rwa [map_groupMul, map_groupMul] at this⟩

theorem Ok.ideal_le {f : 𝒰 O F n →+* R} (h : Ok S A ((uS O F n).map f)) : Cond.ideal O {} (uS O F n).toLoc ≤ RingHom.ker f := Ideal.span_le.2 fun _ k => by
  cases k with
  | w => exact h.w
  | tri v g i j o => exact h.tri v g i j o
  | chr v g i => exact (RingHom.sub_mem_ker_iff f).2 (h.diag v g i)
  | tors v g j m => exact (h.tors v g m).2 j
  | cut v g i j h => obtain ⟨_, ⟨⟩, _⟩ := h
  | wt _ _ _ _ h | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => cases h

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgePurity
