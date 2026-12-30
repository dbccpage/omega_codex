import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.GeneralClosedPoints
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RealTripod.Functor
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericParallelBlock
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.Newton
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.UnitBallField
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentreClosedPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open LocalAtP (PlainUniversalRingEmpty uP)
open RankInduction₂ (Cond WildPrime)
open LocalAtP.TripodSolutions.SummandTwists (IsEquationalCondition)

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem at_line {Λ R : Type} [CommRing Λ] [IsDomain Λ] [CharZero Λ] [CommRing R] [Algebra O Λ] [Algebra O R] [Algebra Λ R] [IsScalarTower O Λ R]
    {𝔠 : Cond D.K} {v : WildPrime D.K} {y c : Gal.Dec v.1 → Gal.Mat n Λ} (ok : ∀ x : Λ, LocalAtP.Lo.At 𝔠 v O Λ fun g => y g + x • c g) (x : R) :
    LocalAtP.Lo.At 𝔠 v O Λ fun g => (y g).map (algebraMap Λ R) + x • (c g).map (algebraMap Λ R) := by
  have h0 : LocalAtP.Lo.At 𝔠 v O Λ y := by simpa using ok 0
  have h1 : LocalAtP.Lo.At 𝔠 v O Λ fun g => y g + c g := by simpa using ok 1
  have h2 : LocalAtP.Lo.At 𝔠 v O Λ fun g => y g - c g := by simpa [sub_eq_add_neg] using ok (-1)
  have one : c 1 = 0 := by simpa [h0.one] using h1.one
  have cd (g : Gal.Dec v.1) (i k) : y g i k = 0 → y g i k + c g i k = 0 → c g i k = 0 := fun a b => by simpa [a] using b
  have cc (a b) : c a * c b = 0 := by
    have e1 := h1.mul a b; have e2 := h2.mul a b; have e0 := h0.mul a b
    simp only [mul_add, add_mul, mul_sub, sub_mul] at e1 e2
    have k : (c a * c b) + (c a * c b) = 0 := by
      linear_combination (norm := abel) -e1 - e2 + e0 + e0
    ext i l
    have := congrFun (congrFun k i) l
    simpa [Matrix.add_apply, add_self_eq_zero] using this
  have cm (a b) : c (a * b) = y a * c b + c a * y b := by
    have e1 := h1.mul a b; have e0 := h0.mul a b
    simp only [mul_add, add_mul] at e1
    have := cc a b
    linear_combination (norm := abel) e1 - e0 + this
  set f := algebraMap Λ R
  refine ⟨fun g i k o => ?_, ?_, fun a b => ?_, fun i k => ?_, fun g i m => ?_, fun g i h e m => ?_, fun g i k m => ?_, fun g i k m a => ?_, fun g i k m => ?_⟩
  · simp [h0.tri g i k o, cd g i k (h0.tri g i k o) (h1.tri g i k o)]
  · simp [h0.one, one]
  · have e := congrArg (fun M : Gal.Mat n Λ => M.map f) (cc a b)
    simp only [Matrix.map_mul, Matrix.map_zero f (map_zero f)] at e
    simp only [h0.mul, cm, Matrix.map_mul, Matrix.map_add f (map_add f), mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e, smul_zero, add_zero, smul_add]
    abel
  · have a0 := h0.cont i k
    have a1 := h1.cont i k
    refine ((a0.smul (.const (1 : R))).add ((a1.add (a0.smul (.const (-1 : Λ)))).smul (.const x))).congr fun g => ?_
    simp only [f, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    simp [Algebra.smul_def, mul_comm x]
  · simp [h0.tors g i m, cd' (g := g) (i := i) (h0.tors g i m) (h1.tors g i m)]
  · simp [h0.wt g i h e m, cd' (g := g) (i := i) (h0.wt g i h e m) (h1.wt g i h e m), f, RankInduction₂.epow, ← IsScalarTower.algebraMap_apply]
  · simp [h0.cut g i k m, cd g i k (h0.cut g i k m) (h1.cut g i k m)]
  · simp [h0.half g i k m a, cd g i k (h0.half g i k m a) (h1.half g i k m a)]
  · have a0 := h0.tie g i k m
    have a1 := h1.tie g i k m
    simp only [Matrix.add_apply, a0, add_right_inj] at a1
    simp [a0, a1]
where
  cd' {v : WildPrime D.K} {Λ : Type} [CommRing Λ] {y c : Gal.Dec v.1 → Gal.Mat n Λ} {g : Gal.Dec v.1} {i : Fin (n + 1)} {w : Λ} (a : y g i i = w) (b : y g i i + c g i i = w) : c g i i = 0 := by
    simpa [a] using b

variable {S : D.K.Lev} {C : CompleteFieldOverPadicComplex p} [Algebra O C] [CharZero (C : Type)]

theorem pt_exists_arc (N : LocalAtP.Num O (C : Type)) [CharZero N.Λ] {𝔠 : Cond D.K} (c0 : LocalAtP.IsPar 𝔠 n) (mp : ¬ 𝔠.modp)
    (z : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ) [IsLocalHom z] (le : LocalAtP.conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker z)
    (sm : SmoothAt (LocalAtP.plainLocalToUniversal O D Empty n) (LocalAtP.plainLocalIdeal O D (0 : LocalAtP.Exp Empty n) D.F) (LocalAtP.plainSolutionIdeal O 0 D.F S) (RingHom.ker z))
    (c : LocalAtP.Lo.TriangularComponentFamily D n N.Λ) (ok : ∀ v (x : N.Λ), LocalAtP.Lo.At 𝔠 v O N.Λ fun g => LocalAtP.Lo.ys ((uP O D Empty n).map z).toLoc v g + x • c v g) :
    ∃ a ≠ (0 : N.Λ), ∀ t ∈ maximalIdeal N.Λ, ∃ y : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ, (∀ r, t ∣ y r - z r) ∧ LocalAtP.conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker y ∧
      ((uP O D Empty n).map y).toLoc = LocalAtP.Lo.flag ((uP O D Empty n).map z).t
        (LocalAtP.Lo.par fun v g => LocalAtP.Lo.ys ((uP O D Empty n).map z).toLoc v g + (a * t) • c v g) := by
  have := N.cnl
  have st : LocalAtP.Std D (0 : LocalAtP.Exp Empty n) D.F := ⟨LocalAtP.isAssociativeExponents_zero, .inr rfl⟩
  set P := ((uP O D Empty n).map z).toLoc with hP
  have pl := ((st.plainSolutionIdeal_le z).1 (le_sup_left.trans le)).toIsPlainLocalData
  have i0 : 𝔠.ideal O P = ⊥ := (LocalAtP.Lo.ideal_le_ker z).1 (le_sup_right.trans le)
  obtain ⟨F, pa, fl⟩ := LocalAtP.Lo.of_isPlLoc pl i0
  have key {R : Type} [CommRing R] [Algebra O R] [Algebra N.Λ R] [IsScalarTower O N.Λ R] (x : R) :
      LocalAtP.Lo.Flag 𝔠 O N.Λ (algebraMap N.Λ R ∘ P.t) (LocalAtP.Lo.par fun v g => (LocalAtP.Lo.ys P v g).map (algebraMap N.Λ R) + x • (c v g).map (algebraMap N.Λ R)) :=
    by
      refine LocalAtP.Lo.Flag.parallel ?_ c0
      exact ⟨fun j m => (congrArg (algebraMap N.Λ R) (F.zero j m)).trans (map_zero _), fun _ h => (mp h).elim, fun v => at_line (y := LocalAtP.Lo.ys P v) (c := c v) (ok v) x⟩
  let Cc : N.Λ →+* N.Λ⟦X⟧ := PowerSeries.C
  let Y : LocalAtP.Lo.TriangularComponentFamily D n N.Λ⟦X⟧ := fun v g => (LocalAtP.Lo.ys P v g).map Cc + (PowerSeries.X : N.Λ⟦X⟧) • (c v g).map Cc
  let L0 := LocalAtP.Lo.flag (Cc ∘ P.t) (LocalAtP.Lo.par Y)
  have mapL {R : Type} [CommRing R] (h : N.Λ⟦X⟧ →+* R) : L0.map h =
      LocalAtP.Lo.flag (h ∘ Cc ∘ P.t) (LocalAtP.Lo.par fun v g => (LocalAtP.Lo.ys P v g).map (h ∘ Cc) + h PowerSeries.X • (c v g).map (h ∘ Cc)) := by
    have e : L0 = LocalAtP.Lo.parLoc (LocalAtP.Lo.flag (Cc ∘ P.t) Y) := rfl
    rw [e, LocalAtP.Lo.parLoc_map _ (map_zero h)]
    show LocalAtP.Lo.flag _ (LocalAtP.Lo.par _) = _
    congr 2
    funext v g; ext i k
    simp [LocalAtP.Lo.ys, LocalAtP.Lo.flag, RankInduction₂.Loc.map, Gal.El.map, Y]
  obtain ⟨a, ne, N'⟩ := (IsEquationalCondition.all fun r : RankInduction₂.LCo D.K n => IsEquationalCondition.eq ((uP O D Empty n).toLoc.co r) (L0.co r)).newton (E := N.E) st.isCNL_quotient_plainSolutionIdeal₂ z
    (le_sup_left.trans le) (fun r => by
      show z _ = _
      have e0 {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (L : RankInduction₂.Loc D.K n A) : (L.map h).co r = h (L.co r) :=
        RankInduction₂.Rep.loc_co_map h L r
      refine Eq.trans ?_ ((congrArg (fun Q : RankInduction₂.Loc D.K n N.Λ => Q.co r) (mapL PowerSeries.constantCoeff)).symm.trans (e0 _ L0))
      simp [← RankInduction₂.Rep.loc_co_map, Function.comp_def, hP, Cc]
      exact congrArg (fun Q : RankInduction₂.Loc D.K n N.Λ => Q.co r) (fl.symm.trans (congrArg (LocalAtP.Lo.flag _) pa.symm)))
    (by
      intro R R' f h onto sq nil x hx mem T
      have eL : (L0.map h).map f = x.sol.toLoc := by
        rw [← RankInduction₂.Rep.loc_of_co ((L0.map h).map f), ← RankInduction₂.Rep.loc_of_co x.sol.toLoc]
        congr 1; funext r
        simpa [RankInduction₂.Rep.loc_co_map] using (T r).symm
      haveI : IsScalarTower O N.Λ R := IsScalarTower.of_algebraMap_eq' rfl
      have k := (key (R := R) (h PowerSeries.X)).isPlLoc (l := Empty.elim) LocalAtP.Lo.par_par
      have hc (r : N.Λ) : h (Cc r) = algebraMap N.Λ R r := LocalAtP.TripodSolutions.SummandTwists.hom_C h r
      have e : L0.map h = _ := mapL h.toRingHom
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, hc] at e
      obtain ⟨y, le', m, eq, -⟩ := LocalAtP.TripodSolutions.RealTripod.lift_loc st x (hx ▸ ‹IsLocalHom z›) (hx ▸ sm) mem onto (e ▸ k) eL (funext nofun)
      exact ⟨y, m, le', fun r => (RankInduction₂.Rep.loc_co_map y.f _ r).symm.trans ((congrArg (fun Q => Q.co r) eq).trans (RankInduction₂.Rep.loc_co_map h L0 r))⟩)
  refine ⟨a, ne, fun t m => ?_⟩
  obtain ⟨y, h, hX, near, mem, T⟩ := N' t m
  have hc (r : N.Λ) : h (Cc r) = r := LocalAtP.TripodSolutions.SummandTwists.hom_C h r
  have eq : ((uP O D Empty n).map y).toLoc = L0.map h := by
    rw [← RankInduction₂.Rep.loc_of_co (L0.map h), ← RankInduction₂.Rep.loc_of_co ((uP O D Empty n).map y).toLoc]
    congr 1; funext r
    simpa [RankInduction₂.Rep.loc_co_map] using T r
  have e : L0.map h = _ := mapL h.toRingHom
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, hc, hX, Matrix.map_id'] at e
  refine ⟨y, near, sup_le mem ((LocalAtP.Lo.ideal_le_ker y).2 ?_), eq.trans e⟩
  have := (key (R := N.Λ) (a * t)).ideal
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_id', Function.comp_def] at this
  rw [show RankInduction₂.Loc.map y (uP O D Empty n).toLoc = _ from eq.trans e]
  exact this
