import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Retract
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreePointsSmooth
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} {𝔠 𝔠' : Cond D.K} {X : Set (WildPrime D.K)}

variable (O n) in
def conditionLocalIdeal₂ (𝔠 : Cond D.K) : Ideal (PlainLocalUniversalRing O D Empty n) := plainLocalIdeal O D 0 D.F ⊔ 𝔠.ideal O (uQ O D Empty n)

structure IsLocus (𝔶 : Ideal (PlainUniversalRing O D Empty n)) (𝔠 : Cond D.K) (S : D.K.Lev) (𝔓 : Ideal (PlainUniversalRing O D Empty n)) : Prop where
  min : 𝔓 ∈ (conditionSolutionIdeal O 0 D.F 𝔠 S).minimalPrimes
  le : 𝔓 ≤ 𝔶
  avoids : (uP O D Empty n).Avoids O 1 𝔓
  comap : 𝔓.comap (plainLocalToUniversal O D Empty n) = sat (conditionLocalIdeal₂ O n 𝔠) (conditionLocalIdeal₂ O n 𝔠.diag)
  smooth : ∀ 𝔮 : Ideal _, 𝔮.IsPrime → 𝔓 ≤ 𝔮 → 𝔮 ≤ 𝔶 → (uP O D Empty n).Avoids O 1 𝔮 →
    SmoothAt (Algebra.ofId O _) (𝔠.coef O) (conditionSolutionIdeal O 0 D.F 𝔠 S) 𝔮 ∧ sat (conditionSolutionIdeal O 0 D.F 𝔠 S) 𝔮 = 𝔓
  t_mem : ∀ j, (uP O D Empty n).t j ∈ 𝔓 ↔ j.1 ∈ 𝔠.zero
  p_mem : (p : PlainUniversalRing O D Empty n) ∈ 𝔓 ↔ 𝔠.modp

namespace Lo
variable {R B σ : Type} [CommRing R] [CommRing B] [Algebra O R] [Algebra O B] {P : Loc D.K n R}

theorem std : Std D (0 : Exp Empty n) D.F := ⟨isAssociativeExponents_zero, .inr rfl⟩

theorem of_co (P : Loc D.K n R) : Loc.of P.co = P := by ext <;> simp [Loc.of, Par.of, ElementCoordinate.of, Loc.co, Par.co, ElementCoordinate.val]
theorem co_of (a : LCo D.K n → R) : (Loc.of a).co = a := by
  ext ((_ | _) | _ | ⟨_, _, _ | _⟩) <;> simp [Loc.of, Par.of, ElementCoordinate.of, Loc.co, Par.co, ElementCoordinate.val]
theorem map_of (f : R →ₐ[O] B) (a : LCo D.K n → R) : (Loc.of a).map f = .of fun i => f (a i) := by
  ext <;> simp [Loc.of, Par.of, ElementCoordinate.of, Matrix.one_apply]
theorem X_eq {f g : R →ₐ[O] B} {a : LCo D.K n → R} (h : (Loc.of a).map f = (Loc.of a).map g) (i) : f (a i) = g (a i) := by
  simpa only [map_of, co_of] using congrArg (·.co i) h
theorem map_comp {C : Type} [CommRing C] [Algebra O C] (f : R →ₐ[O] B) (g : B →ₐ[O] C) : P.map (g.comp f) = (P.map f).map g := rfl
theorem ideal_le_ker (f : R →ₐ[O] B) : 𝔠.ideal O P ≤ RingHom.ker f ↔ 𝔠.ideal O (P.map f) = ⊥ := by rw [← Cond.map_ideal, Ideal.map_eq_bot_iff_le_ker]
theorem avoids_comap {f : R →ₐ[O] B} {Q} (e : P.map f = Q) {𝔭 : Ideal B} : P.Avoids O 1 (𝔭.comap f) ↔ Q.Avoids O 1 𝔭 := by simp [← e, Par.Avoids]
theorem t_comap {f : R →ₐ[O] B} {Q} (e : P.map f = Q) {𝔭 : Ideal B} {j} : P.t j ∈ 𝔭.comap f ↔ Q.t j ∈ 𝔭 := e ▸ .rfl

theorem mem_of_forall_isLocalHom_eq_zero [IsCNL O] {I : Ideal (Ser O σ)} (_ : IsNoetherianRing (_ ⧸ I)) {r}
    (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f], I ≤ RingHom.ker f → f r = 0) : r ∈ I := by
  obtain rfl | ne := eq_or_ne I ⊤
  · trivial
  have := Ser.isCompleteNoetherianLocal_series_quotient ne
  have : IsLocalHom (Ideal.Quotient.mkₐ O I) := ⟨(IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))).1⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h _ (Ideal.Quotient.mkₐ O I) fun _ => Ideal.Quotient.eq_zero_iff_mem.2)

variable (O D n) in
@[irreducible] def inc : 𝕃 O D.K n →ₐ[O] PlainLocalUniversalRing O D Empty n := Ser.ev O fun a => Ser.X O (.inl a)
variable (O D n) in
@[irreducible] def ret : PlainLocalUniversalRing O D Empty n →ₐ[O] 𝕃 O D.K n := Ser.ev O (Sum.elim (parLoc (uL O D.K n)).co Empty.elim)

theorem map_inc : (uL O D.K n).map (inc O D n) = uQ O D Empty n := by
  rw [uL, map_of, inc, funext (Ser.ev_X fun _ => Ser.X_mem _)]; rfl

theorem map_ev {P : Loc D.K n (Ser O σ)} (h : ∀ a, P.co a ∈ maximalIdeal _) (l) : (uQ O D Empty n).map (Ser.ev O (Sum.elim P.co l)) = P := by
  simp only [uQ, map_of, Ser.ev_X (O := O) (a := Sum.elim P.co l) (Sum.forall.2 ⟨h, nofun⟩), Sum.elim_inl, of_co]

theorem map_plainLocalToUniversal : (uQ O D Empty n).map (plainLocalToUniversal O D Empty n) = (uP O D Empty n).toLoc :=
  map_ev (fun a => by simp only [uP, Pl.of, Sol.of, co_of]; exact Ser.X_mem _) _

theorem map_ret : (uQ O D Empty n).map (ret O D n) = parLoc (uL O D.K n) := by
  have k (v g i k) : (par (ys (uL O D.K n)) v g - 1) i k ∈ maximalIdeal _ := by
    unfold par; split <;> simp only [ys, uL, Loc.of, ElementCoordinate.of, Matrix.transpose_add, Matrix.transpose_one, add_sub_cancel_left] <;> exact Ser.X_mem _
  rw [ret, map_ev]
  rintro ((_ | ⟨v, g, i⟩) | _ | ⟨v, g, ⟨i, j⟩ | _⟩)
  exacts [zero_mem _, by have := k v g i i; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this, Ser.X_mem _, k v g i j, zero_mem _]

theorem exists_par_flag_of_ploc_le_ker [IsCNL B] (f : PlainLocalUniversalRing O D Empty n →ₐ[O] B) [IsLocalHom f] (h : conditionLocalIdeal₂ O n 𝔠 ≤ RingHom.ker f) :
    ∃ t y, Flag 𝔠 O B t y ∧ par y = y ∧ flag t y = (uQ O D Empty n).map f :=
  ⟨_, _, of_isPlLoc ((std.plainLocalIdeal_le f).1 (le_sup_left.trans h)) ((ideal_le_ker f).1 (le_sup_right.trans h))⟩

scoped instance localComp {τ : Type} (g : Ser O τ →ₐ[O] Ser O σ) (f : Ser O σ →ₐ[O] B) [IsLocalHom f] : IsLocalHom (f.comp g) :=
  ⟨fun a u => .of_map g a (.of_map f _ u)⟩

theorem isNoetherianRing_quotient_ploc : IsNoetherianRing (_ ⧸ conditionLocalIdeal₂ O n 𝔠) := FlaggedLoci.noeth le_sup_left (have := (std (D := D) (n := n)).isCNL_quotient_plainLocalIdeal (O := O); inferInstance)

theorem inc_le : 𝔠.loc O n ≤ (conditionLocalIdeal₂ O n 𝔠).comap (inc O D n) := fun r hr => Ideal.mem_comap.2 <| mem_of_forall_isLocalHom_eq_zero isNoetherianRing_quotient_ploc fun B _ _ _ f _ l => by
  obtain ⟨t, y, h, -, e⟩ := exists_par_flag_of_ploc_le_ker f l
  rw [← map_inc, ← map_comp] at e
  exact sup_le ((locs_le_ker_iff_isLoc (f.comp (inc O D n))).2 (e ▸ h.isLoc)) ((ideal_le_ker (P := uL O D.K n) (𝔠 := 𝔠) _).2 (e ▸ h.ideal)) hr

theorem ret_le (c : IsPar 𝔠 n) : conditionLocalIdeal₂ O n 𝔠 ≤ (𝔠.loc O n).comap (ret O D n) := fun r hr => Ideal.mem_comap.2 <|
  mem_of_forall_isLocalHom_eq_zero (FlaggedLoci.noeth (I := locs O D.K n) le_sup_left inferInstance) fun B _ _ _ f _ l => by
    have h := (of_isLoc ((locs_le_ker_iff_isLoc f).1 (le_sup_left.trans l)) ((ideal_le_ker f).1 (le_sup_right.trans l))).parallel c
    refine (?_ : conditionLocalIdeal₂ O n 𝔠 ≤ RingHom.ker (f.comp (ret O D n))) hr
    rw [conditionLocalIdeal₂, sup_le_iff, std.plainLocalIdeal_le, ideal_le_ker, map_comp, map_ret, parLoc_map _ (map_zero f)]
    exact ⟨h.isPlLoc par_par, h.ideal⟩

theorem inc_ret (r) : inc O D n (ret O D n r) - r ∈ conditionLocalIdeal₂ O n 𝔠 := mem_of_forall_isLocalHom_eq_zero isNoetherianRing_quotient_ploc fun B _ _ _ f _ l => by
  obtain ⟨t, y, -, h, e⟩ := exists_par_flag_of_ploc_le_ker f l
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := PlainLocalUniversalRing O D Empty n)).1 a (.of_map f _ (by rwa [f.commutes]))⟩
  have : (uQ O D Empty n).map ((f.comp (inc O D n)).comp (ret O D n)) = (uQ O D Empty n).map f := by
    rw [map_comp, map_ret, parLoc_map _ (map_zero _), map_comp, map_inc, ← e]; exact congrArg (flag t) h
  rw [map_sub, sub_eq_zero]
  exact AlgHom.congr_fun (Ser.hom_ext ((f.comp (inc O D n)).comp (ret O D n)) f (Sum.forall.2 ⟨X_eq this, nofun⟩)) r

theorem sat_self {I 𝔭 : Ideal R} (h : I.IsPrime) (q : 𝔭.IsPrime) (l : I ≤ 𝔭) : sat I 𝔭 = I := (sat_le h le_rfl l).antisymm (le_sat q)

section
variable (c : IsPar 𝔠 n) {𝔮 : Ideal (PlainLocalUniversalRing O D Empty n)}
include c
theorem ploc_eq_comap_ret : conditionLocalIdeal₂ O n 𝔠 = (𝔠.loc O n).comap (ret O D n) :=
  (ret_le c).antisymm fun r hr => (Submodule.sub_mem_iff_right (conditionLocalIdeal₂ O n 𝔠) (Ideal.mem_comap.1 (inc_le hr))).1 (inc_ret r)

theorem smooth (q : 𝔮.IsPrime) (l : conditionLocalIdeal₂ O n 𝔠 ≤ 𝔮) (av : (uQ O D Empty n).Avoids O 1 𝔮) : SmoothAt (Algebra.ofId O _) (𝔠.coef O) (conditionLocalIdeal₂ O n 𝔠) 𝔮 :=
  retract (ret_le c) inc_le inc_ret q l (c.toValid.smooth D.f1 (q.comap _) (inc_le.trans (Ideal.comap_mono l)) ((avoids_comap map_inc).2 av))

theorem smooth_diag (q : 𝔮.IsPrime) (l : conditionLocalIdeal₂ O n 𝔠.diag ≤ 𝔮) : SmoothAt (Algebra.ofId O _) (𝔠.coef O) (conditionLocalIdeal₂ O n 𝔠.diag) 𝔮 :=
  retract (ret_le c.diag) inc_le inc_ret q l ((c.toValid.smooth_diag D.f1).mono (q.comap _) (inc_le.trans (Ideal.comap_mono l)) (le_maximalIdeal (q.comap _).ne_top))

theorem prime_diag : (conditionLocalIdeal₂ O n 𝔠.diag).IsPrime := by rw [ploc_eq_comap_ret c.diag]; exact (c.toValid.prime_diag D.f1).comap _

theorem avoids_diag : (uQ O D Empty n).Avoids O 1 (conditionLocalIdeal₂ O n 𝔠.diag) := by
  rw [ploc_eq_comap_ret c.diag, avoids_comap map_ret]
  intro v i k ne
  have av := c.toValid.avoids (O := O) D.f1 (base D v)
  have chr (g i) : Ideal.Quotient.mk (𝔠.diag.loc O n) (ys (uL O D.K n) (base D v) g i i) = Ideal.Quotient.mk _ ((uL O D.K n).δ _ g i) :=
    Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Cond.Eqn.mem (.chr _ g i)))
  simp only [← Ideal.Quotient.eq, map_mul, (pull_onto (v := v)).exists, parLoc, flag, par, epow, pull_ε] at av ⊢
  by_cases u : up v.1
  · simpa only [if_pos u, chr] using av ne
  · obtain ⟨g, h⟩ := av ne.symm
    refine ⟨g⁻¹, fun e => h ?_⟩
    simp only [if_neg u, inv_inv, Matrix.transpose_apply, chr] at e
    rw [e, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← Units.val_mul]
    simp
end

theorem pall_le_pall_diag : conditionSolutionIdeal O (0 : Exp Empty n) D.F 𝔠 S ≤ conditionSolutionIdeal O 0 D.F 𝔠.diag S := sup_le_sup_left (by rw [FlaggedLoci.diag_ideal]; exact le_sup_left) _

theorem far_core {J : Type} [Fintype J] {d : Exp J n} (o : d.Ok) {𝔭} (T : A.Level) (l : parallelDiagonalIdeal O d X T.1 ≤ 𝔭) : ∀ᶠ S in far A, parallelDiagonalIdeal O d X S ≤ 𝔭 :=
  (far_ge T.2).mono fun _ h => le_trans (sup_le_sup_right (sup_le_sup_right (Std.anti ⟨o, .inr rfl⟩ h) _) _) l

theorem far_smooth {J : Type} [Fintype J] {d : Exp J n} (o : d.Ok) {𝔭} (h : IsPBase d A 𝔭 X) :
    ∀ᶠ S in far A, SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.F) (plainSolutionIdeal O d D.F S) 𝔭 := by
  obtain ⟨T, l⟩ := h.level
  have st : Std D d D.F := ⟨o, .inr rfl⟩
  filter_upwards [far_core o T l, far_isLevel, IsBig.free st T.2 h.toIsBig ((le_sup_left.trans le_sup_left).trans l)
    fun e => (D.c_notMem (D.K_le_k (e.le D.c_mem))).elim] with S l lev fr
  exact FreeAt.smoothAt st lev.1 h.prime ((le_sup_left.trans le_sup_left).trans l) (fun v m w => h.sep v ((lev.1.mem _ (S.mem_primes.1 m)).resolve_left w)) fr

structure IsUnobstructedBasePoint (𝔶 : Ideal (PlainUniversalRing O D Empty n)) (X : Set (WildPrime D.K)) (S : D.K.Lev) : Prop where
  core : parallelDiagonalIdeal O 0 X S ≤ 𝔶
  smooth : SmoothAt (plainLocalToUniversal O D Empty n) (plainLocalIdeal O D 0 D.F) (plainSolutionIdeal O 0 D.F S) 𝔶

variable {𝔶 𝔮 : Ideal (PlainUniversalRing O D Empty n)}

theorem eventually_far_un (h : IsPBase 0 A 𝔶 X) : ∀ᶠ S in far A, IsUnobstructedBasePoint 𝔶 X S :=
  ((h.level.elim (far_core isAssociativeExponents_zero)).and (far_smooth isAssociativeExponents_zero h)).mono fun _ k => ⟨k.1, k.2⟩

theorem diag_le (h : conditionSolutionIdeal O 0 D.F 𝔠'.diag S ≤ 𝔶) (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔶) : conditionSolutionIdeal O 0 D.F 𝔠.diag S ≤ 𝔶 := by
  simp only [conditionSolutionIdeal, FlaggedLoci.diag_ideal, sup_le_iff] at h ⊢
  exact ⟨h.1, l, h.2.2⟩

theorem le_core (wt : ∀ v i h, 𝔠.wt v i = some h → v ∈ X) (tie : ∀ v ∈ 𝔠.tie, v ∈ X ∧ Odd n) : 𝔠.ideal O (uP O D Empty n).toLoc ≤ parallelDiagonalIdeal O 0 X S := by
  have m {r} (h : (Cond.diag { zero := .univ, modp := True }).Eqn O (uP O D Empty n).toLoc r) : r ∈ parallelDiagonalIdeal O 0 X S := Ideal.mem_sup_left (Ideal.mem_sup_right h.mem)
  have one {v} (h : v ∈ X) (g i) : (uP O D Empty n).δ v g i - 1 ∈ parallelDiagonalIdeal O 0 X S := Ideal.mem_sup_right (Ideal.subset_span ⟨v, h, g, i, rfl⟩)
  refine Ideal.span_le.2 fun r (e : 𝔠.Eqn O _ r) => SetLike.mem_coe.2 ?_
  cases e with
  | w => exact m .w
  | tors v g j a => exact m (.tors v g j a)
  | tri v g i k o => exact m (.tri v g i k o)
  | chr v g i => exact m (.chr v g i)
  | wt v g i k a _ =>
    have := sub_mem (one (wt v i k a) g i) (m (.modp _ trivial (FlaggedLoci.eps_mem g.1 k)))
    rwa [map_sub, map_one, sub_sub_sub_cancel_right] at this
  | zero j _ => exact m (.zero j trivial)
  | cut v g i k a | half v g i k _ a => exact m (.cut v g i k (FlaggedLoci.across_univ (FlaggedLoci.across_ne a)))
  | tie v g i k a =>
    obtain ⟨x, o, ho⟩ := tie v a
    obtain rfl | ne := eq_or_ne i k
    · have k (i) := add_mem (m (.chr v g i)) (one x g i)
      simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using sub_mem (k (sh 0 i)) (k (sh (n / 2 + 1) i))
    · apply sub_mem <;> exact m (.cut v g _ _ (FlaggedLoci.across_univ (by rw [FlaggedLoci.sh_val _ (by omega), FlaggedLoci.sh_val _ (by omega)]; omega)))
  | modp a _ c => exact m (.modp a trivial c)

namespace IsUnobstructedBasePoint
variable (U : IsUnobstructedBasePoint 𝔶 X S)
include U

theorem rel (q : 𝔮.IsPrime) (l : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ 𝔮) (le : 𝔮 ≤ 𝔶) : SmoothAt (plainLocalToUniversal O D Empty n) (conditionLocalIdeal₂ O n 𝔠) (conditionSolutionIdeal O 0 D.F 𝔠 S) 𝔮 := by
  rw [conditionSolutionIdeal, ← map_plainLocalToUniversal, ← Cond.map_ideal] at l ⊢
  exact (U.smooth.mono q (le_sup_left.trans l) le).sup (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l))

variable (c : IsPar 𝔠 n)
include c

theorem abs (q : 𝔮.IsPrime) (l : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ 𝔮) (le : 𝔮 ≤ 𝔶) (av : (uP O D Empty n).Avoids O 1 𝔮) :
    SmoothAt (Algebra.ofId O _) (𝔠.coef O) (conditionSolutionIdeal O 0 D.F 𝔠 S) 𝔮 := by
  have r := U.rel q l le
  simpa only [Algebra.comp_ofId] using r.comp (Lo.smooth c (q.comap _) (r.le.trans (Ideal.comap_mono l)) ((avoids_comap map_plainLocalToUniversal).2 av))

variable (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔶)
include l

theorem reg_diag : RegAt (conditionSolutionIdeal O 0 D.F 𝔠.diag S) 𝔶 := by
  have r := U.rel U.smooth.prime (diag_le (le_sup_left.trans U.core) l) le_rfl
  have := r.comp (smooth_diag c (r.prime.comap _) (r.le.trans (Ideal.comap_mono r.mem)))
  rw [Algebra.comp_ofId] at this
  exact this.regAt FlaggedLoci.reg_coef

theorem exists_diag : ∃ Δ : Ideal _, Δ.IsPrime ∧ conditionSolutionIdeal O 0 D.F 𝔠.diag S ≤ Δ ∧ Δ ≤ 𝔶 ∧ (uP O D Empty n).Avoids O 1 Δ ∧
    Δ.comap (plainLocalToUniversal O D Empty n) = conditionLocalIdeal₂ O n 𝔠.diag ∧ sat (conditionSolutionIdeal O 0 D.F 𝔠.diag S) 𝔶 = Δ := by
  have reg := U.reg_diag c l
  have r := U.rel U.smooth.prime reg.le le_rfl
  have e := r.comap_sat.trans (sat_self (prime_diag c) (r.prime.comap _) (r.le.trans (Ideal.comap_mono r.mem)))
  exact ⟨_, reg.isPrime_sat, le_sat r.prime, sat_le r.prime reg.le le_rfl, (avoids_comap map_plainLocalToUniversal).1 (by rw [e]; exact avoids_diag c), e, rfl⟩

omit l in
theorem locus_eq (q : 𝔮.IsPrime) (l : conditionSolutionIdeal O 0 D.F 𝔠.diag S ≤ 𝔮) (le : 𝔮 ≤ 𝔶) (av : (uP O D Empty n).Avoids O 1 𝔮) :
    parallelLocus 0 𝔶 𝔠 S = sat (conditionSolutionIdeal O 0 D.F 𝔠 S) 𝔮 := by
  obtain ⟨_, pr, ge, -, -, -, rfl⟩ := U.exists_diag c ((le_sup_right.trans pall_le_pall_diag).trans (l.trans le))
  exact ((U.abs c q (pall_le_pall_diag.trans l) le av).regAt FlaggedLoci.reg_coef).sat_eq pr (pall_le_pall_diag.trans ge) (sat_le q l le)

theorem mono (c' : IsPar 𝔠' n) (h : 𝔠'.ideal O (uP O D Empty n).toLoc ≤ 𝔠.ideal O (uP O D Empty n).toLoc) : parallelLocus 0 𝔶 𝔠' S ≤ parallelLocus 0 𝔶 𝔠 S := by
  obtain ⟨Δ, pr, ge, le, av, -, e⟩ := U.exists_diag c l
  rw [U.locus_eq c' pr (diag_le ge (h.trans ((le_sup_right.trans pall_le_pall_diag).trans ge))) le av, parallelLocus, e]
  exact sat_mono (sup_le_sup_left h _) le_rfl

theorem isLocus : IsLocus 𝔶 𝔠 S (parallelLocus 0 𝔶 𝔠 S) := by
  obtain ⟨Δ, pr, ge, le, av, co, e⟩ := U.exists_diag c l
  rw [parallelLocus, e]
  replace ge := pall_le_pall_diag.trans ge
  have sm := U.abs c pr ge le av
  have q := (sm.regAt FlaggedLoci.reg_coef).isPrime_sat
  have lΔ := sat_le pr ge le_rfl
  refine ⟨⟨⟨q, le_sat pr⟩, fun Q a b => sat_le a.1 a.2 (b.trans lΔ)⟩, lΔ.trans le, fun v i k ne => (av v ne).imp fun _ => mt (lΔ ·),
    by rw [(U.rel pr ge le).comap_sat, co], fun Q a b d av => ?_, fun j => ⟨fun h => ?_, fun h => le_sat pr (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j h)))⟩, ?_⟩
  · have := U.abs c a ((le_sat pr).trans b) d av
    exact ⟨this, le_antisymm (sat_le q (le_sat pr) b) (sat_le (this.regAt FlaggedLoci.reg_coef).isPrime_sat (le_sat a) ((sat_le q (le_sat pr) b).trans lΔ))⟩
  · have := (t_comap map_plainLocalToUniversal).2 (lΔ h)
    rw [co, ploc_eq_comap_ret c.diag, t_comap map_ret] at this
    exact (c.toValid.t_mem (O := O) D.f1 j).1 this
  · have : (𝔠.coef O).IsPrime ∧ ((p : O) ∈ 𝔠.coef O ↔ 𝔠.modp) := by
      by_cases h : 𝔠.modp
      · rw [FlaggedLoci.coef_pos h]; exact ⟨inferInstance, iff_of_true IsScal.p_mem h⟩
      · rw [FlaggedLoci.coef_neg h]; exact ⟨Ideal.isPrime_bot, iff_of_false (NeZero.ne (p : O)) h⟩
    rw [← map_natCast (Algebra.ofId O _), ← Ideal.mem_comap, sm.comap_sat, sat_self this.1 (pr.comap _) (sm.le.trans (Ideal.comap_mono ge)), this.2]
end IsUnobstructedBasePoint

variable {a b : ℕ}

theorem blk_wt {v i h} : (RankInduction₂.blk D b).wt v i = some h ↔ (v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i < b + (2 * D.b + 1)) ∧ (if up v.1 then 1 else -1) * D.κ * (D.b + b - i : ℤ) = h :=
  Option.ite_some_none_eq_some

theorem par_blk : IsPar (RankInduction₂.blk D b) n := by
  refine ⟨⟨fun v i _ k _ h x y => ?_, nofun⟩, fun v i => ?_, fun _ => rfl, fun _ => .rfl⟩
  · have := Int.le_of_dvd one_pos (a := D.κ) ⟨(if up v.1 then 1 else -1) * (i - k), by linear_combination (blk_wt.1 x).2 - (blk_wt.1 y).2⟩
    have := D.two_le_κ
    omega
  · simp only [RankInduction₂.blk, base_mem_VV_iff, up_base, if_true, one_mul, Option.map_if, mul_assoc]

theorem par_z (s : b + 2 * D.b ≤ n) : IsPar (Bases.zCond D a n b) (n + n + 1) :=
  have h := par_blk (D := D) (b := b) (n := n + n + 1)
  ⟨⟨h.gap, fun v _ => ⟨⟨n, by omega⟩, id, fun i _ => .inr (Option.eq_none_iff_forall_ne_some.2 fun _ e => by have := (blk_wt.1 e).1.2; omega)⟩⟩,
    h.wt, h.cut, fun v => or_congr_left (base_mem_VV_iff v).symm⟩

theorem blk_core {m} : (RankInduction₂.blk D b).ideal O (uP O D Empty n).toLoc ≤ parallelDiagonalIdeal O 0 (quiet D m) S := le_core (fun _ _ _ h => .inl (blk_wt.1 h).1.1) nofun
theorem z_core : (Bases.zCond D a n b).ideal O (uP O D Empty (n + n + 1)).toLoc ≤ parallelDiagonalIdeal O 0 (quiet D (a + (n + n + 1))) S :=
  le_core (fun _ _ _ h => .inl (blk_wt.1 h).1.1) fun _ h => ⟨Or.imp_right (fun k : a + n < D.N => .inr (by omega)) h, n, by omega⟩

theorem sub_mem_ideal_of_mem_tie {P : Loc D.K (n + n + 1) R} {v} (h : v ∈ 𝔠.tie) (g) (i k : Fin (n + 1)) :
    (P.c v g).y (sh 0 i) (sh 0 k) - (P.c v g).y (sh (n + 1) i) (sh (n + 1) k) ∈ 𝔠.ideal O P := by
  have := fun i k => (Cond.Eqn.tie (O := O) (P := P) v g i k h).mem
  rw [show (n + n + 1) / 2 = n by omega] at this
  exact this i k

theorem blk_le_z (s : b + 2 * D.b ≤ n) {P : Loc D.K (n + n + 1) R} {c} (hc : c = 0 ∨ c = n + 1) : (RankInduction₂.blk D (c + b)).ideal O P ≤ (Bases.zCond D a n b).ideal O P := by
  have m {r} (h : (Bases.zCond D a n b).Eqn O P r) := h.mem
  refine Ideal.span_le.2 fun r (e : Cond.Eqn O _ _ r) => SetLike.mem_coe.2 ?_
  cases e with
  | w => exact m .w
  | tors v g j a => exact m (.tors v g j a)
  | tri v g i k o => exact m (.tri v g i k o)
  | chr v g i => exact m (.chr v g i)
  | cut v g i k a => exact m (.cut v g i k a)
  | zero _ a | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact a.elim
  | wt v g i k h hg =>
    obtain rfl | rfl := hc
    · exact m (.wt v g i k (by rwa [zero_add] at h) hg)
    obtain ⟨⟨hv, l⟩, e⟩ := blk_wt.1 h
    obtain ⟨i, rfl⟩ : ∃ j : Fin (n + 1), sh (n + 1) j = i := ⟨⟨i - (n + 1), by omega⟩, Fin.ext (by rw [FlaggedLoci.sh_val _ (by omega)]; dsimp only; omega)⟩
    rw [FlaggedLoci.sh_val _ (by omega)] at l e
    have := m (.wt v g (sh 0 i) k (blk_wt.2 (by rw [FlaggedLoci.sh_val _ (by omega), ← e]; exact ⟨⟨hv, by omega⟩, by push_cast; ring⟩)) hg)
    convert sub_mem (sub_mem (add_mem this (m (.chr v g (sh 0 i)))) (sub_mem_ideal_of_mem_tie (𝔠 := Bases.zCond D a n b) (.inl hv) g i i)) (m (.chr v g (sh (n + 1) i))) using 1
    ring

end Lo
end ArtinAllFields.EF.LocalAtP
