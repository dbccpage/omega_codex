import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.AlgebraicPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open RankInduction₂.Rep (loc_co_map loc_co_of loc_map_of)
open scoped ArtinAllFields.EF.MC.ThinLocus ArtinAllFields.EF.LocalAtP.Lo
variable {p n : ℕ} [Fact p.Prime] {O R B σ : Type} [CommRing O] [CommRing R] [CommRing B] [Algebra O R] [Algebra O B] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {Z Z' : Set ℕ}
  {P : Loc D.K n R}

variable (D Z) in
abbrev cz : Cond D.K := { blk D 0 with zero := Z }

theorem isPar_auxCondition : IsPar (cz D Z) n := have h := Lo.par_blk (D := D) (b := 0) (n := n); ⟨⟨h.1.1, h.1.2⟩, h.wt, h.cut, h.mem⟩

section
variable [PComplete p O]

theorem cz_le_iff_mem {I} : (cz D Z).ideal O P ≤ I ↔ (∀ j : Fin n, j.1 ∈ Z → P.t j ∈ I) ∧ P.w ∈ I ∧ (∀ v g i k, Out (up v.1) i k → (P.c v g).y i k ∈ I) ∧
    (∀ v g i, (P.c v g).y i i - P.δ v g i ∈ I) ∧ (∀ v g j, g.1 ∈ Tors v.1 → (P.c v g).e j ∈ I) ∧
    ∀ v g (i : Fin (n + 1)) h, (blk D 0).wt v i = some h → g.1.1 ∈ v.1.place.I → P.δ v g i - epow O g.1 h ∈ I := by
  refine Ideal.span_le.trans ⟨fun (m : ∀ ⦃r⦄, (cz D Z).Eqn O P r → r ∈ I) => ⟨fun j a => m (.zero j a), m .w, fun v g i k o => m (.tri v g i k o), fun v g i => m (.chr v g i),
    fun v g j a => m (.tors v g j a), fun v g i h a b => m (.wt v g i h a b)⟩, fun ⟨t, w, tri, chr, tors, wt⟩ r (e : Cond.Eqn O _ _ r) => ?_⟩
  cases e with
  | w => exact w
  | tors v g j a => exact tors v g j a
  | tri v g i k o => exact tri v g i k o
  | chr v g i => exact chr v g i
  | wt v g i k a b => exact wt v g i k a b
  | zero j a => exact t j a
  | cut _ _ _ _ a => exact a.elim fun _ h => h.1.elim
  | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact a.elim

theorem conditionIdeal_map_le_iff_le_comap {O' R' : Type} [CommRing O'] [PComplete p O'] [CommRing R'] [Algebra O' R'] (f : R →+* R')
    (e : ∀ a, f (algebraMap O R (padicIntHom p O a)) = algebraMap O' R' (padicIntHom p O' a)) {I} : (cz D Z).ideal O' (P.map f) ≤ I ↔ (cz D Z).ideal O P ≤ I.comap f := by
  simp only [cz_le_iff_mem, Ideal.mem_comap, map_sub, epow, e]; rfl

variable [IsCNL O]

theorem cuts_of {Ψ} {Φ : ∀ (B : Type) [CommRing B], (σ → B) → Prop} (h : MC.ThinLocus.Cut.IsProblem (O := O) (σ := σ) p Ψ)
    (e : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f], Ψ B f ↔ Φ B fun i => f (Ser.X O i)) : Cuts (Ser.cut O Φ) Φ := by
  have : Ser.cut O Φ = MC.ThinLocus.Cut.ideal Ψ := iInf_congr fun B => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun f =>
    iInf_congr fun _ => iInf_congr_Prop (e B f).symm fun _ => rfl
  rw [this]
  refine ⟨h.universal.1, fun {B} _ _ f i => ?_⟩
  let := (f.comp (algebraMap O _)).toAlgebra
  let F : _ →ₐ[O] B := ⟨f, fun _ => rfl⟩
  have : IsLocalHom F := ⟨i.1⟩
  exact (h.le_ker F).trans (e B F)

variable (O n S) in
theorem cuts_plainSolutionIdeal : Cuts (plainSolutionIdeal O (0 : Exp Empty n) D.F S) fun B _ a => IsPlainSolution 0 D.F B S (.of a) :=
  cuts_of (MC.ThinLocus.Cut.problem O S isAssociativeExponents_zero D.K_le_F) fun _ _ _ _ f _ => (imp_iff_right (isAssociativeExponents_zero.units (MC.ThinLocus.Cut.uP_mem f))).trans (by rw [uP, Pl.map_of])

variable (O n D) in
theorem cuts_loc : Cuts (plainLocalIdeal O D (0 : Exp Empty n) D.F) fun B _ a => IsPlainLocalData (D := D) 0 D.F B (.of fun i => a (.inl i)) fun i => a (.inr i) := by
  have ok : (0 : Exp Empty n).Ok := isAssociativeExponents_zero
  refine cuts_of (p := p) (Ψ := fun B _ _ (f : PlainLocalUniversalRing O D Empty n →ₐ[O] B) => LocUnits 0 ((uQ O D Empty n).map f) (fun a => f (Ser.X O (.inr a))) →
      IsPlainLocalData 0 D.F B ((uQ O D Empty n).map f) fun a => f (Ser.X O (.inr a)))
    { map g _ h u := ((h fun v a => ok.unit_of_map g.toRingHom (u v a)).map ok g.toRingHom (·.localHom _) :)
      sep g s h u := .of_maps ok (fun i => (g i).toRingHom) s.eq s.cont u fun i => h i fun v a => ((u v a).map (g i).toRingHom :)
      triv f _ z _ := by simpa only [uQ, loc_map_of, z] using IsPlainLocalData.zero ok
      rigid := ?_ } fun B _ _ _ f _ => ?_
  · obtain ⟨s, r⟩ := Tr.rigid_isPlainLocalData D D.F ok
    refine ⟨s.disjSum .univ, fun B _ _ _ f ch nil m h z => Sum.forall.2 ⟨?_, nofun⟩⟩
    have m (a) : ((uQ O D Empty n).map f).co a ∈ maximalIdeal B := by rw [loc_co_map, uQ, loc_co_of]; exact m _
    have := r B _ ch nil m ⟨_, h (ok.locUnits m)⟩
    simp only [uQ, loc_co_map, loc_co_of] at this
    exact this fun a m => z _ (by simpa using m)
  · simp only [uQ, loc_map_of]
    exact imp_iff_right (ok.locUnits fun a => by rw [loc_co_of]; exact MC.ThinLocus.Cut.X_mem f _)
end

def withOrderParameter (P : Loc D.K n R) (t : Fin n → R) : Loc D.K n R := { P with t }

theorem map_withOrderParameter (f : R →ₐ[O] B) : (withOrderParameter P 0).map f = withOrderParameter (P.map f) 0 := congrArg (withOrderParameter (P.map f)) (funext fun _ => map_zero f)

variable [IsScal p O]

theorem co_eq {f : PlainLocalUniversalRing O D Empty n →ₐ[O] R} (e : (uQ O D Empty n).map f = P) (a) : f (Ser.X O (.inl a)) = P.co a := by rw [← e, loc_co_map, uQ, loc_co_of]

theorem plainLocal_algHom_ext₂ [IsLocalRing R] [AnalyticLocalRing O R] {f g : PlainLocalUniversalRing O D Empty n →ₐ[O] R} [IsLocalHom f] (e : (uQ O D Empty n).map f = (uQ O D Empty n).map g) : f = g :=
  Ser.hom_ext f g (Sum.forall.2 ⟨Lo.X_eq e, nofun⟩)

theorem exists_withOrderParameter [IsLocalRing R] [AnalyticLocalRing O R] (f : PlainLocalUniversalRing O D Empty n →ₐ[O] R) [IsLocalHom f] (t : Fin n → R) (m : ∀ j, t j ∈ maximalIdeal R) :
    ∃ g : PlainLocalUniversalRing O D Empty n →ₐ[O] R, IsLocalHom g ∧ (uQ O D Empty n).map g = withOrderParameter ((uQ O D Empty n).map f) t := by
  have s : ∀ a, Sum.elim (withOrderParameter ((uQ O D Empty n).map f) t).co Empty.elim a ∈ maximalIdeal R := by
    rintro ((a | j | ⟨v, g, a⟩) | ⟨⟨⟩⟩)
    exacts [Pl.uQ_map_co_mem_maximalIdeal f (.par a), m j, Pl.uQ_map_co_mem_maximalIdeal f (.c v g a)]
  generalize withOrderParameter ((uQ O D Empty n).map f) t = Q at s
  exact ⟨_, local_ev s, by simp only [uQ, loc_map_of, Ser.ev_X s, Sum.elim_inl, Lo.of_co]⟩

variable (O D n) in
def noT : PlainLocalUniversalRing O D Empty n →ₐ[O] PlainLocalUniversalRing O D Empty n := (exists_withOrderParameter (.id O (PlainLocalUniversalRing O D Empty n)) 0 fun _ => zero_mem _).choose
theorem map_zeroParameter_eq_withOrderParameter_zero : (uQ O D Empty n).map (noT n O D) = withOrderParameter (uQ O D Empty n) 0 := (exists_withOrderParameter (.id O (PlainLocalUniversalRing O D Empty n)) 0 fun _ => zero_mem _).choose_spec.2

theorem zeroParameter_X_eq_or : ∀ i, noT n O D (Ser.X O i) = Ser.X O i ∨ ∃ j, .inl (.t j) = i := by
  have k := loc_co_of fun a => (Ser.X O (.inl a) : PlainLocalUniversalRing O D Empty n)
  rintro ((a | j | ⟨v, g, a⟩) | ⟨⟨⟩⟩)
  exacts [.inl ((co_eq map_zeroParameter_eq_withOrderParameter_zero _).trans (k (.par a))), .inr ⟨j, rfl⟩, .inl ((co_eq map_zeroParameter_eq_withOrderParameter_zero _).trans (k (.c v g a)))]

theorem map_comps : (uQ O D Empty n).map (comps O D n) = withOrderParameter (uP O D Empty n).toLoc 0 := by
  have k (P Q : Pl D Empty n (PlainUniversalRingEmpty O D n)) (m : ∀ a, P.co a ∈ maximalIdeal _) (e : Q = { P with t := 0 }) : ((uP O D Empty n).map (Q.hom O)).toLoc = withOrderParameter P.toLoc 0 := by
    rw [Pl.map_hom] <;> subst e
    · rfl
    intro a
    have := m a
    rcases a with ((_ | _ | _) | _ | _ | _) | _ <;> first | exact this | exact zero_mem _
  rw [comps, Lo.map_comp, Lo.map_plainLocalToUniversal]
  exact k _ _ Pl.uP_mem' rfl

theorem comps_eq : comps O D n = (plainLocalToUniversal O D Empty n).comp (noT n O D) := plainLocal_algHom_ext₂ (by rw [map_comps, Lo.map_comp, map_zeroParameter_eq_withOrderParameter_zero, map_withOrderParameter, Lo.map_plainLocalToUniversal])

theorem ploc_le_ker_of_withT [IsCNL B] {f g : PlainLocalUniversalRing O D Empty n →ₐ[O] B} [IsLocalHom f] [IsLocalHom g] (l : conditionLocalIdeal₂ O n (cz D Z) ≤ RingHom.ker f) {t}
    (e : (uQ O D Empty n).map g = withOrderParameter ((uQ O D Empty n).map f) t) (z : ∀ j : Fin n, j.1 ∈ Z' → t j = 0) : conditionLocalIdeal₂ O n (cz D Z') ≤ RingHom.ker g := by
  obtain ⟨_, y, h, pa, q⟩ := Lo.exists_par_flag_of_ploc_le_ker f l
  have k : Lo.Flag (cz D Z') O B t y := ⟨z, h.modp, fun v => { h.loc v with }⟩
  rw [conditionLocalIdeal₂, sup_le_iff, Lo.std.plainLocalIdeal_le, Lo.ideal_le_ker, e, ← q]
  exact ⟨k.isPlLoc pa, k.ideal⟩

theorem conditionLocalIdeal_le_comap_zeroParameter : conditionLocalIdeal₂ O n (cz D .univ) ≤ (conditionLocalIdeal₂ O n (blk D 0)).comap (noT n O D) := fun _ m => Ideal.mem_comap.2 <| Lo.mem_of_forall_isLocalHom_eq_zero Lo.isNoetherianRing_quotient_ploc fun _ _ _ _ f _ l =>
  ploc_le_ker_of_withT (Z := ∅) (g := f.comp (noT n O D)) (t := 0) l (by rw [Lo.map_comp, map_zeroParameter_eq_withOrderParameter_zero, map_withOrderParameter]) (fun _ _ => rfl) m

theorem smoothAt_zeroParameter {𝔮} (q : Ideal.IsPrime 𝔮) (l : conditionLocalIdeal₂ O n (blk D 0) ≤ 𝔮) : SmoothAt (noT n O D) (conditionLocalIdeal₂ O n (cz D .univ)) (conditionLocalIdeal₂ O n (blk D 0)) 𝔮 := by
  refine smooth_disc Lo.isNoetherianRing_quotient_ploc Lo.isNoetherianRing_quotient_ploc q l conditionLocalIdeal_le_comap_zeroParameter _ zeroParameter_X_eq_or fun B _ _ _ κ _ l x m => ?_
  have := MC.ThinLocus.local_alg κ
  obtain ⟨θ, _, e⟩ := exists_withOrderParameter κ x m
  refine ⟨θ, ploc_le_ker_of_withT (Z' := ∅) l e nofun, plainLocal_algHom_ext₂ ?_, fun j => co_eq e _⟩
  have t : ((uQ O D Empty n).map κ).t = 0 := funext fun j => (cz_le_iff_mem.1 (le_sup_right.trans l)).1 j trivial
  rw [Lo.map_comp, map_zeroParameter_eq_withOrderParameter_zero, map_withOrderParameter, e, ← t]; rfl

variable (O D) in
theorem genericPrime_spec : (genericParallelLegIdeal O D).IsPrime ∧ conditionLocalIdeal₂ O _ (cz D .univ) ≤ genericParallelLegIdeal O D ∧ (p : PlainLocalUniversalRing O D Empty _) ∉ genericParallelLegIdeal O D ∧
    ∃ u ∉ genericParallelLegIdeal O D, ∀ Q : Ideal _, Q.IsPrime → conditionLocalIdeal₂ O _ (cz D .univ) ≤ Q → u ∉ Q → genericParallelLegIdeal O D ≤ Q := by
  have c : IsPar (cz D .univ) (2 * D.b) := isPar_auxCondition
  have pr := Lo.prime_diag (O := O) c
  have sm := Lo.smooth c pr (sup_le_sup_left (by rw [FlaggedLoci.diag_ideal]; exact le_sup_left) _) (Lo.avoids_diag c)
  obtain ⟨u, o, h⟩ := FlaggedLoci.exists_denom pr (Lo.isNoetherianRing_quotient_ploc (𝔠 := cz D .univ))
  refine ⟨(sm.regAt FlaggedLoci.reg_coef).isPrime_sat, le_sat pr, ?_, u, fun m => o (sat_le pr sm.mem le_rfl m), fun Q q l o r m => (q.mem_or_mem (l (h r m))).resolve_left o⟩
  rw [← map_natCast (Algebra.ofId O _), ← Ideal.mem_comap, genericParallelLegIdeal, sm.comap_sat, FlaggedLoci.coef_neg id, Lo.sat_self Ideal.isPrime_bot (pr.comap _) bot_le]
  exact NeZero.ne (p : O)

theorem closed_core {𝔶 : Ideal (PlainUniversalRingEmpty O D n)} (q : 𝔶.IsPrime) {X} (l : parallelDiagonalIdeal O 0 X S ≤ 𝔶) (all : ∀ v, v ∈ X) : 𝔶.comap (comps O D n) = maximalIdeal _ := by
  have m {r} (h : (Cond.diag { zero := .univ, modp := True }).Eqn O (uP O D Empty n).toLoc r) : r ∈ 𝔶 := l (Ideal.mem_sup_left (Ideal.mem_sup_right h.mem))
  have one (v g i) : (uP O D Empty n).δ v g i - 1 ∈ 𝔶 := l (Ideal.mem_sup_right (Ideal.subset_span ⟨v, all v, g, i, rfl⟩))
  have ce (v g j) : ((uP O D Empty n).c v g).e j ∈ 𝔶 := l <| Ideal.mem_sup_left <| Ideal.mem_sup_left <|
    Lo.mem_of_forall_isLocalHom_eq_zero (cuts_plainSolutionIdeal n O S).cnl.isNoetherianRing fun B _ _ _ f _ l => congrFun (((Lo.std.plainSolutionIdeal_le f).1 l).c_e v g) j
  refine (le_maximalIdeal (q.comap _).ne_top).antisymm (max_le (fun a k => by rw [Ideal.mem_comap, AlgHom.commutes]; exact m (.modp a trivial k)) (Sum.forall.2 ⟨fun a => ?_, nofun⟩))
  rw [Ideal.mem_comap, co_eq map_comps]
  generalize (uP O D Empty n).toLoc = P at m one ce
  obtain (_ | ⟨v, g, i⟩) | _ | ⟨v, g, ⟨i, k⟩ | j⟩ := a
  exacts [m .w, one v g i, zero_mem _, by
    simp only [Loc.co, ElementCoordinate.val, withOrderParameter, Matrix.sub_apply]
    obtain rfl | ne := eq_or_ne i k
    · simpa only [sub_add_sub_cancel, Matrix.one_apply_eq] using add_mem (m (.chr v g i)) (one v g i)
    · rw [Matrix.one_apply_ne ne, sub_zero]; exact m (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne))), ce v g j]

variable (S) in
abbrev fib (B : Bases O A) (𝔮 : Ideal (PlainLocalUniversalRing O D Empty (2 * D.b))) : Ideal (PlainUniversalRingEmpty O D (2 * D.b)) := sat (plainSolutionIdeal O 0 D.F S ⊔ 𝔮.map (comps O D _)) (B.pt 0 _)

variable {B : Bases O A} (U : Lo.IsUnobstructedBasePoint (B.pt 0 (2 * D.b)) (quiet D (0 + 2 * D.b)) S) {𝔮 : Ideal (PlainLocalUniversalRing O D Empty (2 * D.b))}
include U

theorem closed : (B.pt 0 (2 * D.b)).comap (comps O D _) = maximalIdeal _ := closed_core U.smooth.prime U.core fun _ => .inr (.inr (by unfold Const.N; omega))

theorem locus : IsLocus (B.pt 0 (2 * D.b)) (blk D 0) S (B.P 0 _ 0 S) := U.isLocus Lo.par_blk (Lo.blk_core.trans U.core)

theorem smooth_fib (q : 𝔮.IsPrime) (l : genericParallelLegIdeal O D ≤ 𝔮) : SmoothAt (comps O D _) 𝔮 (plainSolutionIdeal O 0 D.F S ⊔ 𝔮.map (comps O D _)) (B.pt 0 _) := by
  replace l := (genericPrime_spec O D).2.1.trans l
  have r := U.rel U.smooth.prime ((locus U).min.1.2.trans (locus U).le) le_rfl
  have s := r.comp (smoothAt_zeroParameter (r.prime.comap _) (r.le.trans (Ideal.comap_mono r.mem)))
  rw [← comps_eq] at s
  have k := Ideal.map_mono (f := comps O D _) (le_sup_right.trans l)
  rw [Cond.map_ideal, map_comps, cz_le_iff_mem] at k
  have k : (blk D 0).ideal O (uP O D Empty _).toLoc ≤ 𝔮.map (comps O D _) := (cz_le_iff_mem (Z := ∅)).2 ⟨nofun, k.2⟩
  have := s.sup ((le_maximalIdeal q.ne_top).trans (closed U).ge)
  rwa [sup_of_le_right l, conditionSolutionIdeal, sup_assoc, sup_of_le_right k] at this

theorem fib_spec (q : 𝔮.IsPrime) (l : genericParallelLegIdeal O D ≤ 𝔮) (hp : (p : PlainLocalUniversalRing O D Empty _) ∉ 𝔮) : (fib S B 𝔮).IsPrime ∧ plainSolutionIdeal O 0 D.F S ≤ fib S B 𝔮 ∧ fib S B 𝔮 ≤ B.pt 0 _ ∧
    (fib S B 𝔮).comap (comps O D _) = 𝔮 ∧ ∀ 𝔓 ∈ B.fibre S 𝔮, 𝔓 = fib S B 𝔮 := by
  have s := smooth_fib U q l
  have pr := s.isPrime_sat q hp (closed U)
  refine ⟨pr, le_sup_left.trans (le_sat s.prime), sat_le s.prime s.mem le_rfl, s.comap_sat.trans (Lo.sat_self q (s.prime.comap _) (s.le.trans (Ideal.comap_mono s.mem))), fun 𝔓 h => ?_⟩
  have := sat_le h.1.1.1 h.1.1.2 h.2
  exact (h.1.2 ⟨pr, le_sat s.prime⟩ this).antisymm this

theorem genericPrime_le_comap : genericParallelLegIdeal O D ≤ (B.P 0 _ 0 S).comap (comps O D _) := by
  rw [comps_eq, ← Ideal.comap_comapₐ, (locus U).comap]
  refine Ideal.span_le.2 fun r ⟨u, o, m⟩ => Ideal.subset_span ⟨noT _ O D u, fun k => o ?_, by rw [← map_mul]; exact conditionLocalIdeal_le_comap_zeroParameter m⟩
  have l := le_refl (conditionLocalIdeal₂ O (2 * D.b) (cz D .univ).diag)
  change u ∈ conditionLocalIdeal₂ O (2 * D.b) (cz D .univ).diag
  conv_lhs at l => rw [conditionLocalIdeal₂, FlaggedLoci.diag_ideal]
  generalize conditionLocalIdeal₂ O (2 * D.b) (cz D .univ).diag = J at l
  simp only [sup_le_iff, cz_le_iff_mem] at l
  rw [conditionLocalIdeal₂, FlaggedLoci.diag_ideal] at k
  refine (J.sub_mem_iff_right (sup_le l.1 (sup_le ((cz_le_iff_mem (Z := ∅)).2 ⟨nofun, l.2.1.2⟩) l.2.2) k)).1 (Ser.sub_mem (noT _ O D) (.id O _) (fun i => ?_) u)
  obtain e | ⟨j, rfl⟩ := zeroParameter_X_eq_or (O := O) i
  · simp [e]
  · rw [co_eq map_zeroParameter_eq_withOrderParameter_zero]; exact sub_mem J.zero_mem (l.2.1.1 j trivial)

theorem P_eq : B.P 0 _ 0 S = fib S B (genericParallelLegIdeal O D) := by
  obtain ⟨q, l, hp, -⟩ := genericPrime_spec O D
  obtain ⟨pr, ge, -, co, -⟩ := fib_spec U q le_rfl hp
  have L := locus U
  have le : fib S B (genericParallelLegIdeal O D) ≤ _ := sat_le L.min.1.1 (sup_le (le_sup_left.trans L.min.1.2) (Ideal.map_le_iff_le_comap.2 (genericPrime_le_comap U))) L.le
  have k := Ideal.map_le_iff_le_comap.2 ((le_sup_right.trans l).trans co.ge)
  rw [Cond.map_ideal, map_comps, cz_le_iff_mem] at k
  exact (L.min.2 ⟨pr, sup_le ge ((cz_le_iff_mem (Z := ∅)).2 ⟨nofun, k.2⟩)⟩ le).antisymm le

theorem general {X : Set (PlainUniversalRingEmpty O D (2 * D.b))} (c : X.Countable) : ∃ g : ℕ → _, (∀ i, g i ∉ genericParallelLegIdeal O D) ∧ ∀ 𝔮, genericParallelLegIdeal O D ≤ 𝔮 → (∀ i, g i ∉ 𝔮) →
    B.P 0 _ 0 S ≤ fib S B 𝔮 ∧ ∀ a ∈ X, a ∈ fib S B 𝔮 → a ∈ B.P 0 _ 0 S := by
  have q := (genericPrime_spec O D).1
  have ex (a) : ∃ g ∉ genericParallelLegIdeal O D, ∀ 𝔮, genericParallelLegIdeal O D ≤ 𝔮 → g ∉ 𝔮 → a ∈ fib S B 𝔮 → a ∈ fib S B (genericParallelLegIdeal O D) := by
    by_cases h : a ∈ fib S B (genericParallelLegIdeal O D)
    · exact ⟨1, q.one_notMem, fun _ _ _ _ => h⟩
    obtain ⟨g, o, k⟩ := TripodSolutions.EqualComponents.general_fibre (smooth_fib U q le_rfl) (closed U) h
    exact ⟨g, o, fun 𝔮 l o m => (o (k 𝔮 l (sat_mono (sup_le_sup_right le_sup_left _) le_rfl m))).elim⟩
  choose g o h using ex
  obtain ⟨f, sub⟩ := Set.countable_iff_exists_subset_range.1 c
  rw [P_eq U]
  refine ⟨g ∘ f, fun _ => o _, fun 𝔮 l o => ⟨sat_mono (sup_le_sup_left (Ideal.map_mono l) _) le_rfl, fun a m => ?_⟩⟩
  obtain ⟨i, rfl⟩ := sub m
  exact h _ 𝔮 l (o i)

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
