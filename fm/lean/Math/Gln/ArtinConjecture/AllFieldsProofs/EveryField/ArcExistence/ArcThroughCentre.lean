import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.HomogeneousEvaluation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ArcFrame
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.LeadingForm
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.SmoothPointLift
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.LineThroughPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem arc_through [Big D W] (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W (2 * D.b) S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ f ∉ 𝔅.P a _ 0 S, ∃ h ∉ centreOf 𝔅 a S,
    ∀ (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C), Function.Injective e → IsPoint e →
      (∀ c : W, e (algebraMap (OO W) (𝕆 (OO W)) (MC.const W (OO W) c)) = algebraMap ℂ_[p] C (Ints.e c)) →
    ∀ q : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C, centreOf 𝔅 a S ≤ RingHom.ker q → q h ≠ 0 →
      q.comp (algebraMap (OO W) _) = e.comp (algebraMap (OO W) (𝕆 (OO W))) →
      (∀ i, q ((uP (OO W) D Empty _).t i) = 0) →
      ((Ideal.Quotient.mk (RingHom.ker q)).comp (algebraMap (OO W) (PlainUniversalRingEmpty (OO W) D (2 * D.b)))).Finite →
      (∀ r, ‖q r‖ ≤ 1) → (∀ r ∈ maximalIdeal (PlainUniversalRingEmpty (OO W) D (2 * D.b)), ‖q r‖ < 1) →
    ∃ α : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C⟦X⟧, ctr α = q ∧ 𝔅.P a _ 0 S ≤ RingHom.ker α ∧ α f ≠ 0 ∧
      α.comp (algebraMap (OO W) _) = (PowerSeries.C : C →+* C⟦X⟧).comp (q.comp (algebraMap (OO W) _)) ∧
      (∀ i, α ((uP (OO W) D Empty _).t i) ≠ 0) ∧ (∀ r n, ‖PowerSeries.coeff n (α r)‖ ≤ 1) ∧
      ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V →
        (∀ dual i g, α (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g) =
          PowerSeries.C (q (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g))) ∧
        ∃ J : Matrix _ _ C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧ ∀ g : u.K.fixingSubgroup,
          J * Gal.toMat (α ∘ (uP (OO W) D Empty _).t) (cond (!An.inP u) (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)⁻¹).y.map α)ᵀ (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α)) = (Gal.toMat (α ∘ (uP (OO W) D Empty _).t) (cond (!An.inP u) (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)⁻¹).y.map α)ᵀ (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α))).map (PowerSeries.C ·.constantCoeff) * J := by
  filter_upwards [(LocalAtP.Lo.eventually_far_un (𝔅.isBase a (2 * D.b))).filter_mono inf_le_left] with S U
  intro 𝔣 _ _ f hf
  let b₀ : RankInduction₂.Cond D.K := RankInduction₂.blk D 0
  let c₀ : RankInduction₂.Cond D.K := { RankInduction₂.blk D 0 with zero := .univ }
  have par : LocalAtP.IsPar b₀ (2 * D.b) := LocalAtP.Lo.par_blk
  have par₀ : LocalAtP.IsPar c₀ (2 * D.b) := ⟨⟨par.gap, par.tie⟩, par.wt, par.cut, par.mem⟩
  let P := uP (OO W) D Empty (2 * D.b)
  have hI : b₀.ideal (OO W) P.toLoc ≤ c₀.ideal (OO W) P.toLoc := by
    refine Ideal.span_mono fun r e => ?_
    cases e with
    | w => exact .w
    | tri v g i k o => exact .tri v g i k o
    | chr v g i => exact .chr v g i
    | tors v g i h => exact .tors v g i h
    | wt v g i h a b => exact .wt v g i h a b
    | zero j h => exact absurd h (by simp [b₀, RankInduction₂.blk])
    | cut v g i k h => exact .cut v g i k h
    | half v g i k a b => exact .half v g i k a b
    | tie v g i k a => exact .tie v g i k a
    | modp a h x => exact .modp a h x
  have hI' : c₀.ideal (OO W) P.toLoc ≤ b₀.ideal (OO W) P.toLoc ⊔ Ideal.span (Set.range P.t) := by
    refine Ideal.span_le.2 fun r e => ?_
    cases e with
    | w => exact Ideal.mem_sup_left (Ideal.subset_span .w)
    | tri v g i k o => exact Ideal.mem_sup_left (Ideal.subset_span (.tri v g i k o))
    | chr v g i => exact Ideal.mem_sup_left (Ideal.subset_span (.chr v g i))
    | tors v g i h => exact Ideal.mem_sup_left (Ideal.subset_span (.tors v g i h))
    | wt v g i h a b => exact Ideal.mem_sup_left (Ideal.subset_span (.wt v g i h a b))
    | zero j h => exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
    | cut v g i k h => exact Ideal.mem_sup_left (Ideal.subset_span (.cut v g i k h))
    | half v g i k a b => exact Ideal.mem_sup_left (Ideal.subset_span (.half v g i k a b))
    | tie v g i k a => exact Ideal.mem_sup_left (Ideal.subset_span (.tie v g i k a))
    | modp a h x => exact Ideal.mem_sup_left (Ideal.subset_span (.modp a h x))
  have l : b₀.ideal (OO W) P.toLoc ≤ 𝔅.pt a _ := LocalAtP.Lo.blk_core.trans U.core
  have l₀ : c₀.ideal (OO W) P.toLoc ≤ 𝔅.pt a _ := hI'.trans (sup_le l (Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact U.core (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (.zero j trivial)))))))
  have L := U.isLocus par l
  have L₀ := U.isLocus par₀ l₀
  let 𝔭 := LocalAtP.parallelLocus 0 (𝔅.pt a (2 * D.b)) c₀ S
  have q₀ : 𝔭.IsPrime := L₀.min.1.1
  let I := LocalAtP.conditionSolutionIdeal (OO W) 0 D.F b₀ S (n := 2 * D.b) (J := Empty)
  have hsat₀ : sat (LocalAtP.conditionSolutionIdeal (OO W) 0 D.F c₀ S) 𝔭 = 𝔭 := (L₀.smooth 𝔭 q₀ le_rfl L₀.le L₀.avoids).2
  have hP𝔭 : 𝔅.P a _ 0 S ≤ 𝔭 := U.mono par₀ l₀ par hI
  have hI𝔭 : I ≤ 𝔭 := (sup_le_sup_left hI _).trans L₀.min.1.2
  have hsat : sat I 𝔭 = 𝔅.P a _ 0 S := (L.smooth 𝔭 q₀ hP𝔭 L₀.le L₀.avoids).2
  have sm := U.rel q₀ hI𝔭 L₀.le
  have := sm.cnl
  have : IsNoetherianRing (PlainUniversalRingEmpty (OO W) D (2 * D.b) ⧸ I) := by
    obtain ⟨_, _, π, _, _, hπ, -⟩ := sm.jac
    exact isNoetherianRing_of_surjective _ _ π hπ
  obtain ⟨v, hv, hlift⟩ := exists_lift (LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b)).toRingHom hI𝔭 sm.le sm.jac
  obtain ⟨uc, huc, hclear⟩ := exists_clear (I := I) (𝔭 := 𝔭)
  have gen : ∀ r ∈ 𝔭, ∃ u ∉ 𝔭, u * r ∈ I ⊔ Ideal.span (Set.range P.t) := fun r hr => by
    rw [← hsat₀] at hr
    obtain ⟨u, hu, h⟩ := (mem_sat inferInstance).1 hr
    exact ⟨u, hu, (sup_le (le_sup_of_le_left le_sup_left) (hI'.trans (sup_le_sup_right le_sup_right _))) h⟩
  obtain ⟨m, w, hw, Q, hQ, hwf, ν, hν⟩ := exists_lead P.t hI𝔭 (fun j => (L₀.t_mem j).2 trivial) gen (f := f) (hsat ▸ hf)
  refine ⟨v * uc * (w * Q.coeff ν), fun h => ?_, ?_⟩
  · rcases q₀.mem_or_mem h with h | h <;> rcases q₀.mem_or_mem h with h | h <;> contradiction
  intro C e _ _ _ q hq hqh hqe hqt hfin hle hlt
  have := RingHom.ker_isPrime q
  let B := PlainUniversalRingEmpty (OO W) D (2 * D.b) ⧸ RingHom.ker q
  have : IsCNL B := isCNL_of_finite_of_isDomain _ hfin
  have loc (x : PlainUniversalRingEmpty (OO W) D (2 * D.b)) (h : IsUnit (Ideal.Quotient.mk (RingHom.ker q) x)) : IsUnit x := by
    by_contra hx
    obtain ⟨y, hy⟩ := h.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (RingHom.ker q)), Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hy
    have h1 := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top q) hy
    have h2 := sub_mem (Ideal.mul_mem_right y _ ((IsLocalRing.mem_maximalIdeal x).2 hx)) h1
    rw [sub_sub_cancel] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have hB : IsLocalHom (algebraMap (OO W) B) := ⟨fun o h => by
    have := (loc _ h).map (Ser.const (OO W))
    simpa using this⟩
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top q)
  have : IsDomain B := Ideal.Quotient.isDomain (RingHom.ker q)
  let val : B →+* C := Ideal.Quotient.lift (RingHom.ker q) q fun _ h => h
  have hval : Function.Injective val := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have : CharZero C.C := charZero_of_injective_ringHom (algebraMap ℂ_[p] C.C).injective
  have : Infinite B := Infinite.of_injective (Nat.cast : ℕ → B) fun i j h => by
    have := congrArg val h
    rw [map_natCast, map_natCast] at this
    exact Nat.cast_injective this
  let f₀ : LocalAtP.PlainLocalUniversalRing (OO W) D Empty (2 * D.b) →ₐ[OO W] B := (Ideal.Quotient.mkₐ (OO W) (RingHom.ker q)).comp (LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b))
  have hf₀ : IsLocalHom f₀ := ⟨fun x h => IsUnit.of_map (LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b)) x (loc _ h)⟩
  have h₀ : LocalAtP.conditionLocalIdeal₂ (OO W) (2 * D.b) c₀ ≤ RingHom.ker f₀ := fun x hx => by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq (L₀.min.1.2 ((U.rel q₀ L₀.min.1.2 L₀.le).le hx)))
  have hne {x} (hx : q x ≠ 0) : Ideal.Quotient.mk (RingHom.ker q) x ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.1 h)
  rw [map_mul, map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hqh
  obtain ⟨⟨qv, quc⟩, qw, qν⟩ := hqh
  let R := Q.map (Ideal.Quotient.mk (RingHom.ker q))
  obtain ⟨c, hc⟩ : ∃ c : Fin (2 * D.b) → B, MvPolynomial.eval c (R * ∏ j, MvPolynomial.X j) ≠ 0 := by
    by_contra! h
    have hR : R ≠ 0 := fun h => hne qν (by rw [← MvPolynomial.coeff_map]; exact congrArg (MvPolynomial.coeff ν) h)
    exact mul_ne_zero hR (Finset.prod_ne_zero_iff.2 fun j _ => MvPolynomial.X_ne_zero j)
      (MvPolynomial.funext fun x => by rw [h x, map_zero])
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hc
  simp only [MvPolynomial.eval_X] at hc
  obtain ⟨β, hβl, hβ, hβ0, hβt, hβc, hβd⟩ := exists_line (𝔠 := b₀) f₀ (by simp [b₀, RankInduction₂.blk]) (by simp [b₀, RankInduction₂.blk]) h₀ c
  obtain ⟨δ, hδ, α₀, hα₀I, hα₀0, hα₀f⟩ := hlift (Ideal.Quotient.mk (RingHom.ker q)) Ideal.Quotient.mk_surjective
    (hI𝔭.trans hq |>.trans (Ideal.mk_ker (I := RingHom.ker q)).ge) (hne qv) β.toRingHom hβ hβ0
  have alg (o : OO W) : α₀ (algebraMap (OO W) _ o) = algebraMap (OO W) B⟦X⟧ o := by
    rw [← (LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b)).commutes o]
    refine (hα₀f _).trans ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, β.commutes, PowerSeries.algebraMap_apply, rescale_C']
  let α' : PlainUniversalRingEmpty (OO W) D (2 * D.b) →ₐ[OO W] B⟦X⟧ := ⟨α₀, alg⟩
  have : IsLocalHom α' := ⟨fun x h => loc x (hα₀0 x ▸ h.map PowerSeries.constantCoeff)⟩
  let α : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C⟦X⟧ := (PowerSeries.map val).comp α₀
  have hinj : Function.Injective (PowerSeries.map val) := fun F G h => PowerSeries.ext fun i => hval (by
    simpa using congrArg (PowerSeries.coeff i) h)
  have cc (r) : PowerSeries.constantCoeff (α r) = q r := by
    show PowerSeries.constantCoeff (PowerSeries.map val (α₀ r)) = q r
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα₀0]
    rfl
  have up := LocalAtP.Lo.map_plainLocalToUniversal (O := OO W) (D := D) (n := 2 * D.b)
  have et (j) : α₀ (P.t j) = PowerSeries.C (c j * δ) * PowerSeries.X := by
    rw [show P.t j = LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b) ((LocalAtP.uQ (OO W) D Empty (2 * D.b)).t j) from (congrArg (·.t j) up).symm]
    refine (hα₀f _).trans ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hβt, map_mul, rescale_C', PowerSeries.rescale_X, map_mul, mul_assoc]
  have ec (v g i k) : ∃ b, α₀ ((P.c v g).y i k) = PowerSeries.C b := by
    rw [show (P.c v g).y i k = LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b) (((LocalAtP.uQ (OO W) D Empty (2 * D.b)).c v g).y i k) from (congrArg (fun L => (L.c v g).y i k) up).symm]
    exact ⟨_, (hα₀f _).trans (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hβc, rescale_C'])⟩
  have ed (v g i) : ∃ b, α₀ (P.δ v g i) = PowerSeries.C b := by
    rw [show P.δ v g i = LocalAtP.plainLocalToUniversal (OO W) D Empty (2 * D.b) ((LocalAtP.uQ (OO W) D Empty (2 * D.b)).δ v g i) from (congrArg (fun L => L.δ v g i) up).symm]
    exact ⟨_, (hα₀f _).trans (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hβd, rescale_C'])⟩
  have hform : α₀ (MvPolynomial.eval P.t Q) ≠ 0 := by
    rw [MvPolynomial.map_eval, Function.comp_def, show (fun j => α₀ (P.t j)) = fun j => PowerSeries.C (c j * δ) * PowerSeries.X from funext et,
      eval_mul_const (hQ.map α₀)]
    refine mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) fun h => ?_
    have h' := congrArg PowerSeries.constantCoeff h
    rw [map_zero, MvPolynomial.map_eval, MvPolynomial.map_map] at h'
    simp only [Function.comp_def, PowerSeries.constantCoeff_C] at h'
    rw [show PowerSeries.constantCoeff.comp α₀ = Ideal.Quotient.mk (RingHom.ker q) from RingHom.ext hα₀0,
      eval_mul_const (hQ.map _)] at h'
    exact mul_ne_zero (pow_ne_zero _ hδ) hc.1 h'
  refine ⟨α, RingHom.ext cc, fun r hr => ?_, ?_, ?_, fun j => ?_, fun r i => ?_, fun u _ => ?_⟩
  · rw [← hsat] at hr
    have h := hα₀I (hclear r hr)
    rw [RingHom.mem_ker, map_mul, mul_eq_zero] at h
    have h1 : α₀ uc ≠ 0 := fun h => hne quc (by rw [← hα₀0, h, map_zero])
    show PowerSeries.map val (α₀ r) = 0
    rw [h.resolve_left h1, map_zero]
  · intro h
    refine hform ?_
    have hf0 : α₀ f = 0 := hinj (by rw [map_zero]; exact h)
    have := hα₀I hwf
    rw [RingHom.mem_ker, map_sub, map_mul, hf0, mul_zero, zero_sub, neg_eq_zero] at this
    exact this
  · ext1 o
    show PowerSeries.map val (α₀ (algebraMap (OO W) _ o)) = PowerSeries.C (q (algebraMap (OO W) _ o))
    rw [alg, PowerSeries.algebraMap_apply, PowerSeries.map_C]
    rfl
  · intro h
    have : α₀ (P.t j) = 0 := hinj (by rw [map_zero]; exact h)
    rw [et, mul_eq_zero, or_iff_left PowerSeries.X_ne_zero, map_eq_zero_iff _ PowerSeries.C_injective, mul_eq_zero] at this
    exact this.elim (hc.2 j (Finset.mem_univ j)) hδ
  · show ‖PowerSeries.coeff i (PowerSeries.map val (α₀ r))‖ ≤ 1
    rw [PowerSeries.coeff_map]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (PowerSeries.coeff i (α₀ r))
    rw [← hx]
    exact hle x
  · obtain ⟨hch, hJ⟩ := arc_frame 𝔣 α' val α (fun _ => rfl) (le_sup_left.trans hα₀I) (le_sup_right.trans hα₀I)
      (fun j => by rw [show α' (P.t j) = α₀ (P.t j) from rfl, et, map_mul, PowerSeries.constantCoeff_X, mul_zero]) ec ed u
    exact ⟨fun dual i g => by rw [hch dual i g, cc], hJ⟩

end ArtinAllFieldsProofs.ArcExistence
