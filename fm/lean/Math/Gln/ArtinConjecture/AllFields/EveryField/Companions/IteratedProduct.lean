import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocus
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.CharacterSum
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.BoundaryPoint
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {u : D.B.PrimesAboveP D.K.K}
variable [Fact (7 ≤ p)] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))}
  [Ints p W] [Fits p W] [Big D W] {𝔅 : LocalAtP.Bases (OO W) A} {𝔜 : RankInduction₂.Chain (OO W) A}
open RingHom (ker)

set_option maxHeartbeats 800000 in
theorem exists_sum (inp : Inputs) (un : 𝔅.Under 𝔜) (𝔬 : FieldChoices 𝔨 𝔫) (dual a) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W _ S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ (C : CompleteFieldOverPadicComplex p) (ι : 𝕆 z.R →+* C), IsPoint ι → z.SpecialisesPrimeAbove (centreOf 𝔅 a S) ι →
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (_ : CharZero R) (_ : PComplete p R) (_ : Algebra (OO W) R) (φ : z.R →+* R) (_ : IsLocalHom φ)
      (f : L.Op.Witt p →+* R) (_ : IsLocalHom f) (ι' : 𝕆 R →+* C), (∀ c, φ (algebraMap (OO W) _ c) = algebraMap _ _ c) ∧ f = (MC.const W R).comp (algebraMap _ _) ∧
      IsPoint ι' ∧ ι'.comp (𝕆.map φ) = ι ∧ IsSum S W 𝔬 dual f _ (z.sol.toPar.map φ) fun T => measureRingMap φ (z.sys 𝔬 dual T) := by
  filter_upwards [ParallelLocusPoints.simples inp un a (2 * D.b), ParallelLocusPoints.isSum 𝔬 dual inp un (𝔜.base a (2 * D.b)) (.inl rfl), RankInduction₂.high_le (LocalAtP.Lo.eventually_far_un (𝔅.isBase a (2 * D.b))), RankInduction₂.high_le LocalAtP.JetLifting.far_based]
    with S ⟨_, leg, sim⟩ sum U bs 𝔣 z h C ι pt ⟨𝔯, pr, cen, on⟩
  replace sim := sim 𝔣 𝔫 _ leg.inner.ge le_rfl leg.prime₀
  have V := leg.unob
  have par := LocalAtP.Lo.par_blk (D := D) (b := 0) (n := 2 * D.b)
  have std : ({ RankInduction₂.blk D 0 with zero := .univ } : RankInduction₂.Cond D.K).Std (2 * D.b) 0 := ⟨fun _ _ _ => rfl, nofun⟩
  obtain ⟨N, lifts⟩ := LocalAtP.JetLifting.nice_par U bs V (un a _) ⟨std.valid, par.wt, par.cut, par.mem⟩ ((LocalAtP.Lo.le_core (𝔠 := { RankInduction₂.blk D 0 with zero := .univ }) (X := LocalAtP.quiet D (a + 2 * D.b)) (fun _ _ _ h => .inl (LocalAtP.Lo.blk_wt.1 h).1.1) nofun).trans U.core)
  have ge := (RankInduction₂.locus_mono (𝔠 := { zero := .univ }) (𝔠' := { RankInduction₂.blk D 0 with zero := .univ }) (ParallelLocusPoints.zero_le (fun _ => id) nofun) le_rfl V V (LocalAtP.TrivialZeros₂.TrivialZeroProductFormula.std _).valid (V.at_of_std std)).trans N.ge
  obtain ⟨Z, _, _, _, _, π, su, rfl⟩ : ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra (OO W) Z) (_ : IsCNL Z) (_ : IsDomain Z) (π : z.R →ₐ[OO W] Z), Function.Surjective π.toRingHom ∧ ker π = 𝔯 :=
    ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, inferInstance, Ideal.Quotient.mkₐ _ 𝔯, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have lπ := su.isLocalHom
  have : IsLocalHom π := ⟨lπ.1⟩
  obtain ⟨E, B, _, _, _, _, _, _, _, i, q, r, s, inj, li, lq, lr, e, e0, l, le⟩ := ParallelLocusPoints.gen_lift bs (z.s.comp (LocalAtP.toK _ D Empty _)) ⟨fun a u => .of_map (LocalAtP.toK _ D Empty _) a (z.loc.1 _ u)⟩
    (LocalAtP.JetLifting.good_par U ((U.mono par (LocalAtP.Lo.blk_core.trans U.core) LocalAtP.JetLifting.par_nil LocalAtP.JetLifting.empty_cond_ideal_le).trans z.val.1)) π (V.isCompleteNoetherianLocal_locus (V.at_of_std std)) N.ge N.prime.ne_top le_sup_left
    fun x m => Eq.ge lifts (cen.le m)
  have : IsAlgClosed (ResidueField z.R) := ParallelLocusPoints.res_up (ParallelLocusPoints.res_down inferInstance (Ser.const (OO W)).toRingHom fun c => ⟨_, AlgHom.commutes _ c⟩)
    z.s.toRingHom ⟨z.loc.1⟩ h.finite
  have : IsAlgClosed (ResidueField B) := ParallelLocusPoints.res_down (ParallelLocusPoints.res_up this _ lπ (.of_surjective _ su)) r.toRingHom (su.forall.2 fun a => ⟨_, e a⟩)
  have hp : (p : B) ∈ maximalIdeal B := fun u => PComplete.mem_maximalIdeal p z.R (li.1 _ (lq.1 _ (by rwa [map_natCast, map_natCast])))
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : B)).2 hp)
  obtain ⟨R, _, _, j, jinj, fin, lj, -⟩ := exists_normal_splits p B 1 Polynomial.monic_one
  have cnl : IsCNL R := {}
  let alg := (j.comp (algebraMap (OO W) B)).toAlgebra
  obtain ⟨k, hk⟩ : ∃ k : E →ₐ[OO W] R, ∀ a, k a = j (q a) := ⟨.comp ⟨j, fun _ => rfl⟩ q, fun _ => rfl⟩
  have lk : IsLocalHom k := ⟨fun a u => lq.1 a (lj.1 _ (hk a ▸ u))⟩
  have pc : PComplete p R := .of_mem (maximalIdeal R) (map_natCast j p ▸ map_nonunit j _ hp)
  have : IsLocalHom r.toRingHom := ⟨lr.1⟩
  have : IsLocalHom (q.comp i).toRingHom := ⟨fun a u => li.1 a (lq.1 _ u)⟩
  have lφ : IsLocalHom (k.comp i).toRingHom := ⟨fun a u => li.1 a (lk.1 _ u)⟩
  obtain ⟨ι, pt₁, rfl⟩ := exists_point_finite _ (.of_surjective _ su) pt on
  obtain ⟨ι', pt', eι⟩ := exists_point_finite j fin (ι := ι.comp (𝕆.map r.toRingHom)) 
    (let ⟨M, ρ, a, b, c⟩ := pt₁; ⟨M, ρ, a, b, fun k x m => c k _ (Ideal.le_comap_pow (𝕆.map r.toRingHom) k (by rwa [maximalIdeal_comap]))⟩) (((RingHom.injective_iff_ker_eq_bot j).1 jinj).trans_le bot_le)
  have lf : IsLocalHom ((MC.const W R).comp (algebraMap (L.Op.Witt p) W)) :=
    let _ := ((MC.const W R).comp (algebraMap (L.Op.Witt p) W)).toAlgebra; (inferInstance : IsLocalHom (algebraMap (L.Op.Witt p) R))
  have : CharZero C := (RingHom.charZero_iff (algebraMap ℂ_[p] C).injective).1 inferInstance
  refine ⟨R, _, cnl, inferInstance, (restrictToBase ι').charZero, pc, alg, _, lφ, _, lf, ι', (k.comp i).commutes, rfl, pt', RingHom.ext fun x => ?_, ?_⟩
  · have := RingHom.congr_fun eι (𝕆.map (q.comp i).toRingHom x)
    simp only [RingHom.comp_apply, 𝕆.map_map, show j.comp (q.comp i).toRingHom = (k.comp i).toRingHom from RingHom.ext fun _ => (hk _).symm,
      show r.toRingHom.comp (q.comp i).toRingHom = π.toRingHom from RingHom.ext e] at this
    exact this
  have l' := l.map k
  have := l'.loc
  have N' : RankInduction₂.Nice (RankInduction₂.Cond.locus { zero := .univ } (𝔜.pt a _) S) (ker (k.comp s)) (𝔜.pt a _) := by
    rw [le_antisymm (a := ker (k.comp s)) (fun x m => le ((map_eq_zero_iff j jinj).1 ((hk _).symm.trans m)))
      (LocalAtP.JetLifting.lifts_le.2 ⟨l'.le, fun x m => (AlgHom.congr_fun l'.eq x).trans ((hk _).trans ((congrArg j (e0 _ (cen.ge m))).trans j.map_zero))⟩)]
    exact { N with ge }
  have hg (x) : s (RankInduction₂.data _ _ _ x) = i (z.g x) := by
    rw [← LocalAtP.JetLifting.plainToLadder_data]
    exact (AlgHom.congr_fun l.eq _).trans (congrArg (fun y => i (z.s y)) (AlgHom.congr_fun (ParallelLocusPoints.toK_comp_dataP (p := p)) x))
  have v : IsVal 𝔣 𝔫 (RankInduction₂.data (OO W) D.K _).toRingHom (RankInduction₂.Cond.locus {} (𝔜.pt a _) S) s.toRingHom (i ∘ z.θ) := by
    refine ParallelLocusPoints.Fracs.isVal (fun T c => ?_) sim leg.prime₀ (leg.le.trans ((LocalAtP.JetLifting.nice_par U bs V (un a _) par (LocalAtP.Lo.blk_core.trans U.core)).1.ge.trans
      (LocalAtP.JetLifting.lifts_le.2 ⟨l.le, fun x m => (AlgHom.congr_fun l.eq x).trans ((congrArg i (z.val.1 m)).trans (map_zero i))⟩)))
    obtain ⟨x, y, ne, th, e⟩ := h.fracs leg sim T c
    exact ⟨x, y, (hg y).trans_ne ((map_ne_zero_iff i inj).2 ne), th, show s (RankInduction₂.data _ _ _ y) * i _ = s (RankInduction₂.data _ _ _ x) by rw [hg, hg, ← map_mul, e]⟩
  obtain ⟨θ, v'⟩ := ParallelLocusPoints.exists_val V sim N'
  have par : z.sol.toPar.map (k.comp i).toRingHom = ((RankInduction₂.uS (OO W) D.K _).map (k.comp s)).toPar := by
    rw [← z.par_eq]
    exact (congrArg (fun F => (RankInduction₂.uT (OO W) D.K (2 * D.b)).toPar.map (k ∘ F)) (funext hg)).symm.trans (congrArg (fun P => P.toPar.map (k.comp s)) (RankInduction₂.map_data (O := OO W) (F := D.K) (n := 2 * D.b)))
  rw [par]
  refine sum _ _ _ rfl N' ⟨𝔣, θ, v', fun c c' le t => (CoreGluing.coeff_measureRingMap ..).trans ((congrArg _ ((h.isSys 𝔬 dual z).2 c c' le t)).trans (ParallelLocusPoints.val_rel sim v v' k.toRingHom (fun _ => rfl) ?_))⟩
  cases dual
  exacts [𝔬.central (𝔬.isSeq le t), 𝔬.central_dual (𝔬.isSeq le t)]

end ArtinAllFields.EF.Companions₂
