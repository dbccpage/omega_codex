import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.MeasureDivisibility.GenericLift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
namespace ArtinAllFields.EF.Companions₂.ParallelLocusPoints
open ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
variable {p n b : ℕ} [Fact p.Prime] {O R R' : Type} [CommRing O] [CommRing R] [CommRing R'] {D : Setting p} {A : D.Cls} {S : D.K.Lev}

theorem le_sat' {I J : Ideal R} {x} (m : x ∈ sat I J) (ne : x ≠ 0) : I ≤ sat I J := fun a h =>
  Ideal.subset_span ⟨1, fun o => ne (by simpa [sat, J.eq_top_iff_one.2 o] using m), by rwa [one_mul]⟩

theorem conductor [IsDomain R] (s : O →+* R) (fin : s.Finite) (fr : ∀ r, ∃ a b, s b ≠ 0 ∧ s b * r = s a) : ∃ d, s d ≠ 0 ∧ ∀ r, ∃ a, s d * r = s a := by
  let := s.toAlgebra
  obtain ⟨t, sp⟩ := fin
  choose a b ne e using fr
  refine ⟨∏ r ∈ t, b r, by simp [Finset.prod_eq_zero_iff, ne], fun r => ?_⟩
  induction sp.ge (Submodule.mem_top (x := r)) using Submodule.span_induction with
  | mem r m => obtain ⟨c, k⟩ := Finset.dvd_prod_of_mem b m; exact ⟨a r * c, by rw [k, map_mul, map_mul, ← e]; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ h k => exact ⟨h.choose + k.choose, by rw [map_add, ← h.choose_spec, ← k.choose_spec, mul_add]⟩
  | smul c x _ h => exact ⟨c * h.choose, by rw [map_mul, ← h.choose_spec]; exact mul_left_comm _ (s c) x⟩

theorem local_of_comp [IsLocalRing O] [IsLocalRing R] [IsLocalRing R'] (s : O →+* R) (int : s.IsIntegral) (φ : R →+* R') (h : ∀ a, IsUnit (φ (s a)) → IsUnit a) : IsLocalHom φ := by
  have : IsLocalHom (φ.comp s) := ⟨h⟩
  have := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' s int ((maximalIdeal R').comap φ) (by rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)
  exact ⟨fun _ u => by_contra fun n => (eq_maximalIdeal this).ge n u⟩

section
open ArtinSoluble.L ArtinSoluble.L.Blk
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {w : Blk.weil K}
theorem deg_zero (h : ‖(recip w : K)‖ = 1) : deg w.1 = 0 := by
  have := norm_recip w
  rwa [h, one_pow, eq_comm, zpow_eq_one_iff_right₀ p.cast_nonneg (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_eq_zero] at this

theorem cyc_zpow (d : deg w.1 = 0) (k : ℤ) : ((MC.fixingCyclotomicCharacter (weilToGalois w) ^ k).1 : ℚ_[p]) = Algebra.norm ℚ_[p] (recip w : K) ^ k := by
  rw [algNorm_recip, d, zpow_zero, mul_one]; exact map_zpow (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom ℤ_[p])) _ k

theorem mono_shift (m : Emb p K → ℤ) (k : ℤ) (d : deg w.1 = 0) :
    Blk.mono (m · + k) (recip w) = Blk.mono m (recip w) * algebraMap ℚ_[p] _ ((MC.fixingCyclotomicCharacter (weilToGalois w) ^ k).1 : ℚ_[p]) := by
  rw [cyc_zpow d, map_zpow₀, Algebra.norm_eq_prod_embeddings, ← Finset.prod_zpow, Blk.mono, Blk.mono, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => zpow_add₀ (by simp) ..

theorem det_artin_reciprocity {ι : Type} [Fintype ι] [DecidableEq ι] [IsCNL R] (x : MatRep K.fixingSubgroup ι R) (c : ∀ i k, IsCont R (x · i k)) (w : Blk.weil K) :
    (x (art K (recip w))).det = (x (weilToGalois w)).det := by
  have c : IsCont R fun g => (x g).det := IsCont.det c
  let _ : WithIdeal R := ⟨maximalIdeal R⟩
  have : T2Space R := (IsAdic.isHausdorff_iff (I := maximalIdeal R) rfl).1 inferInstance
  have ad : IsAdic (maximalIdeal R) := rfl
  have c : Continuous fun g => (x g).det := continuous_iff_continuousAt.2 fun g => (ad.hasBasis_nhds _).tendsto_right_iff.2 fun n _ => by
    obtain ⟨N, -, -, c⟩ := c
    exact (c n g).mono fun y e => ⟨_, Ideal.pow_right_mono (Ring.jacobson_le_of_isMaximal _) n (Ideal.mul_le_inf e).1, add_sub_cancel ..⟩
  exact congrArg Units.val (onUnits_recip ⟨(Matrix.detMonoidHom.comp x).toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩ w)

theorem exists_inertia (v : RankInduction₂.WildPrime D.K) : ∃ g : Gal.Dec v.1, g.1.1 ∈ v.1.place.I ∧ Function.Injective fun k : ℤ => (D.K.ε g.1 ^ k).1 := by
  obtain ⟨g, -, e⟩ := D.B.exists_place v.2
  have e : v.1.place = D.B.place g := by first | exact e | exact e.symm
  obtain ⟨w, hw⟩ := recip_surjective (K := D.B.fld D.K.K g) (.mk0 (algebraMap ℚ_[p] _ (p + 1 : ℕ)) ((map_ne_zero _).2 (Nat.cast_ne_zero.2 p.succ_ne_zero)))
  have d : deg w.1 = 0 := deg_zero (by rw [hw, Units.val_mk0, norm_algebraMap', Padic.norm_natCast_eq_one_iff]; simp)
  have m : D.B.dec g (weilToGalois w) ∈ v.1.place.I := e ▸ D.B.dec_mem_I.2 ((exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩)
  refine ⟨⟨D.B.loc D.K.K g (weilToGalois w), by first | exact Place.I_le_D _ m | exact ⟨Place.I_le_D _ m, Subtype.property _⟩⟩, m, fun a c h => ?_⟩
  simp only [show D.K.ε (D.B.loc D.K.K g (weilToGalois w)) = MC.fixingCyclotomicCharacter (weilToGalois w) from D.B.eps_dec] at h
  have := cyc_zpow d a
  rw [h, cyc_zpow d, hw, Units.val_mk0, Algebra.norm_algebraMap] at this
  refine (zpow_right_strictMono₀ (a := (p + 1 : ℚ) ^ Module.finrank ℚ_[p] (D.B.fld D.K.K g)) (one_lt_pow₀ (by simp [NeZero.pos]) Module.finrank_pos.ne')).injective ?_
  exact _root_.Rat.cast_injective (α := ℚ_[p]) (by simpa using this.symm)
end

open Gal RankInduction₂ LocalAtP LocalAtP.JetLifting
variable [IsScal p O] {𝔶 𝔮 : Ideal (𝒰 O D.K n)} {𝔓 : Ideal (PlainUniversalRing O D Empty n)}

theorem sep (v) {i k : Fin (n + 1)} (h : ∀ g, (uQ O D Empty n).δ v g i - (uQ O D Empty n).δ v g k ∈ conditionLocalIdeal₂ O n (RankInduction₂.blk D b).diag) : i = k := by
  let 𝔠 : Cond D.K := { wt v i := some ((if up v.1 then 1 else -1) * D.κ * (D.b + b - i : ℤ)) }
  have c : IsPar 𝔠 n := by
    refine ⟨⟨fun v i _ k _ h x y => ?_, nofun⟩, fun v i => ?_, fun _ => rfl, fun _ => .rfl⟩
    · have := Int.le_of_dvd one_pos (a := D.κ) ⟨(if up v.1 then 1 else -1) * (i - k), by linear_combination Option.some.inj x - Option.some.inj y⟩
      have := D.two_le_κ
      omega
    · simp only [𝔠, Lo.up_base, if_true, one_mul, Option.map_some, mul_assoc]
  have le : conditionLocalIdeal₂ O n (RankInduction₂.blk D b).diag ≤ conditionLocalIdeal₂ O n 𝔠.diag := sup_le_sup_left (Ideal.span_mono fun r e => by
    cases e with
    | w => exact .w
    | tri v g i k o => exact .tri v g i k o
    | chr => exact .chr ..
    | tors v g j t => exact .tors v g j t
    | wt v g i h a m => exact .wt v g i h (congrArg some (Lo.blk_wt.1 a).2) m
    | cut v g i k a => exact .cut v g i k a
    | zero _ f | half _ _ _ _ f | tie _ _ _ _ f | modp _ f => exact False.elim f) _
  obtain ⟨g, m, inj⟩ := exists_inertia v
  have q := Lo.prime_diag (O := O) c
  have bot := (Lo.smooth_diag c q le_rfl).comap_sat
  rw [Lo.sat_self q q le_rfl, FlaggedLoci.coef_neg (𝔠 := 𝔠) id, Lo.sat_self Ideal.isPrime_bot (q.comap _) bot_le] at bot
  have w (i) : _ ∈ conditionLocalIdeal₂ O n 𝔠.diag := Ideal.mem_sup_right (Ideal.subset_span (.wt v g i _ rfl m))
  have := sub_mem (le (h g)) (sub_mem (w i) (w k))
  rw [sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel, epow, epow, ← map_sub] at this
  have zp : Function.Injective (padicIntHom p O) := (injective_iff_map_eq_zero _).2 fun x e => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ (NeZero.ne (p : O))) e
  have := mul_left_cancel₀ (by have := D.two_le_κ; split <;> omega) (inj (zp (sub_eq_zero.1 (bot.le this))))
  omega

theorem toK_comp_dataP : (toK O D Empty n).comp (plainDataHom O D n) = plainDataHom O D n := by
  refine (Dat.hom_map _).symm.trans (congrArg (Dat.hom O) ?_)
  refine (congrArg (Dat.map (toK O D Empty n)) (Dat.map_hom (RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans ?_
  exact (Sol.dat_map _ (toK O D Empty n).toRingHom).symm.trans (congrArg (·.dat) (map_toK_eq_plain (O := O) (D := D) (n := n)))

theorem hecke_eq (l : Lifts 𝔮 𝔓) : hecke 𝔮 = 𝔓.comap (plainDataHom O D n) := by
  rw [← toK_comp_dataP, hecke, ← plainToLadder_data]; exact congrArg (Ideal.comap (plainDataHom O D n)) l

theorem mat_eq [Algebra O R] {s : 𝒰 O D.K n →ₐ[O] R} {P : _ →ₐ[O] R} (e : s.comp (plainToLadder O D n) = P.comp (toK O D Empty n)) :
    ((uS O D.K n).map s).mat = ((uP O D Empty n).map P).mat := by
  have k {U V : Type} [CommRing V] (Q : Pl D Empty n U) (X : Sol D.K n V) (f : U → V) (s : V → R) (e : Q.map f = plain X Empty.elim) :
    (X.map s).mat = (Q.map (s ∘ f)).mat := (congrArg (fun P => (P.map s).mat) e).symm
  rw [Pl.map_toSol, k _ _ _ s map_plainToLadder, k _ _ _ P map_toK_eq_plain, ← AlgHom.coe_comp, e, AlgHom.coe_comp]

structure Leg (A : D.Cls) (b : ℕ) (S : D.K.Lev) (𝔶 𝔮 : Ideal (𝒰 O D.K n)) (𝔓 : Ideal (PlainUniversalRing O D Empty n)) : Prop where
  level : D.IsLevel A.set S
  large : S.Large
  unob : IsUnobstructed₃ 𝔶 S
  lifts : Lifts 𝔮 𝔓
  nice : Nice ((RankInduction₂.blk D b).locus 𝔶 S) 𝔮 𝔶
  inner : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔮 𝔶
  le : Cond.locus {} 𝔶 S ≤ (RankInduction₂.blk D b).locus 𝔶 S
  flag : Cond.all O n {} S ≤ (RankInduction₂.blk D b).locus 𝔶 S
  prime₀ : (Cond.locus {} 𝔶 S).IsPrime
  prime₁ : ((RankInduction₂.blk D b).locus 𝔶 S).IsPrime
  reg₀ : IsNoetherianRing (_ ⧸ hecke (Cond.locus {} 𝔶 S)) → RegAt (hecke (Cond.locus {} 𝔶 S)) (hecke 𝔮)
  reg₁ : IsNoetherianRing (_ ⧸ hecke ((RankInduction₂.blk D b).locus 𝔶 S)) → RegAt (hecke ((RankInduction₂.blk D b).locus 𝔶 S)) (hecke 𝔮)
  prime : 𝔓.IsPrime
  sol : conditionSolutionIdeal O 0 D.F (RankInduction₂.blk D b) S ≤ 𝔓
  char : (p : PlainUniversalRing O D Empty n) ∉ 𝔓
  t : ∀ j, (uP O D Empty n).t j ∉ 𝔓
  reg : RegAt 𝔓 𝔓
  lift : ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra O R] (P : _ →ₐ[O] R) [IsLocalHom P], 𝔓 ≤ RingHom.ker P → ∃ s, IsLift S s (P.comp (toK O D Empty n)) ∧ 𝔮 ≤ RingHom.ker s

theorem exists_leg {𝔅 : Bases O A} {𝔜 : RankInduction₂.Chain O A} (un : 𝔅.Under 𝔜) (a n b) : ∀ᶠ S in high A, ∃ 𝔮, Leg A b S (𝔜.pt a n) 𝔮 (𝔅.P a n b S) := by
  have y := 𝔜.base a n
  filter_upwards [high_le (Lo.eventually_far_un (𝔅.isBase a n)), high_le far_based, high_le y.eventually_isUnobstructed, high_le far_isLevel,
    (mem_inf_of_right (mem_principal_self _) : _ ∈ high A)] with S U bs V lev large
  have c := Lo.par_blk (D := D) (b := b) (n := n)
  have l := (Lo.blk_core (b := b)).trans U.core
  have I := U.isLocus c l
  obtain ⟨N, L⟩ := nice_par U bs V (un a n) c l
  have a₀ := Rat.Mn.sheet_at V
  have a₁ := Rat.Mn.blk_at (b := b) V
  have le := locus_mono (le_sup_right.trans (f_ideal map_plainToLadder).le) le_rfl V V a₀.1 a₁
  have tr (x) : plainToLadder O D n x ∈ _ → toK O D Empty n x ∈ _ := fun m => Ideal.mem_comap.1 (Eq.le L (Ideal.mem_comap.2 m))
  have inn : RankInduction₂.Inner _ _ _ := ⟨N, fun m => I.p_mem.1 (by simpa using tr p (by rwa [map_natCast])), fun j m => (I.t_mem j).1 (by
      have := tr ((uP O D Empty n).t j) (by rwa [f_t map_plainToLadder]); rwa [f_t map_toK_eq_plain] at this), fun v i k lt h => (lt.ne <| sep (O := O) (b := b) v fun g => by
    obtain ⟨_, d, dg, -, -, e, rfl⟩ := U.exists_diag c l
    have e₁ (i) : plainToLadder O D n ((uP O D Empty n).δ v g i) = (uS O D.K n).δ v g i := congrArg (·.δ v g i) (map_plainToLadder (O := O) (D := D) (n := n))
    have e₂ (i) : toK O D Empty n ((uP O D Empty n).δ v g i) = (uP O D Empty n).δ v g i := congrArg (·.δ v g i) (map_toK_eq_plain (O := O) (D := D) (n := n))
    have e₃ (i) : plainLocalToUniversal O D Empty n ((uQ O D Empty n).δ v g i) = (uP O D Empty n).δ v g i := congrArg (·.δ v g i) (Lo.map_plainLocalToUniversal (O := O) (D := D) (n := n))
    rw [← e, Ideal.mem_comap, map_sub, e₃, e₃, ← e₂ i, ← e₂ k, ← map_sub]
    exact sat_le d (Lo.pall_le_pall_diag.trans dg) le_rfl (tr _ (by rw [map_sub, e₁, e₁]; exact h g))).elim⟩
  have inn₀ : RankInduction₂.Inner (Cond.locus {} (𝔜.pt a n) S) _ _ := { inn with ge := le.trans N.ge }
  obtain ⟨q, ge⟩ := I.min.1
  obtain ⟨sm, e⟩ := I.smooth _ q le_rfl I.le I.avoids
  refine ⟨_, lev.1, large, V, L, N, inn₀, le, (V.nice a₀).ge.trans le, (V.nice a₀).prime, (V.nice a₁).prime, fun _ => (inn₀.smooth y lev.1 V a₀ rfl).1,
    fun _ => (RankInduction₂.Inner.smooth (Y := (RankInduction₂.blk D b).locus (𝔜.pt a n) S) y lev.1 V a₁ rfl inn).1, q, ge, I.p_mem.1, fun j => (I.t_mem j).1, (sm.regAt FlaggedLoci.reg_coef).congr (ge.trans (le_sat q)) e.ge, fun R _ _ _ P _ k => ?_⟩
  obtain ⟨_, _, bs⟩ := bs
  obtain ⟨s, h, -⟩ := bs.exists_lift (P.comp (toK O D Empty n)) (good_par U ((U.mono c l par_nil empty_cond_ideal_le).trans k)) 0 fun _ => zero_mem _
  exact ⟨s, h, lifts_le.2 ⟨h.le, fun x m => (AlgHom.congr_fun h.eq x).trans (k m)⟩⟩

end ArtinAllFields.EF.Companions₂.ParallelLocusPoints
