import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericParallelBlock
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.FibreComponents
noncomputable section
namespace ArtinAllFields.EF.Rat.Two
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O B B' Λ J : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing B'] [CommRing Λ] [Algebra Λ B]
  {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {v : WildPrime D.K}
open ArtinAllFieldsProofs.SmoothAdjoinEquations (lo hi lo_val hi_val)
open RingHom (ker)

theorem mem_div {s r : B} {K : Ideal B} : r ∈ Ideal.span {r | ∃ e : ℕ, s ^ e * r ∈ K} ↔ ∃ e : ℕ, s ^ e * r ∈ K := by
  refine ⟨fun m => ?_, fun m => Ideal.subset_span m⟩
  induction m using Submodule.span_induction with
  | mem _ h => exact h
  | zero => simp
  | add x y _ _ a c =>
    obtain ⟨⟨e, a⟩, f, c⟩ := And.intro a c
    exact ⟨e + f, by convert add_mem (K.mul_mem_left (s ^ f) a) (K.mul_mem_left (s ^ e) c) using 1; ring⟩
  | smul c x _ a => exact a.imp fun e a => by rw [mul_smul_comm]; exact K.smul_mem c a

variable {V : ℕ → Ideal (𝔹 O D)} {𝔶 𝔮 : Ideal (𝒰 O D.K (n + n + 1))}
variable (V S m n b) in
def both : Ideal (PlainUniversalRing O D Unit (n + n + 1)) := (onC V S m _ b).map (inc O D _) ⊔ (onC V S m _ (n + 1 + b)).map (zetaTurnAlgHom O D _)

def forgetCentre (P : Pl D Unit n B) : Pl D Unit n B := { P with c := fun v g => ⟨(P.c v g).y, 0⟩, j := fun v => ⟨(P.j v).y, 0⟩ }
theorem forgetCentre_mem {P : Pl D Unit n B} {I : Ideal B} (a) (m : P.co a ∈ I) : (forgetCentre P).co a ∈ I := by
  obtain a | _ | _ := a
  · cases a with
    | loc a => obtain _ | _ | ⟨_, _, _ | _⟩ := a; exacts [m, m, m, zero_mem _]
    | j _ a => cases a; exacts [m, zero_mem _]
    | _ => exact m
  all_goals exact m

theorem mem_sup_centralCoordinateIdeal_iff {r} : r ∈ turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _ ↔ ∃ e : ℕ, ess O D _ ^ e * r ∈ both n b m S V ⊔ centralCoordinateIdeal O D _ := by
  have mem {r} : r ∈ turnPairClosureIdeal V S m n b ↔ ∃ e : ℕ, ess O D _ ^ e * r ∈ both n b m S V := by rw [both, inc, zetaTurnAlgHom]; exact mem_div
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => ?_⟩
  · obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 h
    exact (mem.1 ha).imp fun e h => by rw [mul_add]; exact Submodule.add_mem_sup h (Ideal.mul_mem_left _ _ hc)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₐ[O] _, (uP O D Unit (n + n + 1)).map ρ = forgetCentre (uP O D Unit _) := ⟨_, Pl.map_hom fun a => forgetCentre_mem a (Pl.uP_mem' a)⟩
  have h := Ideal.mem_map_of_mem ρ h
  rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker ρ).2 ((cent_le_ker_iff ρ).2 (by rw [hρ]; exact ⟨fun _ => rfl, fun _ _ => rfl⟩)), sup_bot_eq, both, Ideal.map_sup,
    Ideal.map_mapₐ, Ideal.map_mapₐ, JetLifting.hom_ext (ρ.comp (inc O D _)) ((AlgHom.id O _).comp (inc O D _)) (by rw [comp_inc, comp_inc, hρ]; rfl),
    JetLifting.hom_ext (ρ.comp (zetaTurnAlgHom O D _)) ((AlgHom.id O _).comp (zetaTurnAlgHom O D _)) (by rw [map_comp_trn_eq_turn, map_comp_trn_eq_turn, show ρ (zeta O D _) = _ from congrArg (·.l ()) hρ, hρ]; rfl),
    AlgHom.id_comp, AlgHom.id_comp, map_mul, map_pow, map_ess, hρ] at h
  rw [← sub_sub_cancel (ρ r) r]
  obtain ⟨B, _, _, f, k, -⟩ := exists_ker (O := O) (centralCoordinateIdeal O D (n + n + 1))
  refine Submodule.sub_mem_sup (mem.2 ⟨e, h⟩) (k.le ((RingHom.sub_mem_ker_iff f).2 (AlgHom.congr_fun (comp_ext_of_map_universal f ρ (.id O _) ?_) r)))
  have z := (cent_le_ker_iff f).1 k.ge
  have o : f ∘ (0 : Fin (n + n + 1) → _) = 0 := funext fun _ => map_zero f
  rw [TripodSolutions.FigureSolutions.map_comp, hρ, AlgHom.comp_id]
  exact Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (o.trans (z.2 v g).symm)) rfl rfl (funext fun v => El.ext rfl (o.trans (z.1 v).symm)) rfl rfl

theorem turn_tied {P : Pl D Empty (n + n + 1) B} (e : bare P = P) (z : (tied D b).ideal O P.toLoc = ⊥) : P.turn 0 = P := by
  refine RealPair.turn_zero (Loc.ext rfl (funext₃ fun v g => ?_) rfl (funext₂ fun v g => El.ext (by simp [Pl.turn]) (congrArg (fun P => (P.c v g).e) e)))
    fun v => congrArg (fun P => (P.j v).e) e.symm
  simp only [Pl.turn, Par.swap]; split_ifs with hv; swap; exact fun _ => rfl
  have chr (i) := sub_eq_zero.1 (Ideal.span_eq_bot.1 z _ (.chr v g i))
  have tie (a) : P.δ v g (lo a) = P.δ v g (hi a) := by rw [← chr, ← chr]; exact sub_eq_zero.1 (z.le (LocalAtP.Lo.sub_mem_ideal_of_mem_tie (𝔠 := tied D b) hv g a a))
  have val (c) (i : Fin (n + n + 1 + 1)) : (sh c i : Fin (n + n + 1 + 1)).1 = (c + i) % (n + n + 1 + 1) := by simp [sh, Fin.val_add]
  refine halves.2 ⟨fun a => .trans (congrArg _ (Fin.ext ?_)) (tie a).symm, fun a => .trans (congrArg _ (Fin.ext ?_)) (tie a)⟩ <;> rw [val, lo_val, hi_val]
  · rw [Nat.mod_eq_of_lt] <;> omega
  · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega

variable {E : LocalAtP.Scal O} {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ}
theorem tied_sgn [IsLocalHom z] (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (ba : JetLifting.Based S) (N : Nice ((tied D b).locus 𝔶 S) 𝔮 𝔶) (k : 𝔮.comap (plainToLadder O D _) = ker z)
    (reg : RegAt (conditionSolutionIdeal O 0 D.K.G (tied D b) S) (ker z)) (t : z ((uP O D Empty _).t ⟨n, by omega⟩) = 0) :
    ((tied D b).locus 𝔶 S).comap (plainToLadder O D _) ≤ ker (z.comp (sgn O D n)) := by
  have hd := at_tied U h; have M := U.nice hd
  obtain ⟨𝔞, q, ge, l₁, l₂⟩ := exists_line z rfl reg.le t
  have := sat_le (M.prime.comap (plainToLadder O D _)) ((JetLifting.pall_le_comap_sup_ideal JetLifting.map_plainToLadder plainSolutionIdeal_plainToLadder).trans (Ideal.comap_mono M.ge)) ((Ideal.comap_mono N.ge).trans k.le)
  obtain ⟨qG, eG⟩ := ba.prime q ⟨_, sat_le q ge l₁, reg.isPrime_sat, (sup_le_sup_left JetLifting.empty_cond_ideal_le _).trans (le_sat (RingHom.ker_isPrime z)), fun j m =>
    (U.t_mem hd j).1 (by rw [← JetLifting.f_t JetLifting.map_plainToLadder]; exact this m)⟩
  rw [← U.sat_eq hd N]
  exact (Ideal.comap_mono (sat_le qG (JetLifting.all_le ge) (JetLifting.lifts_le.2 ⟨JetLifting.flag_le.trans (M.ge.trans N.ge), l₁.trans k.ge⟩))).trans (eG.le.trans l₂)

theorem eventually_put_neg_pow_ne_zero [IsLocalHom z] {u} (h : z (put O D _ 0 u) ≠ 0) : ∀ᶠ e in atTop, z (put O D _ (-(p : PlainUniversalRingEmpty O D _) ^ (e + 1)) u) ≠ 0 := by
  obtain ⟨k, nk⟩ : ∃ k : ℕ, z (put O D _ 0 u) ∉ maximalIdeal _ ^ k := by
    rwa [← not_forall, ← Ideal.mem_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top']
  obtain ⟨B, _, _, f, kf, -⟩ := exists_ker (O := O) (maximalIdeal E.Λ ^ k)
  have nil : (p : B) ^ k = 0 := by simpa using kf.ge (Ideal.pow_mem_pow (JetLifting.p_mem (p := p) z) k)
  filter_upwards [eventually_ge_atTop k] with e le zero
  have := AlgHom.congr_fun (comp_ext_of_map_universal (f.comp z) (put O D _ 0) (put O D _ (-(p : PlainUniversalRingEmpty O D _) ^ (e + 1))) (by
    rw [map_comp_put_eq_withL pow_max, map_comp_put_eq_withL (zero_mem _), map_neg, map_pow, map_natCast, map_zero, pow_eq_zero_of_le (by omega) nil, neg_zero])) u
  simp only [AlgHom.comp_apply, zero, map_zero] at this
  exact nk (kf.le this)

theorem assemble {U : Type} [CommRing U] {K T : ℕ → Ideal U} {𝔷 K₀ : Ideal U} {w s : U} (q : 𝔷.IsPrime) (hT : ∀ m r, r ∈ T m ↔ ∃ e : ℕ, s ^ e * r ∈ K m)
    (f : ℕ → U →+* B) {G : ℕ → ℕ → Ideal B} {Y : ℕ → Ideal B} (ribbonData : ∀ e, IsRibbon (f e w) (G e) (Y e)) (ns : ∀ e, f e s ∉ Y e) {a : ℕ → U}
    (min : ∀ e, (Y e).comap (f e) ∈ (K₀ ⊔ .span {a e}).minimalPrimes) (na : ∀ e, a e ∉ 𝔷) (le : ∀ e m, K m ≤ (G e m).comap (f e))
    (near : ∀ u ∉ 𝔷, ∀ᶠ e in atTop, f e u ∉ Y e) (low : ∀ I, sat (K 1) 𝔷 ≤ I → (∀ x, s * x ∈ I → x ∈ I) → K₀ ≤ I)
    (pr : K₀ ≤ 𝔷 → IsNoetherianRing (U ⧸ K₀) ∧ (sat K₀ 𝔷).IsPrime) (pow : ∀ m, w ^ m ∈ sat (K m) 𝔷) (flat : ∀ m, K 1 ≤ sat (K m ⊔ .span {w}) 𝔷) :
    ∃ J ≤ 𝔷, IsRibbon w (fun m => sat (T m) 𝔷) J ∧ ∀ r, r ∈ J ↔ ∀ᶠ e in hyperfilter ℕ, f e r ∈ Y e := by
  have near (u n) := (near u n).filter_mono Nat.hyperfilter_le_atTop
  have ge (m) : sat (K m) 𝔷 ≤ sat (T m) 𝔷 := sat_mono (fun r h => (hT ..).2 ⟨0, by simpa⟩) le_rfl
  have sub (m r) (h : r ∈ sat (T m) 𝔷) : ∀ᶠ e in hyperfilter ℕ, f e r ∈ G e m := by
    simp only [mem_sat q, hT] at h
    obtain ⟨u, n, k, h⟩ := h
    filter_upwards [near u n] with e n
    exact (ribbonData e).cancel _ _ _ n ((ribbonData e).cancel _ _ _ (mt ((ribbonData e).prime.mem_of_pow_mem k) (ns e)) (by simpa using le e m h))
  have can (k u) (n : u ∉ 𝔷) (m x) (h : s ^ k * u * x ∈ sat (T m) 𝔷) : x ∈ sat (T m) 𝔷 := by
    simp only [mem_sat q, hT] at h ⊢
    obtain ⟨u', n', j, h⟩ := h
    exact ⟨_, q.mul_notMem n n', j + k, by convert h using 1; ring⟩
  have one := sub 1; simp only [(ribbonData _).one] at one
  have lz : sat (T 1) 𝔷 ≤ 𝔷 := fun u m => by_contra fun n => Ultrafilter.eventually_not.1 (near u n) (one u m)
  have low := low _ (ge 1) (by simpa using can 1 1 q.one_notMem 1)
  obtain ⟨no, pr⟩ := pr (low.trans lz)
  have mem (r) : r ∈ sat (T 1) 𝔷 ↔ ∀ᶠ e in hyperfilter ℕ, f e r ∈ Y e := ⟨one r, fun h =>
    let ⟨u, n, h⟩ := (mem_sat q).1 (dense no q pr min na near h); can 0 u n _ _ (by simpa using low h)⟩
  refine ⟨_, lz, ribbon_of (I := fun m => sat (T m) 𝔷) ⟨ne_top_of_le_ne_top q.ne_top lz, ?_⟩ f ribbonData sub (fun u n => Ultrafilter.eventually_not.2 ((mem u).not.1 n))
    (fun m => ge m (pow m)) fun m r h => ?_, mem⟩
  · simp only [mem, map_mul, (ribbonData _).prime.mul_mem_iff_mem_or_mem, Ultrafilter.eventually_or, imp_self, implies_true]
  simp only [mem_sat q, hT] at h
  obtain ⟨u, n, k, h⟩ := h
  obtain ⟨u', n', h⟩ := (mem_sat q).1 (flat m h)
  rw [sup_comm, Ideal.mem_span_singleton_sup] at h
  obtain ⟨c, x, h, e⟩ := h
  exact ⟨_, can k _ (q.mul_notMem n n'), c, ge m (le_sat q (by convert h using 1; linear_combination -e))⟩

variable (V 𝔶 S b) in
structure Side (𝔷 : Ideal (PlainUniversalRingEmpty O D (n + n + 1))) : Prop where
  le : ∀ m, onC V S m _ b ≤ (galois V 𝔶 b S m).comap (plainToLadder O D _)
  one : ((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D _) ≤ sat (onC V S 1 _ b) 𝔷
  pow : ∀ m, (uP O D Empty _).w ^ m ∈ sat (onC V S m _ b) 𝔷
  flat : ∀ m, onC V S 1 _ b ≤ sat (onC V S m _ b ⊔ .span {(uP O D Empty _).w}) 𝔷

theorem Side.of {𝔷 : Ideal (PlainUniversalRingEmpty O D (n + n + 1))} {C} (q : 𝔷.IsPrime) (r : IsRibbon (uP O D Empty _).w C (((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D _)))
    (ge : ∀ m, onC V S m _ b ≤ C m) (e : ∀ m, C m = (galois V 𝔶 b S m).comap (plainToLadder O D _)) (fl : FlatAt (uP O D Empty _).w C 𝔷)
    (cut : ∀ m, ∃ f ∉ 𝔷, ∀ r ∈ C m, f * r ∈ onC V S m _ b) : Side b S V 𝔶 𝔷 := by
  have cut (m) : C m ≤ sat (onC V S m _ b) 𝔷 := fun r h => (mem_sat q).2 ((cut m).imp fun _ => And.imp_right (· r h))
  refine ⟨fun m => (ge m).trans (e m).le, r.one.ge.trans (cut 1), fun m => cut m (by simpa [r.zero] using r.pow_mul m 0 1), fun m x h => ?_⟩
  obtain ⟨u, n, s, h⟩ := fl m x (ge 1 h)
  exact EF.Smo.sat_cancel n ((Submodule.sub_mem_iff_left _ (le_sat q (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right ..))))).1 (sat_mono le_sup_left le_rfl (cut m h)))

theorem sat_push {U : Type} [CommRing U] [Algebra O U] {g : U →ₐ[O] B} {z : B →ₐ[O] E.Λ} {z'} (e : z.comp g = z') {I : Ideal U} {K} (l : I.map g ≤ K) :
    sat I (ker z') ≤ (sat K (ker z)).comap g := e ▸ Ideal.span_le.2 fun r ⟨u, n, h⟩ => Ideal.subset_span ⟨g u, n, map_mul g u r ▸ l (Ideal.mem_map_of_mem g h)⟩

set_option maxHeartbeats 600000 in
theorem main {𝔩} (hV : IsLocal V 𝔩) (loc : IsLocalHom z) (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (ba : JetLifting.Based S) (N : Nice ((tied D b).locus 𝔶 S) 𝔮 𝔶)
    (k : 𝔮.comap (plainToLadder O D _) = ker z) (t : (uS O D.K _).t ⟨n, by omega⟩ ∈ 𝔮) (sm : SmoothAt (plainLocalToUniversal O D Empty _) (plainLocalIdeal O D 0 D.K.G) (plainSolutionIdeal O 0 D.K.G S) (ker z))
    (s₁ : Side b S V 𝔶 (ker z)) (s₂ : Side (n + 1 + b) S V 𝔶 (ker z)) : ∃ J ≤ (ker z).comap (put O D _ 0),
      IsRibbon (uP O D Unit _).w (fun m => sat (turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _) ((ker z).comap (put O D _ 0))) J ∧
      J.comap ((inc O D _).comp (plainDataHom O D _)) = RankInduction₂.hecke ((RankInduction₂.split D b n).locus 𝔶 S) := by
  choose G ribbonData le using hV.ribbon_twoFlags U h
  have hd := at_tied U h
  have pa : conditionSolutionIdeal O 0 D.K.G (tied D b) S ≤ ker z := (JetLifting.pall_le_comap_sup_ideal JetLifting.map_plainToLadder plainSolutionIdeal_plainToLadder).trans ((Ideal.comap_mono (U.nice_all hd N).ge).trans k.le)
  have av := (JetLifting.f_avoids JetLifting.map_plainToLadder).2 N.avoids; rw [k] at av
  have ts := tied_sgn U h ba N k (LocalAtP.Lo.K.regAt_pall_of_avoids hd.toValid id sm (le_sup_right.trans pa) av) (k.le (by rwa [Ideal.mem_comap, JetLifting.f_t JetLifting.map_plainToLadder]))
  have near (u) (nu : u ∉ ker (z.comp (put O D _ 0))) : ∀ᶠ e in atTop, fib O D n e u ∉ twoFlags 𝔶 S b e := (eventually_put_neg_pow_ne_zero (z := z) nu).mono fun e => mt fun m => by
    rw [fib] at m; rw [← sgn_sgn (le_sup_left.trans pa)]; exact ts ((twoFlags_spec U h e).2.1 m)
  have ez := map_comp_put_eq_withL (zero_mem _) z; have be := bare_eq (le_sup_left.trans pa)
  rw [show (ker z).comap (put O D _ 0) = ker (z.comp (put O D _ 0)) from rfl]
  generalize z.comp (put O D _ 0) = y at near ez
  have ζ : y (zeta O D _) = 0 := (congrArg (·.l ()) ez).trans (map_zero z)
  have ly : IsLocalHom y := (Ser.isLocalHom_iff y).2 fun i => by
    rw [show y (Ser.X O i) = ((uP O D Unit _).map y).co i by rw [Pl.co_map, uP, Pl.co_of], ez, map_zero]
    obtain a | _ | a := i; exacts [Pl.uP_mem z (.inl a), zero_mem _, Pl.uP_mem z (.inr (.inr a))]
  have e₁ : y.comp (inc O D _) = z := (JetLifting.hom_ext _ _ (by rw [comp_inc, ez]; exact be.symm)).symm
  have e₂ : y.comp (zetaTurnAlgHom O D _) = z := (JetLifting.hom_ext _ _ (by rw [map_comp_trn_eq_turn, ez, ζ]; exact (turn_tied be ((cond_le z).1 (le_sup_right.trans pa))).symm)).symm
  have l₁ (m) : (onC V S m _ b).map (inc O D _) ≤ both n b m S V ⊔ centralCoordinateIdeal O D _ := le_sup_of_le_left le_sup_left
  have l₂ (m) : (onC V S m _ (n + 1 + b)).map (zetaTurnAlgHom O D _) ≤ both n b m S V ⊔ centralCoordinateIdeal O D _ := le_sup_of_le_left le_sup_right
  have w₁ : inc O D (n + n + 1) (uP O D Empty _).w = (uP O D Unit _).w := congrArg (·.w) (comp_inc (.id O (PlainUniversalRing O D Unit (n + n + 1))))
  have w₂ : zetaTurnAlgHom O D (n + n + 1) (uP O D Empty _).w = (uP O D Unit _).w := congrArg (·.w) (map_comp_trn_eq_turn (.id O (PlainUniversalRing O D Unit (n + n + 1))))
  have wf (e) : (fib O D n e).toRingHom (uP O D Unit _).w = (uS O D.K _).w := congrArg (·.w) (map_fib (O := O) (D := D) (n := n) (e := e))
  refine (assemble (K := fun m => both n b m S V ⊔ centralCoordinateIdeal O D _) (RingHom.ker_isPrime y) (fun _ _ => mem_sup_centralCoordinateIdeal_iff) (fun e => (fib O D n e).toRingHom) (G := G) (w := (uP O D Unit _).w)
    (fun e => by rw [wf]; exact ribbonData e) (fun _ => fib_ess U h) (fib_minimal U h ba) (fun e => ?_) (fun e m => ?_) near (fun I l reg => ?_) (fun l => ?_) (fun m => ?_) fun m => ?_).imp
    fun J => And.imp_right (And.imp_right fun mem => Ideal.ext fun r => (mem _).trans ?_)
  · have := (algebraMap E.Λ E.κ).charZero
    rw [RingHom.mem_ker, map_add, ζ, map_pow, map_natCast, zero_add]; exact pow_ne_zero _ (NeZero.ne _)
  · show _ ≤ (G e m).comap (fib O D n e)
    refine sup_le (sup_le ?_ ?_) (((cent_le_ker_iff _).2 (by rw [map_fib]; exact ⟨fun _ => rfl, fun _ _ => rfl⟩)).trans (Ideal.ker_le_comap _)) <;>
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comapₐ]
    · rw [fib_inc]; exact fun _ a => le e m (Ideal.mem_sup_left (s₁.le m (onC_le_comap_sgn (by omega) (by omega) a)))
    · rw [fib_comp_trn]; exact fun _ a => le e m (Ideal.mem_sup_right (Ideal.mem_map_of_mem (RankInduction₂.turn O D _ e) (s₂.le m (onC_le_comap_sgn (by omega) (by omega) a))))
  · exact two_le_of reg (le_sup_right.trans ((le_sat (RingHom.ker_isPrime y)).trans l))
      ((((parallelIdeal_le_comap_block_locus U).trans s₁.one).trans (sat_push e₁ (l₁ 1))).trans (Ideal.comap_mono l)) ((((parallelIdeal_le_comap_block_locus U).trans s₂.one).trans (sat_push e₂ (l₂ 1))).trans (Ideal.comap_mono l))
  · have no := noeth_two (ne_top_of_le_ne_top (RingHom.ker_ne_top y) l)
    exact ⟨no, HasJetLifting.prime p (hasJetLifting_two h ly ζ (by rwa [e₁]) (by rwa [e₁])) no l⟩
  · rw [← w₁, ← map_pow]; exact sat_push e₁ (l₁ m) (s₁.pow m)
  · refine sup_le (sup_le (Ideal.map_le_iff_le_comap.2 ((s₁.flat m).trans (sat_push e₁ ?_))) (Ideal.map_le_iff_le_comap.2 ((s₂.flat m).trans (sat_push e₂ ?_))))
      ((le_sup_of_le_left le_sup_right).trans (le_sat (RingHom.ker_isPrime y))) <;> rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    exacts [by rw [w₁]; exact sup_le_sup_right (l₁ m) _, by rw [w₂]; exact sup_le_sup_right (l₂ m) _]
  · have this (e) : (fib O D n e).toRingHom ((inc O D _).comp (plainDataHom O D _) r) = data O D.K _ r := AlgHom.congr_fun fib_data r
    exact (eventually_congr (.of_forall fun e => by rw [this]; exact SetLike.ext_iff.1 (U.hecke_twoFlags h e) r)).trans eventually_const

theorem completeNoetherianLocal_isNoetherianRing (_ : IsCNL B) : IsNoetherianRing B := inferInstance

theorem high_main {A : D.Cls} {B : Bases O A} {𝔜 𝔩} (un : B.Under 𝔜) (hV : IsLocal V 𝔩) (s : IsSeg D 0 n b) : ∀ᶠ S in high A,
    letI 𝔷 := (B.Z 0 n b S).comap (toK O D Empty _)
    Side b S V (𝔜.pt 0 _) 𝔷 → Side (n + 1 + b) S V (𝔜.pt 0 _) 𝔷 → ∃ J ≤ 𝔷.comap (put O D _ 0),
      IsRibbon (uP O D Unit _).w (fun m => sat (turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _) (𝔷.comap (put O D _ 0))) J ∧
      J.comap ((inc O D _).comp (plainDataHom O D _)) = RankInduction₂.hecke ((RankInduction₂.split D b n).locus (𝔜.pt 0 _) S) := by
  filter_upwards [(LocalAtP.Lo.eventually_far_un (B.isBase 0 (n + n + 1))).filter_mono high_le, JetLifting.far_based.filter_mono high_le, (𝔜.base 0 (n + n + 1)).eventually_isUnobstructed.filter_mono high_le,
    (B.fine s).filter_mono high_le] with S P ba U ⟨u, nu, fine⟩
  have c := LocalAtP.Lo.par_z (a := 0) s.le
  have L : IsLocus _ _ S (B.Z 0 n b S) := P.isLocus c (LocalAtP.Lo.z_core.trans P.core)
  obtain ⟨𝔮, N, k⟩ : ∃ 𝔮, Nice ((Bases.zCond D 0 n b).locus (𝔜.pt 0 _) S) 𝔮 (𝔜.pt 0 _) ∧ LocalAtP.Lifts 𝔮 (B.Z 0 n b S) :=
    ⟨_, JetLifting.nice_par P ba U (un 0 _) c (LocalAtP.Lo.z_core.trans P.core)⟩
  have sm := (fine _ L.min.1.1 le_rfl nu).all
  have ch : (p : PlainUniversalRingEmpty O D _) ∉ (B.Z 0 n b S).comap (toK O D Empty _) := by rw [Ideal.mem_comap, map_natCast]; exact L.p_mem.1
  have a : (Bases.zCond D 0 n b).At (𝔜.pt 0 (n + n + 1)) := ⟨c.toValid, le_sup_right.trans ((JetLifting.all_le (JetLifting.pall_le_comap_toK L.min.1.2)).trans
    (JetLifting.lifts_le.2 ⟨JetLifting.flag_core.trans U.ge, k.ge.trans (Ideal.comap_mono N.le)⟩))⟩
  rw [LocalAtP.Lifts] at k
  generalize (B.Z 0 n b S).comap (toK O D Empty _) = 𝔷 at sm ch k ⊢
  have := sm.prime; have := FlaggedLoci.noeth sm.mem (completeNoetherianLocal_isNoetherianRing sm.isCompleteNoetherianLocal_quotient₄)
  obtain ⟨E, z, loc, rfl, -⟩ := LocalAtP.exists_scal ch Polynomial.monic_one
  refine main hV loc U s.le ba ⟨N.prime, (locus_mono (Ideal.span_mono fun r e => ?_) le_rfl U U (at_tied U s.le).toValid a).trans N.ge, N.le, N.avoids⟩ k (N.ge ((U.t_mem a _).2 rfl)) sm
  induction e with
  | w => exact .w
  | tri v g i k o => exact .tri v g i k o
  | chr v g i => exact .chr v g i
  | tors v g j t => exact .tors v g j t
  | wt v g i h a I => exact .wt v g i h a I
  | cut v g i k a => exact .cut v g i k a
  | half v g i k a c => exact .half v g i k (.inl a) c
  | tie v g i k a => exact .tie v g i k (.inl a)
  | zero _ a | modp _ a => exact a.elim

end ArtinAllFields.EF.Rat.Two
