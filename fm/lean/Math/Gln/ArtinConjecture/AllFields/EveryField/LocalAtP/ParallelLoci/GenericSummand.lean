import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Summands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Jet
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Lo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open Summands₂ (sm)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n a b : ℕ} {S : D.K.Lev} {𝔠 : Cond D.K} {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem unit_of_r {x : R} (h : R.r x ≠ 0) : IsUnit x := (IsLocalHom.of_surjective R.r.toRingHom r_onto).1 x h.isUnit
theorem bar_ne {U : Type} [CommRing U] [Algebra O U] {f : U →ₐ[O] E.Λ} {x} (h : x ∉ RingHom.ker f) : bar f x ≠ 0 := mt (FaithfulSMul.algebraMap_eq_zero_iff E.Λ E.κ).1 h

abbrev val (f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ) : Pl D Empty n E.κ := (uP O D Empty n).map (bar f)

theorem sol_r (x : Tay E (PlainUniversalRing O D Empty n) R) : x.sol.map R.r = val x.pt := by rw [val, ← r_comp]; rfl

theorem val_flag (f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ) [i : IsLocalHom f] (h : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker f) : flag (val f).t (ys (val f).toLoc) = (val f).toLoc :=
  (of_jet (cj (Form.base E.κ) f) i (h.trans (ker_le_cj_ker f))).2.2.2

theorem val_plainLocalToUniversal (f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ) : (uQ O D Empty n).map (bar (f.comp (plainLocalToUniversal O D Empty n))) = (val f).toLoc := congrArg (Loc.map (bar f)) map_plainLocalToUniversal

theorem Sep.unit {f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ} (h : Sep S (RingHom.ker f)) {v : TamePrime D.K} (m : v.1 ∈ S.primes) {t} {y : Mat n R} (ht : R.r ∘ t = (val f).t)
    (hy : vandermondeDiagonals (val f).t (y.map R.r) = vandermondeDiagonals (val f).t ((val f).r (frob v.1))) : IsUnit (vandermondeDiagonals t y).det := unit_of_r (by
  rw [show R.r _ = (vandermondeDiagonals (R.r ∘ t) (y.map R.r)).det from map_det_vdm R.r.toRingHom t y, ht, hy]
  exact (map_det_vdm (bar f) _ _).symm.trans_ne (bar_ne (h v m)))

theorem unit_j (x : Tay E (PlainUniversalRing O D Empty n) R) (v) : IsScaledMulUnit 0 x.sol.t x.sol.l (x.sol.j v).y := ((isAssociativeExponents_zero.units uP_co).map x.f.toRingHom).j v

theorem jet_ext {x y : Tay E (PlainUniversalRing O D Empty n) R} (i : IsLocalHom x.pt) (pt : x.pt = y.pt) (hx : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ x.ker) (hy : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ y.ker)
    (sep : Sep S x.prime) {m c} {X : Pl D Empty m R} (bx : IsSub c X x.sol) (bY : IsSub c X y.sol) : x = y := by
  obtain ⟨sx, -, -, fx⟩ := of_jet x i hx
  obtain ⟨sy, -, -, fy⟩ := of_jet y (pt ▸ i) hy
  refine (std.exists_jet x.pt sx (sol_r x)).unique ⟨rfl, rfl⟩ ⟨pt.symm, ?_⟩
  have u := fun v m => sep.unit (v := v) m (t := x.sol.t) (y := x.sol.r (frob v.1)) (by rw [← sol_r]; rfl) (by rw [← sol_r]; rfl)
  generalize x.sol = P at *
  generalize y.sol = Q at *
  have r (g) := (bY.r g).trans (bx.r g).symm
  have t := bY.t.trans bx.t.symm
  have l : Q.toLoc = P.toLoc := fy.symm.trans ((congrArg₂ flag t (funext₂ fun v g => (bY.y v g).trans (bx.y v g).symm)).trans fx)
  refine Pl.ext (by rw [l]) (by rw [l]) t (by rw [l]) (funext fun g => by rw [sx.x, sy.x, r]) (funext fun v => ?_)
    (funext fun v => El.ext ((bY.j v).trans (bx.j v).symm) (by rw [sx.j_e, sy.j_e])) (Subsingleton.elim _ _) (funext r)
  by_cases m : v.1 ∈ S.primes
  · have := (sy.chart v).symm.trans ((r _).trans (sx.chart v))
    simp only [Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, r, t] at this
    exact chart_inj (u v m) fun k => congrFun₂ this k k
  · rw [sx.η_zero v m, sy.η_zero v m]

theorem part_eq {R : Type} [CommRing R] (y : Mat (n + n + 1) R) : part {i | n < i.1} 1 y = bd fun s => sm (off n s) n y := ext_emb (by simp [part, lt_emb])
theorem of_part {R : Type} [CommRing R] {x : Mat (n + n + 1) R} {y} (h : ∃ a, part {i | n < i.1} 1 x = part {i | n < i.1} a (bd y)) : y false = sm (off n false) n x := by
  obtain ⟨a, h⟩ := h
  ext i k
  simpa [part, lt_emb] using (congrFun₂ h (emb false i) (emb false k)).symm

theorem erase_flag {R : Type} [CommRing R] (t) (y : TriangularComponentFamily D (n + n + 1) R) : eraseLoc {n} (flag t y) = flag t fun v g => bd fun s => sm (off n s) n (y v g) :=
  Loc.ext rfl (funext₃ fun v g => all_emb (by simp [eraseLoc, flag])) rfl (funext₂ fun v g => El.ext (ext_emb (by simp [eraseLoc, flag, across_emb])) rfl)

theorem first_le : conditionSolutionIdeal O 0 D.F (RankInduction₂.blk D b) S ≤ (conditionSolutionIdeal O 0 D.F (Bases.zCond D a n b) S).comap (sb O D (n + n + 1) (off n false) n) :=
  pall_le_comap_sb (off_le n _) (fun _ => ends_eq) (fun v i h e => by rwa [show off n false + i = i from zero_add i]) nofun nofun nofun id

section
variable (f : PlainUniversalRing O D Empty (n + n + 1) →ₐ[O] E.Λ) [loc : IsLocalHom f] (hf : conditionSolutionIdeal O 0 D.F (Bases.zCond D a n b) S ≤ RingHom.ker f)
include hf

theorem exists_second (s : SmoothAt (plainLocalToUniversal O D Empty n) (plainLocalIdeal O D 0 D.F) (plainSolutionIdeal O 0 D.F S) (RingHom.ker (f.comp (sb O D _ (off n true) n))))
    (x : Tay E (PlainUniversalRing O D Empty n) R) (pt : x.pt = f.comp (sb O D _ (off n false) n)) (hx : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ x.ker) : ∃ y : Tay E _ R,
      y.pt = f.comp (sb O D _ (off n true) n) ∧ conditionSolutionIdeal O 0 D.F {} S ≤ y.ker ∧ ∀ v ∈ (Bases.zCond D a n b).tie, ys y.sol.toLoc v = ys x.sol.toLoc v := by
  have l : conditionSolutionIdeal O 0 D.F {} S ≤ RingHom.ker (f.comp (sb O D _ (off n true) n)) := fun _ m =>
    hf (pall_le_comap_sb (𝔠 := Bases.zCond D a n b) (𝔠' := {}) (off_le n true) (fun _ => ends_eq) nofun nofun nofun nofun id m)
  have tie (v) (m : v ∈ (Bases.zCond D a n b).tie) (g) : ys (x.sol.map R.r).toLoc v g = ys (val (f.comp (sb O D _ (off n true) n))).toLoc v g := by
    rw [sol_r, pt]
    exact ((isSub (off_le n _) (bar f)).y v g).trans (.trans (Matrix.ext fun i k => congrArg (algebraMap E.Λ E.κ)
      ((RingHom.sub_mem_ker_iff f).1 (hf (Ideal.mem_sup_right (sub_mem_ideal_of_mem_tie m g i k))))) ((isSub (off_le n true) (bar f)).y v g).symm)
  have i : IsLocalHom (f.comp (sb O D _ (off n true) n)) := inferInstance
  generalize f.comp (sb O D _ (off n true) n) = g at *
  obtain ⟨-, f1, p1, -⟩ := of_jet x (pt ▸ inferInstance) hx
  obtain ⟨-, f2, p2, -⟩ := of_jet (cj R g) i (l.trans (ker_le_cj_ker g))
  have r : _ = val g := sol_r (cj R g)
  generalize (cj R g).sol = C at *
  generalize x.sol = P at *
  have F : Flag {} O E.Λ C.t fun v => if v ∈ (Bases.zCond D a n b).tie then ys P.toLoc v else ys C.toLoc v :=
    ⟨nofun, nofun, fun v => by split; exacts [(f1.loc v).free, f2.loc v]⟩
  obtain ⟨y, y1, y2, y3⟩ := F.exists_jet (funext fun v => by
      have : base D v ∈ (Bases.zCond D a n b).tie ↔ v ∈ (Bases.zCond D a n b).tie := or_congr_left (base_mem_VV_iff v)
      unfold par
      by_cases m : v ∈ (Bases.zCond D a n b).tie <;> simp only [this, m, if_true, if_false]
      exacts [congrFun p1 v, congrFun p2 v]) (g.comp (plainLocalToUniversal O D Empty n)) (by
    rw [val_plainLocalToUniversal, ← val_flag g l, flag_map _ (map_zero _)]
    refine congrArg₂ flag (by rw [← r]; rfl) (funext₂ fun v g => ?_)
    split_ifs with m
    exacts [tie v m g, by rw [← r]; rfl])
  obtain ⟨z, z1, z2, z3⟩ := lift_jet g s y (le_sup_left.trans y1) y2
  rw [← z3, map_comp, map_plainLocalToUniversal] at y3
  exact ⟨z, z2, sup_le z1 ((ideal_le_ker _).2 (y3 ▸ F.ideal)), fun v m => (congrArg (ys · v) y3).trans (if_pos m)⟩

theorem exists_link (le : b + 2 * D.b ≤ n) (lev : D.IsLevel A.set S) (big : IsBig 0 A (RingHom.ker f)) (fr : FreeAcross 0 D.F S {i | n < i.1} (RingHom.ker f))
    (lo : conditionLocalIdeal₂ O _ (Bases.zCond D a n b) ≤ RingHom.ker (f.comp (plainLocalToUniversal O D Empty _)))
    (av : (uP O D Empty _).Avoids O 1 (RingHom.ker f)) (sep : Sep S (RingHom.ker f)) (x : Bool → Tay E (PlainUniversalRing O D Empty n) R)
    (pt : ∀ s, (x s).pt = f.comp (sb O D _ (off n s) n)) (hx : ∀ s, conditionSolutionIdeal O 0 D.F (cond s {} (RankInduction₂.blk D b)) S ≤ (x s).ker) (seps : ∀ s, Sep S (x s).prime)
    (tie : ∀ v ∈ (Bases.zCond D a n b).tie, ys (x true).sol.toLoc v = ys (x false).sol.toLoc v) :
    ∃ y : Tay E _ R, y.pt = f ∧ conditionSolutionIdeal O 0 D.F (Bases.zCond D a n b) S ≤ y.ker ∧ IsSub (off n false) y.sol (x false).sol := by
  choose sol fl pa _ using fun s => of_jet (x s) (pt s ▸ inferInstance) (hx s)
  have sub (s) : IsSub (off n s) (val f) ((x s).sol.map R.r) := by rw [sol_r, pt]; exact isSub (off_le n s) (bar f)
  obtain ⟨t, z, ht⟩ := exists_t fun s => (x s).sol.t
  have z0 (j : Fin (n + n + 1)) (e : j.1 = n) : (val f).t j = 0 := ker_le_cj_ker (R := Form.base E.κ) f (hf (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j e))))
  have rt : R.r ∘ t = (val f).t := t_ext (fun j e => by rw [z0 j e, Function.comp, z j e, map_zero]) fun s =>
    (Summands₂.map_blockParameter R.r.toRingHom t).symm.trans (by rw [ht]; exact (sub s).t)
  have F := flag_sum (y := fun s => ys (x s).sol.toLoc) le z (fun s v => ((fl s).loc v).free) (fl false).loc tie
  have mp {y : Bool → Mat n R} {Y : Mat (n + n + 1) E.κ} (h : ∀ s, (y s).map R.r = sm (off n s) n Y) : (bd y).map R.r = bd fun s => sm (off n s) n Y := by
    rw [bd_map _ (map_zero _), funext h]
  obtain ⟨_, η, Q⟩ := exists_sum sol (fun s => unit_j (x s)) z ht (F.isPlLoc (par_bdY pa)) fun v m =>
    ⟨sep.unit m rt (by rw [mp fun s => (sub s).r _, vandermondeDiagonals_blockDiag fun s j e => z0 j (ends_eq e)]), fun s => (seps s).unit m (by rw [← sol_r]; rfl) (by rw [← sol_r]; rfl)⟩
  obtain ⟨L, L1, L2, L3, L4, L5⟩ := Flag.exists_ext (par_z (a := a) le) (m := n) (by omega) F (par_bdY pa) (f.comp (plainLocalToUniversal O D Empty _)) lo
    ((avoids_comap (𝔭 := RingHom.ker f) map_plainLocalToUniversal).2 av) (by
      rw [val_plainLocalToUniversal, ← val_flag f hf, flag_map _ (map_zero _), rt, erase_flag]
      exact congrArg (flag _) (funext₂ fun v g => mp fun s => (sub s).y v g))
  have : IsLocalHom (cj (Form.base E.κ) f).pt := loc
  obtain ⟨y, y1, y2, rfl, -, y4, y5⟩ := FreeAcross.lift std lev big.prime (le_sup_left.trans hf)
    (fun v m w => big.sep v ((lev.mem _ (S.mem_primes.1 m)).resolve_left w)) fr (R' := Form.base E.κ) (f := R.r) r_onto (cj _ f) rfl
    ((le_sup_left.trans hf).trans (ker_le_cj_ker f)) Q (splits z) (fun g => by simp only [part_eq, subBlock_blockDiag_offset]; exact mp fun s => (sub s).r g)
    (fun v => by simp only [part_eq, subBlock_blockDiag_offset]; exact mp fun s => (sub s).j v) L1 L4
    (fun v g => by rw [part_eq, part_eq]; exact congrArg bd (funext fun s => Matrix.ext fun i k => L5 v g _ _ (across_emb.1 · rfl)))
    (L3.trans (val_plainLocalToUniversal f)) (Subsingleton.elim _ _)
  exact ⟨y, congrArg Tay.pt y1, sup_le y2 ((ideal_le_ker _).2 L2), by rw [L4, ht],
    fun v g => Matrix.ext fun i k => ((L5 v g (emb false i) (emb false k) (across_emb.1 · rfl)).trans bd_emb).symm, fun g => of_part (y := fun s => (x s).sol.r g) (y4 g),
    fun v => of_part (y := fun s => ((x s).sol.j v).y) (y5 v)⟩
end

theorem far_across {𝔶 : Ideal (PlainUniversalRing O D Empty (n + n + 1))} {X} (h : IsPBase 0 A 𝔶 X) :
    ∀ᶠ S in far A, ∀ 𝔮 ≤ 𝔶, 𝔮.IsPrime → conditionSolutionIdeal O 0 D.F (Bases.zCond D a n b) S ≤ 𝔮 → FreeAcross 0 D.F S {i | n < i.1} 𝔮 := by
  obtain ⟨T, l⟩ := h.level
  have no : D.F.toSubgroup ≠ D.K.G := fun e => D.c_notMem (D.K_le_k (e.le D.c_mem))
  obtain ⟨v, hv, -⟩ := far_frob (A := A) T.1 isOpen_univ (by simp) (by simp) ⟨1, trivial, map_one _⟩
  refine (IsBig.freeAcross std T.2 h.toIsBig ((le_sup_left.trans le_sup_left).trans l) (absurd · no) (splits fun j _ => congrFun (atP_t_eq_zero_of_le l) j)
    (fun i k ne => by rw [Pl.mul, dmul_zero_exp_eq_omul, atP_t_eq_zero_of_le l]; exact single_zero ne) (absurd · no) ⟨frob v, A.split _ hv (frob_mem v), h.indep v hv⟩ (absurd · no)).mono
    fun S ⟨u, hu, k⟩ 𝔮 le q ge => k 𝔮 q (le_sup_left.trans ge) (fun m => hu (le m)) (splits fun j e => ?_)
  exact (frac_zero 𝔮).2 (ge (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j e))))

theorem sub_z {𝔶 : Ideal (PlainUniversalRing O D Empty (n + n + 1))} (h : IsPBase 0 A 𝔶 (quiet D (a + (n + n + 1)))) (le : b + 2 * D.b ≤ n) : ∀ᶠ S in far A,
    (parallelLocus 0 𝔶 (Bases.zCond D a n b) S).comap (sb O D _ (off n false) n) = parallelLocus 0 (𝔶.comap (sb O D _ (off n false) n)) (RankInduction₂.blk D b) S := by
  have hs (s) := base_sub (off_le n s) h
  filter_upwards [eventually_far_un h, eventually_far_un (hs false), eventually_far_un (hs true), far_isLevel, far_across (a := a) (b := b) h] with S U U0 U1 lev fr
  have Z := U.isLocus (par_z le) (z_core.trans U.core)
  have P := U0.isLocus (par_blk (b := b)) (blk_core.trans U0.core)
  have ge : parallelLocus 0 (𝔶.comap (sb O D _ (off n false) n)) (RankInduction₂.blk D b) S ≤ (parallelLocus 0 𝔶 (Bases.zCond D a n b) S).comap (sb O D _ (off n false) n) := by
    obtain ⟨Δ, pr, ge, l, av, -, e⟩ := U.exists_diag (par_z le) (z_core.trans U.core)
    rw [U0.locus_eq par_blk (pr.comap (sb O D _ (off n false) n)) ((pall_le_comap_sb (𝔠 := (Bases.zCond D a n b).diag) (𝔠' := (RankInduction₂.blk D b).diag) (off_le n _) (fun _ => ends_eq)
      (fun v i h e => by rwa [show off n false + i = i from zero_add i]) nofun (fun _ _ => id) nofun id).trans (Ideal.comap_mono ge)) (Ideal.comap_mono l)
      (avoids_sub (off_le n _) av)]
    exact sat_le (Z.min.1.1.comap _) (first_le.trans (Ideal.comap_mono Z.min.1.2)) (Ideal.comap_mono (by rw [parallelLocus, e]; exact sat_le pr (pall_le_pall_diag.trans ge) le_rfl))
  generalize parallelLocus 0 𝔶 (Bases.zCond D a n b) S = 𝔷 at *
  obtain ⟨pr, hf⟩ := Z.min.1
  have no {n 𝔠} {I : Ideal (PlainUniversalRing O D Empty n)} (l : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ I) : IsNoetherianRing (_ ⧸ I) :=
    FlaggedLoci.noeth (le_sup_left.trans l) (have := (std (D := D) (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S); inferInstance)
  have := no hf
  obtain ⟨E, f, _, rfl, -⟩ := exists_scal (p := p) (𝔭 := 𝔷) Z.p_mem.1 Polynomial.monic_one
  refine le_antisymm (le_of_jets P.min.1.1 (no P.min.1.2) (f.comp (sb O D _ (off n false) n)) ge fun R x pt hx r hr => ?_) ge
  replace hx := P.min.1.2.trans hx
  have sep {s} {x : Tay E _ R} (e : x.pt = f.comp (sb O D _ (off n s) n)) : Sep S x.prime := sep_of (hs s) lev.1 (by rw [Tay.prime, e]; exact fun _ m => Z.le m)
  obtain ⟨x', pt', hx', tie⟩ := exists_second f hf (U1.smooth.mono (RingHom.ker_isPrime _) (fun _ m => hf (pall_le_comap_sb (𝔠 := Bases.zCond D a n b) (𝔠' := {})
    (off_le n true) (fun _ => ends_eq) nofun nofun nofun nofun id (Ideal.mem_sup_left m))) fun _ m => Z.le m) x pt hx
  obtain ⟨y, rfl, hy, sub⟩ := exists_link f hf le lev.1 (h.toIsBig.mono pr Z.le) (fr _ Z.le pr hf) (fun _ m => hf ((U.rel pr hf Z.le).le m)) Z.avoids (sep_of h lev.1 Z.le)
    (cond · x' x) (Bool.forall_bool.2 ⟨pt, pt'⟩) (Bool.forall_bool.2 ⟨hx, hx'⟩) (Bool.forall_bool.2 ⟨sep pt, sep pt'⟩) tie
  rw [jet_ext (y := y.comp (sb O D _ (off n false) n)) (pt ▸ inferInstance) pt hx (fun _ m => hy (first_le m)) (sep pt) sub (isSub (off_le n _) y.f.toRingHom)]
  obtain ⟨u, hu, m⟩ := (mem_sat pr).1 ((Z.smooth _ pr le_rfl Z.le Z.avoids).2.ge (x := sb O D _ (off n false) n r) hr)
  exact (unit_of_r ((y.res u).trans_ne (bar_ne hu))).mul_right_eq_zero.1 ((map_mul y.f _ _).symm.trans (hy m))
end ArtinAllFields.EF.LocalAtP.Lo
