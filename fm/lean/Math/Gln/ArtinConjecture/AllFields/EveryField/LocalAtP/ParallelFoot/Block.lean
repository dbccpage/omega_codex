import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelFoot.JetExtension
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.ParallelFoot
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Lo IsLocalRing
open Summands₂ (sm Ends)
open RingHom (ker)
open scoped Classical Matrix
variable {p n a b c k : ℕ} [Fact p.Prime] {O B Λ : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing Λ] [Algebra Λ B] {D : Setting p} {A : D.Cls}
  {S : D.K.Lev} {𝔠 𝔠' : Cond D.K} {𝔶 : Ideal (PlainUniversalRing O D Empty n)} {X : Set (WildPrime D.K)} {v : WildPrime D.K}

theorem wz_ideal_mono {P : Loc D.K n B} {Z Z'} (h : 𝔠.ideal O P ≤ 𝔠'.ideal O P) (z : 𝔠'.zero ⊆ Z') (l : Z ⊆ Z') : (wz 𝔠 Z).ideal O P ≤ (wz 𝔠' Z').ideal O P :=
  wz_ideal_le_of_mem (h.trans (wz_ideal_le_of_mem (𝔠 := wz 𝔠' Z') (Z := 𝔠'.zero) le_rfl fun j m => Cond.Eqn.mem (.zero j (z m)))) fun j m => Cond.Eqn.mem (.zero j (l m))
theorem isPar_wz (h : IsPar 𝔠 n) (Z) : IsPar (wz 𝔠 Z) n := ⟨⟨h.gap, h.tie⟩, h.wt, h.cut, h.mem⟩
theorem wz_ideal_le_of_un (U : IsUnobstructedBasePoint 𝔶 X S) (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔶) (Z) : (wz 𝔠 Z).ideal O (uP O D Empty n).toLoc ≤ 𝔶 :=
  wz_ideal_le_of_mem l fun j _ => U.core (Ideal.mem_sup_left (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j trivial))))

variable (n c O 𝔠) in
structure Holds : Prop where
  isPar : IsPar 𝔠 n
  char : ¬ 𝔠.modp
  le : c + 2 * D.b ≤ n
  zero : 𝔠.zero ⊆ {j | j < c ∨ c + 2 * D.b ≤ j}
  ge : (RankInduction₂.blk D c).ideal O (uP O D Empty n).toLoc ≤ 𝔠.ideal O (uP O D Empty n).toLoc
  fold : ∃ τ : Fin (n + 1) → Fin (n + 1), (∀ v (j : Fin (n + 1)) h, 𝔠.wt v j = some h → (RankInduction₂.blk D c).wt v (τ j) = some h) ∧ (∀ j, c ≤ j.1 → j.1 ≤ c + 2 * D.b → τ j = j) ∧
    ∀ v ∈ 𝔠.tie, ∀ i : Fin (n / 2 + 1), τ (sh 0 i) = τ (sh (n / 2 + 1) i)
  solutionCondition : ∀ {S} {E : Scal O} {R : ArtinLocalAlgebra E.κ} (f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ) (Y : TriangularComponentFamily D n R), IsLocalHom f → conditionSolutionIdeal O 0 D.F 𝔠 S ≤ ker f → Comps f Y →
    (∀ v, At (RankInduction₂.blk D 0) v O E.Λ fun g => sm c (2 * D.b) (Y v g)) → ∃ Y', Comps f Y' ∧ (∀ v, At 𝔠 v O E.Λ (Y' v)) ∧ ∀ v g, sm c (2 * D.b) (Y v g) = sm c _ (Y' v g)

theorem at_blk {y : Dec v.1 → Mat n B} (le : c + 2 * D.b ≤ n) (h : At {} v O Λ y) (k : At (RankInduction₂.blk D 0) v O Λ fun g => sm c (2 * D.b) (y g)) : At (RankInduction₂.blk D c) v O Λ y := by
  refine ⟨h.tri, h.one, h.mul, h.cont, h.tors, fun g i e w => ?_, h.cut, h.half, h.tie⟩
  obtain ⟨⟨m, l, u⟩, rfl⟩ := blk_wt.1 w
  obtain ⟨i, rfl⟩ := Summands₂.sh_surj le i l (by omega)
  exact k.wt g i _ (blk_wt.2 ⟨⟨m, by omega⟩, by rw [Summands₂.sh_val le]; push_cast; ring⟩)

theorem holds_blk (le : c + 2 * D.b ≤ n) : Holds n c O (RankInduction₂.blk D c) :=
  ⟨par_blk, id, le, Set.empty_subset _, le_rfl, ⟨id, fun _ _ _ => id, fun _ _ _ => rfl, nofun⟩, fun _ Y _ _ h k => ⟨Y, h, fun v => at_blk le (h.loc v) (k v), fun _ _ => rfl⟩⟩

theorem at_tied {y : Dec v.1 → Mat (n + n + 1) B} (h : At 𝔠 v O Λ y) (m : v ∈ 𝔠.tie) (s g) : (bd fun _ => sm (off n s) n (y g)) = y g := by
  have u := (h.half g · · m); have w := (h.tie g · · m)
  rw [show (n + n + 1) / 2 = n by omega] at u w
  refine ext_emb fun a i a' k => bd_emb.trans ?_
  split_ifs with e
  · subst e; cases s <;> cases a
    exacts [rfl, w i k, (w i k).symm, rfl]
  · exact (u _ _ (across_emb.2 e)).symm

theorem holds_z (le : b + 2 * D.b ≤ n) (s) : Holds (n + n + 1) (off n s + b) O (Bases.zCond D a n b) := by
  have o : off n s = 0 ∨ off n s = n + 1 := by cases s <;> simp [off]
  have τ (s) (i : Fin (n + 1)) : halves.symm (emb s i) = (s, i) := halves.symm_apply_apply (s, i)
  refine ⟨par_z le, id, by omega, fun j (e : j = n) => show _ ∨ _ by omega, blk_le_z le o,
    ⟨fun j => emb s (halves.symm j).2, fun v j h w => ?_, fun j _ _ => ?_, fun _ _ => ?_⟩, fun {S E R} f Y loc hf h k => ?_⟩
  · obtain ⟨⟨m, l⟩, rfl⟩ := blk_wt.1 w
    obtain ⟨i, rfl⟩ := Summands₂.sh_surj (off_le n false) j (Nat.zero_le _) (by omega)
    simp only [blk_wt, τ false i, emb_val false i, Summands₂.sh_val (off_le n s), cond] at l ⊢
    exact ⟨⟨m, by omega⟩, by push_cast; ring⟩
  · obtain ⟨i, rfl⟩ := Summands₂.sh_surj (off_le n s) j (by omega) (by omega)
    exact congrArg (emb s ·.2) (τ s i)
  · rw [show (n + n + 1) / 2 = n by omega]
    exact fun i => (congrArg (emb s ·.2) (τ false i)).trans (congrArg (emb s ·.2) (τ true i)).symm
  have ok := h.1.sub (off_le n s)
  have F := Lo.flag_sum (a := a) (t := 0) (y := fun _ => summandMatrixFamily (off n s) n Y) le (fun _ _ => rfl) (fun _ => ok.loc)
    (fun v => at_blk le (ok.loc v) (by simpa only [summandMatrixFamily, subBlock_subBlock le] using k v)) fun _ _ => rfl
  have all (v) : At (Bases.zCond D a n b) v O E.Λ (if v ∈ (Bases.zCond D a n b).tie then bdY (fun _ => summandMatrixFamily (off n s) n Y) v else Y v) := by
    split_ifs with m
    · have h := F.loc v
      exact ⟨h.tri, h.one, h.mul, h.cont, h.tors, h.wt, nofun, h.half, h.tie⟩
    · have h := h.loc v
      exact ⟨h.tri, h.one, h.mul, h.cont, h.tors, fun _ _ _ w => (m (.inl (blk_wt.1 w).1.1)).elim, h.cut, fun _ _ _ => m.elim, fun _ _ _ => m.elim⟩
  refine ⟨_, ⟨⟨fun v => (all v).free, funext fun v => ?_⟩, fun v g => ?_⟩, all, fun v g => ?_⟩
  · have : base D v ∈ (Bases.zCond D a n b).tie ↔ v ∈ (Bases.zCond D a n b).tie := or_congr_left (base_mem_VV_iff v)
    unfold par
    by_cases m : v ∈ (Bases.zCond D a n b).tie <;> simp only [this, m, if_true, if_false]
    exacts [congrFun (par_bdY fun _ => ok.eq) v, congrFun h.eq v]
  · by_cases m : v ∈ (Bases.zCond D a n b).tie <;> simp only [m, if_true, if_false]
    · have e := congrArg (Matrix.map · R.r) (at_tied ((of_jet (cj R f) loc (hf.trans (ker_le_cj_ker f))).2.1.loc v) m s g)
      have r := h.res v g
      rw [← show _ = val f from sol_r (cj R f)] at r ⊢
      simp only [bd_map _ (map_zero R.r)] at e
      exact (bd_map _ (map_zero _)).trans ((congrArg (fun y => bd fun _ => sm (off n s) n y) r).trans e)
    · exact h.res v g
  · by_cases m : v ∈ (Bases.zCond D a n b).tie <;> simp only [m, if_true, if_false]
    rw [← subBlock_subBlock le, ← subBlock_subBlock le, bdY, subBlock_blockDiag_offset]; rfl

theorem exists_pad (le : c + k ≤ n) (u : Fin k → B) : ∃ t : Fin n → B, u = blockParameter₂ c k t ∧ ∀ j : Fin n, j.1 < c ∨ c + k ≤ j.1 → t j = 0 :=
  ⟨fun j => if h : j.1 < c ∨ c + k ≤ j.1 then 0 else u ⟨j - c, by omega⟩, funext fun j => by simp [Summands₂.blockParameter_eq le, j.2.not_ge], fun _ h => dif_pos h⟩

theorem Holds.block (H : Holds n c O 𝔠) (h : IsPBase 0 A 𝔶 (quiet D a)) (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔶) : ∀ᶠ S in far A,
    (parallelLocus 0 𝔶 (wz 𝔠 {j | j < c ∨ c + 2 * D.b ≤ j}) S).comap (sb O D n c (2 * D.b)) = parallelLocus 0 (𝔶.comap (sb O D n c (2 * D.b))) (RankInduction₂.blk D 0) S := by
  have hs := base_sub H.le h
  obtain ⟨W, eW⟩ : ∃ W, {j | j < c ∨ c + 2 * D.b ≤ j} = W := ⟨_, rfl⟩
  have en (j : Fin n) (m : j.1 ∈ ends c (2 * D.b)) : j.1 ∈ W := eW.subset (show _ ∨ _ by cases m <;> omega)
  have bl := wz_ideal_mono H.ge (H.zero.trans eW.subset) le_rfl
  rw [eW]
  filter_upwards [eventually_far_un h, eventually_far_un hs, far_isLevel, far_extends h H.le] with S U U0 lev ex
  have Z := U.isLocus (isPar_wz H.isPar W) (wz_ideal_le_of_un U l W)
  have P := U0.isLocus (par_blk (b := 0)) (blk_core.trans U0.core)
  have wt (v i e) (w : (RankInduction₂.blk D 0).wt v i = some e) : (RankInduction₂.blk D c).wt v (c + i) = some e := by
    obtain ⟨⟨m, l⟩, rfl⟩ := blk_wt.1 w
    exact blk_wt.2 ⟨⟨m, by omega⟩, by push_cast; ring⟩
  have fl : conditionSolutionIdeal O 0 D.F (RankInduction₂.blk D 0) S ≤ (conditionSolutionIdeal O 0 D.F (wz 𝔠 W) S).comap (sb O D n c (2 * D.b)) :=
    (pall_le_comap_sb (𝔠 := wz (RankInduction₂.blk D c) W) (𝔠' := RankInduction₂.blk D 0) H.le en wt nofun nofun nofun id).trans (Ideal.comap_mono (sup_le_sup_left bl _))
  have ge : parallelLocus 0 (𝔶.comap (sb O D n c (2 * D.b))) (RankInduction₂.blk D 0) S ≤ (parallelLocus 0 𝔶 (wz 𝔠 W) S).comap (sb O D n c (2 * D.b)) := by
    obtain ⟨Δ, pr, ge, l, av, -, e⟩ := U.exists_diag (isPar_wz H.isPar W) (wz_ideal_le_of_un U l W)
    rw [U0.locus_eq par_blk (pr.comap (sb O D n c _)) ((pall_le_comap_sb (𝔠 := (wz (RankInduction₂.blk D c) W).diag) (𝔠' := (RankInduction₂.blk D 0).diag) H.le en
      wt nofun (fun _ _ => id) nofun id).trans (Ideal.comap_mono (diag_le ge (bl.trans ((le_sup_right.trans pall_le_pall_diag).trans ge))))) (Ideal.comap_mono l) (avoids_sub H.le av)]
    exact sat_le (Z.min.1.1.comap _) (fl.trans (Ideal.comap_mono Z.min.1.2)) (Ideal.comap_mono (by rw [parallelLocus, e]; exact sat_le pr (pall_le_pall_diag.trans ge) le_rfl))
  generalize parallelLocus 0 𝔶 (wz 𝔠 W) S = 𝔷 at *
  obtain ⟨pr, hf⟩ := Z.min.1
  have no {n 𝔠} {I : Ideal (PlainUniversalRing O D Empty n)} (l : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ I) : IsNoetherianRing (_ ⧸ I) :=
    FlaggedLoci.noeth (le_sup_left.trans l) (have := (std (D := D) (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S); inferInstance)
  have nil {n 𝔠} {I : Ideal (PlainUniversalRing O D Empty n)} (l : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ I) : conditionSolutionIdeal O 0 D.F {} S ≤ I := (sup_le_sup_left JetLifting.empty_cond_ideal_le _).trans l
  have := no hf
  obtain ⟨E, f, loc, rfl, -⟩ := exists_scal (p := p) (𝔭 := 𝔷) (mt Z.p_mem.1 H.char) Polynomial.monic_one
  refine le_antisymm (le_of_jets P.min.1.1 (no P.min.1.2) (f.comp (sb O D n c _)) ge fun R x pt hx r hr => ?_) ge
  replace hx := P.min.1.2.trans hx
  replace ex := ex f ⟨loc, nil hf, Z.le, Z.avoids⟩ fun j m => (Z.t_mem j).2 (en j m)
  have lx : IsLocalHom x.pt := pt ▸ localComp _ f
  obtain ⟨Y, co, e⟩ := ex.loc (ys x.sol.toLoc) ⟨okY_ys_of_pall_le_ker x lx hx, fun v g => by rw [← pt, ← sol_r]; rfl⟩
  obtain ⟨Y', co, all, e'⟩ := H.solutionCondition f Y loc ((sup_le_sup_left (wz_ideal_mono le_rfl (H.zero.trans eW.subset) (H.zero.trans eW.subset)) _).trans hf) co
    (by simp only [← e]; exact (of_jet x lx hx).2.1.loc)
  obtain ⟨t, ht, t0⟩ := exists_pad H.le x.sol.t
  have F : Lo.Flag (wz 𝔠 W) O E.Λ t Y' := ⟨fun j m => t0 j (eW.superset m), fun _ => H.char.elim, fun v =>
    have h := all v; ⟨h.tri, h.one, h.mul, h.cont, h.tors, h.wt, h.cut, h.half, h.tie⟩⟩
  obtain ⟨w, w1, w2, w3⟩ := F.exists_jet co.eq (f.comp (plainLocalToUniversal O D Empty n)) (by
    rw [val_plainLocalToUniversal, ← val_flag f hf, flag_map _ (map_zero _)]
    refine congrArg₂ flag (funext fun j => ?_) (funext₂ co.res)
    by_cases m : j.1 < c ∨ c + 2 * D.b ≤ j.1
    · rw [Function.comp, t0 j m, map_zero]; exact Eq.symm (ker_le_cj_ker (R := Form.base E.κ) f ((Z.t_mem j).2 (eW.subset m)))
    obtain ⟨i, rfl⟩ : ∃ i, Summands₂.ed H.le i = j := ⟨⟨j - c, by omega⟩, Fin.ext (by simp only [Summands₂.ed_val_eq_add]; omega)⟩
    rw [Function.comp, ← Summands₂.blockParameter_eq H.le t, ← ht, ← Summands₂.blockParameter_eq H.le (val f).t, ← (sub_val H.le f).t, ← pt, ← sol_r]; rfl)
  obtain ⟨z, z1, z2, z3⟩ := lift_jet f (U.smooth.mono pr (le_sup_left.trans hf) Z.le) w (le_sup_left.trans w1) w2
  rw [← z3, Lo.map_comp, map_plainLocalToUniversal] at w3
  have hz : conditionSolutionIdeal O 0 D.F (wz 𝔠 W) S ≤ z.ker := sup_le z1 ((ideal_le_ker _).2 (w3 ▸ F.ideal))
  replace w3 : z.sol.toLoc = flag t Y' := w3
  obtain ⟨y, rfl, hy, lo, sub⟩ := ex.glob z x z2 pt (nil hz) (nil hx) (by rw [w3]; exact fun j m => F.zero j (en j m)) (by rw [w3]; exact ht)
    (by rw [w3]; exact fun v g => (e v g).trans (e' v g))
  replace hy := of_loc hz hy lo
  rw [jet_ext (y := y.comp (sb O D n c _)) lx pt hx (fun _ m => hy (fl m)) (sep_of hs lev.1 (by rw [Tay.prime, pt]; exact fun _ m => Z.le m)) sub (sub_jet H.le y)]
  obtain ⟨u, hu, m⟩ := (mem_sat pr).1 ((Z.smooth _ pr le_rfl Z.le Z.avoids).2.ge (x := sb O D n c _ r) hr)
  exact (unit_of_r ((y.res u).trans_ne (bar_ne hu))).mul_right_eq_zero.1 ((map_mul y.f _ _).symm.trans (hy m))
end ArtinAllFields.EF.LocalAtP.ParallelFoot
