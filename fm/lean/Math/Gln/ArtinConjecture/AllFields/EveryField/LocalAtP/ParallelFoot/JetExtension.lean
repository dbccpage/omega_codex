import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelFoot.Sum
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.GenericSummand
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.ParallelFoot
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Lo IsLocalRing
open Summands₂ (sm Ends)
open RingHom (ker)
open scoped Classical Matrix
variable {p n c k m : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔠 : Cond D.K}
  {E : Scal O} {R : ArtinLocalAlgebra E.κ} {𝔶 : Ideal (PlainUniversalRing O D Empty n)} {f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ} {g : PlainUniversalRing O D Empty k →ₐ[O] E.Λ}

def wz (𝔠 : Cond D.K) (Z : Set ℕ) : Cond D.K := { 𝔠 with zero := Z }

theorem wz_ideal_le_of_mem {P : Loc D.K n B} {I Z} (h : 𝔠.ideal O P ≤ I) (z : ∀ j : Fin n, j.1 ∈ Z → P.t j ∈ I) : (wz 𝔠 Z).ideal O P ≤ I := by
  refine Ideal.span_le.2 fun r e => ?_
  cases e
  case zero => exact z _ ‹_›
  all_goals refine h (Cond.Eqn.mem ?_)
  exacts [.w, .tri _ _ _ _ ‹_›, .chr .., .tors _ _ _ ‹_›, .wt _ _ _ _ ‹_› ‹_›, .cut _ _ _ _ ‹_›, .half _ _ _ _ ‹_› ‹_›, .tie _ _ _ _ ‹_›, .modp _ ‹_› ‹_›]

theorem comp_le (le : c + k ≤ n) (φ : PlainUniversalRing O D Empty n →ₐ[O] B) (h : conditionSolutionIdeal O 0 D.F {} S ≤ ker φ) (z : Ends c k ((uP O D Empty n).map φ).t) :
    conditionSolutionIdeal O 0 D.F {} S ≤ ker (φ.comp (sb O D n c k)) := fun _ m =>
  have : conditionSolutionIdeal O 0 D.F (wz {} (ends c k)) S ≤ ker φ := sup_le (le_sup_left.trans h) (wz_ideal_le_of_mem (le_sup_right.trans h) z)
  this (pall_le_comap_sb (𝔠 := wz {} (ends c k)) (𝔠' := {}) le (fun _ => id) nofun nofun nofun nofun id m)

theorem okY_ys_of_pall_le_ker (x : Tay E (PlainUniversalRing O D Empty n) R) (i : IsLocalHom x.pt) (h : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ x.ker) : IsFlaggedParallel O E.Λ (ys x.sol.toLoc) :=
  have := (of_jet x i h).2; ⟨fun v => (this.1.loc v).free, this.2.1⟩

theorem of_loc {x y : Tay E (PlainUniversalRing O D Empty n) R} (h : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ x.ker) (s : plainSolutionIdeal O 0 D.F S ≤ y.ker) (e : y.sol.toLoc = x.sol.toLoc) : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ y.ker :=
  sup_le s ((ideal_le_ker y.f).2 ((congrArg (𝔠.ideal O) e).trans ((ideal_le_ker x.f).1 (le_sup_right.trans h))))

theorem sub_jet (le : c + k ≤ n) (z : Tay E (PlainUniversalRing O D Empty n) R) : IsSub c z.sol (z.comp (sb O D n c k)).sol := isSub le z.f.toRingHom
theorem sub_val (le : c + k ≤ n) (f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ) : IsSub c (val f) (val (f.comp (sb O D n c k))) := isSub le (bar f)

theorem exists_ext {Z t} {y : TriangularComponentFamily D n R} (h : Lo.Flag { cut := fun _ => Z } O E.Λ t y) (e : par y = y)
    (f : PlainLocalUniversalRing O D Empty n →ₐ[O] E.Λ) [IsLocalHom f] (l : conditionLocalIdeal₂ O n {} ≤ ker f) (av : (uQ O D Empty n).Avoids O 1 (ker f))
    (r : (flag t y).map R.r = eraseLoc Z ((uQ O D Empty n).map (bar f))) : ∃ L : Loc D.K n R, IsFlaggedParallel O E.Λ (ys L) ∧
      L.map R.r = (uQ O D Empty n).map (bar f) ∧ ∀ v g (i k : Fin (n + 1)), ¬ Across Z i k → (L.c v g).y i k = y v g i k := by
  have c : IsPar ({} : Cond D.K) n := ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  rw [← bot_sup_eq fun _ : WildPrime D.K => Z] at h
  obtain ⟨j, hj⟩ : ∃ j : _ →ₐ[O] _, (uQ O D Empty n).map j = uL O D.K n := ⟨_, map_ev (fun a => by rw [uL, co_of]; exact Ser.X_mem a) Empty.elim⟩
  have ji : j.comp (inc O D n) = .id O _ := Ser.hom_ext _ _ (X_eq (show (uL O D.K n).map _ = uL O D.K n by rw [Lo.map_comp, map_inc, hj]))
  obtain ⟨x, x1, x2, x3⟩ := h.exists_jet e (((f.comp (inc O D n)).comp (erase O n fun _ => Z)).comp j) (r.trans (by
    show _ = (((uQ O D Empty n).map j).map (erase O n fun _ => Z)).map (bar (f.comp (inc O D n)))
    rw [hj, map_erase _ _ (map_zero _), ← map_inc]; rfl))
  obtain ⟨z, z1, z2, z3⟩ := lift_jet (f.comp (inc O D n)) (c.toValid.smooth_erase D.f1 (RingHom.ker_isPrime (f.comp (inc O D n))) (fun _ a => l (inc_le a))
    ((avoids_comap (𝔭 := ker f) map_inc).2 av) (fun _ => Z) nofun) (x.comp (inc O D n)) (fun _ a => x1 (inc_le a))
    (by rw [Tay.comp_pt, x2, AlgHom.comp_assoc, ji, AlgHom.comp_id])
  have pt : (z.comp (ret O D n)).pt = f := by rw [Tay.comp_pt, z2]; exact AlgHom.ext fun a => (RingHom.sub_mem_ker_iff f).1 (l (inc_ret a))
  have : IsLocalHom (z.comp (ret O D n)).pt := by rwa [pt]
  have k : conditionLocalIdeal₂ O n {} ≤ (z.comp (ret O D n)).ker := fun _ a => z1 (ret_le c a)
  have er : eraseLoc Z ((uL O D.K n).map z.f) = flag t y := by rw [← map_erase _ _ (map_zero _), ← Lo.map_comp, z3, Tay.comp_f, Lo.map_comp, map_inc, x3]
  have ok := of_isPlLoc ((std.jet_loc_iff _).1 (le_sup_left.trans k)) ((ideal_le_ker _).1 (le_sup_right.trans k))
  refine ⟨(uQ O D Empty n).map (z.comp (ret O D n)).f, ⟨ok.1.loc, ok.2.1⟩, by rw [← pt, ← r_comp]; rfl, fun v g i k n => ?_⟩
  rw [Tay.comp_f, Lo.map_comp, map_ret, parLoc_map _ (map_zero _), ← e, ← show ys _ = y from congrArg ys er]
  simp only [parLoc, flag, par]; split
  exacts [(if_neg n).symm, (if_neg (mt across_symm n)).symm]

variable (f) in
structure Comps (Y : TriangularComponentFamily D n R) : Prop extends IsFlaggedParallel O E.Λ Y where
  res : ∀ v g, (Y v g).map R.r = ((val f).c v g).y

variable (S c f g) in
structure Extends : Prop where
  loc : ∀ {R : ArtinLocalAlgebra E.κ} (X : TriangularComponentFamily D k R), Comps g X → ∃ Y, Comps f Y ∧ ∀ v g, X v g = sm c k (Y v g)
  glob : ∀ {R : ArtinLocalAlgebra E.κ} (z : Tay E (PlainUniversalRing O D Empty n) R) (x : Tay E (PlainUniversalRing O D Empty k) R), z.pt = f → x.pt = g → conditionSolutionIdeal O 0 D.F {} S ≤ z.ker → conditionSolutionIdeal O 0 D.F {} S ≤ x.ker →
    Ends c k z.sol.t → x.sol.t = blockParameter₂ c k z.sol.t → (∀ v g, (x.sol.c v g).y = sm c k (z.sol.c v g).y) →
    ∃ y : Tay E (PlainUniversalRing O D Empty n) R, y.pt = f ∧ plainSolutionIdeal O 0 D.F S ≤ y.ker ∧ y.sol.toLoc = z.sol.toLoc ∧ IsSub c y.sol x.sol

variable (𝔶 S f) in
structure IsPt : Prop where
  loc : IsLocalHom f
  ge : conditionSolutionIdeal O 0 D.F {} S ≤ ker f
  le : ker f ≤ 𝔶
  av : (uP O D Empty n).Avoids O 1 (ker f)

namespace Two
variable (C : Two n)
theorem part_eq (y : Mat n B) : part C.I 1 y = C.bd fun s => sm (C.c s) (C.k s) y := C.ext_emb (by simp [part, C.mem_I])
theorem of_part {x : Mat n B} {y} (h : ∃ a, part C.I 1 x = part C.I a (C.bd y)) : y false = sm (C.c false) (C.k false) x := by
  obtain ⟨a, h⟩ := h
  ext i k
  simpa [part, C.mem_I] using (congrFun₂ h (C.emb false i) (C.emb false k)).symm

theorem erase_flag (t) (y : TriangularComponentFamily D n B) : eraseLoc {C.edge} (flag t y) = flag t fun v g => C.bd fun s => sm (C.c s) (C.k s) (y v g) :=
  Loc.ext rfl (funext₃ fun v g => C.all_emb (by simp [eraseLoc, flag])) rfl (funext₂ fun v g => El.ext (C.ext_emb (by simp [eraseLoc, flag, C.across_emb])) rfl)

theorem res_bd {y : ∀ s, Mat (C.k s) R} {Y : Mat n E.κ} (h : ∀ s, (y s).map R.r = sm (C.c s) (C.k s) Y) : (C.bd y).map R.r = C.bd fun s => sm (C.c s) (C.k s) Y := by
  rw [C.bd_map _ (map_zero _), funext h]

theorem exists_comps (h : IsPt S 𝔶 f) {X : TriangularComponentFamily D (C.k false) R} (ok : IsFlaggedParallel O E.Λ X) (r : ∀ v g, (X v g).map R.r = sm (C.c false) _ ((val f).c v g).y) :
    ∃ Y, Comps f Y ∧ ∀ v g, X v g = sm (C.c false) _ (Y v g) := by
  have := h.loc
  have o := okY_ys_of_pall_le_ker (cj R f) h.loc (h.ge.trans (ker_le_cj_ker f))
  have e : _ = val f := sol_r (cj R f)
  generalize (cj R f).sol = P at o e
  obtain ⟨F, pa⟩ := C.flag_sum P.t (y := Bool.rec X (summandMatrixFamily (C.c true) _ (ys P.toLoc))) (Bool.forall_bool.2 ⟨ok, o.sub (C.le _)⟩)
  have lo : conditionLocalIdeal₂ O n {} ≤ ker (f.comp (plainLocalToUniversal O D Empty n)) := by
    rw [conditionLocalIdeal₂, sup_le_iff, std.plainLocalIdeal_le, ideal_le_ker, Lo.map_comp, map_plainLocalToUniversal]
    exact ⟨(congrArg _ (Subsingleton.elim _ _)).mp ((std.plainSolutionIdeal_le f).1 (le_sup_left.trans h.ge)).toIsPlainLocalData, (ideal_le_ker f).1 (le_sup_right.trans h.ge)⟩
  obtain ⟨L, L1, L2, L3⟩ := exists_ext F pa (f.comp (plainLocalToUniversal O D Empty _)) lo ((avoids_comap (𝔭 := ker f) map_plainLocalToUniversal).2 h.av) (by
    rw [val_plainLocalToUniversal, ← val_flag f h.ge, flag_map _ (map_zero _), C.erase_flag]
    exact congrArg₂ flag (by rw [← e]; rfl) (funext₂ fun v g => C.res_bd (Bool.forall_bool.2 ⟨r v g, by rw [← e]; rfl⟩)))
  exact ⟨ys L, ⟨L1, fun v g => congrArg (ys · v g) (L2.trans (val_plainLocalToUniversal f))⟩,
    fun v g => Matrix.ext fun i k => ((L3 v g (C.emb false i) (C.emb false k) (C.across_emb.1 · rfl)).trans C.bd_eq).symm⟩

theorem exists_link (lev : D.IsLevel A.set S) (z : Tay E (PlainUniversalRing O D Empty n) R) (h : IsPt S 𝔶 z.pt) (hz : conditionSolutionIdeal O 0 D.F {} S ≤ z.ker) (big : IsBig 0 A z.prime)
    (fr : FreeAcross 0 D.F S C.I z.prime) (sep : Lo.Sep S z.prime) (en : Ends (C.c false) (C.k false) z.sol.t) (x : ∀ s, Tay E (PlainUniversalRing O D Empty (C.k s)) R)
    (H : ∀ s, IsLocalHom (x s).pt ∧ conditionSolutionIdeal O 0 D.F {} S ≤ (x s).ker ∧ Lo.Sep S (x s).prime ∧ IsSub (C.c s) (val z.pt) (val (x s).pt) ∧
      (x s).sol.t = blockParameter₂ (C.c s) _ z.sol.t ∧ ∀ v g, ((x s).sol.c v g).y = sm (C.c s) _ (z.sol.c v g).y) :
    ∃ y : Tay E (PlainUniversalRing O D Empty n) R, y.pt = z.pt ∧ plainSolutionIdeal O 0 D.F S ≤ y.ker ∧ y.sol.toLoc = z.sol.toLoc ∧ IsSub (C.c false) y.sol (x false).sol := by
  choose loc hx seps sub ht hy using H
  replace sub (s) : IsSub (C.c s) (val z.pt) ((x s).sol.map R.r) := by rw [sol_r]; exact sub s
  have ens (s) : Ends (C.c s) (C.k s) z.sol.t := fun j e => en j (C.ends_iff.2 (C.ends_iff.1 e))
  have rt : R.r ∘ z.sol.t = (val z.pt).t := by rw [← sol_r]; rfl
  obtain ⟨F, pa⟩ := C.flag_sum z.sol.t fun s => okY_ys_of_pall_le_ker (x s) (loc s) (hx s)
  obtain ⟨_, η, Q⟩ := C.exists_sum (fun s => (of_jet (x s) (loc s) (hx s)).1) (fun s => unit_j (x s)) ens (fun s => (ht s).symm) (F.isPlLoc pa) fun v m =>
    ⟨sep.unit m rt (by rw [C.res_bd fun s => (sub s).r _, C.vandermondeDiagonals_blockDiag fun s j e => by rw [← rt, Function.comp, ens s j e, map_zero]]),
      fun s => (seps s).unit m (by rw [← sol_r]; rfl) (by rw [← sol_r]; rfl)⟩
  have : IsLocalHom (cj (Form.base E.κ) z.pt).pt := h.loc
  obtain ⟨y, y1, y2, e, -, y4, y5⟩ := FreeAcross.lift std lev big.prime (le_sup_left.trans h.ge)
    (fun v m w => big.sep v ((lev.mem _ (S.mem_primes.1 m)).resolve_left w)) fr (R' := Form.base E.κ) (f := R.r) r_onto (cj _ z.pt) rfl
    ((le_sup_left.trans h.ge).trans (ker_le_cj_ker _)) Q (C.splits en) (fun g => by simp only [C.part_eq, C.subBlock_blockDiag_ranks]; exact C.res_bd fun s => (sub s).r g)
    (fun v => by simp only [C.part_eq, C.subBlock_blockDiag_ranks]; exact C.res_bd fun s => (sub s).j v) (L := z.sol.toLoc)
    ((congrArg _ (Subsingleton.elim _ _)).mp (of_jet z h.loc hz).1.toIsPlainLocalData) rfl
    (fun v g => by rw [C.part_eq, C.part_eq]; exact congrArg C.bd (funext fun s => (C.subBlock_blockDiag_ranks.trans (hy s v g)).symm))
    (congrArg (·.toLoc) (sol_r z)) (Subsingleton.elim _ _)
  exact ⟨y, (congrArg Tay.pt y1 :), y2, e, by rw [e, ht], by rw [e]; exact hy _, fun g => C.of_part (y := fun s => (x s).sol.r g) (y4 g),
    fun v => C.of_part (y := fun s => ((x s).sol.j v).y) (y5 v)⟩
end Two

theorem Two.far_free (C : Two n) {X} (h : IsPBase 0 A 𝔶 X) :
    ∀ᶠ S in far A, ∀ 𝔮 ≤ 𝔶, 𝔮.IsPrime → plainSolutionIdeal O 0 D.F S ≤ 𝔮 → (∀ j : Fin n, j.1 ∈ ends (C.c false) (C.k false) → (uP O D Empty n).t j ∈ 𝔮) → FreeAcross 0 D.F S C.I 𝔮 := by
  obtain ⟨T, l⟩ := h.level
  have no : D.F.toSubgroup ≠ D.K.G := fun e => D.c_notMem (D.K_le_k (e.le D.c_mem))
  obtain ⟨v, hv, -⟩ := far_frob (A := A) T.1 isOpen_univ (by simp) (by simp) ⟨1, trivial, map_one _⟩
  refine (IsBig.freeAcross std T.2 h.toIsBig ((le_sup_left.trans le_sup_left).trans l) (absurd · no) (C.splits fun j _ => congrFun (atP_t_eq_zero_of_le l) j)
    (fun i k ne => by rw [Pl.mul, dmul_zero_exp_eq_omul, atP_t_eq_zero_of_le l]; exact single_zero ne) (absurd · no) ⟨frob v, A.split _ hv (frob_mem v), h.indep v hv⟩ (absurd · no)).mono
    fun S ⟨u, hu, k⟩ 𝔮 le q ge z => k 𝔮 q ge (fun m => hu (le m)) (C.splits fun j e => ?_)
  exact (frac_zero 𝔮).2 (z j e)

set_option maxHeartbeats 400000 in
theorem far_end {X} (h : IsPBase 0 A 𝔶 X) (lt : k < n) (e : c = 0 ∨ c + k = n) : ∀ᶠ S in far A, ∀ {E : Scal O} (f : _ →ₐ[O] E.Λ) (g : PlainUniversalRing O D Empty k →ₐ[O] E.Λ),
    IsPt S 𝔶 f → Ends c k ((uP O D Empty n).map f).t → IsLocalHom g → Lo.Sep S (ker g) → IsSub c (val f) (val g) → Extends c S f g := by
  obtain ⟨C, rfl, rfl⟩ : ∃ C : Two n, C.c false = c ∧ C.k false = k :=
    ⟨⟨(cond · (if c = 0 then k + 1 else 0) c), (cond · (n - k - 1) k), by simp only [cond]; split <;> omega⟩, rfl, rfl⟩
  filter_upwards [far_isLevel, C.far_free h] with S lev fr E f g P en lg sep sub
  refine ⟨fun X c => C.exists_comps P c.1 fun v g => (c.res v g).trans (sub.y v g), ?_⟩
  rintro R z x rfl rfl hz hx en' ht hy
  obtain ⟨x, rfl, e⟩ : ∃ X : ∀ s, Tay E (PlainUniversalRing O D Empty (C.k s)) R, X false = x ∧ X true = z.comp (sb O D n (C.c true) _) := ⟨Bool.rec _ _, rfl, rfl⟩
  have := P.loc
  have q := RingHom.ker_isPrime z.pt
  have s := sub_jet (C.le true) z
  refine C.exists_link lev.1 z P hz (h.toIsBig.mono q P.le) (fr z.prime P.le q (le_sup_left.trans P.ge) en)
    (sep_of h lev.1 P.le) en' x (Bool.forall_bool.2 ⟨⟨lg, hx, sep, sub, ht, hy⟩, ?_⟩)
  rw [e]
  exact ⟨localComp _ z.pt, comp_le (C.le true) z.f hz fun j e => en' j (C.ends_iff.2 (C.ends_iff.1 e)), sep_of (base_sub (C.le true) h) lev.1 fun _ m => P.le m,
    sub_val (C.le true) z.pt, s.t, s.y⟩

theorem sh_self : (sh 0 : Fin (n + 1) → Fin (n + 1)) = id := funext fun i => Fin.ext ((Summands₂.sh_val (by omega) i).trans (zero_add _))
theorem sm_zero_self (y : Mat n B) : sm 0 n y = y := by rw [sm, sh_self]; rfl
theorem subT_self (t : Fin n → B) : blockParameter₂ 0 n t = t := funext fun j => by simp [blockParameter₂]

theorem sub_whole (P : Pl D Empty n B) : P.sub 0 n = P := by
  have e (g) : submatrixElement 0 n P.t g = g := by simp [submatrixElement, sh_self, subT_self]
  have m (η : Fin (n + 1) → B) (M : Mat n B) : poly η %ₘ M.charpoly = poly η := (Summands₂.mon_charpoly M).mod_eq 0 (fun _ => Summands₂.coeff_poly_of_lt η) (by simp)
  simp only [Pl.sub, Sol.sub, Loc.sub, Par.sub, sh_self, subT_self, e, m, Summands₂.coeff_poly]; rfl

theorem sb_zero_eq_id : sb O D n 0 n = .id O _ := Ser.hom_ext _ _ fun a => by rw [sb, sub_whole, Pl.hom, Ser.ev_X uP_co, uP, Pl.co_of]; rfl

theorem Extends.refl (l : IsLocalHom f) : Extends 0 S f f := by
  refine ⟨fun X c => ⟨X, c, fun _ _ => (sm_zero_self _).symm⟩, fun z x a b hz hx _ t y => ⟨x, b, le_sup_left.trans hx, ?_, by constructor <;> simp only [sm_zero_self, subT_self, implies_true]⟩⟩
  simp only [sm_zero_self, subT_self] at t y
  exact (of_jet x (b ▸ l) hx).2.2.2.symm.trans ((congrArg₂ flag t (funext₂ y)).trans (of_jet z (a ▸ l) hz).2.2.2)

theorem ends_two {t : Fin n → B} (e : c + m = n) (z : Ends c k t) : Ends c m t ∧ Ends 0 k (blockParameter₂ c m t) :=
  ⟨fun j h => z j (.inl (h.resolve_right (by omega))), fun j (h : _ ∨ _) => (Summands₂.blockParameter_eq e.le t j).trans (z _ (.inr (by rw [Summands₂.ed_val_eq_add]; omega)))⟩

theorem sub_iff {P : Pl D Empty n B} {Q : Pl D Empty m B} {X : Pl D Empty k B} (le : 0 + k ≤ m) (h : IsSub c P Q) : IsSub 0 Q X ↔ IsSub c P X := by
  constructor <;> intro k <;> constructor <;> simp only [k.t, k.y, k.r, k.j, h.t, h.y, h.r, h.j, subBlock_subBlock le, Summands₂.blockParameter_blockParameter le, add_zero, implies_true]

theorem Extends.trans (e : c + m = n) (le : 0 + k ≤ m) (a : Extends c S f (f.comp (sb O D n c m))) (b : Extends 0 S (f.comp (sb O D n c m)) g) : Extends c S f g := by
  refine ⟨fun X h => ?_, fun z x pz px hz hx en t y => ?_⟩
  · obtain ⟨X', h, u⟩ := b.loc X h
    obtain ⟨Y, h, w⟩ := a.loc X' h
    exact ⟨Y, h, fun v g => by rw [u, w, subBlock_subBlock le]; rfl⟩
  obtain ⟨e1, e2⟩ := ends_two e en
  have s := sub_jet e.le z
  have hz' : conditionSolutionIdeal O 0 D.F {} S ≤ (z.comp (sb O D n c m)).ker := comp_le e.le z.f hz e1
  obtain ⟨w, pw, hw, l, sub⟩ := b.glob _ x (by rw [Tay.comp_pt, pz]) px hz' hx (by rwa [s.t]) (by rwa [s.t, Summands₂.blockParameter_blockParameter le]) fun v g => by rw [s.y, subBlock_subBlock le]; exact y v g
  obtain ⟨y, py, hy, l, sub'⟩ := a.glob z w pz pw hz (of_loc hz' hw l) e1 (by rw [l, s.t]) (by rw [l]; exact s.y)
  exact ⟨y, py, hy, l, (sub_iff le sub').1 sub⟩

theorem far_extends {X} (h : IsPBase 0 A 𝔶 X) (le : c + k ≤ n) : ∀ᶠ S in far A, ∀ {E : Scal O} (f : _ →ₐ[O] E.Λ),
    IsPt S 𝔶 f → Ends c k ((uP O D Empty n).map f).t → Extends c S f (f.comp (sb O D n c k)) := by
  have last {k} (e : c + k = n) : ∀ᶠ S in far A, ∀ {E : Scal O} (f : _ →ₐ[O] E.Λ),
      IsPt S 𝔶 f → Ends c k ((uP O D Empty n).map f).t → Extends c S f (f.comp (sb O D n c k)) := by
    by_cases lt : k < n
    · filter_upwards [far_isLevel, far_end h lt (.inr e)] with S lev H E f P en
      exact H f _ P en (have := P.loc; localComp _ f) (sep_of (base_sub e.le h) lev.1 fun _ m => P.le m) (sub_val e.le f)
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ n = k := by omega
    exact .of_forall fun S E f P _ => by rw [sb_zero_eq_id]; exact .refl P.loc
  obtain e | lt := le.eq_or_lt
  · exact last e
  obtain ⟨m, e⟩ : ∃ m, c + m = n := ⟨n - c, by omega⟩
  filter_upwards [far_isLevel, last e, far_end (base_sub e.le h) (k := k) (by omega) (.inl rfl)] with S lev a b E f P en
  have := P.loc
  obtain ⟨e1, e2⟩ := ends_two e en
  exact (a f P e1).trans e (by omega) (b _ _ ⟨localComp _ f, comp_le e.le f P.ge e1, fun _ m => P.le m, avoids_sub e.le P.av⟩
    ((congrArg (Ends 0 k) (isSub e.le f.toRingHom).t).mpr e2) (localComp _ f) (sep_of (base_sub le h) lev.1 fun _ m => P.le m) ((sub_iff (by omega) (sub_val e.le f)).2 (sub_val le f)))
end ArtinAllFields.EF.LocalAtP.ParallelFoot
