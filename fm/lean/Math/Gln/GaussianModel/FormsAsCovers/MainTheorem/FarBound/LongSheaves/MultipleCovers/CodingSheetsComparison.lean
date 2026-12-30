import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.RayRowControl
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational _root_.FormsAsCovers.Summit.Far.Line Subquotient₃ ZeroObject
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Words (Pair length)
open Lift (numbers)
open Lift.Worlds (LimitModel valueSystemUltrafilter eventually_twin)

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {G B S R R' : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] [Ring R'] [BigLength R'] {A : Language.Rich 𝔸} {h : G} {𝒰 : Set (Lift.Chart A)} {M M' : GrMod 𝒜 (Spaces R)} {e : ℝ}

def carry (p : Partial h 𝒰 K e M M') (J : Spaces R ⥤ Spaces R') [J.Additive] (same : ∀ {U V} (f : U ⟶ V), rank (J.map f) = rank f) : Partial h 𝒰 K e (M.map J) (M'.map J) where
  app c := J.map (p.app c)
  comm a b x := (J.map_comp ..).symm.trans ((J.congr_map (p.comm a b x)).trans (J.map_comp ..))
  near n m := by
    have size V : len (J.obj V) = len V := by simpa using same (𝟙 V)
    change isoError (J.map _) ≤ _
    simpa only [isoError_eq, size, same] using p.near n m

theorem partial_of_retracts {Y Y' : G → Spaces R} (u : ∀ c, Retract (M.obj c) (Y c)) (v : ∀ c, Retract (M'.obj c) (Y' c)) (φ : ∀ c, Y c ⟶ Y' c)
    (eq : ∀ a b x, ((u a).r ≫ M.act a b x ≫ (u b).i) ≫ φ b = φ a ≫ (v a).r ≫ M'.act a b x ≫ (v b).i) (near : ∀ n ∈ Icc 1 K, isoError (φ (n • h)) ≤ e) :
    Nonempty (Partial h 𝒰 K e M M') := by
  refine ⟨fun c => (u c).i ≫ φ c ≫ (v c).r, fun {a b} _ _ x => by simpa using ((u a).i ≫= eq a b x =≫ (v b).r).symm, fun n m => le_trans ?_ (near n m)⟩
  generalize n • h = c
  have x : rank ((u c).i ≫ φ c) ≤ rank ((u c).i ≫ φ c ≫ (v c).r) :=
    le_of_eq_of_le (congrArg rank (by simpa using (u c).i ≫= eq c c 1)) (rank_comp_le_left _ (v c).i)
  have y : rank (φ c ≫ (v c).r) ≤ rank ((u c).i ≫ φ c ≫ (v c).r) :=
    le_of_eq_of_le (congrArg rank (by simpa using (eq c c 1 =≫ (v c).r).symm)) (rank_comp_le_right (u c).r _)
  simp only [isoError_eq]
  linarith [rank_sylvester (u c).i (φ c), rank_sylvester (φ c) (v c).r, rank_of_mono (u c).i, rank_of_epi (v c).r]

variable (M h) in
theorem exists_presents [NeZero r] (none : 𝒰 = ∅) (mem : r + 1 ∈ Icc 1 K ∧ (numbers r).b ∈ Icc 1 K) :
    ∃ (X N : Ops (Lift.Sym A) (Spaces R)) (π : X ⟶ N), Epi π.f ∧ Nonempty (Presents h 𝒰 K 0 (𝟙 X) π M M) := by
  subst none
  obtain ⟨O, f, g, inv⟩ : ∃ (O : _) (f : ∀ n : ℕ, O ⟶ M.obj (n • h)) (g : ∀ n : ℕ, M.obj (n • h) ⟶ O), ∀ n ∈ Icc 1 K, g n ≫ f n = 𝟙 _ :=
    let V (n : Icc 1 K) := M.obj (n.1 • h)
    ⟨⨁ V, fun n => if m : _ then biproduct.π V ⟨n, m⟩ else 0, fun n => if m : _ then biproduct.ι V ⟨n, m⟩ else 0,
      fun n m => by simp only [m, ↓reduceDIte]; exact biproduct.ι_π_self V ⟨n, m⟩⟩
  have last := inv _ mem.2
  refine ⟨⟨O, fun | .row => f (numbers r).b ≫ g _ | .sec x => f (r + 1) ≫ M.act _ _ x ≫ g (numbers r).b | .frac _ => 0⟩, ⟨0, 0⟩, ⟨0, by simp⟩, (isZero_zero _).epi _,
    ⟨{ T := O, T₀ := O, i := 0, β := 𝟙 O, f, v := f, mem, row := by simp [last], sec := by simp [last], frac := nofun, fracs := nofun
       secs := fun x => ⟨f (r + 1) ≫ M.act _ _ x ≫ g (numbers r).b, by simp [last]⟩
       acts := fun {m n} _ k x => ⟨f m ≫ M.act _ _ x ≫ g n, by simp [inv n k]⟩
       rel := by simp, zero := by simp, fills := by simp
       onto := fun n m => by simpa [inv n m] using rank_comp_le_right (g n) (f n)
       sound := fun n _ => by rw [Category.id_comp]; simp [beyond]
       complete := by simp [beyond] }⟩⟩

end

variable {P P' ι A A' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (Summit.convex P).Convex}
  {H' : (Summit.convex P').Convex} {𝒱 : Values} [AddCommGroup A] [Module 𝒱.R A] [AddCommGroup A'] [Module 𝒱.R A'] {M : Sheet A X H 𝒱} {M' : Sheet A' X H 𝒱} {κ : NNReal}

variable (M) in
theorem rank_matrix {x y : Mat_ (Row X H)} (f : x ⟶ y) : rank (biproduct.matrix fun i j => onPairs (M.row (x.X i).deg) (M.row (y.X j).deg) (M.u (f i j).1)) = M.rank f := by
  classical
  have up := sends_single fun i => M.row (x.X i).deg; have down := sends_proj fun j => M.row (y.X j).deg
  let α (x : Mat_ (Row X H)) := biproduct.desc fun i => onPairs (M.row (x.X i).deg) (M.rows x) (.single 𝒱.R (fun _ => A) i)
  let β (x : Mat_ (Row X H)) := biproduct.lift fun i => onPairs (M.rows x) (M.row (x.X i).deg) (.proj i)
  have full x : rank (α x ≫ β x) = len (spaceOf (M.rows x)) := by
    have up := sends_single fun i => M.row (x.X i).deg; have down := sends_proj fun j => M.row (x.X j).deg
    rw [show α x ≫ β x = 𝟙 _ from biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_, rank_id, len_biproduct]
    · simp only [len_pair]; exact (ENNReal.toReal_sum fun _ _ => Pair.finite _).symm.trans (congrArg _ ((length 𝒱).pi ..).symm)
    simp only [α, β, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id, (up i).comp_eq (down j)]
    obtain rfl | n := eq_or_ne i j
    · rw [biproduct.ι_π_self]; exact onPairs_id ((up i).comp (down i)) (by simp)
    rw [biproduct.ι_π_ne _ n]; exact onPairs_zero ((up i).comp (down j)) fun _ _ => by simp [n]
  have key : (biproduct.matrix fun i j => onPairs (M.row (x.X i).deg) (M.row (y.X j).deg) (M.u (f i j).1)) = α x ≫ onPairs (M.rows x) (M.rows y) (M.lin f) ≫ β y :=
    biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
      simp only [α, β, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_matrix, (M.sends_lin f).comp_eq (down j), (up i).comp_eq ((M.sends_lin f).comp (down j))]
      exact congrArg (onPairs _ _) (LinearMap.ext fun v => .symm ((M.lin_apply f (Pi.single i v) j).trans (by rw [Fintype.sum_eq_single i fun _ n => by simp [n], Pi.single_eq_same]; rfl)))
  rw [key, Sheet.rank, ← (M.sends_lin f).rank_eq]
  generalize onPairs (M.rows x) (M.rows y) (M.lin f) = g
  linarith [full x, full y, rank_comp_le_left (α x) (β x), rank_comp_le_right (α y) (β y), rank_sylvester (α x) (g ≫ β y), rank_sylvester g (β y),
    rank_comp_le_right (α x) (g ≫ β y), rank_comp_le_left g (β y)]

theorem len_of_ranks (same : ∀ ⦃x y⦄ (f : x ⟶ y), M'.rank f = κ * M.rank f) (a) : len (M'.mod.obj a) = κ * len (M.mod.obj a) := by
  have key {A} [AddCommGroup A] [Module 𝒱.R A] (M : Sheet A X H 𝒱) : M.rank (𝟙 (⟨Unit, fun _ => ⟨a⟩⟩ : Mat_ (Row X H))) = len (M.mod.obj a) := by
    refine (M.sends_lin _).rank_eq.symm.trans ((congrArg rank (M.functor.map_id _)).trans ?_)
    rw [rank_id, len_pair, len_pair]; exact congrArg _ (((length 𝒱).pi ..).trans (Fintype.sum_unique _))
  rw [← key, ← key, same]

theorem defect_eq_mul_of_rank_eq_mul (same : ∀ ⦃x y⦄ (f : x ⟶ y), M'.rank f = κ * M.rank f) (𝔸 : Axes (X.self.all.deg H) d) (c) :
    Robustness.Ranks.koszulHomologyLength₃ 𝔸 M'.mod.ground c = κ * Robustness.Ranks.koszulHomologyLength₃ 𝔸 M.mod.ground c := by
  have step (p q : ℤ) (e : q - p = 1) : rank (Wide.stepOf (Wide.coords 𝔸) (fun p => M'.row (c + p • 𝔸.h)) (fun _ _ => M'.u) p q) =
      κ * rank (Wide.stepOf (Wide.coords 𝔸) (fun p => M.row (c + p • 𝔸.h)) (fun _ _ => M.u) p q) := by
    let x (p : ℤ) : Mat_ (Row X H) := ⟨Robustness.Hodge.Idx d p, fun _ => ⟨c + p • 𝔸.h⟩⟩
    let f : x p ⟶ x q := fun T U => ⟨_, Wide.coef_of _ (Wide.coords_mem (𝔸 := 𝔸) (a := c + p • 𝔸.h) (b := c + q • 𝔸.h)
      (by rw [add_sub_add_left_eq_sub, ← sub_smul, e, one_smul])) U.1 T.1⟩
    exact (rank_matrix M' f).trans ((same f).trans (congrArg _ (rank_matrix M f).symm))
  simp only [Wide.flaw_ground_eq_defect, Wide.defect, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [step _ _ (by ring), step _ _ (by ring), show len (spaceOf (M'.row _)) = κ * len (spaceOf (M.row _)) from len_of_ranks same _]; ring

variable [Nonempty P] [Fintype ι] [DecidableEq ι] {f : Product ι X X'} (k : f.lines.Fits H H') (T : ℕ+) {h : Deg H'} {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))} {L : ℕ}

theorem partial_free {e} (φ : A →ₗ[𝒱.R] A') (sends : ∀ a, Sends (M.row a) (M'.row a) φ) (comm : ∀ s, φ ∘ₗ M.u s = M'.u s ∘ₗ φ)
    (near : ∀ j ∈ Icc 1 L, isoError (onPairs (M.row (k.mid (j • h))) (M'.row (k.mid (j • h))) φ) ≤ e) : Nonempty (Partial h 𝒰 L e (M.mod.free k T) (M'.mod.free k T)) := by
  have eq (M : SecMod 𝒱.R X H) a b s : (M.corner k T).proj a ≫ (M.free k T).act a b s ≫ (M.corner k T).incl.app b = M.act _ _ (Subquotient₃.step f T a b s) := by
    have mem := (DirectSum.decompose (X'.self.all.deg H') s (b - a)).2
    rw [← GrMod.act_decompose, GrMod.Hom.comm, ← Category.assoc, Corner.proj_incl, Subquotient₃.step, M.mul (cellOf_mem f T _ _) (low_mem k mem), ← M.lowered_act k mem]; rfl
  refine partial_of_retracts (fun c => ⟨(M.mod.corner k T).incl.app c, (M.mod.corner k T).proj c, Corner.incl_proj ..⟩)
    (fun c => ⟨(M'.mod.corner k T).incl.app c, (M'.mod.corner k T).proj c, Corner.incl_proj ..⟩) (fun c => onPairs (M.row (k.mid c)) (M'.row (k.mid c)) φ) (fun a b s => ?_) near
  have m := step_mem (k := k) (T := T) a b s
  exact (eq M.mod a b s =≫ _).trans (((M.sends m).comp_eq (sends _)).trans ((congrArg _ (comm _)).trans (((sends _).comp_eq (M'.sends m)).symm.trans (_ ≫= (eq M'.mod a b s).symm))))

theorem eventually_both (same : ∀ ⦃x y⦄ (f : x ⟶ y), M'.rank f = κ * M.rank f) {U U' : Values} (J' : Spaces 𝒱.R ⥤ Spaces U'.R) [J'.Additive] (J : Spaces 𝒱.R ⥤ Spaces U.R)
    [J.Additive] (keeps' : ∀ {U V} (f : U ⟶ V), rank (J'.map f) = rank f) (keeps : ∀ {U V} (f : U ⟶ V), rank (J.map f) = rank f) (fin : 𝒰.Finite) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, Nonempty (Partial h 𝒰 L 0 (((M'.mod.free k T).map J').map (W.J U' 1)) (((M.mod.free k T).map J).map (W.J U κ))) := by
  have := @Fintype.ofFinite _ (finite_used (h := h) (K := L) fin)
  obtain ⟨x, m, all⟩ := Sheet.exists_retracts (𝒱 := 𝒱) k T (Subtype.val (p := IsUsed h 𝒰 L))
  obtain ⟨⟨u, a⟩, v, b⟩ := And.intro (all M') (all M)
  filter_upwards [eventually_twin (s := 1) (s' := κ) (M'.functor ⋙ J') (M.functor ⋙ J) inferInstance inferInstance x fun g => by
    rw [Functor.comp_map, Functor.comp_map, keeps, keeps', NNReal.coe_one, one_mul]
    exact (M'.sends_lin g).rank_eq.trans ((same g).trans (congrArg _ (M.sends_lin g).rank_eq.symm))] with W ⟨i, conj⟩
  refine Partial.of_conj (fun c => ((u c).map J').map (W.J U' 1)) (fun c => ((v c).map J).map (W.J U κ)) i fun p q s => ?_
  simpa only [Functor.map_comp] using! ((W.J U' 1).congr_map (J'.congr_map (a p q s)) =≫ _).trans ((conj _).trans (_ ≫= (W.J U κ).congr_map (J.congr_map (b p q s).symm)))

section

variable {V K Φ N : Type} [NeZero d'] [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ] {Λ : Degrees K Φ} {deg : V → Deg H} [AddCommGroup N] [Module 𝒱.R N] {n : ℕ}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {ρ : Ray n deg (k.mid h) F} {φ : Φ →+* Module.End 𝒱.R N} {W : Pair N 𝒱}
  {ξ : Lift.Frac (X'.self.all.rich H') → Submonoid.center Φ} {e : NNReal} {I I' : Submodule 𝒱.R N} {j : ℕ}

variable {k}
variable (c : Codes ρ φ W 𝒰 ξ L e I I' M) (c' : Codes ρ φ W 𝒰 ξ L e I I' M') (w : IsWord F φ W) (le : L ≤ n)

def matched : Submodule 𝒱.R (N × N) := c.U.prod c'.U ⊓ (I ⊔ W.lo).comap (c.den ∘ₗ .fst .. - c'.den ∘ₗ .snd ..)

def graph (j : ℕ) : Submodule 𝒱.R (A × A') := (matched c c').map ((c.coord j).prodMap (c'.coord j))

theorem swap_graph {v} : v ∈ graph c c' j → v.swap ∈ graph c' c j
  | ⟨x, m, e⟩ => ⟨x.swap, ⟨m.1.symm, sub_mem_comm_iff.1 (show c.den x.1 - c'.den x.2 ∈ I ⊔ W.lo from m.2)⟩, congrArg Prod.swap e⟩

include w le

theorem matched_keeps {i s x} (a : i ∈ Icc 1 L) (b : j ∈ Icc 1 L) (m : s ∈ sectionsOfDegree X H (k.mid (j • h) - k.mid (i • h))) (o : x ∈ matched c c') :
    letI g := φ (F.act (ρ.row i) (ρ.row j) s); (g x.1, g x.2) ∈ matched c c' := by
  have on {j} (m : j ∈ Icc 1 L) : Ray.IsAt n (k.mid h) j (k.mid (j • h)) := Ray.isAt ((mem_Icc.1 m).2.trans le)
  obtain ⟨⟨u, y, p, -⟩, v, -, q, -⟩ := And.intro (c.acts a b m) (c'.acts a b m)
  have z := w.keeps (F.mem (ρ.act_mem (on a) (on b) m))
  generalize φ (F.act (ρ.row i) (ρ.row j) s) = g at *
  have keeps : I ⊔ W.lo ≤ (I ⊔ W.lo).comap g := sup_le (y.trans (Submodule.comap_mono le_sup_left)) (z.lo.trans (Submodule.comap_mono le_sup_right))
  refine ⟨⟨u o.1.1, v o.1.2⟩, show (c.den * g) x.1 - (c'.den * g) x.2 ∈ I ⊔ W.lo from ?_⟩
  rw [p.eq, q.eq]; simpa using keeps o.2

theorem graph_le (m : j ∈ Icc 1 L) : letI p := M.row (k.mid (j • h))
    length 𝒱 (graph c c' j ⊓ p.lo.comap (.fst ..)) (p.lo.prod (M'.row (k.mid (j • h))).lo) + length 𝒱 p.hi ((graph c c' j).map (.fst ..) ⊔ p.lo) ≤ ↑(4 * e) := by
  have one : (1 : X.self.Fn) ∈ sectionsOfDegree X H (k.mid (j • h) - k.mid (j • h)) := (sub_self (k.mid _)).symm ▸ ρ.one
  have keeps {x} := matched_keeps (x := x) c c' w le m m one
  have p := (c.acts m m one).2.2.1; have q := (c'.acts m m one).2.2.1; have complete := c.complete j m; have sound := c'.sound j m
  generalize φ (F.act (ρ.row j) (ρ.row j) 1) = g at *
  refine le_trans (add_le_add (b := (e + e : ENNReal)) (d := (e + e : ENNReal)) ?_ ?_) (le_of_eq (by push_cast; ring))
  · rw [graph, Submodule.map_inf_eq_map_inf_comap, (length 𝒱).map_left]
    set Y := matched c c' ⊓ _
    refine ((length 𝒱).triangle _ (Y ⊓ ((I ⊔ W.lo).comap (g * c.den)).comap (.fst ..)) _).trans (add_le_add ((length_on fun _ => And.intro).trans (le_trans ?_ complete)) ?_)
    · rw [← (length 𝒱).map_left]; exact (length 𝒱).mono_left (Submodule.map_le_iff_le_comap.2 fun x o => ⟨o.1.1.1, o.2⟩)
    refine (length_on (Y := ((M'.row (k.mid (j • h))).lo.comap (c'.coord j)).comap (.snd ..)) fun x o z => by exact ⟨o.1.2, z⟩).trans (le_trans ?_ sound)
    rw [← (length 𝒱).map_left]
    refine (length 𝒱).mono_left (Submodule.map_le_iff_le_comap.2 fun x o => ⟨o.1.1.1.2, ?_⟩)
    have : (c.den * g) x.1 - (c'.den * g) x.2 ∈ I ⊔ W.lo := (keeps o.1.1).2
    rw [p.eq, q.eq] at this; exact (Submodule.sub_mem_iff_right (I ⊔ W.lo) o.2).1 this
  refine ((length 𝒱).triangle ..).trans (add_le_add (c.onto j m) (((length 𝒱).sup_le_add ..).trans ?_))
  rw [(length 𝒱).eq_zero (X := (M.row _).lo) le_sup_right, add_zero]
  refine le_trans ?_ (((length 𝒱).mono_left (le_sup_right.trans c.le.1)).trans c'.fills)
  rw [(length 𝒱).map_left, (length 𝒱).map_left]
  refine length_on fun x o z => ?_
  obtain ⟨_, ⟨y, u, rfl⟩, t, v, sum⟩ := Submodule.mem_sup.1 z
  exact Submodule.mem_sup_left ⟨_, ⟨(x, y), ⟨⟨o, u⟩, show c.den x - c'.den y ∈ I ⊔ W.lo by rwa [← sum, add_sub_cancel_left]⟩, rfl⟩, rfl⟩

include c c' in
theorem exists_span : ∃ Z, Nonempty (Partial h 𝒰 L (4 * e) Z (M.mod.free k T)) ∧ Nonempty (Partial h 𝒰 L (4 * e) Z (M'.mod.free k T)) := by
  let u s := (M.u s).prodMap (M'.u s)
  have action : Diagonal.PartialClassEmbedding.IsAction (Diagonal.secs X) u := by
    constructor <;> intros <;> simp only [u]
    all_goals first | rw [M.action.one, M'.action.one] | rw [M.action.add ‹_› ‹_›, M'.action.add ‹_› ‹_›] | rw [M.action.mul ‹_› ‹_›, M'.action.mul ‹_› ‹_›]
    all_goals rfl
  let both a := prodPair (M.row a) (M'.row a)
  obtain ⟨hi, iff⟩ : ∃ hi : Deg H → Submodule 𝒱.R (A × A'), ∀ {a v}, v ∈ hi a ↔ v ∈ (both a).hi ∧ ∀ j ∈ Icc 1 L, ∀ s ∈ sectionsOfDegree X H (k.mid (j • h) - a), u s v ∈ graph c c' j :=
    ⟨fun a => (both a).hi ⊓ ⨅ j ∈ Icc 1 L, ⨅ s ∈ sectionsOfDegree X H (k.mid (j • h) - a), (graph c c' j).comap (u s), by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, implies_true]⟩
  have ray j (m : j ∈ Icc 1 L) : hi (k.mid (j • h)) = graph c c' j := Submodule.ext fun v => iff.trans
    ⟨fun o => by simpa only [action.one] using! o.2 j m 1 ((sub_self (k.mid _)).symm ▸ ρ.one), fun ⟨x, o, e⟩ => e ▸
      ⟨⟨c.inside j m o.1.1, c'.inside j m o.1.2⟩, fun i b s z => ⟨_, matched_keeps c c' w le m b z o, Prod.ext ((c.acts m b z).2.2.2 _) ((c'.acts m b z).2.2.2 _)⟩⟩⟩
  let Z : Sheet (A × A') X H 𝒱 := ⟨u, action, fun a => ⟨hi a, (both a).lo, ne_top_of_le_ne_top (both a).finite ((length 𝒱).mono_left fun _ m => (iff.1 m).1)⟩,
    fun {a b s} m => ⟨fun v o => iff.2 ⟨⟨(M.sends m).hi (iff.1 o).1.1, (M'.sends m).hi (iff.1 o).1.2⟩, fun j i t z => by
      simpa only [action.mul z m] using! (iff.1 o).2 j i (t * s) (by simpa [sectionsOfDegree] using Diagonal.mul_mem_sections₂ z m)⟩, fun v o => ⟨(M.sends m).lo o.1, (M'.sends m).lo o.2⟩⟩⟩
  have left a : Sends (Z.row a) (M.row a) (.fst ..) := ⟨fun _ m => (iff.1 m).1.1, fun _ => And.left⟩
  have right a : Sends (Z.row a) (M'.row a) (.snd ..) := ⟨fun _ m => (iff.1 m).1.2, fun _ => And.right⟩
  refine ⟨_, partial_free k T _ left (fun _ => rfl) fun j m => Wide.Close.error (e := 4 * e) ⟨left _, ?_⟩,
    partial_free k T _ right (fun _ => rfl) fun j m => Wide.Close.error (e := 4 * e) ⟨right _, ?_⟩⟩ <;> simp only [Z, ray j m]
  · exact graph_le c c' w le m
  refine le_trans (add_le_add ?_ ((length 𝒱).anti_right (sup_le_sup_right ?_ _))) (graph_le c' c w le m)
  · refine le_trans ?_ ((length 𝒱).mono_left ((Submodule.map_le_iff_le_comap (f := (LinearEquiv.prodComm 𝒱.R A A').toLinearMap)
      (p := graph c c' j ⊓ (M'.row (k.mid (j • h))).lo.comap (.snd ..))).2 fun _ o => ⟨swap_graph c c' o.1, o.2⟩))
    rw [(length 𝒱).map_left]; exact (length 𝒱).anti_right fun _ => And.symm
  exact fun _ ⟨_, o, e⟩ => ⟨_, swap_graph c' c o, e⟩

end

def HasAgreeingTests (d' L : ℕ) [NeZero d'] (C : ℝ) : Prop := ∀ {P P' ι V K Φ N A A' A'' : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] [OpField K]
  [OpField Φ] [Grand.Variety.Consts K Φ] {𝒱 𝒲 𝒲' : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] [AddCommGroup A'] [Module 𝒱.R A']
  [AddCommGroup A''] [Module 𝒱.R A''] {d n} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (p : Lift.Worlds.Part (X'.self.all.rich H')) {ρ : Ray n deg (k.mid p.D.h) F} {φ} {W : Words.Pair N 𝒱} {T ξ e η E Q I I'}
  {S : Sheet A'' X H 𝒱} {M : Sheet A X H 𝒱} {M' : Sheet A' X H 𝒱} {κ : NNReal} (J : Spaces 𝒱.R ⥤ Spaces 𝒲.R) [J.Additive] (J' : Spaces 𝒱.R ⥤ Spaces 𝒲'.R) [J'.Additive],
  IsWord F φ W → L ≤ n → p.D.charts = ∅ → Codes ρ φ W p.D.charts ξ L e I I' S → Codes ρ φ W p.D.charts ξ L e I I' M' → 0 < κ → κ * η ≤ e.1 →
  (∀ ⦃x y⦄ (s : x ⟶ y), M'.rank s = κ * M.rank s) → (∀ {U V} (s : U ⟶ V), rank (J.map s) = rank s) → (∀ {U V} (s : U ⟶ V), rank (J'.map s) = rank s) →
  Rounded p.D (L + 1) e ((S.mod.free k T).map J) E → Rounded p.D (L + 1) η ((M.mod.free k T).map J') Q → |p.expectedLength E - κ * p.expectedLength Q| ≤ C * e

set_option maxHeartbeats 800000 in
theorem exists_hasAgreeingActions (d' : ℕ) [NeZero d'] : ∃ L > (numbers d').N + d', ∃ C ≥ 0, HasAgreeingTests d' L C := by
  obtain ⟨L, far, C, C0, main⟩ := exists_exact d'
  refine ⟨L, far, 8 * C, by positivity, ?_⟩
  intro P P' ι V K Φ N A A' A'' _ _ _ _ _ _ _ _ _ 𝒱 𝒲 𝒲' _ _ _ _ _ _ _ _ d n X X' f H H' k Λ deg F p ρ φ W T ξ e η E Q I I' S M M' κ J _ J' _ w le none c c' pos small ranks keeps keeps' a b
  have mem : d' + 1 ∈ Icc 1 L ∧ (numbers d').b ∈ Icc 1 L := by have := (p.D.window 𝒱.R).order; clear * - this far; grind
  obtain ⟨Z, ⟨u⟩, ⟨v⟩⟩ := exists_span T c c' w le
  obtain ⟨O, O', π, epi, ⟨own⟩⟩ := exists_presents p.D.h (Z.map J) none mem
  have more : (e : ℝ) ≤ 0 + 4 * e := by linarith only [e.coe_nonneg]
  have x := main p (κ := 1) (own.push (carry u J keeps) (carry u J keeps)) (inferInstanceAs (Epi (𝟙 O.obj))) epi one_pos (by rwa [NNReal.coe_one, one_mul])
    (a.parts.1.some.mono more) a.parts.1.some (eventually_both k T (by simp) J J keeps keeps (by simp [none])) a.has a.has fun j m => ⟨(a.parts.2 j m).trans more, a.parts.2 j m⟩
  have y := main p (own.push (carry u J keeps) (carry v J keeps)) (inferInstanceAs (Epi (𝟙 O.obj))) epi pos (small.trans more)
    (a.parts.1.some.mono more) b.parts.1.some (eventually_both k T ranks J J' keeps keeps' (by simp [none])) a.has b.has fun j m => ⟨(a.parts.2 j m).trans more, b.parts.2 j m⟩
  rw [NNReal.coe_one, one_mul, abs_sub_comm] at x
  exact ((abs_sub_le ..).trans (add_le_add x y)).trans_eq (by ring)

end FormsAsCovers.Summit.Far.Double
