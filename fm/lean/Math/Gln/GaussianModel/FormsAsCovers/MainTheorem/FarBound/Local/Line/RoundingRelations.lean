import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.CommutingEndomorphisms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks FormsAsCovers.Language
open GenericFibreTheory.Rational (Spaces)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes

section
variable {G B S G' B' S' R : Type} [Ring R] [BigLength R] [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [AddCommGroup G'] [DecidableEq G']
  [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {E : 𝔸.Large R} {s t w : Form 𝒜}

theorem noZero_image (f : Grand.AxesMap 𝔸' 𝔸) {s} (h : 𝔸'.NoZero s) {t} (l : ∀ x ∈ s, f.ring x ∈ Ideal.span t) : 𝔸.NoZero t := fun j =>
  Summit.Model.pow_mem_trans f.central (𝔸.central j) (f.noZero j) fun i => (h i).imp fun _ m =>
    f.ring.map_pow .. ▸ (Ideal.span_le (I := Ideal.comap f.ring (Ideal.span t))).2 l m

theorem kills_congr (k : Kills w (𝟙 E)) (a : w.g = s.g) (b : t.g = s.g) (e : w.x + t.x = s.x) (y) (n : ℕ) (h : Kills (y * t ^ n) (𝟙 E)) : Kills (y * s ^ n) (𝟙 E) := by
  induction n generalizing y with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', ← mul_assoc] at h
    replace h := Grand.GradedComplexes.kills_mul.1 (mul_right_comm y .. ▸ ih _ h)
    have z := (Tests.Mods.kills_twist_obj.2 k).tgt (f := 𝟙 E ≫ E.times (y * s ^ n).cen (y * s ^ n).g)
    rw [pow_succ, ← mul_assoc, Grand.GradedComplexes.kills_mul]
    unfold Kills Large.times at *
    rw [a] at z; rw [b] at h
    rw [show s.cen = w.cen + t.cen from Subtype.ext e.symm, toTwist_add, NatTrans.app_add, Preadditive.comp_add, z, h, add_zero]

variable {f : Grand.AxesMap 𝔸' 𝔸} (c : KeepsCentre f) {Q : 𝔸.Mod R}
include c

theorem KeepsCentre.kills_pow {s u : Form 𝒜'} {n : ℕ} (k : Kills w (𝟙 Q.obj)) (a : w.g = f.deg s.g) (b : s.g = u.g) (z : t.g = 0) (e : w.x + f.ring u.x * t.x = f.ring s.x)
    (h : Kills (t ^ n) (𝟙 Q.obj)) : Kills (s ^ n) (𝟙 (direct f Q).obj) := c.kills <| by
  rw [c.form_pow, ← one_mul (_ ^ n)]
  exact kills_congr (s := c.form s) (t := c.form u * t) k a (show f.deg u.g + t.g = f.deg s.g by rw [z, b, add_zero]) e 1 n (h.of_dvd (.mul_left (pow_dvd_pow_of_dvd (dvd_mul_left ..) n) _))

theorem KeepsCentre.isIso_sec {u : Form 𝒜'} {s} (no : 𝔸'.NoZero s) (h : ∀ x ∈ s, ∃ w t, Kills w (𝟙 Q.obj) ∧ w.x + f.ring u.x * t = f.ring x) :
    IsIso (Shear.sec u.cen u.g (direct f Q)) := by
  suffices Tests.Mods.Avoids (c.form u) Q.obj from (ObjectProperty.isIso_hom_iff _).1 (c.avoids this)
  refine Tests.Mods.avoids_iff.2 (Large.isZero_of_nil (s := {z | ∃ y : Form 𝒜, y.x = z ∧ Large.Nil y (RamanujanBound.Descent.cone (Q.obj.times (c.form u).cen (c.form u).g))})
    (noZero_image f no fun x m => ?_) fun _ => id)
  obtain ⟨w, t, kill, e⟩ := h x m
  rw [← e, show f.ring u.x * t = _ from (c.form u).central t]
  exact add_mem (Ideal.subset_span ⟨w, rfl, Grand.GradedComplexes.nil_cone' ⟨1, by rw [pow_one, one_smul]; exact Grand.GradedComplexes.kills_id.1 kill⟩ _⟩)
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c.form u, rfl, Grand.GradedComplexes.nil_cone ..⟩))

end

section
variable {G B S B' S' R σ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔹 : Axes 𝒜' r} [Ring R] [BigLength R] [CommMonoid σ]
  (A : Rich 𝔸) {M : GrMod 𝒜 (Spaces R)}

structure IsFraction (s u : Form 𝒜) (e : M ⟶ M) : Prop where
  deg : s.g = u.g
  act (a b) : e.app a ≫ M.act a b u.x = M.act a b s.x

structure Inherits (k : G) (e : σ →* End M) (Q : 𝔸.Mod R) : Prop where
  kill {y : Form 𝒜} : Dom A k y.g → (∀ a b, M.act a b y.x = 0) → Kills y (𝟙 Q.obj)
  nil {s u m} {n : ℕ} : Dom A k u.g → IsFraction s u (e m) → e (m ^ n) = 0 → Kills (s ^ n) (𝟙 Q.obj)
  unit (c : Lift.Chart A) : Dom A k c.u.g → (∀ j, ∃ m, IsFraction (c.s j) c.u (e m)) → IsIso (Shear.sec c.u.cen c.u.g Q)

variable (M) in
def HasSpan (ℭ : Axes 𝒜 r) (K N : ℕ) (Q : 𝔸.Mod R) : Prop := ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), ∀ c ∈ A.nef, K • ℭ.h - c ∈ A.nef → IsIso (u.app c) ∧ ∀ η,
  (∀ n < N, koszulHomologyLength₃ ℭ M ((n + 1) • ℭ.h) ≤ η ∧ koszulHomologyLength₃ ℭ M (c + n • ℭ.h) ≤ η) → isoError (v.app c) + irreg Q c ≤ N * η

structure Adjoins (A' : Rich 𝔹) (e : σ →* End M) (φ : B →+* B') (N : GrMod 𝒜' (Spaces R)) (t : σ → Form 𝒜') : Prop where
  mem (g) : ∀ x ∈ 𝒜 g, φ x ∈ 𝒜' g
  central {g x} : x ∈ 𝒜 g → (∀ y, Commute x y) → ∀ y, Commute (φ x) y
  noZero : 𝔹.NoZero (.range fun i => φ (𝔸.x i))
  same : A'.nef = A.nef ∧ 𝔹.h = 𝔸.h
  deg (m : σ) : (t m).g = 0
  iso : ∃ i : ∀ a, N.obj a ≅ M.obj a, (∀ g, ∀ x ∈ 𝒜 g, ∀ a b, N.act a b (φ x) = (i a).hom ≫ M.act a b x ≫ (i b).inv) ∧
    ∀ m a, N.act a a (t m).x = (i a).hom ≫ GrMod.Hom.app (e m) a ≫ (i a).inv

theorem Adjoins.round [Algebra ℚ R] {A A' φ N t K L} {e : σ →* End M} (h : Adjoins (𝔸 := 𝔸) (𝔹 := 𝔹) A A' e φ N t) (moves : Rate.Moves 𝒜' .univ)
    (bare : ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → ∀ M, ∃ Q, IsBare l 𝔸 K L M Q) (ℭ) [same : Same 𝔸 ℭ] (am : IsAmple A ℭ.h) :
    ∃ Q, Inherits A ((L : ℝ)⁻¹ • ℭ.h) e Q ∧ HasSpan A M ℭ K L Q := by
  let f : Grand.AxesMap 𝔸 𝔹 := ⟨.id _, φ, h.mem, fun i => h.central (𝔸.mem i) (𝔸.central i), h.noZero⟩
  have c : KeepsCentre f := fun _ x m => Subring.mem_center_iff.2 fun y => (h.central m (fun y => (Subring.mem_center_iff.1 x.2 y).symm) y).symm
  have wide : IsAmple A' ℭ.h := by simpa only [IsAmple, h.same] using am
  let 𝔇 := wide.axesOf (φ <| ℭ.x ·) (fun i => h.mem _ _ (ℭ.mem i)) fun i => h.central (ℭ.mem i) (ℭ.central i)
  have : Same 𝔹 𝔇 := IsAmple.same (𝔸' := 𝔇) wide (noZero_image f same.left (Set.forall_mem_range.2 fun i => Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨⟨Q, q⟩, i, old, new⟩ := And.intro (bare ⟨⟨A', ⟨R⟩⟩, moves, ℭ.h, wide, ∅, ∅, ∅⟩ 𝔇 rfl N) h.iso
  have kill (y : Form 𝒜') (d : Dom A ((L : ℝ)⁻¹ • ℭ.h) y.g) (z : ∀ a b, N.act a b y.x = 0) : Kills y (𝟙 Q.obj) :=
    Grand.GradedComplexes.kills_id.2 (congrArg (·.hom) (q.kill y ⟨h.same.1.ge d.1, h.same.1.ge d.2⟩ fun _ _ => z ..))
  have act m a b x : N.act a b (x * (t m).x) = _ := (N.act_comp (b := a) (by rw [sub_self, ← h.deg m]; exact (t m).mem) ..).symm
  have rel {s u m} (k : IsFraction s u (e m)) (d : Dom A ((L : ℝ)⁻¹ • ℭ.h) u.g) : ∃ w : Form 𝒜', Kills w (𝟙 Q.obj) ∧ w.g = s.g ∧ w.x + φ u.x * (t m).x = φ s.x :=
    ⟨⟨s.g, φ s.x - φ u.x * (t m).x, sub_mem (h.mem _ _ s.mem) (by simpa [h.deg, k.deg] using SetLike.mul_mem_graded (h.mem _ _ u.mem) (t m).mem),
      fun y => ((c.form s).central y).sub_left ((c.form u * t m).central y)⟩, kill _ (d.congr rfl k.deg.symm) fun a b => by
        simp [act, new, old _ _ s.mem, old _ _ u.mem, ← k.act], rfl, sub_add_cancel ..⟩
  refine ⟨direct f Q, ⟨fun {y} d z => c.kills (kill _ d fun a b => (old _ _ y.mem a b).trans (by simp [z])), fun {s u m n} d k z => ?_, fun C d k =>
    c.isIso_sec C.noZero (Set.forall_mem_range.2 fun j => let ⟨w, a, _, b⟩ := rel (k j).choose_spec d; ⟨w, _, a, b⟩)⟩, ?_⟩
  · obtain ⟨w, dead, deg, eq⟩ := rel k d
    have pow (n : ℕ) a b : N.act a b ((t m).x ^ n) = (i a).hom ≫ GrMod.Hom.app (e (m ^ n)) a ≫ (i a).inv ≫ N.act a b 1 := by
      induction n with
      | zero => simp [End.one_def]
      | succ n k => simp [pow_succ, act, k, new, End.mul_def]
    exact c.kills_pow dead deg k.deg (h.deg m) eq (kill _ ((Dom.zero d.nef).congr rfl (show 0 = n • (t m).g by simp [h.deg]))
      fun a b => (pow n a b).trans (by rw [z]; exact (_ ≫= zero_comp).trans comp_zero))
  obtain ⟨⟨Z, u, v, near⟩, ⟨j⟩⟩ := And.intro q.near (coh_direct f 0 Q)
  let T := GrMod.restrictF (Spaces R) f.deg φ h.mem
  let ι : T.obj N ≅ M := Hom.isoMk' i fun a b x m => ((N.restrict_act _ _ h.mem m).trans (old _ _ m a b) =≫ _).trans (by simp)
  have flaws c : koszulHomologyLength₃ 𝔇 N c = koszulHomologyLength₃ ℭ M c := (flaw_eq_flaw_restrict (𝔹 := ℭ) _ h.mem rfl fun _ => rfl).trans (koszulHomologyLength_eq_of_iso ι)
  refine ⟨_, T.map u ≫ ι.hom, T.map v ≫ j.inv, fun c a b => (near c (h.same.1.ge a) (h.same.1.ge b)).imp (IsIso.comp_isIso' · (i c).isIso_hom)
    fun k η l => le_trans ?_ (k η fun n k => (l n k).imp (flaws _).trans_le (flaws _).trans_le)⟩
  have : IsIso (j.inv.app c) := ((GrMod.eval _ _ c).mapIso j).isIso_inv
  refine add_le_add ((isoError_comp_le _ (j.inv.app c)).trans_eq ?_) (by rw [irreg, row_direct, len_direct]; rfl)
  rw [isoError_of_isIso (j.inv.app c), add_zero]; rfl

end

theorem commute_of_proper {P A A' : Type} [Ring A] [Ring A'] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {F' : Tests.Filtration S d A'} {H : S.Convex}
    {f : F.Map F' H H} (p : f.IsProper) {g x} (m : x ∈ F.deg H g) (c : F.value x ∈ Subring.center A) (y) : Commute (f.alg x) y :=
  of_value m ▸ p.commute (g := g) (x := ⟨F.value x, c⟩) (value_mem m) y

abbrev HasCentre {P A : Type} [Ring A] {S : Tests.Space P} {d : ℕ} (F : Tests.Filtration S d A) [F.IsWhole] (H : S.Convex) : Prop :=
  ∀ ⦃x : F.Alg H⦄, (∀ y, Commute x y) → F.value x ∈ Subring.center A

theorem adjoins_of {P A A' R σ : Type} [Ring A] [Ring A'] [CommMonoid σ] [Ring R] [BigLength R] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole]
    {F' : Tests.Filtration S d A'} {H : S.Convex} {M : GrMod (F.deg H) (Spaces R)} (cen : HasCentre F H) (e : σ →* End M) {ρ mem} (p : Map.IsProper (⟨.id _, ρ, mem⟩ : F.Map F' H H))
    (N : GrMod (F'.deg H) (Spaces R)) (t : σ → Subring.center A') (i : ∀ a, N.obj a ≅ M.obj a)
    (old : ∀ g, ∀ x ∈ F.deg H g, ∀ a b, N.act a b (Map.alg ⟨.id _, ρ, mem⟩ x) = (i a).hom ≫ M.act a b x ≫ (i b).inv)
    (new : ∀ m a, N.act a a (F'.of 0 (t m)) = (i a).hom ≫ GrMod.Hom.app (e m) a ≫ (i a).inv) : ∃ φ N t, Adjoins (F.rich H) (F'.rich H) e φ N t := by
  refine ⟨p.axes.ring, N, fun m => ⟨0, F'.of 0 (t m), of_mem .., fun y => (Subring.mem_center_iff.1 (F'.cen 0 (t m)).2 y).symm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p.axes.mem
  · exact fun m c => commute_of_proper p m (cen c)
  · exact p.axes.noZero
  · exact ⟨rfl, rfl⟩
  · exact fun _ => rfl
  exact ⟨i, old, new⟩

theorem adjoins_polys {P A R σ : Type} [Ring A] [CommMonoid σ] [Ring R] [BigLength R] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex}
    {M : GrMod (F.deg H) (Spaces R)} (cen : HasCentre F H) (e : σ →* End M) : ∃ φ N t, Adjoins (F.rich H) ((polys σ F).rich H) e φ N t :=
  adjoins_of cen e isProper_toPolys (polyMod M e) (monomial · 1) (fun a => .refl (M.obj a))
    (fun _ _ m a b => (polyMod_act_toPolys M e m a b).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
    fun m a => (polyMod_act M e (g := 0) (F.one le_rfl) m a a).trans (by rw [of_one, M.act_one]; exact (Category.id_comp _).symm)

theorem exists_inherits (d K : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P R σ : Type} [Grand.Limit.Divisors P] [CommMonoid σ] [Ring R] [Algebra ℚ R] [BigLength R]
    {X : Summit.Model P d} {Y : X.Over} {H} (𝔸) [Same (Y.all.axes H) 𝔸] {M : GrMod (Y.all.deg H) (Spaces R)} (e : σ →* End M), IsAmple (Y.all.rich H) 𝔸.h →
    ∃ Q, Inherits (Y.all.rich H) ((N : ℝ)⁻¹ • 𝔸.h) e Q ∧ HasSpan (Y.all.rich H) M 𝔸 K N Q := by
  refine (exists_bare d K).mono fun N bare => ?_
  intro P R σ _ _ _ _ _ X Y H 𝔸 _ M e am
  obtain ⟨_, _, _, h⟩ := adjoins_polys (fun _ => Frame.value_central) e
  exact h.round (polyMoves σ Y H) bare 𝔸 am

end FormsAsCovers.Summit.Far.Line
