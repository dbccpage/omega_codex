import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WordRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {M : GrMod 𝒜 (Spaces R)} (E : Corner M) {a b : G}

theorem act_part (M : GrMod 𝒜 (Spaces R)) (a b x) : M.act a b (DirectSum.decompose 𝒜 x (b - a)) = M.act a b x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ u v => simp [u, v]
  | @homogeneous g x =>
    obtain rfl | n := eq_or_ne g (b - a)
    · simp
    rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 n, M.act_of_ne x.2 (mt eq_sub_of_add_eq n), map_zero]

theorem Corner.kerLen_le (x) : kerLen E.mod a b x ≤ kerLen M a b x := by
  have := rank_sylvester (E.incl.app a) (M.act a b x)
  rw [← E.incl.comm, rank_comp_mono, rank_of_mono] at this
  unfold kerLen; linarith

theorem Corner.isFraction {s u : Form 𝒜} {f : E.mod ⟶ E.mod} {e : ∀ a, M.obj a ⟶ M.obj a} (deg : s.g = u.g) (k : ∀ a, f.app a ≫ E.incl.app a = E.incl.app a ≫ e a)
    (h : ∀ a b, b - a = u.g → e a ≫ M.act a b u.x = M.act a b s.x) : IsFraction s u f := ⟨deg, fun a b => by
  obtain rfl | n := eq_or_ne (u.g + a) b
  · rw [← cancel_mono (E.incl.app _), Category.assoc, E.incl.comm, reassoc_of% k, h _ _ (by simp), E.incl.comm]
  rw [GrMod.act_of_ne _ u.mem n, GrMod.act_of_ne _ s.mem (deg ▸ n), comp_zero]⟩

variable [Module ℝ G] [NeZero r] {A : Language.Rich 𝔸} {𝒰 : Set (Lift.Chart A)} {X : Spaces R} {ω : Lift.Sym A → (X ⟶ X)}

theorem Corner.carries {h : G} {e} (pos : 0 ≤ e) (p : X ⟶ M.obj ((r + 1) • h)) (q : X ⟶ M.obj ((numbers r).b • h)) {i j} (u : i ≫ p = 𝟙 _) (v : j ≫ q = 𝟙 _)
    (row : ω .row = q ≫ E.e _ ≫ j) (sec : ∀ x, ω (.sec x) = p ≫ (E.e _ ≫ M.act _ _ (DirectSum.decompose 𝒜 x ((numbers r).b • h - (r + 1) • h))) ≫ j)
    (frac : ∀ f : Frac A, f.1 ∈ 𝒰 → ∃ (t : E.mod ⟶ E.mod) (t' : _), IsFraction (f.1.s f.2) f.1.u t ∧ t.app _ ≫ E.incl.app _ = E.incl.app _ ≫ t' ∧ E.e _ ≫ t' = t' ≫ E.e _ ∧
      ω (.frac f) ≫ p = p ≫ t') : Nonempty (Carries E.mod h e 𝒰 ω) := by
  have := epi_of_epi_fac u; have := epi_of_epi_fac v
  refine ⟨p ≫ E.proj _, q ≫ E.proj _, ?_, fun x => ?_, fun f m => ?_, by simpa [rank_of_epi], by simpa [rank_of_epi], ?_⟩
  · simp only [row, Category.assoc, reassoc_of% v]
    rw [← E.proj_incl, Category.assoc, E.incl_proj, Category.comp_id]
  · rw [← cancel_mono (E.incl.app _), sec]
    simp only [Category.assoc, reassoc_of% v, proj_incl, E.incl.comm, proj_incl_assoc]
    rw [E.keeps (Subtype.prop _), act_part]
  · obtain ⟨t, t', k, a, b, c⟩ := frac f m
    have : t' ≫ E.proj _ = E.proj _ ≫ t.app _ := (cancel_mono (E.incl.app _)).1 (by simp [a, b])
    simp only [Category.assoc, reassoc_of% c, reassoc_of% this, k.act]
  grw [row, ← proj_incl_assoc, ← Category.assoc, rank_comp_le_left (q ≫ _), ← pos, add_zero]

end

variable {P P' ι V K Φ N : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {h : Deg H'} {T : ℕ+} {δ m η e : ℝ}

local notation "𝐀" => X'.self.all.rich H'

variable (n k h T δ) in
structure IsLong : Prop where
  ample : IsAmple 𝐀 h
  nonneg : 0 ≤ h.1
  mem : δ ∈ Set.Icc (0 : ℝ) (T : ℕ)
  product : ∃ K : ℕ, 0 ≤ (h - (k.up (k.mid h) + (8 * K : ℝ) • k.ends)).1 ∧ ∀ i, 16 * K ≤ f.lines.breadth i h ∧ f.lines.breadth i h ≤ 16 * K + δ
  period (i : ι) : n * f.lines.breadth i h ≤ (T : ℕ)

theorem IsLong.within (l : IsLong n k h T δ) {j : ℕ} (le : j ≤ n) : f.lines.Within T (j • h) := fun i => by
  have : 0 ≤ f.lines.breadth i h := f.lines.width i l.ample.nef
  rw [map_nsmul, nsmul_eq_mul]; exact ⟨by positivity, by grw [le, l.period]⟩

theorem SecMod.len_free {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (M : SecMod R X H) {a} (w : f.lines.Within T a) :
    len ((M.free k T).obj a) = f.lines.share T a * len (M.obj (k.mid a)) := by
  obtain ⟨U, r⟩ := exists_retraction X
  obtain ⟨L⟩ : Nonempty (Power R U) := inferInstance
  exact (L.len_obj _).symm.trans ((len_congr ((GrMod.eval _ _ a).mapIso (M.free_sharp k T r L).some)).trans ((Shift.len_free _ k w).trans (congrArg _ (L.len_obj _))))

theorem two_le_breadth {θ : ℝ} (dom : Dom 𝐀 h (θ • k.ends)) (i) : 2 * θ ≤ f.lines.breadth i h := by
  have : 0 ≤ f.lines.breadth i (h - θ • k.ends) := f.lines.width i dom.2
  rwa [map_sub, map_smul, k.breadth_ends, sub_nonneg, smul_eq_mul, mul_comm] at this

theorem IsLong.len_le {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (l : IsLong n k h T δ) (M : SecMod R X H) {θ x : ℝ} {j : ℕ} (θ0 : 0 ≤ θ) (dom : Dom 𝐀 h (θ • k.ends))
    (lt : j < n) (x0 : 0 ≤ x) (η0 : 0 ≤ η) (le : len (M.obj (k.mid (j • h))) ≤ x + η) :
    len ((M.free k T).obj (j • h + θ • k.ends)) ≤ len ((M.free k T).obj (j • h)) + (η + 2 * Fintype.card ι * (θ / (T : ℕ) * x)) := by
  have u := l.within lt.le
  have more i : f.lines.breadth i (j • h + θ • k.ends) = f.lines.breadth i (j • h) + θ * 2 := by rw [map_add, LinearMap.map_smul, k.breadth_ends, smul_eq_mul]
  have v : f.lines.Within T (j • h + θ • k.ends) := fun i => by
    have := (l.within lt i).2
    rw [succ_nsmul, map_add] at this
    rw [more]; constructor <;> linarith only [this, (u i).1, θ0, two_le_breadth dom i]
  have unit {a : Deg H'} (w : f.lines.Within T a) i : f.lines.breadth i a / (T : ℕ) ∈ Set.Icc 0 1 := ⟨div_nonneg (w i).1 (by simp), div_le_one_of_le₀ (w i).2 (by simp)⟩
  have near : |f.lines.share T (j • h + θ • k.ends) - f.lines.share T (j • h)| ≤ _ := abs_prod_sub univ (unit v) (unit u)
  simp only [more, add_div, add_sub_cancel_left, sum_const, card_univ, nsmul_eq_mul (Fintype.card ι), abs_of_nonneg (show 0 ≤ θ * 2 / (T : ℕ) by positivity)] at near
  have one := abs_sub_le_of_le_of_le v.share.1 v.share.2 u.share.1 u.share.2
  rw [M.len_free u, M.len_free v, show k.mid (j • h + θ • k.ends) = k.mid (j • h) by rw [map_add, LinearMap.map_smul, k.mid_ends, smul_zero, add_zero]]
  linear_combination mul_le_mul (le_abs_self (f.lines.share T (j • h + θ • k.ends) - f.lines.share T (j • h))) le (len_nonneg _) (abs_nonneg _) + x * near + η * one

namespace Ray
variable {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n deg (k.mid h) F) {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱}
  {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))} {ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ}

variable (T ξ) in
def arrow : Lift.Sym 𝐀 → Φ
  | .row => F.act (ρ.row (numbers d').b) (ρ.row (numbers d').b) (cellOf X T (f.lines.slope ↑((numbers d').b • h)))
  | .sec x => F.act (ρ.row (d' + 1 : ℕ)) (ρ.row (numbers d').b)
    (f.low H' (DirectSum.decompose (X'.self.all.deg H') x ((numbers d').b • h - (d' + 1) • h)) * cellOf X T (f.lines.slope ↑((d' + 1) • h)))
  | .frac q => ξ q

variable (f F φ W 𝒰 ξ) in
structure Acts : Prop where
  sends {q : Frac 𝐀} : q.1 ∈ 𝒰 → Sends W W (φ (ξ q))
  ratio {q : Frac 𝐀} : q.1 ∈ 𝒰 → ∀ v w t t', F.act v w (t * f.low H' (q.1.s q.2).x * t') = ξ q * F.act v w (t * f.low H' q.1.u.x * t')

variable (T φ W 𝒰 ξ m e) in
structure Rounds (L : ℕ) (Q : (X'.self.all.axes H').Mod 𝒱.R) : Prop where
  inv : Lift.Inv 𝒰 Q
  kill (w : IsWord F φ W) {y : Form (X'.self.all.deg H')} : Dom 𝐀 ((n : ℝ)⁻¹ • h) y.g → (∀ a b, ((ρ.mod w).free k T).act a b y.x = 0) → Grand.GradedComplexes.Kills y (𝟙 Q.obj)
  nil {q : Frac 𝐀} {j : ℕ} : q.1 ∈ 𝒰 → W.hi ≤ W.lo.comap (φ (ξ q ^ j)) → Grand.GradedComplexes.Kills (q.1.s q.2 ^ j) (𝟙 Q.obj)
  reg : ∀ j ∈ Ico 1 L, irreg Q (j • h) + kerLen (coh 0 Q) (j • h) (j • h + h) (X'.self.all.of h 1) ≤ e
  len : ∀ j ∈ Icc 1 L, |len ((coh 0 Q).obj (j • h)) - f.lines.share T (j • h) * (‖F.act (ρ.row j) (ρ.row j) 1‖ * m)| ≤ e
  carries : Nonempty (Carries (coh 0 Q) h e 𝒰 fun s => onPairs W W (φ (ρ.arrow T ξ s)))
  grow {θ : ℝ} : 0 ≤ θ → Dom 𝐀 h (θ • k.ends) → ∀ j ∈ Ico 1 L, RamanujanBound.len ((coh 0 Q).obj (j • h + θ • k.ends)) ≤ RamanujanBound.len ((coh 0 Q).obj (j • h)) +
    (e + 2 * Fintype.card ι * (θ / (T : ℕ) * m))
  span (w : IsWord F φ W) : ∃ (Z : _) (u : Z ⟶ (ρ.mod w).free k T) (v : Z ⟶ coh 0 Q), (∀ c ∈ (𝐀).nef, L • h - c ∈ (𝐀).nef → IsIso (u.app c)) ∧
    ∀ j ∈ Icc 1 L, isoError (v.app (j • h)) + irreg Q (j • h) ≤ e

theorem isAt {j : ℕ} (l : j ≤ n) : IsAt n (k.mid h) j (k.mid (j • h)) := ⟨by simpa, by rw [natCast_zsmul, map_nsmul]⟩

set_option maxHeartbeats 800000 in
theorem exists_ends (w : IsWord F φ W) (acts : Acts f F φ W 𝒰 ξ) (far : d' + 1 ≤ n ∧ (numbers d').b ≤ n) : ∃ E : IsWord.scalars φ W →* End ((ρ.mod w).free k T),
    (∀ x, W.hi ≤ W.lo.comap (φ x.1) → E x = 0) ∧ (∀ q (m : q.1 ∈ 𝒰), IsFraction (q.1.s q.2) q.1.u (E ⟨ξ q, acts.sends m⟩)) ∧
    ∀ e ≥ 0, Nonempty (Carries ((ρ.mod w).free k T) h e 𝒰 fun s => onPairs W W (φ (ρ.arrow T ξ s))) := by
  have cell (a : Deg H') := cellOf_mem f T (f.lines.slope a) (k.mid a)
  obtain ⟨E, eq⟩ := ((ρ.mod w).corner k T).ends (w.ends ρ.toLate <| k.mid ·) (fun x a b _ m => by rw [SecMod.lowered_act _ _ m]; exact w.ends_comm _ (low_mem k m) x)
    fun x a => w.ends_comm _ (cell a) x
  have frac q (m : q.1 ∈ 𝒰) : IsFraction (q.1.s q.2) q.1.u (E ⟨ξ q, acts.sends m⟩) := Corner.isFraction _ (q.1.deg _) (eq _) fun a b e => by
    have u : q.1.u.x ∈ X'.self.all.deg H' (b - a) := e ▸ Form.mem _
    have s : (q.1.s q.2).x ∈ X'.self.all.deg H' (b - a) := e ▸ q.1.deg q.2 ▸ Form.mem _
    rw [SecMod.lowered_act _ _ u, SecMod.lowered_act _ _ s]; exact w.ends_act _ (low_mem k s) (low_mem k u) (acts.ratio m)
  refine ⟨E, fun x z => GrMod.hom_ext fun a => zero_of_comp_mono _ ((eq x a).trans ((_ ≫= w.ends_zero _ z _).trans comp_zero)), frac, fun e pos => ?_⟩
  obtain ⟨⟨i, u, -⟩, j, v, back⟩ := And.intro (ρ.exists_section w (isAt far.1)) (ρ.exists_section w (isAt far.2))
  refine Corner.carries _ pos _ _ u v (back (isAt far.2) (cell _)) (fun x => ?_) fun q m =>
    ⟨_, _, frac q m, eq .., w.ends_comm _ (cell _) _, w.toRow_ends _ (ρ.deg_eq (isAt far.1)) ⟨ξ q, acts.sends m⟩⟩
  have m := (DirectSum.decompose (X'.self.all.deg H') x ((numbers d').b • h - (d' + 1) • h)).2
  rw [SecMod.lowered_act _ _ m]
  exact (back (isAt far.1) (ρ.mul (cell _) (low_mem k m))).trans (_ ≫= (ρ.mod w).mul (cell _) (low_mem k m) =≫ j)

section
variable {g a b : Deg H} (ρ : Ray n deg g F) (w : IsWord F φ W) {i j : ℤ}

theorem ker_le (m0 : 0 ≤ m) (p : IsGeneric φ W m η (F.act (ρ.row i) (ρ.row i) 1)) (q : IsGeneric φ W m η (F.act (ρ.row i) (ρ.row j) 1)) (x : IsAt n g i a) (y : IsAt n g j b)
    (k : 1 ∈ sectionsOfDegree X H (b - a)) : len ((ρ.mod w).obj a) - rank ((ρ.mod w).act a b 1) ≤ 2 * η := (ρ.sits x).ker_le w (ρ.sits y) m0 p q k

theorem koszulDefect_smul_le_of_kosRank (am) (M : GrMod (X.self.all.deg H) (Spaces 𝒱.R)) (l : |j| + d + 1 < n) (ex : ∀ j : ℤ, |j| < n →
    2 ^ (d + 1) * len (M.obj (j • g)) ≤ kosRank (ρ.axes am) M (j • g) (j • g + g) + kosRank (ρ.axes am) M (j • g - g) (j • g) + η) :
    koszulHomologyLength₃ (ρ.axes am) M (j • g) ≤ (d + 2) * η := by
  have deg : (ρ.axes am).h = g := rfl
  generalize ρ.axes am = 𝔸 at deg ex
  refine flaw_le_of_kosRank _ _ fun t lt c e => ?_
  rw [e, deg, ← natCast_zsmul, ← add_smul]; exact ex _ (by clear ex e deg; grind)

theorem list_subset (am : IsAmple (X.self.all.rich H) g) : ρ.list ⊆ F.ring := Set.iUnion₂_subset fun j ⟨a, b⟩ => by
  have x : IsAt n g j (j • g) := ⟨abs_le.2 (by omega), rfl⟩
  have y : IsAt n g (j + 1) (j • g + g) := ⟨abs_le.2 (by omega), by module⟩
  refine Set.insert_subset (F.mem ((sub_self (deg _)).symm ▸ ρ.one)) (Set.pair_subset (F.mem (ρ.act_mem x y (Diagonal.one_mem_secs_of_nonneg (by rw [add_sub_cancel_left]; exact ρ.nonneg)))) ?_)
  obtain l | l : |j| < n ∨ |j + 1| < n := by rw [abs_lt, abs_lt]; omega
  · obtain ⟨p, _, e, -⟩ := ρ.exists_exact am l
    exact Set.mem_of_eq_of_mem e.symm p.2
  obtain ⟨_, p, -, e, -⟩ := ρ.exists_exact am l
  rw [add_sub_cancel_right] at e; exact Set.mem_of_eq_of_mem e.symm p.2

set_option maxHeartbeats 400000 in
theorem flaw_le_of_forall_isGeneric (am) (m0 : 0 ≤ m) (all : ∀ x ∈ ρ.list, IsGeneric φ W m η x) (l : |j| + d + 1 < n) :
    koszulHomologyLength₃ (ρ.axes am) (ρ.mod w).ground (j • g) ≤ (d + 2) * (2 ^ (d + 1) * (3 * η)) := by
  refine ρ.koszulDefect_smul_le_of_kosRank am (ρ.mod w).ground l fun j l => ?_
  obtain ⟨p, q, a, b, ex⟩ := ρ.exists_exact am l
  rw [abs_lt] at l
  have u := all p (Set.mem_biUnion (x := j) ⟨l.1.le, l.2⟩ (.inr (.inr a)))
  have v := all q (Set.mem_biUnion (x := j - 1) ⟨by omega, by omega⟩ (.inr (.inr (by rw [sub_add_cancel]; exact b))))
  exact ex w m0 u v (all (F.act (ρ.row j) (ρ.row j) 1) (Set.mem_biUnion (x := j) ⟨l.1.le, l.2⟩ (.inl rfl)))

end
end Ray

variable (ι d d') in
def HasRounds (L n : ℕ) (C : ℝ) : Prop := ∀ {P P' V K Φ : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {h T δ} (ρ : Ray n deg (k.mid h) F), IsLong n k h T δ →
  ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱} {𝒰 ξ m η}, IsWord F φ W → 0 ≤ m → (∀ x ∈ ρ.list, IsGeneric φ W m η x) →
    Ray.Acts f F φ W 𝒰 ξ → (∀ c ∈ 𝒰, Dom (X'.self.all.rich H') ((n : ℝ)⁻¹ • h) c.u.g) → ∃ Q, ρ.Rounds T m (C * (δ / (T : ℕ) * m + η)) φ W 𝒰 ξ L Q

variable (ι d d') in
def HasPencils (L n : ℕ) (C : ℝ) : Prop := ∀ {P P' V K Φ : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {h T δ} (ρ : Ray n deg (k.mid h) F), IsLong n k h T δ → ∃ s : Finset F.ring,
  ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱} {𝒰 ξ m η}, IsWord F φ W → 0 ≤ m → (∀ x ∈ s, IsGeneric φ W m η x) →
    Ray.Acts f F φ W 𝒰 ξ → (∀ c ∈ 𝒰, Dom (X'.self.all.rich H') ((n : ℝ)⁻¹ • h) c.u.g) → ∃ Q, ρ.Rounds T m (C * (δ / (T : ℕ) * m + η)) φ W 𝒰 ξ L Q

set_option maxHeartbeats 800000 in
variable (ι d d') in
theorem eventually_rounds {L : ℕ} (far : d' + 2 ≤ L ∧ (numbers d').b ∈ Icc 1 L) : ∃ C ≥ 0, ∀ᶠ n in atTop, HasRounds ι d d' L n C := by
  obtain ⟨M, M0, round⟩ := ((eventually_gt_atTop 0).and (exists_inherits d' L)).exists
  obtain ⟨c, c0, cost⟩ : ∃ c ≥ (0 : ℝ), c = freeCostModuleDefectConstant d d' (Fintype.card ι) * ((d + 2) * 2 ^ (d + 1) * 3 + 1) := ⟨_, by positivity, rfl⟩
  refine ⟨3 * (M * c) + 2, by positivity, (eventually_gt_atTop (L + M + reach d d' (Fintype.card ι) + d + 1)).mono fun n big => ?_⟩
  intro P P' V K Φ _ _ _ _ _ _ _ X X' f H H' k Λ deg F h T δ ρ long
  have am := k.ample (Y := X.self) long.ample
  intro 𝒱 N _ _ φ W 𝒰 ξ m η w m0 all acts small
  have flaws j := ρ.flaw_le_of_forall_isGeneric (j := j) w am m0 all
  have generic {j} (l : |j| < (n : ℤ)) {x} i := all x (Set.mem_biUnion (x := j) ⟨(abs_lt.1 l).1.le, (abs_lt.1 l).2⟩ i)
  have size ⦃j a⦄ (x : |j| < (n : ℤ) ∧ j • k.mid h = a) : |len ((ρ.mod w).obj a) - ‖F.act (ρ.row j) (ρ.row j) 1‖ * m| ≤ η := by
    rw [ρ.len_eq w ⟨x.1.le, x.2⟩]; exact generic x.1 (x := F.act (ρ.row j) (ρ.row j) 1) (.inl rfl)
  have row {j : ℕ} (l : j < n) : |(j : ℤ)| < n ∧ (j : ℤ) • k.mid h = k.mid (j • h) := ⟨by simpa, (Ray.isAt l.le).2⟩
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (X'.self.all.axes H') 𝔸 ∧ 𝔸.h = h := ⟨long.ample.axes, inferInstance, rfl⟩
  obtain ⟨E, zero, frac, carries⟩ := ρ.exists_ends (T := T) w acts (by have := (mem_Icc.1 far.2).2; omega)
  obtain ⟨Q, keeps, span⟩ := round 𝔸 E long.ample
  clear round all
  have η0 := (abs_nonneg _).trans (size (row (j := 0) (by omega)))
  have δ0 := long.mem.1
  obtain ⟨e, eq⟩ : ∃ e, δ / (T : ℕ) * m + η = e := ⟨_, rfl⟩
  have less : η ≤ e := eq ▸ le_add_of_nonneg_left (by positivity)
  have pos : 0 ≤ M * (c * e) := by have := η0.trans less; positivity
  replace small u (m : u ∈ 𝒰) := (small u m).of_le long.ample.nef (inv_anti₀ (Nat.cast_pos.2 M0) (Nat.cast_le.2 (by omega)))
  have fair {θ : ℝ} (θ0 : 0 ≤ θ) (short : ∀ x, 2 * θ ≤ f.lines.breadth x 𝔸.h) {a} (i : ℕ) (e' : i • 𝔸.h + θ • k.ends = a) (p : 0 < i ∧ i ≤ L + M) :
      koszulHomologyLength₃ 𝔸 ((ρ.mod w).free k T) a ≤ c * e := by
    obtain ⟨t, le, br⟩ := long.product
    subst e'
    refine ((ρ.mod w).defect_free_exact_le k T (m := m + η) 𝔸 long.ample (ρ.axes am) rfl le δ0 br (fun x => ?_) fun x l y e => ?_).trans (?_ : _ * (_ + (d + 2) * (2 ^ (d + 1) * (3 * η))) ≤ _)
    · have : (1 : ℝ) ≤ i ∧ (i + 1 + reach d d' (Fintype.card ι) : ℝ) ≤ n := mod_cast ⟨p.1, by omega⟩
      rw [map_add, map_nsmul, map_smul, k.breadth_ends, nsmul_eq_mul, smul_eq_mul]
      constructor <;> nlinarith only [this, t.cast_nonneg (α := ℝ), (br x).1, long.period x, θ0, short x]
    · replace e : (i + x) • k.mid 𝔸.h = y := by rw [e, map_add, LinearMap.map_smul, k.mid_ends, smul_zero, add_zero, map_nsmul, add_smul, natCast_zsmul]; rfl
      have lt : |i + x| + d + 1 < n := by have := abs_add_le i.cast x; rw [Nat.abs_cast] at this; omega
      exact ⟨e ▸ flaws _ lt, by linear_combination le_of_abs_le (size ⟨by omega, e⟩) + m * GaussianFoundations.Laurent.rank_le_one (F.act (ρ.row (i + x)) (ρ.row (i + x)) 1)⟩
    have : δ / (T : ℕ) ≤ 1 := div_le_one_of_le₀ long.mem.2 (by simp)
    rw [cost, mul_assoc _ _ e]; gcongr _ * ?_
    linear_combination eq + η * this + (d + 2) * 2 ^ (d + 1) * 3 * less
  have main {a} (i : ℕ) (e : i • 𝔸.h = a) := fair le_rfl (fun x => (mul_zero _).trans_le (f.lines.width x long.ample.nef)) (a := a) i (by rw [zero_smul, add_zero, e])
  obtain ⟨Z, u, v, iso, key⟩ := span.on_ray (η := c * e) long.ample.nef (by simp) fun i a j b p => main (i + j) (add_smul ..) ⟨p, by omega⟩
  have near := shadows_of (𝒰 := 𝒰) u v long.ample.nef far (fun u m => ((small u m).of_le long.ample.nef M.cast_inv_le_one).congr (one_smul ..) rfl) iso key
  rw [eq]
  refine ⟨Q, fun u m => keeps.unit u (small u m) fun j => ⟨_, frac ⟨u, j⟩ m⟩,
    fun _ _ dom => keeps.kill (dom.of_le long.ample.nef (inv_anti₀ (Nat.cast_pos.2 M0) (Nat.cast_le.2 (by omega)))), fun m z => keeps.nil (small _ m) (frac _ m) (zero _ z), fun j m => ?_, fun j i => ?_, ?_, fun {θ} θ0 dom j i => ?_,
    fun _ => ⟨Z, u, v, iso, fun j m => (key j m).trans (by linarith only [pos, less, η0])⟩⟩
  · have lt := (mem_Ico.1 m).2
    have mem : X'.self.all.of 𝔸.h 1 ∈ X'.self.all.deg H' ((j + 1) • 𝔸.h - j • 𝔸.h) := by rw [succ_nsmul, add_sub_cancel_left]; exact of_mem ..
    have one : f.low H' (X'.self.all.of 𝔸.h 1) = 1 := (congrArg (f.lower.comp X'.self.fn) (value_of (X'.self.all.one long.nonneg))).trans (RingHom.map_one _)
    have := (((ρ.mod w).corner k T).kerLen_le (a := j • 𝔸.h) (b := (j + 1) • 𝔸.h) (X'.self.all.of 𝔸.h 1)).trans (c := 2 * η) <| by
      rw [kerLen, SecMod.lowered_act _ _ mem, one]; have l := (row (j := j) (by omega)).1
      exact ρ.ker_le (i := j) (j := (j + 1 : ℕ)) w m0 (generic l (.inl rfl)) (generic l (.inr (.inl rfl))) (Ray.isAt (by omega)) (Ray.isAt (by omega)) (one ▸ low_mem k mem)
    rw [← succ_nsmul]; linarith only [this, near.ker (X'.self.all.of 𝔸.h 1) j m, near.irreg j (Ico_subset_Icc_self m), less]
  · have lt : j < n := by have := (mem_Icc.1 i).2; omega
    have le := lt.le
    have share := (long.within le).share
    grw [abs_sub_le _ (len (((ρ.mod w).free k T).obj (j • 𝔸.h))), abs_sub_comm, near.len j i, SecMod.len_free _ (long.within le), ← mul_sub, abs_mul,
      size (row lt), abs_of_nonneg share.1, share.2]
    linarith only [less, pos, η0]
  · convert near.carries (carries (2 * (M * (c * e)) + 2 * e) (by linarith only [pos, less, η0])).some using 2; ring
  have lt := mem_Ico.1 i
  have up := span.len_le (c := j • 𝔸.h + θ • k.ends) (η := c * e) (add_mem (nsmul_mem long.ample.nef j) (PointedCone.smul_mem _ θ0 k.convex_ends))
    (nef_trans (nef_sub long.ample.nef lt.2) (by convert dom.2 using 1; rw [succ_nsmul, add_sub_add_left_eq_sub])) fun t l =>
      ⟨main (t + 1) rfl (by omega), fair θ0 (two_le_breadth dom) (j + t) (by rw [add_smul, add_right_comm]) (by omega)⟩
  have le : j < n := by omega
  have step := long.len_le (ρ.mod w) (x := m) (η := η) θ0 dom le m0 η0 (by
    linear_combination le_of_abs_le (size (row le)) + m * GaussianFoundations.Laurent.rank_le_one (F.act (ρ.row j) (ρ.row j) 1))
  linarith only [up, step, le_of_abs_le (near.len j (Ico_subset_Icc_self i)), pos, less, η0]

theorem HasRounds.pencils {L C} (r : HasRounds ι d d' L n C) : HasPencils ι d d' L n C := by
  intro P P' V K Φ _ _ _ _ _ _ _ X X' f H H' k Λ deg F h T δ ρ long
  refine ⟨((show ρ.list.Finite from finite_frameList ..).preimage (f := Subtype.val) Subtype.val_injective.injOn).toFinset, ?_⟩
  intro 𝒱 N _ _ φ W 𝒰 ξ m η w m0 all
  exact r ρ long w m0 fun x i => all ⟨x, ρ.list_subset (k.ample (Y := X.self) long.ample) i⟩ ((Set.Finite.mem_toFinset _).2 i)

variable (ι d d') in
theorem eventually_pencils {L : ℕ} (far : d' + 2 ≤ L ∧ (numbers d').b ∈ Icc 1 L) : ∃ C ≥ 0, ∀ᶠ n in atTop, HasPencils ι d d' L n C :=
  let ⟨C, p, h⟩ := eventually_rounds ι d d' far; ⟨C, p, h.mono fun _ => HasRounds.pencils⟩

variable (ι d d') in
theorem exists_pencils {L : ℕ} (far : d' + 2 ≤ L ∧ (numbers d').b ∈ Icc 1 L) : ∃ n ≥ L, ∃ C ≥ 0, HasPencils ι d d' L n C :=
  let ⟨C, p, h⟩ := eventually_pencils ι d d' far; let ⟨n, l, h⟩ := ((eventually_ge_atTop L).and h).exists; ⟨n, l, C, p, h⟩

end FormsAsCovers.Summit.Far.Line
