import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open GaussianFoundations.Laurent (OpField)
open Lift (numbers Frac)

variable {P P' ι V K Φ N R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} {T : ℕ+} [Ring R] [BigLength R]

theorem beyond_of {T U U' V V' : Spaces R} {f : T ⟶ U} {g : T ⟶ V} {f' : T ⟶ U'} {g' : T ⟶ V'} (t : T ⟶ T) (a b) [Mono b] (x : t ≫ f = f' ≫ a) (y : t ≫ g = g' ≫ b) :
    beyond f' g' ≤ beyond f g := by
  have := rank_le_beyond (f := f) (k := kernel.ι f' ≫ t) (by simp [x]) g
  rwa [Category.assoc, y, ← Category.assoc, rank_comp_mono] at this

variable (f T) in
def step (a b : Deg H') (x : X'.self.all.Alg H') : X.self.Fn := f.low H' (DirectSum.decompose (X'.self.all.deg H') x (b - a)) * cellOf X T (f.lines.slope a)

theorem step_mem (a b x) : step f T a b x ∈ sectionsOfDegree X H (k.mid b - k.mid a) := by
  simpa [step, sectionsOfDegree] using Diagonal.mul_mem_sections₂ (low_mem k (DirectSum.decompose (X'.self.all.deg H') x (b - a)).2) (cellOf_mem f T (f.lines.slope a) (k.mid a))

theorem e_proj (M : SecMod R X H) (a) : (M.corner k T).e a ≫ (M.corner k T).proj a = (M.corner k T).proj a := by
  rw [← Corner.proj_incl, Category.assoc, Corner.incl_proj, Category.comp_id]

theorem proj_act (M : SecMod R X H) (a b x) : (M.corner k T).proj a ≫ (M.free k T).act a b x = M.act _ _ (step f T a b x) ≫ (M.corner k T).proj b := by
  have m := (DirectSum.decompose (X'.self.all.deg H') x (b - a)).2
  rw [← cancel_mono ((M.corner k T).incl.app b), Category.assoc, Category.assoc, ← GrMod.act_decompose _ a b, GrMod.Hom.comm, ← Category.assoc, Corner.proj_incl, Corner.proj_incl,
    step, M.mul (cellOf_mem f T _ _) (low_mem k m), ← M.lowered_act k m, Category.assoc]
  exact ((M.corner k T).keeps m).symm

variable [NeZero d'] [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ] {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N]
  {h : Deg H'} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n deg (k.mid h) F) (φ : Φ →+* Module.End 𝒱.R N) (W : Words.Pair N 𝒱)
  (𝒰 : Set (Lift.Chart (X'.self.all.rich H'))) (ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ) (L : ℕ) (e : ℝ)

variable (T) in
abbrev pencilOf : Ops (Lift.Sym (X'.self.all.rich H')) (Spaces 𝒱.R) := ⟨spaceOf W, fun s => onPairs W W (φ (ρ.arrow T ξ s))⟩

structure Encodes {Q Q' : Spaces 𝒱.R} (π : spaceOf W ⟶ Q) (π' : Q ⟶ Q') (M : SecMod 𝒱.R X H) where
  {U U₀ : Spaces 𝒱.R}
  i : U₀ ⟶ U
  β : U ⟶ spaceOf W
  v (j : ℕ) : U ⟶ M.obj (k.mid (j • h))
  acts {i j : ℕ} {s} : i ∈ Icc 1 L → j ∈ Icc 1 L → s ∈ sectionsOfDegree X H (k.mid (j • h) - k.mid (i • h)) →
    ∃ g, g ≫ β = β ≫ onPairs W W (φ (F.act (ρ.row i) (ρ.row j) s)) ∧ g ≫ v j = v i ≫ M.act _ _ s
  fracs {q : Frac (X'.self.all.rich H')} : q.1 ∈ 𝒰 → ∃ (U' : _) (t g : U' ⟶ U), Epi t ∧ g ≫ β = t ≫ β ≫ onPairs W W (φ (ξ q)) ∧ ∀ c ∈ Diagonal.secs X 0,
    g ≫ v (d' + 1) ≫ M.act _ (k.mid ((d' + 1) • h + q.1.u.g)) (f.low H' q.1.u.x * c) = t ≫ v (d' + 1) ≫ M.act _ _ (f.low H' (q.1.s q.2).x * c)
  rel : i ≫ v (numbers d').b = 0 ∧ (i ≫ β) ≫ π = 0 ∧ len (spaceOf W) = rank (i ≫ β) + rank π
  zero : (β ≫ π) ≫ π' = 0
  fills : len Q ≤ rank (β ≫ π) + rank π' + e
  onto : ∀ j ∈ Icc 1 L, len (M.obj (k.mid (j • h))) ≤ rank (v j) + e
  sound : ∀ j ∈ Icc 1 L, beyond (β ≫ onPairs W W (φ (F.act (ρ.row j) (ρ.row j) 1))) (v j) ≤ e
  complete : beyond (v (numbers d').b) (β ≫ onPairs W W (φ (F.act (ρ.row (numbers d').b) (ρ.row (numbers d').b) 1)) ≫ π) ≤ e

variable {ρ φ W 𝒰 ξ L e} {M : SecMod 𝒱.R X H}

set_option maxHeartbeats 1600000 in
theorem Encodes.presents {Q Q'} {π : pencilOf T ρ φ W ξ ⟶ Q} {π' : Q ⟶ Q'} (c : Encodes ρ φ W 𝒰 ξ L e π.f π'.f M) (w : IsWord F φ W) (acts : Ray.Acts f F φ W 𝒰 ξ) (le : L ≤ n)
    (mem : d' + 1 ∈ Icc 1 L ∧ (numbers d').b ∈ Icc 1 L) : Nonempty (Presents h 𝒰 L e π π' ((ρ.mod w).free k T) (M.free k T)) := by
  have on {j} (m : j ∈ Icc 1 L) : Ray.IsAt n (k.mid h) j (k.mid (j • h)) := Ray.isAt ((mem_Icc.1 m).2.trans le)
  have cell (a : Deg H') := cellOf_mem f T (f.lines.slope a) (k.mid a)
  have whole (a : Deg H') {g} (y : Form (X'.self.all.deg H')) (eq : y.g = g) : step f T a (a + g) y.x = f.low H' y.x * cellOf X T (f.lines.slope a) := by
    rw [step, DirectSum.decompose_of_mem_same _ (by rw [add_sub_cancel_left, ← eq]; exact y.mem)]
  have cut {j} (m : j ∈ Icc 1 L) : ∃ g, g ≫ c.β ≫ onPairs W W (φ (F.act (ρ.row j) (ρ.row j) 1)) =
      c.β ≫ onPairs W W (φ (F.act (ρ.row j) (ρ.row j) (cellOf X T (f.lines.slope ↑(j • h))))) ∧ g ≫ c.v j = (c.v j ≫ (M.corner k T).proj _) ≫ (M.corner k T).incl.app _ :=
    (c.acts m m (cell _)).imp fun g eq => ⟨by
      have x := ρ.act_mem (on m) (on m) (cell _)
      rw [reassoc_of% eq.1, (w.keeps (F.mem x)).comp_eq (w.keeps (F.mem ((sub_self (deg _)).symm ▸ ρ.one))), ← Module.End.mul_eq_comp, ← φ.map_mul, F.mul _ _ x, one_mul],
      by rw [Category.assoc, Corner.proj_incl]; exact eq.2⟩
  refine ⟨c.i, c.β, fun j => ρ.toRow w j _ ≫ ((ρ.mod w).corner k T).proj (j • h), fun j => c.v j ≫ (M.corner k T).proj _, mem, ?_, fun x => ?_, fun {q j} m l => ?_,
    fun x => (c.acts mem.1 mem.2 (step_mem (T := T) _ _ x)).imp fun g => .imp_right fun eq => ?_, fun {q} m => ?_,
    fun a b x => (c.acts a b (step_mem (T := T) _ _ x)).imp fun g eq => ?_, ⟨(Category.assoc ..).symm.trans ((c.rel.1 =≫ _).trans zero_comp), c.rel.2⟩, c.zero, c.fills, fun j m => ?_, fun j m => ?_, ?_⟩
  · exact (ρ.toRow_act_assoc w (on mem.2) (on mem.2) (cell _) _).symm.trans (ρ.toRow w _ _ ≫= e_proj (k := k) (T := T) (ρ.mod w) ((numbers d').b • h))
  · rw [Category.assoc, proj_act]; exact (ρ.toRow_act_assoc w (on mem.1) (on mem.2) (step_mem ..) _).symm
  · simp only [Category.assoc, proj_act]
    refine ((reassoc_of% w.toRow_ends ρ.toLate (ρ.deg_eq (on l)) ⟨ξ q, acts.sends m⟩) _).trans (_ ≫= (Category.assoc ..).symm.trans
      (w.ends_act _ (step_mem ..) (step_mem ..) (fun v w t t' => ?_) =≫ _))
    rw [whole _ _ rfl, whole _ _ (q.1.deg _)]; simpa only [mul_assoc] using acts.ratio m v w t (_ * t')
  · rw [Category.assoc, proj_act, reassoc_of% eq]
  · obtain ⟨_, t, g, a, b, eq⟩ := c.fracs m
    refine ⟨_, t, g, a, b, ?_⟩
    simp only [Category.assoc, proj_act]
    rw [whole _ _ rfl, whole _ _ (q.1.deg _), reassoc_of% eq _ (by simpa only [sub_self, ZeroMemClass.coe_zero] using cell _)]
  · simp only [Category.assoc, proj_act]
    exact ⟨by rw [reassoc_of% eq.1, ρ.toRow_act_assoc w (on a) (on b) (step_mem ..)], (reassoc_of% eq.2) _⟩
  · have : Epi ((M.corner k T).proj (j • h)) := epi_of_epi_fac (Corner.incl_proj ..)
    linarith only [c.onto j m, rank_sylvester (c.v j) ((M.corner k T).proj _), rank_of_epi ((M.corner k T).proj (j • h))]
  · obtain ⟨⟨g, x, y⟩, s, -, back⟩ := And.intro (cut m) (ρ.exists_section w (on m))
    refine (beyond_of g (((ρ.mod w).corner k T).incl.app _ ≫ s) _ (x.trans ?_) y).trans (c.sound j m)
    rw [back (on m) (cell _), Category.assoc, Category.assoc, reassoc_of% Corner.proj_incl]; rfl
  obtain ⟨g, x, y⟩ := cut mem.2
  exact (beyond_of g _ (𝟙 _) y (((reassoc_of% x) _).trans (Category.comp_id _).symm)).trans c.complete

end FormsAsCovers.Summit.Far.Subquotient₃
