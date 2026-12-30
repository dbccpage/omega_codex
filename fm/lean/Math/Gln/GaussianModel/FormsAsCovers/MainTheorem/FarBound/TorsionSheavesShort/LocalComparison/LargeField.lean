import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TorusMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Diagonal Subquotient₃
open Grand.Variety hiding Term
open Diagonal.Seeds (twice raise raise_mk twice_mk)
open Diagonal.True.Fibred (square)

variable {P P' K Ψ Φ α β ι : Type} [Divisors P] [Divisors P'] {d d' n o m : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

section

variable [OpField K] [OpField Ψ] [OpField Φ] [Consts K Ψ] [Consts K Φ] (e : Ψ →ₒ Φ) (const : ∀ a, e (emb K Ψ a) = emb K Φ a)

def Degrees.enlarge (Λ : Degrees K Ψ) : Degrees K Φ where
  sec c := e '' Λ.sec c
  const c a := ⟨_, Λ.const c a, const a⟩
  mul := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, Λ.mul a b, by rw [map_mul, x, y]⟩
  copy g := fun ⟨_, a, x⟩ => ⟨_, Λ.copy g a, by rw [map_smul, x]⟩

def Link.Lowering.enlarge {ℓ : Link X X'} {S} {Λ : Degrees K Ψ} (δ : ℓ.Lowering S Λ) (j : Φ →ₒ S.Φ) (h : ∀ x, j (e x) = δ.j x) : ℓ.Lowering S (Λ.enlarge e const) := { δ with
  j
  const a _ m := by rw [← const, h]; exact δ.const a m
  consts a := by rw [← const, h]; exact δ.consts a
  bases c p := (δ.bases c p).imp fun _ all t sub k => let ⟨n, u, a, l, each⟩ := all t sub k
    ⟨n, u, a, l, fun ξ m => let ⟨x, mem, eq⟩ := each ξ m; ⟨(e <| x ·), (⟨_, mem ·, rfl⟩), by simpa only [← const, ← map_mul e, h] using eq⟩⟩ }

end

namespace Seeded

variable {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype α] [Fintype ι] {turn : (α → FormsAsCovers.Cover.Model.Special n) → P' → P'}
  {c : P' → Chain (Graph.base n)} (R : Seeded o ι 𝓖 X' X turn c) {t : ℚ} (p : 0 < t)

abbrev incl : UltraPower R.B₀.Ω tripleUltrafilter →ₒ UltraPower X.F tripleUltrafilter := UltraPower.map tripleUltrafilter (emb R.B₀.Ω X.F)

theorem incl_const : ∀ a : UltraPower X.k tripleUltrafilter, R.incl (emb _ _ a) = emb _ _ a := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => by
  rw [emb_mk, emb_mk, UltraPower.map_mk]; exact congrArg _ (funext (R.B₀.tower <| a ·))

abbrev beforeFlow := (degrees R.B₀.toFibration).enlarge R.incl R.incl_const
abbrev enlargedDegrees := R.Φ₀.degrees.enlarge R.incl R.incl_const

theorem le_enlargedDegrees (c) : ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.beforeFlow.sec c, s.1 * x ∈ R.enlargedDegrees.sec d := ⟨c, 1, fun _ ⟨_, m, e⟩ => ⟨_, .base m, e.trans (one_mul _).symm⟩⟩

def lowering : R.along.link.Lowering R.pairing R.beforeFlow := (R.along.lowering R.seed₀ (square R.amalgam)).enlarge _ _ (UltraPower.map tripleUltrafilter R.along.link.old) <|
  (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => ((congrArg _ (UltraPower.map_mk ..)).trans (UltraPower.map_mk ..)).trans (UltraPower.map_mk R.along.baseLink.low a).symm

theorem lowering_raise : ∀ s, R.pairing.ι (R.along.link.fn s) = R.lowering.j (raise s) := mk₂_surjective.forall.2 fun s =>
  show raise _ = UltraPower.map tripleUltrafilter R.along.link.old _ by rw [twice_mk, raise_mk, raise_mk, UltraPower.map_mk]

theorem lowering_const (a) : R.pairing.ι (R.along.link.fn (ground X a)) = R.lowering.j (emb (UltraPower X.k tripleUltrafilter) _ (UltraPower.diag tripleUltrafilter a)) :=
  (R.lowering_raise _).trans (congrArg _ ((raise_mk fun _ => emb X.k X.F a).trans (emb_mk fun _ => a).symm))

abbrev largeFlow : Flow X R.enlargedDegrees t where
  φ := twice (R.Φ₀.hom t)
  back := UltraPower.map tripleUltrafilter (R.Φ₀.hom t⁻¹)
  pos := (R.flow p).pos
  onto := ⟨(R.flow p).onto.1, (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => ⟨.mk tripleUltrafilter (R.Φ₀.hom t <| a ·), by simp only [UltraPower.map_mk, R.Φ₀.inv p]⟩⟩
  mem := (R.flow p).mem
  scalar := (R.flow p).scalar
  const := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => by simp only [emb_mk, UltraPower.map_mk, R.const (inv_pos.2 p)]
  deg c := ⟨⌈t⁻¹ * c⌉₊, Set.forall_mem_image.2 <| (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a m =>
    ⟨_, .flow (inv_pos.2 p) m, by simp only [UltraPower.map_mk, R.Φ₀.emb_onSmall]⟩⟩

variable [Fintype β] [DecidableEq β] {list : Option β → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {A : P → ℝ} {U : P' → ℝ}

variable {R} (m) in
theorem Thin.hasScripts {V} (T : R.Thin V) (cv : IsConvex A ∧ IsConvex g.1 ∧ IsConvex U) (g0 : 0 ≤ g.1) (big : IsLarge A) (large : IsLarge U) (halves : T.C.EventuallyExchanges X'.first 4⁻¹)
    (far : T.C.EventuallyExchanges majorant 1) : HasScripts R.along.toLined R.lowering T.kernel.C R.map.base (UltraPower.diag tripleUltrafilter) m g A U :=
  hasScripts_of_eventuallyExchanges m R.along R.seed₀ _ (R.seed.contactTransfer _ T.same) R.lowering R.lowering_const _ cv g0 big large halves far

theorem isTrue_ultraPower_diag (s : Script list R.lowering m g U) : s.IsTrue (UltraPower.diag tripleUltrafilter) := s.isTrue R.along R.seed₀ _ _ R.lowering_const

variable (s : Script list R.lowering m ((t : ℝ) • g) U) {Λ : Degrees (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter)}
  (k : ∀ c, ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.enlargedDegrees.sec c, s.1 * x ∈ Λ.sec d)

theorem exists_ray_of_fits (fit : s.Fits (f := R.along.toLined) ((t : ℝ) • A)) (cv : IsConvex g.1 ∧ 0 ≤ g.1) (high : IsConvex (A - (d + 1) • g.1) ∧ (d + 1) • g.1 ≤ A) :
    ∃ ρ : Line.Ray m (Line.centred m g) g (s.frame R.le_enlargedDegrees (R.largeFlow p) k), ∀ j : ℤ, |j| ≤ m → (ρ.row j).1 = j + m :=
  Flow.exists_true_ray (ℓ := R.along.baseLink) R.isRegular s.b R.le_enlargedDegrees (R.largeFlow p) k cv.1 cv.2 fun i => let ⟨x, x0, e, _⟩ := fit.offset i
    ⟨(t : ℝ) • (A - (d + 1) • g.1) + x • majorant, Divisors.add_mem (Divisors.smul_mem (R.flow p).pos.le high.1) (Divisors.smul_mem x0 Divisors.majorant_mem),
      add_nonneg (smul_nonneg (R.flow p).pos.le (sub_nonneg.2 high.2)) (smul_nonneg x0 isLarge_majorant.nonneg), by rw [e]; module⟩

theorem x_small : ∀ z, R.pairing.x (R.along.link.fn (twice (emb R.B₀.Ω X.F) z)) = R.pairing.y (R.along.link.fn (twice (emb R.B₀.Ω X.F) z)) := mk₂_surjective.forall.2 fun z =>
  show twice (square R.amalgam).x (twice R.along.hom.change.hom _) = twice (square R.amalgam).y (twice R.along.hom.change.hom _) by
    simp only [twice_mk]
    exact congrArg mk₂ (funext fun q => (congrArg (square R.amalgam).x (R.along.emb_low (z q))).symm.trans
      (((square R.amalgam).x_base _).trans (congrArg (square R.amalgam).y (R.along.emb_low (z q)))))

theorem frame_mul_linear (z v w x) : letI F := s.frame R.le_enlargedDegrees (R.largeFlow p) k; letI y := twice (emb R.B₀.Ω X.F) z; F.act v w (x * y) = F.act v w x * ev (raise y) := by
  obtain ⟨y, e, -⟩ := R.exists_flowed p z
  have back : ∀ a, (R.largeFlow p).back (raise (twice (R.Φ₀.hom t) a)) = raise a := mk₂_surjective.forall.2 fun a => by simp only [twice_mk, raise_mk, UltraPower.map_mk, R.Φ₀.inv p]
  rw [← back, ← map_ev]
  refine (R.largeFlow p).mul_base _ Flow.centred_smul k (fun v w x => ?_) v w x
  rw [Line.sumFrame_act, Line.sumFrame_act, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (s.b.act_base (R.lowering.smul_basis s.b (y := twice (R.Φ₀.hom t) _) (e ▸ R.x_small y) (R.lowering_raise _))).1

theorem frame_scalar_of_fixed {y} (small : y ∈ Set.range (emb R.B₀.Ω X.F)) (fixed : ∀ γ : 𝔖, γ • y = y) (v w x) :
    letI F := s.frame R.le_enlargedDegrees (R.largeFlow p) k; F.act v w (x * X.self.embed y) = F.act v w x * UltraPower.diag tripleUltrafilter y := by
  obtain ⟨a, e⟩ := small
  have := R.frame_mul_linear p s k (mk₂ fun _ => a) v w x
  rw [twice_mk, raise_mk, e] at this
  exact this.trans (congrArg _ (move_eq_self (S := ∅) (x := UltraPower.diag tripleUltrafilter y) _ ⟨∅, le_rfl, by simp, fun γ _ => by rw [← map_smul, fixed]⟩ nofun))

variable {R} in
theorem Thin.pulled [DecidableEq ι] [Nonempty P] [NeZero d'] {V} (T : R.Thin V) {y} (small : y ∈ Set.range (emb R.B₀.Ω X.F)) (fixed : ∀ γ : 𝔖, γ • y = y) {H'}
    (fits : R.along.lines.Fits H H') {q : Lift.Frac (X'.self.all.rich H')} {u : P → ℝ} (h : q.IsPencil (u ∘ R.along.fst) (Transport.fixed X'.self (R.along.link.old y))) :
    letI a := R.along.toProduct.low H' (q.1.s q.2).x; letI b := R.along.link.fn a
    R.along.toProduct.low H' q.1.u.x = 1 ∧ (a ∈ Subring.center _ ∧ b ∈ Subring.center _ ∧ b ∈ secs X' q.1.u.g ∧ wild X' (.mk tripleUltrafilter fun _ => R.along.link.old y) = termwise X' b ∧
      T.kernel.S.x ((T.flowed p).φ b) = T.kernel.S.y ((T.flowed p).φ b)) ∧ (fits.mid q.1.u.g).1 ∘ R.along.fst = q.1.u.g := by
  replace fixed (γ : 𝔖) : γ • X.self.embed y = X.self.embed y := by rw [← map_smul, fixed]
  have up : R.along.link.fn (X.self.embed y) = mk₂ fun _ => R.along.link.old y := twice_mk R.along.link.old fun _ => y
  have low : R.along.toProduct.low H' (q.1.s q.2).x = X.self.embed y := by
    rw [h.is.2.2.2]
    exact (congrArg (R.along.lower.comp X'.self.fn) (X'.self.all.value_of h.is.2.2.1)).trans <| (congrArg R.along.lower up.symm).trans <|
      (R.along.lower_ultraPower_map_eq_ev (X.self.embed y)).trans (move_eq_self (S := ∅) _ ⟨∅, le_rfl, by simp, fun γ _ => fixed γ⟩ nofun)
  rw [low]
  refine ⟨?_, ⟨Subring.mem_center_iff.2 fun _ => (Apart.commute (.of_fixed fixed)).symm,
    Subring.mem_center_iff.2 fun _ => (Apart.commute (.of_fixed fun γ => by rw [← map_smul, fixed])).symm,
    mem_secs_of_mem_self_secs q.1.nef ⟨_, h.is.2.2.1, up.symm⟩, by rw [← wild_raise, up, raise_mk], ?_⟩, funext fun x => ?_⟩
  · rw [h.is.2.1, Line.form_x h.is.1]; exact (congrArg (R.along.lower.comp X'.self.fn) (X'.self.all.value_of (X'.self.all.one h.is.1))).trans (RingHom.map_one _)
  · obtain ⟨a, e⟩ := small
    obtain ⟨z, eq, -⟩ := R.exists_flowed p (mk₂ fun _ => a)
    rw [twice_mk (emb R.B₀.Ω X.F), e] at eq
    rw [T.flowed_fn p, show twice (R.Φ₀.hom t) (X.self.embed y) = _ from eq]; exact R.x_small z
  change q.1.u.g.1 (R.along.pair (R.along.fst x) 0) = _
  rw [h.poles]; exact congrArg (fun z => -u z ⊔ 0) (R.along.fst_pair ..)

end Seeded

end FormsAsCovers.Summit.Far
