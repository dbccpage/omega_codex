import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.Operators
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Action

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Variety Covering

open CategoryTheory GrMod Theta Filter Topology LeafTransversalData TensorProduct

variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type}
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {f : Map Y X} {D : LenCat K} {p : ℕ} [Fact p.Prime] [CharP k p] {𝔽 : Fld p}

omit [PerfectField k] [Algebra k K] [CharP k p] in
private theorem root_eq_zero {M : Y.Sheaf D} {Z} (sat : Y.SaturatedOn Z M.el) {n : ℕ} {φ : roots f (p ^ n) M}
    (h : ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ root s.val φ = 0) : φ = 0 := roots_ext fun a => sat.eq_zero fun y _ => by
  obtain ⟨s, o, e⟩ := h (f.pt y)
  refine ⟨f.form s, mt (f.mem_pt s.mem).2 o, (IsSum.linear φ.2 s.val a).symm.trans ?_⟩
  rw [← mul_pow_sub_one (pow_ne_zero n (Fact.out : p.Prime).ne_zero), mul_assoc, ← root_apply, e]; rfl

omit [PerfectField k] [Algebra k K] [CharP k p]

theorem poly_rel {N : X.Mod} (E : Letters N) {D : Type} [SmallCategory D] [Abelian D] {Q δ} (L : Level f E.U δ Q D)
    (root : ∀ φ, (∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ L.root s.val φ = 0) → φ = 0) (word : ∀ v, E.q v = 0 → L.word v = 0) {G} (h : E.Rel G) :
    L.poly G = 0 := by
  induction h with
  | letter _ _ z => rw [map_mul, map_mul, Level.poly_letter, word _ z, zero_mul, mul_zero]
  | add _ _ a b => rw [map_add, a, b, add_zero]
  | glue s o _ h => exact LinearMap.ext fun φ => root _ fun x => ⟨s x, o x, LinearMap.congr_fun ((Level.poly_smul ..).symm.trans (h x)) φ⟩

def Letters.Hold {N : X.Mod} (E : Letters N) {D : Type} [SmallCategory D] [Abelian D] {Q δ} (L : Level f E.U δ Q D) : Prop := ∀ G ∈ E.rel, L.poly G = 0

theorem hold_level {N : X.Mod} (E : Letters N) {M : Y.Sheaf D} {n : ℕ} {δ} (O : RootOps f (p ^ n) M E.U δ) {ι κ : Type} [Fintype ι] [Fintype κ]
    {I : Ideal X.A} [X.Homog I] (F : ∀ g, X.RootFrames κ ι I (p ^ n) g) (S)
    (H : ∀ v, E.q v = 0 → ∀ (φ : roots f (p ^ n) M) z, ((O.level F S).word v φ : roots f (p ^ n) M).1 z = 0) : E.Hold (O.level F S) :=
  fun _ => poly_rel E (O.level F S) (fun _ => root_eq_zero S) fun v z => LinearMap.ext fun φ => roots_ext (H v z φ)

variable [IsNoetherianRing Y.A] [X.Projective] [X.Integral] {M : Y.Sheaf D} (F : X.Frames p C.I) {D' : ℕ → LenCat K}
  (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ X.dim)⁻¹) {U : Type} [AddCommGroup U] [Module k U] {δ : X.G}
  (O : ∀ n, RootOps f (p ^ n) (M.map (T n).toFunctor) U δ) (sat : Y.SaturatedOn (C.comap f).Z M.el)

abbrev levels : Levels f U δ p fun n => D' n where
  level n := (O n).level (F.level n) (saturated_mod sat _ _)
  bdd g b := ⟨_, F.len_term f T M g b⟩
  iso t b u ht h := by
    obtain ⟨W, lim, H⟩ := F.polarises.exists_complement ht
    have pow := tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
    have lim := (lim.comp pow).mul_const (len (M.obj (b + f.deg F.a)) +
      Module.finrank k (X.deg (F.a + F.a)) * len (M.obj (b + f.deg (F.a + F.a + F.a))))
    rw [zero_mul] at lim
    refine (squeeze_zero' (.of_forall fun _ => isoError_nonneg _) ?_ lim).mono_left Nat.hyperfilter_le_atTop
    filter_upwards [F.eventually t.deg, pow.eventually ((F.polarises.nsmul three_ne_zero).eventually_torsion X.O (-t.deg))] with n e z
    have a := (F.zero n).1
    refine (RootFrames.isoError_root (saturated_mod sat _ _) (F.level n 0) (F.level n t.deg) (e.1.trans a.symm) (W (p ^ n)) (a ▸ (H _).1)
      (a ▸ (H _).2) (fun y m e => z y (by convert m using 2; rw [a]; module) ((Ideal.IsPrime.mem_or_mem_of_mul_eq_zero inferInstance e).resolve_left ht))
      (u n) fun w x => congr(($(h n w)).1 x)).trans_eq ?_
    rw [a, len_obj (T n).toFunctor, len_obj (T n).toFunctor]; simp; ring

end ArthurParameters.Nef
