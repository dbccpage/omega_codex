import Gln.GaussianModel.Arakelov.Currents.CycleModels.ModelsAndProducts
import Gln.GaussianModel.Varieties.CycleClasses.Reindex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Hodge (Form basic charge closed res fn AmbientAffineSpace)
open Fintype (card)
variable {F R E X : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T T' : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Nonempty T'.ι]


instance [IsEmpty S.locus.sphere] : Subsingleton (Form S) := ⟨fun a b => by
  induction a; induction b; exact Hodge.res_congr fun _ m => (exists_sphere (Y := S.locus) m).elim isEmptyElim⟩

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E) [Theta.Multipliers R] [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasSections]

section
variable [Fact (∀ i, S.moving i)] [Fact (∀ i, T.moving i)] {Z : RamanujanBound.Variety Qbar} [Embedded Z S]

variable {𝔓} in
theorem has_eq {x c} (h : (x, c) ∈ 𝔓.has Z) (a) (φ : (Index S → ℝ) →ₗ[ℝ] ℂ) (k : ∀ {v ρ} (h : S.locus.IsVolume v ρ), current h a = φ (read v ρ)) : c a = φ (𝔓.reading Z x) := by
  suffices ∀ y ∈ volumes S, y.2 a = φ y.1 from this _ h
  intro y m
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨_, _, h, rfl⟩ := m; exact k h
  | zero => simp
  | add _ _ _ _ p q => simp [p, q]
  | smul _ _ _ p => simp [p]

variable {𝔓} in
theorem has_computes {x c p q a} (h : (x, c) ∈ 𝔓.has Z) (k : Computes p q a) : c a = 𝔓.reading Z x (.inl p) + Complex.I * 𝔓.reading Z x (.inl q) :=
  has_eq h a (Algebra.linearMap ℝ ℂ ∘ₗ .proj (.inl p) + Complex.I • Algebra.linearMap ℝ ℂ ∘ₗ .proj (.inl q)) k

variable {𝔓} in
theorem Sheaf.Adds.link {φ : ∀ ⦃H : 𝔓.Host S.locus⦄, Sheaf H → _} {n a} (h : Adds φ n) {H H' : 𝔓.Host S.locus} {A : Sheaf H} {P : Sheaf H'} (u : Link H H')
    (le : ∀ x, ∀ v ∈ A.obj (x, 0), u.map v ∈ P.obj (x, 0)) (p : A.Good (a - n)) (q : P.Good (a - n)) (e : ∀ b ≥ a - n, P.rank b = A.rank b) : φ P a = φ A a := by
  obtain ⟨V, f, eq, mem⟩ := exists_comap A P u.map u.form u.const
  have same x : V.obj (x, 0) = A.obj (x, 0) := Submodule.ext fun v => (mem ..).trans (and_iff_left_of_imp (le x v))
  have good : V.Good (a - n) := fun x l => .trans (koszulHomologySize_congr _ fun _ _ => by rw [← natCast_zsmul, add_units, same]) (p x l)
  have rank x : A.rank x = V.rank x := by rw [Sheaf.rank, Sheaf.rank, same]
  rw [h.hom f (eq ▸ u.injective) good q fun b l => (e b l).trans (rank b), h.hom (S := V) (T := A) (.incl fun D v m => ((mem D v).1 m).1) injective_id good p fun b _ => rank b]

variable (f : S.locus.Map T.locus) (one : f.deg 1 = 1) (h : ∃ c > 0, ∀ j, S.locus.Multiple (fun _ => f.pull .unit) (c • .unit) (f.ring <| T.locus.seq τ · ·) (S.locus.seq τ j ^ c))
include one

variable (Z) in
theorem value_push {p : S.locus.Probe} {q : T.locus.Probe} (e : ∀ v, p.sum v = q.sum fun D => v (0, D.2 ∘ f.fn)) (s : VariableSiteAssignment X τ S) {B : Problem S F Unit} (count : B.Countable)
    (cycle : γ.IsCycle B) : Value (fun a => mean q (((𝔓.sheaf s.grid (B.map (copyAlong (s.spot 0)))).shift a).push f h) 0) (𝔓.reading Z (γ.cl Z B) (.inl p)) := by
  obtain ⟨⟨n, adds⟩, m, exact⟩ := (adds_mean (𝔓 := 𝔓) q).push f h one, (eventually_push (𝔓 := 𝔓) f h).exists
  obtain ⟨w, wide, big, same⟩ := ((𝔓.eventually_wide S).and ((eventually_ge_atTop (n + (𝔓.test T.locus).n + m)).and (eventually_presents S.locus 𝔓 n))).exists
  obtain ⟨v, le, model⟩ := ((eventually_ge_atTop w).and (𝔓.eventually_model S.locus w)).exists
  obtain ⟨k, piece⟩ := 𝔓.exists_nonempty_piece_of_isCycle S v
  obtain ⟨N, H, H'⟩ := ((𝔓.eventually_value k n v).and (𝔓.eventually_value k ((𝔓.test S.locus).n + 1) v)).exists
  obtain ⟨⟨P⟩, cycle, eq⟩ := piece s B N count cycle, cycle.cl_copy (X := Z) (s.spot 0)
  rw [← eq, (𝔓.value_reads_sheaf_reading Z s.grid cycle _).unique ((H' P).2 (𝔓.adds_reads _))]
  refine (congrArg _ (sum_congr rfl fun j _ => congrArg (P.c j * ·) ?_)).mp ((H P).2 adds)
  obtain ⟨M⟩ := model (P.basic j).toric
  rw [← wide.reads M (s.odd 𝔓) le ((H P).1 j), ← same M (s.odd 𝔓) (by omega) ((H P).1 j) adds,
    show (M.sheaf _).shift 0 = M.sheaf (s.odd 𝔓) from Sheaf.ext (funext fun D => congrArg M.obj (add_zero D)),
    mean_eq q fun D i => exact one _ _ _ fun j l => M.exact _ (ball_mono (Locus.ball_add (f.ball (by simp) i) (nsmul_unit_mem j)) (by norm_cast; omega))]
  refine .trans (sum_congr rfl fun j _ => congrArg (q.c j * ·) ?_) (e _).symm
  obtain ⟨t, a, l⟩ := (eventually_below ⟨_, q.ball j⟩ (degree_mem 0) rfl).exists
  have eq {a b} (i : T.locus.Below a b) := (((M.sheaf (s.odd 𝔓)).push f h).volume_sub i).trans
    ((M.sheaf (s.odd 𝔓)).volume_sub ⟨f.bounded i.1, f.bounded i.2, congrArg f.deg i.3, fun v => i.4 (f.pt v)⟩).symm
  have x := eq a
  have y := eq (below_const (degree_mem 0) l)
  rw [(isLattice _).volume_degree, show volume _ (f.pull (0, 0)) = 0 from (isLattice _).volume_degree _] at y
  rw [f.pull_eq (D := (0, _)), map_zero] at x
  exact sub_right_injective (x.trans (congrArg (· - _) (by simpa using y.symm)))

omit one in
def linkPush (Q : Grid X S.locus τ) : Link (𝔓.host Unit (Q.map f)) ⟨(𝔓.host Unit Q).space.push f h⟩ := ⟨LinearMap.id (M := Unit → X → E), injective_id (α := Unit → X → E), fun g (v : Unit → X → E) =>
  funext fun i => congrArg (· * v i) (Sample.Over.act (P := Q.sample) (P' := (Q.map f).sample) (p := f) (fun _ _ _ => rfl) g.1).symm, fun t (v : Unit → X → E) => Eq.refl (𝔓.consts (half 0) t • v)⟩

omit one in
theorem sheaf_le (Q : Grid X S.locus τ) [Q.Fits] [(Q.map f).Fits] {B : Problem S F Unit} {C : Problem T F Unit}
    (le : ∀ w ∈ B, ∃ m, (m, w.2) ∈ C ∧ ∀ i : τ, marked m i ≤ (marked w.1 i).comap f.ring) {x} {v : Unit → X → E} (m : v ∈ (𝔓.sheaf (Q.map f) C).obj (x, 0)) :
    v ∈ (𝔓.sheaf Q B).obj (f.deg x, 0) := by
  rw [mem_sheaf] at m ⊢; simp only [integral_degree] at m ⊢
  refine ⟨fun i => ⟨mark_map (by simp) _ (m.1 i).1, (m.1 i).2⟩, fun w i => ?_⟩
  obtain ⟨n, k, l⟩ := le w i
  have mem := m.2 _ k
  dsimp only at mem
  exact mark_map (𝔓 := 𝔓) (Q := Q) (p := f) (I := marked n) (J := marked w.1) l x mem

theorem mean_push (q : T.locus.Probe) (Q : Grid X S.locus τ) [Q.Fits] [(Q.map f).Fits] {B : Problem S F Unit} {C : Problem T F Unit} (b : γ.IsCycle B) (c : γ.IsCycle C)
    (le : ∀ w ∈ B, ∃ m, (m, w.2) ∈ C ∧ ∀ i : τ, marked m i ≤ (marked w.1 i).comap f.ring) (dim : ∀ a, γ.dim B (f.deg a ·) = γ.dim C (a ·)) :
    ∀ᶠ a : ℤ in atTop, mean q (((𝔓.sheaf Q B).shift a).push f h) 0 = mean q (𝔓.sheaf (Q.map f) C) a := by
  obtain ⟨m, exact⟩ := (eventually_push (𝔓 := 𝔓) f h).exists
  obtain ⟨n, adds⟩ : ∃ n, Adds (mean (𝔓 := 𝔓) q) n := ⟨_, adds_mean q⟩
  filter_upwards [𝔓.eventually_good b n, 𝔓.eventually_good c n, eventually_gt_atTop (n : ℤ)] with a b c big
  have deg (a : ℤ) : f.deg a = a := by rw [← zsmul_one, map_zsmul, one, zsmul_one]
  have up {x : T.ι → ℚ} (l : a - n ≤ x) : a - n ≤ f.deg x := by simpa [show f.deg n = n from mod_cast deg n, deg] using f.nonneg (sub_nonneg.2 l)
  have pull (x : T.ι → ℚ) : f.pull (x, 0) = (f.deg x, 0) := rfl
  have pos := sub_pos.2 (show (n : ℚ) < a from mod_cast big)
  have swap {H : 𝔓.Host S.locus} (A : Sheaf H) : (A.shift a).push f h = (A.push f h).shift a := Sheaf.ext (funext fun D => by
    rw [push_obj, shift_obj, shift_obj, push_obj, map_add, pull, deg])
  rw [swap, adds.shift, zero_add]
  refine adds.link (𝔓.linkPush f h Q) (fun x v m => ?_) (c (Q.map f)) (fun x l => exact one _ _ _ fun j _ => ?_) fun x l => ?_
  · rw [push_obj, pull]; exact 𝔓.sheaf_le f Q le m
  · rw [← natCast_zsmul, pull, add_units]; exact b Q _ (le_add_of_le_of_nonneg (up l) (by simp))
  rw [𝔓.rank_sheaf (Q.map f) C fun i => pos.trans_le (l i), ← dim, ← 𝔓.rank_sheaf Q B fun i => pos.trans_le (up l i), Sheaf.rank, Sheaf.rank, push_obj, pull]

end

abbrev _root_.GaussianVarieties.Blocks.Iso.part (σ : T.Iso S) : Part S T := ⟨σ.equiv, σ.factor⟩

theorem natural [Fact (∀ i, S.moving i)] [Fact (∀ i, T.moving i)] {Z Z' : RamanujanBound.Variety Qbar} [Embedded Z S] [Embedded Z' T] (σ : T.Iso S) {B : Problem S F Unit} {c c' a} (count : B.Countable)
    (cycle : γ.IsCycle B) (h : (γ.cl Z B, c) ∈ 𝔓.has Z) (h' : (γ.cl Z' (B.reindex σ), c') ∈ 𝔓.has Z') (b : a ∈ closed T) (z : a ∈ charge T 0) : c (σ.part.isMap.pull a) = c' a := by
  let φ := σ.part.map
  let ψ : Part T S := ⟨σ.equiv.symm, fun i => by simp [← σ.factor]⟩
  have ext {S : Blocks} {v w : S.Var} (p : v.1 = w.1) (q : v.2.1 = w.2.1) : v = w := Sigma.ext p ((Fin.heq_ext_iff (by rw [p])).2 q)
  have onto : Surjective φ.pt := fun v => ⟨ψ.map.pt v, Subtype.ext (funext fun _ => congrArg v.1 (ext (σ.equiv.symm_apply_apply _) rfl))⟩
  obtain _ | _ := isEmpty_or_nonempty S.locus.sphere
  · have := onto.isEmpty
    simp [Subsingleton.elim a 0]
  have deg a : φ.deg a ∘ σ.equiv = a := funext (σ.part.deg_block a)
  have one : φ.deg 1 = 1 := σ.equiv.surjective.injective_comp_right (deg 1)
  have divide : ∃ c > 0, ∀ j, S.locus.Multiple (fun _ => φ.pull .unit) (c • .unit) (φ.ring <| T.locus.seq τ · ·) (S.locus.seq τ j ^ c) := ⟨card T.Var + 2, by simp, fun j => by
    have := φ.multiple (multiple_seq le_rfl ((ψ.map.small (seq_pow (τ := τ) j (card T.Var + 2))).cast ((map_nsmul ..).trans
      (congrArg _ (Prod.ext (funext (σ.equiv.symm.surjective.forall.2 (ψ.deg_block _))) rfl)))))
    rw [map_nsmul] at this; nth_rw 2 [show φ.pull .unit = .unit from Prod.ext one rfl] at this
    refine SumClosed.congr (P := S.locus.Multiple _ _ _) this (.of_forall fun _ => S.locus.surjective.forall (p := fun f => φ.ring (ψ.map.ring f) = f) |>.2 (fun f => ?_) _)
    rw [Part.ring_reduce, Part.ring_reduce, MvPolynomial.rename_rename, show σ.part.var ∘ ψ.var = id from funext fun _ => ext (σ.equiv.apply_symm_apply _) rfl, MvPolynomial.rename_id_apply]⟩
  let s : VariableSiteAssignment _ τ S := ⟨.trans (.prodMap (.sectL _ (Classical.arbitrary _)) (.refl _)) tile, id, surjective_id⟩
  have : (s.grid.map φ).Fits := ⟨Fact.out, by simp [Blocks.dim, ← σ.equiv.sum_comp, σ.factor], Grid.Fits.sees.map onto⟩
  obtain ⟨down, eq⟩ := (cycle.reindex σ).cl_copy (X := Z') (s.spot 0)
  have same {p : S.locus.Probe} {q : T.locus.Probe} e := (𝔓.value_push Z φ one divide (p := p) (q := q) e s count cycle).unique (𝔓.value_reads_sheaf_reading Z' (s.grid.map φ) down (.inl q)) <|
    𝔓.mean_push φ one divide q _ (cycle.cl_copy (X := Z) _).1 down (by rintro _ ⟨w, i, rfl⟩; exact ⟨_, ⟨_, ⟨w, i, rfl⟩, rfl⟩, σ.part.marked (by simp [Blocks.Iso.mark])⟩) fun a => by
      rw [← γ.dim_reindex σ]; congr 1
      exacts [by simp [Problem.reindex, Problem.map, Set.image_image]; rfl, congr(Rat.cast ∘ $(deg a))]
  obtain ⟨p, q, p', q', u, v, e⟩ := exists_computes σ.part.isMap σ.part.analytic b z
  rw [has_computes h u, has_computes h' v, ← eq, same (e · |>.1), same (e · |>.2)]

end Infinite
end Arakelov.Current
