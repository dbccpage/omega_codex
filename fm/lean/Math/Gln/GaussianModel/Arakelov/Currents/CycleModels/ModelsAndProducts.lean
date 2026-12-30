import Gln.GaussianModel.Arakelov.Currents.CycleModels.ClosedFormFunctional
import Gln.GaussianModel.Varieties.CycleClasses.Main
import Gln.GaussianModel.Varieties.Product.IsomorphicProblems

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Fintype (card)
variable {F R E X α : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Fintype α] [moves : Fact (∀ i, S.moving i)] [moves' : Fact (∀ i, T.moving i)] {v w N : ℕ} [IsHard (lin R)] [AlgClosed R]

instance instFactForallEqBoolMovingProdTrue : Fact (∀ i, (S.prod T).moving i) := ⟨Sum.rec moves.out moves'.out⟩

theorem exists_copy (e : Site ↪ Site) {x : F} {U} (h : Lies U x) : ∃ (V : _) (g : Sym), V ⊆ U ∧ Lies V x ∧ V.EqOn g e ∧ copyAlong e x = g • x :=
  let ⟨V, l, c, h⟩ := h.exists_countable; let ⟨g, k⟩ := Site.exists_extend c e.injective.injOn; ⟨V, g, l, h, k, RamanujanBound.copyAlong_eq h k⟩

theorem lies_copy (e : Site ↪ Site) {x : F} {U} (h : Lies U x) : Lies (e '' U) (copyAlong e x) :=
  let ⟨_, g, l, h, k, eq⟩ := exists_copy e h; eq ▸ (h.image g).mono (k.image_eq.trans_subset (Set.image_mono l))

open MvPolynomial in
theorem marked_le (p : S.locus.Map T.locus) (g : T.Var → S.Poly Qbar) (d : (T.ι → ℤ) →+ S.ι → ℤ) (hom : ∀ t, g t ∈ S.forms Qbar (d (Pi.single t.1 1)))
    (val : ∀ t, p.ring (T.locus.reduce (.X t)) = complexify S (g t)) {m : T.Mark} {m' : S.Mark} (i : τ) (mem : ∀ a, ∀ f ∈ T.forms Qbar a,
      f ∈ m.ideal (T.units (τ.N i)) ⊔ T.ideal Qbar → aeval g f ∈ m'.ideal (S.units (τ.N i)) ⊔ S.ideal Qbar) : marked m i ≤ (marked m' i).comap p.ring :=
  have e : p.ring.toRingHom.comp (complexify T) = (complexify S).comp (aeval g).toRingHom :=
    ringHom_ext (by simp [complexify, -Blocks.locus_reduce]) (by simpa [complexify, -Blocks.locus_reduce] using val)
  Ideal.span_le.2 <| Set.image_subset_iff.2 fun f ⟨⟨a, h⟩, k⟩ => Ideal.subset_span
    ⟨_, ⟨⟨d a, (S.space Qbar).aeval_mem d hom h⟩, Ideal.mem_quotient_iff_mem_sup.2 (mem a f h (Ideal.mem_quotient_iff_mem_sup.1 k))⟩, (RingHom.congr_fun e f).symm⟩

open MvPolynomial in
theorem Part.marked (p : Part S T) {m : T.Mark} {m' : S.Mark} (h : ∀ j, HEq (m' (p.block j)) (m j)) (i : τ) : marked m i ≤ (marked m' i).comap p.map.ring := by
  refine marked_le _ (.X ∘ p.var) (Fintype.linearCombination ℤ fun j => Pi.single (p.block j) (1 : ℤ)).toAddMonoidHom
    (fun t => by simpa using! isWeightedHomogeneous_X Qbar (fun s : S.Var => Pi.single (M := fun _ => ℤ) s.1 1) (p.var t))
    (fun _ => (p.ring_reduce _).trans (by simp [complexify])) i fun _ f _ k => sup_le (c := Ideal.comap (aeval (R := Qbar) (MvPolynomial.X ∘ p.var))
      (m'.ideal (S.units (τ.N i)) ⊔ S.ideal Qbar)) (iSup_le fun j => ?_) (Ideal.span_le.2 ?_) k
  · refine Ideal.map_le_iff_le_comap.2 fun f k => Ideal.mem_sup_left (Ideal.mem_iSup_of_mem (p.block j) ?_)
    suffices ∀ P (e : S.factor (p.block j) = P) (n : P.Mark), HEq (m' (p.block j)) n → ∀ f ∈ n.ideal (τ.N i), rename (fun s => (⟨p.block j, s.cast (by rw [e])⟩ : S.Var)) f ∈
        ((m' (p.block j)).ideal (τ.N i)).map (rename (⟨p.block j, ·⟩)) by
      simpa only [← rename_eq_aeval, rename_rename, Blocks.units, moves.out, ite_true] using! this _ (p.factor j) _ (h j) f (by simpa [Blocks.units, moves'.out] using k)
    rintro _ rfl _ ⟨⟩ f; exact Ideal.mem_map_of_mem _
  exact Set.iUnion_subset fun i => Set.image_subset_iff.2 fun f m => Ideal.mem_sup_right <| Ideal.subset_span <| Set.mem_iUnion_of_mem (p.block i) <|
    (p.transport (fun P x => aeval x '' P.eqs) (MvPolynomial.X (R := Qbar)) i).le ⟨f, m, .symm ((comp_aeval_apply _ ((aeval (R := Qbar) _).restrictScalars ℤ) f).trans (by simp))⟩

variable (γ) in
def HasZeroDefect (a : ℤ) (B : Problem S F α) : Prop := ∀ b ≥ fun _ => (a : ℝ), γ.defect B b = 0

theorem HasZeroDefect.isCycle {a} {B : Problem S F α} (h : HasZeroDefect γ a B) : γ.IsCycle B := eventually_atTop.2 ⟨_, h⟩

theorem HasZeroDefect.copy {a} {B : Problem S F α} (h : HasZeroDefect γ a B) (e) : HasZeroDefect γ a (B.map (copyAlong e)) := fun b l => (γ.defect_along ..).trans (h b l)

variable (X τ S) in
structure VariableSiteAssignment where
  sites : Fin 3 × Site ↪ Site
  var : X → ℕ × ∀ i : τ, (Fin S.dim → Fin (τ.N i)) → S.locus.sphere
  onto : Surjective var

namespace VariableSiteAssignment
variable (s : VariableSiteAssignment X τ S) (t : VariableSiteAssignment X τ T) (𝔓 : Infinite τ γ E)

abbrev spot (k : Fin 3) : Site ↪ Site := .trans (.sectR k _) s.sites

abbrev grid := Current.grid τ S ((s.spot 2).trans (half 1))

abbrev sample := (s.grid.comap (s.var · |>.2)).sample

def region : Region X := ⟨𝔓.owner ⁻¹' (half 1 '' .range s.sites), fun c => not_countable <| Set.countable_univ_iff.1 <|
  ((c.image 𝔓.owner).preimage ((s.spot 0).trans (half 1)).injective).mono fun _ _ => (𝔓.fibre _).2.imp fun _ (e : _ = _) => ⟨⟨_, ⟨_, rfl⟩, e.symm⟩, e⟩, (s.var · = s.var ·)⟩

theorem odd : 𝔓.Odd (s.region 𝔓) := (disjoint_half.mono_right (Set.image_subset_range ..)).preimage _

structure Apart : Prop where
  sites (a b) : s.sites a ≠ t.sites b
  mix (x y) : ∃ z, s.var z = s.var x ∧ t.var z = t.var y

variable {s t} in
theorem Apart.region (h : s.Apart t) : (s.region 𝔓).Apart (t.region 𝔓) := ⟨(Set.disjoint_image_of_injective (half 1).injective (Set.disjoint_range_iff.2 h.1)).preimage _, h.2⟩

end VariableSiteAssignment

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E) [Theta.Multipliers R]

theorem fixed_sheaf (Q : Grid X S.locus τ) [Q.Fits] {W : Problem S F α} {e : Site ↪ Site} (h : W.LiesOn (Set.range e)ᶜ) : 𝔓.Fixed (e.trans (half 1)) (𝔓.sheaf Q W).obj :=
  fixed_sol fun w a => (lies_copy _ (h _ w.2 a)).mono (by simp [Set.subset_def])

theorem off (e : Site ↪ Site) : Disjoint (Set.range (e.trans (half 1))) (.range (half 0)) := disjoint_half.symm.mono_left (Set.range_comp_subset_range e (half 1))

variable (S) in
structure EnumeratedLinearBundle where
  K : GaussianVarieties.Heart.Bundle R (card S.Var)
  linear : Theta.IsLinear K
  code : ℕ → K.cx.V 1
  onto : Surjective code

variable (k : EnumeratedLinearBundle (R := R) S) (s : VariableSiteAssignment X τ S) (B : Problem S F Unit)

theorem lies_spot {e : Site ↪ Site} (h : ∀ a b, e a ≠ s.sites (0, b)) : (B.map (copyAlong (s.spot 0))).LiesOn (Set.range e)ᶜ :=
  Set.forall_mem_image.2 fun _ _ _ => (RamanujanBound.lies_copyAlong ..).mono (Set.disjoint_range_iff.2 h).subset_compl_left

abbrev seated := Sheaf.theta (𝔓.fixed_sheaf s.grid (lies_spot s B (e := s.spot 1) (by simp))) (off _) unimodular_axes.mem k.K

abbrev EnumeratedLinearBundle.map (x : X) := (k.code (s.var x).1, (), (s.var x).2)

theorem EnumeratedLinearBundle.surjective : Surjective (k.map s) := (k.onto.prodMap (Equiv.punitProd _).symm.surjective).comp s.onto

variable (v) in
structure Basic (o : ℤ) where
  M : ℚ → Submodule (𝒪 E)ᵐᵒᵖ ((𝔓.host Unit s.grid).pi (k.K.cx.V 1)).M
  toric : 𝔓.IsToric s.sample (s.region 𝔓) v fun t => (M t).map (spread (k.map s))
  le (t : ℚ) : M t ≤ (𝔓.seated k s B).obj (o + t • 1, 0)
  rank (t : ℚ) : |t| ≤ v → Rk (M t) ⊥ = .ofReal ((𝔓.seated k s B).rank (o + t • 1))

variable {𝔓 k s B} in
abbrev Basic.lat {o} (b : 𝔓.Basic v k s B o) (t) := (b.M t).map (spread (k.map s))

variable {𝔓 k s B} in
theorem Basic.rk {o} (b : 𝔓.Basic v k s B o) {t : ℚ} (l : |t| ≤ v) : Rk (b.lat t) ⊥ = .ofReal ((𝔓.seated k s B).rank (o + t • 1)) := by
  have := Rk.map_eq (spread_injective (E := E) (k.surjective s)) (b.M t) ⊥
  rw [Submodule.map_bot] at this; exact this.trans (b.rank t l)

variable {B} in
theorem good_sheaf_of_hasZeroDefect {a : ℤ} (h : HasZeroDefect γ a B) (l : S.room + 2 ≤ a) : (𝔓.sheaf s.grid (B.map (copyAlong (s.spot 0)))).Good a :=
  𝔓.good (fun _ => show (S.room + 2 : ℚ) ≤ a from mod_cast l) fun _ l => h.copy _ _ fun i => by simpa using Rat.cast_mono (K := ℝ) (l i)

variable (v N) in
structure Piece where
  o : ℤ
  big : S.room + 2 ≤ o - N
  regular : HasZeroDefect γ (o - N) B
  c : Fin (card S.Var + 1) → ℝ
  undoes : Undoes k.K o c
  basic (j : Fin (card S.Var + 1)) : 𝔓.Basic v k s B (o + j)

variable (S v) in
theorem exists_nonempty_piece_of_isCycle : ∃ k, ∀ {X} (s : VariableSiteAssignment X τ S) B N, B.Countable → γ.IsCycle B → Nonempty (𝔓.Piece v N k s B) := by
  obtain ⟨K, n, lin, H⟩ := 𝔓.exists_pure S.locus v
  have := nonempty_rows lin
  obtain ⟨code, onto⟩ := exists_surjective_nat (K.cx.V 1)
  let k : EnumeratedLinearBundle S := ⟨K, lin, code, onto⟩
  refine ⟨k, fun s B N count cycle => ?_⟩
  obtain ⟨b, zero⟩ := eventually_atTop.1 cycle
  obtain ⟨a, two, l⟩ := ((eventually_ge_atTop (S.room + 2 : ℤ)).and (eventually_all.2 fun i => eventually_ge_atTop ⌈b i⌉)).exists
  have reg {o : ℤ} (le : a ≤ o) : HasZeroDefect γ o B := fun _ h => zero _ fun i => (Int.ceil_le.1 ((l i).trans le)).trans (h i)
  obtain ⟨c, undoes⟩ := exists_undoes lin (a + N + n + v)
  refine ⟨_, by omega, reg (by omega), c, undoes, fun j => Classical.choice ?_⟩
  have : Countable (B.map (copyAlong (s.spot 0))) := (count.image _).to_subtype
  obtain ⟨M, toric, h⟩ := H (Q := s.grid) (U := s.region 𝔓) (e := (s.spot 1).trans (half 1)) (fun w : B.map (copyAlong (s.spot 0)) => marked w.1.1) (c := fun w => copyAlong (half 1) ∘ w.1.2)
    (a + N + n + v + j : ℤ) Grid.Fits.sees (k.surjective s) (fun _ _ (e : _ = _) => by simp only [EnumeratedLinearBundle.map, e]) (Set.preimage_mono (by simp [Set.subset_def])) (Set.preimage_mono (by simp [Set.subset_def]))
    (lies_pi.2 fun ⟨_, w, _, e⟩ => lies_pi.2 fun i => 𝔓.coef_lie (lies_copy _ (by subst e; exact (RamanujanBound.lies_copyAlong ..).mono (Set.range_comp_subset_range _ s.sites))))
    fun w i => (lies_copy _ (lies_spot s B (e := s.spot 1) (by simp) _ w.2 i)).mono (by simp [Set.subset_def])
  have e (o : ℤ) (t : ℚ) := congr($(theta_obj (𝔓.fixed_sheaf s.grid (lies_spot s B (e := s.spot 1) (by simp))) (off _) unimodular_axes.mem K)
    $(show ((o + t • 1, 0) : MetrisedLineBundle S.Var S.ι) = (o + t) • MetrisedLineBundle.unit by ext <;> simp))
  refine ⟨M, toric, fun t => (h t).1.trans (e ..).ge, fun t l => ?_⟩
  rw [Sheaf.rank, ENNReal.ofReal_toReal (Sheaf.rk_ne_top _ le_rfl _), e]
  have sum := Rk.add_of_le (h t).1 bot_le
  rw [(h t).2 l fun i m => ?_, zero_add] at sum
  · exact sum
  rw [ray_eq]; exact 𝔓.good_sheaf_of_hasZeroDefect s (reg le_rfl) two _ fun _ => by qify at m; simp; linarith [abs_le.1 l, abs_le.1 m, N.cast_nonneg (α := ℚ), j.1.cast_nonneg (α := ℚ)]

variable (S w) in
structure Wide : Prop where
  radius : radius S.Var (card S.Var) ≤ w
  reads {X U L} {v : ℕ} {P : Sample X S.locus τ} (N : 𝔓.Model P U w L) (o) {H : 𝔓.Host S.locus} {T : Sheaf H} {a} : w ≤ v → Presents a v T P L →
    ∀ i, read (volume (N.mod o)) (Locus.rank (N.mod o)) i = 𝔓.reads i T a

variable (S) in
theorem eventually_wide : ∀ᶠ w in atTop, 𝔓.Wide S w := by
  filter_upwards [eventually_ge_atTop (radius S.Var _), eventually_gt_atTop (𝔓.test S.locus).n, eventually_presents S.locus 𝔓 ((𝔓.test S.locus).n + 1)] with w l lt H
  refine ⟨l, fun N o _ _ _ le h i => .trans ?_ (H N o (by omega) h (𝔓.adds_reads i))⟩
  obtain p | t := i
  · exact (mean_eq (S := N.sheaf o) p fun D m => N.exact D (ball_le m lt.le)).symm
  · rw [reads, Sum.elim_inr, zero_add]; exact congrArg ENNReal.toReal (Rk.top_bot_subtype _)

variable [IsHard (lin F)] [AlgClosed F] [γ.HasSections] (Z Z' : RamanujanBound.Variety Qbar) [Embedded Z S] [Embedded Z' T]

variable (S) in
abbrev _root_.Arakelov.Current.pair {u ρ} (h : S.locus.IsVolume u ρ) : volumes S := ⟨_, Submodule.subset_span ⟨u, ρ, h, rfl⟩⟩

theorem mem_has {x} (y : volumes S) (h : ∀ i, 𝔓.reading Z x i = y.1.1 i) : (x, y.1.2) ∈ 𝔓.has Z := Set.mem_of_eq_of_mem (s := volumes S) (y := y.1) (Prod.ext (funext h) rfl) y.2

theorem eventually_value (n v) : ∀ᶠ N in atTop, ∀ {X} {s : VariableSiteAssignment X τ S} {B} (p : 𝔓.Piece v N k s B), (∀ j : Fin (card S.Var + 1), Presents (p.o + j : ℤ) v (𝔓.seated k s B) s.sample (p.basic j).lat) ∧
    ∀ {φ}, Adds φ n → Value (fun a => φ (𝔓.sheaf s.grid (B.map (copyAlong (s.spot 0)))) a) (∑ j, p.c j * φ (𝔓.seated k s B) (p.o + j : ℤ)) := by
  obtain ⟨m, H⟩ := (eventually_theta 𝔓 S.locus k.linear).exists
  filter_upwards [eventually_ge_atTop (v + m + (card S.Var + 3) + n)] with N big X s B p
  have good {a : ℤ} (l : p.o - N ≤ a) {b : S.ι → ℚ} (e : a = b) := (𝔓.good_sheaf_of_hasZeroDefect s p.regular p.big).mono (b := b) (e ▸ Int.cast_mono l)
  have H := @H _ _ _ (𝔓.fixed_sheaf s.grid (lies_spot s B (e := s.spot 1) (by simp))) (off _) _ _ unimodular_axes
  refine ⟨fun j => ⟨(H (a := (p.o + j : ℤ)) (adds_rank.mono v.zero_le) (good (a := p.o + j - v - m) (by omega) (by simp))).1,
    ⟨spread (k.map s), spread_injective (k.surjective s), fun _ _ => rfl, fun _ _ => rfl⟩, fun t => ⟨Submodule.map_mono ((p.basic j).le t), (p.basic j).rk⟩⟩, fun {φ} h => ?_⟩
  convert p.undoes.value k.linear (h.recurs (a := 0) (o := p.o - (card S.Var + 3)) unimodular_axes (good (a := p.o - (card S.Var + 3) - n) (by omega) (by simp))) using 3 with _ j
  · simp
  · exact (H (a := (p.o + j : ℤ)) h (good (a := p.o + j - n - m) (by omega) (by simp))).2.trans (by simp [mix])

theorem eventually_piece (wide : 𝔓.Wide S w) (le : w ≤ v) : ∀ᶠ N in atTop, ∀ {X} {s : VariableSiteAssignment X τ S} {B} (p : 𝔓.Piece v N k s B) (M : ∀ j, 𝔓.Model s.sample (s.region 𝔓) w (p.basic j).lat),
    (γ.cl Z B, ∑ j, p.c j • current ((M j).isVolume (s.odd 𝔓) wide.radius)) ∈ 𝔓.has Z := by
  filter_upwards [𝔓.eventually_value k ((𝔓.test S.locus).n + 1) v] with N H X s B p M
  obtain ⟨cycle, eq⟩ := p.regular.isCycle.cl_copy (X := Z) (s.spot 0)
  simpa [Prod.snd_sum] using 𝔓.mem_has Z (x := γ.cl Z B) (∑ j, p.c j • pair S ((M j).isVolume (s.odd 𝔓) wide.radius)) fun i => by
    rw [← eq, (𝔓.value_reads_sheaf_reading Z s.grid cycle i).unique ((H p).2 (𝔓.adds_reads i))]
    simp only [Submodule.coe_sum, Prod.fst_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg (p.c j * ·) (wide.reads (M j) (s.odd 𝔓) le ((H p).1 j) i).symm

end Infinite
end Arakelov.Current
