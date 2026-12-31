import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Points
import Gln.GaussianModel.ArthurParameters.Degeneration.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound

theorem two_mul_hodge {k : Type} [Field k] {j} (le : j ≤ w.length) (l : Fin w.length) :
    2 * (∑ b, G.hodge w k j b).1 l = if l < j then ∑ b, G.lineDeg b w[l] else 0 := by
  simp [Prod.fst_sum, Finset.mul_sum, (G.hodge_eq _ le).2 l l.2]

theorem Side.getElem_rotate (S : Side G 𝔊 w) (l) : S.word[S.rotate l] = w[l] := by
  by_cases k : l < S.front.length <;> simp only [rotate, Equiv.coe_fn_mk, k, Fin.getElem_fin, ite_true, ite_false]
  exacts [S.getElem_word_back_length_add k, S.getElem_back (not_lt.1 k)]

namespace Embedding.Moduli
variable [𝔖.Wide] {E : Embedding 𝔖} (M : E.Moduli)

theorem seshadri (S : Side G 𝔊 w) (t) {s c N} (h : (E.sys s).IsHodge S.front.length c N) {x y : M.X.Point} (m : y ∈ M.cover.Z) (l : x ≤ y)
    (no : ∀ c : 𝔖.Site, x ∉ (M.chart S c.γ t).core) :
    ∃ i, M.map.ring (E.form s i).val ∉ x.ideal ∧ ∀ γ j, (M.chart S γ t).Vanishes (N * j) (M.map.ring (E.form s i).val ^ j) := by
  obtain ⟨P, base, h⟩ := Side.Near.exists_seshadri 𝔖 S h
  have value {T : Type} [CommRing T] [Algebra 𝔊.k T] (γ) (v : S.F.cone.Near T) {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {x : S.Near R}
      {a : R →ₐ[𝔊.k] T} (nil e i) :
      (M.twisted S γ t).val v (M.map.ring (E.form s i).val) = Side.power t v _ * a ((E.sys s).val i (x.family 𝔖 γ)) :=
    (Variety.scale_apply _ _ (M.map.map_mem (E.form s i).mem)).trans (congrArg _ ((M.val_map γ (x := x) (a := a) nil e _).trans (congrArg a (E.eval_X ..))))
  obtain ⟨i, m, ne⟩ : ∃ i ∈ P, M.map.ring (E.form s i).val ∉ x.ideal := by
    by_contra! all
    obtain ⟨z, l'⟩ := M.exists_le_pt m
    obtain ⟨g, mem, p⟩ := base z fun i m => by
      rw [← E.eval_X _ ⟨s, i⟩, ← E.constantCoeff_eval, ← germ_eval, ← M.germ_map]
      exact ((M.germ z).coords.mem_pt (M.map.map_mem (E.form s i).mem)).1 (l' (l (all i m)))
    obtain ⟨δ, m, c, q⟩ := 𝔖.exists_site mem
    obtain ⟨z', e⟩ := z.exists_translate (𝔖.lattice.le (inv_mem m))
    obtain ⟨j, h⟩ := h c.γ
    refine no c ((M.twisted S c.γ t).mem_core 𝔊.p (fun x m => M.smooth x (M.cover_I.ge.trans (core_subset m)))
      (M.pt_mem_core t (z := z') (by simpa [e, mul_assoc] using mul_mem q p))
      ((l.trans l').trans (M.pt_eq.2 ⟨_, inv_mem m, fun j _ => by rw [e, inv_mul_cancel]; exact one_mem _⟩).le) (N := j) fun T _ _ v le => ?_)
    obtain ⟨_, π, x, J, e⟩ := S.exists_cover v
    rw [← Ideal.map_pow, e]
    exact (Ideal.map_eq_bot_iff_le_ker _).2 ((h _ x).2 (RingHom.ker (Hull.proj π)) fun i m =>
      ((Side.power t v).val_isUnit _).mul_right_eq_zero.1 ((value _ v (fun _ m => Hull.mem_J.1 (J.le m)) e i).symm.trans (le (all i m))))
  refine ⟨i, ne, fun γ j => ?_⟩
  suffices S.F.cone.B.Approx ((M.chart S γ t).ring (M.map.ring (E.form s i).val ^ j)) (N * j) 1 0 from
    (one_smul ..).symm.trans (this.trans (LinearMap.map_zero _))
  refine (M.twisted S γ t).approx_chart.2 fun T _ _ v z => ?_
  obtain ⟨⟨_, π, x, J, e⟩, _, h⟩ := And.intro (S.exists_cover v) (h γ)
  rw [map_one, one_mul, map_zero, map_pow, value γ v (fun _ m => Hull.mem_J.1 (J.le m)) e i, mul_pow]
  refine mul_eq_zero_of_right _ (z.le ?_)
  rw [e, pow_mul, ← Ideal.map_mapₐ, ← Ideal.map_pow]; exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ ((h _ x).1 i m)) j

structure Atlas (S : Bool → Side G 𝔊 w) where
  L : Bool → M.X.G
  generated (i) : M.X.Generated (L i)
  t : Bool → M.X.G →+ ℤ
  a : Bool → ℕ
  a_pos (i) : 0 < a i
  near (i γ) : (M.chart (S i) γ (t i)).deg (L i) = 0
  far (i γ) : (M.chart (S i) γ (t i)).deg (L !i) = a i • (S i).F.cone.lam
  s : ℝ
  s_pos : 0 < s
  seshadri (i) (x : M.X.Point) : (∃ y ∈ M.cover.Z, x ≤ y) → (∀ c : 𝔖.Site, x ∉ (M.chart (S i) c.γ (t i)).core) →
    ∃ b n : ℕ, 0 < b ∧ s * b ≤ n ∧ ∃ f ∈ M.X.deg (b • L i), f ∉ x.ideal ∧ ∀ c : 𝔖.Site, (M.chart (S i) c.γ (t i)).Vanishes n f

variable {M} in
@[simps] def Atlas.carrier {S} (A : M.Atlas S) : Cut.Carrier M.cover fun i => (S i).F.cone where
  __ := A
  Site _ := 𝔖.Site
  chart {i} c := M.chart (S i) c.γ (A.t i)
  near c := A.near _ c.γ
  far c := A.far _ c.γ
  disjoint _ _ _ ne := Set.disjoint_left.2 fun _ p q =>
    have ⟨_, _, m, p, q⟩ := exists_common q p
    ne (Setup.Site.unique m (by simpa [mul_assoc] using mul_mem q (inv_mem p))).1
  core_subset _ := core_subset
  sheet c := M.sheetAt c.γ
  move_sheet _ _ y m l h := (exists_touches ⟨m, y, h, l⟩).elim fun _ h => move_sheetAt h l
  star _ _ _ _ p q l l' := by
    rw [← move_sheetAt (exists_touches p).choose_spec l, ← move_sheetAt (exists_touches q).choose_spec l']; group
  pair c d := (exists_pair c.γ d.γ).imp fun _ h x m => h x _ _ (exists_touches m.1).choose_spec (exists_touches ⟨m.1.1, m.2⟩).choose_spec

theorem exists_atlas {D : List C.Node} {𝔖 : Setup G 𝔊 (D ++ D.reverse)} [𝔖.Wide] {E : Embedding 𝔖} (M : E.Moduli) (ne : D ≠ []) {ξ} (h : G.Contracts ξ) {K : ℕ}
    (hodge : ∀ i, ∃ s c N, 0 < c ∧ c ≤ K * N ∧ (E.sys s).IsHodge (sides 𝔊 D h i).front.length c N) :
    ∃ A : M.Atlas (sides 𝔊 D h), ∀ i, A.a i / A.s ≤ 2 * K * (bif i then 1 else 𝔊.q : ℕ) := by
  choose s c N pos le hodge using hodge
  have q := 𝔊.F₀.one_lt_q; have := pos false; have := pos true; have len := List.length_pos_iff.2 ne
  have : 0 < K := Nat.pos_of_mul_pos_right ((pos true).trans_le (le true))
  have differ : s false ≠ s true := fun e => by
    have p (l) := ((hodge false).weight l).symm.trans (e ▸ (hodge true).weight l)
    have a := p ⟨0, by simp [len]⟩; have b := p ⟨D.length, by simp [len]⟩
    simp [sides, len, (G.sum_lineDeg_pos _).ne'] at a
    simp [sides, len, a, (G.sum_lineDeg_pos _).ne', (pos true).ne', q.ne'] at b
  obtain ⟨e, inv⟩ : ∃ e : M.X.G →+ E.τ → ℤ, ∀ g, e (M.map.deg g) = g :=
    ⟨(AddEquiv.ofBijective _ M.bijective).symm.toAddMonoidHom, (AddEquiv.ofBijective _ M.bijective).symm_apply_apply⟩
  let L (i) := (𝔊.q * c !i) • M.map.deg (Pi.single (s i) 1 : E.τ → ℤ)
  let t (i) : M.X.G →+ ℤ := (∑ j, (2 * c j * bif j && !i then 𝔊.q else 1) • Pi.evalAddMonoidHom (fun _ => ℤ) (s j)).comp e
  have deg (i j γ) : (M.chart (sides 𝔊 D h i) γ (t i)).deg (L j) =
      (if j = i then 0 else 2 * c false * c true * (𝔊.q - 1) * bif i then 1 else 𝔊.q) • (sides 𝔊 D h i).F.cone.lam := funext fun l => by
    have ht : t i (L j) = (𝔊.q * c !j) * (2 * c j * bif j && !i then 𝔊.q else 1 : ℕ) := by
      simp only [L, map_nsmul]
      simp only [t, AddMonoidHom.comp_apply, inv]
      cases i <;> cases j <;> simp [differ, differ.symm]
    have node := (sides 𝔊 D h i).getElem_rotate ((sides 𝔊 D h i).rotate.symm l)
    simp only [Equiv.apply_symm_apply] at node
    have θ := two_mul_hodge (G := G) (k := 𝔊.k) le_rfl l
    have lam := two_mul_hodge (G := G) (k := 𝔊.k) (sides 𝔊 D h i).F.len_le l
    rw [ite_eq_left l.2] at θ
    rw [chart_deg, ht, map_nsmul, weight_deg, weight_single, Pi.smul_apply, (hodge j).weight, ← node, ← θ]
    rw [← θ, ← mul_ite_zero, mul_right_inj' two_ne_zero] at lam
    change _ + _ * ((if l < (sides 𝔊 D h i).F.len then (sides 𝔊 D h i).F.q else 1 : ℤ) * (∑ b, G.hodge _ 𝔊.k _ b).1 l) =
      (_ : ℕ) • (sides 𝔊 D h i).F.q • (∑ b, G.hodge _ 𝔊.k _ b).1 l
    rw [lam]
    generalize (∑ b, G.hodge (sides 𝔊 D h i).word 𝔊.k (sides 𝔊 D h i).word.length b).1 l = d
    have lt : l < D.length + D.length := l.2.trans_eq (by cases i <;> simp [sides, half])
    by_cases k : l < D.length <;> cases i <;> cases j <;>
      simp [sides, half, Side.rotate, k, lt, show l - D.length < D.length by omega, show l - D.length < D.length + D.length by omega, Nat.cast_sub q.le] <;> ring
  refine ⟨⟨L, fun i x => nsmul_mem ?_ _, t, fun i => 2 * c false * c true * (𝔊.q - 1) * bif i then 1 else 𝔊.q,
    fun i => by have := Nat.sub_pos_of_lt q; cases i <;> dsimp only [cond] <;> positivity, by simp [deg], by simp [deg], 𝔊.q * c false * c true / K, by positivity,
    fun i x ⟨y, m, l⟩ no => ?_⟩, fun i => ?_⟩
  · obtain ⟨a, m, no⟩ := Variety.generated_spaces 𝔊.k _ (g := Pi.single (s i) 1) (fun _ => by rw [Pi.single_apply]; positivity) (M.map.pt x)
    exact ⟨_, M.map.map_mem m, mt (M.map.mem_pt m).2 no⟩
  · obtain ⟨j, no, z⟩ := M.seshadri _ _ (hodge i) m l no
    refine ⟨1, N i * (𝔊.q * c !i), one_pos, ?_, _ ^ (𝔊.q * c !i), (one_nsmul (L i)).symm ▸ M.X.pow_mem (M.map.map_mem (E.form _ j).mem) _,
      mt (x.isPrime.mem_of_pow_mem _) no, fun c => z _ _⟩
    rw [Nat.cast_one, mul_one, div_le_iff₀ (by positivity)]
    norm_cast
    convert Nat.mul_le_mul_left (𝔊.q * c !i) (le i) using 1 <;> cases i <;> dsimp only [not] <;> ring
  · dsimp only
    rw [div_le_iff₀ (by positivity)]
    grw [Nat.sub_le]
    push_cast; field_simp; rfl

end Embedding.Moduli
end ArthurParameters.Carrier
