import Gln.GaussianModel.AllRanks.Laplacian.LelongComparison
import Gln.GaussianModel.AllRanks.Laplacian.Main
import Gln.GaussianModel.AllRanks.Laplacian.WeilFunctions.KernelZeroLattice

noncomputable section
namespace Grand.FunField
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology Laplace Setting FunField.System MeasureTheory
open Maass (Profile)

variable {E : Type} [VField E] {n : ℕ} {F : FunField (lin E) (FarGroup n)} {S S' : F.System} {a a' b b' : 𝒪 E} {m D δ : ℝ}

theorem System.Full.le (f : S.Full a) : ran (a : E) ≤ S.N := (f 1 one_pos).elim fun _ z => (Emb.le_iff F.emb.toEmb).1 z.le

theorem System.Full.eventually_deg_sub_le_cap_trap (f : S.Full a) {U} (o : IsOpen U) (h : ∀ x ∉ U, S.OntoAt a x) (p : 0 < δ) : ∀ᶠ k in atTop, S.deg - δ ≤ (cap f.le k).trap U := by
  obtain ⟨D, z⟩ := f _ (half_pos p)
  obtain ⟨τ, q, l⟩ := exists_pos_mul_lt (half_pos p) D
  filter_upwards [(tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually (S.eventually_exponent_le f.le o.isClosed_compl h q)] with k e
  exact le_trans (by linarith) ((sub_le_cap_innerMass f.le k z q).trans (CappedLatticeSystems.Weight.capturedWeight_mono _ fun x i => by_contra fun n => (e x n).not_ge i))

variable [NeZero n] [F.Line]

variable (F) in
def torsion (ψ : Profile (FarGroup n)) : C(F.Space, ℝ) →L[ℝ] ℝ :=
  have i (g : C(F.Space, ℝ)) : Integrable fun u => ψ u * g (F.point (F.tor u)).space :=
    (ψ.continuous.mul (g.continuous.comp F.continuous_tor)).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
  LinearMap.mkContinuous ⟨⟨fun g => ∫ u, ψ u * g (F.point (F.tor u)).space, by simp [mul_add, integral_add, i]⟩,
    by simp [mul_left_comm (ψ _), integral_const_mul]⟩ (∫ u, ψ u) fun g =>
      (norm_integral_le_of_norm_le (i (.const _ ‖g‖)) (.of_forall fun u => by
        rw [norm_mul, Real.norm_of_nonneg (ψ.nonneg u)]; exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (ψ.nonneg u))).trans_eq (integral_mul_const ‖g‖ _)

theorem torsion_apply (ψ g) : F.torsion ψ g = ∫ u, ψ u * g (F.point (F.tor u)).space := rfl

variable [HasPure E] [F.Closed] {L : C(F.Space, ℝ) →L[ℝ] ℝ} {U : Ultrafilter ℕ} (top : U.1 ≤ atTop)

theorem exponent_mem (l : ran (a : E) ≤ S.N) {η : ℝ} (p : 0 ≤ η) : S.exponent a η ∈ F.laplacian.D ∧ ‖F.laplacian.Δ (S.exponent a η)‖ ≤ 2 * S.deg := by
  suffices F.cappedLattices.Deg (S.exponent a η) S.deg from ⟨⟨_, this⟩, norm_Δ (Ω := setting F) this⟩
  obtain rfl | p := p.eq_or_lt
  · convert (CappedLatticeSystems.deg_const (W := F.cappedLattices) 0).mono S.deg_nonneg; ext x; simp [S.exponent_eq x le_rfl]
  exact CappedLatticeSystems.deg_fn (CappedLatticeSystems.Weight.basic_deg (W := F.cappedLattices) ⟨S, a, η, l, p⟩).le

include top

theorem le_limit (l : ran (a : E) ≤ S.N) (f : S.Full a') (f' : S'.Full b') (z : S'.Zeros (ran (b : E)) m D) (le : ∀ s x, S'.tail b s x ≤ S.tail a s x)
    {g : C(F.Space, ℝ)} (g0 : ∀ x, 0 ≤ g x) (one : ∀ x, g x < 1 → S'.OntoAt b x) (zero : ∀ x, 0 < g x → S.OntoAt a' x) {O} (o : IsOpen O)
    (inside : ∀ x ∈ closure O, S.OntoAt a x) (outside : ∀ x ∉ O, S'.OntoAt b' x) {r}
    (t : Tendsto (fun k => (setting F).Δ ((cap l k).fn - (cap f.le k).fn) g) U (𝓝 r)) : m ≤ r := by
  have lb := (Emb.le_iff F.emb.toEmb).1 z.le
  refine le_of_forall_pos_le_add fun η η0 => ?_
  have : Continuous fun τ => τ * (D + 1 + S'.deg + 6 * S.deg + 2 * (‖g‖ + τ)) := by fun_prop
  obtain ⟨τ, τ0, small⟩ := ((this.tendsto' 0 0 (by simp)).eventually_le_const η0).exists_gt
  obtain ⟨j, tr⟩ := (f'.eventually_deg_sub_le_cap_trap o outside (mul_pos τ0 τ0)).exists
  have up := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  refine sub_le_iff_le_add.1 (ge_of_tendsto t (top ?_))
  filter_upwards [f.eventually_deg_sub_le_cap_trap (isOpen_lt g.continuous (continuous_const (y := τ))) (fun x h => zero x (τ0.trans_le (not_lt.1 h))) τ0,
    up.eventually (S.eventually_exponent_le l isClosed_closure inside (mul_pos τ0 τ0)), (up.const_mul_atTop (mul_pos τ0 τ0)).eventually_ge_atTop (j + 1),
    up.eventually (S'.eventually_exponent_le lb (isClosed_le g.continuous (continuous_const (y := 1 - τ))) (fun x h => one x (by linarith [h.out]))
      (mul_pos τ0 τ0))] with k tu low big low'
  have t0 : 0 < τ * (k + 1) := by positivity
  refine le_trans ?_ (le_Δ_of_le (Ω := setting F) (u := cap l k) (u' := cap f.le k) (v := cap lb k) (v' := cap f'.le j) (M := τ⁻¹) (δ := τ * τ) rfl rfl t0 τ0.le
    (by positivity) (fun x => ⟨cap_nonneg .., ?_⟩) (fun x => ⟨cap_nonneg .., by linarith [cap_le f'.le j x]⟩)
    (fun x => by rw [inv_mul_cancel_left₀ τ0.ne']; exact cap_le l k x) (fun x => ?_) (sub_le_cap_innerMass lb k z τ0)
    (by rw [cap_deg]; exact tr.trans (CappedLatticeSystems.Weight.capturedWeight_mono _ fun x h => (low x (subset_closure h)).le.trans_eq (by ring)))
    (by rw [cap_deg]; exact tu.trans (CappedLatticeSystems.Weight.capturedWeight_mono _ fun x h => h.out.le)))
  · rw [cap_deg, cap_deg, inv_mul_cancel_left₀ τ0.ne']; linarith
  · rw [cap_fn, cap_fn, S.exponent_eq x (by positivity), S'.exponent_eq x (by positivity)]
    exact intervalIntegral.integral_mono (by positivity) (S'.antitone_tail x b).intervalIntegrable (S.antitone_tail x a).intervalIntegrable (le · x)
  obtain h | h := le_total (g x) (1 - τ)
  exacts [min_le_of_left_le ((low' x h).le.trans (by nlinarith [g0 x])), min_le_of_right_le (by nlinarith)]

theorem torsion_le_limit {c : Cell F} {ψ e} (s : c.Spans a) (s' : (c.other ψ e).Spans a') (one : c.α.mass = 1)
    (t : ∀ g, Tendsto (fun k => (setting F).Δ ((cap s.le k).fn - (cap s'.le k).fn) g) U (𝓝 (L g))) :
    ∀ g : C(F.Space, ℝ), (∀ x, 0 ≤ g x) → (∀ x ∈ (c.other ψ e).zeros, g x = 0) → F.torsion (Sections.cross c.ψ c.α) g ≤ L g := by
  refine le_of_layers fun g h g0 z unit big => ?_
  let X := Sections.cross c.ψ c.α
  let φ : Profile (FarGroup n) := .ofFun (fun u => X u * h (F.point (F.tor u)).space) (fun _ => mul_nonneg (X.nonneg _) (unit _).1)
    (X.continuous.mul (h.continuous.comp F.continuous_tor)) X.hasCompactSupport.mul_right
  refine le_of_forall_pos_le_add fun η η0 => ?_
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt η0 (L g + 1)
  have sub : tsupport φ ⊆ {u | 1 ≤ g (F.point (F.tor u)).space} :=
    closure_minimal (fun u m => big _ ((unit _).1.lt_of_ne' (right_ne_zero_of_mul m))) (isClosed_le continuous_const (g.continuous.comp F.continuous_tor))
  obtain ⟨S, b, b', D, zb, f, le, onto, Z, cZ, j, out⟩ := c.exists_part s (φ := φ) (fun u => mul_le_of_le_one_right (X.nonneg u) (unit _).2)
    (isOpen_lt (continuous_const (y := 1)) (((1 + ε) • g).continuous.comp F.continuous_tor))
    (fun u m => one_lt_mul_of_lt_of_le (lt_add_of_pos_right 1 ε0) (sub m)) ε0
  obtain ⟨O, o, inside, away⟩ := normal_exists_closure_subset cZ c.isClosed_zeros.isOpen_compl j.subset_compl_right
  have := le_limit top (S := c.sys) (g := (1 + ε) • g) s.le s'.full f zb le (fun x => mul_nonneg (by positivity) (g0 x))
    (fun x l => onto x (by rintro ⟨u, m, rfl⟩; exact l.not_gt m)) (fun x l => s'.onto fun m => by simp [z x m] at l) o
    (fun x m => s.onto (away m)) (fun x m => out x fun i => m (inside i)) (t _)
  rw [one, div_one, map_smul, smul_eq_mul, show φ.mass = F.torsion X h from φ.mass_eq_integral] at this
  linarith

omit top

theorem tendsto_of_disjoint {c : Cell F} {ψ e} (s : c.Spans a) (s' : (c.other ψ e).Spans a') (one : c.α.mass = 1) (one' : c.ψ.mass = 1)
    (j : Disjoint c.poles (c.other ψ e).poles) (g) : Tendsto (fun k => (setting F).Δ ((cap s.le k).fn - (cap s'.le k).fn) g) atTop
      (𝓝 (F.torsion (Sections.cross c.ψ c.α) g - F.torsion (Sections.cross ψ c.α) g)) := by
  refine (tendsto_iff_ultrafilter ..).2 fun U top => ?_
  have b (k) := norm_Δ (Ω := setting F) (CappedLatticeSystems.deg_sub (u := cap s.le k) (w := cap s'.le k) (d := 1) rfl (by simp [Cell.sys, deg_cell_eq, c.width, one']))
  obtain ⟨_, ⟨L, le, rfl⟩, t⟩ := (ContinuousLinearMap.isCompact_image_coe_closedBall (0 : C(F.Space, ℝ) →L[ℝ] ℝ) (2 * 1)).ultrafilter_le_nhds'
    (U.map fun k => ⇑((setting F).Δ ((cap s.le k).fn - (cap s'.le k).fn))) (mem_map.2 (univ_mem' fun k => ⟨_, mem_closedBall_zero_iff.2 (b k), rfl⟩))
  replace t := tendsto_pi_nhds.1 t
  have supp (c : Cell F) (g h : C(F.Space, ℝ)) (e : EqOn g h c.zeros) : F.torsion (Sections.cross c.ψ c.α) g = F.torsion (Sections.cross c.ψ c.α) h := by
    refine integral_congr_ae (.of_forall fun u => mul_eq_mul_left_iff.2 (or_iff_not_imp_left.2 fun n => ?_))
    exact integral_eq_zero_of_ae (.of_forall fun _ => by_contra fun k => n (e ⟨u, Sections.mem_of_cross _ _ k, rfl⟩))
  rw [← eq_of_parts (L := L) c.isClosed_zeros (c.other ψ e).isClosed_zeros (Cell.disjoint_zeros j) ((mem_closedBall_zero_iff.1 le).trans_eq (mul_one 2))
    (by simp [torsion_apply, ← Maass.Divisor.mass_eq_integral, one, one']) (by simp [torsion_apply, ← Maass.Divisor.mass_eq_integral, one, one', e])
    (supp c) (ν := F.torsion (Sections.cross ψ c.α)) (supp (c.other ψ e)) (torsion_le_limit top s s' one t)
    (torsion_le_limit top (L := -L) (ψ := c.ψ) (e := e.symm) s' s one fun g => (t g).neg.congr fun k => by simp; rfl)]
  exact t g

theorem tendsto_quotient {T : Maass.Frame F.K (FarGroup n) F.P} {ψ ψ' β : Profile (FarGroup n)} (m : T ∈ F.var.frames) (p l) (w : T.width = 2)
    (mψ : ψ.mass = 1) (mψ' : ψ'.mass = 1) (mβ : β.mass = 1) (s : F.emb (ran (a : E)) = T.K (ψ.about 0)) (s' : F.emb (ran (a' : E)) = T.K (ψ'.about 0)) (g) :
    Tendsto (fun k : ℕ => F.laplacian.Δ ((cell m (ψ := β) p l).exponent a k - (cell m p l).exponent a' k) g) atTop
      (𝓝 (∫ u, ((∫ y, ψ (y * u) * β y) - ∫ y, ψ' (y * u) * β y) * g (F.point (F.tor u)).space)) := by
  let c : Cell F := ⟨T, ψ, β, m, p, by linarith⟩
  let c' : Cell F := ⟨T, ψ', β, m, p, by linarith⟩
  obtain ⟨φ, e, j⟩ := c.exists_far (c.isCompact_poles.union c'.isCompact_poles)
  rw [disjoint_union_right] at j
  have i (ψ : Profile (FarGroup n)) : Integrable fun u => ψ u * g (F.point (F.tor u)).space :=
    (ψ.continuous.mul (g.continuous.comp F.continuous_tor)).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
  have := (tendsto_of_disjoint (c := c) s ((c.other φ e).emb_lattice 0) mβ mψ j.1.symm g).sub
    (tendsto_of_disjoint (c := c') (ψ := φ) (e := e.trans (mψ.trans mψ'.symm)) s' ((c.other φ e).emb_lattice 0) mβ mψ' j.2.symm g)
  rw [sub_sub_sub_cancel_right, torsion_apply, torsion_apply, ← integral_sub (i _) (i _)] at this
  simp only [← sub_mul] at this
  exact (tendsto_add_atTop_iff_nat 1).1 (this.congr fun k => by
    simp only [laplacian_Δ, map_sub, _root_.sub_apply, Nat.cast_succ]; exact sub_sub_sub_cancel_right ..)

end Grand.FunField
