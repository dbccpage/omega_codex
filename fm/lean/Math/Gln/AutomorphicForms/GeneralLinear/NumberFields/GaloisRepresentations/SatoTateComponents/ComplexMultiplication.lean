import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open Automorphic (IsChar isChar_one_iff)
open scoped Classical commutatorElement

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace Mult
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} {f : Γ → ℂ}

theorem exists_lin (h : IsChar 1 f) : ∃ c : Γ →ₜ* Circle, ∀ g, f g = c g :=
  have ⟨c, u, m⟩ := isChar_one_iff.1 h
  ⟨⟨.mk' (fun g => ⟨f g, mem_sphere_zero_iff_norm.2 (u g)⟩) fun g h => Subtype.ext (m g h), c.subtype_mk _⟩, fun _ => rfl⟩

theorem isChar_sum (c : Fin d → Γ →ₜ* Circle) : IsChar d fun g => ∑ a, (c a g : ℂ) := by
  induction d with
  | zero => exact ⟨1, continuous_const, fun _ => one_mem _, by simp⟩
  | succ d ih =>
    exact ((ih fun a => c a.castSucc).add (isChar_one_iff (χ := fun g => c (.last d) g).2
      ⟨continuous_subtype_val.comp (c _).continuous, by simp, by simp⟩)).of_eq rfl fun g => by simp [Fin.sum_univ_castSucc]

theorem exists_sum (cm : ∀ x y : Γ, Commute x y) (h : IsChar d f) : ∃ c : Fin d → Γ →ₜ* Circle, ∀ g, f g = ∑ a, (c a g : ℂ) := by
  refine Automorphic.Curve.char_induction (P := fun d f => ∃ c : Fin d → Γ →ₜ* Circle, ∀ g, f g = ∑ a, (c a g : ℂ)) h ⟨1, by simp⟩
    (fun _ _ ⟨c, e⟩ ⟨c', e'⟩ => ⟨Fin.append c c', fun g => by simp [Fin.sum_univ_add, e, e']⟩) fun ρ c w s => ?_
  choose z e using fun x => s (ρ x) fun y => (cm x y).map ρ
  have z0 x : ρ x 0 0 = z x := by simp [e]
  have m x y : z (x * y) = z x * z y := by rw [← z0, map_mul, e, e]; simp [mul_comm]
  obtain ⟨l, k⟩ := exists_lin (f := z) (isChar_one_iff.2 ⟨(c.matrix_elem 0 0).congr z0, fun x => by
    have := m x x⁻¹
    rw [mul_inv_cancel, ← z0, ← z0 x⁻¹, map_one, w, star_apply, z0, one_apply_eq, Complex.star_def, Complex.mul_conj'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this.symm), m⟩)
  exact ⟨fun _ => l, fun g => by simp [e, k, mul_comm]⟩

theorem roots_eq {ρ : Rep Γ d} {c : Fin d → Γ →ₜ* Circle} (h : ∀ g, (ρ g).1.trace = ∑ a, (c a g : ℂ)) (g : Γ) :
    (ρ g).1.charpoly.roots = Finset.univ.val.map fun a => (c a g : ℂ) :=
  Mod.ps_inj fun j => (uni_pow _ j).trans (by rw [← map_pow, h]; simp [FunctorialLifts₂.ps, List.sum_ofFn])

theorem exists_line (c : Γ →ₜ* Circle) : ∃ ρ : Rep Γ 1, ∀ g, (ρ g).1.charpoly.roots = {(c g : ℂ)} :=
  (ST.exists_rep (isChar_sum fun _ => c)).imp fun _ e => roots_eq e

theorem ex_sum {X : Type} [Fintype X] (k : X → ℤ) (z : X → ℂ) (ζ : ℂ) : ∏ b, LanglandsGroupStatements.ex (z b) ζ ^ k b = LanglandsGroupStatements.ex (∑ b, k b * z b) ζ := by
  simp only [LanglandsGroupStatements.ex, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 1
  simp [Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end Mult
open Mult

theorem s_mult (a : St_ann) (h : ForLabels fun Λ ι => St_hodge Λ ι) : St_mult := by
  intro t K _ _ L _ _ Θ Z N ι hE hA hι Λ J _ n α σ D φ S
  obtain ⟨R, A, P⟩ := MainTheorems₃.parametric t (MainTheorems₃.potential t)
  refine ⟨fun E _ _ _ χ ⟨wa, ab⟩ x y => ?_, fun cm => ?_⟩
  · obtain ⟨Λ', c, res, le⟩ := S.ext E
    have := (Main.Top.numberFieldPlaces_residueCard_holds E).2.1
    have lin b : ∃ l : Λ'.group →ₜ* Circle, ∀ᶠ v in cofinite, ∀ w, Λ'.IsFrob v w → χ b v = l w := by
      obtain ⟨d, ρ, k⟩ := LFunctionPoles₂.s_rep (Λ := Λ') hA _ (((P.covers E).2.1 L Θ hE _).2 (wa b))
      obtain ⟨_, rfl : 1 = d⟩ := k.card.exists
      exact (exists_lin (ModelCorollaries.Statement.isChar_mat ρ)).imp fun l e => k.mono fun v k w f => by rw [← e, LFunctionPoles₂.trace_eq_sum, k.2 w f, Multiset.sum_singleton]
    choose l e using lin
    obtain ⟨u, hu⟩ := le x.2
    obtain ⟨w, hw⟩ := le y.2
    have k : (φ.comp c).1 ⁅u, w⁆ = 1 := Subtype.ext (funext fun i => (S.val _ i).trans (ST.eq_one_of_trace _ (by
      refine (ModelCorollaries.Statement.chebotarev (ModelCorollaries.Statement.isChar_mat ((σ i).comp c)) (isChar_sum fun b => l ⟨i, b⟩) ?_ _).trans (by simp [commutatorElement_def])
      filter_upwards [res _ _ _ (S.cor i), ab, eventually_all.2 e] with v r s e w f
      rw [LFunctionPoles₂.trace_eq_sum, r.2 w f, s i]
      exact Finset.sum_congr rfl fun b _ => e _ w f)))
    rw [map_commutatorElement, hu, hw, commutatorElement_eq_one_iff_mul_comm] at k
    exact Subtype.ext k
  obtain ⟨Λ', c, res, eq⟩ := S.top
  let r i : Rep (connectedComponentOfOne D.G) (n i) := ⟨.mk' (fun y => y.1.1 i) fun _ _ => rfl, (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  choose l e using fun i => exists_sum cm (ModelCorollaries.Statement.isChar_mat (r i))
  let C : connectedComponentOfOne D.G →ₜ* ((Σ i, Fin (n i)) → Circle) :=
    ⟨.mk' (fun y b => l b.1 b.2 y) fun _ _ => funext fun _ => map_mul .., continuous_pi fun _ => map_continuous _⟩
  let ψ : Λ'.group →ₜ* connectedComponentOfOne D.G := ⟨(φ.comp c).1.codRestrict _ fun w => eq.le ⟨w, rfl⟩, (φ.comp c).continuous.subtype_mk _⟩
  choose ρ hρ using fun b : Σ i, Fin (n i) => exists_line ((l b.1 b.2).comp ψ)
  choose β hβ using fun b => ModelCorollaries.Statement.exists_corresponds (ρ b)
  have cor b : Corresponds Λ' (ρ b) fun v => {(β b v).sum} := (hβ b).mono fun v k => ⟨k.1, fun w f => by simp only [← k.2 w f, hρ, Multiset.sum_singleton]⟩
  have wa b := ((P.covers D.M).2.1 L Θ hE _).1 (cor b).represents
  choose Y hY _ using fun b => ((MainTheorems₃.analytic t).systems D.M).full _ (wa b)
  choose z hz _ using fun b => (Main.Top.exact_transfers_aux_one D.M).2.2.1 _ _ (hY b).2
  obtain ⟨p, hp, gen⟩ := h D.M hE hA hι Λ' ((P.covers D.M).2.2.1 hE hA hι Λ').1
  have val b τ ζ := (hρ b _).symm.trans (hp _ _ _ _ (cor b) (hz b) τ ζ)
  choose z hz' using fun b τ => Multiset.card_eq_one.1 ((Multiset.card_map ..).symm.trans (congrArg _ (val b τ 0)).symm)
  obtain rfl := funext₂ hz'
  have : CompactSpace (connectedComponentOfOne D.G) := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  refine ⟨_, z, C, ⟨wa, ?_⟩, hz, (injective_iff_map_eq_one C).2 fun y k => Subtype.ext (Subtype.ext (funext fun i => ST.eq_one_of_trace _ ((e i y).trans ?_))),
    fun y i => roots_eq (e i) y, (a _ C.1.range (isCompact_range C.continuous).isClosed).symm.trans (congrArg cutOut (Set.ext fun k => ?_))⟩
  · filter_upwards [eventually_all.2 fun i => res _ _ _ (S.cor i), eventually_all.2 cor] with v s k i
    obtain ⟨w, f⟩ := (s i).1
    rw [← (s i).2 w f, show (σ i).comp c w = r i (ψ w) from (S.val _ i).symm, roots_eq (e i)]
    exact Multiset.map_congr rfl fun b _ => Multiset.singleton_inj.1 ((hρ ⟨i, b⟩ w).symm.trans ((k _).2 w f))
  · simp [show ∀ b, l i b y = 1 from fun b => congrFun k ⟨i, b⟩]
  let m : connectedComponentOfOne D.G →* Circle := .mk' (fun y => ∏ b, C y b ^ k b) (by simp [mul_zpow, Finset.prod_mul_distrib])
  have hm τ ζ : m (ψ (p τ (.ofAdd ζ))) = LanglandsGroupStatements.ex (∑ b, k b * z b τ) ζ := by
    rw [← ex_sum]
    exact (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun b _ => (Circle.coe_zpow ..).trans (congrArg (· ^ k b) (Multiset.singleton_inj.1 (val b τ ζ))))
  have e0 ζ : LanglandsGroupStatements.ex 0 ζ = 1 := by simp [LanglandsGroupStatements.ex]
  refine ⟨fun q τ => s_ex.inj (funext fun ζ => by rw [← hm, e0]; exact congrArg _ (q _ ⟨_, rfl⟩)), ?_⟩
  rintro q _ ⟨y, rfl⟩
  have := fun i => GaussianFoundations.Lie.IsLie.unitaryGroup (n := Fin (n i)) (K := ℂ)
  have : GaussianFoundations.Lie.IsLie (ST.UnitaryGroupProduct₂ n) := .pi
  have := GaussianFoundations.Lie.IsLie.subgroup D.G
  have := GaussianFoundations.Lie.IsLie.subgroup (connectedComponentOfOne D.G)
  have top := (gen _ ψ fun y => (eq.ge y.2).imp fun _ => Subtype.ext).trans (GaussianFoundations.Lie.component_eq_top.2 (isConnected_iff_connectedSpace.1 isConnected_connectedComponent))
  refine top.ge.trans (Subgroup.topologicalClosure_minimal (t := m.ker) _ (Subgroup.normalClosure_le_normal (Set.iUnion_subset fun τ => ?_))
    (isClosed_eq (continuous_finsetProd _ fun b _ => (l b.1 b.2).continuous.zpow _) continuous_const)) (Subgroup.mem_top y)
  rintro _ ⟨ζ, rfl⟩
  exact Subtype.ext ((hm τ ζ).trans (q τ ▸ e0 _))

end GeneralLinearForms.Link.SatoTateComponents
