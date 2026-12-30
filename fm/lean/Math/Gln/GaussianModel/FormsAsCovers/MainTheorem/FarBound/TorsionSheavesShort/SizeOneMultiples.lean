import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.HilbertPolynomial

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Summit.Transport (IsFine HasModulus)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {p : Deg H} {K s w : ℝ} {ω : ℝ → ℝ} {𝒵 : Set (P → ℝ)}

theorem exists_plain_multiple (h : IsPlain M) (p : 0 < w) : ∃ N, IsMultiple w M N ∧ IsPlain N := by
  have := h.space
  obtain ⟨m, l⟩ := exists_nat_ge w
  have each (a) : IsOver (total fun _ : Fin m => M) a := by
    obtain ⟨n, f, z, k⟩ := h.isOver a
    let e := Fintype.equivFin (Fin m × Fin n)
    refine ⟨_, .pi fun i => .proj (e.symm i).2 ∘ₗ f ∘ₗ .proj (φ := fun _ => M.obj a) (e.symm i).1, ?_, fun c v => funext fun i => congrFun ((congrArg f (act_total (M := fun _ => M) _ v _)).trans (k c _)) _⟩
    refine nonpos_iff_eq_zero.1 ((Rk.mono (X' := .pi .univ fun _ => f.ker) (fun v m j _ => funext fun l => ?_) Submodule.pi_univ_bot.le).trans_eq ?_)
    exacts [by simpa using congrFun m (e (j, l)), (Rk.pi ..).trans (by simp [z])]
  obtain ⟨N, k, space, lies⟩ := Over.exists_multiple (each · |>.finite) (div_nonneg p.le m.cast_nonneg) (div_le_one_of_le₀ l m.cast_nonneg)
  refine ⟨N, fun α β _ _ a b x => ?_, space, fun a => lies a (each a)⟩
  suffices blockRank (total fun _ : Fin m => M) a b x = m * blockRank M a b x by rw [k, this, ← mul_assoc, div_mul_cancel₀ _ (p.trans_le l).ne']
  let e {ι : Type} (M : ι → ModuleCat.{0} Y.Cᵐᵒᵖ) : (∀ i, Fin m → M i) ≃ₗ[Y.Cᵐᵒᵖ] Fin m → ∀ i, M i :=
    ⟨⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Function.swap, fun _ => rfl, fun _ => rfl⟩
  have same : (e (M.obj <| b ·)).toLinearMap ∘ₗ Model.block (total fun _ : Fin m => M) a b x = (.piMap fun _ : Fin m => Model.block M a b x) ∘ₗ (e (M.obj <| a ·)).toLinearMap :=
    LinearMap.ext fun v => funext₂ fun k j => (congrFun (LinearMap.sum_apply _ _ v) k).trans <| (Finset.sum_apply ..).trans <|
      .trans (Finset.sum_congr rfl fun i _ => by exact act_total (M := fun _ => M) (x j i) (v i) k) (LinearMap.sum_apply ..).symm
  rw [blockRank, ← Rk.map_eq (f := (e (M.obj <| b ·)).toLinearMap) (e _).injective, ← LinearMap.range_comp, same, LinearEquiv.range_comp, Submodule.map_bot,
    show (LinearMap.piMap fun _ : Fin m => Model.block M a b x).range = .pi .univ fun _ => (Model.block M a b x).range from SetLike.ext' (Set.range_piMap fun _ : Fin m => Model.block M a b x),
    ← Submodule.pi_univ_bot, Rk.pi]
  simp [blockRank]

theorem IsDeep.times (h : IsDeep p (26 * K) ω 𝒵 M s) (am : IsAmple (Y.all.rich H) p) (z : 0 < K) (m : IsMultiple w M N) (i : 0 < w) (o : IsPlain N) :
    IsDeep p K (w * ω ·) 𝒵 N (w * s) where
  plain := o
  thick a ε q := (h.thick a _ (div_pos q i)).imp fun _ => .imp_right (·.mono fun _ k θ j t x y => le_of_eq_of_le (by
    rw [loss_eq (h.finite _) (h.finite _), loss_eq (o.isOver _).finite (o.isOver _).finite, m.dim, m.dim, m.reach]; ring) ((le_div_iff₀' i).1 (k θ j t x y)))
  firm a ε q := (h.firm a _ (div_pos q i)).mono fun _ k => (m.kernels i.le k).mono (mul_div_cancel₀ _ i.ne').le
  exact _ k := ⟨k.axes, rfl, Transport.Same.left, fun _ x y => have := o.space; Transport.Frame.isExactAt_of_defect x y fun a near => by
    have e := h.exact
    rw [show (26 * K) • p = (2 : ℝ) • (13 : ℝ) • K • p by module] at e
    replace e := ENNReal.ofReal_eq_zero.1 ((Transport.Frame.gap_eq k.axes h.finite a).1.symm.trans (e.defect ((am.smul z).smul (by simp)) h.finite near))
    refine (Transport.Frame.gap_eq k.axes (o.isOver · |>.finite) a).1.trans (ENNReal.ofReal_eq_zero.2 ?_)
    simp only [Transport.Frame.gap, m.dim, m _ _ _] at e ⊢; nlinarith [i.le]⟩
  size := by simpa only [m.dim, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left h.size i.le
  kernels n l θ k := m.kernels i.le (h.kernels n l θ k)
  kills v k n a b x y e := by rw [m.reach, (h.mono am (K := K) (by linarith)).kills v k n a b x y e, mul_zero]

variable (X) in
theorem exists_size_one [NeZero d] (K : ℝ) : ∀ᶠ K' : ℝ in atTop, ∀ {ω}, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ {Y : X.Over} {H} {p : Deg H} {𝒵 s} {E : Y.Cx H}, X.IsBig H →
    IsAmple (Y.all.rich H) p → (∀ z ∈ 𝒵, 0 ≤ z) → 0 < s → IsFine 𝒵 (K' • p) E → HasModulus p ω s E →
      ∃ F : Y.Cx H, IsFine 𝒵 (K • p) F ∧ HasModulus p (modulus d ω 1) 1 F ∧ E.obj.chi = s • F.obj.chi := by
  obtain ⟨J, more, wide⟩ := exists_ge_ge K (d + 1)
  have J0 : 0 < J := lt_of_lt_of_le (by positivity) wide
  refine (exists_deep X (K := 26 * (2 * J)) (by positivity)).mono fun K' deep ω lim Y H p 𝒵 s E big am nonneg pos fine mod => ?_
  obtain ⟨M, deep, same, -⟩ := deep big am fine mod lim
  obtain ⟨N, m, plain⟩ := exists_plain_multiple deep.plain (inv_pos.2 pos)
  replace deep := deep.times am (by positivity) m (inv_pos.2 pos) plain
  simp only [inv_mul_cancel_left₀ pos.ne', inv_mul_cancel₀ pos.ne'] at deep
  obtain ⟨L, few, thin⟩ := deep.rounding am wide
  have thick : Transport.IsThick L.cx := (Transport.isThick_iff am).2
    (squeeze_zero' (.of_forall fun _ => Transport.thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) thin) (tendsto_modulus lim d 1))
  refine ⟨L.cx, IsFine.of_subset (h := J • p) ⟨L.regular fun _ => id, thick, L.isOver (fun a _ => plain.isOver a) fun z k a x b y =>
    deep.kills z k (nonneg z k) a b (Dom.of_le am.nef x (by linarith)) (Dom.of_le am.nef y (by linarith))⟩ fun _ x => x.of_le am.nef more, ⟨few, by simpa using thin⟩, ?_⟩
  exact congr(⇑$(Transport.polyFun_ext_range (am.smul J0) (p := Grand.GradedComplexes.hilbert E) (q := s • Grand.GradedComplexes.hilbert L.cx) fun a x => show E.obj.chi a = s * L.cx.obj.chi a by
    rw [show L.cx.obj.chi a = dim N a from L.chi_eq x, m.dim, mul_inv_cancel_left₀ pos.ne', same a (In.mono (K := J) ⟨x.1, x.2⟩ am.nef (by linarith))]))

end FormsAsCovers.Summit.Robustness.Covers
