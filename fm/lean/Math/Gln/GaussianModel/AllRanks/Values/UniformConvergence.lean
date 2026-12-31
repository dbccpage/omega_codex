import Gln.GaussianModel.AllRanks.Values.LocalIntegrability
import Gln.GaussianModel.AllRanks.Weight.Points.Line

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory Value
open Maass (HaarGroup Profile Divisor IsBox thin Points)
open scoped ENNReal

variable {E L E' P P' : Type} [VField E] [VField L] [VField E'] {G : HaarGroup} [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {α β ψ : Profile G}

def Value.IntegrablyTransversal {k : Lin} [Tensor k] (C : Maass.Curve k G P) (S : k.Sub Unit → k.Sub Unit → k.Sub Unit → Prop) (o : P) (T : Maass.Frame k G P)
    (ψ β : Profile G) (O : Set G) : Prop := ∃ T' ∈ C.frames, ∃ T'' ∈ C.frames, ∃ σ σ' γ : Profile G,
  Disjoint T.sites T'.sites ∧ Disjoint T'.sites T''.sites ∧ T'.unit * T'.width = 1 ∧ β.mass < T'.width ∧ σ'.mass < T''.width ∧ 0 < γ 1 ∧ tsupport σ' ⊆ O ∧
    S (T.K (ψ.about o)) (T.D T' β) (T'.K (σ.about o)) ∧ S (T'.K (σ.about o)) (T'.D T'' γ) (T''.K (σ'.about o))

theorem Value.emb_D {k Ω : Lin} [Tensor k] [Complete k] [Tensor Ω] [Complete Ω] {C : Maass.Curve k G P} {C' : Maass.Curve Ω G P'} [C.IsAdditive]
    [C'.IsAdditive] (e : C.Ext C') {T T'} (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ) :
    (e.frame T).D (e.frame T') ψ = e.emb (T.D T' ψ) := by
  refine eq_of_le_of_rk_le ?_ ?_
  · rw [← Maass.Frame.D_map, Maass.Frame.le_D]
    exact fun A B b => (Maass.Frame.D_le_box _ _ (b.push e.pt e.injective)).trans (by simp [Maass.Frame.box, e.K_push, e.K_zero, m, m'])
  · rw [Maass.Curve.IsAdditive.rk_D (e.mem m) (e.mem m') (by rwa [e.sites_eq m, e.sites_eq m'])]
    simp [Maass.Curve.IsAdditive.rk_D m m' d, e.width_eq, e.unit_eq, m, m']

namespace FunField
variable [NoncompactSpace G] [Divisible G] {F : FunField (lin L) G} [F.Line] {T : Maass.Frame F.K G F.P}

theorem VPoint.K_not_le (y : F.VPoint E') (m : T ∈ F.var.frames) (w : ψ.mass < T.width) (h : ∀ g ∈ tsupport ψ, (F.point (F.tor g)).space ≠ y.space) :
    ∀ᶠ α in thin G, ¬y.pt (T.K (ψ.about 0)) ≤ y.K T α := by
  have n : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ tsupport ψ, (F.point (F.tor (u⁻¹ * g))).space ≠ y.space :=
    ψ.hasCompactSupport.eventually_forall_of_forall_eventually fun g m =>
      (F.continuous_tor.comp (continuous_fst.inv.mul continuous_snd)).continuousAt.eventually_ne (by simpa using h g m)
  filter_upwards [Maass.thin_support n, Maass.thin_mass_pos] with α s p l
  have k {g u} (a : 0 < ψ g) (b : 0 < α u) : ¬F.var.Moves (u⁻¹ * g) ((F.point 0).push y.hom).pp y.pp := fun e =>
    s (subset_tsupport α b.ne') g (subset_tsupport ψ a.ne') <| .symm <| (y.space_eq_iff rfl).2 fun ι _ B => (e ι B (F.field B)).trans <| by
      refine (y.pt_emb _).symm.trans ?_
      simp [-VPoint.pt_emb, -tor_mul, F.var.val_tr _ _ (F.field B)]
  have := F.var.rk_inf_K m (σ := F.constEmb (linEmb y.hom.toOpHom)) (y := ![((F.point 0).push y.hom).pp, y.pp]) (Fin.forall_fin_two.2 ⟨((F.point 0).push y.hom).extends, y.extends⟩) (ψ := ![ψ, α]) <| by
    simp only [Pairwise, Fin.forall_fin_two]
    refine ⟨⟨by simp, fun _ g u => k⟩, fun _ u g b a e => k a b fun ι _ B f => .symm ((e ι _ (F.field _)).trans ?_), by simp⟩
    simp [F.var.tr_tr _ _ f, mul_assoc, F.var.tr_one f]
  have e : ((F.point 0).push y.hom).pp (T.K (ψ.about F.var.pt)) = y.pt (T.K (ψ.about 0)) :=
    (y.pt_emb _).symm.trans (by rw [emb_point, F.var.val_K _ m]; rfl)
  rw [← y.extends.eq (F.var.const_K_zero m), Finset.univ_fin2, Finset.inf_insert, Finset.inf_singleton, Matrix.cons_val_zero, Matrix.cons_val_zero, e] at this
  change rk (y.pt _ ⊓ (_ ⊓ y.K T α)) = _ at this
  rw [inf_of_le_left l, inf_of_le_right (y.pt.mono (T.K_le _)), y.pt.rk_eq, T.rk_K, mul_right_inj' T.unit_pos.ne'] at this
  exact (max_lt (sub_lt_self _ p) (sub_pos.2 w)).ne' (by simpa [w.le, sub_sub] using this)

section
variable (m : T ∈ F.var.frames) (p : 0 < β.mass) (l : β.mass ≤ T.width) (u : T.unit * T.width = 1) {a : 𝒪 L} (i : a * a = a)
include u i

theorem exponent_shift (y : F.VPoint E') (g) {η : ℝ} (z : 0 ≤ η) : (cell m p l).exponent a η (F.shift (F.tor g) y.space) =
    (∫ s in 0..η, gap s (y.K T (β.about g)) (y.pt (F.emb (ran (a : L))))) / (T.unit * β.mass) := by
  rw [System.exponent_eq _ _ z, ← intervalIntegral.integral_div, ← Aut.space_point]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have := T.unit_pos
  rw [System.tail_space, cell_unit, VPoint.K, y.gap_emb a.v_nonneg (congrArg 𝒪.val i), T.rk_K_of_le (by simpa), mul_sub, u, sub_sub_cancel, sub_div,
    Divisor.mass_about, Divisor.mass_about, div_self (by positivity), Divisor.about_about, Translates.smul_eq, add_comm]
  simp [F.affine_K m]

end

variable {C : Maass.Curve (lin E) G P} [C.IsAdditive] {e : C.Ext F.curve} {φ : E →ᵥ L} {o : P} {T : Maass.Frame (lin E) G P} {O : Set G}

theorem cauchy_exponent (z : e.pt o = 0) (fr : ∀ T ∈ C.frames, e.frame T ∈ F.var.frames) (he : ∀ X : (lin E).Sub Unit, e.emb X = F.emb (linEmb φ.toOpHom X))
    (m : T ∈ C.frames) (u : T.unit * T.width = 1) (w : ψ.mass + β.mass = T.width) (p l) {a : 𝒪 L} (i : a * a = a)
    (r : ran (a : L) = linEmb φ.toOpHom (T.K (ψ.about o))) (b : IntegrablyTransversal C Spans o T ψ β O) {x} (h : ∀ g ∈ O, (F.point (F.tor g)).space ≠ x) :
    letI W (k : ℕ) := (cell (fr T m) (ψ := β) p l).exponent a k
    ∃ α : Profile G, 0 < α 1 ∧ ∀ ε > 0, ∃ k, ∀ᶠ y in 𝓝 x, ∀ j ≥ k, ∫ g, α g * (W j - W k) (F.shift (F.tor g) y) ≤ ε := by
  obtain ⟨T', m', T'', m'', σ, σ', γ, d, d', u', w', w'', γ0, sub, S, S'⟩ := b
  rw [← e.sites_eq m, ← e.sites_eq m'] at d
  rw [← e.sites_eq m', ← e.sites_eq m''] at d'
  have on {T} (m : T ∈ C.frames) (A) : On (e.frame T).sites (linEmb φ.toOpHom (T.K A)) := e.sites_eq m ▸ (linEmb _).on (T.on_K A)
  obtain ⟨α, α1, lα, wα⟩ : ∃ α : Profile G, 0 < α 1 ∧ α ≤ γ.lower (γ 1 / 2) ∧ α.mass + β.mass ≤ T'.width := by
    obtain ⟨t, t0, l⟩ := exists_pos_mul_lt (sub_pos.2 w') (γ.lower (γ 1 / 2)).mass
    refine ⟨min t 1 • γ.lower (γ 1 / 2), by simp [t0, γ0], Divisor.le_def.2 fun g => mul_le_of_le_one_left (Divisor.nonneg ..) (by simp), ?_⟩
    grw [Divisor.mass_smul, min_le_left, max_eq_left t0.le]
    exacts [by linarith, by simp]
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  obtain ⟨α', n, box⟩ := ((y.K_not_le (fr _ m'') (e.width_eq m'' ▸ w'') fun g k => h g (sub k)).and (Divisor.thin_isBox (P := F.P) γ (half_pos γ0))).exists
  have t := y.tendsto_excess d' (on m' _) (on m'' _) (S'.map φ) (by rw [emb_D e m' m'' (by rwa [← e.sites_eq m', ← e.sites_eq m'']), he])
    (A := α.about F.var.pt) (fun y x a b => have l := Divisor.about_mono lα F.var.pt y; le_trans (add_le_add l le_rfl) (box _ y x (a.trans_le l) b))
    (by rwa [← he, ← e.K_about m'', z])
  obtain ⟨q, c, f⟩ := S.map φ
  refine ⟨α, α1, fun ε ε0 => ?_⟩
  have := T.unit_pos; have := T'.unit_pos
  have η : 0 < ENNReal.ofReal (T'.unit * (ε * (T.unit * β.mass))) / 2 := ENNReal.half_pos (by positivity)
  obtain ⟨k, k₁, k₂⟩ := (tendsto_natCast_atTop_atTop.eventually ((t.eventually_lt_const η).curry.and
    (((tendsto_poleAt_atBot f).comp tendsto_neg_atTop_atBot).eventually_le_const η))).exists
  refine ⟨k + k, k₁.mono fun x lt j le => ?_⟩
  obtain ⟨_, _, x, rfl⟩ := x.exists_point
  rw [x.excess_space] at lt
  obtain ⟨g, s, n⟩ := exists_splitting k.cast_nonneg lt.ne_top
  replace c := c.map x.hom
  simp only [← x.pt_emb] at c
  rw [← he (T.D T' β), ← emb_D e m m' (by rwa [← e.sites_eq m, ← e.sites_eq m'])] at c
  have U : (e.frame T).unit * (e.frame T).width = 1 := by rwa [e.unit_eq m, e.width_eq m]
  simp only [ContinuousMap.sub_apply, exponent_shift (fr T m) p l U i x _ (Nat.cast_nonneg _), ← sub_div, ← mul_div_assoc, integral_div,
    intervalIntegral.integral_interval_sub_left (antitone_gap ..).intervalIntegrable (antitone_gap ..).intervalIntegrable, r, e.unit_eq m]
  rw [div_le_iff₀ (by positivity)]
  refine x.integral_gap_le (e.mem m) (e.mem m') d U (by rwa [e.unit_eq m', e.width_eq m']) (x.on_emb (on m _))
    (by simp [T.rk_K, ← w, e.unit_eq m]) (e.width_eq m' ▸ wα) (c.splitting s) (Nat.cast_nonneg _) (Nat.cast_le.2 le) (by positivity) ?_
  rw [Nat.cast_add, neg_add, e.unit_eq m']
  exact (poleAt_mul_le ..).trans ((add_le_add (by simpa using k₂) (n.trans lt.le)).trans_eq (ENNReal.add_halves _))

end FunField
end Grand
