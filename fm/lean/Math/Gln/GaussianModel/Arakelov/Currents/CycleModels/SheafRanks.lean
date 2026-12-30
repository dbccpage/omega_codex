import Gln.GaussianModel.Arakelov.Currents.CycleModels.SectionCoordinates
import Gln.GaussianModel.Arakelov.Digits.EtaleCharts
import Gln.GaussianModel.Arakelov.Lattices.Volume.MonomialBasis
import Gln.GaussianModel.Varieties.Product.IsomorphicProblems
import Gln.GaussianModel.Varieties.WeilCohomology.GraphScaling
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus Matrix
open QuaternionForms (VField 𝒪 Rk img Saturated)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded)
open Fintype (card)
open GaussianCohomology (mrank rdim mrank_add_le)
open RamanujanBound (moduleLength)
open RankTwoForms.Planes (Adm)
variable {F R E X α M : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S : Blocks} [Nonempty S.ι]
  [Fintype α] {a : S.ι → ℚ} [AddCommGroup M] [Module Eᵐᵒᵖ M]

theorem rank_eq_mlen (Z : Submodule Eᵐᵒᵖ M) (s : Saturated (⊥ : Submodule Eᵐᵒᵖ M)) : Rk Z ⊥ = moduleLength Eᵐᵒᵖ Z := by
  suffices ∀ Z : Submodule Eᵐᵒᵖ M, Z.FG → Rk Z ⊥ = QuaternionForms.Gauge.ofBig _ Z ⊥ from QuaternionForms.Gauge.ofBig_bot Z ▸
    (Rk.le_of_fg fun _ l g => (this _ g).trans_le (QuaternionForms.Gauge.mono_left _ l)).antisymm (QuaternionForms.Gauge.le_of_fg _ fun _ l g => (this _ g).ge.trans (Rk.mono_left l))
  intro Z g
  have := Module.Finite.of_fg g
  obtain ⟨n, e, -, ⟨i⟩⟩ := (QuaternionForms.Bezout.eventually_equiv (s.of_injective _ Z.injective_subtype)).exists
  have k (a : E) : QuaternionForms.Gauge.ofBig Eᵐᵒᵖ (img a) ⊥ = Rk (img a) ⊥ := by
    rw [← QuaternionForms.Gauge.map_eq _ (opLinearEquiv Eᵐᵒᵖ).injective, Submodule.map_bot, show (img a).map _ = Eᵐᵒᵖ ∙ op a from (Submodule.map_span ..).trans (by simp)]; simp; rfl
  simp only [← QuaternionForms.Gauge.top_bot_subtype _ Z, QuaternionForms.Gauge.congr _ i]
  rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot]; simp only [QuaternionForms.Gauge.pi, QuaternionForms.Gauge.top_bot_quotient]; congr! 1
  have := k 1
  rwa [show img (1 : E) = ⊤ by simp, ← Rk.add_of_le le_top (bot_le (a := img e)), ← QuaternionForms.Gauge.add_of_le _ le_top (bot_le (a := img e)), k, ENNReal.add_left_inj (by simp), eq_comm] at this

theorem rk_lattice [Module (𝒪 E)ᵐᵒᵖ M] [IsScalarTower (𝒪 E)ᵐᵒᵖ Eᵐᵒᵖ M] (Z : Submodule Eᵐᵒᵖ M) (s : Saturated (⊥ : Submodule Eᵐᵒᵖ M)) : Rk (Z.restrictScalars (𝒪 E)ᵐᵒᵖ) ⊥ = Rk Z ⊥ := by
  suffices ∀ Z : Submodule Eᵐᵒᵖ M, Z.FG → Rk (Z.restrictScalars (𝒪 E)ᵐᵒᵖ) ⊥ = Rk Z ⊥ by
    refine (Rk.le_of_fg ?_).antisymm (Rk.le_of_fg fun _ l g => (this _ g).ge.trans (Rk.mono_left l))
    rintro _ l ⟨t, rfl⟩
    exact (Rk.mono_left (Submodule.span_le_restrictScalars _ Eᵐᵒᵖ _)).trans ((this _ ⟨t, rfl⟩).trans_le (Rk.mono_left (Submodule.span_le.2 (Submodule.subset_span.trans l))))
  intro Z g
  have := Module.Finite.of_fg g
  obtain ⟨n, e, -, ⟨i⟩⟩ := (QuaternionForms.Bezout.eventually_equiv (s.of_injective _ Z.injective_subtype)).exists
  have k (a : E) : Rk ((img a).restrictScalars (𝒪 E)ᵐᵒᵖ) ⊥ = Rk (img a) ⊥ := by
    obtain ⟨d, u, l⟩ := exists_denominator fun _ : Unit => a
    let φ : 𝒪 E →ₗ[(𝒪 E)ᵐᵒᵖ] E := ⟨⟨(·), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    rw [← Rk.add_of_le (Y := (img (𝒪.mk _ (l ()))).map φ) (by rintro _ ⟨_, m, rfl⟩; obtain ⟨c, rfl⟩ := QuaternionForms.mem_img.1 m; exact QuaternionForms.mem_img.2 ⟨d * c, by simp [φ, mul_assoc]⟩) bot_le,
      ← Submodule.map_bot φ, Rk.map_eq fun _ _ => 𝒪.ext, ← Submodule.span_eq (Submodule.restrictScalars ..), Rk.span_eq_zero.2 fun x m => ?_]
    · simp [← ofReal_norm, rank_mul_unit u]
    obtain ⟨c, rfl⟩ := QuaternionForms.mem_img.1 m
    obtain ⟨c, rfl⟩ := u.dvd (a := c)
    obtain ⟨b, u, k⟩ := exists_denominator ![1, c]
    have mem : op (𝒪.mk _ (k 0)) • (a * (d * c)) ∈ (img (𝒪.mk _ (l ()))).map φ := ⟨_, QuaternionForms.mem_img.2 ⟨𝒪.mk _ (k 1), rfl⟩, by simp [φ, mul_assoc]⟩
    exact bot_unique ((QuaternionForms.Bezout.Rk_span_le mem).trans (by simp [isUnit_iff_rank.1 u]))
  rw [← Rk.top_bot_subtype, ← Rk.top_bot_subtype Z, Rk.congr i, Rk.congr (M := Z.restrictScalars _) (i.restrictScalars (𝒪 E)ᵐᵒᵖ)]
  rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, ← Submodule.pi_top .univ, ← Submodule.pi_univ_bot]; simp only [QuaternionForms.Gauge.pi]; congr! 1
  rw [← Rk.congr (Submodule.Quotient.restrictScalarsEquiv (𝒪 E)ᵐᵒᵖ (img e)), Rk.top_bot_quotient, Rk.top_bot_quotient, ← ENNReal.add_left_inj (a := Rk (img e) ⊥) (by simp),
    Rk.add_of_le le_top bot_le, ← k, Rk.add_of_le le_top bot_le]
  simpa using k 1

theorem le_rk_iInf {ι : Type} [SemilatticeSup ι] [Nonempty ι] {T : ι → Submodule Eᵐᵒᵖ M} {r} (sat : ∀ i, Saturated (T i)) (anti : Antitone T) (fin : r ≠ ⊤)
    (lim : Tendsto (fun i => Rk (T i) ⊥) atTop (𝓝 r)) : r ≤ Rk (⨅ i, T i) ⊥ := by
  have le i : r ≤ Rk (T i) ⊥ := Antitone.le_of_tendsto (fun _ _ l => Rk.mono_left (anti l)) lim i
  have near i j : Rk (T i) (T j) ≤ Rk (T i) ⊥ - r := ENNReal.le_sub_of_add_le_right fin (by grw [le (i ⊔ j), ← anti (le_sup_right (a := i) (b := j)), Rk.add_of_le (anti le_sup_left) bot_le])
  obtain ⟨u, t⟩ := mem_closure_iff_seq_limit.1 (mem_closure_of_tendsto lim (.of_forall Set.mem_range_self))
  choose s e using t.1
  have zero := ENNReal.Tendsto.sub (t.2.congr fun n => (e n).symm) tendsto_const_nhds (.inr fin)
  rw [tsub_self] at zero
  have sub : ⨅ n, T (partialSups s n) ≤ ⨅ i, T i := le_iInf fun i => sat i (bot_unique (ge_of_tendsto' zero fun n =>
    (Rk.mono_left (iInf_le_of_le n (anti (le_partialSups s n)))).trans (near ..)))
  simpa using ge_of_tendsto' (zero.add_const _) fun n => (le (s n)).trans ((Rk.triangle _ _ _).trans (add_le_add
    ((QuaternionForms.Global.rk_iInf (fun _ => sat _) (anti.comp_monotone (partialSups s).2) _).trans (iSup_le fun _ => near ..)) (Rk.mono_left sub)))

theorem finrank_span_map {κ : Type} [Fintype κ] (V : Submodule Qbar (κ → Qbar)) : Module.finrank ℂ (Submodule.span ℂ ((algebraMap Qbar ℂ ∘ ·) '' (V : Set (κ → Qbar)))) = Module.finrank Qbar V := by
  let b := Module.finBasis Qbar V
  have e : Submodule.span Qbar (.range (V.subtype ∘ b)) = V := by rw [Set.range_comp, Submodule.span_image, b.span_eq, V.map_subtype_top]
  have := finrank_span_eq_card (R := ℂ) (b := (Algebra.linearMap Qbar ℂ).compLeft κ ∘ V.subtype ∘ b) (linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' _ V.ker_subtype))
  rw [Fintype.card_fin, ← Submodule.span_span_of_tower Qbar, Set.range_comp, Submodule.span_image, e] at this; exact this

instance instIsLatMulOpposite : QuaternionForms.IsLat E Eᵐᵒᵖ := .of_saturated (QuaternionForms.saturated_bot.of_injective _ (opLinearEquiv Eᵐᵒᵖ (M := E)).symm.injective)

theorem saturated_range {κ ν : Type} [Fintype κ] [Fintype ν] (A : Matrix ν κ Eᵐᵒᵖ) : Saturated A.vecMulLinear.range := QuaternionForms.saturated_iff_fg.2 (Submodule.fg_range _)

theorem eq_of_rdim_le_of_saturated {κ : Type} [Fintype κ] {A B : Submodule Eᵐᵒᵖ (κ → Eᵐᵒᵖ)} (s : Saturated A) (l : A ≤ B) (h : rdim Eᵐᵒᵖ B ≤ rdim Eᵐᵒᵖ A) : B = A := by
  have k (A : Submodule Eᵐᵒᵖ (κ → Eᵐᵒᵖ)) : Rk A ⊥ = .ofReal (rdim Eᵐᵒᵖ A) := (rank_eq_mlen A QuaternionForms.saturated_bot).trans (ENNReal.ofReal_toReal (inferInstance : GaussianCohomology.FinDim Eᵐᵒᵖ A).1).symm
  have e := Rk.add_of_le l bot_le
  rw [k, k] at e
  exact le_antisymm (s (bot_unique (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (e.trans_le (by simpa using ENNReal.ofReal_le_ofReal h))))) l

variable {Z : RamanujanBound.Variety Qbar} [e : Embedded Z S] (B : Digit.Frame Z S.dim)

theorem fits_frame (a) : Fits (fun i : τ => B.V (degree Z a i)) S.dim := (B.card_le (short_degree (a := a))).imp' (· * 2 ^ S.dim) fun _ h => .of_forall fun i =>
  (h i).trans (by rw [mul_assoc, ← mul_pow]; gcongr; have := τ.N_pos i; omega)

instance : Digit.Standard (S.var Qbar) := (S.embedded Qbar).standard

open GaussianVarieties in
variable (Z) in
theorem base (h : ∀ k, S.moving k) : Digit.Base Z S.dim := have : Weil.Obj.Moving ⟨Z⟩ := ⟨h⟩; have : Z.IsSmooth := inferInstanceAs (Weil.Obj.mk Z).var.IsSmooth
  .of_field Z (by simpa [Weil.Obj.dim, h] using! Weil.Obj.pure ⟨Z⟩) <| eq_bot_iff.2 fun f h =>
    have ⟨_, m⟩ := (e.polarises (u := 1) fun _ => one_pos).irrelevant one_pos ((congrArg Z.deg (one_smul ℕ (e.unit 1))).ge ((e.axes 1).mem 0)); have ⟨_, z⟩ := h _ m
    have k n : (e.axes 1).val 0 ^ n ∈ nonZeroDivisors Z.A := (Arakelov.Transfer.axes_pow (e := e) (D := n) 1 0).symm ▸ Jets.mon_regular ..
    (pow_mem (k _) _).1 f z

theorem exists_finrank (moving : ∀ k, S.moving k) (a : S.ι → ℚ) : ∃ C, ∀ᶠ i in τ.𝒰, Module.finrank ℂ (S.locus.deg (τ.N i • a)) ≤ C * τ.N i ^ S.dim := by
  have := base (S.var Qbar) moving
  obtain ⟨B, -⟩ := Digit.exists_basis (d := S.dim) (S.var Qbar)
  refine (fits_frame (τ := τ) B a).imp fun _ h => h.mono fun i => le_trans (.trans (@Submodule.finrank_mono _ _ _ _ _ _ _ _ (.span_of_finite ℂ (Set.finite_range _)) fun f m => ?_)
    (finrank_range_le_card (toComplex _ <| B.vec _ ·)))
  obtain rfl | n := eq_or_ne f 0
  · simp
  obtain ⟨⟨n, k⟩, c, -, sum, -⟩ := exists_nat m n, exists_coords (τ := τ) B fun k => (⌈τ.N i * a k⌉₊ : ℤ)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, sum f (by simpa [show ∀ j, τ.N i * a j = n j by simpa [funext_iff] using k] using k ▸ m)⟩

namespace Infinite
variable (𝔓 : Infinite τ γ E) (Q : Grid X S.locus τ) [fits : Q.Fits]

def space' (J : τ → Ideal (S.var ℂ).A) (a : S.ι → ℚ) : Submodule Eᵐᵒᵖ (X → E) := ⟨(𝔓.mark Q J a).toAddSubmonoid, fun c _ h => mul_mem_mark h c.unop⟩

theorem saturated_space {J} : Saturated (𝔓.space' Q J a) := by
  obtain ⟨κ, _, x, h⟩ := fits.sees a
  obtain ⟨u, m, e, -⟩ := 𝔓.interpolate h J
  convert QuaternionForms.Gauge.Closed.iInf fun y => (QuaternionForms.saturated_bot (A := E) (M := E)).comap (.proj y - ∑ k, Module.toModuleEnd _ E (u k y) ∘ₗ .proj (φ := fun _ => E) (x k))
  refine Submodule.ext fun w => .trans ?_ (show w = ∑ k, (u k · * w (x k)) ↔ _ by simp [sub_eq_zero, funext_iff])
  exact ⟨fun i => funext (by simpa using e w i), fun e => e ▸ sum_mem fun k _ => mul_mem_mark (m k).1.1 _⟩

section
variable (mono : ∀ g p, ∃ m, B.vec g p = e.reduce (.monomial m 1)) (basis : B.IsBasis) (pos : 0 ≤ a) (P : Place Q.Λ fun i : τ => B.V (degree Z a i))

abbrev expand := 𝔓.blend Q P fun i p => toComplex Z (B.vec (degree Z a i) p)

abbrev top := (𝔓.real.legs.mat Q.legs P P fun _ => 1).vecMulLinear.range

abbrev markSheafDatum (m : S.Mark) := 𝔓.top B Q P ⊓ (𝔓.space' Q (marked m) a).comap (𝔓.expand B Q P)

theorem top_eq : 𝔓.top B Q P = (𝔓.mat Q.legs P P fun _ => 1).vecMulLinear.range := by simp [top, 𝔓.real_mat (.one RingClosed.one)]

variable {B}
include mono

theorem _root_.Arakelov.Current.norm_vec (g p v) : ‖S.locus.ev v (toComplex Z (B.vec g p))‖ ≤ 1 := (mono g p).elim fun m k => by
  simpa [k, toComplex_reduce, complexify, -Blocks.locus_reduce, MvPolynomial.eval_monomial] using prod_le_one₀ (by simp) fun s _ => pow_le_one₀ (by simp) (norm_le_one v s)

include pos

theorem _root_.Arakelov.Current.fine_basis : Fine ⊤ a fun (i : τ) p => toComplex Z (B.vec (degree Z a i) p) := ⟨0, (ceil_eq pos).mono fun i eq p =>
  ⟨trivial, by simpa [eq] using! toComplex_mem (B.vec_mem _ p), fun v => (norm_vec mono ..).trans (by simp)⟩⟩

theorem expand_mul {b} (l : 0 ≤ b) (P : Place Q.Λ fun i : τ => B.V (degree Z a i)) (P' : Place Q.Λ fun i : τ => B.V (degree Z b i)) {f} (h : Admissible f)
    (m : ∀ᶠ i in τ.𝒰, f i ∈ Z.deg (degree Z b i - degree Z a i)) : ∃ D : MetrisedLineBundle _ _, a + D.1 = b ∧ ↑(fun i => toComplex Z (f i)) ∈ (S.locus.singles τ).deg D ∧ ∀ v,
      letI w := v ᵥ* 𝔓.real.legs.mat Q.legs P P' fun i => B.mat _ _ (f i)
      w ∈ 𝔓.top B Q P' ∧ 𝔓.expand B Q P' w = 𝔓.act Q.sample ↑(fun i => toComplex Z (f i)) * 𝔓.expand B Q P v := by
  obtain ⟨y, digits, k⟩ := h
  have adm : Entries Adm fun i => B.mat (degree Z a i) (degree Z b i) (f i) := Digit.entries_of (f := fun i => B.mat _ _ (y i))
    (digits₂_iff.2 (B.mat_digits _ _ (short_degree.comp _) (short_degree.comp _) (digits.comp _))) (k.mono fun _ => congrArg _) fun _ _ => admissible_iff_adm.1
  have tame : Entries Moderate fun i => (B.mat (degree Z a i) (degree Z b i) (f i)).map (algebraMap Qbar ℂ) := fun x h =>
    let ⟨y, e⟩ := (skolem (P := fun i y => (∃ p q, B.mat _ _ (f i) p q = y) ∧ algebraMap Qbar ℂ y = x i)).1 (h.mono fun _ ⟨p, q, e⟩ => ⟨_, ⟨p, q, rfl⟩, e⟩)
    SumClosed.congr (moderate (adm y (e.mono fun _ => And.left))) (e.mono fun _ => And.right)
  have short := (short_degree (Z := Z) (τ := τ) (a := b)).sub (short_degree (a := a))
  obtain ⟨⟨u, ⟨c, few⟩, bound⟩, C, card⟩ := ((B.cov_digits (I := Σ i : τ, B.V (degree Z b i - degree Z a i)) (u := (τ.N ·.1)) (·.2) (short.comp _) (digits.comp _)).map (algebraMap Qbar ℂ)).norm_le,
    B.card_le short
  have small : ↑(fun i => toComplex Z (f i)) ∈ (S.locus.singles τ).deg (b - a, fun _ => 1 + 2 * c) := Small.mem' (.of_sec (by
    filter_upwards [m, k, ceil_eq pos, ceil_eq l, (Maass.Scale.Poly.mul (.const C) (.pow (σ := τ) (.add .N (.const 1)) S.dim)).le_exp one_pos] with i m k p q poly
    have mem := toComplex_mem ((congrArg Z.deg (map_sub e.degree ..)).ge m)
    refine ⟨by convert mem using 2; ext; simp [p, q, mul_sub], fun v => ?_⟩
    grw [← B.sum m, map_sum, map_sum, norm_sum_le_of_le (n := fun _ => Real.exp c ^ (τ.N i + 1) * 1) _ fun p _ => ?_]
    · grw [sum_const, card_univ, nsmul_eq_mul, card, poly, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
      simp; norm_cast; nlinarith [τ.N_pos i]
    rw [toComplex_smul, map_smul, ← k]
    exact norm_mul_le_of_le ((bound ⟨i, p⟩).trans (by grw [few, Nat.cast_pow, ← Real.add_one_le_exp]; gcongr; simp)) (norm_vec mono ..))) continuous_const
  refine ⟨_, add_sub_cancel .., small, fun v => ⟨⟨v ᵥ* 𝔓.real.legs.mat Q.legs P P' fun i => B.mat _ _ (f i), by simp [𝔓.real.legs.mat_mul _ _ _ adm (.one RingClosed.one)]⟩, ?_⟩⟩
  rw [𝔓.real_mat adm, 𝔓.act_blend (fine_basis mono pos) small.1]
  exact 𝔓.blend_mat (fine_basis mono l) tame (m.mono fun i m p => by
    simpa only [map_sum, map_mul, toComplex_smul] using! congrArg (toComplex Z) (B.sum (g := degree Z b i) (Z.mul_mem (B.vec_mem _ p) m (by simp)))) v

include basis

theorem coordinates : ∃ c : ∀ i : τ, _ →ₗ[ℂ] B.V (degree Z a i) → ℂ, (∀ i p, c i (toComplex Z (B.vec _ p)) = Pi.single p 1) ∧
    (∀ᶠ i in τ.𝒰, ∀ f ∈ S.locus.deg (τ.N i • a), ∑ p, c i f p • toComplex Z (B.vec _ p) = f) ∧
    (∀ {J} {b : ∀ i, Q.Idx i → _}, Fine J a b → Entries Moderate fun i => of fun k => c i (b i k)) ∧
    ∀ m i, ∀ f ∈ marked m i, c i f ∈ Submodule.span ℂ ((algebraMap Qbar ℂ ∘ ·) '' Transfer.ordinary B m (τ.N i) (degree Z a i)) := by
  choose c cov sum mem using fun i : τ => exists_coords (τ := τ) B fun k => (⌈τ.N i * a k⌉₊ : ℤ)
  exact ⟨c, fun i p => funext fun q => by simp [cov i _ (B.vec_mem ..), basis _ q p, Pi.single_apply], (ceil_eq pos).mono fun i eq f m => sum i f (by simpa [eq] using! m),
    entries_coords B pos cov, fun m i => mem i m i⟩

theorem expand_injective : Set.InjOn (𝔓.expand B Q P) (𝔓.top B Q P) := LinearMap.injOn_of_disjoint_ker le_rfl <| LinearMap.disjoint_ker.2 fun v m z => by
  obtain ⟨⟨c, one, -, fine, -⟩, κ, _, x, h⟩ := coordinates Q mono basis pos, fits.sees a
  obtain ⟨g, h⟩ := h.exists_forms ⊤
  have G k := @fine ⊤ (g k) ⟨1, (h _ (by simp)).mono fun _ h => h.1 k⟩
  have T k := (fine_basis mono pos).entries Q (x k)
  have := sum_induction (s := univ) _ (fun f => Entries Moderate f ∧ v ᵥ* 𝔓.mat Q.legs P P f = 0) (fun _ _ p q => ⟨p.1.add q.1, by simp [Pi.add_def, 𝔓.mat_add p.1 q.1, vecMul_add, p.2, q.2]⟩)
    ⟨.zero, by simpa [vecMul_add] using! congr(v ᵥ* $(𝔓.mat_add (l := Q.legs) (P := P) (Q := P) .zero .zero))⟩ fun k _ => ⟨(T k).mul (G k) (Place.full τ Q.Λ).poly RingClosed.mul, by
      rw [← 𝔓.mat_mul (P := .full τ Q.Λ) (T k) (G k), ← vecMul_vecMul]
      exact (congrArg (· ᵥ* _) (funext fun _ => unop_injective (congrFun z (x k)))).trans (zero_vecMul _)⟩
  rw [𝔓.mat_congr (g := fun _ => 1) (((h 1 one_pos).and (fine_basis mono pos).choose_spec).mono fun i ⟨h, k⟩ => Matrix.ext fun p q => by
    simpa [Matrix.sum_apply, mul_apply, one, one_eq_pi_single] using congr(c i $(h.2 _ trivial (k p).2.1) q))] at this
  obtain ⟨u, rfl⟩ := (𝔓.top_eq ..).le m
  simpa [𝔓.mat_mul (.one RingClosed.one) (.one RingClosed.one)] using this.2

theorem expand_onto : 𝔓.space' Q ⊤ a ≤ (𝔓.top B Q P).map (𝔓.expand B Q P) := (mark_le (L := (Submodule.map (𝔓.expand B Q P) _).restrictScalars _)).2 fun f h t => by
  obtain ⟨c, -, sum, fine, -⟩ := coordinates Q mono basis pos
  exact ⟨(fun _ => op t) ᵥ* 𝔓.mat Q.legs (.full τ Q.Λ) P _, (𝔓.top_eq ..).ge ⟨_, (vecMul_vecMul ..).trans (congrArg _ ((𝔓.mat_mul (fine h) (.one RingClosed.one)).trans (by simp only [Matrix.mul_one])))⟩,
    (𝔓.blend_mat (fine_basis mono pos) (fine h) ((sum.and h.choose_spec).mono fun _ h u => h.1 _ (h.2 u).2.1) _).trans (funext (𝔓.blend_full _ _))⟩

theorem rdim_mark_eq_dim (m) {r} : letI K := 𝔓.top B Q P ⊓ (𝔓.space' Q (marked m) a).comap (𝔓.expand B Q P)
    letI h i : ℝ := Module.finrank Qbar (Transfer.ordinary B m (τ.N i) (degree Z a i))
    ((∀ᶠ i in τ.𝒰, h i ≤ r * τ.N i ^ card Q.Λ) → rdim Eᵐᵒᵖ K ≤ r) ∧
      ((∀ᶠ i in τ.𝒰, card (B.V (degree Z a i)) - h i ≤ r * τ.N i ^ card Q.Λ) → rdim Eᵐᵒᵖ (𝔓.top B Q P) ≤ r + rdim Eᵐᵒᵖ K) := by
  classical
  obtain ⟨c, one, sum, -, mem⟩ := coordinates Q mono basis pos
  let K i := (marked m i).restrictScalars ℂ ⊓ S.locus.deg (τ.N i • a)
  choose x g le eq using fun i => S.locus.exists_fekete isCompact_univ (K i) fun f m z => eq_zero_of_ev m.2 (z · trivial)
  let π i : _ →ₗ[ℂ] K i := ∑ k, (S.locus.ev (x i k)).toLinearMap.smulRight (g i k)
  have eq i f (h : f ∈ K i) : (π i f).1 = f := by simpa [π] using eq i f h
  let b i p := toComplex Z (B.vec (degree (τ := τ) Z a i) p)
  obtain ⟨n, hb⟩ := fine_basis (τ := τ) mono pos
  have fine : Fine (marked m) a fun i p => (π i (b i p)).1 := ⟨1 + n, by
    obtain ⟨C, l⟩ := exists_finrank (τ := τ) fits.moving a
    filter_upwards [hb, l, (Maass.Scale.Poly.mul (.const C) (.pow (σ := τ) .N S.dim)).le_exp one_pos] with i h l poly p
    refine ⟨(π i _).2.1, (π i _).2.2, fun v => le_trans (le_of_eq_of_le (by simp [π, b]) (norm_sum_le_of_le univ fun k _ => norm_mul_le_of_le ((h p).2.2 (x i k)) (le i k v trivial))) ?_⟩
    grw [sum_const, card_fin, nsmul_eq_mul, show Module.finrank ℂ (K i) ≤ _ from (Submodule.finrank_mono inf_le_right).trans l, poly]; simp [add_mul, Real.exp_add]⟩
  have tame {V : τ → Type} [∀ i, Fintype (V i)] {J} {f : ∀ i, V i → _} := entries_coords (J := J) (b := f) B pos (c := c) fun i f h p => by
    nth_rw 1 [← B.sum h]; simp [toComplex_smul, one, Pi.single_apply, Algebra.algebraMap_eq_smul_one]
  let A i := of fun p => c i (π i (b i p))
  have row i v : v ᵥ* A i = c i (π i (∑ p, v p • b i p)) := by ext; simp [A, vecMul, dotProduct]
  have sub {C} (h : Entries Moderate C) v : v ᵥ* 𝔓.mat Q.legs P P C ∈ 𝔓.top B Q P := (𝔓.top_eq ..).ge ⟨v ᵥ* 𝔓.mat Q.legs P P C, by simp [𝔓.mat_mul h (.one RingClosed.one)]⟩
  have range : 𝔓.top B Q P ⊓ (𝔓.space' Q (marked m) a).comap (𝔓.expand B Q P) = (𝔓.mat Q.legs P P A).vecMulLinear.range := by
    refine le_antisymm (fun v h => ?_) ?_
    · obtain ⟨_, ⟨u, rfl⟩, k⟩ := (mark_le (L := ((𝔓.mat Q.legs P P A).vecMulLinear.range.map (𝔓.expand B Q P)).restrictScalars _)).2 (fun f h t =>
        ⟨_, ⟨(fun _ => op t) ᵥ* 𝔓.mat Q.legs (.full τ Q.Λ) P _, (vecMul_vecMul ..).trans (congrArg _ (𝔓.mat_mul (tame h) (tame fine)))⟩,
          (𝔓.blend_mat ⟨n, hb⟩ ((tame h).mul (tame fine) P.poly RingClosed.mul) ((sum.and h.choose_spec).mono fun i ⟨sum, h⟩ u => by
            change ∑ p, (c i (f i u) ᵥ* A i) p • _ = _; rw [row, sum _ (h u).2.1, eq _ _ ⟨(h u).1, (h u).2.1⟩, sum _ (h u).2.1]) _).trans (funext (𝔓.blend_full f _))⟩) h.2
      exact ⟨u, 𝔓.expand_injective Q mono basis pos P (sub (tame fine) u) h.1 k⟩
    rintro _ ⟨v, rfl⟩
    exact ⟨sub (tame fine) v, Set.mem_of_eq_of_mem (s := 𝔓.mark Q _ a) (𝔓.blend_mat ⟨n, hb⟩ (tame fine) (sum.mono fun i h _ => h _ (π i _).2.2) v) (𝔓.blend_mem fine v)⟩
  have ranks : ∀ᶠ i in τ.𝒰, letI h := Module.finrank Qbar (Transfer.ordinary B m (τ.N i) (degree Z a i)); (A i).rank ≤ h ∧ (1 - A i).rank + h ≤ card (B.V (degree Z a i)) := by
    filter_upwards [hb] with i hb
    have e := finrank_span_map (Transfer.ordinary B m (τ.N i) (degree Z a i))
    rw [← e, ← rank_transpose, ← rank_transpose (1 - _), Matrix.rank, Matrix.rank, mulVecLin_transpose, mulVecLin_transpose, ← Module.finrank_pi ℂ, ← (1 - A i).vecMulLinear.finrank_range_add_finrank_ker]
    refine ⟨Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; rw [vecMulLinear_apply, row]; exact mem m i _ (π i _).2.1), add_le_add le_rfl (Submodule.finrank_mono (Submodule.span_le.2 ?_))⟩
    rintro _ ⟨v, h, rfl⟩
    have := toComplex_marked (Submodule.sum_smul_mem _ v fun p (_ : p ∈ univ) => B.vec_mem _ p) h
    simp only [map_sum, toComplex_smul] at this
    change _ ᵥ* _ = _
    rw [vecMul_sub, row]; erw [eq _ _ ⟨this, Submodule.sum_smul_mem _ _ fun p _ => (hb p).2.1⟩]; ext; simp [b, one, Pi.single_apply, Algebra.algebraMap_eq_smul_one]
  rw [range, top_eq]
  refine ⟨fun h => 𝔓.mrank_le (tame fine) ((h.and ranks).mono fun _ h => (Nat.cast_le.2 h.2.1).trans h.1), fun h => ?_⟩
  have k := (Entries.one RingClosed.one).sub (tame fine)
  refine le_trans ?_ ((mrank_add_le _ _).trans (add_le_add (𝔓.mrank_le (l := Q.legs) (P := P) (Q := P) k ((h.and ranks).mono fun _ h => (le_sub_iff_add_le.2 ((Nat.cast_add ..).ge.trans (Nat.cast_le.2 h.2.2))).trans h.1))
    (le_refl (mrank (𝔓.mat Q.legs P P A)))))
  rw [← 𝔓.mat_add k (tame fine)]; simp only [sub_add_cancel]; rfl

theorem isMark {b : S.ι → ℚ} (l : 0 ≤ b) (P' : Place Q.Λ fun i : τ => B.V (degree Z b i)) (m) : Transfer.IsMark 𝔓.real.legs Q.legs P P' m (𝔓.markSheafDatum B Q P' m) := by
  refine ⟨iSup₂_le fun f h => iSup_le fun m => ?_, (𝔓.rdim_mark_eq_dim Q mono basis l P' _).1⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨D, eq, s, k⟩ := 𝔓.expand_mul Q mono pos l P P' h (m.mono fun _ => And.left)
  have := act_mark s (m.mono fun i m _ _ => Ideal.mul_mem_right _ _ (toComplex_marked ((congrArg Z.deg (map_sub e.degree ..)).ge m.1) m.2)) a (𝔓.blend_mem (P := P) (fine_basis mono pos) v)
  rw [eq] at this
  exact ⟨(k v).1, Set.mem_of_eq_of_mem (s := 𝔓.mark Q _ _) (k v).2 this⟩

omit mono basis in
theorem degree_add (moving : ∀ k, S.moving k) (b : ℕ) (i : τ) : degree Z (a + b : S.ι → ℚ) i = degree Z a i + b • e.degree fun k => (S.units (τ.N i) k : ℕ) := by
  rw [← map_nsmul, ← map_add]; refine congrArg _ (funext fun k => ?_)
  rw [Pi.add_apply, Pi.natCast_apply, mul_add, ← Nat.cast_mul, Nat.ceil_add_natCast (mul_nonneg (by simp) (pos k))]; simp [Blocks.units, moving, mul_comm]

theorem le_colon (b : ℕ) (P' : Place Q.Λ fun i : τ => B.V (degree Z (a + b) i)) (m) : 𝔓.markSheafDatum B Q P m ≤ Transfer.colon 𝔓.real.legs Q.legs P P' b (𝔓.markSheafDatum B Q P' m) :=
  le_inf inf_le_left <| le_iInf fun j v m => by
    have adm : Admissible fun i : τ => e.reduce (S.axes Qbar (S.units (τ.N i)) j) ^ b := by
      simpa [Blocks.axes, Blocks.units, fits.moving, prod_pow, pow_right_comm _ b] using (Digits.power (u := τ.N) (e.reduce (S.axes Qbar 1 j) ^ b) .refl).admissible .refl
    obtain ⟨D, eq, s, k⟩ := 𝔓.expand_mul Q mono pos (add_nonneg pos b.cast_nonneg') P P' adm
      (.of_forall fun i => by rw [degree_add pos fits.moving, add_sub_cancel_left]; exact SetLike.pow_mem_graded _ ((e.deg_eq _).ge ⟨_, S.axes_mem .., rfl⟩))
    have := act_mark s (.of_forall fun _ _ => Ideal.mul_mem_left _ _) a (show 𝔓.expand B Q P v ∈ 𝔓.mark Q _ a from m.2)
    rw [eq] at this
    exact ⟨(k v).1, Set.mem_of_eq_of_mem (s := 𝔓.mark Q _ _) (k v).2 this⟩

theorem realDim_solutions_eq_dim (strict : ∀ i, 0 < a i) {J : Type} [Fintype J] (m : J → S.Mark) (f : J → α → F) :
    rdim Eᵐᵒᵖ (Transfer.solutions (𝔓.top B Q P) (𝔓.markSheafDatum B Q P <| m ·) (𝔓.real.coef <| f · ·)) = γ.dim (.range fun j => (m j, f j)) (a ·) := by
  have legs (t : ℝ) : S.vol (S.units t) = t ^ card Q.Λ := by simp [Blocks.vol, Blocks.units, fits.moving, fits.card, Blocks.dim, prod_pow_eq_pow_sum]
  obtain ⟨b, H, H'⟩ := ((Transfer.eventually_colon (γ := γ) basis legs m (a ·)).and (Transfer.eventually_colon (γ := γ) basis legs (fun (_ : Unit) _ => []) (a ·))).exists
  obtain ⟨P'⟩ : Nonempty (Place Q.Λ fun i : τ => B.V (degree Z (a + b) i)) := Fits.nonempty (by rw [fits.card]; exact fits_frame B _)
  have deg := Eventually.of_forall (f := (τ.𝒰 : Filter τ)) (degree_add (Z := Z) pos fits.moving b)
  have rates : Transfer.HasRates (τ := τ) (degree Z a) (a ·) := fun k => ⟨by simp [strict], (ite_eq_left (fits.moving k)).mpr
    (tendsto_nhds_of_eventually_eq ((ceil_eq pos).mono fun i e => by have := e k; rify at this; simp [this, (τ.N_pos i).ne']))⟩
  have marks := 𝔓.isMark Q mono basis pos P (add_nonneg pos b.cast_nonneg') P'
  obtain ⟨-, low, dim⟩ := H 𝔓.real Q.legs P P' (Z := (𝔓.markSheafDatum B Q P' <| m ·)) rates deg fun _ => marks _
  have all := ((H' 𝔓.real Q.legs P P' (Z := fun _ => 𝔓.markSheafDatum B Q P' fun _ => []) rates deg fun _ => marks _).2.1 ()).congr
    (f₂ := fun i => (card (B.V (degree Z a i)) / τ.N i ^ card Q.Λ : ℝ)) fun i => by
      rw [Transfer.ordinary, show Blocks.Mark.ideal (S := S) (fun _ => []) _ = ⊤ from top_unique (le_iSup_of_le (Classical.arbitrary _) (le_trans (Ideal.map_top _).ge
        (Ideal.map_mono fun _ _ => by simp [GaussianVarieties.Factor.Mark.mem_ideal, GaussianVarieties.Factor.Mark.product]))), Ideal.map_top, Submodule.restrictScalars_top, Submodule.comap_top]
      simp
  have colon j : Transfer.colon 𝔓.real.legs Q.legs P P' b (𝔓.markSheafDatum B Q P' (m j)) = 𝔓.markSheafDatum B Q P (m j) := by
    refine eq_of_rdim_le_of_saturated (.inf (saturated_range _) ((𝔓.saturated_space Q).comap _)) (𝔓.le_colon Q mono basis pos P b P' _) (le_of_forall_lt_imp_le_of_dense fun r lt => ?_)
    have := (𝔓.rdim_mark_eq_dim Q mono basis pos P (m j)).2 (((all.sub (low j)).eventually_le_const (sub_lt_sub_left lt _)).mono fun i h =>
      (div_le_iff₀ (by have := τ.N_pos i; positivity)).1 ((sub_div ..).trans_le h))
    exact le_of_sub_nonneg (by linarith [(GaussianCohomology.realModuleDim_mono (A := Transfer.colon 𝔓.real.legs Q.legs P P' b (𝔓.markSheafDatum B Q P' fun _ => [])) (B := 𝔓.top B Q P) inf_le_left).trans this])
  rw [← dim f, funext colon, show Transfer.colon _ _ P P' b ⊤ = _ from inf_eq_left.2 (by simp)]

end

def generic (W : Problem S F α) (a : S.ι → ℚ) : Submodule Eᵐᵒᵖ (α → X → E) := (.pi .univ fun _ => 𝔓.space' Q ⊤ a) ⊓
  ⨅ w ∈ W, (𝔓.space' Q (marked w.1) a).comap (∑ k, Module.toModuleEnd _ _ (𝔓.coef (op (RamanujanBound.copyAlong (half 1) (w.2 k)))) ∘ₗ .proj k)

theorem mem_generic {W : Problem S F α} {v} : v ∈ 𝔓.generic Q W a ↔ (∀ k, v k ∈ 𝔓.mark Q ⊤ a) ∧ ∀ w ∈ W, 𝔓.row (RamanujanBound.copyAlong (half 1) ∘ w.2) v ∈ 𝔓.mark Q (marked w.1) a := by
  simp [generic, space', row_apply, -Prod.forall]

theorem saturated_zero : Saturated (⊥ : Submodule Eᵐᵒᵖ (α → X → E)) := QuaternionForms.saturated_bot_pi.of_injective _ (LinearEquiv.curry Eᵐᵒᵖ E α X).symm.injective

theorem rk_generic (W : Problem S F α) : Rk (𝔓.generic Q W a) ⊥ = .ofReal ((𝔓.sheaf Q W).rank a) := by
  rw [Sheaf.rank, ENNReal.ofReal_toReal (Sheaf.rk_ne_top _ le_rfl _), ← rk_lattice _ saturated_zero,
    ← Rk.add_of_le (Y := (𝔓.sheaf Q W).obj (a, 0)) (fun _ h => (𝔓.mem_generic Q).2 ((mem_sheaf.1 h).imp_left fun h k => (h k).1)) bot_le,
    ← Submodule.span_eq (Submodule.restrictScalars ..), Rk.span_eq_zero.2 fun v m => ?_, zero_add]
  obtain ⟨top, m⟩ := (𝔓.mem_generic Q).1 m
  obtain ⟨d, one, int⟩ := 𝔓.exists_integral fits.sees top
  suffices op d • v ∈ (𝔓.sheaf Q W).obj (a, 0) from bot_unique ((QuaternionForms.Bezout.Rk_span_le this).trans (by rw [one]; simp))
  exact mem_sheaf.2 ⟨fun k => ⟨Submodule.smul_mem _ _ (top k), integral_degree.ge (int k)⟩, fun w i => by rw [LinearMap.map_smul]; exact Submodule.smul_mem _ _ (m w i)⟩

theorem rank_finite {W : Problem S F α} (fin : W.Finite) (pos : ∀ i, 0 < a i) : (𝔓.sheaf Q W).rank a = γ.dim W (a ·) := by
  classical
  have := base (S.var Qbar) fits.moving
  obtain ⟨B, basis, mono⟩ := Digit.exists_monomial_basis (d := S.dim) (S.var Qbar)
  have mono g p : ∃ m, B.vec g p = (S.embedded Qbar).reduce (.monomial m 1) := (mono g p).elim fun m e => ⟨m.1, e⟩
  have := fin.fintype
  have l : 0 ≤ a := (pos · |>.le)
  obtain ⟨P⟩ : Nonempty (Place Q.Λ fun i : τ => B.V (degree (S.var Qbar) a i)) := Fits.nonempty (by rw [fits.card]; exact fits_frame B a)
  rw [← GaussianVarieties.Product.dim_copy γ W (half 1), Problem.map, Set.image_eq_range]
  refine .trans ?_ (𝔓.realDim_solutions_eq_dim Q mono basis l P pos (fun w : W => w.1.1) fun w => RamanujanBound.copyAlong (half 1) ∘ w.1.2)
  set T := Transfer.solutions (𝔓.top B Q P) _ fun (w : W) k => 𝔓.real.coef ((RamanujanBound.copyAlong (half 1) ∘ w.1.2) k)
  have mem v : v ∈ T ↔ (∀ k, v k ∈ 𝔓.top B Q P) ∧ (𝔓.expand B Q P).compLeft α v ∈ 𝔓.generic Q W a := by
    simp only [T, Transfer.solutions, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, true_imp_iff, Submodule.mem_iInf, Subtype.forall, Submodule.mem_comap, mem_generic]
    refine and_congr_right fun h => .trans (forall₂_congr fun w _ => (and_iff_right ?_).trans ?_) (and_iff_right fun _ => 𝔓.blend_mem (fine_basis mono l) _).symm
    · rw [LinearMap.sum_apply]
      refine sum_mem fun k _ => (h k).elim fun u e => ⟨(u · * 𝔓.real.coef (RamanujanBound.copyAlong (half 1) (w.2 k))), ?_⟩
      ext; simp [← e, vecMul, dotProduct, Finset.sum_mul, Action.mat, mul_assoc, (𝔓.real.commute ..).eq]
    rw [LinearMap.sum_apply, map_sum, row_apply]; exact .of_eq (congrArg (· ∈ 𝔓.mark Q _ a) (sum_congr rfl fun _ _ => 𝔓.blend_coef ..))
  rw [rdim, ← rank_eq_mlen _ QuaternionForms.saturated_bot, ← Rk.map_add_ker ((𝔓.expand B Q P).compLeft α), Rk.eq_zero (X := _ ⊓ _) (Y := ⊥) fun v m =>
    funext fun k => 𝔓.expand_injective Q mono basis l P (((mem v).1 m.1).1 k) (zero_mem _) ((congrFun m.2 k).trans (map_zero _).symm), add_zero,
    show T.map ((𝔓.expand B Q P).compLeft α) = 𝔓.generic Q W a from le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => ((mem v).1 m).2) fun v m => ?_, rk_generic]
  · exact (ENNReal.toReal_ofReal ENNReal.toReal_nonneg).symm
  choose u top eq using fun k => 𝔓.expand_onto Q mono basis l P (m.1 k trivial)
  obtain rfl := funext eq
  exact ⟨u, (mem u).2 ⟨top, m⟩, rfl⟩

theorem rank_sheaf (W : Problem S F α) {a} (pos : ∀ i, 0 < a i) : (𝔓.sheaf Q W).rank a = γ.dim W (a ·) := by
  classical
  have lim := (γ.tendsto_dim_part W (a ·)).congr fun s => (𝔓.rank_finite Q (W.part_finite s) pos).symm
  refine (ge_of_tendsto' lim fun s => Sheaf.rank_mono (sheaf_anti (W.part_subset s)) _).antisymm ?_
  let T s := 𝔓.generic Q (W.part s) a
  have anti : Antitone T := fun _ _ l => inf_le_inf_left _ (biInf_mono (Set.image_mono l))
  have sat s : Saturated (T s) := .inf (by rw [← Submodule.iInf_comap_proj]; exact .iInf fun _ => (𝔓.saturated_space Q).comap _) (.iInf fun _ => .iInf fun _ => (𝔓.saturated_space Q).comap _)
  rw [← ENNReal.ofReal_le_ofReal_iff (q := Sheaf.rank ..) ENNReal.toReal_nonneg, ← rk_generic]
  exact (le_rk_iInf sat anti (by simp) (by simpa only [T, rk_generic] using ENNReal.tendsto_ofReal lim)).trans (Rk.mono_left
    (le_inf (iInf_le_of_le ∅ inf_le_left) (le_iInf₂ fun w m => iInf_le_of_le {⟨w, m⟩} (inf_le_right.trans (iInf₂_le w ⟨_, mem_singleton_self _, rfl⟩)))))

end Infinite
end Arakelov.Current
