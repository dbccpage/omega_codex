import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.InvariantInnerProduct
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.RationalWhittakerFamilies
section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
universe u
structure Alg {O : Type u} {K : Type} [Field K] (sz : O → ℕ) (G : O → Prop) (g : O → O → K) (Pd : O → O → Prop) (u : O) : Prop where
  Gu : G u
  su : sz u = 1
  pos : ∀ x, G x → 0 < sz x
  sym : ∀ x y, G x → G y → g x y = g y x
  ne : ∀ x y, G x → G y → g x y ≠ 0
  ex : ∀ x, G x → ∃ y, Pd x y
  pg : ∀ x y, G x → Pd x y → G y ∧ sz y = sz x + 1
  pa : ∀ x y ρ, G x → Pd x y → G ρ → sz y < sz ρ → g ρ y = g ρ x * g ρ u
  pc : ∀ x y x' y' τ, G x → G x' → G τ → Pd x y → Pd x' y' → sz τ ≤ sz x → sz τ ≤ sz x' → g y τ * g x' τ = g y' τ * g x τ
  p1 : ∀ y, Pd u y → g y u = g u u * g u u
variable {O : Type u} {K : Type} [Field K] {sz : O → ℕ} {G : O → Prop} {g : O → O → K} {Pd : O → O → Prop} {u : O}
  (A : Alg sz G g Pd u)
include A
theorem Alg.exh : ∃ h : O → K, ∀ τ, G τ → h τ ≠ 0 ∧ ∀ x y, G x → Pd x y → sz τ ≤ sz x → g y τ = g x τ * h τ := by
  choose! p hp using A.ex
  refine ⟨fun τ => g (p τ) τ / g τ τ, fun τ t => ⟨div_ne_zero (A.ne _ _ (A.pg _ _ t (hp τ t)).1 t) (A.ne _ _ t t),
    fun x y a b c => ?_⟩⟩
  rw [← mul_div_assoc, eq_div_iff (A.ne _ _ t t), A.pc x y τ _ τ a t t b (hp τ t) c le_rfl, mul_comm]
variable {h : O → K} (H : ∀ τ, G τ → h τ ≠ 0 ∧ ∀ x y, G x → Pd x y → sz τ ≤ sz x → g y τ = g x τ * h τ)
include H
theorem Alg.step {I : Type} [Fintype I] {π : O} {τ : I → O} (a : G π) (b : ∀ i, G (τ i) ∧ sz (τ i) ≤ sz π)
    (M : ∀ ρ, G ρ → sz π < sz ρ → g ρ π = ∏ i, g ρ (τ i)) :
    h π = ∏ i, h (τ i) ∧ ∀ ρ, G ρ → sz π ≤ sz ρ → g ρ π = ∏ i, g ρ (τ i) := by
  have k : ∀ x y, G x → Pd x y → sz π ≤ sz x → g x π * h π = (∏ i, g x (τ i)) * ∏ i, h (τ i) := fun x y p q l => by
    rw [← (H π a).2 x y p q l, M y (A.pg _ _ p q).1 (by rw [(A.pg _ _ p q).2]; omega), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (H _ (b i).1).2 x y p q ((b i).2.trans l)
  obtain ⟨x, hx⟩ := A.ex π a
  obtain ⟨gx, sx⟩ := A.pg _ _ a hx
  obtain ⟨y, hy⟩ := A.ex x gx
  have e : h π = ∏ i, h (τ i) := mul_left_cancel₀ (A.ne x π gx a) ((k x y gx hy (by omega)).trans (by rw [M x gx (by omega)]))
  refine ⟨e, fun ρ p l => ?_⟩
  obtain ⟨z, hz⟩ := A.ex ρ p
  exact mul_right_cancel₀ (H π a).1 ((k ρ z p hz l).trans (by rw [e]))
theorem Alg.pa' {x y ρ} (a : G x) (b : Pd x y) (c : G ρ) (l : sz y ≤ sz ρ) : g ρ y = g ρ x * g ρ u := by
  have := A.pg _ _ a b
  have p := A.pos x a
  simpa using (A.step H (τ := ![x, u]) this.1 (by simp [Fin.forall_fin_two, a, A.Gu, A.su, this.2])
    (fun ρ c l => by simpa using A.pa x y ρ a b c l)).2 ρ c l
theorem Alg.h_eq {τ} (t : G τ) : h τ = g τ u := by
  have tw : ∀ j, ∃ σ, G σ ∧ sz σ = j + 1 ∧ g σ u = g u u * h u ^ j ∧ ∀ ρ, G ρ → j + 1 ≤ sz ρ → g ρ σ = g ρ u ^ (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨u, A.Gu, A.su, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨σ, a, b, c, d⟩ := ih
      obtain ⟨y, hy⟩ := A.ex σ a
      obtain ⟨p, q⟩ := A.pg _ _ a hy
      exact ⟨y, p, by omega, by rw [(H u A.Gu).2 σ y a hy (by rw [A.su]; omega), c, pow_succ, mul_assoc],
        fun ρ r l => by rw [A.pa' H a hy r (by omega), d ρ r (by omega), ← pow_succ]⟩
  obtain ⟨r, hr⟩ : ∃ r, sz τ = r + 1 := ⟨sz τ - 1, by have := A.pos τ t; omega⟩
  obtain ⟨σ, a, b, c, d⟩ := tw r
  obtain ⟨y, hy⟩ := A.ex σ a
  obtain ⟨p, q⟩ := A.pg _ _ a hy
  obtain ⟨π, hπ⟩ := A.ex τ t
  obtain ⟨p', q'⟩ := A.pg _ _ t hπ
  obtain ⟨w, hw⟩ := A.ex u A.Gu
  have h1 : h u = g u u := mul_left_cancel₀ (A.ne u u A.Gu A.Gu) (((H u A.Gu).2 u w A.Gu hw le_rfl).symm.trans (A.p1 w hw))
  have e1 := A.pa' H a hy p' (by omega)
  have e2 := A.pa' H t hπ p (by omega)
  rw [A.sym y π p p', e1, d π p' (by omega), (H u A.Gu).2 τ π t hπ (by rw [A.su]; omega), (H τ t).2 σ y a hy (by omega),
    A.sym σ τ a t, d τ t (by omega), (H u A.Gu).2 σ y a hy (by rw [A.su]; omega), c, h1] at e2
  have n1 := A.ne τ u t A.Gu
  have n2 := A.ne u u A.Gu A.Gu
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (r + 1) n1) (pow_ne_zero (r + 2) n2)) ?_
  linear_combination -e2
omit H
theorem Alg.all {I : Type} [Fintype I] {π : O} {τ : I → O} (a : G π) (b : ∀ i, G (τ i) ∧ sz (τ i) ≤ sz π)
    (M : ∀ ρ, G ρ → sz π < sz ρ → g ρ π = ∏ i, g ρ (τ i)) (ρ) (r : G ρ) : g ρ π = ∏ i, g ρ (τ i) := by
  obtain ⟨h, H⟩ := A.exh
  have pd : ∀ x y τ, G x → Pd x y → G τ → g y τ = g x τ * h τ := fun x y τ p q t => by
    rcases le_or_gt (sz τ) (sz x) with l | l
    · exact (H τ t).2 x y p q l
    · have := A.pg _ _ p q
      rw [A.sym y τ this.1 t, A.pa' H p q t (by omega), A.sym τ x t p, A.h_eq H t]
  have e := (A.step H a b M).1
  obtain ⟨k, hk⟩ : ∃ k, sz π < sz ρ + k := ⟨sz π + 1, by omega⟩
  induction k generalizing ρ with
  | zero => exact M ρ r hk
  | succ k ih =>
    obtain ⟨y, hy⟩ := A.ex ρ r
    have := A.pg _ _ r hy
    have := ih y this.1 (by omega)
    rw [pd ρ y π r hy a, Finset.prod_congr rfl fun i _ => pd ρ y _ r hy (b i).1, Finset.prod_mul_distrib, ← e] at this
    exact mul_right_cancel₀ (H π a).1 this
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S lt)
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem eig {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} (C : (V →ₗ[ℂ] ℂ) → Prop)
    (st : ∀ l (a : ℂ), C l → C (l ∘ₗ (T - a • 1))) (A : Multiset ℂ) :
    ∀ l, C l → l ≠ 0 → (∀ y, l (aeval T (pr A) y) = 0) → ∃ l' ζ, C l' ∧ l' ≠ 0 ∧ ∀ y, l' (T y) = ζ * l' y := by
  induction A using Multiset.induction_on with
  | empty => exact fun l _ l0 h => absurd (LinearMap.ext fun y => by simpa [pr] using h y) l0
  | cons a A ih =>
    intro l c l0 h
    by_cases z : l ∘ₗ (T - a • 1) = 0
    · exact ⟨l, a, c, l0, fun y => by simpa [sub_eq_zero] using LinearMap.congr_fun z y⟩
    · exact ih _ (st l a c) z fun y => by simpa [pr, Algebra.algebraMap_eq_smul_one] using h y
theorem exists_jacquet_exponent_polynomial {ρ : Rp (GLv ι v)} (g : ρ.Good) (μ : ι → ℤ) : ∃ A : Multiset ℂ, (∀ a, a ∈ A ↔ Ex ρ.π (unipotentRadicalGL μ _) (Jac.tG v μ) a) ∧
    ∀ y, aeval (ρ.π (Jac.tG v μ)) (pr A) y ∈ cv ρ.π (unipotentRadicalGL μ (Fv F v)) := by
  let D := glD v ι
  obtain ⟨Q, a, b⟩ := cen_poly (D.jac_adm (admissible_of_smooth_irreducible_GL v _ g.1 g.2) (μ := μ) trivial) (D.jac_fg trivial g.1 (irr_fg g.2))
    (z := ⟨D.t μ, D.t_L trivial μ⟩) fun g => Subtype.ext (D.t_comm trivial g.2)
  refine ex_poly a.ne_zero fun y => (Submodule.Quotient.mk_eq_zero (cv ρ.π (D.U μ))).1 ?_
  have := map_aeval_of_intertwining (cv ρ.π (D.U μ)).mkQ (a := ρ.π (D.t μ)) (b := D.jac ρ.π μ ⟨D.t μ, D.t_L trivial μ⟩) (fun _ => rfl) Q y
  rwa [b, SquareIntegrableExponents.gl_t] at this
def IsRealExponent (ρ : Rp (GLv ι v)) (μ : ι → ℤ) (x : ℝ) : Prop :=
  ∃ z, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL μ _) (Jac.tG v μ) z ∧ ‖z‖ = qv v ^ (-(S μ μ / 2 + x))
theorem finite_isRealExponent {ρ : Rp (GLv ι v)} (g : ρ.Good) (μ) : {x | IsRealExponent ρ μ x}.Finite := by
  obtain ⟨A, a, -⟩ := exists_jacquet_exponent_polynomial g μ
  refine (A.finite_toSet.image fun z => -Real.logb (qv v) ‖z‖ - S μ μ / 2).subset ?_
  rintro x ⟨z, b, c⟩
  exact ⟨z, (a z).2 b.ex, by simp only [c, Real.logb_rpow (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne']; ring⟩
variable {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
theorem exponent_tensor_split (g : ∀ i, (σ i).Good) {κ : Fin n → ℤ} {z} (h : HasInvariantEigenfunctional (nT σ) ((BlockJacquetDatum v β).U κ) ((BlockJacquetDatum v β).t κ) z) :
    ∃ ζ : Fin β.r → ℂ, (∀ i, HasInvariantEigenfunctional (σ i).π (unipotentRadicalGL (fun a => κ a.1) _) (Jac.tG v fun a => κ a.1) (ζ i)) ∧
      ‖z‖ = qv v ^ (-(S (mu β) κ / 2 : ℝ)) * ∏ i, ‖ζ i‖ := by
  classical
  obtain ⟨l, l0, h1, h2⟩ := h
  obtain ⟨c, c1, c2⟩ := SquareIntegrableExponents.act_t (σ := σ) (x := κ)
  let T := fun i => tensorBlockRep σ (Pi.mulSingle i (lt β v κ i))
  let C : ((⨂[ℂ] i, (σ i).Y) →ₗ[ℂ] ℂ) → Prop := fun l => (∀ i, ∀ u ∈ unipotentRadicalGL (fun a : β.B i => κ a.1) (Fv F v), ∀ y,
    l (tensorBlockRep σ (Pi.mulSingle i u) y) = l y) ∧ ∀ y, c * l (tensorBlockRep σ (lt β v κ) y) = z * l y
  have cm : ∀ i j u, (j = i → u = lt β v κ j) → ∀ y, tensorBlockRep σ (Pi.mulSingle j u) (T i y) = T i (tensorBlockRep σ (Pi.mulSingle j u) y) :=
    fun i j u e y => by
      rw [← pi_mul, ← pi_mul]; congr 2
      by_cases k : j = i
      · subst k; rw [e rfl]
      · exact Pi.mulSingle_commute k _ _
  have st : ∀ i l (a : ℂ), C l → C (l ∘ₗ (T i - a • 1)) := fun i l a ⟨p, q⟩ => ⟨fun j u hu y => by
    by_cases k : j = i
    · subst k
      have := p j (lt β v κ j * u * (lt β v κ j)⁻¹) (mem_unipotentRadicalGL.2 fun a b l => by
        rw [lt, ← tG_map_neg]; simp only [Units.val_mul, uniformizerTorus_val, diagonal_mul, mul_diagonal, mem_unipotentRadicalGL.1 hu a b l]
        by_cases e : a = b
        · subst e; simp [zpow_ne_zero]
        · simp [e]) (T j y)
      rw [← pi_mul, ← Pi.mulSingle_mul, inv_mul_cancel_right, Pi.mulSingle_mul, pi_mul] at this
      simp [p j u hu, T, this]
    · simp [p j u hu, ← cm i j u (absurd · k)], fun y => by
      have : T i (tensorBlockRep σ (lt β v κ) y) = tensorBlockRep σ (lt β v κ) (T i y) := by
        rw [← pi_mul, ← pi_mul]; congr 2; funext j
        by_cases k : j = i
        · subst k; simp
        · simp [k]
      simp [this, mul_sub, q, mul_left_comm c, mul_left_comm z]⟩
  have kill : ∀ i, ∃ A, ∀ l, C l → ∀ y, l (aeval (T i) (pr A) y) = 0 := fun i => by
    obtain ⟨A, -, a⟩ := exists_jacquet_exponent_polynomial (g i) fun a => κ a.1
    refine ⟨A, fun l c y => ?_⟩
    induction y using PiTensorProduct.induction_on with
    | add x y p q => simp [p, q]
    | smul_tprod r x =>
      rw [map_smul, map_smul, ← Red.emb_self σ x i, ← map_aeval_of_intertwining _ (b := T i) fun y => emb_eq σ x i _ y trivial]
      exact smul_eq_zero_of_right _ (SquareIntegrableExponents.map_eq_zero_of_mem_coinvariantKernel (q := l ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap x i)
        (fun u hu w => (congrArg l (emb_eq σ x i u w trivial)).trans (c.1 i u hu _)) (a _))
  have key : ∀ s : Finset (Fin β.r), ∃ l, ∃ ζ : Fin β.r → ℂ, C l ∧ l ≠ 0 ∧ ∀ i ∈ s, ∀ y, l (T i y) = ζ i * l y := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨l, 0, ⟨fun i u hu y => ?_, fun y => ?_⟩, l0, by simp⟩
      · have m : Pi.mulSingle i u ∈ (BlockJacquetDatum v β).U κ := mem_unipotentRadicalGL.2 fun a b k => by
          rw [DB_phi_eq_levi, lev_single]; split_ifs with c
          · rw [mem_unipotentRadicalGL.1 hu ⟨a, c.1⟩ ⟨b, c.2⟩ k]; simp [one_apply]
          · rfl
        have := h1 _ m y
        rwa [tw_apply, dl_inv_eq_one_of_mem_G0 ((BlockJacquetDatum v β).U_le_G0 trivial m), Units.val_one, one_smul] at this
      · rw [← h2, nT_eq_act_zero, SquareIntegrableExponents.DB_t_eq_lt, c2]; simp
    | insert i s hi ih =>
      obtain ⟨l, ζ, a, b, e⟩ := ih
      obtain ⟨A, hA⟩ := kill i
      obtain ⟨l', w, ⟨a', e'⟩, b', f⟩ := eig (T := T i) (fun l => C l ∧ ∀ j ∈ s, ∀ y, l (T j y) = ζ j * l y)
        (fun l a c => ⟨st i l a c.1, fun j hj y => by
          have := cm i j _ (fun _ => rfl) y
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
          rw [show T i (T j y) = T j (T i y) from this.symm, c.2 j hj, c.2 j hj, smul_eq_mul, smul_eq_mul]; ring⟩) A l ⟨a, e⟩ b (hA l a)
      refine ⟨l', Function.update ζ i w, a', b', fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (by rintro rfl; exact hi hj')]; exact e' j hj'
  obtain ⟨l, ζ, a, b, e⟩ := key Finset.univ
  obtain ⟨y, hy⟩ : ∃ y, l (PiTensorProduct.tprod ℂ y) ≠ 0 := by
    by_contra! k; exact b (PiTensorProduct.ext (MultilinearMap.ext k))
  refine ⟨ζ, fun i => ⟨l ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i, fun k => hy (Red.emb_self σ y i ▸ LinearMap.congr_fun k (y i)),
    fun u hu w => (congrArg l (emb_eq σ y i u w trivial)).trans (a.1 i u hu _),
    fun w => (congrArg l (emb_eq σ y i _ w trivial)).trans (e i (by simp) _)⟩, ?_⟩
  have : ∀ s : Finset (Fin β.r), ∀ w, l (tensorBlockRep σ (fun i => if i ∈ s then lt β v κ i else 1) w) = (∏ i ∈ s, ζ i) * l w := fun s => by
    induction s using Finset.induction_on with
    | empty => intro w; simp [show (fun _ => 1 : ∀ i, GLv (β.B i) v) = 1 from rfl]
    | insert i s hi ih =>
      intro w
      rw [Finset.prod_insert hi, mul_assoc, ← ih, ← e i (by simp), ← pi_mul]; congr 3; funext j
      by_cases k : j = i
      · subst k; simp [hi]
      · simp [k]
  have := this Finset.univ (PiTensorProduct.tprod ℂ y)
  simp only [Finset.mem_univ, if_true] at this
  rw [← c1, ← norm_prod, ← norm_mul, mul_right_cancel₀ hy ((a.2 _).symm.trans ((congrArg (c * ·) this).trans (mul_assoc _ _ _).symm))]
theorem sum_S (κ : Fin n → ℤ) : 2 * (S κ κ - SS' 0 κ (mu β) κ) + S (mu β) κ + ∑ i, S (fun a : β.B i => κ a.1) (fun a => κ a.1) = S κ κ := by
  have : ∑ i, S (fun a : β.B i => κ a.1) (fun a => κ a.1) = ∑ a, ∑ b, if β.blk b = β.blk a ∧ κ b < κ a then κ a - κ b else 0 := by
    rw [← Fintype.sum_fiberwise β.blk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_subtype (Finset.univ.filter fun b => β.blk b = i) (by simp) fun b => if κ b < κ a then κ a - κ b else 0,
      Finset.sum_filter, a.2]
    simp only [ite_and]
  rw [this]
  have z : ∀ f : Fin n → Fin n → ℤ, (∀ a b, f a b + f b a = 0) → ∑ a, ∑ b, f a b = 0 := fun f h => by
    have : ∑ a, ∑ b, f a b + ∑ a, ∑ b, f b a = 0 := by simp [← Finset.sum_add_distrib, h]
    rw [Finset.sum_comm (f := fun a b => f b a)] at this; omega
  have := z (fun a b => (if κ b < κ a then κ a - κ b else 0) - 2 * (if κ b < κ a ∧ mu β b ≤ mu β a then κ a - κ b else 0) +
    (if mu β b < mu β a then κ a - κ b else 0) + if β.blk b = β.blk a ∧ κ b < κ a then κ a - κ b else 0) fun a b => by
    simp only [mu, Fin.ext_iff]; split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
  simp only [S, SS', Pi.zero_apply, and_true]; omega
theorem exponent_of_induced (g : ∀ i, (σ i).Good) {μ z} (h : Xp (parabolicProduct β σ).π μ z) : ∃ (s : Equiv.Perm (Fin n)) (x : Fin β.r → ℝ),
    (∀ i, IsRealExponent (σ i) (fun a => μ (s a.1)) (x i)) ∧ ‖z‖ = qv v ^ (-(S μ μ / 2 + ∑ i, x i)) := by
  have sm := smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten g)
  obtain ⟨s, -, z1, x1, n1⟩ := SquareIntegrableExponents.geoEx (lv β) sm (κ := μ) (x := μ) (z := z) (fun a b _ => id) (glDatum_torus_eq₂ (v := v) μ ▸
    Ex.inj ((glD v _).exh trivial) (Ld.ind_adm g).1 (smooth_leviInducedRepresentation _) (T := Submodule.inclusion (ind_eq σ).ge)
      (fun _ _ _ => rfl) (Submodule.inclusion_injective _) h)
  obtain ⟨ζ, a, n2⟩ := exponent_tensor_split g (x1.qe _ sm (irr_tw (irred_ten g)) trivial trivial fun a b r => r.2)
  have q := residueCard_pos₃ v
  have nz : ∀ i, 0 < ‖ζ i‖ := fun i => norm_pos_iff.2 fun e => let ⟨l, l0, _, b⟩ := a i
    l0 (LinearMap.ext fun y => by rw [← pi_inv' (π := (σ i).π) _ y, b, e, zero_mul]; rfl)
  let κ := μ ∘ s.symm
  refine ⟨s.symm, fun i => -Real.logb (qv v) ‖ζ i‖ - S (fun a : β.B i => κ a.1) (fun a => κ a.1) / 2,
    fun i => ⟨_, a i, by
      show _ = qv v ^ (-((S (fun a : β.B i => κ a.1) (fun a => κ a.1) : ℝ) / 2 + (_ - _)))
      rw [add_sub_cancel, neg_neg, Real.rpow_logb q (one_lt_residueCard₇ v).ne' (nz i)]⟩, ?_⟩
  have e1 : SS' 0 μ (mu β ∘ s) μ = SS' 0 κ (mu β) κ :=
    Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => by simp [κ]
  have e2 := congrArg (Int.cast (R := ℝ)) (sum_S (β := β) κ)
  rw [n1, n2, SquareIntegrableExponents.leviRootSum_zero_eq_rootSum, e1, ← SquareIntegrableExponents.S_perm s.symm μ μ, Finset.prod_congr rfl fun i _ =>
    (Real.rpow_logb q (one_lt_residueCard₇ v).ne' (nz i)).symm, ← Real.rpow_sum_of_pos q, ← Real.rpow_add q, ← Real.rpow_add q]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
  push_cast at e2; linarith
theorem reindex_iso_reindex (e e' : Fin k ≃ ι) (ρ : Rp (GLv ι v)) : AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ρ) (reidx e' ρ) := by
  let s : Equiv.Perm (Fin k) := e.trans e'.symm
  refine ⟨LinearEquiv.ofBijective (ρ.π (rx e' (permGL _ s)⁻¹)) (ρ.π.apply_bijective _), fun g (y : ρ.Y) => ?_⟩
  show ρ.π _ (ρ.π (rx e g) y) = ρ.π (rx e' g) (ρ.π _ y)
  rw [← pi_mul, ← pi_mul, ← map_mul, show rx e g = rx e' (permGL _ s * g * (permGL _ s)⁻¹) from Units.ext (Matrix.ext fun a b => by
    rw [reindexGL_val₅, reindexGL_val₅, ← perm_conj_apply₂ s]; simp [s]), ← map_mul]
  congr 3; group
theorem Wh_reidx_independent (e e' : Fin k ≃ ι) (ρ : Rp (GLv ι v)) : Wh (reidx e ρ) ψ = Wh (reidx e' ρ) ψ :=
  (Ld.whittakerModel_subset_of_iso₂ (reindex_iso_reindex e' e ρ)).antisymm (Ld.whittakerModel_subset_of_iso₂ (reindex_iso_reindex e e' ρ))
theorem whittakerFunctional_iff_reindex [LinearOrder ι] (e : Fin k ≃o ι) {ρ : Rp (GLv ι v)} {l} : BernsteinZelevinskyTheory.IsGLWhittakerFunctional ψ ρ.π l ↔ IsWhittakerFunctionalGL (reidx e.toEquiv ρ).π ψ l :=
  ⟨fun b u hu y => (b _ ((GelfandKazhdan.rI_unitriangular_iff_uniT e u).2 hu) y).trans (by rw [GelfandKazhdan.supA_rI]; rfl), fun b u hu y => by
    obtain ⟨u, rfl⟩ := (GelfandKazhdan.rI v e.toEquiv).surjective u
    rw [GelfandKazhdan.supA_rI]; exact b u ((GelfandKazhdan.rI_unitriangular_iff_uniT e u).1 hu) _⟩
theorem generic_of_generic_reindex [LinearOrder ι] {ρ : Rp (GLv ι v)} (h : Generic (reindexToFin ρ) ψ) : BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π := by
  rw [AutomorphicRepresentationsGL.Generic, reindexToFin, Wh_reidx_independent _ (monoEquivOfFin ι rfl).toEquiv] at h
  exact (Ld.gen_iff.1 h).imp fun l a => ⟨a.1, (whittakerFunctional_iff_reindex _).2 a.2⟩
theorem wt_ind (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : ∀ i, (σ i).Good) (w : ∀ i, Generic (reindexToFin (σ i)) ψ) : HasWhittakerTypeFunctional (parabolicProduct β σ) ψ := by
  obtain ⟨Λ, a, b⟩ := BernsteinZelevinskyTheory.exists_whittakerFunctional_blockInduced hc h1 g fun i => generic_of_generic_reindex (w i)
  refine ⟨Λ, hc, h1, Ld.ind_adm g, b, a, fun l hl => BernsteinZelevinskyTheory.whittakerFunctional_blockInduced_unique hc h1 g (fun i l l' p q => have k := good_reidx (monoEquivOfFin _ rfl).toEquiv (g i)
    whittaker_functional_unique hc h1 k.1 k.2 ((whittakerFunctional_iff_reindex _).1 p) ((whittakerFunctional_iff_reindex _).1 q)) b hl a, fun μ => ?_, ?_⟩
  · have : {x : ℝ | ∃ (s : Equiv.Perm (Fin n)) (y : Fin β.r → ℝ), (∀ i, IsRealExponent (σ i) (fun a => μ (s a.1)) (y i)) ∧
        x = qv v ^ (-(S μ μ / 2 + ∑ i, y i))}.Finite := by
      rw [Set.setOf_exists]
      refine Set.finite_iUnion fun s => ((Set.Finite.pi' fun i => finite_isRealExponent (g i) fun a => μ (s a.1)).image _).subset
        fun _ ⟨y, a, b⟩ => ⟨y, a, b.symm⟩
    obtain ⟨x, x0, hx⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff this).nonempty
    have : ¬ Xp (parabolicProduct β σ).π μ x := fun h => hx (by simpa [abs_of_pos (show 0 < x from x0)] using exponent_of_induced g h)
    simp only [Xp, Ex, not_forall] at this
    obtain ⟨p, a, b⟩ := this
    exact ⟨p, by rintro rfl; simp at b, a⟩
  · choose c hc using fun i => Ld.ex_cc (g i) (-1)
    refine ⟨∏ i, c i, LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)⟩
    have := (mem_I.1 f.2).2 (fun i => GeneralLinearGroup.scalar _ (-1)) (GeneralLinearGroup.scalar _ (-1)) x
      ⟨fun a b h => by simp [diagonal_apply, show a ≠ b by rintro rfl; exact lt_irrefl _ h],
        fun i a b => by simp [diagonal_apply, Subtype.ext_iff]⟩
    show f.1 (x * _) = (∏ i, c i) • f.1 x
    rw [← GeneralLinearGroup.scalar_commute, this, act, show (fun i => (σ i).π (GeneralLinearGroup.scalar _ (-1))) =
      fun i => c i • (1 : Module.End ℂ (σ i).Y) from funext hc, Lc.map_smul', PiTensorProduct.map_one]
    simp [det_neg]
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {P Pd D Dd : ℂ[X]} {ε : ℂ → ℂ}
theorem LL_congr_of_Wh_eq {ρ τ : Rp (GG n v)} {ρ' τ' : Rp (GG m v)} (a : ∀ χ, Wh ρ χ = Wh τ χ) (b : ∀ χ, Wh ρ' χ = Wh τ' χ) :
    LL ρ ρ' ψ P ↔ LL τ τ' ψ P := by simp only [LL, ZetaIntegralFamily, a, b]
def IsReindexedLPolynomial (ρ : Rp (GLv ι v)) (ρ' : Rp (GLv ι' v)) (ψ : AddChar (Fv F v) Circle) (P : ℂ[X]) : Prop := LL (reindexToFin ρ) (reindexToFin ρ') ψ P
theorem lPolynomial_reindex_iff {ρ : Rp (GLv ι v)} {ρ' : Rp (GLv ι' v)} (e : Fin n ≃ ι) (e' : Fin m ≃ ι') :
    LL (reidx e ρ) (reidx e' ρ') ψ P ↔ IsReindexedLPolynomial ρ ρ' ψ P := by
  obtain rfl : n = Fintype.card ι := by simpa using Fintype.card_congr e
  obtain rfl : m = Fintype.card ι' := by simpa using Fintype.card_congr e'
  exact LL_congr_of_Wh_eq (fun _ => Wh_reidx_independent _ _ _) fun _ => Wh_reidx_independent _ _ _
theorem lPolynomial_thetaTwist_iff_dual {ρ : Rp (GLv ι v)} {ρ' : Rp (GLv ι' v)} : LL (th (reindexToFin ρ)) (th (reindexToFin ρ')) ψ P ↔ IsReindexedLPolynomial (du ρ) (du ρ') ψ P :=
  lPolynomial_reindex_iff (ρ := du ρ) (ρ' := du ρ') (Fin.revPerm.trans (Fintype.equivFin ι).symm) (Fin.revPerm.trans (Fintype.equivFin ι').symm)
theorem mono_mul {a b : ℂ → ℂ} : Mono v a → Mono v b → Mono v fun s => a s * b s := fun ⟨c, f, c0, h⟩ ⟨d, g, d0, k⟩ =>
  ⟨c * d, f + g, mul_ne_zero c0 d0, fun s => by
    beta_reduce
    rw [h, k, show -(((f + g : ℤ) : ℂ) * s) = -(f * s) + -(g * s) by push_cast; ring, Complex.cpow_add _ _ qc0]; ring⟩
theorem mono_const {c : ℂ} (h : c ≠ 0) : Mono v fun _ => c := ⟨c, 0, h, by simp⟩
theorem mono_prod {I : Type} (s : Finset I) {a : I → ℂ → ℂ} (h : ∀ i, Mono v (a i)) : Mono v fun z => ∏ i ∈ s, a i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mono_const one_ne_zero
  | insert i s hi ih => simpa [Finset.prod_insert hi] using mono_mul (h i) ih
theorem laurent_residuePower_zpow (f : ℤ) : La v fun s => Xs v s ^ f := by
  obtain ⟨N, rfl | rfl⟩ := f.eq_nat_or_neg
  · simpa using isLaurentPolynomialIn_eval (x := Xs v) (X ^ N)
  · convert La.pow (isLaurentInNegPow_residueCard_cpow (v := v)) N using 2 with s
    simp [Xs, Complex.cpow_neg]
theorem laurent_and_inv_of_monomial {a} : Mono v a → La v a ∧ La v fun s => (a s)⁻¹ := fun ⟨c, f, _, h⟩ => by
  have : ∀ s, a s = c * Xs v s ^ f := fun s => by rw [h, Xs, ← Complex.cpow_int_mul]; congr 2; ring
  exact ⟨funext this ▸ (isLaurentPolynomialIn_const c).mul (laurent_residuePower_zpow f), by
    simp only [this, mul_inv, ← _root_.zpow_neg]; exact (isLaurentPolynomialIn_const _).mul (laurent_residuePower_zpow _)⟩
def IsGammaUpToUnit (v : Pl F) (ε : ℂ → ℂ) (P Pd D Dd : ℂ[X]) : Prop := La v ε ∧ ∃ u, Mono v u ∧
  ∀ s, ε s * P.eval (Xs v s) * Dd.eval (Xs v (1 - s)) = u s * D.eval (Xs v s) * Pd.eval (Xs v (1 - s))
theorem dvd_of {a b : ℂ → ℂ} (ha : La v a) (hb : La v b) (h0 : P.eval 0 ≠ 0) (e : ∀ s, a s * P.eval (Xs v s) = D.eval (Xs v s) * b s)
    (h : ∀ s, P.eval (Xs v s) = 0 → b s ≠ 0) : P ∣ D := by
  obtain ⟨p, N, hp⟩ := hb
  have : P ∣ D * p := dvd_of_laurent_quotient h0 (ha.mul (isLaurentPolynomialIn_eval (X ^ N))) fun s => by
    simp only [eval_mul, ← hp, Pi.mul_apply, eval_pow, eval_X]; linear_combination (-Xs v s ^ N) * e s
  refine ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z => ?_).dvd_of_dvd_mul_right this
  by_cases z0 : z = 0
  · simp [z0, h0]
  obtain ⟨s, rfl⟩ : ∃ s, Xs v s = z := ⟨-(Complex.log z / Complex.log (qv v)), by
    rw [Xs, neg_neg, Complex.cpow_def_of_ne_zero qc0, mul_div_cancel₀, Complex.exp_log z0]
    rw [← Complex.ofReal_log (residueCard_pos₃ v).le]; exact_mod_cast (Real.log_pos (one_lt_residueCard₇ v)).ne'⟩
  simp only [coe_aeval_eq_eval, ← hp]
  exact or_iff_not_imp_left.2 fun e => mul_ne_zero (h s (not_not.1 e)) (pow_ne_zero _ z0)
theorem IsGammaUpToUnit.dvd (h : IsGammaUpToUnit v ε P Pd D Dd) (h0 : P.eval 0 ≠ 0) (c : ∀ s, P.eval (Xs v s) = 0 → Pd.eval (Xs v (1 - s)) ≠ 0) : P ∣ D := by
  obtain ⟨a, u, b, e⟩ := h
  refine dvd_of ((a.mul (La.refl (isLaurentPolynomialIn_eval Dd))).mul (laurent_and_inv_of_monomial b).2) (La.refl (isLaurentPolynomialIn_eval Pd)) h0 (fun s => ?_) c
  have := b.ne s
  simp only [Pi.mul_apply]; field_simp; linear_combination e s
theorem Sub.trans {a b c : Rp (GG n v)} (h : Sub a b ψ) (h' : Sub b c ψ) : Sub a c ψ := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
end
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {β : Blocks n} {β' : Blocks m} {π : ∀ i, Rp (GLv (β.B i) x.v)}
  {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {P Pd : ℂ[X]} {ε : ℂ → ℂ}
theorem card_B (i) : 0 < Fintype.card (β.B i) := let ⟨a, h⟩ := β.surj i; Fintype.card_pos_iff.2 ⟨⟨a, h⟩⟩
def HasIrreducibleGenericBlocks (π : ∀ i, Rp (GLv (β.B i) x.v)) (ψ : AddChar x.K Circle) : Prop := ∀ i, (π i).Good ∧ AutomorphicRepresentationsGL.Generic (reindexToFin (π i)) ψ
theorem HasIrreducibleGenericBlocks.wt (G : WeilDeligneTheory.GoodPsi x ψ) (h : HasIrreducibleGenericBlocks π ψ) : HasWhittakerTypeFunctional (parabolicProduct β π) ψ := wt_ind G.1 G.2 (fun i => (h i).1) fun i => (h i).2
theorem gam (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) (h : HasIrreducibleGenericBlocks π ψ) (h' : HasIrreducibleGenericBlocks π' ψ) {ρ ρ'} (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ)
    (a : Sub ρ (parabolicProduct β π) ψ) (a' : Sub ρ' (parabolicProduct β' π') ψ) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) {Q Qd : Fin β.r → Fin β'.r → ℂ[X]}
    (q : ∀ i j, IsReindexedLPolynomial (π i) (π' j) ψ (Q i j)) (qd : ∀ i j, IsReindexedLPolynomial (du (π i)) (du (π' j)) ψ (Qd i j)) :
    IsGammaUpToUnit x.v ε P Pd (∏ i, ∏ j, Q i j) (∏ i, ∏ j, Qd i j) := by
  obtain ⟨g, gg, gn, sg⟩ := exists_gen w
  have wg := wt_good G.1 G.2 gg gn
  have gf := fun i => good_reidx (Fintype.equivFin _).symm (h i).1
  have gf' := fun i => good_reidx (Fintype.equivFin _).symm (h' i).1
  have wf' := fun j => wt_good G.1 G.2 (gf' j) (h' j).2
  obtain ⟨_, _, _, L1⟩ := exists_LE hn hm wg w'
  obtain ⟨_, _, _, L2⟩ := exists_LE hn hm wg (h'.wt G)
  choose _ _ _ L3 using fun j => exists_LE hn (card_B j) wg (wf' j)
  choose _ _ _ L4 using fun j => exists_LE hn (card_B j) (h.wt G) (wf' j)
  choose Q5 Q5d η L5 using fun i j => exists_LE (card_B i) (card_B j) (wt_good G.1 G.2 (gf i) (h i).2) (wf' j)
  obtain ⟨c1, n1, e1⟩ := cmp w w' wg w' sg .rfl L L1
  obtain ⟨c2, n2, e2⟩ := cmp wg (h'.wt G) wg w' .rfl a' L2 L1
  choose c3 n3 e3 using fun j => cmp (h.wt G) (wf' j) wg (wf' j) (sg.trans a) .rfl (L4 j) (L3 j)
  have e4 := gamMul ((J x m n β' π' g ψ _ _ _ _ _ _ hm hn G h' gg gn).2 L2 L3) (LE.one L2).2 fun j => (LE.one (L3 j)).2
  have e5 := fun j => gamMul ((J x n _ β π _ ψ _ _ _ _ _ _ hn (card_B j) G h (gf' j) (h' j).2).1 (L4 j) fun i => L5 i j)
    (LE.one (L4 j)).2 fun i => (LE.one (L5 i j)).2
  obtain rfl : Q = Q5 := funext₂ fun i j => (q i j).uniq (lPolynomial_of_lEpsilonFactors G.1 G.2 (gf i).1 (gf' j).1 (L5 i j)).1
  obtain rfl : Qd = Q5d := funext₂ fun i j => LL.uniq (qd i j) (lPolynomial_thetaTwist_iff_dual.1 (lPolynomial_of_lEpsilonFactors G.1 G.2 (gf i).1 (gf' j).1 (L5 i j)).2)
  have mu := mono_mul (mono_const (c := c1 / c2 / ∏ j, c3 j) (div_ne_zero (div_ne_zero n1 n2) (Finset.prod_ne_zero_iff.2 fun j _ => n3 j)))
    (mono_prod Finset.univ fun j => mono_prod Finset.univ fun i => Ja.mono_LE (gf i) (gf' j) G.1 G.2 (h i).2 (h' j).2 (L5 i j))
  refine ⟨epsilon_laurent_of_lEpsilonFactors w w' L, _, mu, congrFun (La.ext (((epsilon_laurent_of_lEpsilonFactors w w' L).mul (isLaurentPolynomialIn_eval _)).mul (La.refl (isLaurentPolynomialIn_eval _)))
    (((laurent_and_inv_of_monomial mu).1.mul (isLaurentPolynomialIn_eval _)).mul (La.refl (isLaurentPolynomialIn_eval _))) ?_)⟩
  filter_upwards [e1, e2, eventually_all.2 e3, e4, eventually_all.2 e5, ev_refl (v := x.v) (LE.one L).2,
    eventually_all.2 fun i => eventually_all.2 fun j => ev_refl (v := x.v) (LE.one (L5 i j)).2] with s e1 e2 e3 e4 e5 p q
  have k : gm x.v P Pd ε s = c1 / c2 / (∏ j, c3 j) * ∏ j, ∏ i, gm x.v (Q i j) (Qd i j) (η i j) s := by
    have := Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => n3 j
    simp only [← e5, e3, Finset.prod_mul_distrib, ← e4, e2, e1]; field_simp
  have : ∏ j, ∏ i, (Qd i j).eval (Xs x.v (1 - s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i _ => q i j
  simp only [gm, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← mul_div_assoc] at k
  rw [div_eq_div_iff p this] at k
  simp only [Pi.mul_apply, eval_prod]
  rw [Finset.prod_comm (f := fun i j => (Qd i j).eval _), Finset.prod_comm (f := fun i j => (Q i j).eval _), k]; ring
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {P : ℂ[X]} {t y : ℝ}
def SatisfiesTemperedBound (ρ : Rp (GLv ι v)) (t : ℝ) : Prop := ∀ μ x, IsRealExponent ρ μ x → t * (∑ a, μ a : ℤ) ≤ x
theorem isRealExponent_of_twist {ρ : Rp (GLv ι v)} {c : ℂ} {μ} : IsRealExponent (ρ.tw c) μ y → IsRealExponent ρ μ (y - c.re * (∑ a, μ a : ℤ)) := fun ⟨z, q, e⟩ => by
  have n0 : (‖(Jac.tG v μ).val.det‖ : ℂ) ^ c ≠ 0 := fun e => Lc.norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
  refine ⟨_, q.comp (ρ := ρ.π) (c := ((‖(Jac.tG v μ).val.det‖ : ℂ) ^ c)⁻¹) LinearMap.id Function.surjective_id
    (fun u hu => ⟨u, hu, fun y => by simp [Rp.tw, (mem_unipotentRadicalGL.1 hu).det]⟩) fun y => by
      simp [Rp.tw, smul_smul, inv_mul_cancel₀ n0], ?_⟩
  rw [norm_mul, norm_inv, SquareIntegrableExponents.norm_norm_det_torus_cpow, e, ← Real.rpow_neg (residueCard_pos₃ v).le, ← Real.rpow_add (residueCard_pos₃ v)]; congr 1; ring
theorem S_neg (μ : ι → ℤ) : S (-μ) (-μ) = S μ μ := by
  rw [S, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; split_ifs <;> ring
theorem SatisfiesTemperedBound.du {ρ : Rp (GLv ι v)} (h : SatisfiesTemperedBound ρ t) : SatisfiesTemperedBound (du ρ) (-t) := fun μ x ⟨z, ⟨l, l0, a, b⟩, e⟩ => by
  have := h (-μ) x ⟨z, ⟨l, l0, fun u hu => a (it u) (mem_unipotentRadicalGL.2 fun a b l =>
    (mem_unipotentRadicalGL.1 (inv_mem hu) b a (by simpa using l)).trans (by simp [one_apply, eq_comm])), fun y => by
      refine .trans (congrArg (fun g => l (ρ.π g y)) (Units.ext ?_)) (b y)
      show _ = ((Jac.tG v μ)⁻¹).valᵀ
      rw [← tG_map_neg]; exact (diagonal_transpose _).symm⟩,
    by rwa [S_neg]⟩
  simpa using this
theorem SatisfiesTemperedBound.satisfiesTemperedBound_of_reindex (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} (h : SatisfiesTemperedBound (reidx e ρ) t) : SatisfiesTemperedBound ρ t := fun μ x ⟨z, q, k⟩ => by
  rw [← Equiv.sum_comp e μ]; exact h (μ ∘ e) x ⟨z, q.rx e, by rwa [SquareIntegrableExponents.S_perm]⟩
theorem reindex_reindex_symm₂ (e : ι' ≃ ι) (ρ : Rp (GLv ι' v)) : reidx e (reidx e.symm ρ) = ρ :=
  congrArg (Rp.mk ρ.Y) (MonoidHom.ext fun g => congrArg ρ.π (Lc.rx_rx_symm e.symm g))
theorem SatisfiesTemperedBound.rx (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} (h : SatisfiesTemperedBound ρ t) : SatisfiesTemperedBound (reidx e ρ) t :=
  SatisfiesTemperedBound.satisfiesTemperedBound_of_reindex e.symm (by rwa [show reidx e.symm (reidx e ρ) = ρ from reindex_reindex_symm₂ e.symm ρ])
theorem of_hc {ρ : Rp (GLv ι v)} {d : ℝ} (d0 : 0 ≤ d) (h : SquareIntegrableExponents.HasExponentFormula ρ d t) : SatisfiesTemperedBound ρ t := fun μ x ⟨z, q, k⟩ => by
  have := (h μ μ z (fun _ _ => id) q).symm.trans k
  rw [Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'] at this
  have s : (0 : ℝ) ≤ S μ μ := by
    exact_mod_cast Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> omega
  have : 0 ≤ 1 / d * S μ μ := by positivity
  linarith
theorem star_t (μ : Fin n → ℤ) : starGL (tμ n v μ) = tμ n v fun a => -μ a.rev := Units.ext (Matrix.ext fun a b => by
  rw [starGL_val, ← tμ_neg]; simp [tμ, diagonalGL_val, diagonal_apply, eq_comm]; split_ifs with e <;> simp [e])
theorem cv_radGL_neg_rev_le_cv_th {ρ : Rp (GG n v)} (μ : Fin n → ℤ) : cv ρ.π (unipotentRadicalGL (fun a => -μ a.rev) (Fv F v)) ≤ cv (th ρ).π (unipotentRadicalGL μ _) :=
  coinvariantsKer_le₂ fun u hu y => by
    have := action_sub_mem_coinvariantsKer (π := (th ρ).π) (show starGL u ∈ unipotentRadicalGL μ _ from mem_unipotentRadicalGL.2 fun a b l => by
      rw [starGL_val, mem_unipotentRadicalGL.1 (inv_mem hu) _ _ (by simpa using l)]; simp [one_apply, eq_comm]) y
    rwa [th_pi, starGL_starGL] at this
theorem diagonalExponent_neg_rev {ρ : Rp (GG n v)} {μ z} (h : Xp (th ρ).π μ z) : Xp ρ.π (fun a => -μ a.rev) z :=
  fun p hp => h p fun y => by rw [th_pi, star_t]; exact cv_radGL_neg_rev_le_cv_th μ (hp y)
theorem HasWhittakerTypeFunctional.th {ρ : Rp (GG n v)} : HasWhittakerTypeFunctional ρ ψ → HasWhittakerTypeFunctional (th ρ) ψ := fun ⟨Λ, S⟩ => inv_inv ψ ▸ HasWhittakerTypeFunctional.flip
  ⟨Λ, cont_inv S.c, inv_ne_one.2 S.c1, ⟨smooth_thetaTwist S.s, fun J o =>
    let ⟨W, f, h⟩ := S.a.2 (J.comap (it.comp (rx Fin.revPerm))) (o.preimage starGL_cont)
    ⟨W, f, fun y hy => h y fun g hg => by have := hy _ hg; rwa [show (Red.th ρ).π _ = ρ.π (starGL (starGL g)) from rfl,
      starGL_starGL] at this⟩⟩, Ld.whittakerFunctional_transposeInverse_iff.2 S.w, S.ne, fun l h => S.u l (Ld.whittakerFunctional_transposeInverse_iff.1 h),
    fun μ => (S.p _).imp fun Q h => ⟨h.1, fun y => by rw [th_pi, star_t]; exact cv_radGL_neg_rev_le_cv_th μ (h.2 y)⟩,
    S.z.imp fun c e => by
      rw [← e, th_pi]; congr 1
      rw [show GeneralLinearGroup.scalar (Fin n) (-1 : (Fv F v)ˣ) = -1 from Units.ext (by simp [← diagonal_neg])]
      exact Units.ext (Matrix.ext fun a b => by simp [starGL_val, one_apply, eq_comm])⟩
theorem fundamentalCoweight_form_and_sum {j} (h : j ≤ n) : S (om n j) (om n j) = j * (n - j) ∧ ∑ a, om n j a = j := by
  have e : ∑ a, om n j a = j := by
    simp only [om, Finset.sum_boole]; rw [Fin.card_filter_val_lt, min_eq_right h]
  refine ⟨?_, e⟩
  have : S (om n j) (om n j) = ∑ a, ∑ b, om n j a * (1 - om n j b) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp only [om]; split_ifs <;> simp_all
  simp [this, ← Finset.mul_sum, ← Finset.sum_mul, e]
variable {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
def FX (σ : ∀ i, Rp (GLv (β.B i) v)) : Set ((Fin β.r → ℤ) × ℝ) := {p | ∃ μ : Fin n → ℤ, (∀ a, μ a ∈ Set.Icc (-1 : ℤ) 1) ∧
  ∃ y : Fin β.r → ℝ, (∀ i, IsRealExponent (σ i) (fun a => μ a.1) (y i)) ∧ p = (fun i => ∑ a : β.B i, μ a.1, ∑ i, y i)}
theorem finite_exponentSet_of_good (g : ∀ i, (σ i).Good) : (FX σ).Finite :=
  ((Set.Finite.pi' fun _ => Set.finite_Icc (-1 : ℤ) 1).biUnion fun μ _ => (Set.Finite.pi' fun i => finite_isRealExponent (g i) fun a => μ a.1).image
    fun y => ((fun i => ∑ a : β.B i, μ a.1, ∑ i, y i) : (Fin β.r → ℤ) × ℝ)).subset
    fun _ ⟨μ, a, y, b, e⟩ => Set.mem_biUnion a ((Set.mem_image _ _ _).2 ⟨y, b, e.symm⟩)
theorem exponentSet_satisfiesTemperedBound {t : Fin β.r → ℝ} (h : ∀ i, SatisfiesTemperedBound (σ i) (t i)) {p} : p ∈ FX σ → ∑ i, t i * p.1 i ≤ p.2 := by
  rintro ⟨μ, -, y, b, rfl⟩; exact Finset.sum_le_sum fun i _ => h i _ _ (b i)
theorem fin_tw (ρ : Rp (GLv ι v)) (c) : (reindexToFin ρ).tw c = reindexToFin (ρ.tw c) := congrArg (Rp.mk ρ.Y) (MonoidHom.ext fun g =>
  congrArg (fun d : Fv F v => (‖d‖ : ℂ) ^ c • ρ.π (rx _ g)) (Lc.det_reindexGL₂ _ g).symm)
def tws (σ : ∀ i, Rp (GLv (β.B i) v)) (a : Fin β.r → ℤ) (u : ℂ) (i) : Rp (GLv (β.B i) v) := (σ i).tw (a i * u)
theorem norm_diagonalExponent_induced_twist {a u} (g : ∀ i, (tws σ a u i).Good) {μ z} (hμ : ∀ a, μ a ∈ Set.Icc (-1 : ℤ) 1) (h : Xp (parabolicProduct β (tws σ a u)).π μ z) :
    ∃ p ∈ FX σ, ∑ i, p.1 i = ∑ a, μ a ∧ ‖z‖ = qv v ^ (-(S μ μ / 2 + p.2 + u.re * (∑ i, a i * p.1 i : ℤ))) := by
  obtain ⟨s, x, b, e⟩ := exponent_of_induced g h
  refine ⟨_, ⟨μ ∘ s, fun _ => hμ _, _, fun i => isRealExponent_of_twist (b i), rfl⟩,
    (Fintype.sum_fiberwise β.blk _).trans (Equiv.sum_comp s μ), e.trans ?_⟩
  congr 1; simp [Finset.mul_sum, mul_assoc, mul_left_comm]; ring
end
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {β : Blocks n} {β' : Blocks m} {π : ∀ i, Rp (GLv (β.B i) x.v)}
  {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {P Pd : ℂ[X]}
theorem HasIrreducibleGenericBlocks.tws (h : HasIrreducibleGenericBlocks π ψ) (a u) : HasIrreducibleGenericBlocks (tws π a u) ψ := fun i => ⟨Lc.good_tw (h i).1 _, by
  obtain ⟨W, p, q⟩ := (h i).2
  exact fin_tw (π i) _ ▸ ⟨_, (Ld.whittakerModel_twist (reindexToFin (π i)) (a i * u)).ge (Set.mem_image_of_mem _ p),
    fun e => q (funext fun g => (mul_eq_zero.1 (congrFun e g)).resolve_left (normDetPow_ne_zero _ g))⟩⟩
theorem rpow_eq {j : ℕ} {a a' s : ℂ} {y y' : ℝ} (e : a * a' = (qv x.v : ℂ) ^ (j * (s - (n + m) / 2 + j)))
    (p : ‖a‖ = qv x.v ^ (-((j * (n - j) : ℤ) / 2 + y))) (q : ‖a'‖ = qv x.v ^ (-((j * (m - j) : ℤ) / 2 + y'))) :
    y + y' = -(j * s.re) := by
  have := congrArg norm e
  rw [norm_mul, p, q, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), ← Real.rpow_add (residueCard_pos₃ _),
    Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne'] at this
  simp at this; linarith
theorem fundamentalCoweight_mem_Icc (j a) : om n j a ∈ Set.Icc (-1 : ℤ) 1 ∧ -om n j a ∈ Set.Icc (-1 : ℤ) 1 := by unfold om; split_ifs <;> simp
theorem gen_pos (G : WeilDeligneTheory.GoodPsi x ψ) (hn : 0 < n) (h : HasIrreducibleGenericBlocks π ψ) (h' : HasIrreducibleGenericBlocks π' ψ) {t : Fin β.r → ℝ} {t' : Fin β'.r → ℝ} (T : ∀ i, SatisfiesTemperedBound (π i) (t i))
    (T' : ∀ i, SatisfiesTemperedBound (π' i) (t' i)) : ∃ a b, ∃ B : Set ℝ, B.Finite ∧ ∀ u : ℝ, u ∉ B → ∀ P Pd,
      LL (parabolicProduct β (tws π a u)) (parabolicProduct β' (tws π' b u)) ψ P → LL (th (parabolicProduct β (tws π a u))) (th (parabolicProduct β' (tws π' b u))) ψ Pd →
      ∀ s, P.eval (Xs x.v s) = 0 → Pd.eval (Xs x.v (1 - s)) ≠ 0 := by
  have f := finite_exponentSet_of_good fun i => (h i).1
  have f' := finite_exponentSet_of_good fun i => (h' i).1
  let Z := (FX π ×ˢ FX π') ×ˢ (FX π ×ˢ FX π')
  have fZ : Z.Finite := (f.prod f').prod (f.prod f')
  let d := fun z : (((Fin β.r → ℤ) × ℝ) × (Fin β'.r → ℤ) × ℝ) × ((Fin β.r → ℤ) × ℝ) × (Fin β'.r → ℤ) × ℝ =>
    (∑ i, z.1.1.1 i) • (z.2.1.1, z.2.2.1) - (∑ i, z.2.1.1 i) • (z.1.1.1, z.1.2.1)
  let C : ((Fin β.r → ℤ) × (Fin β'.r → ℤ)) → ((Fin β.r → ℤ) × (Fin β'.r → ℤ)) →+ ℝ := fun w =>
    AddMonoidHom.mk' (fun c => (∑ i, c.1 i * w.1 i + ∑ i, c.2 i * w.2 i : ℤ)) fun a b => by
      simp [add_mul, Finset.sum_add_distrib]; ring
  have := (fZ.subset (Set.sep_subset Z fun z => d z ≠ 0)).to_subtype
  obtain ⟨⟨a, b⟩, hc⟩ : ∃ c, ∀ z : {z ∈ Z | d z ≠ 0}, C (d z.1) c ≠ 0 := by
    by_contra! k
    obtain ⟨z, e⟩ := SquareIntegrableExponents.avoid (fun z : {z ∈ Z | d z ≠ 0} => C (d z.1)) k
    refine z.2.2 (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simpa [C, Pi.single_apply] using DFunLike.congr_fun e (Pi.single i 1, 0)
    · simpa [C, Pi.single_apply] using DFunLike.congr_fun e (0, Pi.single i 1)
  refine ⟨a, b, _, fZ.image fun z => ((∑ i, z.1.1.1 i : ℤ) * (∑ i, z.2.1.1 i : ℤ) - (∑ i, z.1.1.1 i : ℤ) * (z.2.1.2 + z.2.2.2) +
    (∑ i, z.2.1.1 i : ℤ) * (z.1.1.2 + z.1.2.2)) / C (d z) (a, b), fun u hu P Pd L Ld s e ed => hu ?_⟩
  have w := (h.tws a u).wt G
  have w' := (h'.tws b u).wt G
  obtain ⟨j, j0, j1, j2, z, z', x1, x2, e1⟩ := root w w' hn L e
  obtain ⟨J, J0, J1, J2, y, y', y1, y2, e2⟩ := root w.th w'.th hn Ld ed
  obtain ⟨p, hp, sp, np⟩ := norm_diagonalExponent_induced_twist (fun i => (h.tws a u i).1) (fun a => (fundamentalCoweight_mem_Icc j a).1) x1
  obtain ⟨p', hp', sp', np'⟩ := norm_diagonalExponent_induced_twist (fun i => (h'.tws b u i).1) (fun a => (fundamentalCoweight_mem_Icc j a).1) x2
  obtain ⟨q, hq, sq, nq⟩ := norm_diagonalExponent_induced_twist (fun i => (h.tws a u i).1) (fun a => (fundamentalCoweight_mem_Icc J _).2) (diagonalExponent_neg_rev y1)
  obtain ⟨q', hq', sq', nq'⟩ := norm_diagonalExponent_induced_twist (fun i => (h'.tws b u i).1) (fun a => (fundamentalCoweight_mem_Icc J _).2) (diagonalExponent_neg_rev y2)
  have r : ∀ {n J : ℕ}, J ≤ n → S (fun a : Fin n => -om n J a.rev) (fun a => -om n J a.rev) = J * (n - J) ∧
      ∑ a : Fin n, -om n J a.rev = -J := fun {n J} l => ⟨((SquareIntegrableExponents.S_perm Fin.revPerm (-om n J) (-om n J)).trans (S_neg _)).trans (fundamentalCoweight_form_and_sum l).1,
    by rw [Finset.sum_neg_distrib, ← (fundamentalCoweight_form_and_sum l).2, ← Equiv.sum_comp Fin.revPerm (om n J)]; rfl⟩
  rw [(fundamentalCoweight_form_and_sum j1).1, add_assoc] at np; rw [(fundamentalCoweight_form_and_sum j2).1, add_assoc] at np'; rw [(r J1).1, add_assoc] at nq; rw [(r J2).1, add_assoc] at nq'
  rw [(fundamentalCoweight_form_and_sum j1).2] at sp; rw [(fundamentalCoweight_form_and_sum j2).2] at sp'; rw [(r J1).2] at sq; rw [(r J2).2] at sq'
  have E1 := rpow_eq e1 np np'
  have E2 := rpow_eq e2 nq nq'
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at E1 E2
  have hC : ∀ c : (Fin β.r → ℤ) × (Fin β'.r → ℤ), C (d ((p, p'), q, q')) c = j * ((∑ i, c.1 i * q.1 i : ℤ) + (∑ i, c.2 i * q'.1 i : ℤ)) +
      J * ((∑ i, c.1 i * p.1 i : ℤ) + (∑ i, c.2 i * p'.1 i : ℤ)) := fun c => by
    simp [C, d, sp, sq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]; ring
  have nz : d ((p, p'), q, q') ≠ 0 := fun z => by
    have k := hC (a, b)
    have k1 : ∀ i, (j : ℝ) * q.1 i + J * p.1 i = 0 := fun i => by
      have := congrFun (congrArg Prod.fst z) i
      simp [d, sp, sq] at this; exact_mod_cast this
    have k2 : ∀ i, (j : ℝ) * q'.1 i + J * p'.1 i = 0 := fun i => by
      have := congrFun (congrArg Prod.snd z) i
      simp [d, sp, sq] at this; exact_mod_cast this
    have k3 : j * ∑ i, t i * q.1 i + J * ∑ i, t i * p.1 i = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by linear_combination t i * k1 i
    have k4 : j * ∑ i, t' i * q'.1 i + J * ∑ i, t' i * p'.1 i = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by linear_combination t' i * k2 i
    rw [z, show C 0 (a, b) = 0 by simp [C]] at k
    have a1 := mul_le_mul_of_nonneg_left (add_le_add (exponentSet_satisfiesTemperedBound T hp) (exponentSet_satisfiesTemperedBound T' hp')) (Nat.cast_nonneg (α := ℝ) J)
    have a2 := mul_le_mul_of_nonneg_left (add_le_add (exponentSet_satisfiesTemperedBound T hq) (exponentSet_satisfiesTemperedBound T' hq')) (Nat.cast_nonneg (α := ℝ) j)
    have a3 : (0 : ℝ) < j * J := by positivity
    simp only at k
    have : J * (p.2 + p'.2) + j * (q.2 + q'.2) = -(j * J) := by linear_combination J * E1 + j * E2 + u * k
    linarith
  refine ⟨((p, p'), q, q'), ⟨⟨hp, hp'⟩, hq, hq'⟩, ?_⟩
  rw [div_eq_iff (hc ⟨_, ⟨⟨hp, hp'⟩, hq, hq'⟩, nz⟩), hC]
  simp only [sp, sq]; push_cast at E1 E2 ⊢; linear_combination -J * E1 - j * E2
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} (a : Fin β.r → ℤ)
def vl (t : (Fv F v)ˣ) : ℤ := -(exists_norm_zpow t.ne_zero).choose
theorem nt_eq_Xs_zpow_vl (t : (Fv F v)ˣ) (u) : nt t u = Xs v u ^ vl t := by
  rw [nt_eq_zpow_of_norm_eq (exists_norm_zpow t.ne_zero).choose_spec, vl, Xs, Complex.cpow_neg, _root_.inv_zpow', neg_neg]
def hL (l : ∀ i, GLv (β.B i) v) : ℤ := ∑ i, a i * vl (GeneralLinearGroup.det (l i))
theorem Xs_pow_hL_eq_prod_norm_det (l : ∀ i, GLv (β.B i) v) (u) : Xs v u ^ hL a l = ∏ i, (‖(l i).val.det‖ : ℂ) ^ (a i * u) := by
  have : ∀ (s : Finset (Fin β.r)) (f : Fin β.r → ℤ), Xs v u ^ ∑ i ∈ s, f i = ∏ i ∈ s, Xs v u ^ f i := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ (residueCardNegPow_ne_zero u), ih]
  rw [hL, this]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm (a i), _root_.zpow_mul, ← nt_eq_Xs_zpow_vl, Complex.cpow_int_mul]; rfl
theorem X_inj {i j : ℤ} (h : Xs v 1 ^ i = Xs v 1 ^ j) : i = j := by
  have := congrArg norm h
  simp only [norm_zpow, Xs, Complex.cpow_neg_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (residueCard_pos₃ v).le] at this
  exact zpow_right_injective₀ (inv_pos.2 (residueCard_pos₃ v)) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)).ne this
theorem leviHeight_mul (l l' : ∀ i, GLv (β.B i) v) : hL a (l * l') = hL a l + hL a l' := X_inj (v := v) (by
  rw [zpow_add₀ (residueCardNegPow_ne_zero _), Xs_pow_hL_eq_prod_norm_det, Xs_pow_hL_eq_prod_norm_det, Xs_pow_hL_eq_prod_norm_det, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)])
theorem iwasawa_blockParabolic (g : GG n v) : ∃ l, ∃ p, β.HasLeviComponent l p ∧ p⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (glD v _).iwa (mu β) trivial g
  exact ⟨_, p, BernsteinZelevinskyTheory.diagonalBlocks_leviComponent ⟨p, hp⟩, by rw [inv_mul_cancel_left]; exact hk⟩
def BlockParabolicHeight (g : GG n v) : ℤ := hL a (iwasawa_blockParabolic (β := β) g).choose
theorem height_eq_leviHeight {l p} (e : β.HasLeviComponent l p) {g : GG n v} (h : p⁻¹ * g ∈ IntegralGLSubgroup v (Fin n)) : BlockParabolicHeight a g = hL a l := by
  obtain ⟨p', e', h'⟩ := (iwasawa_blockParabolic (β := β) g).choose_spec
  have k : p'⁻¹ * p ∈ IntegralGLSubgroup v (Fin n) := by simpa [mul_assoc] using mul_mem h' (inv_mem h)
  have q := e'.inv.mul e
  have : hL a ((iwasawa_blockParabolic (β := β) g).choose⁻¹ * l) = 0 := X_inj (v := v) (by
    rw [Xs_pow_hL_eq_prod_norm_det, zpow_zero]
    exact Finset.prod_eq_one fun i _ => by
      rw [norm_det_integralGLSubgroup (mem_integralGLSubgroup.2 ⟨fun x y => q.2 i x y ▸ (mem_integralGLSubgroup.1 k).1 _ _, fun x y => q.inv.2 i x y ▸ (mem_integralGLSubgroup.1 k).2 _ _⟩)]; simp)
  rw [BlockParabolicHeight, ← add_zero (hL a _), ← this, ← leviHeight_mul, mul_inv_cancel_left]
theorem HH_mul_integral (g : GG n v) {κ} (h : κ ∈ IntegralGLSubgroup v (Fin n)) : BlockParabolicHeight a (g * κ) = BlockParabolicHeight a g :=
  let ⟨_, _, e, k⟩ := iwasawa_blockParabolic (β := β) g; (height_eq_leviHeight a e (by rw [← mul_assoc]; exact mul_mem k h)).trans (height_eq_leviHeight a e k).symm
theorem HH_mul_of_inQ {l p} (e : β.HasLeviComponent l p) (g : GG n v) : BlockParabolicHeight a (p * g) = hL a l + BlockParabolicHeight a g := by
  obtain ⟨_, _, e', k⟩ := iwasawa_blockParabolic (β := β) g
  rw [height_eq_leviHeight a e' k, height_eq_leviHeight a (e.mul e') (by simpa [mul_assoc] using k), leviHeight_mul]
theorem height_zpow_smul_mem_induced {z f} (u : ℂ) (h : f ∈ ParabolicInducedSpace β σ z) : (fun g => Xs v u ^ BlockParabolicHeight a g • f g) ∈ ParabolicInducedSpace β σ (z + fun i => a i * u) :=
  mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [integralGLSubgroup_open.mem_nhds (one_mem _), (mem_I.1 h).1.mem_nhds (rightTranslate_one₃ f)] with k x y
    exact funext fun g => by simp only [rt, HH_mul_integral a g x, show f (g * k) = f g from congrFun y g]), fun l p g e => by
    rw [(mem_I.1 h).2 l p g e, HH_mul_of_inQ a e, zpow_add₀ (residueCardNegPow_ne_zero _), Xs_pow_hL_eq_prod_norm_det, map_smul, act, act]
    simp only [LinearMap.smul_apply, smul_smul, Pi.add_apply]
    congr 1
    rw [mul_right_comm, mul_comm _ (Xs v u ^ _), ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← Complex.cpow_add _ _ (Lc.norm_det_ne_zero _)]; congr 1; ring⟩
theorem X_neg (u : ℂ) (j : ℤ) : Xs v (-u) ^ j = Xs v u ^ (-j) := by simp [Xs, Complex.cpow_neg]
theorem invariantSubrepresentation_eq {H Y : Type} [Group H] [AddCommGroup Y] [Module ℂ Y] {A B : Submodule ℂ (H → Y)} (e : A = B) (h h') :
    AutomorphicComparison.invariantSubrepresentation A h = AutomorphicComparison.invariantSubrepresentation B h' := by subst e; rfl
def iZ (σ : ∀ i, Rp (GLv (β.B i) v)) (u : ℂ) : Rp (GG n v) := AutomorphicComparison.invariantSubrepresentation (ParabolicInducedSpace β σ fun i => a i * u) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)
theorem induced_twists_eq (u) : parabolicProduct β (tws σ a u) = iZ a σ u :=
  invariantSubrepresentation_eq ((Lc.ind_tw (π := σ) (z := fun i => a i * u) 0).trans (by rw [add_zero])) _ _
def InducedTwistEquiv (σ : ∀ i, Rp (GLv (β.B i) v)) (u : ℂ) : ParabolicInducedSpace β σ 0 ≃ₗ[ℂ] ParabolicInducedSpace β σ fun i => a i * u where
  toFun f := ⟨fun g => Xs v u ^ BlockParabolicHeight a g • f.1 g, by simpa only [zero_add] using height_zpow_smul_mem_induced a u f.2⟩
  invFun f := ⟨fun g => Xs v (-u) ^ BlockParabolicHeight a g • f.1 g, by
    have := height_zpow_smul_mem_induced a (-u) f.2
    rwa [show ((fun i => (a i : ℂ) * u) + fun i => (a i : ℂ) * -u) = 0 from funext fun i => by simp] at this⟩
  map_add' f h := Subtype.ext (funext fun g => smul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => smul_comm (Xs v u ^ BlockParabolicHeight a g) c (f.1 g))
  left_inv f := Subtype.ext (funext fun g => by
    simp only [X_neg, smul_smul, ← zpow_add₀ (residueCardNegPow_ne_zero u), neg_add_cancel, zpow_zero, one_smul])
  right_inv f := Subtype.ext (funext fun g => by
    simp only [X_neg, smul_smul, ← zpow_add₀ (residueCardNegPow_ne_zero u), add_neg_cancel, zpow_zero, one_smul])
def cjR {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    (τ : Representation ℂ G W) : Representation ℂ G V where
  toFun g := e.symm.toLinearMap ∘ₗ τ g ∘ₗ e.toLinearMap
  map_one' := by ext1; simp
  map_mul' g h := by ext1; simp
def πf (σ : ∀ i, Rp (GLv (β.B i) v)) (u : ℂ) : Representation ℂ (GG n v) (ParabolicInducedSpace β σ 0) := cjR (InducedTwistEquiv a σ u) (iZ a σ u).π
theorem πf_E (u g f) : InducedTwistEquiv a σ u (πf a σ u g f) = (iZ a σ u).π g (InducedTwistEquiv a σ u f) := (InducedTwistEquiv a σ u).apply_symm_apply _
theorem πf_val (u g f x) : (πf a σ u g f).1 x = Xs v u ^ (BlockParabolicHeight a (x * g) - BlockParabolicHeight a x) • f.1 (x * g) := by
  show Xs v (-u) ^ BlockParabolicHeight a x • Xs v u ^ BlockParabolicHeight a (x * g) • f.1 (x * g) = _
  rw [X_neg, smul_smul, ← zpow_add₀ (residueCardNegPow_ne_zero u), neg_add_eq_sub]
theorem πf_zero : πf a σ 0 = (parabolicProduct β σ).π := MonoidHom.ext fun g => LinearMap.ext fun f => Subtype.ext (funext fun x => by
  rw [πf_val]; simp [Xs]; rfl)
theorem isFixedSpaceFamily_inducedFamily : IsFixedSpaceFamily (πf a σ) := by
  refine ⟨fun u k h => LinearMap.ext fun f => Subtype.ext (funext fun x => by simp [πf_val, HH_mul_integral a x h]),
    (πf_zero (σ := σ) a).symm ▸ Red.smooth_induced_rep, fun g f => ?_⟩
  have lc : IsLocallyConstant (BlockParabolicHeight a : GG n v → ℤ) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    have : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := (continuous_const_mul _).tendsto' _ _ (by simp)
    exact (this.eventually (integralGLSubgroup_open.mem_nhds (one_mem _))).mono fun x h => by rw [← mul_inv_cancel_left g x, HH_mul_integral a g h]
  have fin : (Set.range fun k : IntegralGLSubgroup v (Fin n) => BlockParabolicHeight a (k.1 * g) - BlockParabolicHeight a k.1).Finite :=
    (IsLocallyConstant.comp₂ (lc.comp_continuous (continuous_subtype_val.mul continuous_const))
      (lc.comp_continuous continuous_subtype_val) (· - ·)).range_finite
  have dP : ∀ l p x, β.HasLeviComponent l p → BlockParabolicHeight a (p * x * g) - BlockParabolicHeight a (p * x) = BlockParabolicHeight a (x * g) - BlockParabolicHeight a x := fun l p x e => by
    rw [mul_assoc, HH_mul_of_inQ a e, HH_mul_of_inQ a e]; ring
  refine ⟨fin.toFinset, fun j => ⟨fun x => if BlockParabolicHeight a (x * g) - BlockParabolicHeight a x = j then f.1 (x * g) else 0, mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq ?_,
    fun l p x e => ?_⟩⟩, fun u => Subtype.ext (funext fun x => ?_)⟩
  · have : Tendsto (fun x => g⁻¹ * x * g) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [integralGLSubgroup_open.mem_nhds (one_mem _), this.eventually (integralGLSubgroup_open.mem_nhds (one_mem _)),
      this.eventually ((mem_I.1 f.2).1.mem_nhds (rightTranslate_one₃ f.1))] with k p q r
    funext x
    have e : x * k * g = x * g * (g⁻¹ * k * g) := by group
    simp only [rt, e, HH_mul_integral a _ p, HH_mul_integral a _ q, show f.1 (x * g * (g⁻¹ * k * g)) = f.1 (x * g) from congrFun r _]
  · rw [dP l p x e, mul_assoc, (mem_I.1 f.2).2 l p _ e]; split_ifs <;> simp
  · rw [πf_val, Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single (BlockParabolicHeight a (x * g) - BlockParabolicHeight a x) (fun j _ e => by simp [e.symm])]
    · simp
    · obtain ⟨l, p, e, k⟩ := iwasawa_blockParabolic (β := β) x
      refine fun c => absurd (fin.mem_toFinset.2 ⟨⟨_, k⟩, ?_⟩) c
      conv_rhs => rw [← mul_inv_cancel_left p x, dP l p _ e]
def Sg (c : ℕ) (W : GG n v → ℂ) : Prop := ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), W (tμ n v μ * k) ≠ 0 → ∀ i j : Fin n, j.val = i + 1 → μ j - c ≤ μ i
theorem Sp_fk_of_Sg {c W} (h : Sg c W) (hn : k + 1 ≤ n) (hm : k + 1 ≤ m) (W') (Φ : SchwartzBruhatSpace (k + 1) v) :
    Sp (c * k + (exists_bound_support_SB Φ).choose.toNat) (fk hn hm W W' Φ) := fun μ κ hk z i => by
  have := chain (h _ _ (emb_K hn hk) (by rw [← emb_t hn, ← map_mul]; exact left_ne_zero_of_mul (left_ne_zero_of_mul z))) (k - i)
    (i.castLE hn) ((Fin.last k).castLE hn) (by have := i.2; simp; omega)
  have l1 : c * (k - i) ≤ c * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have l2 := not_lt.1 fun e => right_ne_zero_of_mul z ((exists_bound_support_SB Φ).choose_spec _ e)
  rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K hk] at l2
  have l3 := (norm_le_pi_norm _ (Fin.last k)).trans l2
  rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, tμ, diagonalGL_val, diagonal_apply_eq, norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at l3
  simp only [← Nat.cast_mul, MirabolicRankinSelberg.ext, Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta] at this
  omega
theorem Cv_fk_Wf {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ (GG n v) V}
    {ρ' : Representation ℂ (GG m v) V'} (hc : Continuous ψ) (h1 : ψ ≠ 1) (ha : Admis ρ) (ha' : Admis ρ') {Λ Λ'} (w : IsWhittakerFunctionalGL ρ ψ Λ)
    (w' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') (hn : k + 1 ≤ n) (hm : k + 1 ≤ m) (y y' Φ) : Cv (fk hn hm (Wf ρ Λ y) (Wf ρ' Λ' y') Φ) := by
  obtain ⟨_, h⟩ := exists_conductor ψ hc h1
  obtain ⟨_, h'⟩ := exists_conductor ψ⁻¹ (cont_inv hc) (inv_ne_one.2 h1)
  obtain ⟨c, C, A, A1, p⟩ := gauge h ha w y
  obtain ⟨c', C', A', A1', p'⟩ := gauge h' ha' w' y'
  obtain ⟨B, hB⟩ := Φ.2.1.continuous.bounded_above_of_compact_support Φ.2.2
  refine ⟨(((Ja.wf_cont ha.1 _).comp (emb_cont _)).mul ((Ja.wf_cont ha'.1 _).comp (emb_cont _))).mul (Φ.2.1.continuous.comp
    (continuous_const.matrix_vecMul Units.continuous_val)), fun u hu g => ?_, _, C * C' * B, A * A' * 1,
    by rw [mul_one]; exact one_le_mul_of_one_le_of_one_le A1 A1', fun μ κ hk =>
      ⟨Sp_fk_of_Sg (fun μ κ h => (p μ κ h).1) hn hm _ Φ μ κ hk, ?_⟩⟩
  · rw [fk, map_mul, map_mul, Ja.wf_uni w (emb_uni _ hu), Ja.wf_uni w' (emb_uni _ hu), emb_sup, emb_sup, mul_mul_mul_comm,
      mul_comm (ψ _ : ℂ), inv_mul_val, one_mul, Units.val_mul, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu]; rfl
  · rw [fk, norm_mul, norm_mul, map_mul, map_mul, emb_t, emb_t]
    exact bd_mul (bd_mul (ext_sum hn μ ▸ (p _ _ (emb_K hn hk)).2) (ext_sum hm μ ▸ (p' _ _ (emb_K hm hk)).2) (norm_nonneg _) (norm_nonneg _))
      (by rw [one_pow, mul_one]; exact hB _) (by positivity) (norm_nonneg _)
theorem exists_uniform_Sg_of_Fm {V : Type} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ (GG n v) V} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (H : IsFixedSpaceFamily π) {Λ : ℂ → V →ₗ[ℂ] ℂ} (w : ∀ u, IsWhittakerFunctionalGL (π u) ψ (Λ u)) (y) : ∃ c, ∀ u, Sg c (Wf (π u) (Λ u) y) := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  obtain ⟨j, j0, s⟩ := ((eventually_gt_atTop 0).and (eventually_isCommonLevel H.s H.s y y)).exists
  refine ⟨(c + j).toNat, fun u μ κ hk z i i' e => le_trans ?_ (whittaker_torus_support_bound h (w u) j0 (x := π u κ y) (fun g hg => ?_)
    (by rwa [← pi_mul]) i i' e)⟩
  · omega
  · have := principalCongruenceSubgroupGL_conj (inv_mem hk) hg
    rw [← pi_mul, show g * κ = κ * (κ⁻¹ * g * κ⁻¹⁻¹) by group, pi_mul, H.K u _ (principalCongruenceSubgroupGL_le₄ _ this), (s.2 _ this).1]
theorem poly_ext {P P' : ℂ[X]} (h : ∀ s, P.eval (Xs v s) = P'.eval (Xs v s)) : P = P' := by_contra fun c =>
  let ⟨s, hs⟩ := (poly_ev (v := v) (sub_ne_zero.2 c)).exists; hs (by rw [eval_sub, h, sub_self])
def IsLaurentCoeffFamily (v : Pl F) (D : ℂ → ℂ[X]) : Prop := (∃ M, ∀ u, (D u).natDegree ≤ M) ∧ ∀ i, La v fun u => (D u).coeff i
theorem laurentCoeffFamily_prod {I : Type} (s : Finset I) {D : I → ℂ → ℂ[X]} (h : ∀ i, IsLaurentCoeffFamily v (D i)) : IsLaurentCoeffFamily v fun u => ∏ i ∈ s, D i u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0, by simp⟩, fun i => isLaurentPolynomialIn_const _⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    obtain ⟨⟨M, a⟩, b⟩ := h i
    obtain ⟨⟨M', a'⟩, b'⟩ := ih
    refine ⟨⟨M + M', fun u => natDegree_mul_le.trans (add_le_add (a u) (a' u))⟩, fun j => ?_⟩
    simp only [coeff_mul]
    exact laurent_finset_sum₂ _ fun p => IsLaurentPolynomialIn₂.mul (b p.1) (b' p.2)
theorem laurentCoeffFamily_shift (c : ℂ) (j : ℤ) (Q : ℂ[X]) : IsLaurentCoeffFamily v fun u => Ld.sh v (j * u + c) Q :=
  ⟨⟨Q.natDegree, fun u => natDegree_comp_le.trans (mul_le_of_le_one_right' ((natDegree_C_mul_le _ _).trans natDegree_X_le))⟩, fun i => by
    simp only [Ld.sh, comp_C_mul_X_coeff, neg_add, Complex.cpow_add _ _ qc0, ← mul_neg, Complex.cpow_int_mul]
    exact (isLaurentPolynomialIn_const _).mul (La.pow ((laurent_residuePower_zpow j).mul (isLaurentPolynomialIn_const _)) i)⟩
end
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle} {β : Blocks n}
  {π : ∀ i, Rp (GLv (β.B i) v)} {P : ℂ[X]} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem whittakerFunctional_comp_symm_of_conj {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    {τ : Representation ℂ (GG n v) W} {l} (h : IsWhittakerFunctionalGL (cjR e τ) ψ l) : IsWhittakerFunctionalGL τ ψ (l ∘ₗ e.symm.toLinearMap) := fun g hg z => by
  simpa [cjR] using h g hg (e.symm z)
theorem whittakerFunctional_unique_conj {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    {τ : Representation ℂ (GG n v) W} {L} (h : ∀ l, IsWhittakerFunctionalGL τ ψ l → ∃ c : ℂ, l = c • L) (l l') (p : IsWhittakerFunctionalGL (cjR e τ) ψ l)
    (q : IsWhittakerFunctionalGL (cjR e τ) ψ l') (l0 : l ≠ 0) : ∃ c : ℂ, l' = c • l := by
  obtain ⟨c, hc⟩ := h _ (whittakerFunctional_comp_symm_of_conj e p)
  obtain ⟨c', hc'⟩ := h _ (whittakerFunctional_comp_symm_of_conj e q)
  have k : ∀ z, l z = c * L (e z) := fun z => by simpa using LinearMap.congr_fun hc (e z)
  have k' : ∀ z, l' z = c' * L (e z) := fun z => by simpa using LinearMap.congr_fun hc' (e z)
  have c0 : c ≠ 0 := fun z => l0 (LinearMap.ext fun y => by simp [k, z])
  exact ⟨c' / c, LinearMap.ext fun z => by simp only [k, k', LinearMap.smul_apply, smul_eq_mul]; field_simp⟩
theorem whittakerFunction_conj_mem_whittakerModel {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Rp (GG n v)} (e : V ≃ₗ[ℂ] ρ.Y) {l} (h : IsWhittakerFunctionalGL (cjR e ρ.π) ψ l) (y) :
    Wf (cjR e ρ.π) l y ∈ Wh ρ ψ := ⟨_, whittakerFunctional_comp_symm_of_conj e h, e y, rfl⟩
theorem fam (G : Continuous ψ ∧ ψ ≠ 1) (a) (hw : ∀ u, HasWhittakerTypeFunctional (parabolicProduct β (tws π a u)) ψ) (w0 : HasWhittakerTypeFunctional (parabolicProduct β π) ψ) {W : GG n v → ℂ}
    (h : W ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct β π) ψ) :
    ∃ (B : Set ℝ) (c : ℕ) (Wu : ℂ → GG n v → ℂ), B.Countable ∧ Wu 0 = W ∧ (∀ u, Wu u ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct β (tws π a u)) ψ) ∧
      IsLocallyConstant (fun (g : GG n v) (u : ℂ) => Wu u g) ∧ (∀ g, (fun u => Wu u g) ∈ RationalRegularAtZero v B) ∧ ∀ u, WhittakerTypeLFactors.Sg c (Wu u) := by
  obtain ⟨Λ0, S⟩ := w0
  obtain ⟨y, hy⟩ := (WhittakerTypeFunctional.wh (ρ := parabolicProduct β π) S).1 h
  have H := isFixedSpaceFamily_inducedFamily (σ := π) a
  have U : ∀ u l l', IsWhittakerFunctionalGL (πf a π u) ψ l → IsWhittakerFunctionalGL (πf a π u) ψ l' → l ≠ 0 → ∃ c : ℂ, l' = c • l := fun u => by
    have : HasWhittakerTypeFunctional (iZ a π u) ψ := by rw [← induced_twists_eq]; exact hw u
    exact whittakerFunctional_unique_conj (InducedTwistEquiv a π u) this.choose_spec.u
  have w0 : IsWhittakerFunctionalGL (πf a π 0) ψ Λ0 := by rw [πf_zero]; exact S.w
  obtain ⟨Λ, B, cB, w, e, rg⟩ := lam_fam G.1 H U w0 S.ne
  obtain ⟨c, hc⟩ := exists_uniform_Sg_of_Fm G.1 G.2 H w y
  have a1 : Wf (πf a π 0) (Λ 0) y = Wf (parabolicProduct β π).π Λ0 y := by rw [πf_zero, e]
  have a2 : ∀ u, Wf (πf a π u) (Λ u) y ∈ Wh (parabolicProduct β (tws π a u)) ψ := fun u => by
    rw [induced_twists_eq]
    exact whittakerFunction_conj_mem_whittakerModel (ρ := iZ a π u) (InducedTwistEquiv a π u) (w u) y
  have a3 : IsLocallyConstant fun g u => Wf (πf a π u) (Λ u) y g := (H.lc y).comp fun F u => Λ u (F u)
  exact ⟨B, c, fun u => Wf (πf a π u) (Λ u) y, cB, a1.trans hy.symm, a2, a3, fun g => rg g y, hc⟩
theorem quot_dvd {D Ψ e} (h : P ∣ D) (q : Quot v P Ψ e) : ∃ e, Quot v D Ψ e := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨_, quot_iff.2 ⟨(quot_iff.1 q).1.mul (isLaurentPolynomialIn_eval r), (quot_iff.1 q).2.mono fun s h => by simp [h, mul_assoc]⟩⟩
theorem sh_X (c P s) : (Ld.sh v c P).eval (Xs v s) = P.eval (Xs v (s + c)) := Ld.evalQPowNeg_shift c P s
theorem lb (G : Continuous ψ ∧ ψ ≠ 1) {n2} (h : n2 < n) {ρ : Rp (GG n v)} {ρ2 : Rp (GG n2 v)} {ρ' : Rp (GG m v)} (hs : Smooth ρ.π)
    (hs' : Smooth ρ'.π) (H : ∀ W2 ∈ AutomorphicRepresentationsGL.Wh ρ2 ψ, ∀ R : ℤ, ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, ∃ Φ : SchwartzBruhatSpace n2 v, (∀ y, ‖y‖ ≤ qv v ^ R → Φ.1 y = 1) ∧
      ∀ a : GG n2 v, W (emb h.le a) = W2 a * Φ.1 (eA n2 _ ᵥ* a.val) * nd (((n : ℂ) - n2) / 2) a) {P2}
    (L2 : LL ρ2 ρ' ψ P2) (L : LL ρ ρ' ψ P) : P2 ∣ P := by
  refine lGenerator_dvd_of_subset L2 L (.trans ?_ (FK_subset_FK_min G.1 G.2 hs hs' (k := min n2 m) (by omega)))
  generalize hk : min n2 m = k
  rintro _ ⟨p, p', W2, a, W', b, Φ, rfl⟩
  obtain ⟨l, hl⟩ := exists_bound_support_SB Φ
  obtain ⟨W, c, Φ1, d, e⟩ := H W2 a (max l 0)
  refine ⟨by omega, p', W, c, W', b, Φ, funext fun s => ?_⟩
  have : fk (p.trans h.le) p' W W' Φ = fun g => fk p p' W2 W' Φ g * nd (((n : ℂ) - n2) / 2) g := funext fun g => by
    rw [fk, fk, ← emb_emb h.le p, e, nd, emb_det, ← nd]
    by_cases z : Φ.1 (eA k _ ᵥ* g.val) = 0
    · simp [z]
    rw [d _ ?_]; · ring
    rcases p.lt_or_eq with l | rfl
    · obtain ⟨j, rfl⟩ : ∃ j, n2 = j + 1 := ⟨n2 - 1, by omega⟩
      rw [← emb_emb j.le_succ (by omega), eA_vecMul_emb]
      refine le_trans ?_ (one_le_zpow₀ (one_lt_residueCard₇ _).le (le_max_right _ _))
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by unfold eA; split_ifs <;> simp
    · rw [emb_self]; exact (not_lt.1 fun c => z (hl _ c)).trans (residueCard_zpow_mono (le_max_left _ _))
  rw [this, Zt_mul_nd_eq_shift]; beta_reduce; rw [← zetaIntegral_shift]; congr 1; ring
theorem isReindexedLPolynomial_reindex_iff {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (e : κ ≃ ι) (e' : κ' ≃ ι')
    {ρ : Rp (GLv ι v)} {ρ' : Rp (GLv ι' v)} : IsReindexedLPolynomial (reidx e ρ) (reidx e' ρ') ψ P ↔ IsReindexedLPolynomial ρ ρ' ψ P :=
  lPolynomial_reindex_iff ((Fintype.equivFin κ).symm.trans e) ((Fintype.equivFin κ').symm.trans e')
theorem generic_fin_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {k} (e' : Fin k ≃ ι) {ρ : Rp (GLv ι v)}
    (h : AutomorphicRepresentationsGL.Generic (reidx e' ρ) ψ) : AutomorphicRepresentationsGL.Generic (reindexToFin (reidx e ρ)) ψ := by
  obtain rfl : k = Fintype.card κ := by simpa using Fintype.card_congr (e'.trans e.symm)
  rwa [AutomorphicRepresentationsGL.Generic, Wh_reidx_independent _ ((Fintype.equivFin κ).symm.trans e)] at h
theorem iso_th : AutomorphicRepresentationsGL.IsIsomorphicRep (th (parabolicProduct β π)) (parabolicProduct (rv β) (rπ π)) :=
  ⟨{ toFun := fun f => ⟨_, S2 f.2⟩, invFun := fun f => ⟨_, S1 f.2⟩
     map_add' := fun f g => Subtype.ext (funext fun y => map_add (NN π) _ _)
     map_smul' := fun c f => Subtype.ext (funext fun y => map_smul (NN π) c _)
     left_inv := fun f => Subtype.ext (funext fun y => by simp [starGL_starGL])
     right_inv := fun f => Subtype.ext (funext fun y => by simp [starGL_starGL]) },
    fun g f => Subtype.ext (funext fun y => congrArg (fun z => NN π (f.1 z)) (starGL_mul y g).symm)⟩
theorem whittakerModel_induced_reverse (χ) : Wh (th (parabolicProduct β π)) χ = Wh (parabolicProduct (rv β) (rπ π)) χ :=
  (Ld.whittakerModel_subset_of_iso₂ (Lc.RIso.symm iso_th)).antisymm (Ld.whittakerModel_subset_of_iso₂ iso_th)
theorem th_th (ρ : Rp (GG n v)) (χ) : Wh (th (th ρ)) χ = Wh ρ χ := by
  have : ∀ W : GG n v → ℂ, tilde (tilde W) = W := fun W => funext fun g => by
    rw [tilde, tilde, toGL_eq (M := (g⁻¹).valᵀ) (g := invTranspose g) rfl, show AutomorphicRepresentationsGL.toGL ((Jn n (Fv F v) * invTranspose g)⁻¹).valᵀ = invTranspose (Jn n _ * invTranspose g) from toGL_eq rfl, inverseTranspose_mul₃, inverseTranspose_antidiagonal_eq_self,
      ← mul_assoc, Jn_mul_self_eq_one, one_mul]; rfl
  rw [← inv_inv χ, Ld.whittakerModel_transposeInverse, Ld.whittakerModel_transposeInverse, Set.image_image, inv_inv]; simp [this]
theorem rep_dual_dual (ρ : Rp (GLv ι v)) : du (du ρ) = ρ := congrArg (Rp.mk ρ.Y) (MonoidHom.ext fun g => congrArg ρ.π (invTranspose_invTranspose₃ g))
theorem exists_isRealExponent_of_diagonalExponent {ρ : Rp (GG n v)} (g : ρ.Good) {μ z} (h : Xp ρ.π μ z) : ∃ y, IsRealExponent ρ μ y ∧ ‖z‖ = qv v ^ (-(S μ μ / 2 + y)) := by
  have q := Ex.qe (glD v _) g.1 g.2 (μ := μ) (x := μ) trivial trivial (fun a b r => r.2) (z := z) (by rw [glDatum_torus_eq₂]; exact h)
  rw [SquareIntegrableExponents.gl_t] at q
  have nz : 0 < ‖z‖ := norm_pos_iff.2 fun e => let ⟨l, l0, _, b⟩ := q
    l0 (LinearMap.ext fun y => by rw [← pi_inv' (π := ρ.π) _ y, b, e, zero_mul]; rfl)
  have : ‖z‖ = qv v ^ (-(S μ μ / 2 + (-Real.logb (qv v) ‖z‖ - S μ μ / 2))) := by
    rw [add_sub_cancel, neg_neg, Real.rpow_logb (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne' nz]
  exact ⟨_, ⟨z, q, this⟩, this⟩
end
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {β : Blocks n} {β' : Blocks m} {π : ∀ i, Rp (GLv (β.B i) x.v)}
  {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {P Pd : ℂ[X]} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem IsReindexedLPolynomial.tw (G : WeilDeligneTheory.GoodPsi x ψ) {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} (g : ρ.Good) (g' : ρ'.Good) (a b)
    (h : IsReindexedLPolynomial ρ ρ' ψ P) : IsReindexedLPolynomial (ρ.tw a) (ρ'.tw b) ψ (Ld.sh x.v (a + b) P) := by
  have k := good_reidx (Fintype.equivFin _).symm g
  have k' := good_reidx (Fintype.equivFin _).symm g'
  rw [IsReindexedLPolynomial, ← fin_tw, ← fin_tw]
  exact (LF_iff_LL G.1 G.2 (Lc.good_tw k a).1 (Lc.good_tw k' b).1).1 (Ld.lFactor_twist a b ((LF_iff_LL G.1 G.2 k.1 k'.1).2 h))
theorem ub (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) (h : HasIrreducibleGenericBlocks π ψ) (h' : HasIrreducibleGenericBlocks π' ψ) {t : Fin β.r → ℝ}
    {t' : Fin β'.r → ℝ} (T : ∀ i, SatisfiesTemperedBound (π i) (t i)) (T' : ∀ i, SatisfiesTemperedBound (π' i) (t' i)) {Q Qd : Fin β.r → Fin β'.r → ℂ[X]}
    (q : ∀ i j, IsReindexedLPolynomial (π i) (π' j) ψ (Q i j)) (qd : ∀ i j, IsReindexedLPolynomial (du (π i)) (du (π' j)) ψ (Qd i j))
    (L : LL (parabolicProduct β π) (parabolicProduct β' π') ψ P) : P ∣ ∏ i, ∏ j, Q i j := by
  obtain ⟨a, b, B0, f0, gp⟩ := gen_pos G hn h h' T T'
  obtain ⟨k, hk⟩ : ∃ k, min n m = k + 1 := ⟨min n m - 1, by omega⟩
  rw [LL, hk] at L
  refine lGenerator_dvd_of_quotient L ?_
  rintro _ ⟨p, p', W, hW, W', hW', Φ, rfl⟩
  set c : ℂ := ((n : ℂ) + m) / 2 - (k + 1 : ℕ)
  have w := fun u => (h.tws a u).wt G
  have w' := fun u => (h'.tws b u).wt G
  obtain ⟨B, l, Wu, cB, rfl, m1, lc, rg, sg⟩ := fam G a w (h.wt G) hW
  obtain ⟨B', l', Wu', cB', rfl, m1', lc', rg', -⟩ := fam (Ld.goodPsi_inv G) b (fun u => (w' u).flip) (h'.wt G).flip hW'
  obtain ⟨⟨M, hM⟩, hD⟩ := laurentCoeffFamily_prod (v := x.v) Finset.univ fun i => laurentCoeffFamily_prod Finset.univ fun j => laurentCoeffFamily_shift c (a i + b j) (Q i j)
  obtain ⟨e, he⟩ := spec (f := fun u => fk p p' (Wu u) (Wu' u) Φ) ((f0.countable.union cB).union cB') (fun u => by
      obtain ⟨Λ, x1, y, e⟩ := m1 u
      obtain ⟨Λ', x2, y', e'⟩ := m1' u
      rw [e, e']; exact Cv_fk_Wf G.1 G.2 (w u).choose_spec.a (w' u).choose_spec.a x1 x2 p p' y y' Φ)
    (fun u => Sp_fk_of_Sg (sg u) p p' _ Φ)
    ((((lc.comp_continuous (emb_cont p)).prodMk (lc'.comp_continuous (emb_cont p'))).prodMk (Φ.2.1.comp_continuous
      (continuous_const.matrix_vecMul Units.continuous_val))).comp fun z u => z.1.1 u * z.1.2 u * z.2)
    (fun g => mul_mem (mul_mem (rationalRegularAtZero_mono (by simp +contextual [Set.subset_def]) (rg _)) (rationalRegularAtZero_mono Set.subset_union_right (rg' _)))
      (mem_rationalRegularAtZero_of_laurent (isLaurentPolynomialIn_const _))) (fun u => Nat.lt_succ_of_le (hM u)) hD fun u hu => by
      obtain ⟨P, Pd, ε, L⟩ := exists_LE hn hm (w u) (w' u)
      have l := lPolynomial_of_lEpsilonFactors G.1 G.2 (w u).choose_spec.s (w' u).choose_spec.s L
      have := (gam J G hn hm (h.tws a u) (h'.tws b u) (w u) (w' u) .rfl .rfl L (fun i j => (q i j).tw G (h i).1 (h' j).1 _ _)
        fun i j => by
          rw [tws, tws, du_tw_eq_tw_neg, du_tw_eq_tw_neg]; exact (qd i j).tw G (good_dual₂ (h i).1) (good_dual₂ (h' j).1) _ _).dvd
        ((LE.one L).1 ▸ one_ne_zero) (gp u (fun z => hu (.inl (.inl z))) _ _ l.1 l.2)
      have l1 := l.1
      rw [LL, hk] at l1
      obtain ⟨e, he⟩ := l1.2.1 _ ⟨p, p', _, m1 u, _, m1' u, Φ, rfl⟩
      obtain ⟨e, he⟩ := quot_dvd this he
      refine ⟨_, by
        convert Ld.quot_sh c he using 1
        · exact poly_ext (v := x.v) fun s => by simp only [eval_prod, sh_X]; congr! 4; push_cast; ring
        · funext s; rw [← zetaIntegral_shift, sub_self]⟩
  refine ⟨_, by
    convert Ld.quot_sh (-c) he using 1
    · exact poly_ext (v := x.v) fun s => by simp only [eval_prod, sh_X]; congr! 4; ring
    · funext s; rw [← zetaIntegral_shift, zero_sub, neg_neg]⟩
def Drop : Prop := ∀ (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) (n : ℕ) (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)),
  Continuous ψ → ψ ≠ 1 → (∀ i, (π i).Good) → ∀ r2 : 2 ≤ β.r, BernsteinZelevinskyTheory.IsGenericRepresentation ψ (π ⟨0, by omega⟩).π →
  ∃ (n2 : ℕ) (h : n2 < n) (β2 : Blocks n2) (hr : β2.r + 1 = β.r) (f : ∀ j : Fin β2.r, β2.B j ≃ β.B (j.succ.cast hr)),
    ∀ W2 ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct β2 fun j => reidx (f j) (π _)) ψ, ∀ R : ℤ, ∃ W ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct β π) ψ, ∃ Φ : SchwartzBruhatSpace n2 x.v,
      (∀ y, ‖y‖ ≤ qv x.v ^ R → Φ.1 y = 1) ∧
        ∀ a : GG n2 x.v, W (emb h.le a) = W2 a * Φ.1 (eA n2 _ ᵥ* a.val) * nd (((n : ℂ) - n2) / 2) a
theorem HasIrreducibleGenericBlocks.rv (h : HasIrreducibleGenericBlocks π ψ) : HasIrreducibleGenericBlocks (rπ π) ψ := fun k => ⟨good_reidx _ (good_dual₂ (h _).1),
  generic_fin_reindex _ (Fin.revPerm.trans (Fintype.equivFin _).symm) (inv_inv ψ ▸ Ld.gen_inv' (Ld.gen_th (h _).2))⟩
theorem root_satisfiesTemperedBound (G : WeilDeligneTheory.GoodPsi x ψ) {ρ : Rp (GG n x.v)} {ρ' : Rp (GG m x.v)} (hn : 0 < n) (g : ρ.Good) (g' : ρ'.Good)
    (w : AutomorphicRepresentationsGL.Generic ρ ψ) (w' : AutomorphicRepresentationsGL.Generic ρ' ψ) {t t'} (T : SatisfiesTemperedBound ρ t) (T' : SatisfiesTemperedBound ρ' t') (L : LL ρ ρ' ψ P) {s}
    (h : P.eval (Xs x.v s) = 0) : s.re ≤ -(t + t') := by
  obtain ⟨j, j0, j1, j2, z, z', x1, x2, e⟩ := root (wt_good G.1 G.2 g w) (wt_good G.1 G.2 g' w') hn L h
  obtain ⟨y, a, b⟩ := exists_isRealExponent_of_diagonalExponent g x1
  obtain ⟨y', a', b'⟩ := exists_isRealExponent_of_diagonalExponent g' x2
  have c := T _ _ a
  have c' := T' _ _ a'
  rw [(fundamentalCoweight_form_and_sum j1).1] at b; rw [(fundamentalCoweight_form_and_sum j2).1] at b'; rw [(fundamentalCoweight_form_and_sum j1).2] at c; rw [(fundamentalCoweight_form_and_sum j2).2] at c'
  have := rpow_eq e b b'
  have p : (0 : ℝ) < j := by positivity
  push_cast at c c'
  nlinarith
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ χ : AddChar (Fv F v) Circle}
  {ρ ρ0 : Rp (GG n v)} {τ τ0 : Rp (GG m v)} {A B A' B' P Pd : ℂ[X]} {ε : ℂ → ℂ} {a b : ℤ → ℂ}
theorem sgn_spec (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) : ρ.π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ • 1 :=
  Classical.epsilon_spec (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1) w.choose_spec.z
theorem sgn_eq (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) {c : ℂ} (h : ∀ y, ρ.π (GeneralLinearGroup.scalar _ (-1)) y = c • y) : centralCharacterNegOne ρ = c := by
  obtain ⟨y, e⟩ := w.choose_spec.one
  simpa [sgn_spec w, e] using congrArg w.choose (h y)
theorem sgn_sq (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) : centralCharacterNegOne ρ * centralCharacterNegOne ρ = 1 := by
  obtain ⟨y, e⟩ := w.choose_spec.one
  have : ρ.π (GeneralLinearGroup.scalar _ (-1)) (ρ.π (GeneralLinearGroup.scalar _ (-1)) y) = y := by
    rw [← pi_mul, ← map_mul]; simp
  simpa [sgn_spec w, e] using congrArg w.choose this
theorem whittaker_mul_scalar_neg_one (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) {W} (h : W ∈ Wh ρ χ) (g) : W (g * GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ * W g := by
  obtain ⟨l, -, y, rfl⟩ := h; simp [sgn_spec w]
theorem sgn_sub (w0 : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ0 ψ) (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (s : Wh ρ0 ψ ⊆ Wh ρ ψ) : centralCharacterNegOne ρ0 = centralCharacterNegOne ρ := by
  obtain ⟨y, e⟩ := w0.choose_spec.one
  have m := w0.choose_spec.wh.2 ⟨y, rfl⟩
  simpa [Wf, e] using (whittaker_mul_scalar_neg_one w0 m 1).symm.trans (whittaker_mul_scalar_neg_one w (s m) 1)
theorem sgn_ind (hc : Continuous ψ) (h1 : ψ ≠ 1) {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} (g : ∀ i, (π i).Good)
    (w : ∀ i, Generic (reindexToFin (π i)) ψ) : centralCharacterNegOne (parabolicProduct β π) = ∏ i, centralCharacterNegOne (reindexToFin (π i)) := by
  have k : ∀ i, (π i).π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne (reindexToFin (π i)) • (1 : Module.End ℂ (π i).Y) := fun i =>
    (congrArg (π i).π (Units.ext (Matrix.ext fun a b => by simp [Lc.reindexGL_val₅, diagonal_apply]))).trans
      (sgn_spec (WhittakerTypeLFactors.wt_good hc h1 (Lc.good_reidx _ (g i)) (w i)))
  refine sgn_eq (WhittakerTypeLFactors.wt_ind hc h1 g w) fun f => Subtype.ext (funext fun x => ?_)
  have := (Lc.mem_I.1 f.2).2 (fun i => GeneralLinearGroup.scalar _ (-1)) (GeneralLinearGroup.scalar _ (-1)) x
    ⟨fun a b h => by simp [show a ≠ b by rintro rfl; exact lt_irrefl _ h],
      fun i a b => by simp [diagonal_apply, Subtype.ext_iff]⟩
  show f.1 (x * _) = (∏ i, centralCharacterNegOne (reindexToFin (π i))) • f.1 x
  rw [← GeneralLinearGroup.scalar_commute, this, Lc.act, funext k, Lc.map_smul', PiTensorProduct.map_one]
  simp
theorem equalRank_integral_eq_zetaIntegral (W W' : GG n v → ℂ) (Φ) : PsiE W W' Φ = QuotientZetaIntegral 0 fun g => W g * W' g * Φ (eA n _ ᵥ* g.val) :=
  funext fun s => by simp only [QuotientZetaIntegral, sub_zero]; rfl
def zk (n k : ℕ) : GG n v := dg fun _ => (-1) ^ k
theorem eq_scalar_neg_one_pow (k) : (zk n k : GG n v) = GeneralLinearGroup.scalar _ (-1) ^ k := by
  rw [← map_pow]; exact Units.ext rfl
theorem vecMul_zk_eq_smul (k) (x : Fin n → Fv F v) : x ᵥ* (zk n k).val = ((-1 : Fv F v) ^ k) • x := funext fun i => by
  simp [zk, diagonalGL_val, vecMul_diagonal, mul_comm]
theorem tilde_mul_zk_eq_sgnC_pow_mul (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) {W} (h : W ∈ Wh ρ χ) (k) (d g) : tilde W (d * (zk n k * g)) = centralCharacterNegOne ρ ^ k * tilde W (d * g) := by
  have : invTranspose (zk n k : GG n v) = zk n k := Units.ext (by
    show ((zk n k)⁻¹).valᵀ = _
    rw [zk, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose]; simp [← inv_pow])
  rw [tilde_eq_antidiagonal_mul_inverseTranspose, tilde_eq_antidiagonal_mul_inverseTranspose, eq_scalar_neg_one_pow, ← map_pow, GeneralLinearGroup.scalar_commute, map_pow, ← eq_scalar_neg_one_pow, ← mul_assoc d, inverseTranspose_mul₃, this,
    ← mul_assoc, eq_scalar_neg_one_pow]
  generalize Jn n _ * invTranspose (d * g) = x
  clear this
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, whittaker_mul_scalar_neg_one w h, ih, pow_succ', mul_assoc]
theorem fourier_comp_neg_one_pow_smul (k) (φ : (Fin n → Fv F v) → ℂ) (y) :
    hat ψ (fun x => φ (((-1 : Fv F v) ^ k) • x)) y = hat ψ φ (((-1 : Fv F v) ^ k) • y) := by
  rcases neg_one_pow_eq_or (Fv F v) k with e | e <;> simp only [e, one_smul, neg_smul]
  rw [hat, hat, ← integral_neg_eq_self]; simp
theorem exists_integralPair_swap {τ : Rp (GG n v)} (n0 : 0 < n) (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) {Ψ Ψd} (h : PP ψ τ ρ a b Ψ Ψd) :
    ∃ a' b' Ψd', PP ψ ρ τ a' b' Ψ Ψd' ∧ Ψd = (centralCharacterNegOne ρ ^ (n - 1) * centralCharacterNegOne τ ^ (n - 1)) • Ψd' := by
  obtain ⟨l, -⟩ | ⟨_, W, p, W', q, φ, r, -, -, rfl, rfl⟩ := h
  · exact absurd l (lt_irrefl _)
  have e : (opM (zk n n) ⟨φ, r⟩).1 = fun x => φ (((-1 : Fv F v) ^ n) • x) := funext fun x => by rw [leviOperator_apply, vecMul_zk_eq_smul]
  refine ⟨_, _, _, .inr ⟨rfl, _, inv_inv ψ ▸ WhittakerTypeLFactors.whittakerModel_signDiagonal_mem_inv q, _, WhittakerTypeLFactors.whittakerModel_signDiagonal_mem_inv p, _, (opM (zk n n) ⟨φ, r⟩).2, rfl, rfl, ?_, rfl⟩, ?_⟩
  · rw [equalRank_integral_eq_zetaIntegral, equalRank_integral_eq_zetaIntegral, ← WhittakerTypeLFactors.zetaIntegral_left_diagonal (d := dSign n _) _ rfl (dSign_mem_integralGLSubgroup (v := v)), e]
    congr 1; funext g
    rw [mul_comm (W _), Units.val_mul, ← vecMul_vecMul,
      show eA n _ ᵥ* (dSign n (Fv F v)).val = ((-1 : Fv F v) ^ n) • eA n _ from funext fun i => by
        simp only [dSign, diagonalGL_val, vecMul_diagonal, eA, Pi.smul_apply]; split_ifs with e <;> simp [e], smul_vecMul]
  have t : ∀ (W : GG n v → ℂ) g, tilde (fun g => W (dSign n _ * g)) g = tilde W (starGL (dSign n _) * g) := fun W g => by
    rw [tilde_eq_antidiagonal_mul_inverseTranspose, tilde_eq_antidiagonal_mul_inverseTranspose, inverseTranspose_mul₃, ← mul_assoc, ← mul_assoc, Ja.antidiagonal_mul_inverseTranspose (starGL _), starGL_starGL]
  rw [equalRank_integral_eq_zetaIntegral, equalRank_integral_eq_zetaIntegral, ← WhittakerTypeLFactors.zetaIntegral_left_diagonal (d := starGL (dSign n _)) _ (starGL_diagonalGL _) (starGL_mem_integralGLSubgroup.2 (dSign_mem_integralGLSubgroup (v := v))),
    ← WhittakerTypeLFactors.zetaIntegral_left_diagonal (d := zk n (n - 1)) _ rfl (diagonal_mem_integralGL_iff.2 fun i => by simp), e]
  refine Eq.trans (congrArg _ (funext fun g => ?_)) (WhittakerTypeLFactors.zetaIntegral_const_mul₂ _ _ _)
  rw [tilde_mul_zk_eq_sgnC_pow_mul w' p, tilde_mul_zk_eq_sgnC_pow_mul w q, t, t, fourier_comp_neg_one_pow_smul, Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_zk_eq_smul,
    show eA n _ ᵥ* (starGL (dSign n (Fv F v))).val = -eA n _ from funext fun i => by
      simp only [dSign, starGL_diagonalGL, diagonalGL_val, vecMul_diagonal, eA, Pi.neg_apply]
      split_ifs with e
      · rw [show (i.rev : ℕ) = 0 by rw [Fin.val_rev]; omega]; simp
      · simp, smul_neg, ← neg_smul, ← neg_one_mul ((-1) ^ _), ← pow_succ', Nat.sub_add_cancel n0, smul_vecMul]
  ring
theorem functionalEquation_swap {τ : Rp (GG n v)} (n0 : 0 < n) (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (f : FormalFunctionalEquation ψ ρ τ A B) :
    FormalFunctionalEquation ψ τ ρ A (C (centralCharacterNegOne ρ ^ (n - 1) * centralCharacterNegOne τ ^ (n - 1)) * B) := (functionalEquation_iff_aeval le_rfl).2 fun a b Ψ Ψd p => by
  obtain ⟨a', b', Ψd', q, rfl⟩ := exists_integralPair_swap n0 w w' p
  obtain ⟨s1, c, rfl, s2⟩ := Sm_and_exists_Rf_of_PP w' w n0 p
  obtain ⟨s1', c', rfl, s2'⟩ := Sm_and_exists_Rf_of_PP w w' n0 q
  rw [s2.uniq (s2'.smul _), s1.uniq s1', map_smul, map_smul, (functionalEquation_iff_aeval le_rfl).1 f _ _ _ _ q, map_mul, aeval_C]; rfl
theorem gm_symm {τ : Rp (GG n v)} (n0 : 0 < n) (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) {γ} : IsRationalGammaFactor ψ ρ τ γ → IsRationalGammaFactor ψ τ ρ γ := by
  rintro ⟨A, B, a, b, f, rfl⟩
  refine ⟨A, _, a, mul_ne_zero (C_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (WhittakerTypeLFactors.sgn_ne w.choose_spec))
    (pow_ne_zero _ (WhittakerTypeLFactors.sgn_ne w'.choose_spec)))) b, functionalEquation_swap n0 w w' f, ?_⟩
  rw [map_mul (algebraMap _ _), RatFunc.algebraMap_C, ← mul_assoc, ← map_mul, ← mul_assoc, ← mul_pow, sgn_sq w, one_pow, one_mul]
def IsGammaOfEpsilon (v : Pl F) (γ : RatFunc ℂ) (P Pd : ℂ[X]) (ε : ℂ → ℂ) : Prop := La v ε ∧ ∃ A B : ℂ[X], A ≠ 0 ∧
  γ = algebraMap _ _ B / algebraMap _ _ A ∧ ∀ s, A.eval (Xs v s) * ε s * P.eval (Xs v s) = B.eval (Xs v s) * Pd.eval (Xs v (1 - s))
theorem link (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (w0 : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ0 ψ) (w0' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ0 ψ) (s : WhittakerTypeLFactors.Sub ρ0 ρ ψ) (s' : WhittakerTypeLFactors.Sub τ0 τ ψ)
    (m0 : 0 < m) (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) {γ} : IsRationalGammaFactor ψ ρ0 τ0 γ → IsGammaOfEpsilon v γ P Pd ε := by
  rintro ⟨A0, B0, a0, -, f0, rfl⟩
  obtain ⟨A, B, a, b, f, e⟩ := seriesFunctionalEquation_of_lEpsilonFactors w w' m0 (RankinSelbergFunctionalEquation₄.le f0) L
  refine ⟨WhittakerTypeLFactors.epsilon_laurent_of_lEpsilonFactors w w' L, A, C (centralCharacterNegOne τ ^ (n - 1)) * B, a, ?_, fun s => ?_⟩
  · rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero a0) (RatFunc.algebraMap_ne_zero a), map_mul, RatFunc.algebraMap_C,
      sgn_sub w0' w' s'.1, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm B0, mul_comm B,
      functionalEquation_ratio_unique w0 w0' m0 f0 (RankinSelbergFunctionalEquation₄.mono s.1 s'.2 f)]
  · have : centralCharacterNegOne τ ^ (n - 1) * centralCharacterNegOne τ ^ (n - 1) = 1 := by rw [← mul_pow, sgn_sq w', one_pow]
    rw [eval_mul, eval_C]
    linear_combination centralCharacterNegOne τ ^ (n - 1) * e s - eval (Xs v s) A * ε s * eval (Xs v s) P * this
theorem gam_of {I : Type} [Fintype I] {γ} {γ' : I → RatFunc ℂ} {Q Qd η} (h : IsGammaOfEpsilon v γ P Pd ε)
    (h' : ∀ i, IsGammaOfEpsilon v (γ' i) (Q i) (Qd i) (η i)) (e : γ = ∏ i, γ' i) : GamMul v P Pd ε Q Qd η := by
  obtain ⟨l, A, B, a, rfl, h⟩ := h
  choose l' A' B' a' e' h' using h'
  have a1 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => a' i
  simp only [e', Finset.prod_div_distrib, ← map_prod] at e
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero a) (RatFunc.algebraMap_ne_zero a1), ← map_mul, ← map_mul,
    (RatFunc.algebraMap_injective ℂ).eq_iff] at e
  have pr : ∀ f : I → ℂ → ℂ, (∀ i, La v (f i)) → La v fun s => ∏ i, f i s := fun f hf => by
    rw [show (fun s => ∏ i, f i s) = ∏ i, f i from funext fun s => (Finset.prod_apply _ _ _).symm]
    exact Finset.prod_induction _ (La v) (fun _ _ => IsLaurentPolynomialIn₂.mul) (isLaurentPolynomialIn_const 1) fun i _ => hf i
  refine congrFun (La.ext ((l.mul (isLaurentPolynomialIn_eval P)).mul (pr _ fun i => La.refl (isLaurentPolynomialIn_eval (Qd i))))
    ((pr _ fun i => (l' i).mul (isLaurentPolynomialIn_eval (Q i))).mul (La.refl (isLaurentPolynomialIn_eval Pd))) ?_)
  filter_upwards [poly_ev (v := v) (mul_ne_zero a a1)] with s hs
  refine mul_left_cancel₀ hs ?_
  have e1 := congrArg (eval (Xs v s)) e
  have e2 := Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => h' i s
  simp only [eval_mul, eval_prod, Finset.prod_mul_distrib, evq, Xs] at e1 e2 h ⊢
  linear_combination (∏ i, eval ((qv v : ℂ) ^ (-s)) (A' i)) * (∏ i, eval ((qv v : ℂ) ^ (-(1 - s))) (Qd i)) * h s +
    eval ((qv v : ℂ) ^ (-(1 - s))) Pd * (∏ i, eval ((qv v : ℂ) ^ (-(1 - s))) (Qd i)) * e1 -
    eval ((qv v : ℂ) ^ (-s)) A * eval ((qv v : ℂ) ^ (-(1 - s))) Pd * e2
variable (ψ ρ τ) in
def IsSymmetricGammaFactor (γ : RatFunc ℂ) : Prop := IsRationalGammaFactor ψ ρ τ γ ∨ IsRationalGammaFactor ψ τ ρ γ
abbrev RepOfAnyRank (v : Pl F) := Σ n, Rp (GG n v)
variable (ψ) in
def gam (x y : RepOfAnyRank v) : RatFunc ℂ := Classical.epsilon (IsSymmetricGammaFactor ψ x.2 y.2)
theorem RationalGammaFactor.le {γ} : IsRationalGammaFactor ψ ρ τ γ → m ≤ n := fun ⟨_, _, _, _, f, _⟩ => RankinSelbergFunctionalEquation₄.le f
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem isRationalGammaFactor_of_generic (g : IsIrreducibleGeneric ψ ρ) (g' : IsIrreducibleGeneric ψ τ) (l : m ≤ n) {γ} (h : IsSymmetricGammaFactor ψ ρ τ γ) : IsRationalGammaFactor ψ ρ τ γ := by
  rcases h with h | h
  · exact h
  · obtain rfl := l.antisymm (RationalGammaFactor.le h)
    exact gm_symm g.1 (isOfWhittakerType_of_irreducibleGeneric hc h1 g') (isOfWhittakerType_of_irreducibleGeneric hc h1 g) h
theorem gam_spec {x y : RepOfAnyRank v} (g : IsIrreducibleGeneric ψ x.2) (g' : IsIrreducibleGeneric ψ y.2) : IsSymmetricGammaFactor ψ x.2 y.2 (gam ψ x y) := Classical.epsilon_spec
  ((le_total y.1 x.1).elim (fun l => (gm_ex hc h1 g g' l).imp fun _ => .inl) fun l => (gm_ex hc h1 g' g l).imp fun _ => .inr)
theorem gam_gm {x y : RepOfAnyRank v} (g : IsIrreducibleGeneric ψ x.2) (g' : IsIrreducibleGeneric ψ y.2) (l : y.1 ≤ x.1) : IsRationalGammaFactor ψ x.2 y.2 (gam ψ x y) :=
  isRationalGammaFactor_of_generic hc h1 g g' l (gam_spec hc h1 g g')
theorem gam_symm (x y : RepOfAnyRank v) : gam ψ x y = gam ψ y x := congrArg _ (funext fun _ => propext or_comm)
theorem link' (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (g : IsIrreducibleGeneric ψ ρ0) (g' : IsIrreducibleGeneric ψ τ0) (s : WhittakerTypeLFactors.Sub ρ0 ρ ψ) (s' : WhittakerTypeLFactors.Sub τ0 τ ψ)
    (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) : IsGammaOfEpsilon v (gam ψ ⟨_, ρ0⟩ ⟨_, τ0⟩) P Pd ε := by
  rcases le_or_gt m n with l | l
  · exact link w w' (isOfWhittakerType_of_irreducibleGeneric hc h1 g) (isOfWhittakerType_of_irreducibleGeneric hc h1 g') s s' g'.1 L (gam_gm hc h1 (x := ⟨_, ρ0⟩) (y := ⟨_, τ0⟩) g g' l)
  · rw [gam_symm hc h1]
    refine link w' w (isOfWhittakerType_of_irreducibleGeneric hc h1 g') (isOfWhittakerType_of_irreducibleGeneric hc h1 g) s' s g.1 ?_ (gam_gm hc h1 (x := ⟨_, τ0⟩) (y := ⟨_, ρ0⟩) g' g l.le)
    rcases L with ⟨l', -⟩ | L | ⟨e, -⟩
    exacts [by omega, .inl L, by omega]
theorem isIrreducibleGeneric_trivial_gl_one : IsIrreducibleGeneric ψ (triv (GG 1 v)) := ⟨one_pos, ⟨fun _ => by convert isOpen_univ; exact Set.eq_univ_of_forall fun _ => rfl,
  (inferInstance : Nontrivial ℂ), fun W _ => (eq_bot_or_eq_top (α := Submodule ℂ ℂ) W)⟩, _,
  ⟨LinearMap.id, fun u hu y => by simp [superdiagonalSum_eq_sum, triv], (1 : ℂ), rfl⟩, fun e => one_ne_zero (congrFun e 1)⟩
theorem alg {Pad} (H : AxP ψ Pad) : Alg (fun x : RepOfAnyRank v => x.1) (fun x => IsIrreducibleGeneric ψ x.2) (gam ψ)
    (fun x y => ∃ π, Pad x.1 x.2 π ∧ y = ⟨x.1 + 1, π⟩) ⟨1, triv _⟩ where
  Gu := isIrreducibleGeneric_trivial_gl_one hc h1
  su := rfl
  pos _ h := h.1
  sym x y _ _ := gam_symm hc h1 x y
  ne x y g g' := by
    rcases gam_spec hc h1 g g' with ⟨A, B, a, b, -, e⟩ | ⟨A, B, a, b, -, e⟩ <;> rw [e] <;>
      refine div_ne_zero (mul_ne_zero (_root_.map_ne_zero _ |>.2 (pow_ne_zero _ ?_)) (RatFunc.algebraMap_ne_zero b))
        (RatFunc.algebraMap_ne_zero a)
    exacts [sgn_ne g'.2.1, sgn_ne g.2.1]
  ex x g := let ⟨π, h⟩ := H.ex _ _ g; ⟨_, π, h, rfl⟩
  pg := by rintro x _ g ⟨π, h, rfl⟩; exact ⟨(H.ig _ _ _ g h).1, rfl⟩
  pa := by
    rintro x _ ρ g ⟨π, h, rfl⟩ r l
    obtain ⟨p, q⟩ := H.ig _ _ _ g h
    obtain ⟨A, B, a, b, f, e⟩ := gam_gm hc h1 r g (by simp only at l; omega)
    obtain ⟨A', B', a', b', f', e'⟩ := gam_gm hc h1 (y := ⟨1, triv _⟩) r (isIrreducibleGeneric_trivial_gl_one hc h1) r.1
    rw [gm_uniq hc h1 r p (gam_gm hc h1 (y := ⟨_, π⟩) r p l.le)
      ⟨_, _, mul_ne_zero a a', mul_ne_zero b b', H.a _ _ _ _ _ _ _ _ _ g h l r.2.1.1 f f', rfl⟩, e, e', q,
      sgn_eq (c := 1) (isOfWhittakerType_of_irreducibleGeneric hc h1 (isIrreducibleGeneric_trivial_gl_one hc h1)) fun y => (one_smul ℂ y).symm, one_pow, map_one, map_mul, map_mul]
    ring
  pc := by
    rintro x _ x' _ τ g g' t ⟨π, h, rfl⟩ ⟨π', h', rfl⟩ l l'
    exact H.c _ _ _ _ _ _ _ _ _ _ _ _ g g' t h h' l l' (gam_gm hc h1 g t l)
      (gam_gm hc h1 (x := ⟨_, π⟩) (H.ig _ _ _ g h).1 t (l.trans (Nat.le_succ _))) (gam_gm hc h1 g' t l')
      (gam_gm hc h1 (x := ⟨_, π'⟩) (H.ig _ _ _ g' h').1 t (l'.trans (Nat.le_succ _)))
  p1 := by
    rintro _ ⟨π, h, rfl⟩
    have o := isIrreducibleGeneric_trivial_gl_one hc h1
    exact H.one π _ _ h (gam_gm hc h1 (x := ⟨1, triv _⟩) (y := ⟨1, triv _⟩) o o le_rfl)
      (gam_gm hc h1 (x := ⟨_, π⟩) (y := ⟨1, triv _⟩) (H.ig _ _ _ o h).1 o (Nat.le_succ _))
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open LocalHarmonicAnalysis.RankinSelbergGammaFactors LocalHarmonicAnalysis.RankinSelbergGammaFactors.X AutomorphicRepresentationsGL in
theorem LocalHarmonicAnalysis.RankinSelbergGammaFactors.jpss_gamma_multiplicativity_of (HA : ∀ (x : WeilDeligneTheory.Pt) ψ, WeilDeligneTheory.GoodPsi x ψ → AxA (v := x.v) ψ)
    (HP : ∀ (x : WeilDeligneTheory.Pt) ψ, WeilDeligneTheory.GoodPsi x ψ → ∃ Pad, AxP (v := x.v) ψ Pad) : RankinSelbergGammaMultiplicative := fun x n m β π ρ ψ P Pd ε Q Qd η n0 m0 G g r r' => by
  obtain ⟨hc, h1⟩ := id G
  obtain ⟨Pad, H⟩ := HP x ψ G
  have w := LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_ind hc h1 (fun i => (g i).1) fun i => (g i).2
  obtain ⟨π0, p1, p2, s⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_gen w
  have p : IsIrreducibleGeneric ψ π0 := ⟨n0, p1, p2⟩
  have r0 : IsIrreducibleGeneric ψ ρ := ⟨m0, r, r'⟩
  have gi : ∀ i, IsIrreducibleGeneric ψ (reindexToFin (π i)) := fun i => ⟨Fintype.card_pos_iff.2 (let ⟨a, e⟩ := β.surj i; ⟨⟨a, e⟩⟩),
    Lc.good_reidx _ (g i).1, (g i).2⟩
  have le : ∀ i, Fintype.card (β.B i) ≤ n := fun i => (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
  have key := (alg hc h1 H).all (π := ⟨n, π0⟩) (τ := fun i => ⟨_, reindexToFin (π i)⟩) p (fun i => ⟨gi i, le i⟩) (fun σ t l => by
    choose A B a b f e using fun i => gam_gm hc h1 (y := ⟨_, reindexToFin (π i)⟩) t (gi i) ((le i).trans l.le)
    have := HA x ψ G _ n σ.2 β π A B l n0 t.2.1.1 (fun i => (g i).1) fun i =>
      ((f i).resolve_right fun ⟨e, _⟩ => by have := le i; simp only at e l; omega).2
    rw [gm_uniq hc h1 t p (gam_gm hc h1 (y := ⟨_, π0⟩) t p l.le) ⟨_, _, Finset.prod_ne_zero_iff.2 fun i _ => a i,
      Finset.prod_ne_zero_iff.2 fun i _ => b i, RankinSelbergFunctionalEquation₄.mono le_rfl s.2 (.inl ⟨l, this⟩), rfl⟩,
      sgn_sub (isOfWhittakerType_of_irreducibleGeneric hc h1 p) w s.1, sgn_ind hc h1 (fun i => (g i).1) fun i => (g i).2]
    simp only [e, Finset.prod_div_distrib, Finset.prod_mul_distrib, map_prod, ← Finset.prod_pow]) ⟨m, ρ⟩ r0
  have wr := isOfWhittakerType_of_irreducibleGeneric hc h1 r0
  exact ⟨fun L L' => gam_of (link' hc h1 w wr p r0 s .rfl L) (fun i => link' hc h1 (isOfWhittakerType_of_irreducibleGeneric hc h1 (gi i)) wr (gi i) r0 .rfl .rfl (L' i))
    (by simpa only [gam_symm hc h1 _ ⟨m, ρ⟩] using key),
    fun L L' => gam_of (link' hc h1 wr w r0 p .rfl s L) (fun i => link' hc h1 wr (isOfWhittakerType_of_irreducibleGeneric hc h1 (gi i)) r0 (gi i) .rfl .rfl (L' i)) key⟩
end
end
