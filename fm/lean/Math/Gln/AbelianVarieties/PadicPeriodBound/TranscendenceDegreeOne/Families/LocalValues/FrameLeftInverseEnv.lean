import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ClassesModuloPowersEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.BasePointEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsOnBranches
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.AlgebraicApproximation
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.IntegralInverse
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.LagrangeInterpolation

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MumfordTateTateForms.LU (ExtendsOnConstants RelatedPadicPoints ExtendsTaylorMap exists_extendsTaylorMap_X_eq vlift exists_algebraic_approximation_coeff exists_separated_branches exists_left_inverse_up_to_prime_pow exists_lagrange_interpolation_mod_ideal exists_mul_factorial_eq_p_pow)
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {j N m : ℕ} {φ : (c.X j).S →+* ℂ_[p]} {w w' : Ax → PS n ℂ_[p]} {e : c.V → ℕ} {o : Fin n → ℕ} {a : Ax → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (c j) in
def Cx.frV (x : c.β.ι j) : (c.X j).S := ⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (c.fr j).b (c.eβ j x).1 * ⟨_, (c.X j).le a_mem⟩ ^ ((c.eβ j x).2 : ℕ)
theorem Cx.gen_eq (x : c.β.ι j) (y : ExponentBox₅ e) : c.cov.fr j x * c.cov.y j (.monomial (mon y) 1) = c.embedIntoCoverHom j (c.frV j x) *
    (∏ u, c.cov.y j (.X (Sum.inr u)) ^ (y (Sum.inr u) : ℕ)) * ∏ i, c.embedIntoCoverHom j ((c.X j).y i) ^ (y (Sum.inl i) : ℕ) := by
  rw [← ((c.iso_eq j).2 (c.inS j (c.frV j x))).2.2 x rfl, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_one, one_mul, map_prod, mul_assoc, mul_comm (∏ u : Ax, _)]
  simp only [map_pow, c.iso_y]
  exact congrArg _ (Fintype.prod_sum_type (α₁ := Fin n) (α₂ := Ax) _)
namespace Cx.Pt
variable (π j) in
theorem ex_T : ∃ T : ((c.X j).S →+* ℂ_[p]) → (Ax → PS n ℂ_[p]) → (MvPolynomial Ax (MumfordTateTateForms.LU.TowerCoordinateSubring (c.X j)) →+* PS n ℂ_[p]),
    ∀ φ w, ExtendsOnConstants _ π.io φ → ExtendsTaylorMap _ π.io φ (T φ w) ∧ ∀ u, T φ w (.X u) = w u := by
  obtain ⟨j₀, e, -, v, -⟩ := π.ok.exists
  obtain ⟨φ₁, b⟩ := vlift (c.X j) π.φ₀
  obtain ⟨T₁, -⟩ := exists_extendsTaylorMap_X_eq c.st (c.X j) (io := π.io) (lift_vc _ b fun f y z => (DFunLike.congr_fun e f).symm.trans (v _ y z)) (0 : Ax → _)
  exact ⟨fun φ w => @epsilon _ ⟨T₁⟩ _, fun φ w h => epsilon_spec (exists_extendsTaylorMap_X_eq c.st _ h w)⟩
variable (π φ w) in
def TT : c.cov.S j →+* PS n ℂ_[p] := ((π.ex_T j).choose φ w).comp (c.iso j).symm.toRingHom
variable (π) in
def x (i : Fin n) : ℂ_[p] := π.φ₀ ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩
variable (π φ) in
structure PointHomLaws : Prop where
  vc : ExtendsOnConstants _ π.io φ
  int : ∀ f, φ f ∈ PadicFieldIntegerSubring (π.o.k j)
  tame : (c.fr j).Tame _ φ
  y : ∀ i, φ ((c.X j).y i) = π.x i
abbrev sg (φ : (c.X j).S →+* ℂ_[p]) (σ : (c.X j).G) := φ.comp σ.1.toRingHom
variable (π j N w) in
def FrameCondition₂ : Prop := ∀ u, (p : PS n ℂ_[p]) ^ N * w u ∈ π.o.IntegralSeries₄ j n
abbrev sf (w : Ax → PS n ℂ_[p]) (s : ExponentBox₅ a) (u : Ax) : PS n ℂ_[p] := w u + ((s u : ℕ) : PS n ℂ_[p])
theorem FrameCondition₂.sf (h : π.FrameCondition₂ j N w) (s : ExponentBox₅ a) : π.FrameCondition₂ j N (sf w s) := fun u => by
  rw [mul_add]; exact add_mem (h u) (mul_mem (pow_mem (natCast_mem _ _) _) (natCast_mem _ _))
theorem FrameCondition₂.mono (h : π.FrameCondition₂ j N w) (l : N ≤ m) : π.FrameCondition₂ j m w := fun u => by
  rw [← Nat.sub_add_cancel l, pow_add, mul_assoc]; exact mul_mem (pow_mem (natCast_mem _ _) _) (h u)
theorem FrameCondition₂.prod (h : π.FrameCondition₂ j N w) {y : Ax → ℕ} (l : ∀ u, y u ≤ a u) (l' : N * ∑ u, a u ≤ m) : (p : PS n ℂ_[p]) ^ m * ∏ u, w u ^ y u ∈ π.o.IntegralSeries₄ j n := by
  rw [← Nat.sub_add_cancel ((Nat.mul_le_mul_left N (Finset.sum_le_sum fun u _ => l u)).trans l'), pow_add, mul_assoc, pow_mul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (pow_mem (natCast_mem _ _) _) (prod_mem fun u _ => mul_pow _ (w u) _ ▸ pow_mem (h u) _)
theorem p_coeff (F : PS n ℂ_[p]) (β) : coeff β ((p : PS n ℂ_[p]) ^ N * F) = p ^ N * coeff β F := by
  rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])), ← map_pow, MvPowerSeries.coeff_C_mul]
variable (m φ w) in
def FrameSeries (x : c.β.ι j) (y : Ax → ℕ) : PS n ℂ_[p] := (c.X j).residueDiscTaylorSeries φ (c.frV j x) * ((p : PS n ℂ_[p]) ^ m * ∏ u, w u ^ y u)
variable (c j p m ι e) in
abbrev gn := ((p : c.cov.S j) ^ m) • c.cov.gen j ι e
variable (h : π.PointHomLaws φ)
include h
theorem PointHomLaws.T_em (f) : π.TT φ w (c.embedIntoCoverHom j f) = (c.X j).residueDiscTaylorSeries φ f :=
  (congrArg _ ((c.iso j).symm_apply_apply _)).trans ((((π.ex_T j).choose_spec φ w h.vc).1 _).1 f rfl)
theorem PointHomLaws.T_X (u) : π.TT φ w (c.cov.y j (.X (Sum.inr u))) = w u :=
  (congrArg _ ((congrArg _ ((c.iso_eq j).1 u).symm).trans ((c.iso j).symm_apply_apply _))).trans (((π.ex_T j).choose_spec φ w h.vc).2 u)
theorem PointHomLaws.eval_generator_eq_ite (i : ι) (s) : π.TT φ w (gn p c j m e ι i s) = if i = s.1.1 then FrameSeries m φ w s.1.2 (fun u => s.2 (Sum.inr u)) * ∏ i, (.C (π.x i) + .X i) ^ (s.2 (Sum.inl i) : ℕ) else 0 := by
  rw [gn, Matrix.smul_apply, Cov.gen, rowS]
  split_ifs
  · simp only [smul_eq_mul, c.gen_eq, map_mul, map_prod, map_pow, map_natCast, h.T_em, h.T_X, FrameSeries, ← h.y, show ∀ i, (c.X j).residueDiscTaylorSeries φ _ = _ from (c.X j).tay_y c.st.fam φ]; ring
  · simp
theorem PointHomLaws.tay (f) : (c.X j).residueDiscTaylorSeries φ f ∈ π.o.IntegralSeries₄ j n := fun β => mem_admissible_iff.2 ⟨div_mem (mem_admissible_iff.1 (h.int _)).1 (natCast_mem _ _), (c.X j).tay_int φ c.st (fun f => (mem_admissible_iff.1 (h.int f)).2) f β⟩
theorem PointHomLaws.x_mem (i) : π.x i ∈ PadicFieldIntegerSubring (π.o.k j) := h.y i ▸ h.int _
theorem PointHomLaws.frameSeries_mem_integral (i : π.FrameCondition₂ j N w) (x) {y : Ax → ℕ} (l : ∀ u, y u ≤ a u) (l' : N * ∑ u, a u ≤ m) : FrameSeries m φ w x y ∈ π.o.IntegralSeries₄ j n := mul_mem (h.tay _) (i.prod l l')
theorem PointHomLaws.generator_mem_integralSeries (i : π.FrameCondition₂ j N w) (l : ∀ u, e (Sum.inr u) ≤ a u) (l' : N * ∑ u, a u ≤ m) (y : ι) (s) : π.TT φ w (gn p c j m e ι y s) ∈ π.o.IntegralSeries₄ j n := by
  rw [h.eval_generator_eq_ite]; split_ifs; exacts [mul_mem (h.frameSeries_mem_integral i _ (fun u => (s.2 _).2.le.trans (l u)) l') (Pw.seriesReduction_prod_translate h.x_mem _).1, zero_mem _]
theorem PointHomLaws.residueSeries_generator (i : π.FrameCondition₂ j N w) (l : ∀ u, e (Sum.inr u) ≤ a u) (l' : N * ∑ u, a u ≤ m) (y : ι) (s) : π.o.rs j (π.TT φ w (gn p c j m e ι y s)) = if y = s.1.1 then
    π.o.rs j (FrameSeries m φ w s.1.2 fun u => s.2 (Sum.inr u)) * ∏ i, (.C (π.o.rd j (π.x i)) + .X i) ^ (s.2 (Sum.inl i) : ℕ) else 0 := by
  rw [h.eval_generator_eq_ite]; split_ifs
  exacts [by rw [Pw.seriesReduction_mul (h.frameSeries_mem_integral i _ (fun u => (s.2 _).2.le.trans (l u)) l') (Pw.seriesReduction_prod_translate h.x_mem _).1, (Pw.seriesReduction_prod_translate h.x_mem _).2], (π.o.rsH j n).map_zero]
theorem PointHomLaws.jetMatrix_generator_congr (q : ∀ u, jm o (w' u) = jm o (w u)) (y : ι) (s) : jm o (π.TT φ w' (gn p c j m e ι y s)) = jm o (π.TT φ w (gn p c j m e ι y s)) := by
  have : ∀ F G : PS n ℂ_[p], jm o F = jm o G ↔ Ideal.Quotient.mk (RingHom.ker (jH (S := ℂ_[p]) o)) F = Ideal.Quotient.mk _ G := fun F G => by
    rw [Ideal.Quotient.eq, RingHom.sub_mem_ker_iff]; rfl
  simp only [this] at q ⊢
  simp only [h.eval_generator_eq_ite, FrameSeries, apply_ite (Ideal.Quotient.mk _), map_mul, map_prod, map_pow, q]
theorem PointHomLaws.sg (σ) : π.PointHomLaws (sg φ σ) ∧ ∀ f, (c.X j).residueDiscTaylorSeries (sg φ σ) f = (c.X j).residueDiscTaylorSeries φ (σ.1 f) := by
  refine ⟨⟨fun f y a => (congrArg φ (cst_fix _ a _ σ.2)).trans (h.vc f y a), fun _ => h.int _, ⟨fun τ => h.tame.1 (σ * τ), ?_⟩,
    fun i => (congrArg φ ((((c.X j).fixed _).2 (pol_le (coordinate_mem_polynomialSubring i))) _ σ.2)).trans (h.y i)⟩, fun f => funext fun β => congrArg (φ · / _) (Subtype.ext ((c.X j).comm σ β f))⟩
  obtain ⟨M, a, b⟩ := h.tame.2
  exact ⟨fun x τ => M x (σ * τ), Matrix.ext fun x y => (Equiv.sum_comp (Equiv.mulLeft σ) fun τ => M x τ * φ (τ.1 ((c.fr j).b y))).trans (congrFun₂ a x y), fun _ _ => b _ _⟩
theorem PointHomLaws.frame_leftInverse_condition (i : π.FrameCondition₂ j N w) : Alq π.o j (c.cov.o j) ((jH o).comp (π.TT φ w)) := alg_of fun U fin => by
  have := (π.o.fin j).1
  have p0 : (0 : ℝ) < ((p : ℝ) ^ π.r j)⁻¹ := inv_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)
  obtain ⟨a₁, a₂⟩ := (π.ex_T j).choose_spec φ w h.vc
  obtain ⟨L, φ', T, f, lk, li, v, lm, nr⟩ := exists_algebraic_approximation_coeff c.st _ (c.fr j) h.vc (fun f => mem_admissible_iff.1 (h.int f)) (h.tame.1 1).2 a₁ (fun u β => by
      have := mul_mem (inv_mem (pow_mem (natCast_mem (π.o.k j) p) N)) (mem_admissible_iff.1 (i u β)).1
      rwa [p_coeff, inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), ← a₂] at this)
    _ ((fin.image (c.iso j).symm).prod (Set.finite_range fun z : ExponentBox₅ o × ExponentBox₅ o => mon z.1 - mon z.2)) p0
  refine ⟨L, (jH o).comp (T.comp (c.iso j).symm.toRingHom), f, lk, li, fun f y x => ?_, fun x => (congrArg (jH o)
    ((congrArg T ((congrArg _ (c.iso_C j x).symm).trans ((c.iso j).symm_apply_apply _))).trans ((v _).2 x rfl))).trans (jetHom_C _ _), fun f d y x => ?_⟩
  · change jm _ _ _ _ ∈ _
    rw [jetMatrix_apply₂]; split_ifs; exacts [lm _ _, zero_mem _]
  · change ‖jm _ _ _ _ - jm _ _ _ _‖ ≤ _
    rw [jetMatrix_apply₂, jetMatrix_apply₂]; split_ifs
    exacts [nr (_, _) ⟨⟨f, d, rfl⟩, (y, x), rfl⟩, by simpa using p0.le]
omit h
theorem lag (i : π.FrameCondition₂ j N w) (i' : π.FrameCondition₂ j N w') (a : Ax → ℕ) : ∃ I T : Matrix (ExponentBox₅ a) (ExponentBox₅ a) (PS n ℂ_[p]), (∀ x y, I x y ∈ π.o.IntegralSeries₄ j n ∧ T x y ∈ π.o.IntegralSeries₄ j n) ∧
    (∀ x y, ∑ z, I x z * ∏ u, sf w z u ^ (y u : ℕ) = if x = y then (p : PS n ℂ_[p]) ^ ((N + 1) * ∑ u, a u) else 0) ∧
    (∀ x y : ExponentBox₅ a, ∑ z, T x z * ∏ u, sf w z u ^ (y u : ℕ) = (p : PS n ℂ_[p]) ^ ((2 * N + 1) * ∑ u, a u) * ∏ u, sf w' x u ^ (y u : ℕ)) ∧
    ∀ (J : Ideal (PS n ℂ_[p])) x y, (∀ u, w' u - w u ∈ J → x u ≠ y u → T x y ∈ J) ∧ ((∀ u, w' u - w u ∈ J) → T x x - (p : PS n ℂ_[p]) ^ ((2 * N + 1) * ∑ u, a u) ∈ J) :=
  exists_lagrange_interpolation_mod_ideal _ _ (natCast_mem _ _) (fun m => let ⟨v, a, a'⟩ := exists_mul_factorial_eq_p_pow (k := π.o.k j) m; ⟨.C v, Pw.C_mem (mem_admissible_iff.2 a), by simpa using congrArg (MvPowerSeries.C (σ := Fin n)) a'⟩) N a w w' fun u => ⟨i u, i' u⟩
variable (π j) in
def Tot (Ψ : c.β.ι j → (c.X j).S →+* ℂ_[p]) (f : (c.X j).G ↪ c.β.ι j) : Prop := (∀ x, π.PointHomLaws (Ψ x)) ∧ (∀ σ, Ψ (f σ) = sg (π.φ j) σ) ∧
  ∃ I : Matrix _ _ ℂ_[p], π.o.PadicMatrixCondition j I ∧ I * (Matrix.of fun y x => Ψ y (c.frV j x)) = (p : ℂ_[p]) ^ (c.C₀ * c.ν j ^ 2) • 1
variable (π) in
theorem tot : ∀ᶠ j in c.UU, π.PointHomLaws (π.φ j) ∧ ∃ Ψ f, π.Tot j Ψ f := π.ok.mono fun j ⟨e, i, v, _, t⟩ => by
  have G : ∀ φ, RelatedPadicPoints _ (π.φ j) φ → ExtendsOnConstants _ π.io φ → π.PointHomLaws φ := fun φ a b => ⟨b, (t φ a).2, (t φ a).1, fun i => (a _ (coordinate_mem_polynomialSubring i)).trans (lift_eq _ e _ _)⟩
  obtain ⟨ψ, i₀, -, z, q⟩ := exists_separated_branches c.st _ c.bas v fun f => (mem_admissible_iff.1 (i f)).2
  replace G := fun i => G _ (q i).1 (q i).2.1
  choose M a b using fun i => (G i).tame.2
  obtain ⟨I, d, f⟩ := exists_left_inverse_up_to_prime_pow (k := π.o.k j) _ M (fun i => ψ i (⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ ^ (c.C₀ * c.ν j ^ 2 + c.C₀))) (fun i => ψ i ⟨_, (c.X j).le a_mem⟩)
    (fun i => ⟨a i, fun x y => ⟨(mem_admissible_iff.1 ((G i).int _)).1, b i x y⟩⟩) fun i => ⟨(mem_admissible_iff.1 ((G i).int _)).1, unit_norm _ (fun f => (mem_admissible_iff.1 ((G i).int f)).2)
      (((IsUnit.of_mul_eq_one _ (bd_unit c.st)).map (Subring.inclusion (c.X j).le)).pow _), mem_admissible_iff.1 ((G i).int _), (q i).2.2⟩
  refine ⟨z ▸ G i₀, fun x => sg (ψ (c.eβ j x).2) (c.eβ j x).1, ⟨fun σ => (c.eβ j).symm (σ, i₀), fun _ _ h => by simpa using h⟩, fun x => ((G _).sg _).1, fun σ => by simp [z],
    I.submatrix (c.eβ j) (c.eβ j), fun _ _ => mem_admissible_iff.2 (d _ _), Matrix.ext fun x y => ?_⟩
  refine Eq.trans (Fintype.sum_equiv (c.eβ j) _ _ fun u => congrArg _ ?_) ((congrFun₂ f (c.eβ j x) (c.eβ j y)).trans (by simp [one_apply]))
  have := fun f m => ((c.X j).fixed f).2 m _ (c.eβ j u).1.2
  change ψ _ ((c.eβ j u).1.1 _) = _
  simp only [frV, map_mul, map_pow, this ⟨_, (c.X j).le a_mem⟩ a_mem, this ⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ (pol_le (bd_mem c.st)), of_apply]
theorem Tot.inv {Ψ f} (h : π.Tot j Ψ f) (i : π.FrameCondition₂ j N w) (l : N * ∑ u, a u ≤ m) : ∃ I : Matrix (c.β.ι j × ExponentBox₅ a) (c.β.ι j × ExponentBox₅ a) (π.o.O j),
    I * (Matrix.of fun q y : c.β.ι j × ExponentBox₅ a => π.o.rs j (FrameSeries m (Ψ q.1) (sf w q.2) y.1 fun u => y.2 u)).map constantCoeff =
      (p : π.o.O j) ^ (c.C₀ * c.ν j ^ 2 + (m + (N + 1) * ∑ u, a u)) • 1 := by
  obtain ⟨G, -, I, d, f⟩ := h
  obtain ⟨I', _, d', f', -⟩ := lag i i a
  refine ⟨_, (Pw.PadicMatrixCondition.mul (s := I ⊗ₖ I'.map constantCoeff) (t := .of fun q y : c.β.ι j × ExponentBox₅ a => constantCoeff (FrameSeries m (Ψ q.1) (sf w q.2) y.1 fun u => y.2 u))
    (fun _ _ => mul_mem (d _ _) ((d' _ _).1 0)) fun q y => (G _).frameSeries_mem_integral (i.sf _) _ (fun u => (y.2 u).2.le) l 0).2.symm.trans (Matrix.ext fun x y => ?_)⟩
  have : (I ⊗ₖ I'.map constantCoeff * Matrix.of fun q y : c.β.ι j × ExponentBox₅ a => constantCoeff (FrameSeries m (Ψ q.1) (sf w q.2) y.1 fun u => y.2 u)) x y =
      (∑ z, I x.1 z * Ψ z (c.frV j y.1)) * constantCoeff ((p : PS n ℂ_[p]) ^ m * ∑ z, I' x.2 z * ∏ u, sf w z u ^ (y.2 u : ℕ)) := by
    rw [Matrix.mul_apply, sum_prod_type, Finset.mul_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [of_apply, FrameSeries, map_mul, show constantCoeff ((c.X j).residueDiscTaylorSeries _ _) = _ from (c.X j).tay_const c.st.fam _ _]; simp only [map_mul, kroneckerMap_apply, map_apply]; ring
  rw [map_apply, this, f', show ∑ z, I x.1 z * Ψ z (c.frV j y.1) = _ from congrFun₂ f x.1 y.1, ← Pw.placeReduction_prime_pow]
  by_cases u : x.1 = y.1 <;> by_cases u' : x.2 = y.2 <;> simp [one_apply, Prod.ext_iff, u, u', pow_add]
end Cx.Pt

end TranscendenceDegreeOne.E
