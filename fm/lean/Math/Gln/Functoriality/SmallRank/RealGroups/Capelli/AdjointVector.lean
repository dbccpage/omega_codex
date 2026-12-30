import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open NumberField Matrix MeasureTheory
open scoped ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.CapelliAdjointVector
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {K : Type} [Field K] [NumberField K] {φ : GK K n → ℂ} {π : Cusp K (Fin n)}
  {B : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) →ₗ⋆[ℂ] ℂ} {j : GLFin n 𝕜 →* GK K n}
theorem rπ (x) {b} (hb : b ∈ π.1) : rt x b ∈ π.1 := (LocalCoefficients.inv K _ π).1 x b hb
theorem rightTranslate_mem_translateSpanSup (x) {a} (ha : a ∈ TranslateSpanSup φ π) : rt x a ∈ TranslateSpanSup φ π :=
  (sup_le (Submodule.span_le.2 (by
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨x * y, rightTranslate_mul_eq _ _ _⟩)))
    (fun b hb => Submodule.mem_sup_right (rπ x hb)) : TranslateSpanSup φ π ≤ (TranslateSpanSup φ π).comap (rtL x)) ha
theorem r1 (a : GK K n → ℂ) : rt (1 : GK K n) a = a := by funext g; simp [rt]
theorem mv (hS : PeterssonProductProperties φ π B) (x) {a b} (ha : a ∈ TranslateSpanSup φ π) (hb : b ∈ π.1) : B (rt x a) b = B a (rt x⁻¹ b) := by
  rw [← hS.inv x a ha _ (rπ x⁻¹ hb), ← rightTranslate_mul_eq, mul_inv_cancel, r1]
variable (j π) in
def S : Submodule ℂ (GK K n → ℂ) :=
  Submodule.span ℂ {φ | ∃ M T, IsGK M ∧ IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}
theorem S_le : S π j ≤ π.1 := Submodule.span_le.2 (by rintro _ ⟨M, T, -, h, -, f, hf, rfl⟩; exact (h f hf).1)
theorem S_d (hS : PeterssonProductProperties φ π B) (cj : Continuous j) {ψ} (h : ψ ∈ S π j) : ∃ d : SquareMatrix₇ n 𝕜 →ₗ[ℝ] (GK K n → ℂ), ∀ X, d X ∈ S π j ∧
    (∀ g, HasDerivAt (fun t : ℝ => ψ (g * j (matrixExpGL X t))) (d X g) 0) ∧
    ∀ a ∈ TranslateSpanSup φ π, HasDerivAt (fun t : ℝ => B a (rt (j (matrixExpGL X t)) ψ)) (B a (d X)) 0 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨M, T, h1, h2, h3, f, hf, rfl⟩ := h
    exact ⟨T.restrictScalars ℝ ∘ₗ lX (h1 f hf).1, fun X => ⟨Submodule.subset_span ⟨M, T, h1, h2, h3, _, (h1 f hf).2.2.2 X, rfl⟩,
      (h2 f hf).2.2 X, hS.der 𝕜 j M T cj h1 h2 f hf X⟩⟩
  | zero => exact ⟨0, fun X => ⟨zero_mem _, fun g => hasDerivAt_const _ _, fun a _ => by
      have (x : GK K n) : rt x (0 : GK K n → ℂ) = 0 := rfl
      simpa [this] using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩⟩
  | add x y _ _ a b =>
    obtain ⟨d, a⟩ := a; obtain ⟨e, b⟩ := b
    refine ⟨d + e, fun X => ⟨add_mem (a X).1 (b X).1, fun g => ((a X).2.1 g).add ((b X).2.1 g), fun c hc => ?_⟩⟩
    have (z : GK K n) : rt z (x + y) = rt z x + rt z y := rfl
    simpa [this] using ((a X).2.2 c hc).fun_add ((b X).2.2 c hc)
  | smul s x _ a =>
    obtain ⟨d, a⟩ := a
    refine ⟨s • d, fun X => ⟨Submodule.smul_mem _ _ (a X).1, fun g => ((a X).2.1 g).const_mul s, fun c hc => ?_⟩⟩
    have (z : GK K n) : rt z (s • x) = s • rt z x := rfl
    simpa [this] using ((a X).2.2 c hc).const_mul (conj s)
variable (φ π j B) in
def M : Submodule ℂ (TranslateSpanSup φ π → GLFin n 𝕜 → ℂ) :=
  Submodule.span ℂ {μ | ∃ c ψ, SmoothG c ∧ ψ ∈ S π j ∧ μ = fun a h => c h * B (rt (j h) a.1) ψ}
theorem M_one {μ} (h : μ ∈ M φ π B j) : ∃ ψ ∈ S π j, ∀ a, μ a 1 = B a.1 ψ := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c, ψ, -, h, rfl⟩ := h
    exact ⟨conj (c 1) • ψ, Submodule.smul_mem _ _ h, fun a => by simp [r1]⟩
  | zero => exact ⟨0, zero_mem _, fun a => by simp⟩
  | add x y _ _ a b =>
    obtain ⟨d, a, a'⟩ := a; obtain ⟨e, b, b'⟩ := b
    exact ⟨d + e, add_mem a b, fun a => by simp [a', b']⟩
  | smul s x _ a =>
    obtain ⟨d, a, a'⟩ := a
    exact ⟨conj s • d, Submodule.smul_mem _ _ a, fun a => by simp [a']⟩
theorem M_d (hS : PeterssonProductProperties φ π B) (cj : Continuous j) {μ} (h : μ ∈ M φ π B j) : (∀ a, Continuous (μ a)) ∧
    ∃ d : SquareMatrix₇ n 𝕜 →ₗ[ℝ] (TranslateSpanSup φ π → GLFin n 𝕜 → ℂ), ∀ X, d X ∈ M φ π B j ∧
      ∀ a g, HasDerivAt (fun t : ℝ => μ a (g * matrixExpGL X t)) (d X a g) 0 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c, ψ, hc, h, rfl⟩ := h
    obtain ⟨d, hd⟩ := S_d hS cj h
    let b := Module.finBasis ℝ (SquareMatrix₇ n 𝕜)
    refine ⟨fun a => (LocalHarmonicAnalysis.Lr.F.continuous_of_smooth_on_generalLinear hc).mul ((hS.cont _ a.2 _ (S_le h)).comp cj),
      { toFun := fun X => (fun a h => lX hc X h * B (rt (j h) a.1) ψ) +
          ∑ i, fun a h => (c * fun h : GLFin n 𝕜 => (b.coord i (h.val * (-X) * (h⁻¹).val) : ℂ)) h * B (rt (j h) a.1) (d (b i))
        map_add' := fun X Y => ?_
        map_smul' := fun r X => ?_ }, fun X => ⟨add_mem (Submodule.subset_span ⟨_, ψ, smoothG_lieDerivative hc X, h, rfl⟩)
      (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, smoothG_mul hc (smooth_linearMap_conj _ _), (hd _).1, rfl⟩), fun a g => ?_⟩⟩
    · funext a h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, map_add, neg_add, mul_add, add_mul, Complex.ofReal_add,
        Finset.sum_add_distrib]
      ring
    · funext a h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, map_smul, ← smul_neg, Matrix.mul_smul, Matrix.smul_mul, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm (c h)]
    · have e (t) : B (rt (j (g * matrixExpGL X t)) a.1) ψ = B (rt (j g) a.1) (rt (j (matrixExpGL (g.val * (-X) * (g⁻¹).val) t)) ψ) := by
        rw [expG_conj, exp_neg', ← inv_inv (j (g * _ * _)), ← mv hS _ (rightTranslate_mem_translateSpanSup _ a.2) (S_le h), ← rightTranslate_mul_eq, ← map_inv, ← map_mul]
        congr 4; group
      simp only [e]
      refine ((hasDerivAt_lD_of_smoothG hc X g).fun_mul ((hd _).2.2 _ (rightTranslate_mem_translateSpanSup (j g) a.2))).congr_deriv ?_
      simp only [map_one, r1, expG_zero, mul_one, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
      refine congrArg₂ (· + ·) rfl ?_
      conv_lhs => rw [← b.sum_repr (g.val * (-X) * (g⁻¹).val)]
      simp only [map_sum, map_smul, Finset.mul_sum, ← Complex.coe_smul, LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul,
        mul_assoc, Module.Basis.coord_apply]
  | zero => exact ⟨fun a => continuous_const, 0, fun X => ⟨zero_mem _, fun a g => hasDerivAt_const _ _⟩⟩
  | add x y _ _ a b =>
    obtain ⟨a', d, a⟩ := a; obtain ⟨b', e, b⟩ := b
    exact ⟨fun c => (a' c).add (b' c), d + e, fun X => ⟨add_mem (a X).1 (b X).1, fun c g => ((a X).2 c g).add ((b X).2 c g)⟩⟩
  | smul s x _ a =>
    obtain ⟨a', d, a⟩ := a
    exact ⟨fun c => continuous_const.mul (a' c), s • d, fun X => ⟨Submodule.smul_mem _ _ (a X).1, fun c g => ((a X).2 c g).const_mul s⟩⟩
theorem smooth_apply_of_lieClosedFamilySmooth (hF : LieClosedFamilySmooth) (hS : PeterssonProductProperties φ π B) (cj : Continuous j) {μ} (h : μ ∈ M φ π B j) (a) : SmoothG (μ a) := by
  choose d hd using fun μ : M φ π B j => (M_d hS cj μ.2).2
  exact hF 𝕜 n (M φ π B j) (fun μ => μ.1 a) (fun X μ => ⟨d μ X, (hd μ X).1⟩) (fun μ => (M_d hS cj μ.2).1 a)
    (fun μ X g => (hd μ X).2 a g) (fun μ g => ⟨fun X Y => by simp, fun r X => by simp⟩) ⟨μ, h⟩
theorem adj (hS : PeterssonProductProperties φ π B) (cj : Continuous j) {ψ} (h : ψ ∈ S π j) (u : ℂ) : ∃ ψ' ∈ S π j, ∀ a ∈ TranslateSpanSup φ π,
    capelli (.id _) u (fun g => B (rt (j g) a) ψ) 1 = B a ψ' := by
  have m : (fun (a : TranslateSpanSup φ π) (g : GLFin n 𝕜) => B (rt (j g) a.1) ψ) ∈ M φ π B j :=
    Submodule.subset_span ⟨_, ψ, smoothG_const 1, h, by simp⟩
  have k (a : TranslateSpanSup φ π) := cap_map (L := fun X μ a => lie (.id _) X (μ a)) (L' := lie (.id _)) (M φ π B j) (LinearMap.proj a)
    (fun X μ hμ => ⟨by
      obtain ⟨-, d, hd⟩ := M_d hS cj hμ
      convert (hd X).1 using 1
      exact funext₂ fun a g => ((hd X).2 a g).deriv, rfl⟩) u m
  obtain ⟨ψ', h1, h2⟩ := M_one (k 0).1
  refine ⟨ψ', h1, fun a ha => ?_⟩
  rw [← cap_eq, ← h2 ⟨a, ha⟩]
  exact (congrFun (k ⟨a, ha⟩).2 1).symm
theorem cap_S (hS : PeterssonProductProperties φ π B) (cj : Continuous j) {ψ a} (h : ψ ∈ S π j) (ha : a ∈ S π j) (u : ℂ) :
    capelli (.id _) u (fun g => B (rt (j g) a) ψ) 1 = B (capelli j u a) ψ := by
  have e (x) {b} (hb : b ∈ π.1) : B (rt x b) ψ = conj (B (rt x⁻¹ ψ) b) := by
    rw [mv hS x (Submodule.mem_sup_right hb) (S_le h), hS.herm _ hb _ (rπ _ (S_le h))]
  have k := cap_map (L := lie j) (L' := lie (.id _)) (S π j) (LinearMap.pi fun g => B.flip ψ ∘ₗ rtL (j g))
    (fun X b hb => by
      obtain ⟨d, hd⟩ := S_d hS cj hb
      have : lie j X b = d X := funext fun g => ((hd X).2.1 g).deriv
      rw [this]
      refine ⟨(hd X).1, funext fun g => Eq.symm (HasDerivAt.deriv ?_)⟩
      show HasDerivAt (fun t => B (rt (j (g * matrixExpGL X t)) b) ψ) (B (rt (j g) (d X)) ψ) 0
      simp only [map_mul, rightTranslate_mul_eq, fun t => e (j g) (rπ (j (matrixExpGL X t)) (S_le hb)), e _ (S_le (hd X).1)]
      exact ((hd X).2.2 _ (Submodule.mem_sup_right (rπ _ (S_le h)))).star) u ha
  have := congrFun k.2 1
  rw [cap_eq, cap_eq] at this
  refine this.symm.trans ?_
  show B (rt (j 1) (capelli j u a)) ψ = _
  rw [map_one, r1]
end RamanujanSelberg.CapelliAdjointVector
namespace RamanujanSelberg
open CapelliAdjointVector AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
open scoped LocalHarmonicAnalysis.Lr.F in
theorem pairedInfCharTransfer_holds : PairedInfCharTransfer := by
  intro hC hW hF _ K _ _ n φ π B 𝕜 _ j l l' hS ⟨ψ, hψ, h0⟩ ⟨cj, hJ⟩ hφ hπ
  have h : ψ ∈ S π j := hJ hψ
  have φV : φ ∈ TranslateSpanSup φ π := Submodule.mem_sup_left (Submodule.subset_span ⟨1, r1 φ⟩)
  refine poly fun u => mul_right_cancel₀ h0 ?_
  obtain ⟨ψ', h1, h2⟩ := adj hS cj h u
  set c' := (l'.map (u + ·)).prod
  have k : ∀ a ∈ S π j, B a (ψ' - conj c' • ψ) = 0 := fun a ha =>
    (Submodule.span_le.2 (by
      rintro a ha
      have ha' : a ∈ S π j := Submodule.subset_span ha
      obtain ⟨M, T, -, -, h3, f, hf, rfl⟩ := ha
      have : capelli j u (T f) = c' • T f := funext fun g => (hπ _ (h3 f hf)).2.2 u g
      show B (T f) _ = 0
      rw [map_sub, ← h2 _ (Submodule.mem_sup_right (S_le ha')), cap_S hS cj h ha', this]
      simp) : S π j ≤ LinearMap.ker (B.flip (ψ' - conj c' • ψ))) ha
  have hw : ψ' - conj c' • ψ ∈ S π j := sub_mem h1 (Submodule.smul_mem _ _ h)
  have e : ψ' = conj c' • ψ := sub_eq_zero.1 (by_contra fun hn => by simpa only [k _ hw, Complex.zero_re, lt_irrefl] using hS.pos _ (S_le hw) hn)
  have : SecondCountableTopology (GLFin n 𝕜) := LocalHarmonicAnalysis.Lr.F.iSC
  have w := hW hC 𝕜 n {f | ∃ g, f = fun h => φ (g * j h)} (fun g => B (rt (j g) φ) ψ) u (l.map (u + ·)).prod
    (by
      rintro _ ⟨g, rfl⟩
      refine ⟨hφ.2.1 g, fun x => ?_⟩
      have := congrFun (cap_map (L := lie j) (L' := lie (.id _)) ⊤ (LinearMap.funLeft ℂ ℂ fun h => g * j h)
        (fun X v _ => ⟨trivial, funext fun y => by simp [lie, LinearMap.funLeft_apply, mul_assoc]⟩) u (v := φ) trivial).2 x
      rw [cap_eq, cap_eq] at this
      exact this.symm.trans (hφ.2.2 u _))
    (smooth_apply_of_lieClosedFamilySmooth hF hS cj (μ := fun a g => B (rt (j g) a.1) ψ) (Submodule.subset_span ⟨_, ψ, smoothG_const 1, h, by simp⟩) ⟨φ, φV⟩)
    (fun ν _ α hα ho => hS.fubini₃ _ ν α j hα cj (fun g => ho _ ⟨g, rfl⟩) _ hψ.1) 1
  rw [h2 φ φV, e, map_one, r1] at w
  rw [← w]; simp
end RamanujanSelberg
