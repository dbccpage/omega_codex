import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.RepresentativeCount
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.AdelicModel
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Integrability.Hilbert90OverRing
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Integrability.Unfolding
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HeightIntegrability
open NumberField Matrix Filter Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.A12.Int
open ArtinGalois.KA (entrywiseNorm)
open RamanujanSelberg.AdelicModelIsomorphism (sn co e)
open AutomorphicRepresentationsGL (FiniteAdeles₄ CP RP)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {N : ℕ}

theorem height (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] : ∃ r : ℕ, L1 fun g : Aˣ => ((1 + ‖g.1‖ + ‖g⁻¹.1‖) ^ r)⁻¹ := by
  have o := Units.isOpenEmbedding_val (R := A)
  have := o.locallyCompactSpace
  have := o.isEmbedding.secondCountableTopology
  let _ := borel Aˣ
  have : BorelSpace Aˣ := ⟨rfl⟩
  obtain ⟨r, h⟩ := ArchimedeanWhittakerTheory.Ker.int_gen (r := Units.coeHom A) o .haar
  exact ⟨r, .of (Continuous.inv₀ (f := fun g : Aˣ => (1 + ‖g.1‖ + ‖g⁻¹.1‖) ^ r) (by fun_prop) fun _ => by positivity) h⟩

open scoped Matrix.Norms.Operator in
theorem major_arch (pos : 0 < N) : ∃ (κ : ℕ) (φ : GL (Fin N) ℂ → ℝ), L1 φ ∧ ∃ U ∈ 𝓝 (1 : GL (Fin N) ℂ), ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map star = 1 →
    ∃ A : GL (Fin N) ℂ, s * A.1.map star = A.1 ∧ ∀ u ∈ U, (entrywiseNorm s ^ κ)⁻¹ ≤ φ (u * A⁻¹) := by
  have : NeZero N := ⟨pos.ne'⟩
  have c₁ : Continuous fun g : GL (Fin N) ℂ => ‖g.1‖ := Units.continuous_val.norm
  have c₂ : Continuous fun g : GL (Fin N) ℂ => ‖g⁻¹.1‖ := Units.continuous_coe_inv.norm
  obtain ⟨r, l⟩ : ∃ r : ℕ, L1 fun g : GL (Fin N) ℂ => ((1 + ‖g.1‖ + ‖g⁻¹.1‖) ^ r)⁻¹ := by
    exact height (Matrix (Fin N) (Fin N) ℂ)
  have le (M : Matrix (Fin N) (Fin N) ℂ) : ‖M‖ ≤ entrywiseNorm M := by
    rw [linfty_opNorm_def, show entrywiseNorm M = (∑ i, ∑ j, ‖M i j‖₊ : NNReal) by simp [entrywiseNorm], NNReal.coe_le_coe]
    exact Finset.sup_le fun _ m => Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖₊) (fun _ _ => by positivity) m
  have two (s : {s : Matrix (Fin N) (Fin N) ℂ // s * s.map star = 1}) : 2 ≤ 2 * entrywiseNorm s.1 := by linarith [ArtinGaloisProofs.ThetaRegularity.one_le_mnorm_of_mul_map_star_eq_one pos _ s.2]
  obtain ⟨A, e, a, b⟩ := hilbert90_moderate two (·.1) (·.2) fun i j s => by linarith [two s, ArtinGaloisProofs.ThetaRegularity.entry_le s.1 i j]
  have key {f : _ → Matrix (Fin N) (Fin N) ℂ} (h : ∀ i j, (f · i j) ∈ moderate ℂ two) : (fun x => 2 * entrywiseNorm (f x)) ∈ moderate ℝ two := by
    rw [show (fun x => 2 * entrywiseNorm (f x)) = 2 * ∑ i, ∑ j, fun x => ‖f x i j‖ by ext; simp [entrywiseNorm]]
    exact mul_mem (ofNat_mem _ 2) (sum_mem fun i _ => sum_mem fun j _ => (h i j).imp fun _ h x => (norm_norm _).trans_le (h x))
  obtain ⟨κ, h⟩ := pow_mem (add_mem (add_mem (one_mem _) (key b)) (key a)) r
  refine ⟨κ, _, ⟨l.1.const_mul _, fun μ _ => (l.2 μ).const_mul (2 ^ κ)⟩, _, ((c₁.tendsto' 1 1 (by simp)).eventually_le_const one_lt_two).and
    ((c₂.tendsto' 1 1 (by simp)).eventually_le_const one_lt_two), fun s hs => ⟨_, e ⟨s, hs⟩, fun u m => ?_⟩⟩
  rw [← inv_mul_le_iff₀ (by positivity), ← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (le_trans (pow_le_pow_left₀ (by positivity) ?_ r) ((le_abs_self _).trans (h ⟨s, hs⟩)))
  exact add_le_add (add_le_add le_rfl (norm_mul_le_of_le m.1 (le _))) ((norm_mul_le_of_le (le (A ⟨s, hs⟩).1) m.2).trans (mul_comm _ _).le)

theorem clean (x : FiniteAdeles₄ k) : ∃ a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k, ∃ b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k, x * a * (x * a) = x * a ∧ 1 - x * a = (1 - x) * b := by
  have (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) : ∃ a b : w.adicCompletion k, Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 ∧ x * a * (x * a) = x * a ∧ 1 - x * a = (1 - x) * b := by
    obtain h | h := le_or_gt 1 (Valued.v x)
    · have : x ≠ 0 := fun e => by simp [e] at h
      exact ⟨x⁻¹, 0, by simp [this, inv_le_one_of_one_le₀ h]⟩
    · replace h := Valuation.map_one_sub_of_lt _ h
      have : 1 - x ≠ 0 := fun e => by simp [e] at h
      exact ⟨0, (1 - x)⁻¹, by simp [this, h]⟩
  choose a b ha hb e₁ e₂ using fun w => this w (x w)
  exact ⟨⟨a, .of_forall ha⟩, fun w => Valued.toNormedField.norm_le_one_iff.2 (ha w), ⟨b, .of_forall hb⟩, fun w => Valued.toNormedField.norm_le_one_iff.2 (hb w),
    Subtype.ext (funext e₁), Subtype.ext (funext e₂)⟩

variable (N) in
open Pointwise in
theorem major_fin {C : Set (FiniteAdeles₄ k)} (hC : IsCompact C) : ∃ φ : GL (Fin N) (FiniteAdeles₄ k) → ℝ, L1 φ ∧ ∃ U ∈ 𝓝 (1 : GL (Fin N) (FiniteAdeles₄ k)), ∀ s : Matrix (Fin N) (Fin N) (FiniteAdeles₄ k),
    s * s.map star = 1 → (∀ i j, s i j ∈ C) → ∃ A : GL (Fin N) (FiniteAdeles₄ k), s * A.1.map star = A.1 ∧ ∀ u ∈ U, φ (u * A⁻¹) = 1 := by
  obtain ⟨θ, ne⟩ := DFunLike.ne_iff.1 (IsCMField.complexConj_ne_one k)
  let j := sn.comp (algebraMap k (RamanujanSelberg.Ad k))
  obtain ⟨K, hK, h⟩ := hilbert90_compact (n := Fin N) (fun m h => map_natCast j m ▸ (Nat.cast_ne_zero.2 h).isUnit.map j) ((sub_ne_zero.2 ne).isUnit.map j)
    ((DefiniteUnitaryTraceFormula.star_finitePart_algebraMap _).trans ((congrArg j (by simp)).trans (j.map_neg _))) AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ hC clean
  obtain ⟨U, hU, n⟩ := exists_compact_mem_nhds (1 : GL (Fin N) (FiniteAdeles₄ k))
  obtain ⟨φ, one, -, c, -⟩ := exists_continuous_one_zero_of_isCompact (hU.mul hK.inv) isClosed_empty (Set.disjoint_empty _)
  exact ⟨φ, .of_compact φ.2 c, U, n, fun s a b => (h s a b).imp fun A h => ⟨h.2, fun u m => one (Set.mul_mem_mul m (Set.inv_mem_inv.2 h.1))⟩⟩

section
variable {R S : Type} [CommRing R] [CommRing S] [StarRing S] {c : R ≃+* R} {f : R →+* S} (h : ∀ x, f (c x) = star (f x)) {s y : GL (Fin N) R}
include h

theorem map_bar (y : GL (Fin N) R) : (GeneralLinearGroup.map f (s * GeneralLinearGroup.map c.toRingHom y)).1 = s.1.map f * (y.1.map f).map star :=
  Matrix.map_mul.trans (congrArg _ (Matrix.ext fun _ _ => h _))

theorem map_mul_map_star_eq_one (e : s * GeneralLinearGroup.map c.toRingHom s = 1) : s.1.map f * (s.1.map f).map star = 1 := by rw [← map_bar h, e, _root_.map_one]; rfl

theorem map_eq {A} (e : GeneralLinearGroup.map f y = A) (k : s.1.map f * A.1.map star = A.1) : GeneralLinearGroup.map f (s * GeneralLinearGroup.map c.toRingHom y) = A := by
  subst e; exact Units.ext ((map_bar h y).trans k)
end

theorem major {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (pos : 0 < N) : ∃ κ : ℕ, ∀ C : Set (FiniteAdeles₄ k), IsCompact C → ∃ f : RamanujanSelberg.G k N → ℝ, L1 f ∧
    ∃ U ∈ 𝓝 (1 : RamanujanSelberg.G k N), ∀ s : RamanujanSelberg.G k N, s * GeneralLinearGroup.map c.toRingHom s = 1 → (∀ i j, sn (s.1 i j) ∈ C) →
      ∃ y : RamanujanSelberg.G k N, s = y⁻¹ * 1 * GeneralLinearGroup.map c.toRingHom y ∧ ∀ u ∈ U, ∏ w, (entrywiseNorm (s.1.map (co ⟨w, IsTotallyComplex.isComplex w⟩)) ^ κ)⁻¹ ≤ f (u * y) := by
  classical
  obtain ⟨κ, φ, l, U, hU, h⟩ := major_arch pos
  refine ⟨κ, fun C hC => ?_⟩
  obtain ⟨ψ, l', V, hV, h'⟩ := major_fin N hC
  have l₀ : L1 fun _ : RP k → GL (Fin N) ℝ => 1 := .of_compact continuous_const Set.subsingleton_of_subsingleton.isCompact
  have t := (map_continuous (e (K := k) (n := N))).tendsto' 1 1 (_root_.map_one e)
  refine ⟨_, ((l₀.prod (l.pi (CP k))).prod l').comp (e (K := k) (n := N)), _,
    (eventually_all.2 fun w => (t.fst_nhds.snd_nhds.apply_nhds w).eventually_mem hU).and (t.snd_nhds.eventually_mem hV), fun s hs m => ?_⟩
  choose A a le using fun w => h _ (map_mul_map_star_eq_one (DefiniteUnitaryTraceFormula.co_conj hc w) hs)
  obtain ⟨B, b, one⟩ := h' _ (map_mul_map_star_eq_one (DefiniteUnitaryTraceFormula.sn_conj_eq_star hc) hs) m
  obtain ⟨y, hy⟩ := (e (K := k) (n := N)).surjective ((1, A), B)
  refine ⟨y⁻¹, ?_, fun u m => ?_⟩
  · rw [inv_inv, mul_one, MonoidHom.map_inv, eq_mul_inv_iff_mul_eq]
    refine (e (K := k) (n := N)).injective (.trans ?_ hy.symm)
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w => map_eq (y := y) (DefiniteUnitaryTraceFormula.co_conj hc w) (congrArg (·.1.2 w) hy) (a w)))
      (map_eq (y := y) (DefiniteUnitaryTraceFormula.sn_conj_eq_star hc) (congrArg (·.2) hy) b)
  · rw [_root_.map_mul e, map_inv e, hy]
    change _ ≤ (1 * ∏ w, φ ((e u).1.2 w * (A w)⁻¹)) * ψ ((e u).2 * B⁻¹)
    rw [one _ m.2, one_mul, mul_one, ← (Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex).symm.prod_comp]
    exact Finset.prod_le_prod₀ (fun _ _ => by unfold entrywiseNorm; positivity) fun w _ => le _ _ (m.1 _)

end ArtinSoluble.X.A12.Int
