import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InducedFamily
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.CompactGroupMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up transposeInverse₃)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne norm_residueCardCpow)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {n m m' k : ℕ}

namespace InducedParameterContinuity
variable {A : Space L n} {π π' : Irr v n}

theorem exists_norm (r : A.Regular) (h : π'.Fits A) {ρ : Representation ℂ (GLv v n) π.V} (D : π.V ≃ₗ[ℂ] π'.V) (hD : ∀ g x, D (ρ g x) = π'.ρ g (D x)) {x} (hx : x ≠ 0) {e : Level v} (he : Fixed ρ (e.grp n) x) :
    ∃ w, ∃ N : Seminorm ℂ π.V, (w ∈ A.W ∧ IsCongruenceRightInvariant v e.1 w ∧ size L w = 1) ∧ ∀ ν, size L (act ν w) = N (comb ρ ν x) ^ 2 ∧ N (comb ρ ν x) ≤ ν.sum fun _ c => ‖c‖ := by
  obtain ⟨Λ, a⟩ := h
  have i := Set.injOn_univ.1 a.injOn
  have s := Space.size_pos (a.mapsTo (Set.mem_univ (D x))) fun z => hx (D.map_eq_zero_iff.1 (i (z.trans (π'.matrixCoefficientLinearMap Λ).map_zero.symm)))
  set c := ofReal (√(size L (π'.coef Λ (D x))))⁻¹ with hc
  have mem z : c • π'.coef Λ (D z) ∈ A.W := A.W.smul_mem _ (a.mapsTo trivial)
  have one : size L (c • π'.coef Λ (D x)) = 1 := by rw [size_smul, hc, norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt s.le, inv_mul_cancel₀ s.ne']
  obtain ⟨b, hb⟩ := RegularInnerProduct.core (c • π'.matrixCoefficientLinearMap Λ ∘ₗ D.toLinearMap) ((smul_right_injective _ (show c ≠ 0 by simpa [hc] using (Real.sqrt_pos.2 s).ne')).comp (i.comp D.injective)) mem
  let := b.toNormedAddCommGroup
  let := InnerProductSpace.ofCore b.toCore
  have sq z : size L (c • π'.coef Λ (D z)) = ‖z‖ ^ 2 := (congrArg re (hb z z)).symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) z)
  refine ⟨_, normSeminorm ℂ _, ⟨mem x, smoothOfLevel_iff.2 fun κ hκ g => ?_, one⟩, fun ν => ⟨?_, ?_⟩⟩
  · simp only [Pi.smul_apply, Adm.coef, rep_mul, ← hD, he κ hκ]
  · rw [coe_normSeminorm, ← sq, show D _ = _ from map_comb D.toLinearMap hD ν x, Adm.coef_comb]
    congr 1; funext g; simp [act, Finsupp.mul_sum, mul_left_comm]
  · rw [comb_apply, coe_normSeminorm]
    refine norm_sum_le_of_le ν.support fun g _ => ?_
    rw [norm_smul, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (_ : ‖ρ g x‖ ^ 2 = _), mul_one]
    rw [← sq, hD, Adm.coef_move, one_pow, ← one]
    rw [size, size, ← (s_form L).invariant n A g r _ (mem x) _ (mem x)]; rfl
theorem comb_level (e : Level v) (ν : GLv v n →₀ ℂ) : ∃ d : Level v, ∀ (ρ : Representation ℂ (GLv v n) π.V) x, Fixed ρ (e.grp n) x → Fixed ρ (d.grp n) (comb ρ ν x) := by
  choose d _ a using e.exists_conj (n := n)
  obtain ⟨d', b⟩ := Level.exists_le_finite (ν.support.finite_toSet.image d)
  exact ⟨d', fun ρ x h => comb_mem (S := fixedBy ρ _) fun g hg => h.move fun κ hκ => a g κ (Level.mono (b _ ⟨g, hg, rfl⟩) hκ)⟩
end InducedParameterContinuity
open InducedParameterContinuity

theorem s_continuous [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : ByLimits L R par) : St_continuous par := by
  intro n m m' h π τ τ' hτ hτ' a
  choose tp ℓ b using fun y => ((s_tempered H).2 n m m' h _ τ' (hpar.twist H hτ (a y).1).1 hτ').2 _ (a y).2
  choose M mem fit eq using fun y => hpar.model (tp y)
  obtain ⟨η, hη⟩ := exists_height v h
  choose ρ D hD c using fun y => exists_rep hη (b 0) (b y) (a y).1
  have i {x x'} (c : ∀ g, ℓ 0 ((π 0).ρ g x) = ℓ 0 ((π 0).ρ g x')) : x = x' := (b 0).injOn trivial trivial (funext c)
  have fx y (e : Level v) x : Fixed (ρ y) (e.grp n) x ↔ Fixed (π 0).ρ (e.grp n) x := forall₂_congr fun κ hκ => by
    rw [show ρ y κ x = (π 0).ρ κ x from i fun g => by simp [c, hη.1 g κ (Level.mem_maximalCompact₃ hκ)]]
  obtain ⟨e, x, hx, he⟩ := (π 0).exists_fixed
  choose w N hw hN using fun y => exists_norm (Lim.regular H.coherent₁ (mem y)) (fit y) (D y) (hD y) hx ((fx y e x).2 he)
  have ct ν g (l : Module.Dual ℂ _) : Tendsto (fun y => l (ℓ 0 ((π 0).ρ g (comb (ρ y) ν x)))) (𝓝 0) (𝓝 (l (ℓ 0 ((π 0).ρ g (comb (π 0).ρ ν x))))) := by
    simp only [comb_apply, Finsupp.sum, map_sum, map_smul, c, smul_eq_mul]
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (tendsto_iff_ultrafilter ..).2 fun U hU => ?_
  obtain ⟨M', lim, f⟩ := s_closed L H.place _ n ℝ U M w e (π 0) x H.coherent₁ hx (fun y => ⟨mem y, hw y⟩) fun ν hν => by
    obtain ⟨d, hd⟩ := comb_level (π := π 0) e ν
    have := tendsto_seminorm (U := 𝓝 (0 : ℝ)) (fun y => (N y).comp ((π 0).fixed d).subtype) (S := {f | ∃ g l, f = l ∘ₗ ℓ 0 ∘ₗ (π 0).ρ g ∘ₗ ((π 0).fixed d).subtype}) (fun z hz => ?_) (fun z => ?_)
      (u := fun y => ⟨_, (fx y d _).1 (hd _ x ((fx y e x).2 he))⟩) (by rintro _ ⟨g, l, rfl⟩; simpa [hν] using ct ν g l)
    · simpa [hN] using (this.pow 2).mono_left hU
    · by_contra! k
      exact hz (Subtype.ext (i fun g => by simpa using (Module.forall_dual_apply_eq_zero_iff ℂ (ℓ 0 ((π 0).ρ g z))).1 fun l => k _ ⟨g, l, rfl⟩))
    · obtain ⟨α, hα⟩ := (π 0).exists_comb hx z
      obtain ⟨d', hd'⟩ := comb_level (π := π 0) e α
      obtain ⟨μ, s, s1, -, k⟩ := s_means _ (d.sub n) (d'.opn n) (d.compact n)
      refine ⟨fun y => ⟨comb (ρ y) (conv μ α) x, (fx y d _).1 ?_⟩, _, ?_, fun y => (hN y _).2⟩
      · rw [comb_conv]; exact (k _ _ _ (hd' _ x ((fx y e x).2 he))).2
      · rintro _ ⟨g, l, rfl⟩
        have := ct (conv μ α) g l
        rwa [comb_conv (ρ := (π 0).ρ), Module.End.mul_apply, hα, show comb (π 0).ρ μ z = z from apply_comb_const (ℓ := .id) s1 fun g hg => z.2 g (s hg)] at this
  beta_reduce
  rw [hpar.eq₂ H ⟨_, U, M, mem, lim⟩ f, funext eq]
  exact lim.2.1

end GeneralLinearForms.LocalBijection
