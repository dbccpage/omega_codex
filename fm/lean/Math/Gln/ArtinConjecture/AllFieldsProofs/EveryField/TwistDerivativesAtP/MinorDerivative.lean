import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorContinuity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

def powerBasisCoordinate {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B)) (u : AdjoinRoot Q) (j : ℕ) : B :=
  if hj : j < (AdjoinRoot.powerBasis' d.monic).dim then (AdjoinRoot.powerBasis' d.monic).basis.repr u ⟨j, hj⟩ else 0

theorem L_expand' {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B))
    (L : AdjoinRoot Q →+* R) (hL : ∀ b, L (algebraMap B _ b) = y.f b) (u : AdjoinRoot Q) :
    L u = ∑ j ∈ Finset.range Q.natDegree, y.f (powerBasisCoordinate d u j) * L (AdjoinRoot.root Q) ^ j := by
  have hdim : (AdjoinRoot.powerBasis' d.monic).dim = Q.natDegree := AdjoinRoot.powerBasis'_dim d.monic
  rw [L_expand y d L hL u, ← hdim, ← Fin.sum_univ_eq_sum_range (fun j => y.f (powerBasisCoordinate d u j) * L (AdjoinRoot.root Q) ^ j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powerBasisCoordinate, dif_pos j.2, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, map_pow]

theorem eventually_padicIntHom_sub_mem_pow {G : Type} [CommGroup G] [TopologicalSpace G] (η : G →ₜ* Multiplicative ℤ_[p]) (e : ℕ) (t : G) :
    ∀ᶠ t' in nhds t, padicIntHom p B (η t').toAdd - padicIntHom p B (η t).toAdd ∈ maximalIdeal B ^ e := by
  have hc : Continuous fun g => (η g).toAdd := continuous_toAdd.comp η.continuous
  have hb : Metric.ball (η t).toAdd ((p : ℝ) ^ (-(e : ℤ))) ∈ nhds (η t).toAdd :=
    Metric.ball_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
  filter_upwards [hc.continuousAt.preimage_mem_nhds hb] with t' ht'
  have h1 : ‖(η t').toAdd - (η t).toAdd‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := (mem_ball_iff_norm.1 ht').le
  rw [PadicInt.norm_le_pow_iff_mem_span_pow] at h1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h1
  rw [← map_sub, ← hu, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p B) e)

theorem eventually_coordinate_sub_mem_pow {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B)) {G : Type} [TopologicalSpace G]
    (Ψ : G → AdjoinRoot Q)
    (hΨ : ∀ (j : Fin (AdjoinRoot.powerBasis' d.monic).dim) (e : ℕ) (t : G), ∀ᶠ t' in nhds t,
      (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t') j - (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t) j ∈ maximalIdeal B ^ e)
    (j e : ℕ) (t : G) : ∀ᶠ t' in nhds t, powerBasisCoordinate d (Ψ t') j - powerBasisCoordinate d (Ψ t) j ∈ maximalIdeal B ^ e := by
  by_cases hj : j < (AdjoinRoot.powerBasis' d.monic).dim
  · simpa only [powerBasisCoordinate, dif_pos hj] using hΨ ⟨j, hj⟩ e t
  · exact Filter.Eventually.of_forall fun t' => by
      rw [powerBasisCoordinate, powerBasisCoordinate, dif_neg hj, dif_neg hj, sub_self]; exact Submodule.zero_mem _

theorem mul_cont {G : Type} [TopologicalSpace G] (f g : G → B)
    (hf : ∀ (e : ℕ) (t : G), ∀ᶠ t' in nhds t, f t' - f t ∈ maximalIdeal B ^ e)
    (hg : ∀ (e : ℕ) (t : G), ∀ᶠ t' in nhds t, g t' - g t ∈ maximalIdeal B ^ e) (e : ℕ) (t : G) :
    ∀ᶠ t' in nhds t, f t' * g t' - f t * g t ∈ maximalIdeal B ^ e := by
  filter_upwards [hf e t, hg e t] with t' h1 h2
  have : f t' * g t' - f t * g t = f t' * (g t' - g t) + (f t' - f t) * g t := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_right _ _ h1)

theorem isCont_of_cont {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt] {G : Type} [TopologicalSpace G]
    (h : G → B) (hh : ∀ (e : ℕ) (t : G), ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal B ^ e) : IsCont E.Λ (y.f ∘ h) := by
  obtain ⟨M, hM, hmem, hc⟩ := IntegralPushforward.good y
  refine ⟨M, hM, fun t => hmem _, fun n t => ?_⟩
  obtain ⟨N, hN⟩ := hc n
  filter_upwards [hh N t] with t' ht'
  have := hN _ ht'
  rw [map_sub] at this
  exact Submodule.smul_mono (Ideal.pow_right_mono (minorCont_max_le_jac E.Λ) n) le_rfl this

theorem minor_der (τ : Line k S) (χ : τ.T.LevelClassGroup →* Oˣ) {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B))
    (Ψ : τ.T'.LevelClassGroup →* AdjoinRoot Q)
    (hΨ : ∀ (j : Fin (AdjoinRoot.powerBasis' d.monic).dim) (e : ℕ) (t : τ.T'.LevelClassGroup), ∀ᶠ t' in nhds t,
      (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t') j - (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t) j ∈ maximalIdeal B ^ e)
    (hχ : ∀ g, τ.lam (τ.T'.toCl g) = 1 → Ψ (τ.T'.toCl g) = algebraMap O _ (χ (τ.T.toCl g)))
    (hf : Ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = 1 + AdjoinRoot.root Q) :
    ∃ J : MC.𝔸 B τ.T'.LevelClassGroup → (τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) → ℕ → MC.𝕆 B,
      ∀ {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt] (α : E.Λ) (ρ : MC.𝕆 B →+* R ⊗[E.κ] E.W),
        (∀ x, HasCoeff (ρ x) fun k => y.f (MC.𝕆.coeff k x)) → α - 1 ∈ maximalIdeal E.Λ →
        let a := τ.twist χ (Q.map y.f.toRingHom) α (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹))
        (Q.map y.f.toRingHom).IsRoot (a - 1) → R.r a = algebraMap _ _ α →
        (∀ ψ : τ.T'.LevelClassGroup →* R, IsCont E.Λ ψ →
          (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) →
          ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = a → τ.twist χ (Q.map y.f.toRingHom) α = ψ) →
        ∀ (θ : MC.𝔸 B τ.T'.LevelClassGroup) (η : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]),
          τ.der χ (y.f ∘ meas θ) (Q.map y.f.toRingHom) α η =
            ∑ j ∈ Finset.range Q.natDegree, (a - 1) ^ j • ρ (J θ η j) := by
  classical
  let h : (τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) → ℕ → τ.T'.LevelClassGroup → B := fun η j g =>
    padicIntHom p B (η g).toAdd * powerBasisCoordinate d (Ψ g) j
  have hh : ∀ η j (e : ℕ) (t : τ.T'.LevelClassGroup), ∀ᶠ t' in nhds t, h η j t' - h η j t ∈ maximalIdeal B ^ e :=
    fun η j => mul_cont _ _ (eventually_padicIntHom_sub_mem_pow η) (eventually_coordinate_sub_mem_pow d Ψ hΨ j)
  let J : MC.𝔸 B τ.T'.LevelClassGroup → (τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) → ℕ → MC.𝕆 B := fun θ η j =>
    Classical.choose (minor_integ (p := p) (O := O) θ (h η j) (hh η j))
  refine ⟨J, ?_⟩
  intro E R y _ α ρ hρ _ a hroot _ huniq θ η
  have hroot' : Q.eval₂ (y.f : B →+* R) (a - 1) = 0 := by rw [← Polynomial.eval_map]; exact hroot
  let L : AdjoinRoot Q →+* R := AdjoinRoot.lift (y.f : B →+* R) (a - 1) hroot'
  have hL : ∀ b, L (algebraMap B _ b) = y.f b := fun b => by
    rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.lift_of hroot'
  have hLr : L (AdjoinRoot.root Q) = a - 1 := AdjoinRoot.lift_root hroot'
  let ψ : τ.T'.LevelClassGroup →* R := L.toMonoidHom.comp Ψ
  have htw : τ.twist χ (Q.map y.f.toRingHom) α = ψ := by
    refine huniq ψ (minor_cont y d Ψ hΨ L hL) (fun g hg => ?_) ?_
    · show L (Ψ (τ.T'.toCl g)) = _
      rw [hχ g hg, IsScalarTower.algebraMap_apply O B (AdjoinRoot Q), hL, AlgHom.commutes]
    · show L (Ψ _) = a
      rw [hf, map_add, map_one, hLr, add_sub_cancel]
  have hm : IsMeas (y.f ∘ meas θ) := (IntegralPushforward.good y).isMeas θ
  have hF : (fun g => padicIntHom p O (η g).toAdd • τ.twist χ (Q.map y.f.toRingHom) α g) =
      ∑ j ∈ Finset.range Q.natDegree, (a - 1) ^ j • (y.f ∘ h η j) := by
    funext g
    rw [htw, Finset.sum_apply]
    show padicIntHom p O (η g).toAdd • L (Ψ g) = _
    rw [L_expand' y d L hL, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, h, hLr, map_mul]
    rw [Algebra.smul_def, ← AlgHom.commutes y.f, ← map_padicIntHom₂ (algebraMap O B)]
    ring
  have hw : ∀ j ∈ Finset.range Q.natDegree,
      IsConvergentIntegral (y.f ∘ meas θ) ((a - 1) ^ j • (y.f ∘ h η j)) ((a - 1) ^ j • ρ (J θ η j)) := by
    intro j _
    obtain ⟨v, hv⟩ := exists_isConvergentIntegral (p := p) hm (isCont_of_cont y (h η j) (hh η j))
    have e : v = ρ (J θ η j) := by
      have h1 := Classical.choose_spec (minor_integ (p := p) (O := O) θ (h η j) (hh η j)) y
      rw [hv.integ_eq] at h1
      exact hasCoeff_unique h1 (hρ _)
    rw [← e]
    exact hv.smul_F _
  show integ _ _ = _
  rw [hF, (IsConvergentIntegral.sum_F _ hw).integ_eq]


end ArtinAllFieldsProofs.KuranishiAtP
