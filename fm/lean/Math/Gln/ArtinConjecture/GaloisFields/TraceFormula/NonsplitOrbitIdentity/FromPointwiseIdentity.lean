import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.WeightedStep
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_a59
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.InertOrbitStepZero

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

section gen
variable {G : Glob F k} (Q : QL G) {n r : ℕ}

theorem integrable_integral_nRow_mul {P₁ : Type} [MeasurableSpace P₁] (μ₁ : Measure P₁) (u₁ S₁ : P₁ → Matrix (Fin n) (Fin n) Q.x.K)
    (w₁ : P₁ → ℂ) {j : ℕ} (hrj : r < j) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (g : Q.x.G r)
    (hint : ∀ Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ, Q.Test ω Ψ →
      Integrable (fun p => Ψ (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) * w₁ p) μ₁)
    (η : (Fin r → Q.x.K) → ℂ) (hlc : IsLocallyConstant η) (hcs : HasCompactSupport η) :
    Integrable (fun p => (∫ x, η x * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x))
      ∂Measure.pi fun _ => Q.Dx.dx) * w₁ p) μ₁ := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  have hW : {l : Fin r → Q.x.K | Q.nRow n r j l ∈ V} ∈ 𝓝 (0 : Fin r → Q.x.K) :=
    (nRow_cont Q).continuousAt.preimage_mem_nhds (by rw [nRow_zero]; exact hV)
  obtain ⟨L, hLW, Sf, w, hfs⟩ := fs (Measure.pi fun _ => Q.Dx.dx) η hlc hcs _ hW
  have hrow : ∀ s x, ∀ l ∈ L, Φ (Q.act s (Q.nRow n r j (x + l))) = Φ (Q.act s (Q.nRow n r j x)) :=
    fun s x l hl => by rw [← nRow_mul Q hrj, ← ArtinGaloisProofs.TestFunctionAverage.act_mul, hinv _ _ (hLW hl)]
  have hinvR : ∀ y : Fin r → Q.x.K, Q.nRow n r j y * Q.nRow n r j (-y) = 1 := fun y => by
    rw [nRow_mul Q hrj, add_neg_cancel, nRow_zero]
  have hinvL : ∀ y : Fin r → Q.x.K, Q.nRow n r j (-y) * Q.nRow n r j y = 1 := fun y => by
    rw [nRow_mul Q hrj, neg_add_cancel, nRow_zero]
  have e1 : ∀ p, (∫ x, η x * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx) =
      ∑ c ∈ Sf, w c * Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j c.out)) := fun p =>
    hfs (fun x => Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j x))) (hrow _)
  have h : Integrable (fun p => ∑ c ∈ Sf, w c *
      (Φ (Q.act (Q.act (S₁ p) (u₁ p * Q.ul n g.val)) (Q.nRow n r j c.out)) * w₁ p)) μ₁ :=
    integrable_finsetSum _ fun c _ => (hint _ (test_act Q hΦ (hinvR c.out) (hinvL c.out))).const_mul (w c)
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [e1, Finset.sum_mul, mul_assoc]
end gen

set_option synthInstance.maxHeartbeats 200000 in
theorem of_parts (hC : OrbitIdentityPointwisePos (F := F) (k := k)) (hI : OrbitUnionJointIntegrable (F := F) (k := k))
    (hH : CoreInt1St (F := F) (k := k)) : OrbitalFibreIntegralIdentity (F := F) (k := k) := by
  intro G m r' hmr Q a εf rr lam hL hlam hNx hNy j l hrj hjm hjl
  obtain ⟨c, j', hc⟩ := hC G m r' hmr Q a εf rr lam hL hlam hNx hNy j l hrj hjm hjl
  refine ⟨c, j', fun ω Φ hΦ η hlc hcs b hb => ?_⟩
  have := Q.Dx.haar
  have := Q.Dy.haar
  have i1 : SigmaFinite Q.Dy.dx := inferInstance
  have i2 : SigmaFinite Q.Dx.dx := inferInstance
  have h1 : SFinite (Q.muJ (m + 1) (r' + 1) (j - 1)) := by unfold QL.muJ; infer_instance
  have h2 : SFinite (Q.muJ (m + 1) (r' + 1) j) := by unfold QL.muJ; infer_instance
  let g : Q.x.G (r' + 1) := Matrix.GeneralLinearGroup.mkOfDetNeZero b hb.ne_zero
  have hg : g.val = b := rfl
  have hint : ∀ Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ, Q.Test ω Ψ →
      Integrable (fun q : (Fin (l + 1) → Q.y.K) × Q.SectionCoordinates (m + 1) (r' + 1) (j - 1) =>
        Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) q.1) (Q.uP (m + 1) (r' + 1) (j - 1) q.2 * Q.ul (m + 1) g.val)) *
          conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) q.2)))
        ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ (m + 1) (r' + 1) (j - 1))) :=
    fun Ψ hΨ => hI G m r' hmr Q ω Ψ hΨ j l hrj hjm hjl g
  have hli := integrable_integral_nRow_mul Q ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ (m + 1) (r' + 1) (j - 1)))
    (fun q => Q.uP (m + 1) (r' + 1) (j - 1) q.2) (fun q => Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) q.1)
    (fun q => conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) q.2))) hrj hΦ g hint η hlc hcs
  have key := step1 Q ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ (m + 1) (r' + 1) (j - 1)))
    (Q.muJ (m + 1) (r' + 1) j) (fun q => Q.uP (m + 1) (r' + 1) (j - 1) q.2) (Q.uP (m + 1) (r' + 1) j)
    (fun q => Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) q.1) (fun q => conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) q.2)))
    (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j)) hrj hjm hΦ g hint (hH G m r' hmr Q ω Φ hΦ j l hrj hjm hjl g)
    _ (fun x => hc ω Φ hΦ x g) η hlc hcs
  rw [integral_prod _ hli] at key
  rw [← hg]
  exact key

end ArtinGaloisProofs.a5y_a59
