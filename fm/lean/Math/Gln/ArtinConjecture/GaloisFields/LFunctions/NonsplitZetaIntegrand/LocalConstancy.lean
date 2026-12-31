import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaIntegrand.LeftInverse
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FaLocallyConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

theorem int_lc {X P : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] {mP : MeasurableSpace P}
    (μ : Measure P) (φ : X → P → ℂ) (ψ : P → ℂ)
    (hl : ∀ x p, ∀ᶠ z in 𝓝 (x, p), φ z.1 z.2 = φ x p)
    (K : Set (X × P)) (hK : IsCompact K) (hs : ∀ x p, φ x p ≠ 0 → (x, p) ∈ K) (c : ℂ) :
    IsLocallyConstant (fun x => c * ∫ p, φ x p * ψ p ∂μ) ∧
      HasCompactSupport (fun x => c * ∫ p, φ x p * ψ p ∂μ) := by
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
    have h := (hK.image continuous_snd).eventually_forall_of_forall_eventually (x₀ := x₀)
      (P := fun x p => φ x p = φ x₀ p) fun p _ => by
        have h2 : Tendsto (fun z : X × P => (x₀, z.2)) (𝓝 (x₀, p)) (𝓝 (x₀, p)) :=
          (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
        filter_upwards [hl x₀ p, h2.eventually (hl x₀ p)] with z a b
        exact a.trans b.symm
    filter_upwards [h] with x hx
    show c * _ = c * _
    congr 2
    funext p
    by_cases hp : p ∈ Prod.snd '' K
    · rw [hx p hp]
    · have e : ∀ x', φ x' p = 0 := fun x' => by
        by_contra hne
        exact hp ⟨_, hs x' p hne, rfl⟩
      rw [e, e]
  · refine HasCompactSupport.intro (hK.image continuous_fst) fun x hx => ?_
    have e : ∀ p, φ x p = 0 := fun p => by
      by_contra hne
      exact hx ⟨_, hs x p hne, rfl⟩
    simp [e]

theorem isLocallyConstant_hasCompactSupport_Fa {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) {n r : ℕ} (hr : r < n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (a : Q.x.G r) :
    IsLocallyConstant (Q.InertPartialOrbitalIntegral n r Φ a.val) ∧ HasCompactSupport (Q.InertPartialOrbitalIntegral n r Φ a.val) := by
  obtain ⟨-, ⟨V, hV, hinv⟩, hcs, -⟩ := hΦ
  let J : (Fin r → Q.y.K) → (Fin (n - r - 1) × Fin r → Q.y.K) → Fin (n - r) → Fin r → Q.y.K :=
    fun x q i => if h : i.val < n - r - 1 then (fun c => q (⟨i.val, h⟩, c)) else x
  let A := Q.ul n a.val
  have hA : IsUnit A.det := by
    show IsUnit (Q.ul n a.val).det
    rw [det_ul₂ Q hr.le]; exact (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
  let M : (Fin r → Q.y.K) × ((Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K)) →
      Matrix (Fin n) (Fin n) Q.x.K := fun z => (1 - dX Q n r (J z.1 z.2.1)) * (Q.lrU n r z.2.2 * A)
  have hM : Continuous M := by
    refine (continuous_const.sub ((continuous_dX₂ Q).comp ?_)).matrix_mul
      (((continuous_lrU Q).comp (continuous_snd.comp continuous_snd)).matrix_mul continuous_const)
    refine continuous_pi fun i => ?_
    simp only [J]
    split_ifs
    · exact continuous_pi fun c => (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact continuous_fst
  have hMd : ∀ z, IsUnit (M z).det := fun z => by
    simp only [M, Matrix.det_mul]
    refine (isUnit_det_and_act_one_sub_dX Q _).1.mul (IsUnit.mul ?_ hA)
    rw [lrU_eq_pU_ext, ArtinGaloisProofs.InertUnramifiedVector.det_deltaUnitriangular]; exact isUnit_one
  have hpt : ∀ z, Q.act (Q.sX n r (J z.1 z.2.1)) (Q.lrU n r z.2.2 * A) = Q.act 1 (M z) := fun z => by
    rw [← (isUnit_det_and_act_one_sub_dX Q (J z.1 z.2.1)).2, ArtinGaloisProofs.TestFunctionAverage.act_mul]
  let R : Matrix (Fin n) (Fin n) Q.x.K →
      (Fin r → Q.y.K) × ((Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K)) := fun S =>
    (recoverLowerBlock Q n r S ⟨n - r - 1, by omega⟩,
      (fun ic => recoverLowerBlock Q n r S ⟨ic.1.val, by omega⟩ ic.2, recoverUnipotentCoords Q n r S))
  let K := R '' ((fun S => Q.act S A⁻¹) '' tsupport Φ)
  have hK : IsCompact K := by
    refine (hcs.isCompact.image ?_).image ?_
    · exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    · have c1 : ∀ i : Fin (n - r), Continuous fun S => recoverLowerBlock Q n r S i := fun i =>
        continuous_pi_iff.1 (continuous_recoverLowerBlock Q) i
      have c2 : Continuous fun S (ic : Fin (n - r - 1) × Fin r) => recoverLowerBlock Q n r S ⟨ic.1.val, by omega⟩ ic.2 :=
        continuous_pi fun ic => continuous_pi_iff.1 (c1 ⟨ic.1.val, by omega⟩) ic.2
      exact (c1 _).prodMk (c2.prodMk (continuous_recoverUnipotentCoords Q))
  let φ : (Fin r → Q.y.K) → (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K) → ℂ :=
    fun x p => Φ (Q.act (Q.sX n r (J x p.1)) (Q.lrU n r p.2 * A))
  suffices hsuff : (∀ x p, ∀ᶠ z in 𝓝 (x, p), φ z.1 z.2 = φ x p) ∧ ∀ x p, φ x p ≠ 0 → (x, p) ∈ K by
    unfold QL.InertPartialOrbitalIntegral
    exact int_lc _ φ _ hsuff.1 K hK hsuff.2 _
  refine ⟨fun x p => ?_, fun x p hne => ?_⟩
  · have h : ∀ᶠ z in 𝓝 (x, p), (M (x, p))⁻¹ * M z ∈ V :=
      (continuous_const.matrix_mul hM).continuousAt.preimage_mem_nhds (by
        show V ∈ 𝓝 ((M (x, p))⁻¹ * M (x, p))
        rwa [Matrix.nonsing_inv_mul _ (hMd _)])
    filter_upwards [h] with z hz
    show Φ (Q.act (Q.sX n r (J z.1 z.2.1)) (Q.lrU n r z.2.2 * A)) =
      Φ (Q.act (Q.sX n r (J x p.1)) (Q.lrU n r p.2 * A))
    rw [hpt z, hpt (x, p), ← hinv (Q.act 1 (M (x, p))) _ hz, ArtinGaloisProofs.TestFunctionAverage.act_mul,
      Matrix.mul_nonsing_inv_cancel_left _ _ (hMd _)]
  · have hm : Q.act (Q.sX n r (J x p.1)) (Q.lrU n r p.2 * A) ∈ tsupport Φ := subset_tsupport _ hne
    refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
    simp only [R]
    rw [ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hA, (rec_eq Q hr.le _ _).1,
      (rec_eq Q hr.le _ _).2]
    simp only [J, lt_irrefl, dif_neg, not_false_eq_true, Fin.is_lt, dif_pos]

end ArtinGaloisProofs.FaLocallyConstant

theorem ArtinGalois.EllipticWhittakerLocal.orbitalFamilyLocConstAllFields_holds : ArtinGalois.EllipticWhittakerLocal.OrbitalFamilyLocConstAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitalFamilyLocConstAllFields ArtinGalois.EllipticWhittakerLocal.OrbitalFamilyLocallyConstant
  intro F k _ _ _ _ _ G m r' h Q ω Φ hΦ a
  exact ArtinGaloisProofs.FaLocallyConstant.isLocallyConstant_hasCompactSupport_Fa Q (by omega) hΦ a
