import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.PairingInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIdentityPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Good (v : Pl k) (g : G k (m + 1)) (F : G k (m + 1) → ℂ) : Prop := IsContinuousBoundedAlong g F ∧ IsInvariantRationalUnipotentFromRow (m + 1) F ∧ IsSmallerCompactInvariant v F

theorem good_sum (hcm : St_cmp) (hln : AllIdeleLogNormProperties) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) {v : Pl k} (hv : v ∈ S) {F : G k (m + 1) → ℂ} (hF : Good v g F)
    (s : Finset (GL (Fin m) (v.adicCompletion k))) (c : GL (Fin m) (v.adicCompletion k) → ℂ) :
    IsContinuousBoundedAlong g (fun y => ∑ x ∈ s, c x * F (y * uh (finitePlaceEmbedding v x))) ∧ IsInvariantRationalUnipotentFromRow (m + 1) (fun y => ∑ x ∈ s, c x * F (y * uh (finitePlaceEmbedding v x))) :=
  ⟨PB_linear_combination s c (fun x y => F (y * uh (finitePlaceEmbedding v x))) fun x _ => PB_translate_uh_jFin hcm hln hg hv x hF.1, fun γ y hγ => by simp only [mul_assoc, hF.2.1 γ _ hγ]⟩

theorem hk_eq (hcm : St_cmp) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) {v : Pl k} (hv : v ∈ S) (F : G k (m + 1) → ℂ) (t : GL (Fin m) (v.adicCompletion k)) (h : G k m) :
    hecke v t (fun h' : G k m => F (uh h * g * uh h')) 1 = hecke v t (fun h : G k m => F (uh h * g)) h := by
  unfold hecke
  refine finsum_congr fun x => finsum_congr fun _ => ?_
  rw [one_mul]
  show F (uh h * g * uh (finitePlaceEmbedding v x.out)) = F (uh (h * finitePlaceEmbedding v x.out) * g)
  rw [map_mul, mul_assoc, mul_assoc, commute_adelicBlockEmbed_localEmbed hcm hg hv]

variable [AdeleTopologyProperties k]

theorem step (hk : AdelicBasicFacts) (hepR : HeckeSumsFiniteRepresentatives) (hpE : HeckeSumPairingEigenvalue) (h0 : 0 < m) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) {v : Pl k} (hv : v ∈ S) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    {φ : G k m → ℂ} (hφ : IsCuspForm φ) (β : Multiset ℂ) (hs : Sat v φ β) (hβ : (0 : ℂ) ∉ β) {F : G k (m + 1) → ℂ} (hF : Good v g F) (i : ℕ) (hi : i ≤ m) (a b : ℝ) :
    (IntegrableOn (fun h => ep v ϖ i F (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m) ∧
      bd (fun h => ep v ϖ i F (uh h * g) * φ h) a b = ((√(q v) : ℂ)⁻¹) ^ i * β.esymm i * bd (fun h => F (uh h * g) * φ h) (a + i * Real.log (q v)) (b + i * Real.log (q v))) ∧
    (IntegrableOn (fun h => ep' v ϖ i F (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m) ∧
      bd (fun h => ep' v ϖ i F (uh h * g) * φ h) a b = (√(q v) : ℂ) ^ i * (β.map (·⁻¹)).esymm i * bd (fun h => F (uh h * g) * φ h) (a + i * -Real.log (q v)) (b + i * -Real.log (q v))) := by
  obtain ⟨s, s', -, -, H⟩ := hepR k m v ϖ i hϖ hi
  have hq : (√(q v) : ℂ) ≠ 0 := by
    have : 0 < q v := lt_of_lt_of_le (by norm_num) ((hk.q1 k).1 v)
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have P := hpE k m v ϖ i (fun h => F (uh h * g)) φ β h0 hϖ hi (hF.1.1.comp (continuous_adelicBlockEmbed.mul continuous_const)) hφ.cont
    (fun γ h _ => by
      simp only
      rw [map_mul, adelicBlockEmbed_rational, mul_assoc]
      exact hF.2.1 _ _ ((hk.mat k (m + 1)).z0 _).2.2.2.2.1)
    (fun γ h _ => hφ.inv γ h)
    (fun a b => by obtain ⟨C, hC⟩ := hF.1.2 b; exact ⟨C, fun h hh => hC h hh.2⟩) hφ.bdd
    (fun x hx h => by
      show F (uh (h * finitePlaceEmbedding v x) * g) = F (uh h * g)
      rw [map_mul, mul_assoc, ← commute_adelicBlockEmbed_localEmbed hk.cmp hg hv, ← mul_assoc]
      exact hF.2.2 x hx _) hs hβ a b
  have e1 : ep v ϖ i F = fun y => ∑ x ∈ s, ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * F (y * uh (finitePlaceEmbedding v x)) :=
    funext fun y => by unfold ep; rw [((H F hF.2.2).2.2 y).1, Finset.mul_sum]
  have e2 : ep' v ϖ i F = fun y => ∑ x ∈ s', ((√(q v) ^ i / √(q v) ^ (i * (m - i)) : ℝ) : ℂ) * F (y * uh (finitePlaceEmbedding v x)) :=
    funext fun y => by unfold ep'; rw [((H F hF.2.2).2.2 y).2, Finset.mul_sum]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact integrableOn_band_of_PB hk.band hk.ln h0 (by rw [e1]; exact (good_sum hk.cmp hk.ln hg hv hF s _).1) hφ.cont hφ.bdd a b
  · have : (fun h => ep v ϖ i F (uh h * g) * φ h) = fun h => ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * (hecke v (blockScalarDiagonal i ϖ)⁻¹ (fun h : G k m => F (uh h * g)) h * φ h) := by
      funext h; unfold ep; rw [hk_eq hk.cmp hg hv, mul_assoc]
    rw [this]
    unfold bd at P ⊢
    rw [integral_const_mul, P.1]
    push_cast
    rw [pow_add, inv_pow]
    field_simp
  · exact integrableOn_band_of_PB hk.band hk.ln h0 (by rw [e2]; exact (good_sum hk.cmp hk.ln hg hv hF s' _).1) hφ.cont hφ.bdd a b
  · have : (fun h => ep' v ϖ i F (uh h * g) * φ h) = fun h => ((√(q v) ^ i / √(q v) ^ (i * (m - i)) : ℝ) : ℂ) * (hecke v (blockScalarDiagonal i ϖ) (fun h : G k m => F (uh h * g)) h * φ h) := by
      funext h; unfold ep'; rw [hk_eq hk.cmp hg hv, mul_assoc]
    have ea : a + i * -Real.log (q v) = a - i * Real.log (q v) := by ring
    have eb : b + i * -Real.log (q v) = b - i * Real.log (q v) := by ring
    rw [this, ea, eb]
    unfold bd at P ⊢
    rw [integral_const_mul, P.2]
    push_cast
    field_simp

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → HeckeSumsFiniteRepresentatives → St_hpR → HeckeSumPairingEigenvalue → HeckeTranslatePureFormPairing := by
  intro hk _ hepR hhpR hpE k _ _ _ _ m X h0 φ hφ β hB hD _ hs hβ g hg j a b
  obtain ⟨r, hr⟩ := hB.mg
  have PΦ : Good X.v g X.Φ := by
    refine ⟨⟨hr.1, fun b => ?_⟩, hB.inv, hB.kH⟩
    obtain ⟨C, r', h⟩ := hD g hg.2 0 b
    refine ⟨C * nm (1 : GL (Fin (m + 1)) (EE k)) ^ r', fun y hy => ?_⟩
    have := h 1 y hy
    simpa using this
  obtain ⟨C, H⟩ := hhpR k m X.v X.ϖ hB.unif
  have G1 : ∀ j, Good X.v g (hp (ep X.v X.ϖ) m j X.Φ) ∧ Good X.v g (hp (ep' X.v X.ϖ) m j X.Φ) := by
    intro j
    obtain ⟨μ, μ', -, -, -, -, K⟩ := H j
    obtain ⟨k1, k2, k3⟩ := K X.Φ hB.kH
    have e1 : hp (ep X.v X.ϖ) m j X.Φ = fun y => ∑ x ∈ μ.support, μ x * X.Φ (y * uh (finitePlaceEmbedding X.v x)) := funext fun y => (k3 y).1
    have e2 : hp (ep' X.v X.ϖ) m j X.Φ = fun y => ∑ x ∈ μ'.support, μ' x * X.Φ (y * uh (finitePlaceEmbedding X.v x)) := funext fun y => (k3 y).2
    have g1 := good_sum hk.cmp hk.ln hg.2 hB.mem PΦ μ.support μ
    have g2 := good_sum hk.cmp hk.ln hg.2 hB.mem PΦ μ'.support μ'
    rw [← e1] at g1
    rw [← e2] at g2
    exact ⟨⟨g1.1, g1.2, k1⟩, ⟨g2.1, g2.2, k2⟩⟩
  have St := fun (F : G k (m + 1) → ℂ) (hF : Good X.v g F) i (hi : i ≤ m) a b => step hk hepR hpE h0 hg.2 hB.mem X.ϖ hB.unif hφ β hs hβ hF i hi a b
  refine ⟨?_, ?_⟩
  · have := ind (ep X.v X.ϖ) X.Φ g φ (√(q X.v) : ℂ)⁻¹ (fun i => β.esymm i) (Real.log (q X.v)) (fun i j a b hi => (St _ (G1 j).1 i hi a b).1.1)
      (fun i j a b hi => (St _ (G1 j).1 i hi a b).1.2) j a b
    rw [this, inv_pow]
  · have := ind (ep' X.v X.ϖ) X.Φ g φ (√(q X.v) : ℂ) (fun i => (β.map (·⁻¹)).esymm i) (-Real.log (q X.v)) (fun i j a b hi => (St _ (G1 j).2 i hi a b).2.1)
      (fun i j a b hi => (St _ (G1 j).2 i hi a b).2.2) j a b
    have ea : a + j * -Real.log (q X.v) = a - j * Real.log (q X.v) := by ring
    have eb : b + j * -Real.log (q X.v) = b - j * Real.log (q X.v) := by ring
    rw [this, ea, eb]

end GeneralLinearForms.Proofs₂.BandIdentityPairing
