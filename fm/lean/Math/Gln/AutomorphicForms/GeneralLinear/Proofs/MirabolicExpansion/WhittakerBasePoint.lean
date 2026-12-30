import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointLocalStep
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

theorem reduce {k : Type} [Field k] [NumberField k] (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (hm : MatApi (Ad k) n)
    (t : Fin n → (Ad k)ˣ) (W : G k n → ℂ) (heq : ∀ y g, IsUnipotentTrivialColumns₂ 1 y → ∃ z : ℂ, z ≠ 0 ∧ W (y * g) = z * W g) (S : Set (Pl k))
    (hloc : ∀ v ∉ S, ∃ ϖ : (v.adicCompletion k)ˣ, ∃ s : (Fin n → ℤ) → ℂ, (∀ g, gv v g ∈ KO v n → ∀ l,
      W (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * W (dg t * g)) ∧
      ∀ g : GL (Fin n) (v.adicCompletion k), ∃ l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (fun j => ϖ ^ l j) * x) :
    ∀ T : Finset (Pl k), ∀ h : G k n, (∀ v ∉ S, v ∉ T → gv v h ∈ KO v n) → W (dg t * h) ≠ 0 →
      ∃ h', (∀ v ∉ S, gv v h' ∈ KO v n) ∧ W (dg t * h') ≠ 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun h hK hW => ⟨h, fun v hv => hK v hv (Finset.notMem_empty v), hW⟩
  | @insert v T hvT ih =>
    intro h hK hW
    by_cases hvS : v ∈ S
    · refine ih h (fun w hw hwT => hK w hw ?_) hW
      rw [Finset.mem_insert]
      rintro (h1 | h1)
      · exact hw (h1 ▸ hvS)
      · exact hwT h1
    · obtain ⟨ϖ, s, hs, hiw⟩ := hloc v hvS
      obtain ⟨h', hv', hw', hW'⟩ := local_step hb hc hm t W heq v ϖ s hs hiw h hW
      refine ih h' (fun w hw hwT => ?_) hW'
      by_cases hwv : w = v
      · rw [hwv]; exact hv'
      · rw [hw' w hwv]
        refine hK w hw ?_
        rw [Finset.mem_insert]
        rintro (h1 | h1)
        · exact hwv h1
        · exact hwT h1

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → St_co1 → St_co2 →
    CoefficientFourierRelation → CoefficientSatakeParameters → St_fac → St_base := by
  intro _ hpl hiwa hbas hcmp hpsi hmat hco1 hco2 hco4 hco5 hfac k _ _ _ n c D S hc hD
  refine ⟨part1 (hbas k) n c D S hc, ?_⟩
  intro η a t φ hIn ha hφ hB
  have hinv : IsInvariantRationalUnipotentFromRow n (φ : G k n → ℂ) := hIn.1.1
  have psi_ne : ∀ x : Ad k, psi x ≠ 0 := fun x h0 => by
    have := (hpsi k).2.1 x
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨g0, hg0⟩ : ∃ g0, co c 0 (φ : G k n → ℂ) g0 ≠ 0 := by
    by_contra h
    exact (hco4 k n c φ hc hIn.1).2 hφ (funext fun g => by_contra fun hg => h ⟨g, hg⟩)
  have hWc : Continuous (co c 0 (φ : G k n → ℂ)) := by
    obtain ⟨L, -, hL⟩ := (hco1 k n c).clm 0
    rw [← hL φ]; exact (L φ).continuous
  have heq : ∀ y g, IsUnipotentTrivialColumns₂ 1 y → ∃ z : ℂ, z ≠ 0 ∧ co c 0 (φ : G k n → ℂ) (y * g) = z * co c 0 (φ : G k n → ℂ) g := by
    intro y g hy
    refine ⟨_, ?_, (hco2 k n c φ hinv 0).2.1 y g hy⟩
    exact psi_ne _
  have hsat : ∀ v ∉ S, ∀ κ ∈ KO v n, ∀ g, co c 0 (φ : G k n → ℂ) (g * finitePlaceEmbedding v κ) = co c 0 (φ : G k n → ℂ) g :=
    fun v hv κ hκ g => (hco5 k n c φ 0 v (a v) (hIn.2.2 v hv)).2.1 κ hκ g
  have hloc : ∀ v ∉ S, ∃ ϖ : (v.adicCompletion k)ˣ, ∃ s : (Fin n → ℤ) → ℂ, (∀ g, gv v g ∈ KO v n → ∀ l,
      co c 0 (φ : G k n → ℂ) (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
        s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 (φ : G k n → ℂ) (dg t * g)) ∧
      ∀ g : GL (Fin n) (v.adicCompletion k), ∃ l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧
        g = y * dg (fun j => ϖ ^ l j) * x := by
    intro v hv
    obtain ⟨ϖ, hϖ⟩ := (hpl k n v).1
    obtain ⟨s, hs⟩ := hfac k n c D v ϖ (a v) hD hϖ (ha v hv)
    exact ⟨ϖ, s, fun g hg l => (hs φ S t g hinv (hIn.2.2 v hv) hv hB hg).2 l, fun g => (hiwa k v n ϖ hϖ g).exists⟩
  have hfin := Filter.eventually_cofinite.1 ((hcmp k n).ae ((dg t)⁻¹ * g0))
  obtain ⟨h, hK, hW⟩ := reduce (hbas k) (hcmp k n) (hmat (Ad k) n) t _ heq S hloc hfin.toFinset ((dg t)⁻¹ * g0)
    (fun v _ hvT => by_contra fun h => hvT ((Set.Finite.mem_toFinset _).2 h)) (by rwa [mul_inv_cancel_left])
  obtain ⟨g, hg, he⟩ := final (hbas k) (hcmp k n) S _ hWc hsat (dg t) h hK
  exact ⟨g, hg, by rw [he]; exact hW⟩

end GeneralLinearForms.Proofs₂.WhittakerBasePoint
