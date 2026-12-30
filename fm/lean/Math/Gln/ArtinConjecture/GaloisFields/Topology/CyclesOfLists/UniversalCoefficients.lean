import Gln.ArtinConjecture.GaloisFields.Topology.CyclesOfLists.DualCycle
import Gln.ArtinConjecture.GaloisFields.Topology.CyclesOfLists.CochainPairing
set_option autoImplicit false
open NumberField Matrix Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListUniversalCoefficients
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.PoincareDualCycles ArtinSoluble ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable {E : Type} [Fintype E] [DecidableEq E] {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d))

theorem factor {P Q : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] (π : P →ₗ[ℂ] Q)
    (f : P →ₗ[ℂ] ℂ) (hker : LinearMap.ker π ≤ LinearMap.ker f) : ∃ g : Q →ₗ[ℂ] ℂ, ∀ x, g (π x) = f x := by
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective ((LinearMap.ker π).liftQ π (le_of_eq rfl))
    (Submodule.ker_liftQ_eq_bot' (LinearMap.ker π) π rfl)
  refine ⟨((LinearMap.ker π).liftQ f hker).comp h, fun x => ?_⟩
  have h1 : h (π x) = (LinearMap.ker π).mkQ x := by
    have := LinearMap.congr_fun hh ((LinearMap.ker π).mkQ x)
    simpa using this
  simp only [LinearMap.comp_apply, h1, Submodule.mkQ_apply, Submodule.liftQ_apply]

def invariantCochainAnnihilator (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) : Submodule ℂ (VCh X) :=
  ⨅ β : {β : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) // ArtinSoluble.L.Op.IsComplexCochain V X.U β}, LinearMap.ker (prL X eq β.1)

theorem mem_invariantCochainAnnihilator (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (m : VCh X) :
    m ∈ invariantCochainAnnihilator X eq V ↔ ∀ β, ArtinSoluble.L.Op.IsComplexCochain V X.U β → pr X eq β m = 0 := by
  simp only [invariantCochainAnnihilator, Submodule.mem_iInf, LinearMap.mem_ker, cochainPairingLinear_apply, Subtype.forall]

theorem boundaryLinearMap_apply₂ (w : VCh X) : bdL X w = bdV X w := rfl

def piMap (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) : (VCh X × invariantCochainAnnihilator X eq V) →ₗ[ℂ] VCh X :=
  LinearMap.coprod (bdL X) (invariantCochainAnnihilator X eq V).subtype

theorem piMap_apply (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (x : VCh X × invariantCochainAnnihilator X eq V) :
    piMap X eq V x = bdV X x.1 + (x.2 : VCh X) := rfl

theorem dual_cob (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (t : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d))
    (hz : ∀ w, (∀ β, ArtinSoluble.L.Op.IsComplexCochain V X.U β → pr X eq (cob β) w = 0) → pr X eq t w = 0) :
    ∃ β, ArtinSoluble.L.Op.IsComplexCochain V X.U β ∧ cob β = t := by
  have hker : LinearMap.ker (piMap X eq V) ≤ LinearMap.ker ((prL X eq t).comp (LinearMap.fst ℂ (VCh X) (invariantCochainAnnihilator X eq V))) := by
    rintro ⟨w, m⟩ hx
    rw [LinearMap.mem_ker, piMap_apply] at hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply, cochainPairingLinear_apply]
    apply hz
    intro β hβ
    rw [pairing_coboundary_eq_pairing_boundary]
    have hb : bdV X w = -(m : VCh X) := eq_neg_of_add_eq_zero_left hx
    rw [hb, ← cochainPairingLinear_apply, map_neg, cochainPairingLinear_apply, (mem_invariantCochainAnnihilator X eq V m).1 m.2 β hβ, neg_zero]
  obtain ⟨g, hg⟩ := factor (P := VCh X × invariantCochainAnnihilator X eq V) (Q := VCh X) (piMap X eq V)
    ((prL X eq t).comp (LinearMap.fst ℂ (VCh X) (invariantCochainAnnihilator X eq V))) hker
  refine ⟨ofFun X eq g, inv_of_ann X eq V _ (fun w hw => ?_), cochainPairing_ext X eq _ _ (fun w => ?_)⟩
  · rw [pairing_ofFun_apply]
    have h1 := hg (0, ⟨w, (mem_invariantCochainAnnihilator X eq V w).2 hw⟩)
    rw [piMap_apply, LinearMap.comp_apply, LinearMap.fst_apply, cochainPairingLinear_apply] at h1
    have h2 : bdV X 0 = 0 := by rw [← boundaryLinearMap_apply₂]; exact map_zero _
    have h3 : pr X eq t 0 = 0 := by rw [← cochainPairingLinear_apply]; exact map_zero _
    simp only [h2, zero_add, h3] at h1
    exact h1
  · rw [pairing_coboundary_eq_pairing_boundary, pairing_ofFun_apply]
    have h1 := hg (w, 0)
    rw [piMap_apply, LinearMap.comp_apply, LinearMap.fst_apply, cochainPairingLinear_apply] at h1
    simp only [ZeroMemClass.coe_zero, add_zero] at h1
    exact h1

theorem pairing_zero_cochain (w : VCh X) : pr X eq (0 : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) w = 0 := by
  unfold pr; simp

theorem pairing_smul_cochain (c : ℂ) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) : pr X eq (c • θ) w = c * pr X eq θ w := by
  unfold pr
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro x _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pairing_finset_sum_cochain {ι : Type*} (S : Finset ι) (θ : ι → ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) :
    pr X eq (∑ i ∈ S, θ i) w = ∑ i ∈ S, pr X eq (θ i) w := by
  induction S using Finset.induction_on with
  | empty => simp [pairing_zero_cochain]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cochainPairing_add_left, ih]

theorem listRep_of (hF : FinDimH) : ListRep := by
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM hS ξ hξ
  obtain ⟨m, b, hb⟩ := hF K N X E e Φ 𝒱 k eq hM hS
  let V := ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k
  let Cy : Submodule ℂ (VCh X) := ⨅ β : {β : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) // ArtinSoluble.L.Op.IsComplexCochain V X.U β},
    LinearMap.ker (prL X eq (cob β.1))
  have hCy : ∀ w, w ∈ Cy ↔ IsListCycle X e 𝒱 k eq w := by
    intro w
    simp only [Cy, Submodule.mem_iInf, LinearMap.mem_ker, cochainPairingLinear_apply, Subtype.forall, IsListCycle, V]
  let Ψ : VCh X →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun i => prL X eq (b i)
  let c : Fin m → ℂ := fun i => ξ (b i)
  have hc : c ∈ Cy.map Ψ := by
    by_contra hn
    obtain ⟨l, hl, hlS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let t : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) := ∑ i, (l fun j => if i = j then 1 else 0) • b i
    have htz : ∀ w, (∀ β, ArtinSoluble.L.Op.IsComplexCochain V X.U β → pr X eq (cob β) w = 0) → pr X eq t w = 0 := by
      intro w hw
      have hw' : w ∈ Cy := (hCy w).2 hw
      have h1 : l (Ψ w) = 0 := by
        have : l (Ψ w) ∈ (Cy.map Ψ).map l := Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw')
        rw [hlS] at this
        exact (Submodule.mem_bot ℂ).1 this
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      simp only [t, pairing_finset_sum_cochain, pairing_smul_cochain]
      refine Eq.trans ?_ h1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Ψ, LinearMap.pi_apply, cochainPairingLinear_apply, smul_eq_mul, mul_comm]
    obtain ⟨β, hβ, hβt⟩ := dual_cob X eq V t htz
    have h2 : ξ t = 0 := by rw [← hβt]; exact hξ β hβ
    apply hl
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [t, map_sum, map_smul, smul_eq_mul] at h2
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, smul_eq_mul]
    ring
  obtain ⟨w, hw, hΨ⟩ := hc
  refine ⟨w, (hCy w).1 hw, fun θ hθ hcθ hd => ?_⟩
  obtain ⟨a, β, hβ, rfl⟩ := hb θ hθ hcθ hd
  have hpr : ∀ i, pr X eq (b i) w = ξ (b i) := fun i => congrFun hΨ i
  rw [map_add, hξ β hβ, add_zero, cochainPairing_add_left, (hCy w).1 hw β hβ, add_zero, pairing_finset_sum_cochain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairing_smul_cochain, map_smul, smul_eq_mul, hpr]

end ArtinGaloisProofs.ListUniversalCoefficients

theorem ArtinGalois.PoincareDualCycles.poincareDualOfCycleDuality_holds : ArtinGalois.PoincareDualCycles.PoincareDualOfCycleDuality := by
  unfold ArtinGalois.PoincareDualCycles.PoincareDualOfCycleDuality ArtinGalois.FundamentalChainEigenclass.CyclesRepresentFunctionals
  intro hF h3 K _ _ N X E _ _ e Φ 𝒱 k eq L hM hS hL D hD ξ hξ
  obtain ⟨w, hw, hξw⟩ := ArtinGaloisProofs.ListUniversalCoefficients.listRep_of hF K N X E e Φ 𝒱 k eq hM hS ξ hξ
  obtain ⟨z', hz', hz'w⟩ := ArtinGaloisProofs.ListUniversalCoefficients.labelCycleComparison_holds K N X E e Φ 𝒱 k eq L hM hS hL w hw
  obtain ⟨η', hη', hpd⟩ := h3 K N X hS D hD z' hz'
  refine ⟨η', z', hη', hpd, fun θ hθ hc hd => ?_⟩
  rw [hξw θ hθ hc hd, ← hz'w θ hθ hc hd]
  rfl
