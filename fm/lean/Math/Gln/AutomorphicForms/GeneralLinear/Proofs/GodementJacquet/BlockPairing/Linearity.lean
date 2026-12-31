import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.LinearCombinations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DescentByCuspPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

variable [AdeleTopologyProperties k] {i l : ℕ}

def PS (ht : St_ht) (i l : ℕ) (z : (Ad k)ˣ) (c : ℂ) : Submodule ℂ (G k (i + l) → ℂ) where
  carrier := {Θ | MGs Θ ∧ PP z c Θ}
  zero_mem' := ⟨moderateGrowth_zero, pairingCondition_zero⟩
  add_mem' := fun {a b} ha hb => by
    have h1 := moderateGrowth_smul_add ht 1 ha.1 hb.1
    have h2 := linearity_property 1 ha.2 hb.2
    rw [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  smul_mem' := fun c x hx => by
    have h1 := moderateGrowth_smul_add ht c hx.1 moderateGrowth_zero
    have h2 := linearity_property c hx.2 pairingCondition_zero
    rw [add_zero] at h1 h2
    exact ⟨h1, h2⟩

structure Gd (ω : (Ad k)ˣ →* ℂ) (e : G k i → ℂ) : Prop where
  cont : Continuous e
  inv : IsInvariantRationalUnipotentFromRow i e
  rd : IsRapidlyDecreasingOnBands e
  cen : ∀ t g, e (blockScalarDiagonal i t * g) = ω t * e g

theorem rapidlyDecreasingCentral_of_moderateHeckeVector {S : Finset (Pl k)} {b : Sys k} {ω : (Ad k)ˣ →* ℂ} {e : G k i → ℂ} (H : ModerateHeckeVector S b ω e) : Gd ω e :=
  ⟨H.mg.1, H.sp.1.1, H.rd, H.sp.2.1⟩

variable {z : (Ad k)ˣ} {c : ℂ} {w y : ℝ} {ω : (Ad k)ˣ →* ℂ} {e : G k i → ℂ}

theorem dn_all (dn1 : ConstantTermPairingProperties) (hC : CentralExponentRelation i l z c w y ω) (he : Gd ω e) {Θ : G k (i + l) → ℂ} (hΘ : MGs Θ ∧ PP z c Θ) :
    (∀ d, Integrable (dnI y e Θ d) (mb k i w)) ∧ MGs (dn w y e Θ) ∧ IsInvariantRationalUnipotentFromRow l (dn w y e Θ) := by
  obtain ⟨r, hr⟩ := hΘ.1
  obtain ⟨r', h⟩ := dn1 k i l r z c w y ω hC
  have := h Θ e hr hΘ.2 he.cont he.inv he.rd he.cen
  exact ⟨this.1, ⟨r', this.2.1⟩, this.2.2.1⟩

theorem dn_smul (a : ℂ) (Θ : G k (i + l) → ℂ) : dn w y e (a • Θ) = a • dn w y e Θ := by
  funext d
  have : dnI y e (a • Θ) d = fun x => a * dnI y e Θ d x := by
    funext x; simp only [dnI, Pi.smul_apply, smul_eq_mul]; ring
  simp only [dn, Pi.smul_apply, smul_eq_mul]
  rw [this, integral_const_mul]; ring

theorem dn_add (dn1 : ConstantTermPairingProperties) (hC : CentralExponentRelation i l z c w y ω) (he : Gd ω e) {Θ Θ' : G k (i + l) → ℂ} (hΘ : MGs Θ ∧ PP z c Θ)
    (hΘ' : MGs Θ' ∧ PP z c Θ') : dn w y e (Θ + Θ') = dn w y e Θ + dn w y e Θ' := by
  funext d
  have : dnI y e (Θ + Θ') d = fun x => dnI y e Θ d x + dnI y e Θ' d x := by
    funext x; simp only [dnI, Pi.add_apply]; ring
  simp only [dn, Pi.add_apply]
  rw [this, integral_add ((dn_all dn1 hC he hΘ).1 d) ((dn_all dn1 hC he hΘ').1 d)]; ring

theorem dn_ext (ht : St_ht) (dn1 : ConstantTermPairingProperties) (hC : CentralExponentRelation i l z c w y ω) (he : Gd ω e) :
    ∃ D : (G k (i + l) → ℂ) →ₗ[ℂ] (G k l → ℂ), ∀ Θ ∈ PS ht i l z c, D Θ = dn w y e Θ := by
  let f : PS ht i l z c →ₗ[ℂ] (G k l → ℂ) :=
    { toFun := fun Θ => dn w y e Θ.1
      map_add' := fun a b => dn_add dn1 hC he a.2 b.2
      map_smul' := fun a b => dn_smul a b.1 }
  obtain ⟨D, hD⟩ := f.exists_extend
  exact ⟨D, fun Θ hΘ => by
    have := congrArg (fun F => F ⟨Θ, hΘ⟩) hD
    exact this⟩

theorem dn_tr (hbl : BlockMatrixIdentities (Ad k) i l) (hom : ReductionTheoryDef3) (Θ : G k (i + l) → ℂ) (κ : G k l) (h0 : lnd κ = 0) :
    (fun d => dn w y e Θ (d * κ)) = dn w y e fun g => Θ (g * bl 1 κ) := by
  funext d
  simp only [dn]
  rw [(hom k l).lnd.2.1 d κ, h0, add_zero]
  congr 2
  funext a
  simp only [dnI]
  rw [← hbl.mul.2 a 1 d κ, mul_one]

theorem span_ind {V : Type} [AddCommGroup V] [Module ℂ V] {s : Set V} {P : V → Prop} (h1 : ∀ x ∈ s, P x) (h0 : P 0)
    (h2 : ∀ (c : ℂ) x y, P x → P y → P (c • x + y)) : ∀ x ∈ Submodule.span ℂ s, P x := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => P x) h1 h0 (fun x y _ _ hx hy => ?_) (fun a x _ hx => ?_) hx
  · have := h2 1 x y hx hy; rwa [one_smul] at this
  · have := h2 a x 0 hx h0; rwa [add_zero] at this

end GeneralLinearForms.GodementJacquet.DescentByCuspPairing
