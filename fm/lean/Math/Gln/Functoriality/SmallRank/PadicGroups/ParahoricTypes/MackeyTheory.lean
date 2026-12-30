import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TameTaylorWilesSystems.ParahoricMackey
open AutomorphicRepresentationsGL.Lc PiTensorProduct
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ} {κ : Fin n → ℤ}

def HasIsotypicVector {H : Type} [Group H] (ρ : Rp H) (J : Subgroup H) (Ψ : H → ℂ) : Prop :=
  ∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ J, ρ.π k y = Ψ k • y

theorem isotypic_of_iso {H : Type} [Group H] {ρ ρ' : Rp H} {J Ψ} : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → HasIsotypicVector ρ J Ψ → HasIsotypicVector ρ' J Ψ :=
  fun ⟨e, h⟩ ⟨y, a, b⟩ => ⟨e y, by simpa using a, fun k hk => by rw [← h, b k hk, map_smul]⟩

theorem isotypic_mono {H : Type} [Group H] {ρ : Rp H} {J J' Ψ} (l : J' ≤ J) : HasIsotypicVector ρ J Ψ → HasIsotypicVector ρ J' Ψ :=
  fun ⟨y, a, b⟩ => ⟨y, a, fun k hk => b k (l hk)⟩

theorem permMatrix_trans (s t : ι ≃ ι) : pw v (s.trans t) = pw v s * pw v t := by
  exact Units.ext (Matrix.ext fun a b => by rw [permMatrix_mul_apply₅]; rfl)

theorem eigenvector_permMatrix_conj {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GLv ι v) V} (s : ι ≃ ι) {y : V}
    {Ψ : GLv ι v → ℂ} (h : ∀ g ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ, ρ g y = Ψ g • y) :
    ∀ g ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (μ ∘ s), ρ g (ρ (pw v s) y) = Ψ ((pw v s)⁻¹ * g * pw v s) • ρ (pw v s) y := fun g hg => by
  rw [← pi_mul, show g * pw v s = pw v s * ((pw v s)⁻¹ * g * pw v s) by group, pi_mul, h _ (permMatrix_conj_mem_parahoricSubgroup s hg), map_smul]

theorem isotypic_permMatrix_conj {ρ : Rp (GLv ι v)} (s : ι ≃ ι) {Ψ : GLv ι v → ℂ} : HasIsotypicVector ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ) Ψ →
    HasIsotypicVector ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (μ ∘ s)) (fun g => Ψ ((pw v s)⁻¹ * g * pw v s)) :=
  fun ⟨_, a, b⟩ => ⟨_, mt pi_eq_zero.1 a, eigenvector_permMatrix_conj s b⟩

theorem fx_factor_of_act_mulSingle {J : ∀ i, Subgroup (GLv (β.B i) v)} (hJ : ∀ i, J i ≤ IntegralGLSubgroup v _) {y} (y0 : y ≠ 0)
    {Ψ : ∀ i, GLv (β.B i) v → ℂ}
    (h : ∀ k g, g ∈ J k → act β π z (Pi.mulSingle k g) y = Ψ k g • y) (k) : HasIsotypicVector (π k) (J k) (Ψ k) := by
  obtain ⟨p, p1, p2⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_separating_tensor_contractions (fun i => (π i).Y) k
  obtain ⟨L, hL⟩ := not_forall.1 (mt (p1 y) y0)
  refine ⟨_, hL, fun g hg => ?_⟩
  have m : ∀ i, (Pi.mulSingle k g : ∀ i, GLv (β.B i) v) i ∈ IntegralGLSubgroup v _ := fun i => by
    by_cases e : i = k
    · subst e; simpa using hJ _ hg
    · simp [Pi.mulSingle_eq_of_ne e]
  have := p2 L (fun i => (π i).π ((Pi.mulSingle k g : ∀ i, GLv (β.B i) v) i))
    (fun j e => by simp [Pi.mulSingle_eq_of_ne e]) y
  rw [← act_K m, h k g hg, map_smul] at this
  simpa using this.symm

theorem mackey_isotypic_levi {Ψ : GLv (Fin n) v → ℂ} (h : HasIsotypicVector (IR β π z) (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v κ) Ψ) :
    ∃ s : Fin n ≃ Fin n, ∀ i, HasIsotypicVector (π i) (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v fun a : β.B i => κ (s a.1))
      (fun g => Ψ ((pw v s)⁻¹ * β.levi (Pi.mulSingle i g) * pw v s)) := by
  obtain ⟨s0, a0⟩ := anti κ
  obtain ⟨f, f0, hf⟩ := isotypic_permMatrix_conj s0 h
  obtain ⟨x, hx⟩ := not_forall.1 fun e => f0 (Subtype.ext (funext e))
  obtain ⟨p, hp, s, j, hj, rfl⟩ := borel_weyl_iwahori_decomposition x
  obtain ⟨l, e⟩ := β.exists_hasLeviComponent (p := p) fun a b k => hp a b (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using β.mono.reflect_lt k)
  have e1 : f.1 (pw v s * j) = Ψ ((pw v s0)⁻¹ * j * pw v s0) • f.1 (pw v s) :=
    congrFun (congrArg Subtype.val (hf j (m0_le a0 hj))) (pw v s)
  rw [mul_assoc, (mem_I.1 f.2).2 l p _ e, e1, map_smul] at hx
  have hne : f.1 (pw v s) ≠ 0 := fun k => hx (by rw [k, map_zero, smul_zero]; rfl)
  refine ⟨s.trans s0, fun i => fx_factor_of_act_mulSingle (z := z) (J := fun i => AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v fun a : β.B i => κ ((s.trans s0) a.1))
    (Ψ := fun i g => Ψ ((pw v (s.trans s0))⁻¹ * β.levi (Pi.mulSingle i g) * pw v (s.trans s0)))
    (fun _ => parahoricSubgroup_le_integralGL) hne (fun k g hg => ?_) i⟩
  have hl : ∀ i', (Pi.mulSingle k g : ∀ i, GLv (β.B i) v) i' ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v fun a : β.B i' => ((κ ∘ s0) ∘ s) a.1 :=
    fun i' => by
      by_cases e : i' = k
      · subst e; simpa using hg
      · simp [Pi.mulSingle_eq_of_ne e]
  have := congrFun (congrArg Subtype.val (eigenvector_permMatrix_conj (ρ := (IR β π z).π) s hf _ (levi_mem_parahoricSubgroup hl))) 1
  have e2 : f.1 (1 * β.levi (Pi.mulSingle k g) * pw v s) =
      Ψ ((pw v s0)⁻¹ * ((pw v s)⁻¹ * β.levi (Pi.mulSingle k g) * pw v s) * pw v s0) • f.1 (1 * pw v s) := this
  rw [one_mul, one_mul, (mem_I.1 f.2).2 _ _ _ (β.hasLeviComponent_levi _)] at e2
  rw [e2, permMatrix_trans, _root_.mul_inv_rev]; congr 2; group
end TameTaylorWilesSystems.ParahoricMackey
