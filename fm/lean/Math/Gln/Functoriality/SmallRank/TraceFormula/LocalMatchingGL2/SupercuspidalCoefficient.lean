import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.Statements
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
open scoped Classical SimpleTraceFormula Topology
open MulAction MeasureTheory Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace HilbertGaloisRepresentation
theorem inv_scal {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) {p : G} {z : ℂ}
    (z0 : z ≠ 0) (h : ρ p = z • 1) : ρ p⁻¹ = z⁻¹ • 1 := by
  have : ρ p⁻¹ * ρ p = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [h, mul_smul_comm, mul_one] at this
  rw [← one_smul ℂ (ρ p⁻¹), ← inv_mul_cancel₀ z0, mul_smul, this]
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem detValuation_eq_zero_of_integral {a : GLv (Fin 2) v} (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) : SimpleTraceFormula.SupercuspidalOrbitalVanishing.vd a = 0 :=
  SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_eq_iff.2 (by rw [(SymplecticTransfer.mem_integralGL_iff_norm_det.1 ha).2]; simp)
theorem memW_l {a g : GLv (Fin 2) v} (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) : a * g ∈ SimpleTraceFormula.GLUniformizerDomain v 2 ↔ g ∈ SimpleTraceFormula.GLUniformizerDomain v 2 := by
  simp only [SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff two_pos, SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_mul, detValuation_eq_zero_of_integral ha, zero_add]
theorem memW_r {a g : GLv (Fin 2) v} (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) : g * a ∈ SimpleTraceFormula.GLUniformizerDomain v 2 ↔ g ∈ SimpleTraceFormula.GLUniformizerDomain v 2 := by
  simp only [SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff two_pos, SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_mul, detValuation_eq_zero_of_integral ha, add_zero]
theorem fdG {K' : Subgroup (GLv (Fin 2) v)} (hK : K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) :
    Fd K' (scG v (SymplecticTransfer.unif v)) (SimpleTraceFormula.GLUniformizerDomain v 2) :=
  ⟨fun g => by have := SimpleTraceFormula.SupercuspidalOrbitalVanishing.z0_comm (v := v) (n := 2) 1 g; rw [zpow_one] at this; exact this,
    SimpleTraceFormula.SupercuspidalOrbitalVanishing.existsUnique_z0_zpow_mul_mem_WG two_pos,
    fun a ha g => memW_r (hK ha)⟩
theorem gSide (σ : Rp (GLv (Fin 2) v)) (hσ : AutomorphicRepresentationsGL.SC σ) : ∃ (z e : ℂ) (K' : Subgroup (GLv (Fin 2) v))
    (f' : GLv (Fin 2) v → ℂ), z ≠ 0 ∧ SimpleTraceFormula.UniformizerActsBy σ z ∧ e ≠ 0 ∧ IsOpen (K' : Set (GLv (Fin 2) v)) ∧
    IsCompact (K' : Set (GLv (Fin 2) v)) ∧ K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ IsComplexHeckeFunction K' f' ∧ SimpleTraceFormula.CuspLoc f' ∧
    (∃ y : σ.Y, (∀ a ∈ K', σ.π a y = y) ∧ complexHeckeOperator K' σ.π f' y ≠ 0) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GLv (Fin 2) v →* Module.End ℂ V) (x : V),
      (∀ a ∈ K', ρ a x = x) → ρ (scG v (SymplecticTransfer.unif v)) x = z • x → complexHeckeOperator K' ρ f' (complexHeckeOperator K' ρ f' x) = e • complexHeckeOperator K' ρ f' x) ∧
    ∀ g, SimpleTraceFormula.Ell g → SimpleTraceFormula.Ell g⁻¹ → {w : DomainCosets K' (SimpleTraceFormula.GLUniformizerDomain v 2) | f' (w.1.out⁻¹ * g * w.1.out) ≠ 0}.Finite ∧
      ∀ c, DefiniteUnitaryGroup.HasChar σ g⁻¹ c → ∑ᶠ w : DomainCosets K' (SimpleTraceFormula.GLUniformizerDomain v 2), f' (w.1.out⁻¹ * g * w.1.out) =
        e * if g ∈ SimpleTraceFormula.GLUniformizerDomain v 2 then c else 0 := by
  have := (SimpleTraceFormula.soft F 2).hasCompactOpenSubgroupBasis_local v
  let μ : Measure (GLv (Fin 2) v) := Measure.haar
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (SimpleTraceFormula.soft F 2).localHaarTwoSided v μ inferInstance
  obtain ⟨⟨z, z0, hz⟩, ⟨l, y, hl, ly⟩, hch, -, e₀, e0, hW⟩ := (SimpleTraceFormula.supercuspidalCoefficients_holds F v 2 μ two_pos).2 σ hσ
  obtain ⟨lcc, cusp, hop, -, hoz, -⟩ := hW l y hl
  have N : {g : GLv (Fin 2) v | (∀ y', l (σ.π g y') = l y') ∧ σ.π g y = y} ∩ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set _) ∈ 𝓝 1 :=
    inter_mem (hl.and ((hσ.2.1.1 y).mem_nhds (by simp))) (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _))
  obtain ⟨K', ko, kc, ks⟩ := SimpleTraceFormula.lGrp_GLv _ N
  have kK : K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := fun a ha => (ks ha).2
  have ky : ∀ a ∈ K', σ.π a y = y := fun a ha => (ks ha).1.2
  have kl : ∀ a ∈ K', ∀ y', l (σ.π a y') = l y' := fun a ha => (ks ha).1.1
  set f' := SimpleTraceFormula.fW σ l y with hf'
  let ψ : GLv (Fin 2) v → ℂ := fun g => l (σ.π g⁻¹ y)
  have fe : f' = (SimpleTraceFormula.GLUniformizerDomain v 2).indicator ψ := funext fun g => by
    simp only [hf', SimpleTraceFormula.fW, Set.indicator, ψ]
  have hk : ∀ a ∈ K', ∀ g, ψ (a * g) = ψ g ∧ ψ (g * a) = ψ g := fun a ha g => by
    simp only [ψ, _root_.mul_inv_rev, map_mul, Module.End.mul_apply, ky _ (inv_mem ha), kl _ (inv_mem ha)]; simp
  have FD := fdG kK
  have hF : IsComplexHeckeFunction K' f' := ⟨fun a ha g => by
      rw [fe]; simp only [Set.indicator, memW_l (kK ha), memW_r (kK ha), (hk a ha g).1, (hk a ha g).2]; simp,
    (fin_cpt ko lcc.2).subset fun δ h => subset_tsupport _ h⟩
  have mK : 0 < μ.real K' := ENNReal.toReal_pos (ko.measure_pos μ ⟨1, one_mem _⟩).ne' kc.measure_lt_top.ne
  have mK' : (μ.real K' : ℂ) ≠ 0 := by exact_mod_cast mK.ne'
  have iop := ((SimpleTraceFormula.operatorDatum _ μ SimpleTraceFormula.lGrp_GLv).2 σ hσ.2.1.1).1 f' lcc
  have conv : ∀ γ, ∑ᶠ w : DomainCosets K' (SimpleTraceFormula.GLUniformizerDomain v 2), ψ w.1.out * ψ (w.1.out⁻¹ * γ) = (e₀ / μ.real K') * ψ γ := fun γ => by
    have h1 := iop (l ∘ₗ σ.π γ⁻¹) y
    rw [hop y] at h1
    simp only [LinearMap.comp_apply, map_smul, smul_eq_mul, ly, mul_one] at h1
    have t : ∀ g, ∀ a ∈ K', f' (g * a) * l (σ.π γ⁻¹ (σ.π (g * a) y)) = f' g * l (σ.π γ⁻¹ (σ.π g y)) :=
      fun g a ha => by rw [(hF.1 a ha g).2, map_mul, Module.End.mul_apply, ky a ha]
    rw [int_cosets μ ko kc t (hF.2.subset fun δ h e => h (by rw [e, zero_mul]))] at h1
    have e2 : ∀ g, f' g * l (σ.π γ⁻¹ (σ.π g y)) = (SimpleTraceFormula.GLUniformizerDomain v 2).indicator (fun g => ψ g * ψ (g⁻¹ * γ)) g := fun g => by
      rw [fe]; by_cases hg : g ∈ SimpleTraceFormula.GLUniformizerDomain v 2
      · simp only [Set.indicator_of_mem hg, ψ, _root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
      · simp [Set.indicator_of_notMem hg]
    simp only [e2] at h1
    rw [sum_ind] at h1
    field_simp
    linear_combination -h1
  have fin : {w : DomainCosets K' (SimpleTraceFormula.GLUniformizerDomain v 2) | ψ w.1.out ≠ 0}.Finite :=
    (hF.2.preimage Subtype.val_injective.injOn).subset fun w h => by
      show f' w.1.out ≠ 0; rw [fe, Set.indicator_of_mem w.2]; exact h
  have hp' := inv_scal σ.π z0 hz
  have hψ : ∀ g, ψ (scG v (SymplecticTransfer.unif v) * g) = z⁻¹ * ψ g := fun g => by
    simp only [ψ, _root_.mul_inv_rev, map_mul, Module.End.mul_apply]
    erw [hp']; simp
  refine ⟨z, e₀ / μ.real K', K', f', z0, hz, div_ne_zero e0 mK', ko, kc, kK, hF, cusp, ⟨y, ky, fun h0 => ?_⟩,
    fun V _ _ ρ x hx hzx => ?_, fun g hg hg' => ?_⟩
  · have := congrArg l h0
    rw [map_zero, fe, hkc_indicator_apply_eq_finsum σ.π fin y, map_finsum l (fin.subset fun w hw e => hw (by simp [e]))] at this
    have c1 := conv 1
    simp only [mul_one, map_smul, smul_eq_mul] at c1 this
    have e4 : ∀ w : DomainCosets K' (SimpleTraceFormula.GLUniformizerDomain v 2), ψ w.1.out * ψ w.1.out⁻¹ = ψ w.1.out * l (σ.π w.1.out y) := fun w => by
      simp [ψ]
    rw [finsum_congr e4, this] at c1
    simp only [ψ, inv_one, map_one, Module.End.one_apply, ly, mul_one] at c1
    exact div_ne_zero e0 mK' c1.symm
  · rw [fe]; exact FD.idem hk z0 hψ fin conv ρ x hx hzx
  · obtain ⟨C, cC, hC⟩ := (SimpleTraceFormula.conjugationProperFinitePlace_holds F v 2 two_pos).2.2.2.1 {g} (tsupport f') isCompact_singleton lcc.2
      (by simpa using hg)
    let Φ : GLv (Fin 2) v → ℂ := fun x => f' (x⁻¹ * g * x)
    have tΦ : ∀ x, ∀ a ∈ K', (SimpleTraceFormula.GLUniformizerDomain v 2).indicator Φ (x * a) = (SimpleTraceFormula.GLUniformizerDomain v 2).indicator Φ x := fun x a ha => by
      by_cases hx : x ∈ SimpleTraceFormula.GLUniformizerDomain v 2
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((memW_r (kK ha)).2 hx)]
        simp only [Φ]
        rw [show (x * a)⁻¹ * g * (x * a) = a⁻¹ * (x⁻¹ * g * x) * a by group, (hF.1 a ha _).2, (hF.1 _ (inv_mem ha) _).1]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx ((memW_r (kK ha)).1 h))]
    have fq : {δ : GLv (Fin 2) v ⧸ K' | (SimpleTraceFormula.GLUniformizerDomain v 2).indicator Φ δ.out ≠ 0}.Finite :=
      (fin_cpt ko cC).subset fun δ h => by
        by_cases hx : δ.out ∈ SimpleTraceFormula.GLUniformizerDomain v 2
        · simp only [Set.mem_setOf_eq, Set.indicator_of_mem hx] at h
          exact hC _ hx g rfl (subset_tsupport _ h)
        · exact absurd (Set.indicator_of_notMem hx _) h
    have fw : {w : DomainCosets K' (SimpleTraceFormula.GLUniformizerDomain v 2) | Φ w.1.out ≠ 0}.Finite :=
      (fq.preimage Subtype.val_injective.injOn).subset fun w h => by
        show (SimpleTraceFormula.GLUniformizerDomain v 2).indicator Φ w.1.out ≠ 0; rw [Set.indicator_of_mem w.2]; exact h
    refine ⟨fw, fun c hc => ?_⟩
    rw [(hch g⁻¹ hg').2.1 c hc]
    have o := hoz g hg
    rw [SimpleTraceFormula.OrbitalIntegralModUniformizer, ← integral_indicator (SimpleTraceFormula.SupercuspidalOrbitalVanishing.isClopen_WG two_pos).isOpen.measurableSet] at o
    rw [int_cosets μ ko kc tΦ fq, sum_ind, ly, mul_one] at o
    split_ifs at o ⊢ with hW'
    · field_simp; linear_combination o
    · simpa [mK'] using o
end
end HilbertGaloisRepresentation
