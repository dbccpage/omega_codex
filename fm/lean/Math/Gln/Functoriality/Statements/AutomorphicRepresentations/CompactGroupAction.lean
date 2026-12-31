import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.SpectralPairing
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.CompactGroupAction
section repro
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
theorem int_of_cont (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℂ} (hf : Continuous f) : Integrable f ν := by
  have hK : IsCompact (Set.univ : Set X) := isCompact_univ
  have := hf.continuousOn.integrableOn_compact (μ := ν) hK
  simpa using this
theorem exists_reproducing_kernel (ν : Measure X) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] (H : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ H] (hc : ∀ f ∈ H, Continuous f) (hj : ∀ f ∈ H, (fun x => conj (f x)) ∈ H) (x0 : X) :
    ∃ e ∈ H, ∀ f ∈ H, ∫ x, e x * f x ∂ν = f x0 := by
  have ii : ∀ a b : H, Integrable (fun x => a.1 x * b.1 x) ν := fun a b =>
    int_of_cont ν ((hc _ a.2).mul (hc _ b.2))
  let B : H →ₗ[ℂ] Module.Dual ℂ H := LinearMap.mk₂ ℂ (fun e f => ∫ x, e.1 x * f.1 x ∂ν)
    (fun a b c => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (ii a c) (ii b c))
    (fun c a b => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun a b c => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add (ii a b) (ii a c))
    (fun c a b => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by simp only []; ring))
  have Bap : ∀ a b : H, B a b = ∫ x, a.1 x * b.1 x ∂ν := fun a b => rfl
  have inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : ∫ x, a.1 x * conj (a.1 x) ∂ν = 0 := by
      have := congrArg (fun L : Module.Dual ℂ H => L ⟨_, hj _ a.2⟩) ha
      simpa [Bap] using this
    have e1 : ∀ x, a.1 x * conj (a.1 x) = ((‖a.1 x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e1] at h0
    rw [integral_complex_ofReal] at h0
    have h1 : ∫ x, ‖a.1 x‖ ^ 2 ∂ν = 0 := by exact_mod_cast h0
    have ca := hc _ a.2
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖a.1 x‖)
      ((ca.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h1
    have h3 : (fun x => ‖a.1 x‖ ^ 2) = fun _ => (0 : ℝ) :=
      (Continuous.ae_eq_iff_eq ν (ca.norm.pow 2) continuous_const).1 h2
    refine Subtype.ext (funext fun x => ?_)
    have := congrFun h3 x
    simpa using this
  have sur : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 inj
  obtain ⟨e, he⟩ := sur ((LinearMap.proj x0).comp H.subtype)
  refine ⟨e.1, e.2, fun f hf => ?_⟩
  have := congrArg (fun L : Module.Dual ℂ H => L ⟨f, hf⟩) he
  simpa [Bap] using this
end repro
section grp
open SymplecticTransfer (rt)
variable {G Kc : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Kc] [TopologicalSpace Kc] [IsTopologicalGroup Kc] [CompactSpace Kc] [T2Space Kc]
  [MeasurableSpace Kc] [BorelSpace Kc]
theorem kern (j : Kc →* G) (hj : Continuous j) (φ : G → ℂ) (hφ : Continuous φ)
    (hW : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => rt (j k) φ)))
    (ν : Measure Kc) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] :
    ∃ H : Submodule ℂ (Kc → ℂ), FiniteDimensional ℂ H ∧ (∀ f ∈ H, Continuous f) ∧
      (∀ f ∈ H, (fun x => conj (f x)) ∈ H) ∧ (∀ f ∈ H, ∀ k0, (fun k => f (k * k0)) ∈ H) ∧
      ∃ ε ∈ H, ∀ g, ∫ k, ε k * φ (g * j k) ∂ν = φ g := by
  set W := Submodule.span ℂ (Set.range fun k => rt (j k) φ) with hWd
  have rtm : ∀ a b (f : G → ℂ), rt a (rt b f) = rt (a * b) f := fun a b f => funext fun g => by
    simp [rt, mul_assoc]
  let L : Kc → (G → ℂ) →ₗ[ℂ] (G → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (· * j k)
  have Lap : ∀ k f g, L k f g = f (g * j k) := fun k f g => rfl
  have Lrt : ∀ k f, L k f = rt (j k) f := fun k f => rfl
  have stab : ∀ k0, ∀ w ∈ W, L k0 w ∈ W := fun k0 => by
    have : W ≤ W.comap (L k0) := Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      show L k0 (rt (j k) φ) ∈ W
      rw [Lrt, rtm, ← map_mul]
      exact Submodule.subset_span ⟨_, rfl⟩)
    exact fun w hw => this hw
  have wc : ∀ w ∈ W, Continuous w := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x h =>
      obtain ⟨k, rfl⟩ := h
      exact hφ.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.const_smul c
  let ρ : Kc → W →ₗ[ℂ] W := fun k => (L k).restrict (stab k)
  have ρap : ∀ k (w : W) g, (ρ k w).1 g = w.1 (g * j k) := fun k w g => rfl
  have ρmul : ∀ a c (w : W), ρ (a * c) w = ρ a (ρ c w) := fun a c w => Subtype.ext (funext fun g => by
    simp only [ρap, map_mul, mul_assoc])
  have ρone : ∀ w : W, ρ 1 w = w := fun w => Subtype.ext (funext fun g => by simp [ρap])
  have ρc : ∀ w : W, Continuous fun k => ρ k w := fun w =>
    Continuous.subtype_mk (continuous_pi fun g => (wc _ w.2).comp (continuous_const.mul hj)) _
  let b := Module.finBasis ℂ W
  let d := Module.finrank ℂ W
  let m : Fin d → Fin d → Kc → ℂ := fun i l k => b.repr (ρ k (b l)) i
  have cc : ∀ (w : W) i, Continuous fun k => b.repr (ρ k w) i := fun w i =>
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (ρc w)
  have mc : ∀ i l, Continuous (m i l) := fun i l => cc _ _
  have mmul : ∀ i l k k0, m i l (k * k0) = ∑ t, m t l k0 * m i t k := fun i l k k0 => by
    have e : ρ (k * k0) (b l) = ∑ t, m t l k0 • ρ k (b t) := by
      rw [ρmul]
      conv_lhs => rw [← b.sum_repr (ρ k0 (b l))]
      simp only [map_sum, map_smul]; rfl
    show b.repr (ρ (k * k0) (b l)) i = _
    rw [e]
    simp [m, Finsupp.finsetSum_apply]
  let S : Set (Kc → ℂ) := Set.range (fun p : Fin d × Fin d => m p.1 p.2) ∪
    Set.range (fun p : Fin d × Fin d => fun k => conj (m p.1 p.2 k))
  have Sf : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let H := Submodule.span ℂ S
  have m1 : ∀ i l, m i l ∈ H := fun i l => Submodule.subset_span (Or.inl ⟨(i, l), rfl⟩)
  have m2 : ∀ i l, (fun k => conj (m i l k)) ∈ H := fun i l => Submodule.subset_span (Or.inr ⟨(i, l), rfl⟩)
  have Hc : ∀ f ∈ H, Continuous f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x h =>
      rcases h with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact mc _ _
      · exact Complex.continuous_conj.comp (mc _ _)
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.const_smul c
  have Hj : ∀ f ∈ H, (fun x => conj (f x)) ∈ H := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x h =>
      rcases h with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact m2 _ _
      · simpa using m1 p.1 p.2
    | zero =>
      have := H.zero_mem
      convert this using 1
      funext k; simp
    | add x y _ _ hx hy =>
      have := H.add_mem hx hy
      convert this using 1
      funext k; simp
    | smul c x _ hx =>
      have := H.smul_mem (conj c) hx
      convert this using 1
      funext k; simp
  have Hr : ∀ f ∈ H, ∀ k0, (fun k => f (k * k0)) ∈ H := fun f hf k0 => by
    induction hf using Submodule.span_induction with
    | mem x h =>
      rcases h with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have := H.sum_mem (t := Finset.univ) fun t _ => H.smul_mem (m t p.2 k0) (m1 p.1 t)
        convert this using 1
        funext k
        simp [mmul]
      · have := H.sum_mem (t := Finset.univ) fun t _ => H.smul_mem (conj (m t p.2 k0)) (m2 p.1 t)
        convert this using 1
        funext k
        simp [mmul]
    | zero => exact H.zero_mem
    | add x y _ _ hx hy => exact H.add_mem hx hy
    | smul c x _ hx => exact H.smul_mem c hx
  have Hfd : FiniteDimensional ℂ H := FiniteDimensional.span_of_finite ℂ Sf
  obtain ⟨ε, he, hε⟩ := exists_reproducing_kernel ν H Hc Hj 1
  refine ⟨H, Hfd, Hc, Hj, Hr, ε, he, fun g => ?_⟩
  have φW : φ ∈ W := by
    have : rt (j 1) φ ∈ W := Submodule.subset_span ⟨1, rfl⟩
    have e : rt (j 1) φ = φ := funext fun g => by simp [rt]
    rwa [e] at this
  let w : W := ⟨φ, φW⟩
  have cH : ∀ i, (fun k => b.repr (ρ k w) i) ∈ H := fun i => by
    have := H.sum_mem (t := Finset.univ) fun l _ => H.smul_mem (b.repr w l) (m1 i l)
    convert this using 1
    funext k
    have e : ρ k w = ∑ l, b.repr w l • ρ k (b l) := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul]
    rw [e]
    simp [m, Finsupp.finsetSum_apply]
  have ex : ∀ k, φ (g * j k) = ∑ i, b.repr (ρ k w) i * (b i).1 g := fun k => by
    have := congrArg (fun u : W => u.1 g) (b.sum_repr (ρ k w))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    exact (ρap k w g).symm.trans this.symm
  simp only [ex, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => int_of_cont ν
    (((Hc _ he).mul (Hc _ (cH i))).mul continuous_const |>.congr fun k => mul_assoc _ _ _)]
  have e2 : ∀ i, ∫ k, ε k * (b.repr (ρ k w) i * (b i).1 g) ∂ν = b.repr w i * (b i).1 g := fun i => by
    have := hε _ (cH i)
    simp only [ρone] at this
    rw [← this, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun k => by simp only []; ring)
  simp only [e2]
  have := congrArg (fun u : W => u.1 g) (b.sum_repr w)
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using this
theorem fin_conv (j : Kc →* G) (hj : Continuous j) (ψ : G → ℂ) (hψ : Continuous ψ)
    (ν : Measure Kc) [IsFiniteMeasure ν] [ν.IsMulRightInvariant] (H : Submodule ℂ (Kc → ℂ)) [FiniteDimensional ℂ H]
    (hc : ∀ f ∈ H, Continuous f) (hr : ∀ f ∈ H, ∀ k0, (fun k => f (k * k0)) ∈ H) {β : Kc → ℂ} (hβ : β ∈ H) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k0 => rt (j k0) fun g => ∫ k, β k * ψ (g * j k⁻¹) ∂ν)) := by
  have ii : ∀ (f : H) g, Integrable (fun k => f.1 k * ψ (g * j k⁻¹)) ν := fun f g =>
    int_of_cont ν ((hc _ f.2).mul (hψ.comp (continuous_const.mul (hj.comp continuous_inv))))
  let C : H →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f g => ∫ k, f.1 k * ψ (g * j k⁻¹) ∂ν
      map_add' := fun a c => funext fun g => by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul]
        exact integral_add (ii a g) (ii c g)
      map_smul' := fun c a => funext fun g => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul _ _ }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range C) (Submodule.span_le.2 ?_)
  rintro _ ⟨k0, rfl⟩
  refine ⟨⟨_, hr β hβ k0⟩, funext fun g => ?_⟩
  show ∫ k, β (k * k0) * ψ (g * j k⁻¹) ∂ν = ∫ k, β k * ψ (g * j k0 * j k⁻¹) ∂ν
  rw [← integral_mul_right_eq_self (fun k => β k * ψ (g * j k0 * j k⁻¹)) k0]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp [mul_assoc]
end grp
end AutomorphicRepComparison.CompactGroupAction
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
section spc
open Set Topology
namespace AutomorphicRepComparison.CompactGroupAction
open RamanujanSelberg RamanujanSelberg.CuspFormSpectralPairing SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing GT.Spa
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem spec (n0 : 0 < n) {μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D : Set (AutomorphicRepresentationsGL.G1 K (Fin n))} (hμ : μ.IsHaarMeasure)
    (hD : IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) {φ : GK K n → ℂ} (hφ : Cb φ) :
    ∃ (π : Cusp K (Fin n)) (s : ℂ), s.re = 0 ∧ Cen π.1 s ∧ (∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (s * t) * φ g) ∧
      CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D (π.1.map res1) ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0 := by
  obtain ⟨s, s0, hs⟩ := cen_s hφ
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have c1 : Continuous (res1 φ) := hφ.cont.comp continuous_subtype_val
  have cL : MemLp (res1 φ) 2 (μ.restrict D) := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact MemLp.of_bound c1.aestronglyMeasurable C (.of_forall fun g => hC g.1)
  have cA : res1 φ ∈ SymplecticTransfer.C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D := ⟨c1, fun γ hγ g => by
    obtain ⟨γ', e⟩ := hγ
    show φ (γ.1 * g.1) = φ g.1
    rw [show γ.1 = rationalToAdelicGL₄ K _ γ' from e.symm]; exact hφ.inv _ _, cL, hφ.cusp⟩
  have h0 : res1 φ ≠ 0 := fun e => hφ.ne (funext fun g => by
    have k := congrFun e (pj g)
    have k' : φ (pj g).1 = 0 := k
    rw [← adelicScalar_mul_normOneProj g, hs, k', mul_zero]; rfl)
  have := mt (specAbs hD Γ1_fin hf sm _ cA) h0
  push Not at this
  obtain ⟨σ, hσ, ψ₀, m₀, ne⟩ := this
  have cen := centralExponent_map_twistedExtension (K := K) n0 s σ
  have hσ' : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D ((σ.map (upS s)).map res1) := (map_restrict_map_twistedExtension s σ).symm ▸ hσ
  refine ⟨⟨σ.map (upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩, s, s0, cen, hs, hσ', ?_⟩
  exact fin_ne (K := K) ⟨σ.map (upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩ cen hμ hD hσ' cL (ψ₀ := upS s ψ₀) ⟨_, m₀, rfl⟩
    (by rw [restrict_twistedExtension]; exact ne)
end AutomorphicRepComparison.CompactGroupAction
end spc
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
namespace CompactGroupAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def jK (K : Type) [Field K] [NumberField K] (n : ℕ) : ArchimedeanMaximalCompactGL K n →* GK K n :=
  (MonoidHom.inl (ArchimedeanGL₃ K n) (GF K n)).comp (ArchimedeanMaximalCompactGL K n).subtype
theorem jK_apply₂ (k : ArchimedeanMaximalCompactGL K n) : jK K n k = ((k.1, 1) : GK K n) := rfl
theorem continuous_compactInclusion₂ : Continuous (jK K n) :=
  (Continuous.prodMk_left 1).comp continuous_subtype_val
theorem range_S (f : GK K n → ℂ) : (fun k => rt k f) '' ((fun k => ((k, 1) : GK K n)) '' (ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n))) =
    Set.range fun k => rt (jK K n k) f := by
  ext u
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k.1, k.2, rfl⟩, rfl⟩
theorem centralCharacter_of_convolution {φ : Fa K n} (hφ : IsModerateCuspFunction φ) {ν : Measure (ArchimedeanGL₃ K n)} {a} {s : ℂ} (h0 : cv ν a φ ≠ 0)
    (hs : ∀ (t : ℝ) g, cv ν a φ (scA (aI t) * g) = Complex.exp (s * t) * cv ν a φ g) :
    Cen (Submodule.span ℂ {φ}) s := by
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 h0
  replace h₀ : cv ν a φ g₀ ≠ 0 := h₀
  intro f hf t g
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hf
  obtain ⟨c, -, hc⟩ := hφ.cen (aI t)
  have e : cv ν a φ (scA (aI t) * g₀) = c * cv ν a φ g₀ := by
    simp only [cv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [mul_assoc (scA (aI t)), hc]
    ring
  have e2 : c = Complex.exp (s * t) := mul_right_cancel₀ h₀ (e.symm.trans (hs t g₀))
  simp only [Pi.smul_apply, smul_eq_mul, hc, e2]
  ring
theorem cen_mem {π : Cusp K (Fin n)} {s : ℂ} (h : Cen π.1 s) {ψ} (hψ : ψ ∈ π.1) : Cen (Submodule.span ℂ {ψ}) s :=
  fun f hf => h f ((Submodule.span_singleton_le_iff_mem _ _).2 hψ hf)
end CompactGroupAction
open CompactGroupAction in
theorem d3 : D3 := fun U1' U2' dec conv mgb pair K _ _ n n0 => by
  refine ⟨?_, fun φ μ D hPD hφ h0 hfin => ?_⟩
  · obtain ⟨D, -, hD'⟩ := LocalHarmonicAnalysis.exists_fd (Γ1 K (Fin n))
    exact ⟨Measure.haar, D, inferInstance, hD' _⟩
  obtain ⟨ν, a, hν, ta, c0, cC, cS, cU⟩ := conv K n n0 φ hφ h0
  obtain ⟨C, hC⟩ := dec K n n0 _ cC cS cU
  have cb : Cb (cv ν a φ) := by
    refine ⟨cC.cont, cC.inv, fun z => ?_, ⟨C, hC⟩, ?_, c0⟩
    · obtain ⟨c, -, h⟩ := cC.cen z
      exact ⟨c, h⟩
    · have := cC.cusp 1
      have e : rt (1 : GK K n) (cv ν a φ) = cv ν a φ := funext fun g => by simp [rt]
      rwa [e] at this
  obtain ⟨π, s, s0, cπ, hs, hrep, ψ, hψ, ne⟩ := spec n0 hPD.1 hPD.2 cb
  have cφ := centralCharacter_of_convolution hφ c0 hs
  refine ⟨π, ⟨hPD.1, hPD.2, hrep, s, s0, cπ, cφ⟩, ?_⟩
  have P := pair mgb K n n0 μ D hPD
  have un : π.Unitary := ⟨s, s0, cπ⟩
  have scψ : RankinSelbergTheory.IsSmoothBoundedCuspidal ψ := U2' K n n0 π un ψ hψ
  have sa : ∀ {ψ'}, ψ' ∈ π.1 → SameSplitCentreAction φ ψ' := fun h => ⟨s, s0, cφ, cen_mem cπ h⟩
  have hα : Continuous fun x => a (rI x) := ta.cont
  have hαs : HasCompactSupport fun x => a (rI x) := ta.2
  obtain ⟨x, hx⟩ : ∃ x : ArchimedeanGL₃ K n, ipK μ D (rt ((x, 1) : GK K n) φ) ψ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := ((P φ ψ hφ scψ (sa hψ.1)).2.2.2 (ArchimedeanGL₃ K n) ν (fun x => a (rI x)) (fun x => ((x, 1) : GK K n))
      (tsupport fun x => a (rI x)) (hα.integrable_of_hasCompactSupport hαs) (Continuous.prodMk_left 1) hαs
      (fun z hz => image_eq_zero_of_notMem_tsupport (f := fun x => a (rI x)) hz)).1
    refine ne (e.trans ?_)
    simp [hcon]
  have m1 : rt ((x⁻¹, 1) : GK K n) ψ ∈ π.1 := π.rinv _ _ hψ.1
  set ψ1 := rt ((x⁻¹, 1) : GK K n) ψ with hψ1
  have sc1 : RankinSelbergTheory.IsSmoothBoundedCuspidal ψ1 := RankinSelbergTheory.L2.smoothCuspidal_rightTranslate scψ _
  have ne1 : ipK μ D φ ψ1 ≠ 0 := by
    have e := (P φ ψ1 hφ sc1 (sa m1)).2.1 ((x, 1) : GK K n)
    have e0 : ((x, 1) : GK K n) * ((x⁻¹, 1) : GK K n) = 1 := Prod.ext (by simp) (by simp)
    have e2 : rt ((x, 1) : GK K n) ψ1 = ψ := funext fun g => by
      show ψ (g * ((x, 1) : GK K n) * ((x⁻¹, 1) : GK K n)) = ψ g
      rw [mul_assoc, e0, mul_one]
    rw [e2] at e
    rwa [← e]
  have : CompactSpace (ArchimedeanMaximalCompactGL K n) := isCompact_iff_compactSpace.1 (LocalHarmonicAnalysis.NumberFieldFlath.archimedeanMatrixGroup K n).cpt
  let ν0 : Measure (ArchimedeanMaximalCompactGL K n) := (Measure.haar : Measure (ArchimedeanMaximalCompactGL K n)).inv
  have : ν0.IsMulRightInvariant := by
    exact Measure.inv.instIsMulRightInvariant (μ := (Measure.haar : Measure (ArchimedeanMaximalCompactGL K n)))
  have hW : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => rt (jK K n k) φ)) := by
    have := hfin
    rwa [AutomorphicRepresentationsGL.IsRightTranslationFinite, range_S] at this
  obtain ⟨H, Hf, Hc, Hj, Hr, ε, hε, eε⟩ := kern (jK K n) continuous_compactInclusion₂ φ hφ.cont hW ν0
  have cε := Hc _ hε
  let β : ArchimedeanMaximalCompactGL K n → ℂ := fun k => conj (ε k)
  have hβ : β ∈ H := Hj _ hε
  let ψ' : Fa K n := fun g => ∫ k, β k * ψ1 (g * jK K n k⁻¹) ∂ν0
  have key : ipK μ D φ ψ' = ipK μ D φ ψ1 := by
    have e1 := ((P φ ψ1 hφ sc1 (sa m1)).2.2.2 (ArchimedeanMaximalCompactGL K n) ν0 ε (jK K n) Set.univ (int_of_cont ν0 cε) continuous_compactInclusion₂
      isCompact_univ (fun z hz => absurd (Set.mem_univ z) hz)).1
    have e2 := ((P φ ψ1 hφ sc1 (sa m1)).2.2.2 (ArchimedeanMaximalCompactGL K n) ν0 β (fun k => jK K n k⁻¹) Set.univ
      (int_of_cont ν0 (Hc _ hβ)) (continuous_compactInclusion₂.comp continuous_inv) isCompact_univ
      (fun z hz => absurd (Set.mem_univ z) hz)).2
    have e3 : (fun g => ∫ z, ε z * φ (g * jK K n z) ∂ν0) = φ := funext eε
    rw [e3] at e1
    rw [e1]
    refine e2.trans (integral_congr_ae (.of_forall fun k => ?_))
    have sck : RankinSelbergTheory.IsSmoothBoundedCuspidal (rt (jK K n k⁻¹) ψ1) := RankinSelbergTheory.L2.smoothCuspidal_rightTranslate sc1 _
    have mk : rt (jK K n k⁻¹) ψ1 ∈ π.1 := π.rinv _ _ m1
    have e4 := (P φ _ hφ sck (sa mk)).2.1 (jK K n k)
    have e5 : rt (jK K n k) (rt (jK K n k⁻¹) ψ1) = ψ1 := funext fun g => by
      simp only [rt, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [e5] at e4
    simp only [β, Complex.conj_conj]
    rw [e4]
  obtain ⟨Dt⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨ψ2, hψ2, -⟩ := Dt.conv (ArchimedeanMaximalCompactGL K n) ν0 (fun k => jK K n k⁻¹) (continuous_compactInclusion₂.comp continuous_inv) β (Hc _ hβ) ⟨ψ1, m1⟩
  have mψ' : ψ' ∈ π.1 := by
    have : ψ2.1 = ψ' := hψ2
    exact this ▸ ψ2.2
  have fix1 := sc1.lev
  obtain ⟨U, hU, hF⟩ := fix1
  have fin' : IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' (ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n))) ψ' := by
    have := fin_conv (jK K n) continuous_compactInclusion₂ ψ1 sc1.cont ν0 H Hc Hr hβ
    rw [AutomorphicRepresentationsGL.IsRightTranslationFinite, range_S]
    exact this
  have lev' : RankinSelbergTheory.Fix U ψ' := fun u hu g => by
    refine integral_congr_ae (.of_forall fun k => ?_)
    have e : g * ((1, u) : GK K n) * jK K n k⁻¹ = g * jK K n k⁻¹ * ((1, u) : GK K n) := by
      simp [mul_assoc, jK_apply₂]
    simp only [e, hF u hu]
  have mf : ψ' ∈ π.fin := ((U1' K n n0 π).2.2.2.1 ψ' mψ').2 ⟨⟨U, hU, lev'⟩, fin'⟩
  exact ⟨ψ', mf, key ▸ ne1⟩
end AutomorphicRepComparison
end
end
