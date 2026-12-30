import Gln.Functoriality.Statements.RealGroups.InvariantForm.SesquilinearAveraging
import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.CharacterProjections
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.FamilyModule
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.SpectralProjections
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.CommutingFamilies
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.InvariantMeans
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockSlices
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreTranslation
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.ProductFunctions
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.CuspidalSlices
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
section
open MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V.CompactGroupComplements
open SymplecticTransfer (rt)
open InducedModule.AveragingAwayFromPlace
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (C : Subgroup H) [CompactSpace C]

theorem ex_left {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (f : A →ₗ[ℂ] B)
    (h : LinearMap.ker f = ⊥) : ∃ g : B →ₗ[ℂ] A, g.comp f = LinearMap.id :=
  f.exists_leftInverse_of_injective h

theorem form_dec (N N₀ : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ N] (hc : ∀ φ ∈ N, Continuous φ) (h0 : N₀ ≤ N)
    (s : Finset (H × (H → ℂ))) (hs : ∀ w ∈ N, w = ∑ t ∈ s, w t.1 • t.2) :
    ∃ P : N →ₗ[ℂ] N₀, (∀ φ : N₀, P ⟨φ.1, h0 φ.2⟩ = φ) ∧ ∀ φ : N, ∀ b ∈ N₀, AveragedForm₂ C s b φ.1 = AveragedForm₂ C s b (P φ).1 := by
  have : FiniteDimensional ℂ N₀ := Submodule.finiteDimensional_of_le h0
  let d := Module.finrank ℂ N₀
  let e := Module.finBasis ℂ N₀
  have hadd : ∀ b, Continuous b → ∀ a a' : N, AveragedForm₂ C s b (a + a').1 = AveragedForm₂ C s b a.1 + AveragedForm₂ C s b a'.1 := fun b hb a a' =>
    InducedModule.AveragingAwayFromPlace.Bf_add_right₂ C s hb (hc _ a.2) (hc _ a'.2)
  let Lf : N →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun a i => AveragedForm₂ C s (e i).1 a.1
      map_add' := fun a a' => funext fun i => hadd _ (hc _ (h0 (e i).2)) a a'
      map_smul' := fun z a => funext fun i => InducedModule.AveragingAwayFromPlace.Bf_smul_right₂ C s _ _ z }
  let L₀ : N₀ →ₗ[ℂ] (Fin d → ℂ) := Lf ∘ₗ Submodule.inclusion h0
  have zero_of : ∀ a : N, (∀ i, AveragedForm₂ C s (e i).1 a.1 = 0) → ∀ b ∈ N₀, AveragedForm₂ C s b a.1 = 0 := by
    intro a ha b hb
    have hb' : b = ∑ i, e.repr ⟨b, hb⟩ i • (e i).1 := by
      have := congrArg Subtype.val (e.sum_repr ⟨b, hb⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at this
      exact this.symm
    rw [Bf_conj_symm, hb', InducedModule.AveragingAwayFromPlace.Bf_sum_smul_right C s _ (hc _ a.2) _ _ fun i _ => hc _ (h0 (e i).2)]
    rw [Finset.sum_eq_zero]
    · simp
    · intro i _
      rw [Bf_conj_symm, ha i]
      simp
  have inj : Function.Injective L₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 : AveragedForm₂ C s a.1 a.1 = 0 := zero_of ⟨a.1, h0 a.2⟩ (fun i => congrFun ha i) _ a.2
    have h2 : a.1 = 0 := by
      rw [hs _ (h0 a.2)]
      exact Finset.sum_eq_zero fun t ht => by
        rw [apply_eq_zero_of_Bf_self_eq_zero C s (hc _ (h0 a.2)) h1 t ht, zero_smul]
    exact Subtype.ext h2
  have sur : Function.Surjective L₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [d])).1 inj
  let E : N₀ ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective L₀ ⟨inj, sur⟩
  refine ⟨E.symm.toLinearMap ∘ₗ Lf, fun φ => ?_, fun φ b hb => ?_⟩
  · show E.symm (L₀ φ) = φ
    exact E.symm_apply_apply φ
  · have h3 : L₀ (E.symm (Lf φ)) = Lf φ := E.apply_symm_apply _
    have h4 : AveragedForm₂ C s b (φ.1 - (E.symm (Lf φ)).1) = 0 := by
      have hz := zero_of (φ - ⟨(E.symm (Lf φ)).1, h0 (E.symm (Lf φ)).2⟩) (fun i => ?_) b hb
      · exact hz
      · have h5 := congrFun h3 i
        have h6 : AveragedForm₂ C s (e i).1 (E.symm (Lf φ)).1 = AveragedForm₂ C s (e i).1 φ.1 := h5
        have h7 := hadd _ (hc _ (h0 (e i).2)) (φ - ⟨(E.symm (Lf φ)).1, h0 (E.symm (Lf φ)).2⟩) ⟨(E.symm (Lf φ)).1, h0 (E.symm (Lf φ)).2⟩
        rw [sub_add_cancel] at h7
        have h8 : AveragedForm₂ C s (e i).1 φ.1 = AveragedForm₂ C s (e i).1 (φ - ⟨(E.symm (Lf φ)).1, h0 (E.symm (Lf φ)).2⟩).1 + AveragedForm₂ C s (e i).1 (E.symm (Lf φ)).1 := h7
        rw [h6] at h8
        simpa using h8
    have hb' : Continuous b := hc _ (h0 hb)
    have h7 := InducedModule.AveragingAwayFromPlace.Bf_add_right₂ C s hb' (hc _ (N.sub_mem φ.2 (h0 (E.symm (Lf φ)).2))) (hc _ (h0 (E.symm (Lf φ)).2))
    rw [sub_add_cancel, h4, zero_add] at h7
    exact h7

theorem compl_of (N N₀ V₀ : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ N] (hc : ∀ φ ∈ N, Continuous φ)
    (hN : ∀ c ∈ C, ∀ φ ∈ N, rt c φ ∈ N) (e0 : N₀ = N ⊓ V₀) (hV : ∀ c ∈ C, ∀ φ ∈ V₀, rt c φ ∈ V₀) :
    ∃ Γ : (H → ℂ) →ₗ[ℂ] (H → ℂ), (∀ φ ∈ V₀, Γ φ = 0) ∧ (∀ φ ∈ N, Γ φ ∈ N ∧ φ - Γ φ ∈ V₀) ∧
      ∀ c ∈ C, ∀ φ ∈ N, Γ (rt c φ) = rt c (Γ φ) := by
  have h0 : N₀ ≤ N := e0 ▸ inf_le_left
  have h0V : N₀ ≤ V₀ := e0 ▸ inf_le_right
  have hN₀ : ∀ c ∈ C, ∀ φ ∈ N₀, rt c φ ∈ N₀ := fun c h φ hφ => by
    rw [e0] at hφ ⊢
    exact ⟨hN c h φ hφ.1, hV c h φ hφ.2⟩
  obtain ⟨s, -, hs⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.interp N
  obtain ⟨P, hP1, hP2⟩ := form_dec C N N₀ hc h0 s hs
  have pos : ∀ δ ∈ N, AveragedForm₂ C s δ δ = 0 → δ = 0 := fun δ hδ h1 => by
    rw [hs _ hδ]
    exact Finset.sum_eq_zero fun t ht => by rw [apply_eq_zero_of_Bf_self_eq_zero C s (hc _ hδ) h1 t ht, zero_smul]
  have hsub : ∀ b u v, Continuous b → Continuous u → Continuous v → AveragedForm₂ C s b (u - v) = AveragedForm₂ C s b u - AveragedForm₂ C s b v := by
    intro b u v hb hu hv
    have := InducedModule.AveragingAwayFromPlace.Bf_add_right₂ C s hb (hu.sub hv) hv
    rw [sub_add_cancel] at this
    rw [this]; ring
  have hPe : ∀ c (hc' : c ∈ C) (φ : N), (P ⟨rt c φ.1, hN c hc' _ φ.2⟩).1 = rt c (P φ).1 := by
    intro c hc' φ
    set u := (P ⟨rt c φ.1, hN c hc' _ φ.2⟩).1 with hu
    set v := rt c (P φ).1 with hv
    have mu : u ∈ N₀ := (P _).2
    have mv : v ∈ N₀ := hN₀ c hc' _ (P φ).2
    have hd : u - v ∈ N₀ := N₀.sub_mem mu mv
    have hz : ∀ b ∈ N₀, AveragedForm₂ C s b (u - v) = 0 := by
      intro b hb
      have h1 : AveragedForm₂ C s b u = AveragedForm₂ C s b (rt c φ.1) := (hP2 _ b hb).symm
      have hb' : rt c⁻¹ b ∈ N₀ := hN₀ _ (C.inv_mem hc') _ hb
      have eb : rt c (rt c⁻¹ b) = b := by rw [InducedModule.AveragingAwayFromPlace.rightTranslate_mul₅]; simp
      have h2 : AveragedForm₂ C s b v = AveragedForm₂ C s (rt c⁻¹ b) (P φ).1 := by
        conv_lhs => rw [← eb]
        exact Bf_rt_rt C s _ _ hc'
      have h3 : AveragedForm₂ C s b (rt c φ.1) = AveragedForm₂ C s (rt c⁻¹ b) φ.1 := by
        conv_lhs => rw [← eb]
        exact Bf_rt_rt C s _ _ hc'
      rw [hsub _ _ _ (hc _ (h0 hb)) (hc _ (h0 mu)) (hc _ (h0 mv)), h1, h2, h3, hP2 _ _ hb', sub_self]
    exact sub_eq_zero.1 (pos _ (h0 hd) (hz _ hd))
  let Q : N →ₗ[ℂ] N := LinearMap.id - Submodule.inclusion h0 ∘ₗ P
  have hQ : ∀ φ : N, (Q φ).1 = φ.1 - (P φ).1 := fun φ => rfl
  let f : LinearMap.range Q →ₗ[ℂ] (H → ℂ) ⧸ V₀ := V₀.mkQ ∘ₗ N.subtype ∘ₗ (LinearMap.range Q).subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, χ, rfl⟩ h
    have m1 : (Q χ).1 ∈ V₀ := (Submodule.Quotient.mk_eq_zero V₀).1 h
    have m2 : (Q χ).1 ∈ N₀ := by rw [e0]; exact ⟨(Q χ).2, m1⟩
    have e1 := hP1 ⟨_, m2⟩
    have e2 : (⟨(Q χ).1, h0 m2⟩ : N) = Q χ := rfl
    have e3 : P (Q χ) = 0 := by
      show P (χ - Submodule.inclusion h0 (P χ)) = 0
      rw [map_sub]
      have := hP1 (P χ)
      exact sub_eq_zero.2 this.symm
    rw [e2, e3] at e1
    have := congrArg Subtype.val e1
    exact Subtype.ext (Subtype.ext this.symm)
  have hmk : ∀ φ ∈ V₀, V₀.mkQ φ = 0 := fun φ h => (Submodule.Quotient.mk_eq_zero V₀).2 h
  obtain ⟨g, hg⟩ := ex_left (A := LinearMap.range Q) (B := (H → ℂ) ⧸ V₀) f hf
  let Γ : (H → ℂ) →ₗ[ℂ] (H → ℂ) := N.subtype ∘ₗ (LinearMap.range Q).subtype ∘ₗ g ∘ₗ V₀.mkQ
  have hΓ : ∀ φ : N, Γ φ.1 = φ.1 - (P φ).1 := by
    intro φ
    have e1 : V₀.mkQ φ.1 = f ⟨Q φ, LinearMap.mem_range_self Q φ⟩ := by
      show V₀.mkQ φ.1 = V₀.mkQ (Q φ).1
      rw [hQ, map_sub, hmk _ (h0V (P φ).2), sub_zero]
    have e2 := LinearMap.congr_fun hg ⟨Q φ, LinearMap.mem_range_self Q φ⟩
    show ((g (V₀.mkQ φ.1)).1).1 = _
    rw [e1]
    exact (congrArg (fun z => (z.1).1) e2).trans (hQ φ)
  refine ⟨Γ, fun φ hφ => ?_, fun φ hφ => ?_, fun c hc' φ hφ => ?_⟩
  · show N.subtype ((LinearMap.range Q).subtype (g (V₀.mkQ φ))) = 0
    rw [hmk _ hφ]
    simp
  · refine ⟨(g (V₀.mkQ φ)).1.2, ?_⟩
    rw [hΓ ⟨φ, hφ⟩]
    simpa using h0V (P ⟨φ, hφ⟩).2
  · rw [hΓ ⟨φ, hφ⟩, hΓ ⟨rt c φ, hN c hc' _ hφ⟩, hPe c hc' ⟨φ, hφ⟩, SymplecticTransfer.rightTranslate_sub]
end AutomorphicRepComparison.V.CompactGroupComplements
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V.CompactGroupComplements
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open InducedModule.AveragingAwayFromPlace (Tr)

theorem fin_coef {X Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (τ : X → Module.End ℂ Y) :
    ∃ T₀ : Submodule ℂ (X → ℂ), FiniteDimensional ℂ T₀ ∧ ∀ (l : Y →ₗ[ℂ] ℂ) y, (fun k => l (τ k y)) ∈ T₀ := by
  let Ψ : Module.Dual ℂ (Module.End ℂ Y) →ₗ[ℂ] (X → ℂ) := LinearMap.pi fun k => Module.Dual.eval ℂ _ (τ k)
  refine ⟨LinearMap.range Ψ, inferInstance, fun l y => ⟨l ∘ₗ LinearMap.applyₗ y, ?_⟩⟩
  funext k
  rfl

theorem lift_fin {M : Type} [AddCommGroup M] [Module ℂ M] (S : M →ₗ[ℂ] M) {D A B : Submodule ℂ M} [FiniteDimensional ℂ D]
    (h : D ≤ A.map S ⊔ B) : ∃ U ≤ A, FiniteDimensional ℂ U ∧ D ≤ U.map S ⊔ B := by
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional D).2 inferInstance
  have hx : ∀ d ∈ D, ∃ a ∈ A, d - S a ∈ B := fun d hd => by
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (h hd)
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨a, ha, by rw [← e]; simpa using hv⟩
  choose! a ha hb using hx
  have hsD : ∀ d ∈ s, d ∈ D := fun d hd => hs ▸ Submodule.subset_span hd
  refine ⟨Submodule.span ℂ (a '' s), Submodule.span_le.2 ?_, FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image a), ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact ha d (hsD d hd)
  · rw [← hs]
    refine Submodule.span_le.2 fun d hd => ?_
    have e : d = S (a d) + (d - S (a d)) := by abel
    rw [SetLike.mem_coe, e]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.subset_span ⟨d, hd, rfl⟩)) (hb d (hsD d hd))

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem maximalCompact_eq_fst_mul_snd {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) :
    k = ((k.1, 1) : GK K n) * ((1, k.2) : GK K n) ∧ k.1 ∈ ArchimedeanMaximalCompactGL K n := by
  refine ⟨?_, (mem_KA'.1 hk).1⟩
  exact Prod.ext (mul_one _).symm (one_mul _).symm

theorem rightTranslate_mem_adelicSubmodule {U : Submodule ℂ (Fa K n)} (hU : IsAdelicLieCompactSubmodule U) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) {φ : Fa K n} (hφ : φ ∈ U) :
    rt k φ ∈ U := by
  obtain ⟨e, h⟩ := maximalCompact_eq_fst_mul_snd hk
  rw [e, InducedModule.Form.rightTranslate_mul₆]
  exact (hU _ ((hU φ hφ).2.2 _)).2.1 _ h

theorem compactSpace_maximalCompact : CompactSpace (StandardMaximalCompactAdelic K n) :=
  isCompact_iff_compactSpace.1 ((InducedModule.grp K 1 (fun _ => n)).2.2.2.2.2.2.2.2.2.2.2.2 n)

theorem ad_x {V₀ V₁ : Submodule ℂ (Fa K n)} (h0 : IsAdelicLieCompactSubmodule V₀) (h1 : IsAdelicLieCompactSubmodule V₁) {x : Fa K n} (hx : x ∈ V₁) (hF : Fin' x)
    (z : StandardMaximalCompactAdelic K n → Fa K n) (hz : ∀ k : StandardMaximalCompactAdelic K n, rt k.1 x - z k ∈ V₀) :
    ∃ x' ∈ V₁, x - x' ∈ V₀ ∧ ∀ a : GK K n, ∃ l : Fa K n →ₗ[ℂ] ℂ, ∀ κ : StandardMaximalCompactAdelic K n, x' (a * κ.1) = l (z κ) := by
  have := compactSpace_maximalCompact (K := K) (n := n)
  have fx := (InducedModule.finC K n).2.2.1 x hF
  have : FiniteDimensional ℂ (Tr (StandardMaximalCompactAdelic K n) x) := fx.2.1
  obtain ⟨Γ, g1, g2, g3⟩ := compl_of (H := GK K n) (StandardMaximalCompactAdelic K n) (Tr (StandardMaximalCompactAdelic K n) x) (Tr (StandardMaximalCompactAdelic K n) x ⊓ V₀) V₀
    (fun φ hφ => InducedModule.AveragingAwayFromPlace.Tr_cont _ fx.1 hφ) (fun c hc φ hφ => InducedModule.AveragingAwayFromPlace.rightTranslate_mem_translateSpan _ hc hφ) rfl
    (fun c hc φ hφ => rightTranslate_mem_adelicSubmodule h0 hc hφ)
  have hle : Tr (StandardMaximalCompactAdelic K n) x ≤ V₁ := InducedModule.AveragingAwayFromPlace.Tr_le _ _ fun c hc => rightTranslate_mem_adelicSubmodule h1 hc hx
  have hself := InducedModule.AveragingAwayFromPlace.self_mem_Tr (StandardMaximalCompactAdelic K n) x
  refine ⟨Γ x, hle (g2 x hself).1, (g2 x hself).2, fun a => ⟨LinearMap.proj a ∘ₗ Γ, fun κ => ?_⟩⟩
  have e1 : rt κ.1 (Γ x) = Γ (rt κ.1 x) := (g3 _ κ.2 _ hself).symm
  have e2 : Γ (rt κ.1 x) = Γ (z κ) := by
    have := g1 _ (hz κ)
    rwa [map_sub, sub_eq_zero] at this
  show rt κ.1 (Γ x) a = Γ (z κ) a
  rw [e1, e2]

theorem map_rightTranslate_sub_mem {V₀ V : Submodule ℂ (Fa K n)} (h0 : IsAdelicLieCompactSubmodule V₀) (hV : IsAdelicLieCompactSubmodule V) {S : Fa K n →ₗ[ℂ] Fa K n}
    (hS : ∀ f ∈ V, (∀ k ∈ ArchimedeanMaximalCompactGL K n, S (rt ((k, 1) : GK K n) f) - rt ((k, 1) : GK K n) (S f) ∈ V₀) ∧
      ∀ h, S (rt ((1, h) : GK K n) f) - rt ((1, h) : GK K n) (S f) ∈ V₀) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) {f : Fa K n}
    (hf : f ∈ V) : S (rt k f) - rt k (S f) ∈ V₀ := by
  obtain ⟨e, h⟩ := maximalCompact_eq_fst_mul_snd hk
  rw [e, InducedModule.Form.rightTranslate_mul₆, InducedModule.Form.rightTranslate_mul₆]
  have a1 := (hS _ ((hV f hf).2.2 k.2)).1 _ h
  have a2 := (h0 _ ((hS f hf).2 k.2)).2.1 _ h
  rw [SymplecticTransfer.rightTranslate_sub] at a2
  have := V₀.add_mem a1 a2
  rwa [sub_add_sub_cancel] at this
end

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

theorem adm_of (hI : InducedModuleAdmissible) (hm : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) {V₀ V₁ W V : Submodule ℂ (Fa K (∑ i, m i))}
    (h1 : IsIrreducibleAdelicSubquotient V₀ V₁) (hf : ∀ f ∈ V₁, InIndI π f) (h2 : IsIrreducibleAdelicSubquotient W V) (h3 : IsAdelicSubquotientIso W V V₀ V₁) : IsAdmissibleSubquotient W V := by
  intro Y _ _ _ τ
  obtain ⟨T₀, hT₀, hc⟩ := fin_coef τ
  obtain ⟨U₁, hU₁, hU⟩ := hI K r m π hm T₀ hT₀
  obtain ⟨S, hS1, hS2⟩ := h3
  have hSV : ∀ f ∈ V, S f ∈ V₁ := fun f hf' => hS1 ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem hf')
  have : FiniteDimensional ℂ ↥(U₁ ⊓ V₁) := Submodule.finiteDimensional_inf_left _ _
  obtain ⟨U, hUV, hUf, hD⟩ := lift_fin S (D := U₁ ⊓ V₁) (A := V) (B := V₀) (hS1 ▸ inf_le_right)
  refine ⟨U, hUf, fun T hT y => ?_⟩
  have hWV := h2.2.2.1.le
  have hx := hSV _ (hT y).1
  have hcm : ∀ k : StandardMaximalCompactAdelic K (∑ i, m i), rt k.1 (S (T y)) - S (T (τ k y)) ∈ V₀ := fun k => by
    have a1 := map_rightTranslate_sub_mem h1.1 h2.2.1 (fun f hf' => (hS2 f hf').2.2) k.2 (hT y).1
    have a2 := ((hS2 _ (hWV ((hT y).2 k))).1).2 ((hT y).2 k)
    have := V₀.neg_mem (V₀.add_mem a1 a2)
    convert this using 1
    rw [map_sub]
    abel
  obtain ⟨x', m1, m2, m3⟩ := ad_x h1.1 h1.2.1 hx (hf _ hx).1 (fun k => S (T (τ k y))) hcm
  have hx' : x' ∈ U₁ := hU x' (hf _ m1) fun a => by
    obtain ⟨l, hl⟩ := m3 a
    have e : (fun κ : StandardMaximalCompactAdelic K (∑ i, m i) => x' (a * κ.1)) = fun k => (l ∘ₗ S ∘ₗ T) (τ k y) := funext hl
    rw [e]
    exact hc _ y
  have hmem : S (T y) ∈ U.map S ⊔ V₀ := by
    have e : S (T y) = x' + (S (T y) - x') := by abel
    rw [e]
    exact Submodule.add_mem _ (hD ⟨hx', m1⟩) (Submodule.mem_sup_right m2)
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, e⟩ := Submodule.mem_sup.1 hmem
  have hd : T y - u ∈ W := by
    refine ((hS2 _ (V.sub_mem (hT y).1 (hUV hu))).1).1 ?_
    rw [map_sub, ← e]
    simpa using hv
  have e' : T y = u + (T y - u) := by abel
  rw [e']
  exact Submodule.add_mem_sup hu hd
end AutomorphicRepComparison.V.CompactGroupComplements
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V.CompactGroupComplements
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK)
open SymplecticTransfer (rt)
open AutomorphicRepComparison.V (LanglandsConverseStatement AdmA IsAdmissibleSubquotient)

theorem setup {F : Type} [Field F] [NumberField F] {n : ℕ} {e : RamanujanSelberg.G F n ≃ₜ* GK F n} (he : RamanujanSelberg.IsAdelicModelComparison e) (P : Rep F n) :
    ∃ W V : Submodule ℂ (Fa F n), P.W = pl e W ∧ P.V = pl e V ∧ IsRep W V := by
  have H2 := e2 e0 F n e he
  obtain ⟨W, hW⟩ := H2.1 P.W
  obtain ⟨V, hV⟩ := H2.1 P.V
  refine ⟨W, V, hW, hV, ((H2.2 W V).2.1).1 (by rw [← hW, ← hV]; exact P.irr), fun φ hφ => ?_⟩
  have hm : φ ∘ e ∈ P.V := hV ▸ Up.mem_pullbackSubmodule_iff.2 ⟨φ, hφ, rfl⟩
  exact (e1 e0 F n e he φ).2.1.1 (P.aut _ hm)

theorem conv_of (hC : LanglandsConverseStatement) : AutomorphicRepresentation.LanglandsConv := by
  intro F _ _ n P
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  obtain ⟨W, V, hW, hV, hR⟩ := setup (he n) P
  obtain ⟨r, m, h, π, V₀, V₁, hm, hI, hInd, hI1, hI2⟩ := hC F n W V hR
  subst h
  have hρ : ∀ i, ∃ ρ, IsFiniteVectorModuleOf (e (m i)) ρ (π i) := fun i => upR F (m i) (e _) (he _) (hm i) (π i)
  choose σ hσ using hρ
  have hOf := fun i => ofR F (m i) (e _) (he _) (hm i) (σ i) (π i) (hσ i)
  have hind : ∀ f : Fa F (∑ i, m i), InInd σ (f ∘ e _) ↔ InIndI π f :=
    e3 e0 e1 F r m e he σ π fun i => (hOf i).2.1
  have H2 := e2 e0 F (∑ i, m i) (e _) (he _)
  refine ⟨r, m, σ, rfl, fun i => (hOf i).1, pl (e _) V₀, pl (e _) V₁, (H2.2 V₀ V₁).2.1.2 hI, fun f hf => ?_,
    (((H2.2 W V).2.2 P hW hV).2.2.2.1 V₀ V₁).2 hI1⟩
  obtain ⟨φ, hφ, rfl⟩ := Up.mem_pullbackSubmodule_iff.1 hf
  exact (hind φ).2 (hInd φ hφ)

theorem pullback_rightTranslate {F : Type} [Field F] [NumberField F] {n : ℕ} (e : RamanujanSelberg.G F n ≃ₜ* GK F n) (g : RamanujanSelberg.G F n) (φ : Fa F n) :
    AutomorphicRepComparison.Eb.pr e (rt (e g) φ) = AutomorphicRepresentation.rt g (AutomorphicRepComparison.Eb.pr e φ) := by
  funext x
  show φ (e x * e g) = φ (e (x * g))
  rw [map_mul]

theorem adm_q {F : Type} [Field F] [NumberField F] {n : ℕ} {e : RamanujanSelberg.G F n ≃ₜ* GK F n} (he : RamanujanSelberg.IsAdelicModelComparison e) {P : Rep F n}
    {W V : Submodule ℂ (Fa F n)} (hW : P.W = pl e W) (hV : P.V = pl e V) (hQ : IsAdmissibleSubquotient W V) : P.Admissible := by
  intro Y _ _ _ τ
  obtain ⟨c, l, -, -, -, -, -, -, hK, -⟩ := e0 F n e he
  have hm : ∀ k : StandardMaximalCompactAdelic F n, e.symm k.1 ∈ Subgroup.closure (AdelicMaximalCompact : Set (RamanujanSelberg.G F n)) := fun k =>
    Subgroup.subset_closure ((hK (e.symm k.1)).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact k.2))
  let τ' : StandardMaximalCompactAdelic F n → Module.End ℂ Y := fun k => τ ⟨_, hm k⟩
  obtain ⟨U, hUf, hU⟩ := hQ Y τ'
  refine ⟨pl e U, Module.Finite.map _ _, fun T hT y => ?_⟩
  let p := AutomorphicRepComparison.Eb.pr e
  let T' : Y →ₗ[ℂ] Fa F n := p.symm.toLinearMap ∘ₗ T
  have mem : ∀ {A : Submodule ℂ (Fa F n)} {f}, f ∈ pl e A → p.symm f ∈ A := fun {A f} h => by
    obtain ⟨φ, hφ, rfl⟩ := Up.mem_pullbackSubmodule_iff.1 h
    have : p.symm (φ ∘ e) = φ := p.symm_apply_apply φ
    rwa [this]
  have hp : ∀ f, p (p.symm f) = f := p.apply_symm_apply
  have hT' : ∀ y, T' y ∈ V ∧ ∀ k : StandardMaximalCompactAdelic F n, T' (τ' k y) - rt k.1 (T' y) ∈ W := fun y => ⟨mem (hV ▸ (hT y).1), fun k => by
    have a := mem (hW ▸ (hT y).2 ⟨_, hm k⟩)
    convert a using 1
    rw [map_sub]
    congr 1
    apply p.injective
    rw [hp]
    have b := pullback_rightTranslate e (e.symm k.1) (T' y)
    rw [ContinuousMulEquiv.apply_symm_apply] at b
    rw [show p (rt k.1 (T' y)) = _ from b]
    show AutomorphicRepresentation.rt (e.symm k.1) (p (p.symm (T y))) = _
    rw [hp]⟩
  have h1 := hU T' hT' y
  have h2 : p (T' y) ∈ (U ⊔ W).map (LinearMap.funLeft ℂ ℂ e) := Submodule.mem_map_of_mem h1
  rw [Submodule.map_sup] at h2
  rw [hW, ← hp (T y)]
  exact h2

theorem adm_all (hC : LanglandsConverseStatement) (hA : AdmA) (hI : InducedModuleAdmissible) : AutomorphicRepresentation.Admissibility := by
  intro F _ _ n P
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  obtain ⟨W, V, hW, hV, hR⟩ := setup (he n) P
  obtain ⟨r, m, h, π, V₀, V₁, hm, i0, hInd, i1, i2⟩ := hC F n W V hR
  subst h
  exact adm_q (he _) hW hV (hA hI F r m π hm V₀ V₁ W V i0 hInd hR.1 (fun f hf => (hR.2 f hf).1.toFin') i1 i2)
end AutomorphicRepComparison.V.CompactGroupComplements
end
end
section
set_option linter.unusedVariables false
namespace AutomorphicRepComparison.V
theorem admissibility_holds : AdmA := fun hI K _ _ r m π hm V₀ V₁ W V h1 hf h2 hF i1 i2 => CompactGroupComplements.adm_of hI hm π h1 hf h2 i2
theorem admissibility_auxiliary_statement_holds : Trs := fun hC => ⟨CompactGroupComplements.conv_of hC, fun hA hI => CompactGroupComplements.adm_all hC hA hI⟩
end AutomorphicRepComparison.V
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.SubquotientReduction
open Submodule AutomorphicRepComparison.ScalarSubquotient
variable {M : Type} [AddCommGroup M] [Module ℂ M] {O : Set (M → M)} {W V W' V' W'' V'' : Submodule ℂ M}
theorem reduces_of_isSubquotientReduction (r : IsSubquotientReduction O W V W' V') : IsIsomorphicIrreducibleSubquotient O W V W' V' := ⟨r.1, r.2.2⟩
theorem reduces_refl (I : IsIrreducibleSubquotient O W V) : IsIsomorphicIrreducibleSubquotient O W V W V := reduces_of_isSubquotientReduction (isSubquotientReduction_refl I)
theorem reduces_trans (a : IsIsomorphicIrreducibleSubquotient O W V W' V') (b : IsIsomorphicIrreducibleSubquotient O W' V' W'' V'') : IsIsomorphicIrreducibleSubquotient O W V W'' V'' := by
  obtain ⟨I, T, e, h⟩ := a
  obtain ⟨I', T', e', h'⟩ := b
  have m : ∀ f ∈ V, T f ∈ V' := fun f p => e ▸ mem_sup_left (mem_map_of_mem p)
  have w : ∀ f ∈ W', T' f ∈ W'' := fun f p => (h' f (I.2.2.1.le p)).1.2 p
  refine ⟨I', T' ∘ₗ T, ?_, fun f p => ⟨(h' _ (m f p)).1.trans (h f p).1, fun A a => ?_⟩⟩
  · rw [← e', ← e, Submodule.map_sup, map_comp, sup_assoc, sup_eq_right.2 (map_le_iff_le_comap.2 w : W'.map T' ≤ W'')]
  · have := W''.add_mem (w _ ((h f p).2 A a)) ((h' _ (m f p)).2 A a)
    rwa [map_sub, sub_add_sub_cancel] at this
theorem ex_sec (T : M →ₗ[ℂ] M) (e : V.map T ⊔ W' = V') :
    ∃ S : M →ₗ[ℂ] M, (∀ x, S x ∈ V) ∧ ∀ x ∈ V', T (S x) - x ∈ W' := by
  obtain ⟨R, r1, r2⟩ := ex_lift (V.map T) W'
  rw [e] at r2
  let p := T.domRestrict V
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p.rangeRestrict (LinearMap.range_rangeRestrict p)
  obtain ⟨s', hs'⟩ := LinearMap.exists_extend s
  have sec : ∀ y ∈ V.map T, T (s' y) = y := fun y hy => by
    have hy' : y ∈ LinearMap.range p := by rwa [LinearMap.range_domRestrict]
    have a : s' y = s ⟨y, hy'⟩ := LinearMap.congr_fun hs' ⟨y, hy'⟩
    have b : p (s ⟨y, hy'⟩) = y := congrArg Subtype.val (LinearMap.congr_fun hs ⟨y, hy'⟩)
    rw [a]; exact b
  refine ⟨V.subtype ∘ₗ s' ∘ₗ R, fun x => (s' _).2, fun x hx => ?_⟩
  show T (s' (R x)) - x ∈ W'
  rw [sec _ (r1 x)]; exact r2 x hx
theorem isomorphic_symm_of_reduces (I : IsIrreducibleSubquotient O W V) (L' : Line O V') (r : IsIsomorphicIrreducibleSubquotient O W V W' V') : Isom O W' V' W V := by
  obtain ⟨I', T, e, h⟩ := r
  have wl := I.2.2.1.le
  have wl' := I'.2.2.1.le
  have m : ∀ f ∈ V, T f ∈ V' := fun f p => e ▸ mem_sup_left (mem_map_of_mem p)
  obtain ⟨S, hS, hT⟩ := ex_sec T e
  refine ⟨S, le_antisymm (sup_le (by rintro _ ⟨f, -, rfl⟩; exact hS f) wl) fun v hv => ?_, fun f p => ⟨?_, fun A a => ?_⟩⟩
  · have k : S (T v) - v ∈ W := (h _ (V.sub_mem (hS _) hv)).1.1 (by rw [map_sub]; exact hT _ (m v hv))
    have : v = S (T v) + -(S (T v) - v) := by abel
    rw [this]
    exact add_mem_sup (mem_map_of_mem (m v hv)) (neg_mem k)
  · rw [← (h _ (hS f)).1]
    constructor
    · intro q
      simpa using W'.sub_mem q (hT f p)
    · intro q
      simpa using W'.add_mem (hT f p) q
  · have u : S (A f) - A (S f) ∈ V := V.sub_mem (hS _) (I.2.1 _ (hS f) A a)
    apply (h _ u).1.1
    rw [map_sub]
    have x1 := hT _ (I'.2.1 f p A a)
    have x2 := (h _ (hS f)).2 A a
    have x3 : A (T (S f)) - A f ∈ W' := by
      have y := (L' A a).1 _ (wl' (hT f p)) f p
      rw [sub_add_cancel] at y
      rw [y, add_sub_cancel_right]
      exact I'.1 _ (hT f p) A a
    have := W'.sub_mem (W'.sub_mem x1 x2) x3
    convert this using 1
    abel
theorem reduces_map (I : IsIrreducibleSubquotient O W V) (T : M →ₗ[ℂ] M) (c : ∀ A ∈ O, ∀ φ ∈ V, T (A φ) = A (T φ))
    (k : V ⊓ LinearMap.ker T ≤ W) : IsIsomorphicIrreducibleSubquotient O W V (W.map T) (V.map T) := by
  have wl := I.2.2.1.le
  have i : ∀ f ∈ V, T f ∈ W.map T ↔ f ∈ W := fun f p => ⟨fun ⟨x, hx, e⟩ => by
    simpa using W.add_mem (k ⟨V.sub_mem p (wl hx), by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, e, sub_self]⟩) hx,
    mem_map_of_mem⟩
  have st : ∀ U ≤ V, Stab O U → Stab O (U.map T) := by
    rintro U l u _ ⟨x, hx, rfl⟩ A a
    rw [← c A a x (l hx)]; exact mem_map_of_mem (u x hx A a)
  refine ⟨⟨st W wl I.1, st V le_rfl I.2.1, lt_of_le_not_ge (map_mono wl) fun h => I.2.2.1.not_ge fun f p =>
    (i f p).1 (h (mem_map_of_mem p)), fun U u a b => ?_⟩, T, sup_eq_left.2 (map_mono wl),
    fun f p => ⟨i f p, fun A a => by rw [c A a f p, sub_self]; exact zero_mem _⟩⟩
  rcases I.2.2.2 (V ⊓ U.comap T) (fun φ p A h => ⟨I.2.1 φ p.1 A h, by
    show T (A φ) ∈ U
    rw [c A h φ p.1]; exact u _ p.2 A h⟩) (le_inf wl (map_le_iff_le_comap.1 a)) inf_le_left with z | z
  · refine .inl (le_antisymm (fun x hx => ?_) a)
    obtain ⟨y, hy, rfl⟩ := b hx
    exact mem_map_of_mem (z ▸ ⟨hy, hx⟩)
  · exact .inr (le_antisymm b (map_le_iff_le_comap.2 (z ▸ inf_le_right)))
theorem line_zero (L : Line O V) {A} (a : A ∈ O) : A 0 = 0 := by simpa using (L A a).2 0 0
theorem stab_ker (I : IsIrreducibleSubquotient O W V) (L : Line O V) (T : M →ₗ[ℂ] M) (c : ∀ A ∈ O, ∀ φ ∈ V, T (A φ) = A (T φ)) :
    Stab O (V ⊓ LinearMap.ker T) := fun ψ h A a => ⟨I.2.1 ψ h.1 A a, by
  show T (A ψ) = 0
  rw [c A a ψ h.1, LinearMap.mem_ker.1 h.2]; exact line_zero L a⟩
theorem reduces_map_or_reduces_ker (I : IsIrreducibleSubquotient O W V) (L : Line O V) (T : M →ₗ[ℂ] M) (c : ∀ A ∈ O, ∀ φ ∈ V, T (A φ) = A (T φ)) :
    IsIsomorphicIrreducibleSubquotient O W V (W.map T) (V.map T) ∨ IsIsomorphicIrreducibleSubquotient O W V (W ⊓ (V ⊓ LinearMap.ker T)) (V ⊓ LinearMap.ker T) := by
  by_cases k : V ⊓ LinearMap.ker T ≤ W
  · exact .inl (reduces_map I T c k)
  · exact .inr (reduces_of_isSubquotientReduction (isSubquotientReduction_sub I L (stab_ker I L T c) inf_le_left k))
theorem sup_fin {ι : Type} (T : ι → M →ₗ[ℂ] M) {S : Set ι} (f : S.Finite) : ∀ W V : Submodule ℂ M, IsIrreducibleSubquotient O W V → Line O V →
    (∀ s, ∀ A ∈ O, ∀ φ ∈ V, T s (A φ) = A (T s φ)) → (∀ φ ∈ V, (∀ s, T s φ = 0) → φ = 0) →
    (∀ s, s ∉ S → ∀ ψ ∈ V, T s ψ = 0) → ∃ s W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ V.map (T s) := by
  induction S, f using Set.Finite.induction_on with
  | empty =>
    intro W V I L c j k
    obtain ⟨φ, p, n⟩ := SetLike.exists_of_lt I.2.2.1
    exact absurd (by rw [j φ p fun s => k s (by simp) φ p]; exact zero_mem _) n
  | @insert a S _ _ ih =>
    intro W V I L c j k
    rcases reduces_map_or_reduces_ker I L (T a) (c a) with r | r
    · exact ⟨a, _, _, r, le_rfl⟩
    · obtain ⟨s, W', V', r', e⟩ := ih _ _ r.1 (L.mono inf_le_left) (fun s A h φ p => c s A h φ p.1) (fun φ p => j φ p.1)
        (fun s h ψ p => by
          by_cases q : s = a
          · subst q; exact LinearMap.mem_ker.1 p.2
          · exact k s (by simp [q, h]) ψ p.1)
      exact ⟨s, W', V', reduces_trans r r', e.trans (map_mono inf_le_left)⟩
theorem sup_all {ι : Type} (T : ι → M →ₗ[ℂ] M) (I : IsIrreducibleSubquotient O W V) (L : Line O V)
    (c : ∀ s, ∀ A ∈ O, ∀ φ ∈ V, T s (A φ) = A (T s φ))
    (h : ∀ φ ∈ V, {s | T s φ ≠ 0}.Finite ∧ ((∀ s, T s φ = 0) → φ = 0)) :
    ∃ s W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ V.map (T s) := by
  obtain ⟨φ, p, n⟩ := SetLike.exists_of_lt I.2.2.1
  let Q : Submodule ℂ M := V ⊓ ⨅ s, ⨅ (_ : T s φ = 0), LinearMap.ker (T s)
  have m : ∀ ψ, ψ ∈ Q ↔ ψ ∈ V ∧ ∀ s, T s φ = 0 → T s ψ = 0 := fun ψ => by simp [Q, mem_iInf]
  have st : Stab O Q := fun ψ hψ A a => by
    obtain ⟨x, y⟩ := (m ψ).1 hψ
    refine (m _).2 ⟨I.2.1 ψ x A a, fun s e => ?_⟩
    rw [c s A a ψ x, y s e]; exact line_zero L a
  have R := isSubquotientReduction_sub I L st inf_le_left fun l => n (l ((m φ).2 ⟨p, fun s e => e⟩))
  obtain ⟨s, W', V', r, e⟩ := sup_fin T (h φ p).1 _ _ R.1 (L.mono R.2.1) (fun s A a ψ q => c s A a ψ (R.2.1 q))
    (fun ψ q => (h ψ (R.2.1 q)).2) fun s hs ψ q => ((m ψ).1 q).2 s (by simpa using hs)
  exact ⟨s, W', V', reduces_trans (reduces_of_isSubquotientReduction R) r, e.trans (map_mono R.2.1)⟩
end AutomorphicRepComparison.V.SubquotientReduction
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.SubquotientReduction
open Submodule AutomorphicRepComparison.ScalarSubquotient
variable {M : Type} [AddCommGroup M] [Module ℂ M] {O : Set (M → M)} {W V W' V' : Submodule ℂ M}
  {Z : Set (Module.End ℂ M)} {B : Submodule ℂ M}
def Keep (Z : Set (Module.End ℂ M)) (V V' : Submodule ℂ M) : Prop :=
  ∀ D ∈ span ℂ (insert (1 : Module.End ℂ M) Z), (∀ ψ ∈ V, D ψ = 0) → ∀ ψ ∈ V', D ψ = 0
theorem comm_span (C : Comm O Z) (L : Line O B) (P : Pres Z B) {D T : Module.End ℂ M}
    (d : D ∈ span ℂ (insert (1 : Module.End ℂ M) Z)) (t : T ∈ span ℂ (insert (1 : Module.End ℂ M) Z)) (φ : M) :
    D (T φ) = T (D φ) := by
  induction t using span_induction with
  | mem x h =>
    rcases h with rfl | h
    · rfl
    · exact (span_comm C L P d).2.2 x h φ
  | zero => simp
  | add x y _ _ p q => rw [LinearMap.add_apply, LinearMap.add_apply, map_add, p, q]
  | smul c x _ p => rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, p]
theorem one_big (C : Comm O Z) (L : Line O B) (P : Pres Z B) {z} (hz : z ∈ Z) (d : ℕ) :
    ∀ W V F : Submodule ℂ M, IsIrreducibleSubquotient O W V → V ≤ B → FiniteDimensional ℂ F → Module.finrank ℂ F = d →
    ∀ φ ∈ F, φ ∈ V → φ ∉ W → (∀ φ ∈ F, z φ ∈ F) →
    ∃ W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ B ∧ Keep Z V V' ∧ ∃ c : ℂ, ∀ ψ ∈ V', z ψ = c • ψ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W V F I l fd e φ pF pV n st
  obtain ⟨x, hx, x0, c, hc⟩ := Cen.eig_fin z F (fun e => n (by
    have : φ = 0 := by simpa [e] using pF
    rw [this]; exact zero_mem _)) st
  let T : Module.End ℂ M := z - c • 1
  have t : ∀ φ, T φ = z φ - c • φ := fun _ => rfl
  have ts : T ∈ span ℂ (insert (1 : Module.End ℂ M) Z) := sub_mem (subset_span (.inr hz)) (smul_mem _ _ (subset_span (.inl rfl)))
  obtain ⟨a, b, b'⟩ := span_comm C L P ts
  have cV : ∀ A ∈ O, ∀ φ ∈ V, T (A φ) = A (T φ) := fun A h φ p => b A h φ (l p)
  by_cases k : V ⊓ LinearMap.ker T ≤ W
  · have R := reduces_map I T cV k
    have pm : ∀ φ ∈ F.map T, z φ ∈ F.map T := by
      rintro _ ⟨φ, h, rfl⟩
      rw [← b' z hz]; exact mem_map_of_mem (st φ h)
    have lt : Module.finrank ℂ (F.map T) < d := by
      have r := LinearMap.finrank_range_add_finrank_ker (T.domRestrict F)
      rw [LinearMap.range_domRestrict, e] at r
      have : Nontrivial (LinearMap.ker (T.domRestrict F)) := nontrivial_iff_ne_bot.2 fun h => x0 (by
        have : (⟨x, hx⟩ : F) ∈ LinearMap.ker (T.domRestrict F) := by
          show T x = 0
          rw [t, hc, sub_self]
        rw [h] at this; exact congrArg Subtype.val this)
      have := Module.finrank_pos (R := ℂ) (M := LinearMap.ker (T.domRestrict F))
      omega
    have nn : T φ ∉ W.map T := fun h => n (by
      obtain ⟨w, hw, e⟩ := h
      simpa using W.add_mem (k ⟨V.sub_mem pV (I.2.2.1.le hw), by
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, e, sub_self]⟩) hw)
    obtain ⟨W', V', r, q, kp, sc⟩ := ih _ lt (W.map T) (V.map T) (F.map T) R.1
      (map_le_iff_le_comap.2 fun f h => a f (l h)) inferInstance rfl (T φ) (mem_map_of_mem pF) (mem_map_of_mem pV) nn pm
    refine ⟨W', V', reduces_trans R r, q, fun D dd kk => kp D dd ?_, sc⟩
    rintro _ ⟨f, h, rfl⟩
    show D (T f) = 0
    rw [comm_span C L P dd ts, kk f h, map_zero]
  · exact ⟨_, V ⊓ LinearMap.ker T, reduces_of_isSubquotientReduction (isSubquotientReduction_sub I (L.mono l) (stab_ker I (L.mono l) T cV) inf_le_left k),
      inf_le_left.trans l, fun D _ kk ψ h => kk ψ h.1, c, fun ψ h => sub_eq_zero.1 (LinearMap.mem_ker.1 h.2)⟩
theorem fin_chain (C : Comm O Z) (L : Line O B) (P : Pres Z B) (lf : ActsLocallyFinitely Z B) (I : IsIrreducibleSubquotient O W V) (l : V ≤ B)
    {t : Set (Module.End ℂ M)} (tf : t.Finite) : t ⊆ Z →
    ∃ W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ B ∧ Keep Z V V' ∧ ∀ z ∈ t, ∃ c : ℂ, ∀ ψ ∈ V', z ψ = c • ψ := by
  induction t, tf using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨W, V, reduces_refl I, l, fun _ _ k => k, fun _ h => h.elim⟩
  | @insert z t _ _ ih =>
    intro tz
    obtain ⟨W₁, V₁, r, l₁, k₁, q⟩ := ih fun _ h => tz (.inr h)
    obtain ⟨φ, p, n⟩ := SetLike.exists_of_lt r.1.2.2.1
    obtain ⟨F, fd, hF, st⟩ := lf φ (l₁ p)
    have hz : z ∈ Z := tz (.inl rfl)
    obtain ⟨W₂, V₂, r₂, l₂, k₂, c, hc⟩ := one_big C L P hz _ W₁ V₁ F r.1 l₁ fd rfl φ hF p n (st z hz)
    refine ⟨W₂, V₂, reduces_trans r r₂, l₂, fun D d k => k₂ D d (k₁ D d k), ?_⟩
    rintro y (rfl | h)
    · exact ⟨c, hc⟩
    · obtain ⟨e, he⟩ := q y h
      have hy : y ∈ Z := tz (.inr h)
      refine ⟨e, fun ψ hψ => sub_eq_zero.1 (k₂ (y - e • 1) (sub_mem (subset_span (.inr hy)) (smul_mem _ _ (subset_span (.inl rfl))))
        (fun ψ h' => ?_) ψ hψ)⟩
      show y ψ - e • ψ = 0
      rw [he ψ h', sub_self]
end AutomorphicRepComparison.V.SubquotientReduction
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.SubquotientReduction
open Submodule AutomorphicRepComparison.ScalarSubquotient
variable {M : Type} [AddCommGroup M] [Module ℂ M] {O : Set (M → M)} {W V W' V' : Submodule ℂ M}
  {Z : Set (Module.End ℂ M)} {B : Submodule ℂ M}
theorem cen_step (C : Comm O Z) (I : IsIrreducibleSubquotient O W V) (L : Line O B) (P : Pres Z B) (lf : ActsLocallyFinitely Z B) (l : V ≤ B) :
    ∃ W' V', IsIsomorphicIrreducibleSubquotient O W V W' V' ∧ V' ≤ B ∧ ∀ z ∈ Z, ∃ c : ℂ, ∀ ψ ∈ V', z ψ = c • ψ := by
  obtain ⟨φ, p, n⟩ := SetLike.exists_of_lt I.2.2.1
  obtain ⟨F, fd, hF, st⟩ := lf φ (l p)
  let r : Module.End ℂ M →ₗ[ℂ] (F →ₗ[ℂ] M) := LinearMap.lcomp ℂ M F.subtype
  have fin : (span ℂ (r '' Z)).FG := by
    have : span ℂ (r '' Z) ≤ LinearMap.range (LinearMap.compRight ℂ F.subtype : (F →ₗ[ℂ] F) →ₗ[ℂ] (F →ₗ[ℂ] M)) :=
      span_le.2 (by rintro _ ⟨z, h, rfl⟩; exact ⟨z.restrict (st z h), rfl⟩)
    exact (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le this)
  obtain ⟨s, hs, e⟩ := (fg_span_iff_fg_span_finset_subset _).1 fin
  obtain ⟨t, tz, tf, ht⟩ := Set.Finite.exists_subset_finite_image_eq s.finite_toSet hs
  let S : Set (Module.End ℂ M) := {D | D ∈ span ℂ (insert (1 : Module.End ℂ M) Z) ∧ r D = 0}
  let Q : Submodule ℂ M := V ⊓ ⨅ D ∈ S, LinearMap.ker D
  have m : ∀ ψ, ψ ∈ Q ↔ ψ ∈ V ∧ ∀ D ∈ S, D ψ = 0 := fun ψ => by simp [Q, mem_iInf]
  have sQ : Stab O Q := fun ψ h A a => by
    obtain ⟨x, y⟩ := (m ψ).1 h
    refine (m _).2 ⟨I.2.1 ψ x A a, fun D b => ?_⟩
    rw [(span_comm C L P b.1).2.1 A a ψ (l x), y D b]
    exact line_zero L a
  have R := isSubquotientReduction_sub I (L.mono l) sQ inf_le_left fun h => n (h ((m φ).2 ⟨p, fun D b => LinearMap.congr_fun b.2 ⟨φ, hF⟩⟩))
  obtain ⟨W₂, V₂, r₂, l₂, k₂, q⟩ := fin_chain C L P lf R.1 (R.2.1.trans l) tf tz
  refine ⟨W₂, V₂, reduces_trans (reduces_of_isSubquotientReduction R) r₂, l₂, fun z hz => ?_⟩
  have : r z ∈ (span ℂ t).map r := by
    rw [map_span, ht, ← e]; exact subset_span ⟨z, hz, rfl⟩
  obtain ⟨B₀, hB, eB⟩ := this
  have sc : ∀ B₀ ∈ span ℂ t, ∃ c : ℂ, ∀ ψ ∈ V₂, B₀ ψ = c • ψ := fun B₀ h => by
    induction h using span_induction with
    | mem x h => exact q x h
    | zero => exact ⟨0, fun _ _ => by simp⟩
    | add x y _ _ p q =>
      obtain ⟨c, p⟩ := p; obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun ψ h => by rw [LinearMap.add_apply, p ψ h, q ψ h, add_smul]⟩
    | smul a x _ p =>
      obtain ⟨c, p⟩ := p
      exact ⟨a * c, fun ψ h => by rw [LinearMap.smul_apply, p ψ h, mul_smul]⟩
  obtain ⟨c, hc⟩ := sc B₀ hB
  refine ⟨c, fun ψ h => ?_⟩
  have mem : z - B₀ ∈ span ℂ (insert (1 : Module.End ℂ M) Z) :=
    sub_mem (subset_span (.inr hz)) (span_mono (tz.trans (Set.subset_insert _ _)) hB)
  have := k₂ (z - B₀) mem (fun ψ h => ((m ψ).1 h).2 _ ⟨mem, by rw [map_sub, eB, sub_self]⟩) ψ h
  rw [← hc ψ h]; exact sub_eq_zero.1 this
end AutomorphicRepComparison.V.SubquotientReduction
namespace AutomorphicRepComparison.V
open AutomorphicRepComparison.V.SubquotientReduction
theorem alg : Alg := by
  intro M _ _ O W V I
  exact ⟨reduces_refl I, fun _ _ _ _ a b => reduces_trans a b, fun _ _ _ L' r => isomorphic_symm_of_reduces I L' r, fun T L c => reduces_map_or_reduces_ker I L T c,
    fun Z B C L P lf l => cen_step C I L P lf l, fun ι T L c h => sup_all T I L c h⟩
end AutomorphicRepComparison.V
end
end
section
namespace AutomorphicRepComparison
theorem V.convI : V.LanglandsConverseStatement := V.conv V.alg (V.desc V.alg V.avs V.ctA V.ctB V.ctC) V.zm V.slF V.slV
  (V.cen2 V.alg V.slF (V.leviCentre_finite V.zm V.slF)) (V.hc V.zy V.uniB) V.prj V.tensorOperatorExistence_holds V.frob
theorem langlandsConv : AutomorphicRepresentation.LanglandsConv := (V.admissibility_auxiliary_statement_holds V.convI).1
theorem admissibility (h : InducedModuleAdmissible) : AutomorphicRepresentation.Admissibility := (V.admissibility_auxiliary_statement_holds V.convI).2 V.admissibility_holds h
theorem admissible : AutomorphicRepresentation.Admissibility := admissibility IsobaricSumTheory.inducedModule_admissible
end AutomorphicRepComparison
end
