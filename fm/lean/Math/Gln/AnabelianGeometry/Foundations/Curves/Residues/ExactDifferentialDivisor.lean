import Gln.AnabelianGeometry.Foundations.Curves.Residues.LogarithmicDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.Residues.WeilDifferentialExtension

noncomputable section
open scoped Classical
namespace PadicSections.G.ExactWeilDifferential
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection FunctionFieldResidues₂ ResidueLogDerivSum
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {τ : B.HPlace ka K → K →ₗ[ka] K →ₗ[ka] ka}

theorem tr_ne [Finite ka] (hB : FunctionFieldBasicProperties ka K) (v : B.HPlace ka K) : ∃ f ∈ v.1, residueTraceAtPlace v f ≠ 0 := by
  letI := PlaceResidueAlgebra v
  have := fin hB v
  have : Module.Finite ka (IsLocalRing.ResidueField v.1) := Module.Finite.of_finite
  obtain ⟨z, hz⟩ := Algebra.trace_surjective ka (IsLocalRing.ResidueField v.1) 1
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  refine ⟨a, a.2, ?_⟩
  unfold residueTraceAtPlace
  rw [dif_pos a.2]
  exact fun e => one_ne_zero (hz.symm.trans e)

theorem diff [Finite ka] (p : ℕ) [Fact p.Prime] [CharP ka p] (hK : B.IsFunField ka K) (h : IsResidueFamily τ)
    (φ : K) (hφ : ∃ δ : Derivation ka K K, δ φ ≠ 0) :
    ∃ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om ∧
      (∀ v x, om (Pi.single v x) = τ v x φ) ∧
      ∀ V t (δ : Derivation ka K K), B.IsUnif V t → δ t = 1 →
        V.1.valuation (δ φ) = V.1.valuation t ^ K0 V := by
  have hb := base_holds ka K hK
  obtain ⟨g, hg⟩ := PadicSections.G.exists_nat_isGenus hK
  have hH : WeilDifferentialHypotheses ka K (g : ℤ) :=
    ⟨hb.1, hb.2.2.2.2.1, hb.2.2.1, fun V => (hb.2.2.2.2.2.2.1 V).1, funFieldHasPlace_holds ka K hK, hg⟩
  obtain ⟨E, hE0, hE⟩ := pole hb φ
  have hreg : ∀ (D : B.HDiv ka K) (a : B.HPlace ka K → K), (∀ v, Og v (a v) (-D v)) →
      ∀ v ∉ D.support ∪ E.support, Og v (a v) 0 ∧ Og v φ 0 := fun D a ha v hv => by
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hv
    exact ⟨mono (ha v) (by omega), mono (hE v) (by omega)⟩
  have hsup : ∀ (D : B.HDiv ka K) (a : B.HPlace ka K → K), (∀ v, Og v (a v) (-D v)) →
      (Function.support fun v => τ v (a v) φ) ⊆ (D.support ∪ E.support : Finset _) :=
    fun D a ha v hv => by
      by_contra e
      exact hv (h.reg v _ _ (hreg D a ha v e).1 (hreg D a ha v e).2)
  have hfin : ∀ a : PadicSections.K.RepartitionSpace ka K, (Function.support fun v => τ v (a.1 v) φ).Finite := fun a => by
    obtain ⟨D, hD⟩ := exists_mem_repartitionSpace hb.2.2.2.2.1 a.1 a.2
    exact (Finset.finite_toSet _).subset (hsup D a.1 hD)
  let ω : Module.Dual ka (PadicSections.K.RepartitionSpace ka K) :=
    { toFun := fun a => ∑ᶠ v, τ v (a.1 v) φ
      map_add' := fun a b => by
        rw [← finsum_add_distrib (hfin a) (hfin b)]
        exact finsum_congr fun v => by simp
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_finsum' c (hfin a)]
        exact finsum_congr fun v => by simp }
  have hs : ∀ v x, ω ⟨Pi.single v x, single hb v x⟩ = τ v x φ := fun v x => by
    show ∑ᶠ w, τ w ((Pi.single v x : B.HPlace ka K → K) w) φ = _
    rw [finsum_eq_single _ v fun w hw => by simp [Pi.single_eq_of_ne hw], Pi.single_eq_same]
  have hne : ∀ v, ∃ x, τ v x φ ≠ 0 := fun v => by
    obtain ⟨δ, hδ⟩ := hφ
    obtain ⟨t, ht⟩ := hb.1 v
    obtain ⟨f, hf, hf0⟩ := tr_ne hb v
    rw [← h.sim v t f ht hf, DerivationPairingChainRule.chain p hK _ (h.L v) ((δ φ)⁻¹ • δ) φ (by simp [hδ])] at hf0
    exact ⟨_, hf0⟩
  have hω : ω ∈ PadicSections.K.WeilDifferentialsOfDivisor (-(E + E)) := by
    rintro a (ha | ⟨f, hf⟩)
    · refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have h1 : Og v (a.1 v) (E v + E v) := by have : Og v _ _ := ha v; simpa using this
      have := hE0 v
      by_cases e : E v = 0
      · exact h.reg v _ _ (mono h1 (by omega)) (mono (hE v) (by omega))
      · exact cont h (hb.1 v) h1 (hE v) (by omega)
    · obtain ⟨D, -, hD⟩ := pole hb f
      show ∑ᶠ v, τ v (a.1 v) φ = 0
      rw [hf, finsum_eq_sum_of_support_subset _ (hsup D (PadicSections.K.PrincipalRepartition ka f) hD)]
      exact h.sum _ f φ (hreg D (fun _ => f) hD)
  have hω0 : ω ≠ 0 := fun e => by
    obtain ⟨v⟩ := hH.2.2.2.2.1
    obtain ⟨x, hx⟩ := hne v
    exact hx (by rw [← hs, e]; rfl)
  obtain ⟨K0, om, hoa, hW⟩ := exists_extension_of_weilDifferential hH ω _ hω hω0
  have hs' : ∀ v x, om (Pi.single v x) = τ v x φ := fun v x => by rw [hoa _ (single hb v x), hs]
  refine ⟨g, K0, om, hW, hs', fun V t δ ht hδ => ?_⟩
  have hc := fun f => DerivationPairingChainRule.chain p hK _ (h.L V) δ t hδ f φ
  have d0 : δ φ ≠ 0 := fun e => by
    obtain ⟨x, hx⟩ := hne V
    exact hx (by rw [hc, e]; simp)
  obtain ⟨D, hD⟩ := hb.2.2.2.2.1 _ d0
  obtain ⟨o1, o2⟩ := inv ht (hD V t ht)
  have hk := (hW.2.2.2.2.2.1 K0).2 le_rfl
  rw [hD V t ht]
  congr 1
  apply le_antisymm
  · have := (hW.2.2.2.2.2.1 (K0.update V (D V))).1 (fun a ha => by
      have e : a = (a - Pi.single V (a V)) + Pi.single V (a V) := by abel
      have h1 : Og V (a V) (-D V) := by have : Og V _ _ := ha V; simpa using this
      rw [e, map_add, hs', hc, h.reg V _ _ (mono (mul h1 o1) (by omega)) (mono (of_lt ht.1) (by omega)),
        add_zero]
      refine hk _ fun w => ?_
      show Og w _ _
      by_cases hw : w = V
      · subst hw; simpa using zero
      · have : Og w _ _ := ha w
        simpa [hw, Finsupp.coe_update] using this) V
    simpa using this
  · by_contra hlt
    obtain ⟨f, hf, hf0⟩ := tr_ne hb V
    apply hf0
    rw [← h.sim V t f ht hf, ← inv_mul_cancel_right₀ d0 (f * t⁻¹), ← hc, ← hs']
    refine hk _ fun w => ?_
    show Og w _ _
    by_cases hw : w = V
    · subst hw
      rw [Pi.single_eq_same, ← zpow_neg_one t]
      exact mono (mul (mul (of_mem hf) (pw ht _)) o2) (by omega)
    · rw [Pi.single_eq_of_ne hw]; exact zero
end PadicSections.G.ExactWeilDifferential
