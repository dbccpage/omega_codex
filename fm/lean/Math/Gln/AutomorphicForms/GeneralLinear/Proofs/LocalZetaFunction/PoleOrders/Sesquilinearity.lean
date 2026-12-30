import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Polarization

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.PoleOrderIdentity

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem valued_det_of_mem_maximalCompact {v : Pl k} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) : Valued.v κ.val.det = 1 := by
  obtain ⟨κ₀, rfl⟩ := hκ
  have e : ∀ g : GL (Fin n) (v.adicCompletionIntegers k), (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype g).val.det = (g.val.det : v.adicCompletion k) := fun g =>
    ((v.adicCompletionIntegers k).subtype.map_det g.val).symm
  have h1 : Valued.v ((κ₀.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (κ₀.val.det).2
  have h2 : Valued.v ((κ₀.inv.det : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (κ₀.inv.det).2
  have h3 : ((κ₀.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) * ((κ₀.inv.det : v.adicCompletionIntegers k) : v.adicCompletion k) = 1 := by
    rw [← MulMemClass.coe_mul, ← Matrix.det_mul, κ₀.val_inv, Matrix.det_one]; rfl
  rw [e]
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (((κ₀.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) * ((κ₀.inv.det : v.adicCompletionIntegers k) : v.adicCompletion k)) := by rw [h3, map_one]
    _ = _ * _ := map_mul _ _ _
    _ ≤ _ * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem translate_mem_translateSpan (S : Finset (Pl k)) (φ x : G k n → ℂ) (y : G k n) (hy : IsTrivialOffPlaces S y) (hx : x ∈ spn S φ) : (fun g => x (g * y)) ∈ spn S φ := by
  refine Submodule.span_induction (p := fun x _ => (fun g => x (g * y)) ∈ spn S φ) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y₀, hy₀, rfl⟩
    exact Submodule.subset_span ⟨y * y₀, ⟨by rw [map_mul, hy.1, hy₀.1, one_mul], fun u hu => by rw [map_mul, hy.2 u hu, hy₀.2 u hu, one_mul]⟩, by funext g; show φ (g * y * y₀) = _; rw [mul_assoc]⟩
  · exact (spn S φ).zero_mem
  · intro a b _ _ ha hb; exact (spn S φ).add_mem ha hb
  · intro c a _ ha; exact (spn S φ).smul_mem c ha

theorem exists_uniform_bound_finset {α : Type} (F : Finset α) (p : α → ℤ → Prop) (h : ∀ w ∈ F, ∃ e₁ : ℤ, ∀ e > e₁, p w e) : ∃ B : ℤ, ∀ w ∈ F, ∀ e > B, p w e := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun w hw => absurd hw (by simp)⟩
  | insert a F _ ih =>
    obtain ⟨B, hB⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    obtain ⟨e₁, he₁⟩ := h a (Finset.mem_insert_self a F)
    refine ⟨max B e₁, fun w hw e he => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact he₁ e (lt_of_le_of_lt (le_max_right _ _) he)
    · exact hB w hw e (lt_of_le_of_lt (le_max_left _ _) he)

theorem matrixCoefficient_one_sesquilinear [AdeleTopologyProperties k] (hpi : St_pi) (hn : 0 < n) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (V : Submodule ℂ (G k n → ℂ)) (hV : ∀ a ∈ V, Au ω a) :
    (∀ a a' b, a ∈ V → a' ∈ V → b ∈ V → TranslatedInnerProduct (a + a') b 1 = TranslatedInnerProduct a b 1 + TranslatedInnerProduct a' b 1) ∧ (∀ (c : ℂ) a b, a ∈ V → b ∈ V → TranslatedInnerProduct (c • a) b 1 = c * TranslatedInnerProduct a b 1) ∧
    (∀ a b b', a ∈ V → b ∈ V → b' ∈ V → TranslatedInnerProduct a (b + b') 1 = TranslatedInnerProduct a b 1 + TranslatedInnerProduct a b' 1) ∧ (∀ (c : ℂ) a b, a ∈ V → b ∈ V → TranslatedInnerProduct a (c • b) 1 = conj c * TranslatedInnerProduct a b 1) := by
  have A1 : ∀ a a' b, a ∈ V → a' ∈ V → b ∈ V → TranslatedInnerProduct (a + a') b 1 = TranslatedInnerProduct a b 1 + TranslatedInnerProduct a' b 1 := by
    intro a a' b ha ha' hb
    have := congrFun ((hpi k n ω a a' b hn hω (hV _ ha) (hV _ ha') (hV _ hb)).2.1 1) 1
    simpa using this
  have A2 : ∀ (c : ℂ) a b, a ∈ V → b ∈ V → TranslatedInnerProduct (c • a) b 1 = c * TranslatedInnerProduct a b 1 := by
    intro c a b ha hb
    have := congrFun ((hpi k n ω a 0 b hn hω (hV _ ha) (hV _ V.zero_mem) (hV _ hb)).2.1 c) 1
    simpa [pairing_zero_left₂] using this
  have Sy : ∀ a b, a ∈ V → b ∈ V → TranslatedInnerProduct a b 1 = conj (TranslatedInnerProduct b a 1) := by
    intro a b ha hb
    have := (hpi k n ω b b a hn hω (hV _ hb) (hV _ hb) (hV _ ha)).2.2.1 1
    rw [this]; simp
  refine ⟨A1, A2, ?_, ?_⟩
  · intro a b b' ha hb hb'
    rw [Sy a _ ha (V.add_mem hb hb'), A1 b b' a hb hb' ha, map_add, ← Sy a b ha hb, ← Sy a b' ha hb']
  · intro c a b ha hb
    rw [Sy a _ ha (V.smul_mem c hb), A2 c b a hb ha, map_mul, ← Sy a b ha hb]

end GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm
