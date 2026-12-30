import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SeparatingByShifts
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProjectionFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_add
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ExactTransfers
def ap (l l' : Multiset ℂ) : Multiset ℂ := l.bind fun z => l'.map (z + ·)
theorem ap_sum {ι κ : Type} (s : Finset ι) (t : Finset κ) (X : ι → Multiset ℂ) (Y : κ → Multiset ℂ) : ap (∑ i ∈ s, X i) (∑ j ∈ t, Y j) = ∑ j ∈ t, ∑ i ∈ s, ap (X i) (Y j) := by
  have a : ∀ l, ap (∑ i ∈ s, X i) l = ∑ i ∈ s, ap (X i) l := fun l => by
    induction s using Finset.induction_on with
    | empty => simp [ap]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, ap, Multiset.add_bind]; rfl
  simp only [← a]
  generalize ∑ i ∈ s, X i = l
  induction t using Finset.induction_on with
  | empty => simp [ap]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp only [ap, Multiset.map_add, Multiset.bind_add]
theorem ap_map (l l' : Multiset ℂ) (x y : ℂ) : ap (l.map (· + x)) (l'.map (· + y)) = ((ap l l').map (· + x)).map (· + y) := by
  simp only [ap, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  congr 1; ext1 z; congr 1; ext1 w; ring
theorem tensor_map_pow (a b : Multiset ℂ) (f : ℕ) : (ten a b).map (· ^ f) = ten (a.map (· ^ f)) (b.map (· ^ f)) := by
  simp only [SatakeSystemBackground.ten, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_pow]
theorem tensor_map_mul_map_mul (a b : Multiset ℂ) (x y : ℂ) : ten (a.map (· * x)) (b.map (· * y)) = ((ten a b).map (· * x)).map (· * y) := by
  simp only [SatakeSystemBackground.ten, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  congr 1; ext1 z; congr 1; ext1 w; ring
theorem tensor_finset_sum_left₂ {ι : Type} (s : Finset ι) (X : ι → Multiset ℂ) (Y : Multiset ℂ) : ten (∑ i ∈ s, X i) Y = ∑ i ∈ s, ten (X i) Y := by
  induction s using Finset.induction_on with
  | empty => simp [SatakeSystemBackground.ten]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, SatakeSystemBackground.ten, Multiset.add_bind]; rfl

theorem multiset_eq_of_sum_shift_eq (sep : ProductsFromTransfers.MultisetSeparationByShifts) {ι : Type} [Fintype ι] (σ : ι → ℂ) (hσ : Function.Injective σ) (s : Finset ι) (A B : ι → Multiset ℂ)
    (h : ∀ N : ℕ, ∑ τ ∈ s, (A τ).map (· + (N : ℂ) * σ τ) = ∑ τ ∈ s, (B τ).map (· + (N : ℂ) * σ τ)) : ∀ τ ∈ s, A τ = B τ := fun τ hτ =>
  congrFun (sep s (fun x => σ x) (fun x => A x) (fun x => B x) (hσ.comp Subtype.val_injective) fun N => by
    rw [Finset.sum_coe_sort s fun τ => (A τ).map (· + (N : ℂ) * σ τ), Finset.sum_coe_sort s fun τ => (B τ).map (· + (N : ℂ) * σ τ), h]) ⟨τ, hτ⟩

variable {k : Type} [Field k] [NumberField k]

theorem isobaric_condition_sum (hl : IsobaricParameterRules) {ι : Type} [Fintype ι] (γ : ι → Sys k) (L : ι → (k →+* ℂ) → Multiset ℂ) (h : ∀ i, HasIsobaricInfinitesimalCharacter₂ (γ i) (L i)) : HasIsobaricInfinitesimalCharacter₂ (fun v => ∑ i, γ i v) fun τ => ∑ i, L i τ := by
  simpa using (hl k).2.2.2.2.1 ι γ L (fun _ => 0) h

theorem addI_of (hl : IsobaricParameterRules) (h : ∀ (a b : Sys k) A B C, HasIsobaricInfinitesimalCharacter₂ a A → HasIsobaricInfinitesimalCharacter₂ b B → HasIsobaricInfinitesimalCharacter₂ (ProductsFromTransfers.tn a b) C → ∀ τ, C τ = ap (A τ) (B τ)) : InfinitesimalCharactersAdd k := by
  intro c d W τ l l' L hW h1 h2 h3
  have : ∀ u, ∃ a b, (∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b)) → Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) := fun u => by
    by_cases e : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b)
    · obtain ⟨a, b, e⟩ := e; exact ⟨a, b, fun _ => e⟩
    · exact ⟨0, 0, fun e' => absurd e' e⟩
  choose a b e using this
  obtain ⟨A, a1, a2⟩ := (hl k).2.2.2.1 c a (hW.mono fun u hu => (e u hu).1)
  obtain ⟨B, b1, b2⟩ := (hl k).2.2.2.1 d b (hW.mono fun u hu => (e u hu).2.1)
  obtain ⟨C, c1, c2⟩ := (hl k).2.2.1 W (ProductsFromTransfers.tn a b) (hW.mono fun u hu => (e u hu).2.2)
  rw [a2 τ l h1, b2 τ l' h2, c2 τ L h3]; exact h a b A B C a1 b1 c1 τ

theorem isobaric_condition_tensor (hl : IsobaricParameterRules) (hP : St_hlP) (w : WPr k) (ad : InfinitesimalCharactersAdd k) {a b : Sys k} {A B} (ha : HasIsobaricInfinitesimalCharacter₂ a A) (hb : HasIsobaricInfinitesimalCharacter₂ b B) : HasIsobaricInfinitesimalCharacter₂ (ProductsFromTransfers.tn a b) fun τ => ap (A τ) (B τ) := by
  obtain ⟨C, c1, c2⟩ := hP k w a b A B ha hb
  rwa [show C = fun τ => ap (A τ) (B τ) from funext (c2 ad)] at c1

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M]

theorem emb_inj (τ : M →+* ℂ) : Function.Injective fun g : K →ₐ[F] M => τ.comp g.toRingHom := fun g g' h =>
  AlgHom.ext fun x => τ.injective (RingHom.congr_fun h x)

theorem emb_sum [IsGalois F M] (o : K →ₐ[F] M) (τ : M →+* ℂ) (X : (K →+* ℂ) → Multiset ℂ) :
    ∑ τ' with τ'.comp (algebraMap F K) = τ.comp (algebraMap F M), X τ' = ∑ g : K →ₐ[F] M, X (τ.comp g.toRingHom) := by
  symm
  refine Finset.sum_bij (fun g _ => τ.comp g.toRingHom) (fun g _ => ?_) (fun g _ g' _ h => emb_inj τ h) (fun τ' h => ?_) fun _ _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext x; simp
  · have h := (Finset.mem_filter.1 h).2
    letI := o.toRingHom.toAlgebra
    have e := ComplexEmbedding.lift_comp_algebraMap (K := M) τ'
    obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) τ (ComplexEmbedding.lift M τ') (by
      rw [← h]; ext x
      have := RingHom.congr_fun e (algebraMap F K x)
      simp only [RingHom.comp_apply] at this ⊢
      rw [← this, ← o.commutes]; rfl)
    refine ⟨(σ.symm : M →ₐ[F] M).comp o, Finset.mem_univ _, ?_⟩
    rw [← e, ← hσ]; rfl

theorem res_tw [Algebra K M] (γ : Sys K) (κ : Pl K → ℂ) : res M (SatakeSystemBackground.tw γ κ) = SatakeSystemBackground.tw (res M γ) (characterBaseChange M κ) := by
  ext1 w; simp only [SatakeSystemBackground.res, SatakeSystemBackground.tw, characterBaseChange, Multiset.map_map, Function.comp_def, mul_pow]

end GeneralLinearForms.Proofs₂.ExactTransfers_add
