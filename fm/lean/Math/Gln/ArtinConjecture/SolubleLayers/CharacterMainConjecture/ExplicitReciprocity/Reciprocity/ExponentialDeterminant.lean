import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Contraction
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.OneLegForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
open PadicHodge
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

theorem Ops.toGal_comm (A : Ab K 𝒢) (χ : Char p 𝒢) (g : comm K) : g.1 ∈ K.fixingSubgroup ∧ A.toGal χ g = 1 := by
  obtain ⟨x, hx, e⟩ := (Subgroup.map_subtype_commutator K.fixingSubgroup).ge g.2
  have : A.gal x = 1 := Abelianization.commutator_subset_ker A.gal.toMonoidHom hx
  rw [← e]
  exact ⟨x.2, (dif_pos x.2).trans (by simp [this])⟩

theorem Tower.exists_legs {U : Unif p K} {N : ℕ} (T : Tower U N) (A : Ab K 𝒢) (z : P.Roots p) :
    ∃ (μ : comm K → Char p 𝒢 → M p (Fin 1) →L[ℂ_[p]] ℂ_[p]) (a : Γ p → 𝒢), (∀ g, (T.G 0 N.zero_le).IsForm U A.art (μ g)) ∧
      ∀ s χ k h, HasIntegerWeights (χ.on A.art) k → IsExp K z (A.toGal χ) s (k (emb K s)) h →
        ∀ g, T.leg z A.art (μ g) χ k (emb K s) = χ.toC (a s) * h g := by
  obtain ⟨μ, h1, h2, h3⟩ := A.exists_oneLeg z (T.isStd 0 T.pos)
  choose ν e1 e2 using fun (g : comm K) χ => Ops.exists_pair (μ := μ g χ) fun a => iwasawaFunctionRing₂.norm_le (h1 g g.2 a) χ
  choose a ha using fun s => h3 s _ (T.isBase_leg (emb K s))
  refine ⟨ν, a, fun g => ⟨fun α => Ops.form_mem _ (by simpa only [e1] using h1 g g.2),
    fun χ α hα => (e2 g χ α).symm.trans (h2 g g.2 χ α hα)⟩, fun s χ k h hχ H g => ?_⟩
  obtain ⟨h', H', e⟩ := ha s χ k hχ H.1
  obtain ⟨c, hc⟩ := H.unique H'
  refine ((e2 g χ _).symm.trans (e g g.2)).trans ?_
  rw [hc g (Ops.toGal_comm A χ g).1, (Ops.toGal_comm A χ g).2, UniformSpace.Completion.coe_one]; ring

theorem Ab.exists_det (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {n : ℕ} {s : Fin n → Γ p}
    (hs : Function.Bijective (emb K ∘ s)) : ∃ C ∈ CompletedUnramifiedField p K, ‖C‖ * rootDisc p K = 1 ∧
      ∀ g : Fin n → Γ p, (∀ j, g j ∈ comm K) → ∃ d ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ k h, A.IsExps z χ k s h →
        d χ = C * gammaStar z U (χ.on A.art) k * (Matrix.of fun i j => h i (g j)).det := by
  have hn : Module.finrank ℚ_[p] K = n := by rw [← card_emb, ← Fintype.card_of_bijective hs, Fintype.card_fin]
  have := A.two_le_finrank
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨T⟩ := exists_tower U hn (by omega)
  obtain ⟨μ, a, hμ, e⟩ := T.exists_legs A z
  obtain ⟨C, hW, hC, gen, h1, h2⟩ := T.exists_gen z A.art hs.1
  refine ⟨C, hW, hC, fun g hg => ?_⟩
  obtain ⟨ν, hν, e'⟩ := T.exists_form z le_rfl (fun l => μ ⟨g l, hg l⟩) fun _ => hμ _
  refine ⟨_, mul_mem (iwasawaFunctionRing₂.toC_mem_iwasawa (∏ i, a (s i))⁻¹) (hν.mem _ h1), fun χ k h H => ?_⟩
  have hχ : χ.Pos A.art k := ⟨H.wts, hs.2.forall.2 fun i => (H.exp i).1⟩
  have := hν.cob χ _ (h2 χ k hχ)
  rw [map_sub, sub_eq_zero, map_smul, e' χ k hχ _ hs.1] at this
  simp only [Function.comp_apply, fun i => e _ χ k _ H.wts (H.exp i)] at this
  have d := Matrix.det_mul_column (fun i => χ.toC (a (s i))) (.of fun i j => h i (g j))
  simp only [Matrix.of_apply, ← map_prod] at d
  rw [Pi.mul_apply, this, d, smul_eq_mul, mul_left_comm, ← mul_assoc (χ.toC _), ← map_mul, inv_mul_cancel, map_one, one_mul]

end ArtinSoluble.C.Rec
