import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Galois
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.ScalarEndomorphismsStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Matrix ProP.Count ProP.Count.Members

variable {p r w e : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {τ : Automorphism p}
  {ρ ω : Automorphism p → Mat r (PadicAlgCl p)} {R W : (ℂ ≃+* ℂ) → Mat r ℂ_[p]}

section basis
variable {u : Mat r (PadicAlgCl p)} (hu : IsUnit u) (eq : ∀ σ, u * ρ σ = ω σ * u)
include hu eq

theorem isBig_of_isUnit (big : IsBig ρ τ e) : IsBig ω τ e :=
  have link : IsLinked (globalGalois _) ρ ω := .of_isUnit hu (.of_forall eq)
  ⟨link.isFull big.1, fun i pos le h => big.2 i pos le <|
    (link.trans h).trans (.symm (.of_isUnit hu (.of_forall fun _ => eq _)))⟩

theorem hasWeight_of_isUnit (h : HasWeight ρ w) : HasWeight ω w := by
  obtain ⟨v, ne, hv⟩ := h
  refine ⟨u.map (algebraMap _ ℂ_[p]) *ᵥ v, fun h => ne (mulVec_injective_of_isUnit
    (hu.map (algebraMap (PadicAlgCl p) ℂ_[p]).mapMatrix) (h.trans (mulVec_zero _).symm)), ?_⟩
  filter_upwards [hv, eventually_all.2 fun i => eventually_all.2 fun j => eventually_localGalois_apply (u i j)]
    with σ hv fixes s isometry above
  have : s ∘ (u.map (algebraMap _ ℂ_[p]) *ᵥ v) = u.map (algebraMap _ ℂ_[p]) *ᵥ (s ∘ v) := funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, above, fixes]
  rw [this, mulVec_mulVec, ← Matrix.map_mul, ← eq, Matrix.map_mul, ← mulVec_mulVec, hv s isometry above,
    mulVec_smul]

end basis

variable (ι) in
theorem exists_isInertial (h : InInertia τ) : ∃ τ', IsInertial ι τ' ∧ Extends ι τ' τ := by
  have continuous := continuous_algebraMap ℚ_[p] (PadicAlgCl p)
  have fixes := (Padic.denseRange_ratCast p).equalizer (h.1.continuous.comp continuous) continuous
    (funext fun q => by simp)
  obtain ⟨τ', isLocal, above⟩ := exists_isLocal ι (.ofRingEquiv (f := τ) (congrFun fixes))
  exact ⟨τ', above.isInertial isLocal ⟨h.1.norm_map_of_map_zero (map_zero τ), h.2⟩, above⟩

variable (ι) in
theorem eventually_of_numberGalois {q : (ℂ ≃+* ℂ) → Prop} (h : ∀ᶠ σ' in numberGalois, q σ') :
    ∀ᶠ σ in globalGalois _, ∃ σ', Extends ι σ' σ ∧ q σ' :=
  have le : {z : ℂ | IsAlgebraic ℚ z} ⊆ Set.range (embedding ι) := fun _ hz =>
    Reduction.mem_fieldRange_of_isAlgebraic _ (Set.empty_subset _) (IsAlgebraic.tower_top _ hz)
  (eventually_of_fixing le h).mono fun σ h => (exists_extends ι σ).imp fun σ' above => ⟨above, h σ' above⟩

theorem HasEventuallyStableLine.of_map {k K G : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {F : Filter G}
    {ρ : G → Mat r k} (h : HasEventuallyStableLine F fun σ => (ρ σ).map (algebraMap k K)) : HasEventuallyStableLine F ρ := by
  obtain ⟨v, ne, h⟩ := h
  obtain ⟨a, ha : v a ≠ 0⟩ := Function.ne_iff.1 ne
  obtain ⟨s, A, hs, mem⟩ := exists_isSpecialisation k fun _ : Unit => of fun _ i => v i / v a
  replace mem (i) : v i / v a ∈ A := mem () a i
  refine ⟨fun i => s (v i / v a), Function.ne_iff.2 ⟨a, by simp [ha, hs.map_one]⟩, h.mono fun σ ⟨c, hc⟩ => ?_⟩
  replace hc (i) : ∑ j, ρ σ i j • (v j / v a) = c * (v i / v a) := by
    simpa [mulVec, dotProduct, Finset.sum_div, mul_div_assoc, Algebra.smul_def] using congr($hc i / v a)
  have : c ∈ A := by
    simpa only [hc, div_self ha, mul_one] using A.sum_mem (t := .univ) fun j _ => A.smul_mem (mem j) (ρ σ a j)
  exact ⟨s c, funext fun i => by simpa [mulVec, dotProduct, hs.map_mul c this _ (mem i)] using congrArg s (hc i)⟩

variable (hR : IsInflation ι R ρ)
include hR

theorem HasEventuallyStableLine.of_inflation (h : HasEventuallyStableLine (decomposition ι) R) : HasEventuallyStableLine (localGalois p) ρ := by
  refine .of_map (K := ℂ_[p]) (h.imp fun v hv => ⟨hv.1, ?_⟩)
  filter_upwards [eventually_of_decomposition hv.2, localGalois_le_globalGalois hR] with σ ⟨σ', above, h⟩ eq
  rwa [← eq σ' above]

theorem HasLineOrHyperplane.of_inflation (h : HasLineOrHyperplane (decomposition ι) R) :
    HasLineOrHyperplane (localGalois p) ρ :=
  h.imp (.of_inflation hR) (.of_inflation (hR.mono fun _ eq σ' above => congrArg transpose (eq σ' above)))

theorem isFull_inflation (h : IsFull (globalGalois _) ρ) : IsFull numberGalois R := by
  refine fun U traceless stable => isFull_map h U traceless ?_
  filter_upwards [eventually_of_numberGalois ι stable, hR] with σ ⟨σ', above, h⟩ eq
  rwa [← eq σ' above]

theorem isLinked_of_inflation (hW : IsInflation ι W ω) (h : IsLinked numberGalois R W) :
    IsLinked (globalGalois _) ρ ω := by
  refine isLinked_of_map (K := ℂ_[p]) (h.imp fun f hf => ?_)
  filter_upwards [eventually_of_numberGalois ι hf, hR, hW] with σ ⟨σ', above, h⟩ eq eq'
  rwa [← eq σ' above, ← eq' σ' above]

theorem hasHodgeTateWeight_inflation (h : HasWeight ρ w) : HasHodgeTateWeight ι R w := by
  refine h.imp fun v hv => ⟨hv.1, ?_⟩
  filter_upwards [eventually_of_localGalois ι (hv.2.and (localGalois_le_globalGalois hR)),
    mem_inf_of_left (mem_principal_self _)] with σ' ⟨σ, above, h, eq⟩ isLocal
  rw [eq σ' above, cyclotomic, ← AnabelianReciprocityLaw.Weights.Embedding.cyclotomicCharacter_eq _ fun z => (above z).symm]
  exact h _ (AddMonoidHomClass.isometry_of_norm _ fun z => (isLocal (ι.symm z)).trans (by simp))
    fun z => (congrArg ι (above z)).trans (apply_embedding ι _)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
