import Gln.GaussianModel.Corollaries.Primes.Main
import Gln.GaussianModel.Corollaries.SatoTate.WeylCriterion

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory Matrix ComplexConjugate
open GaussianFoundations.Ideles (Place)
open SteinbergRankThree.Full.Input (Mean)

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} {Λ : Labels K E}

namespace SatoTateLaw₂

variable {T : Type} [Group T] [TopologicalSpace T] {φ : Λ.group →ₜ* T}

theorem mean_moment {n : ℕ} (G : Subgroup (unitaryGroup (Fin n) ℂ)) (j l : ℕ) :
    letI f (g : G) := g.1.1.trace ^ l * conj g.1.1.trace ^ j
    ∃ d, Automorphic.IsChar d f ∧
      Mean f (Set.finrank ℂ {T : Matrix (Fin l → Fin n) (Fin j → Fin n) ℂ | ∀ g ∈ G, T * tensorPower j g.1 = tensorPower l g.1 * T}) := by
  have (j : ℕ) : ∃ σ : G →* Matrix _ _ ℂ, ∀ g, σ g = tensorPower j g.1.1 :=
    ⟨(Forms.tensorPower j).comp ((Submonoid.subtype _).comp G.subtype), fun _ => rfl⟩
  choose σ value using this
  have inv j g : σ j g⁻¹ = (σ j g)ᴴ := by ext; simp [value, tensorPower]
  have trace j g : (σ j g).trace = g.1.1.trace ^ j := by simp [value, tensorPower, Matrix.trace, Fintype.sum_pow]
  have char j := Automorphic.isChar_trace (σ j)
    (continuous_matrix fun a b => by
      simp only [value, tensorPower, of_apply]
      exact continuous_finsetProd _ fun i _ => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem ..)
    fun g => mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose, ← inv, ← map_mul, inv_mul_cancel, map_one])
  obtain ⟨V, mem, mean⟩ := SteinbergRankThree.Full.Input.mean_mul (inv l) (inv j)
  refine ⟨_, ((char l).mul (char j).star).of_eq rfl fun g => by simp [trace], ?_⟩
  simp only [trace, map_pow] at mean
  convert mean using 2
  refine finrank_eq fun M => (mem M).trans (Subtype.forall.trans (forall₂_congr fun g m => ?_))
  rw [← value j ⟨g, m⟩, ← value l ⟨g, m⟩]
  exact ⟨fun e => by simpa [Matrix.mul_assoc, ← map_mul] using congr($e.symm * σ j ⟨g, m⟩), fun e => by simp [← e, Matrix.mul_assoc, ← map_mul]⟩

variable (flow : ∀ (u : Λ.group) (t : ℝ), u = Z.real t → φ u = 1)
include flow

theorem sharp_of_surjective [Integers.Large L] (onto : Function.Surjective φ) {g : Place E → T}
    (h : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ φ u = g v) : Sharp g := fun d f m char mean => by
  obtain ⟨σ, trace⟩ : ∃ σ : Rep T d, ∀ x, (σ x).1.trace = f x :=
    have ⟨σ, c, unitary, trace⟩ := char; ⟨⟨σ.codRestrict _ unitary, c.subtype_mk _⟩, trace⟩
  obtain ⟨ρ, value⟩ : ∃ ρ : Rep Λ.group d, ∀ u, ρ u = σ (φ u) := ⟨σ.comp φ, fun _ => rfl⟩
  have same : (fixed fun x => (σ x).1) = fixed fun u => (ρ u).1 := by simp only [fixed, value, onto.forall]
  obtain ⟨α, k⟩ := exists_corresponds ρ
  have := mean_rep σ
  rw [funext trace, same] at this
  rw [mean.unique this]
  refine sharp_congr (k.hasSharpMean fun u t e => by rw [value, flow u t e, map_one]) ?_
  filter_upwards [h, k] with v ⟨u, frob, e⟩ k
  rw [← k.2 u frob, ← trace_eq_sum_roots_charpoly, value, e, trace]

theorem compactSpace_range : CompactSpace φ.range := isCompact_iff_compactSpace.1 <| by
  convert ((Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedEmbedding_subtypeVal.isCompact_preimage Z.isCompact_ker).image φ.continuous
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) (Set.image_subset_range ..)
  refine ⟨⟨_, RayClassTheory.real_mem Λ.isOpen (-Z.pos u)⟩ * u, Z.pos_phase u, (map_mul φ ..).trans ?_⟩
  rw [flow _ _ rfl, one_mul]; rfl

theorem sharp [Integers.Large L] {g : Place E → φ.range} (h : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ φ u = g v) : Sharp g :=
  sharp_of_surjective (φ := ⟨φ.1.rangeRestrict, φ.continuous.subtype_mk _⟩) (fun u t e => Subtype.ext (flow u t e)) φ.1.rangeRestrict_surjective
    (h.mono fun _ ⟨u, frob, e⟩ => ⟨u, frob, Subtype.ext e⟩)

end SatoTateLaw₂

variable [Integers.Large L]

theorem Corresponds.isSatoTate {π : CuspFormAnyRank E} {ρ : Rep Λ.group π.n} (h : Corresponds Λ ρ π.params) (flow : ∀ (u : Λ.group) (t : ℝ), u = Z.real t → ρ u = 1) :
    IsSatoTate π ρ.range := by
  have compact := SatoTateLaw₂.compactSpace_range flow
  obtain ⟨g, sharp, e⟩ : ∃ g : Place E → ρ.range, SatoTateLaw₂.Sharp g ∧ ∀ᶠ v in cofinite, (g v).1.1.charpoly.roots = π.params v := by
    obtain ⟨u, frob⟩ := Λ.eventually_exists.choice
    exact ⟨fun v => ⟨_, u v, rfl⟩, SatoTateLaw₂.sharp flow (frob.mono fun _ f => ⟨_, f, rfl⟩), (h.and frob).mono fun _ h => h.1.2 _ h.2⟩
  refine ⟨compact, fun μ _ _ Φ c => ?_, fun j l => ?_⟩
  · refine SatoTateLaw₂.mean_congr (sharp.equidistributed.law μ (Φ ·.1.1.charpoly.roots) ((SatoTateLaw₂.continuous_roots c).comp continuous_subtype_val) fun x y => ?_)
      (e.mono fun _ => congrArg Φ)
    have : (x * y * x⁻¹).1.1.charpoly = (x⁻¹ * (x * y)).1.1.charpoly := charpoly_mul_comm ..
    simp only [this, inv_mul_cancel_left]
  · obtain ⟨d, char, mean⟩ := SatoTateLaw₂.mean_moment ρ.range j l
    have := SatoTateLaw₂.sharp_conj (sharp char mean)
    rw [Complex.conj_natCast] at this
    exact SatoTateLaw₂.sharp_congr this (e.mono fun v e => by simp [trace_eq_sum_roots_charpoly, e, mul_comm])

theorem equidistributed {k : ℕ} {π : Fin k → CuspFormAnyRank E} {M : Type} [Field M] [NumberField M] [Algebra E M] (φ : Λ.group →ₜ* LGroup π M)
    (flow : ∀ (u : Λ.group) (t : ℝ), u = Z.real t → (φ u).1 = 1) : CompactSpace φ.range ∧
    ∀ g : Place E → φ.range, (∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ φ u = g v) → Equidistributed g := by
  replace flow (u : Λ.group) (t : ℝ) (e : u = Z.real t) : φ u = 1 := Prod.ext (flow u t e) <| by
    let r (t : ℝ) : Λ.group := ⟨_, RayClassTheory.real_mem Λ.isOpen t⟩
    have : (φ (r t)).2 = (φ (r 0)).2 := PreconnectedSpace.constant inferInstance (φ.continuous.comp (Z.continuous_real.subtype_mk _)).snd
    rwa [show r 0 = 1 from Subtype.ext (by simp [r]), map_one, ← show u = r t from Subtype.ext e] at this
  have compact := SatoTateLaw₂.compactSpace_range flow
  exact ⟨compact, fun g h => (SatoTateLaw₂.sharp flow h).equidistributed⟩

end ModelCorollaries.Statement
