import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Induction.FactorsOfInduction
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Induction.SumOfTwists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Induction.LanglandsConstant
noncomputable section
namespace ArtinSoluble.X.D10.InducedFactors
open ArtinSoluble.Z NumberField Filter

theorem exists_algebra {K K₁ : IntermediateField ℚ Qb} [NumberField K] [NumberField K₁] (le : K₁.fixingSubgroup ≤ K.fixingSubgroup) :
    ∃ _ : Algebra K K₁, IsScalarTower K K₁ Qb ∧ K₁.fixingSubgroup.relIndex K.fixingSubgroup = Module.finrank K K₁ ∧
      ((∀ g ∈ K.fixingSubgroup, ∀ h ∈ K₁.fixingSubgroup, g * h * g⁻¹ ∈ K₁.fixingSubgroup) → IsGalois K K₁) := by
  have fix := InfiniteGalois.fixedField_fixingSubgroup K₁
  have h : K ≤ K₁ := ((IntermediateField.le_iff_le _ _).2 le).trans fix.le
  let i := (IntermediateField.inclusion h).toAlgebra
  refine ⟨i, .of_algebraMap_eq' rfl, ?_, fun n => ?_⟩
  · have : IsScalarTower ℚ K K₁ := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have e := Subgroup.relIndex_mul_index le
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, ← IntermediateField.finrank_eq_fixingSubgroup_index, mul_comm] at e
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (e.trans (Module.finrank_mul_finrank ℚ K K₁).symm)
  have : Normal K K₁ := (IntermediateField.normal_iff_forall_map_le' (K := .extendScalars h)).2 <| by
    rintro σ _ ⟨x, hx, rfl⟩
    exact fix.le fun g => σ.symm_apply_eq.1 (n (σ.symm.restrictScalars ℚ) σ.symm.commutes g g.2 ⟨x, hx⟩)
  exact {}

theorem InductionHypotheses.sum (kit : InductionHypotheses) (ex : ArtinGalois.ZZ.Extra) {G G₁ : Subgroup GQ} (le : G₁ ≤ G) (tc : ∀ g, g * Qb.conj * g⁻¹ ∉ G) (v : QPlace) :
    ∃ u : ℂ, u ^ 4 = 1 ∧ ((∀ g ∈ G, ∀ h ∈ G₁, g * h * g⁻¹ ∈ G₁) → Odd (G₁.relIndex G) → u = 1) ∧
    ∀ (π π₁ : Form) (s : Finset QPlace), π.G = G → π₁.G = G₁ → Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v}) →
    ∀ (I : Type) [Fintype I] (π' : I → Form), (∀ i, (π' i).G = π.G) →
      (∀ᶠ v in almostAll, ∃ s : Finset QPlace, Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v}) ∧
        ∏ i, (π' i).euler ((π' i).pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (Polynomial.X ^ (resDeg π₁.G w / resDeg π.G w))) →
      ∑ i, (π' i).N = G₁.relIndex G * π₁.N ∧ (∀ g, ∀ k ∈ π₁.wt g, ∃ i, k ∈ (π' i).wt g) ∧
      ∏ i, (π' i).euler ((π' i).pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (Polynomial.X ^ (resDeg π₁.G w / resDeg π.G w)) ∧
      ∀ z, ∏ i, (π' i).gamma ((π' i).pl v) z = u ^ π₁.N * ∏ w ∈ s, π₁.gamma (π₁.pl w) z := by
  obtain n | ⟨K, K₁, _, _, rfl, rfl⟩ := em' (∃ K K₁ : IntermediateField ℚ Qb, NumberField K ∧ NumberField K₁ ∧ K.fixingSubgroup = G ∧ K₁.fixingSubgroup = G₁)
  · exact ⟨1, one_pow _, fun _ _ => rfl, fun π π₁ _ a b => (n ⟨_, _, π.numberField, π₁.numberField, a, b⟩).elim⟩
  obtain ⟨_, _, rk, gal⟩ := exists_algebra le
  obtain ⟨a, ε, r, L⟩ := ArtinGaloisProofs.InductionFunctionalEquation.llc.2.2.1
  have std (F : Type) [Field F] [NumberField F] : Std F := ⟨_, _, (ex.2.2.2.1.2.2 F).1.choose_spec, fun v => (ArtinGaloisProofs.InductionFunctionalEquation.llc.2.1.1 (LocalCorrespondence.lf v)).2.2.choose_spec⟩
  obtain ⟨u, u4, u1, hu⟩ := exists_lambda ex L (std K).std (std K₁).std (std K).frob (std K₁).frob (Main.LayerFamilies.pl K v)
  refine ⟨u, u4, fun n o => u1 (gal n) (rk ▸ o), fun π π₁ s e e₁ hs I _ π' e' h => ?_⟩
  have fld {π : Form} {K : IntermediateField ℚ Qb} (e : π.G = K.fixingSubgroup) : π.K = K := by
    simpa only [Form.G, InfiniteGalois.fixedField_fixingSubgroup] using congrArg IntermediateField.fixedField e
  have pf {v} {s : Finset QPlace} (h : Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v})) {M : Type} [CommMonoid M] (g : RamanujanSelberg.Pl K₁ → ℕ → M) :
      ∏ w ∈ s, g (Main.LayerFamilies.pl K₁ w) (resDeg π₁.G w / resDeg π.G w) = ∏ w ∈ ArtinGaloisProofs.InductionFunctionalEquation.fib (Main.LayerFamilies.pl K v), g w (w.asIdeal.inertiaDeg (𝓞 K)) := by
    obtain rfl := fld e
    obtain rfl := fld e₁
    exact prod_fib h g
  obtain ⟨N, N0, N1, N2, N3⟩ := exists_model kit.lent ex.2.2.1 L π₁ (fun g m => tc g (le (e₁.le m))) (fld e₁) (std K₁)
  choose M M0 M1 M2 M3 using fun i => exists_model kit.lent ex.2.2.1 L (π' i) (fun g m => tc g (e.le ((e' i).le m))) (fld ((e' i).trans e)) (std K)
  simp only [N0, N1, N2, N3, M0, M1, M2, M3] at h ⊢
  have j := (Fintype.equivFin I).symm
  simp only [← j.prod_comp, ← j.sum_comp, rk] at h ⊢
  obtain ⟨dim, wt, fin⟩ := kit.exact L (fun i => M (j i)) N (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.eventually_cofinite_of_almostAll₂ (Main.LayerFamilies.pl K) (fun _ => rfl)
    (h.mono fun v ⟨s, a, b⟩ => b.trans (pf a fun w n => (N.H w).comp (Polynomial.X ^ n))))
  refine ⟨dim, fun g k m => j.surjective.exists.2 ?_,
    (fin _).1.trans (pf hs fun w n => (N.H w).comp (Polynomial.X ^ n)).symm, fun z => ?_⟩
  · have := (wt _ · k m)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at this
    obtain rfl := fld e
    exact this (InfinitePlace.not_isReal_iff_isComplex.1 (mt InfinitePlace.isReal_mk_iff.1 (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.not_real (π := π) tc g)))
  · rw [pf hs fun w _ => N.γ w z]
    exact (fin _).2 u (fun φ θ i => hu φ θ i _ fun _ => ArtinGaloisProofs.InductionFunctionalEquation.mem_fib) z

theorem InductionHypotheses.exactM (kit : InductionHypotheses) : ArtinGalois.ZZ.ExactM := by
  intro ex _ _ _ well twEx _ _ p _ B iso G G₁ v le hE
  have tc (g) : g * Qb.conj * g⁻¹ ∉ G := fun h => B.imaginary (by simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm (hE h))
  obtain ⟨u, u4, u1, h⟩ := kit.sum ex le tc v
  refine ⟨u, u4, u1, ?_⟩
  rintro π π₁ s rfl rfl hs
  specialize h π π₁ s rfl rfl hs
  refine ⟨fun i => ?_, fun c I _ α π' card hα ne tw => ?_⟩
  · have := h Unit (fun _ => π) fun _ => rfl
    simp only [Fintype.prod_unique] at this
    exact ⟨(this i.frob).2.2.1, ∅, Set.countable_empty, fun z _ => (this i.frob).2.2.2 z⟩
  obtain ⟨dim, wt, a, b⟩ := h I π' (fun i => (tw i).field) (weak_induction_of_baseChange B.ι c card hα ne tw)
  have same (i g) : (π' i).wt g = π.wt g := by
    obtain ⟨t, -, -, -, fin, -⟩ := twEx p B iso π hE
    have := π₁.G.quotient_finite_of_isOpen (PadicHeckeCharacter.open_grp (K := π₁.K))
    obtain ⟨β, e, av, w⟩ := fin _ (hα i).1 ⟨_, π₁.G.index.factorial_pos, fun g m => by
      rw [← (hα i).2 _ (π₁.G.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite g fun _ => Nat.dvd_factorial)]
      induction π₁.G.index.factorial with
      | zero => rw [pow_zero, pow_zero, (hα i).1.one]
      | succ n ih => rw [pow_succ, pow_succ, (hα i).1.mul _ (pow_mem m n) _ m, ih]⟩
    obtain ⟨ρ, t, k⟩ := t β _ e av
    rw [(well.2.2.2 ρ _ 1 (fun g h => tc g (t.field.le h)) (PartialLFunctionIdentity.isConj t (tw i) ⟨by simp, by simp⟩ (by simp))).1, mul_one, k g 0 (by simp [w])]
    simp
  have n : π.N = π₁.N := by
    obtain ⟨k, m⟩ := Finset.card_pos.1 (π₁.f.pos.trans_eq (PartialLFunctionIdentity.card_wt π₁ 1).symm)
    have := (wt 1 k m).nonempty
    have e (i) : (π' i).N = π.N := by rw [← PartialLFunctionIdentity.card_wt _ 1, same, PartialLFunctionIdentity.card_wt]
    simpa [e, ← card] using dim
  exact ⟨fun g => Finset.eq_of_subset_of_card_le (fun k m => (wt g k m).elim fun i m => same i g ▸ m) (by rw [PartialLFunctionIdentity.card_wt, PartialLFunctionIdentity.card_wt, n]),
    a, ∅, Set.countable_empty, fun z _ => n ▸ b z⟩

end ArtinSoluble.X.D10.InducedFactors
