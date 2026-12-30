import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem exists_conj_action_mulAut {p : ℕ} [Fact p.Prime] {G P E : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P] [Pf P]
    [Group E] [TopologicalSpace E] [Pf E] {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} (M : MarkedFreeProPExtension χ s P E) :
    ∃ κ : E →* MulAut P, (∀ e q, M.j (κ e q) = e * M.j q * e⁻¹) ∧ (∀ e, Continuous (κ e)) ∧ ∀ q, κ (M.j q) = MulAut.conj q := by
  have h0 : ∀ e q, ∃ r, M.j r = e * M.j q * e⁻¹ := fun e q => (M.ex _).1 (by
    have : M.π (M.j q) = 1 := (M.ex _).2 ⟨q, rfl⟩
    simp [this])
  choose k hk using h0
  let κ : E →* MulAut P := MonoidHom.mk' (fun e =>
    { toFun := k e
      invFun := k e⁻¹
      left_inv := fun q => M.inj (by simp [hk, mul_assoc])
      right_inv := fun q => M.inj (by simp [hk, mul_assoc])
      map_mul' := fun q r => M.inj (by simp [hk, mul_assoc]) })
    (fun a b => MulEquiv.ext fun q => M.inj (by
      change M.j (k (a * b) q) = M.j (k a (k b q))
      simp [hk, mul_assoc]))
  refine ⟨κ, hk, fun e => ?_, fun q => MulEquiv.ext fun r => M.inj ?_⟩
  · have hj := (M.j.continuous_toFun.isClosedEmbedding M.inj).isEmbedding
    rw [hj.continuous_iff]
    have : (M.j.toFun ∘ κ e) = fun q => e * M.j q * e⁻¹ := funext fun q => hk e q
    rw [this]
    fun_prop
  · change M.j (k _ r) = _
    simp [hk]

theorem profinite_extension_lemma_of_lemmas : AutomorphismNormalisation → NormalisedAutomorphismLemma → NormalisedAutomorphismSubgroup → ProfiniteExtensionLemma := by
  intro hNM hBI hBS p _ G P E _ _ _ _ _ _ _ _ _ n χ s M A U hχ hx hy _ hK
  obtain ⟨κ, hκ, hc, hq⟩ := exists_conj_action_mulAut M
  have hu : ∀ e e' f f', M.π e = M.π e' → A.IsNormalisedAutomorphism (κ e, χ (M.π e)) f → A.IsNormalisedAutomorphism (κ e', χ (M.π e')) f' → e = e' ∧ f = f' := by
    intro e e' f f' h h1 h2
    obtain ⟨q, hq'⟩ := (M.ex (e' * e⁻¹)).1 (by simp [h])
    have he : e' = M.j q * e := by simp [hq']
    rw [← h] at h2
    rw [he, map_mul κ, hq] at h2
    obtain ⟨h3, h4⟩ := hBI p P A _ _ q f f' h1 h2
    exact ⟨by simp [he, h3], h4⟩
  have hex : ∀ g : U, ∃ e f, M.π e = g ∧ A.IsNormalisedAutomorphism (κ e, χ (M.π e)) f := by
    intro g
    obtain ⟨e, he⟩ := M.surj g
    have hg : M.π e ∈ (U : Set G) := by rw [he]; exact g.2
    obtain ⟨q0, h0⟩ := hK e hg 0 (Or.inl rfl)
    obtain ⟨q1, h1⟩ := hK e hg 1 (Or.inr rfl)
    rw [← hκ] at h0 h1
    obtain ⟨q, f, h⟩ := hNM p P A (κ e) (χ (M.π e)) (hc e)
      (isConj_iff.2 ⟨q0, by rw [hx]; exact (M.inj h0).symm⟩) (isConj_iff.2 ⟨q1, by rw [hy]; exact (M.inj h1).symm⟩)
    have : M.π (M.j q * e) = M.π e := by
      have : M.π (M.j q) = 1 := (M.ex _).2 ⟨q, rfl⟩
      simp [this]
    refine ⟨M.j q * e, f, this.trans he, ?_⟩
    rwa [this, map_mul κ, hq]
  choose d f hd hf using hex
  have hm : ∀ g h, d (g * h) = d g * d h := fun g h => by
    refine (hu (d (g * h)) (d g * d h) _ (κ (d g) (f h) * f g) (by simp [hd]) (hf _) ?_).1
    have := (hBS p P A).2.1 _ _ _ _ (hf g) (hf h)
    simpa [Prod.mk_mul_mk] using this
  refine ⟨d, (κ.comp (MonoidHom.mk' d hm)).prod (χ.comp U.subtype), f, ?_, fun g => ⟨hd g, rfl, ?_, fun q => (hκ _ _).symm⟩⟩
  · have hS : IsClosed {z : E × P | A.IsNormalisedAutomorphism (κ z.1, χ (M.π z.1)) z.2} := by
      have : {z : E × P | A.IsNormalisedAutomorphism (κ z.1, χ (M.π z.1)) z.2} = {z | A.ex z.2 = 1} ∩ ({z | A.ey z.2 = 1} ∩
          ((⋂ t, {z | z.1 * M.j (A.x (ofAdd t)) * z.1⁻¹ = M.j (A.x (ofAdd ((χ (M.π z.1) : ℤ_[p]) * t)))}) ∩
          ⋂ t, {z | z.1 * M.j (A.y (ofAdd t)) * z.1⁻¹ = M.j (z.2 * A.y (ofAdd ((χ (M.π z.1) : ℤ_[p]) * t)) * z.2⁻¹)})) := by
        ext z
        simp only [FreePair₂.IsNormalisedAutomorphism, hc, true_and, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, ← hκ, M.inj.eq_iff]
      rw [this]
      have h1 : Continuous fun z : E × P => (χ (M.π z.1) : ℤ_[p]) :=
        Units.continuous_val.comp (hχ.comp (M.π.continuous_toFun.comp continuous_fst))
      refine (isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_iInter fun t => isClosed_eq (by fun_prop) ?_).inter (isClosed_iInter fun t => isClosed_eq (by fun_prop) ?_)))
      · fun_prop
      · fun_prop
    rw [continuous_iff_isClosed]
    intro C hC
    have h2 := ((hS.inter (hC.preimage continuous_snd)).isCompact.image
      (f := fun z : E × P => M.π z.1) (by fun_prop)).isClosed.preimage (continuous_subtype_val (p := (· ∈ U)))
    convert h2 using 1
    ext g
    constructor
    · intro h
      exact ⟨(d g, f g), ⟨hf g, h⟩, hd g⟩
    · rintro ⟨z, ⟨h3, h4⟩, h5⟩
      have := (hu _ _ _ _ ((hd g).trans h5.symm) (hf g) h3).2
      change f g ∈ C
      rw [this]; exact h4
  · have := hf g
    rw [hd] at this
    exact this
end ProPGrothendieck.MeasureValuedCocycles
