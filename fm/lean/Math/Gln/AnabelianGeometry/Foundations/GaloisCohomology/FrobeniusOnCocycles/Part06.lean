import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart06
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem ie : InertiaGroupAt s = InertiaGroupOfValuation.ValuationInertiaSubgroup₂ s := (InertiaGroupOfValuation.ValuationInertiaSubgroup₂ s).closure_eq
theorem mem_inertiaGroupAt_iff : g ∈ InertiaGroupAt s ↔ InertAt g s := by rw [ie]; rfl
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.f6_holds : F6 := by
  intro l p _ ka K _ _ _ hB H s hH hs
  have := chp hB
  obtain ⟨hp, hlp, _, _, hK⟩ := hB
  have := Fact.mk hp
  have hl : l.Prime := Fact.out
  have hlv : s.valuation (l : Cl K) = 1 := by
    have h1 : (l : ZMod p) ≠ 0 := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1
      ((ZMod.natCast_eq_zero_iff l p).1 h)).symm
    refine InertiaGroupOfValuation.root_val (N := p - 1) (by have := hp.two_le; omega) ?_
    simpa using congrArg (ZMod.castHom (dvd_refl p) (Cl K)) (ZMod.pow_card_sub_one_eq_one h1)
  obtain ⟨t, ht, hv⟩ := exists_uniformizer_valuation_zpow hK s hs
  obtain ⟨P, τ, hP, hτ, -, hQ, hm, hS⟩ := Structure₂.str hl hlv t ht hv H hH
  rw [← ie] at hP hτ hS
  have cl : IsClosed ((H ⊓ InertiaGroupAt s : Subgroup _) : Set (GK K)) := by
    convert (H.isClosed_of_isOpen hH).inter (isClosed_iInter fun x => isClosed_setOf_galois_apply₂ x fun y => (y ∈ s ↔ x ∈ s) ∧ (x ∈ s → s.valuation (y - x) < 1))
    ext g; simp [mem_inertiaGroupAt_iff, InertAt, forall_and]
  have cj : ∀ g ∈ H, ∀ n, Fr p g s n → ∀ i ∈ H ⊓ InertiaGroupAt s, g * i * g⁻¹ ∈ H ⊓ InertiaGroupAt s := fun g hg n h i hi =>
    ⟨H.mul_mem (H.mul_mem hg hi.1) (H.inv_mem hg), mem_inertiaGroupAt_iff.2 (by simpa [act_iff.2 h.2.1] using inert_conj g (mem_inertiaGroupAt_iff.1 hi.2))⟩
  generalize H ⊓ InertiaGroupAt s = I at *
  let A : (GK K → PadicAlgClosure₃ l) → Prop := fun φ => ContinuousOn φ I ∧ ∀ g ∈ I, ∀ h ∈ I, φ (g * h) = φ g + φ h
  have a1 : ∀ φ, A φ → φ 1 = 0 := fun φ h => by simpa using h.2 1 I.one_mem 1 I.one_mem
  have a2 : ∀ φ, A φ → ∀ g ∈ I, ∀ m : ℕ, φ (g ^ m) = m * φ g := fun φ h g hg m => by
    induction m with
    | zero => simp [a1 φ h]
    | succ m ih => rw [pow_succ, h.2 _ (I.pow_mem hg m) _ hg, ih]; push_cast; ring
  have a3 : ∀ φ, A φ → ∀ g ∈ P, φ g = 0 := fun φ h g hg => by
    by_contra q
    have := (h.1 1 I.one_mem).norm.tendsto.eventually (gt_mem_nhds (show ‖φ 1‖ < ‖φ g‖ by rw [a1 φ h, norm_zero]; exact norm_pos_iff.2 q))
    obtain ⟨m, m1, m2⟩ := hm g hg _ (eventually_nhdsWithin_iff.1 this)
    have e := m2 (I.pow_mem (hP hg) m)
    have := TopologicallyUnipotent.geom (l := l) 1 (by simp) m m1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    rw [a2 φ h g (hP hg), norm_mul, this, one_mul] at e
    exact lt_irrefl _ e
  have a4 : ∀ φ, A φ → φ τ = 0 → ∀ g ∈ I, φ g = 0 := fun φ h h0 g hg => (hS
    ⟨⟨⟨(I : Set _) ∩ φ ⁻¹' {0}, fun {a b} ha hb => ⟨I.mul_mem ha.1 hb.1, by rw [Set.mem_preimage, h.2 a ha.1 b hb.1, ha.2, hb.2]; simp⟩⟩, I.one_mem, a1 φ h⟩,
      fun {a} ha => ⟨I.inv_mem ha.1, by
        have := h.2 a ha.1 _ (I.inv_mem ha.1)
        rw [mul_inv_cancel, a1 φ h, ha.2, zero_add] at this; exact this.symm⟩⟩
    (h.1.preimage_isClosed_of_isClosed cl isClosed_singleton) (fun a ha => ⟨hP ha, a3 φ h a ha⟩) ⟨hτ, h0⟩ hg).2
  have a5 : ∀ φ ψ c, A φ → A ψ → φ τ = c * ψ τ → ∀ g ∈ I, φ g = c * ψ g := fun φ ψ c h h' e g hg => sub_eq_zero.1
    (a4 (fun g => φ g - c * ψ g) ⟨h.1.sub (continuousOn_const.mul h'.1), fun a ha b hb => by
      simp only [h.2 a ha b hb, h'.2 a ha b hb]; ring⟩ (sub_eq_zero.2 e) g hg)
  refine ⟨epsilon fun t => A t ∧ t τ ≠ 0, fun φ h1 h2 => ⟨?_, fun g hg n h => a5 (fun i => φ (g * i * g⁻¹)) φ _
    ⟨h1.comp (by fun_prop) (cj g hg n h), fun a ha b hb => ?_⟩ ⟨h1, h2⟩ ?_⟩⟩
  · by_cases q : φ τ = 0
    · exact ⟨0, fun g hg => by rw [a4 φ ⟨h1, h2⟩ q g hg, zero_mul]⟩
    · have := epsilon_spec (p := fun t => A t ∧ t τ ≠ 0) ⟨φ, ⟨h1, h2⟩, q⟩
      exact ⟨_, a5 _ _ _ ⟨h1, h2⟩ this.1 (div_mul_cancel₀ _ this.2).symm⟩
  · rw [← h2 _ (cj g hg n h a ha) _ (cj g hg n h b hb)]; simp [mul_assoc]
  · have k := hQ g hg p n h
    have := h2 _ (I.pow_mem hτ (p ^ n)) _ (hP k)
    rwa [mul_inv_cancel_left, a3 φ ⟨h1, h2⟩ _ k, add_zero, a2 φ ⟨h1, h2⟩ _ hτ, Nat.cast_pow] at this
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart06
