import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
theorem exists_continuousMulEquiv_of_bijective_compact {X Y : Type} [Group X] [TopologicalSpace X] [CompactSpace X] [Group Y] [TopologicalSpace Y] [T2Space Y] (f : X →* Y)
    (hc : Continuous f) (hb : Function.Bijective f) : ∃ θ : X ≃ₜ* Y, ∀ x, θ x = f x :=
  ⟨{ MulEquiv.ofBijective f hb with
      continuous_toFun := hc
      continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc).continuous_symm }, fun _ => rfl⟩
section
variable {p : ℕ} [Fact p.Prime] {G P E P' E' : Type} [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))}
omit [Pf G] [Pf E] in
theorem eq_one_of_pi_eq_one_of_centralizes (hF : FreePairExistence) (hC : FreePairCentralizer) (M : MarkedFreeProPExtension χ s P E) (z : E) (h1 : M.π z = 1) (h : ∀ q, z * M.j q * z⁻¹ = M.j q) : z = 1 := by
  obtain ⟨z, rfl⟩ := (M.ex z).1 h1
  obtain ⟨A, -, -⟩ := hF p P _ _ M.free
  have hc (q : P) : Commute z q := by
    apply M.inj
    rw [map_mul, map_mul]
    exact mul_inv_eq_iff_eq_mul.1 (h q)
  obtain ⟨t, ht⟩ := (hC p P A).1 z (hc _)
  obtain ⟨t', ht'⟩ := (hC p P A).2 z (hc _)
  have : t = 1 := by rw [← A.xx t, ← ht, ht', A.xy]
  rw [ht, this, map_one, map_one]
omit [Pf G] [Pf E] [Pf P] in
theorem pi_j_eq_one (M : MarkedFreeProPExtension χ s P E) (q : P) : M.π (M.j q) = 1 := (M.ex _).2 ⟨q, rfl⟩
omit [Pf G] [Pf E] [Pf P] in
theorem exists_conj_inclusion_eq_inclusion (M : MarkedFreeProPExtension χ s P E) (e : E) (q : P) : ∃ r, e * M.j q * e⁻¹ = M.j r := by
  obtain ⟨r, hr⟩ := (M.ex (e * M.j q * e⁻¹)).1 (by simp [pi_j_eq_one])
  exact ⟨r, hr.symm⟩
theorem exists_extension_equiv_of_kernel_equiv (hF : FreePairExistence) (hC : FreePairCentralizer) (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (α : P ≃ₜ* P') (h : Eqv M M' l ⊤ α) :
    ∃ Θ : E ≃ₜ* E', (∀ e, M'.π (Θ e) = M.π e) ∧ ∀ q, Θ (M.j q) = M'.j (α q) := by
  let Γ : Subgroup (E × E') :=
    { carrier := {z | M'.π z.2 = M.π z.1 ∧ ∀ q, ∃ r, z.1 * M.j q * z.1⁻¹ = M.j r ∧ z.2 * M'.j (α q) * z.2⁻¹ = M'.j (α r)}
      one_mem' := ⟨by simp, fun q => ⟨q, by simp, by simp⟩⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨by simp [ha, hb], fun q => ?_⟩
        obtain ⟨r, h1, h2⟩ := hb' q
        obtain ⟨r', h3, h4⟩ := ha' r
        refine ⟨r', ?_, ?_⟩
        · rw [← h3, ← h1]; simp [mul_assoc]
        · rw [← h4, ← h2]; simp [mul_assoc]
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨by simp [ha], fun q => ?_⟩
        obtain ⟨r, h1⟩ := exists_conj_inclusion_eq_inclusion M a.1⁻¹ q
        obtain ⟨r', h3, h4⟩ := ha' r
        have : r' = q := M.inj (by rw [← h3, ← h1]; simp [mul_assoc])
        subst this
        refine ⟨r, h1, ?_⟩
        rw [← h4]; simp [mul_assoc] }
  have hcl : IsClosed (Γ : Set (E × E')) := by
    refine IsClosed.inter (isClosed_eq (f := fun z : E × E' => M'.π z.2) (g := fun z => M.π z.1) (by fun_prop) (by fun_prop)) ?_
    change IsClosed {z : E × E' | ∀ q, _}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun q => ?_
    have h1 : IsClosed (Set.range fun r => (M.j r, M'.j (α r))) := (isCompact_range (by fun_prop)).isClosed
    have h2 := h1.preimage (f := fun z : E × E' => (z.1 * M.j q * z.1⁻¹, z.2 * M'.j (α q) * z.2⁻¹)) (by fun_prop)
    convert h2 using 1
    ext z
    simp [eq_comm]
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hcl.isCompact
  have hj (q : P) : (M.j q, M'.j (α q)) ∈ Γ := ⟨by simp [pi_j_eq_one], fun r => ⟨q * r * q⁻¹, by simp, by simp⟩⟩
  have hs (e : E) : ∃ e', (e, e') ∈ Γ := by
    obtain ⟨e', h1, h2⟩ := h.2 e trivial
    refine ⟨e', h1, fun q => ?_⟩
    obtain ⟨r, hr⟩ := exists_conj_inclusion_eq_inclusion M e q
    exact ⟨r, hr, h2 q r hr⟩
  obtain ⟨a, ha⟩ := exists_continuousMulEquiv_of_bijective_compact ((MonoidHom.fst E E').comp Γ.subtype) (continuous_fst.comp continuous_subtype_val) ⟨by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨e, e'⟩, h1, h2⟩ h3
    obtain rfl : e = 1 := h3
    have : e' = 1 := eq_one_of_pi_eq_one_of_centralizes hF hC M' e' (by simpa using h1) fun q => by
      obtain ⟨r, h4, h5⟩ := h2 (α.symm q)
      obtain rfl : α.symm q = r := M.inj (by simpa using h4)
      simpa using h5
    subst this
    rfl, fun e => by
    obtain ⟨e', h'⟩ := hs e
    exact ⟨⟨_, h'⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := exists_continuousMulEquiv_of_bijective_compact ((MonoidHom.snd E E').comp Γ.subtype) (continuous_snd.comp continuous_subtype_val) ⟨by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨e, e'⟩, h1, h2⟩ h3
    obtain rfl : e' = 1 := h3
    have : e = 1 := eq_one_of_pi_eq_one_of_centralizes hF hC M e (by simpa using h1.symm) fun q => by
      obtain ⟨r, h4, h5⟩ := h2 q
      obtain rfl : q = r := α.injective (M'.inj (by simpa using h5))
      exact h4
    subst this
    rfl, fun e' => by
    obtain ⟨e, he⟩ := M.surj (M'.π e')
    obtain ⟨e'', h'⟩ := hs e
    have h1 : M'.π e'' = M.π e := h'.1
    obtain ⟨q, hq⟩ := (M'.ex (e' * e''⁻¹)).1 (by simp [h1, he])
    refine ⟨⟨_, mul_mem (hj (α.symm q)) h'⟩, ?_⟩
    simp [hq]⟩
  refine ⟨a.symm.trans b, fun e => ?_, fun q => ?_⟩
  · obtain ⟨z, rfl⟩ := a.surjective e
    have : (a.symm.trans b) (a z) = b z := by simp
    rw [this, ha, hb]
    exact z.2.1
  · have : (a.symm.trans b) (a ⟨_, hj q⟩) = b ⟨_, hj q⟩ := by simp
    rw [ha, hb] at this
    exact this
omit [Pf G] in
theorem exists_kernel_equiv_of_extension_aut (M : MarkedFreeProPExtension χ s P E) (Ψ : E ≃ₜ* E) (h : ∀ e, M.π (Ψ e) = M.π e) : ∃ β : P ≃ₜ* P, ∀ q, M.j (β q) = Ψ (M.j q) := by
  choose f hf using fun q => (M.ex (Ψ (M.j q))).1 (by rw [h, pi_j_eq_one])
  have hi := (M.j.continuous_toFun.isClosedEmbedding M.inj).isInducing
  obtain ⟨β, hβ⟩ := exists_continuousMulEquiv_of_bijective_compact (MonoidHom.mk' f fun a b => M.inj (by simp [hf]))
    (by
      rw [hi.continuous_iff]
      have : Continuous fun q => Ψ (M.j q) := by fun_prop
      exact this.congr fun q => (hf q).symm)
    ⟨fun a b hab => M.inj (Ψ.injective (by rw [← hf, ← hf]; exact congrArg M.j hab)), fun r => by
      obtain ⟨q, hq⟩ := (M.ex (Ψ.symm (M.j r))).1 (by rw [← h]; simp [pi_j_eq_one])
      exact ⟨q, M.inj ((hf q).trans (by simp [hq]))⟩⟩
  exact ⟨β, fun q => by rw [hβ]; exact hf q⟩
end

theorem extension_pair_comparison_of_lemmas : FreePairExistence → FreePairCentralizer → ProPExtensionFiltrationProperty → ExtensionPairComparison := by
  intro hF hC hR p _ G P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' l α ⟨g, hg⟩ h
  obtain ⟨Θ, h1, h2⟩ := exists_extension_equiv_of_kernel_equiv hF hC M M' l α h
  refine ⟨Θ, ⟨h1, fun i => ?_⟩, fun Θ' ⟨h3, h4⟩ => ?_⟩
  · obtain ⟨q, hq⟩ := isConj_iff.1 (h.1 i)
    exact ⟨q, by rw [h2, hq]⟩
  · let Ψ := Θ'.trans Θ.symm
    have hΨ (e : E) : Θ (Ψ e) = Θ' e := by simp [Ψ]
    have h5 (e : E) : M.π (Ψ e) = M.π e := by rw [← h1, hΨ, h3]
    obtain ⟨β, hβ⟩ := exists_kernel_equiv_of_extension_aut M Ψ h5
    obtain ⟨q, hq⟩ := hR p G P E n χ s M ⊤ β ⟨g, trivial, hg⟩ ⟨fun i => by
      obtain ⟨q, hq⟩ := h4 i
      rw [← hΨ, ← hβ, h2] at hq
      have h6 := (h.1 i).symm.trans (isConj_iff.2 ⟨q, (M'.inj hq).symm⟩)
      obtain ⟨c, hc⟩ := isConj_iff.1 h6
      exact isConj_iff.2 ⟨α.symm c, α.injective (by simpa using hc)⟩, fun e _ => ⟨Ψ e, h5 e, fun q r hr => by
        rw [hβ, hβ, ← hr]; simp⟩⟩
    refine ⟨α q, fun e => ?_⟩
    have : (M.j q * e * (M.j q)⁻¹)⁻¹ * Ψ e = 1 := eq_one_of_pi_eq_one_of_centralizes hF hC M _ (by simp [h5, pi_j_eq_one]) fun r => by
      obtain ⟨r, rfl⟩ := β.surjective r
      obtain ⟨r', hr⟩ := exists_conj_inclusion_eq_inclusion M e r
      have h7 : Ψ e * M.j (β r) * (Ψ e)⁻¹ = M.j (β r') := by rw [hβ, hβ, ← hr]; simp
      have h8 : ∀ a b c : E, a⁻¹ * b * c * (a⁻¹ * b)⁻¹ = a⁻¹ * (b * c * b⁻¹) * a := fun a b c => by group
      rw [h8, h7, hq, hq, map_mul, map_mul, map_mul, map_mul, ← hr, map_inv]
      group
    rw [← hΨ, ← inv_mul_eq_one.1 this, ← h2]
    simp
end ProPGrothendieck.MeasureValuedCocycles
