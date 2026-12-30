import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.GaloisCharOfHecke

theorem padicInt_exists_open_subgroup_subset (p : ℕ) [Fact p.Prime] {s : Set (Multiplicative ℤ_[p])} (hs : s ∈ 𝓝 (1 : Multiplicative ℤ_[p])) :
    ∃ B : Subgroup (Multiplicative ℤ_[p]), IsOpen (B : Set (Multiplicative ℤ_[p])) ∧
      (B : Set (Multiplicative ℤ_[p])) ⊆ s := by
  have hs' : s ∈ 𝓝 (0 : ℤ_[p]) := hs
  obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1 hs'
  refine ⟨{ carrier := {a | ‖Multiplicative.toAdd a‖ < ε}
            mul_mem' := fun {a b} ha hb => ?_
            one_mem' := ?_
            inv_mem' := fun {a} ha => ?_ }, ?_, fun a ha => he (mem_ball_zero_iff.2 ha)⟩
  · show ‖Multiplicative.toAdd a + Multiplicative.toAdd b‖ < ε
    exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt ha hb)
  · show ‖(0 : ℤ_[p])‖ < ε
    simpa using e0
  · show ‖-Multiplicative.toAdd a‖ < ε
    rw [norm_neg]; exact ha
  · have : IsOpen {a : ℤ_[p] | ‖a‖ < ε} := isOpen_lt continuous_norm continuous_const
    exact this

variable {M : Type} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]

theorem gal_of_hecke' (hsm : ∀ s ∈ 𝓝 (1 : M), ∃ B : Subgroup M, IsOpen (B : Set M) ∧ (B : Set M) ⊆ s)
    {k : Fld} [NumberField k] [IsCMField k] (μ : IdeleGroup₄ k →* M) (h : Continuous μ)
    (h1 : ∀ u, μ (principalIdele₄ k u) = 1) (h2 : ∀ x, μ (x, 1) = 1) :
    ∃ θ : Gal k →* M, Continuous θ ∧ hecke k θ = μ := by
  obtain ⟨C, c1, c2⟩ := cpt_cov (k := k)
  have key : ∀ s ∈ 𝓝 (1 : M), ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ a (g : Gal k), globalArtinMap₂ k a = toAb g → (g : G) ∈ Gal N → (μ a)⁻¹ ∈ s := fun s hs => by
    obtain ⟨B, b1, b2⟩ := hsm s hs
    let W := B.comap μ
    have o : IsOpen (W : Set (IdeleGroup₄ k)) := b1.preimage h
    have := QuotientGroup.discreteTopology o
    have : Finite (IdeleGroup₄ k ⧸ W) := Set.finite_univ_iff.1
      ((c1.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q _ => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨c, hc', u, x, rfl⟩ := c2 a
        exact ⟨c, hc', QuotientGroup.eq.2 (by simp [W, h1, h2])⟩)
    obtain ⟨χ, N, hN, e1, -, e2, -⟩ := exists_gal (k := k) (A := IdeleGroup₄ k ⧸ W) (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil)
      (QuotientGroup.mk' W) ((QuotientGroup.ker_mk' W).symm ▸ o)
      fun u => (QuotientGroup.eq_one_iff (N := W) (principalIdele₄ k u)).2 (by simp [W, h1])
    refine ⟨N, hN, fun a g e hg => b2 (inv_mem ?_)⟩
    have := e2 a g e
    rw [e1 g hg, inv_one] at this
    exact (QuotientGroup.eq_one_iff (N := W) a).1 this
  have k1 : ∀ a b, globalArtinMap₂ k a = globalArtinMap₂ k b → μ a = μ b := fun a b e => by
    by_contra hn
    obtain ⟨N, -, hN⟩ := key {(μ a)⁻¹ * μ b}ᶜ (isOpen_compl_singleton.mem_nhds
      fun e => hn (inv_mul_eq_one.1 (Eq.symm e)))
    exact hN (b⁻¹ * a) 1 (by simp [e, toAb_one]) (one_mem _) (by simp)
  choose a ha using phi_surj (k := k) ClassFieldsTheory.classFieldTheory_of_reciprocity
  refine ⟨MonoidHom.mk' (fun g => (μ (a g))⁻¹) fun s t => ?_, continuous_of_continuousAt_one _ fun s hs => ?_,
    hecke_eq fun b g eb => ?_⟩
  · rw [← mul_inv, ← map_mul, k1 _ (a s * a t) (by rw [map_mul, ha, ha, ha]; rfl)]
  · rw [map_one] at hs
    obtain ⟨N, _, hN⟩ := key s hs
    exact Filter.mem_map.2 (mem_of_superset (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds
      (one_mem (Gal N))) fun g hg => hN _ g (ha g) hg)
  · exact (k1 _ _ (eb.trans (ha g).symm)).trans (inv_inv _).symm

end ArtinGaloisProofs.GaloisCharOfHecke
