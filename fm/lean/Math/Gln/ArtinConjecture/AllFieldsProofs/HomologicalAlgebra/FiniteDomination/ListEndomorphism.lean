import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

open ArtinSoluble.L.Op.FiniteDomination

namespace ArtinAllFieldsLemmas.DominationListEndomorphism

theorem exists_retract {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G) (hι : Function.Injective ι) :
    ∃ r : G → Γ, ∀ (γ : Γ) (g : G), r (ι γ * g) = γ * r g := by
  let rep : G → G := fun g => (Quotient.mk (QuotientGroup.rightRel ι.range) g).out
  have inv (γ : Γ) (g : G) : rep (ι γ * g) = rep g :=
    congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨γ⁻¹, by simp⟩))
  have mem (g : G) : ∃ δ, ι δ = g * (rep g)⁻¹ :=
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel ι.range) g)
  choose r hr using mem
  exact ⟨r, fun γ g => hι (by rw [map_mul, hr, hr, inv, mul_assoc])⟩

theorem exists_bound {G 𝒜 : Type} [Group G] [MulAction G 𝒜] (D : Dominated G 𝒜) :
    ∃ L : ℕ, ∀ (a : 𝒜) (s : List G), L < s.length → D.P a s = 0 := by
  obtain ⟨L, hL⟩ := (D.fin.image fun q => q.1.length).bddAbove
  refine ⟨L, fun a s hs => Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem ?_)⟩
  intro t ht
  obtain ⟨⟨γ, hγ⟩, hl⟩ := D.mem a s ht
  have hb := hL ⟨_, hγ, rfl⟩
  simp only [List.length_map] at hb
  omega

def endo {G Γ : Type} (f : List G → Ch G) (i : Γ → G) (r : G → Γ) : Ch Γ →ₗ[ℤ] Ch Γ :=
  mp r ∘ₗ ex f ∘ₗ mp i

theorem listEndo_apply_basis {G Γ : Type} (f : List G → Ch G) (i : Γ → G) (r : G → Γ) (s : List Γ) :
    endo f i r (dl s) = mp r (f (s.map i)) := by
  simp [endo]

theorem endo_bd {G Γ : Type} (f : List G → Ch G) (hf : ∀ s, bd (f s) = ArtinSoluble.Z.K.cob f s) (i : Γ → G)
    (r : G → Γ) (z : Ch Γ) : bd (endo f i r z) = endo f i r (bd z) := by
  simp only [endo, LinearMap.comp_apply, bd_mp, bd_ex hf]

end ArtinAllFieldsLemmas.DominationListEndomorphism

open ArtinAllFieldsLemmas.DominationListEndomorphism in
theorem ArtinAllFieldsProofs.Dim.domList_holds : ArtinAllFieldsProofs.Dim.DomList := by
  unfold ArtinAllFieldsProofs.Dim.DomList
  intro G 𝒜 Γ _ _ _ D a ι hι ha
  obtain ⟨r, hr⟩ := exists_retract ι hι
  obtain ⟨L, hL⟩ := exists_bound D
  refine ⟨L, endo (D.P a) ι r, fun γ z => ?_, ?_, endo_bd _ (D.bd_eq a) ι r, fun s => ?_, fun s hs => ?_⟩
  · refine listChain_linearMap_ext (endo (D.P a) ι r ∘ₗ mp (γ * ·)) (mp (γ * ·) ∘ₗ endo (D.P a) ι r) (fun s => ?_) z
    have hs : (s.map (γ * ·)).map ι = (s.map ι).map (ι γ * ·) := by
      simp [Function.comp_def]
    simp only [LinearMap.comp_apply, map_delta₂, listEndo_apply_basis, hs]
    conv_lhs => rw [← ha γ, D.eqv]
    simp only [mp_mp, hr]
  · simp [listEndo_apply_basis, D.nil]
  · rw [listEndo_apply_basis]
    exact ex_mem (D.mem a (s.map ι)) fun t _ hl => delta_mem_span trivial (by simpa using hl)
  · rw [listEndo_apply_basis, hL a _ (by simpa using hs), map_zero]

end
