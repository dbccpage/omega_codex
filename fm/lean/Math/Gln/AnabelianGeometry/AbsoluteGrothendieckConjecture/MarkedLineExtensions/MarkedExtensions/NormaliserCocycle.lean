import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.ProfiniteNormalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.Hilbert90

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {n : ℕ} {x : Fin n → E} {M : ℕ+} {la : E → ZMod M}

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem ker_of_eq {e e' : E} (h : pr e = pr e') : e * e'⁻¹ ∈ pr.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

theorem nz_zero (hm : Mark pr x) (hl : IsCharacterModOn pr.ker M la) {i : Fin n} (hi : la (x i) = 0) {e e' : E}
    (he : e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i) : Set E)) (he' : e' ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i) : Set E))
    (h : pr e = pr e') : la (e * e'⁻¹) = 0 :=
  hm.nrm M i _ (ker_of_eq h) (by rw [sup_bot_eq]; exact mul_mem he (inv_mem he')) la hl hi

theorem exists_normaliser_cocycle_root [CharZero k] [CompactSpace E] (hm : Mark pr x) (hl : IsCharacterModOn pr.ker M la) {i l : Fin n}
    (hi : la (x i) = 0) (hl0 : la (x l) = 0) {ζ : Kb k} (hζ : IsPrimitiveRoot ζ (M : ℕ)) :
    ∃ r : Kb k, r ≠ 0 ∧ ∀ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i) : Set E),
      ∀ e' ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x l) : Set E), pr e = pr e' → pr e r = ζ ^ (la (e * e'⁻¹)).val * r := by
  choose s hs hs' using fun σ : AbsGaloisGroup₂ k => hm.onto σ i
  choose t ht ht' using fun σ : AbsGaloisGroup₂ k => hm.onto σ l
  let c : AbsGaloisGroup₂ k → ZMod M := fun σ => la (s σ * (t σ)⁻¹)
  have hc : ∀ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i) : Set E), ∀ e' ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x l) : Set E),
      pr e = pr e' → la (e * e'⁻¹) = c (pr e) := by
    intro e he e' he' h
    have a1 : pr e = pr (s (pr e)) := (hs' _).symm
    have a2 : pr (s (pr e)) = pr (t (pr e)) := by rw [hs', ht']
    have a3 : pr (t (pr e)) = pr e' := by rw [ht', h]
    have e1 : e * e'⁻¹ = (e * (s (pr e))⁻¹) * (s (pr e) * (t (pr e))⁻¹) * (t (pr e) * e'⁻¹) := by group
    rw [e1, hl.2 _ (mul_mem (ker_of_eq a1) (ker_of_eq a2)) _ (ker_of_eq a3),
      hl.2 _ (ker_of_eq a1) _ (ker_of_eq a2), nz_zero hm hl hi he (hs _) a1,
      nz_zero hm hl hl0 (ht _) he' a3, zero_add, add_zero]
  have hst : ∀ σ : AbsGaloisGroup₂ k, pr (s σ) = pr (t σ) := fun σ => by rw [hs', ht']
  have hz : ∀ a : ℕ, ζ ^ (a : ZMod M).val = ζ ^ a := fun a => by
    rw [ZMod.val_natCast, hζ.eq_orderOf, pow_mod_orderOf]
  have hco : ∀ σ τ : AbsGaloisGroup₂ k, ζ ^ (c (σ * τ)).val = ζ ^ (c σ).val * σ (ζ ^ (c τ).val) := by
    intro σ τ
    obtain ⟨a, ha⟩ := gr_chi σ M
    have h1 := hc _ (mul_mem (hs σ) (hs τ)) _ (mul_mem (ht σ) (ht τ)) (by rw [map_mul, map_mul, hst, hst])
    have e1 : s σ * s τ * (t σ * t τ)⁻¹ = (s σ * (s τ * (t τ)⁻¹) * (s σ)⁻¹) * (s σ * (t σ)⁻¹) := by group
    rw [map_mul, hs', hs', e1,
      hl.2 _ ((MonoidHom.normal_ker pr).conj_mem _ (ker_of_eq (hst τ)) _) _ (ker_of_eq (hst σ)),
      gr_conj hm hl (a := a) (by rw [hs']; exact ha) (ker_of_eq (hst τ))] at h1
    have h2 : c (σ * τ) = (((c σ).val + a * (c τ).val : ℕ) : ZMod M) := by
      rw [← h1]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]
    rw [h2, hz, map_pow, ha ζ hζ.pow_eq_one, pow_add, pow_mul]
  have hT : T2Space (AbsGaloisGroup₂ k) := krullTopology_t2
  let S : Set (E × E) := (Prod.fst ⁻¹' (Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i) : Set E) : Subgroup E) ∩
    Prod.snd ⁻¹' (Subgroup.normalizer (ClosedCyclicSubgroup₂ (x l) : Set E) : Subgroup E)) ∩
    (fun p : E × E => p.1 * p.2⁻¹) ⁻¹' (Subtype.val '' {u : pr.ker | la u = 0}ᶜ)
  have hS : IsClosed S :=
    (((nz_closed (isClosed_closedCyclic _)).preimage continuous_fst).inter
      ((nz_closed (isClosed_closedCyclic _)).preimage continuous_snd)).inter
      (((ker_closed hm.cont).isClosedMap_subtype_val _
        (hl.1.isOpen_fiber 0).isClosed_compl).preimage (by fun_prop))
  have hK : IsClosed ((fun p : E × E => pr p.1) '' S) :=
    (hS.isCompact.image (hm.cont.comp continuous_fst)).isClosed
  have hmem : ∀ σ : AbsGaloisGroup₂ k, σ ∈ ((fun p : E × E => pr p.1) '' S)ᶜ ↔ c σ = 0 := by
    intro σ
    refine ⟨fun h => by_contra fun h0 => h ⟨(s σ, t σ), ⟨⟨hs σ, ht σ⟩, ⟨_, ker_of_eq (hst σ)⟩, h0, rfl⟩, hs' σ⟩,
      ?_⟩
    rintro h0 ⟨⟨e, e'⟩, ⟨⟨he, he'⟩, u, hu, hu'⟩, rfl⟩
    have hu2 : (u : E) = e * e'⁻¹ := hu'
    have h1 : pr e = pr e' := by
      have := MonoidHom.mem_ker.1 u.2
      rwa [hu2, map_mul, map_inv, mul_inv_eq_one] at this
    exact hu (by change la u = 0; rw [hu2, hc e he e' he' h1]; exact h0)
  have h1 : c 1 = 0 := by
    have := hc 1 (one_mem _) 1 (one_mem _) rfl
    rw [map_one, inv_one, mul_one, characterModOn_one hl] at this
    exact this.symm
  obtain ⟨L, hL, hL'⟩ := (krullTopology_mem_nhds_one_iff k (Kb k) _).1
    (hK.isOpen_compl.mem_nhds ((hmem 1).2 h1))
  obtain ⟨b, hb, hb'⟩ := AbsoluteGrothendieck.BirationalSectionLocalPoints.Km.hilbert90_of_trivial_on_fixingSubgroup L (fun σ => ζ ^ (c σ).val)
    (fun _ => pow_ne_zero _ (hζ.ne_zero M.ne_zero))
    (fun g hg => by rw [(hmem g).1 (hL' hg), ZMod.val_zero, pow_zero]) hco
  exact ⟨b, hb, fun e he e' he' h => by rw [hc e he e' he' h]; exact hb' _⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
