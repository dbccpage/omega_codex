import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SimpleExtensions

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial Classical

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

abbrev closedSimpleExtension (L0 : Subfield CC) (x0 : CC) : Subfield CC :=
  (Subfield.closure ((L0 : Set CC) ∪ {x0})).topologicalClosure

theorem L0_le (L0 : Subfield CC) (x0 : CC) : L0 ≤ closedSimpleExtension L0 x0 := fun _ ha =>
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ha))

theorem mem_closedSimpleExtension_self (L0 : Subfield CC) (x0 : CC) : x0 ∈ closedSimpleExtension L0 x0 :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr rfl))

def nearIdentityAuts (L0 : Subfield CC) (x0 : CC) (ε : ℝ) : Set (CC ≃+* CC) :=
  {τ | (∀ c, ‖τ c‖ = ‖c‖) ∧ (∀ a ∈ L0, τ a = a) ∧
    ∀ a ∈ closedSimpleExtension L0 x0, ‖a‖ ≤ 1 → ‖τ a - a‖ ≤ ε}

theorem trans_mem_nearIdentityAuts {L0 : Subfield CC} {x0 : CC} {ε : ℝ} {τ g : CC ≃+* CC}
    (hτ : τ ∈ nearIdentityAuts L0 x0 ε) (hg : g ∈ nearIdentityAuts L0 x0 ε) : g.trans τ ∈ nearIdentityAuts L0 x0 ε := by
  refine ⟨fun c => by rw [RingEquiv.trans_apply, hτ.1, hg.1],
    fun a ha => by rw [RingEquiv.trans_apply, hg.2.1 a ha, hτ.2.1 a ha], fun a ha ha1 => ?_⟩
  rw [RingEquiv.trans_apply]
  have h1 : τ (g a) - a = τ (g a - a) + (τ a - a) := by rw [map_sub]; ring
  rw [h1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hτ.2.2 a ha ha1))
  rw [hτ.1]; exact hg.2.2 a ha ha1

theorem G_of_fix {L0 : Subfield CC} {x0 : CC} {ε : ℝ} (hε : 0 ≤ ε) (σ : CC ≃+* CC)
    (hσn : ∀ c, ‖σ c‖ = ‖c‖) (hσ : ∀ a ∈ closedSimpleExtension L0 x0, σ a = a) : σ ∈ nearIdentityAuts L0 x0 ε :=
  ⟨hσn, fun a ha => hσ a (L0_le L0 x0 ha), fun a ha _ => by
    rw [hσ a ha, sub_self, norm_zero]; exact hε⟩

def nearIdentityRootOrbit (L0 : Subfield CC) (x0 : CC) (ε : ℝ) (f : Polynomial CC) : Finset CC :=
  f.roots.toFinset.filter (fun β => ∃ g ∈ nearIdentityAuts L0 x0 ε, g x0 = β)

theorem mem_nearIdentityRootOrbit {L0 : Subfield CC} {x0 : CC} {ε : ℝ} {f : Polynomial CC} (hf0 : f ≠ 0)
    (β : CC) : β ∈ nearIdentityRootOrbit L0 x0 ε f ↔ f.eval β = 0 ∧ ∃ g ∈ nearIdentityAuts L0 x0 ε, g x0 = β := by
  rw [nearIdentityRootOrbit, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]

theorem map_mem_nearIdentityRootOrbit {L0 : Subfield CC} {x0 : CC} {ε : ℝ} {f : Polynomial CC} (hf0 : f ≠ 0)
    (hfc : ∀ n, f.coeff n ∈ L0) {τ : CC ≃+* CC} (hτ : τ ∈ nearIdentityAuts L0 x0 ε) (β : CC)
    (hβ : β ∈ nearIdentityRootOrbit L0 x0 ε f) : τ β ∈ nearIdentityRootOrbit L0 x0 ε f := by
  rw [mem_nearIdentityRootOrbit hf0] at hβ ⊢
  obtain ⟨hβ0, g, hg, rfl⟩ := hβ
  exact ⟨eval_ringEquiv_root_eq_zero τ f (fun n => hτ.2.1 _ (hfc n)) _ hβ0, g.trans τ, trans_mem_nearIdentityAuts hτ hg, rfl⟩

def nearIdentityOrbitPoly (L0 : Subfield CC) (x0 : CC) (ε : ℝ) (f : Polynomial CC) : Polynomial CC :=
  ∏ β ∈ nearIdentityRootOrbit L0 x0 ε f, (X - C β)

theorem P_coeff_fix {L0 : Subfield CC} {x0 : CC} {ε : ℝ} {f : Polynomial CC} (hf0 : f ≠ 0)
    (hfc : ∀ n, f.coeff n ∈ L0) {τ : CC ≃+* CC} (hτ : τ ∈ nearIdentityAuts L0 x0 ε) (n : ℕ) :
    τ ((nearIdentityOrbitPoly L0 x0 ε f).coeff n) = (nearIdentityOrbitPoly L0 x0 ε f).coeff n := by
  have himg : (nearIdentityRootOrbit L0 x0 ε f).image τ = nearIdentityRootOrbit L0 x0 ε f :=
    Finset.eq_of_subset_of_card_le (fun b hb => by
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hb
        exact map_mem_nearIdentityRootOrbit hf0 hfc hτ β hβ)
      (by rw [Finset.card_image_of_injective _ τ.injective])
  have hmap : (nearIdentityOrbitPoly L0 x0 ε f).map (τ : CC →+* CC) = nearIdentityOrbitPoly L0 x0 ε f := by
    rw [nearIdentityOrbitPoly, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => τ.injective h)]
    rfl
  have := congrArg (fun q => q.coeff n) hmap
  simp only [coeff_map] at this
  exact this

theorem exists_aut_of_nearIdentityOrbitPoly_eval_eq_zero {L0 : Subfield CC} {x0 : CC} {ε : ℝ} {f : Polynomial CC} (z : CC)
    (hz : (nearIdentityOrbitPoly L0 x0 ε f).eval z = 0) : ∃ g ∈ nearIdentityAuts L0 x0 ε, g x0 = z := by
  rw [nearIdentityOrbitPoly, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨β, hβ, h0⟩ := hz
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
  rw [h0]
  exact (Finset.mem_filter.1 hβ).2

theorem P_coeff_mem {L0 : Subfield CC} {x0 : CC} {ε : ℝ} (hε : 0 ≤ ε) {f : Polynomial CC}
    (hf0 : f ≠ 0) (hfc : ∀ n, f.coeff n ∈ L0) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hd : closure {s : CC | isAlgebraicOverSubfield L0 s} = Set.univ) (n : ℕ) :
    (nearIdentityOrbitPoly L0 x0 ε f).coeff n ∈ closedSimpleExtension L0 x0 :=
  mem_of_fixed_by_isometric_aut (closedSimpleExtension L0 x0) (Subfield.isClosed_topologicalClosure _) hp
    (dense_isAlgebraic_of_le L0 _ (L0_le L0 x0) hd) _
    (fun σ hσn hσ => P_coeff_fix hf0 hfc (G_of_fix hε σ hσn hσ) n)

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
