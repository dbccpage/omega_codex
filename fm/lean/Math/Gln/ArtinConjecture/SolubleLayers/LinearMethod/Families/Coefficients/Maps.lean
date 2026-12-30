import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
noncomputable section
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] (B : Base p) {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)}
  [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup T)]

section
variable (a : 𝔾 p) (h : ∀ x ∈ L₁.toSubgroup, a * x * a⁻¹ ∈ L.toSubgroup) (k : ∀ w, a • w ∈ S → w ∈ T)

theorem ell_conj (g) : ((edge B L S).ℓ (Cl.conj a h k g)).toAdd = B.sign a • ((edge B L₁ T).ℓ g).toAdd := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
  change (B.ellOn _ (toCl _ S ⟨_, h g g.2⟩)).toAdd = _
  simp [Base.HasEll.ellOn_apply, B.ell_conj]

theorem isHom_conj : (edge B L₁ T).IsHom (edge B L S) (Cl.conj a h k) := 
  ⟨show (⨆ w ∈ pPlaces p, (w.I.subgroupOf L₁.toSubgroup).map (toCl L₁.toSubgroup T).toMonoidHom) ≤ (edge B L S).D.comap (Cl.conj a h k).toMonoidHom from
    iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g (m : g.1 ∈ w.I) => Subgroup.mem_iSup_of_mem (a • w)
      (Subgroup.mem_iSup_of_mem (show a • w ∈ pPlaces p by simpa [pPlaces] using hw)
        ⟨⟨_, h g g.2⟩, Place.mem_I_smul.2 (by simpa [mul_assoc] using m), rfl⟩),
    fun g _ => by rw [← toAdd_eq_zero, ell_conj, smul_eq_zero_iff_eq, toAdd_eq_zero]⟩
theorem isHom_conj_inv : (edge B L₁ T).IsHom (edge B L S) (Cl.conj a h k)⁻¹ := 
  ⟨fun g m => inv_mem ((isHom_conj B a h k).mem g m), fun g m => by
    rw [← (isHom_conj B a h k).ker g m, ← inv_eq_one (a := (edge B L S).ℓ (Cl.conj a h k g)), ← map_inv]; rfl⟩
end

theorem isHom_map (h : L₁ ≤ L) (k : S ⊆ T) : (edge B L₁ T).IsHom (edge B L S) (Cl.map (K := L.toSubgroup) h k) := isHom_conj B 1 _ _

abbrev down {A A₁ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing A₁] [IsLocalRing A₁]
    (h : L₁ ≤ L) (k : S ⊆ T) (j : A₁ →+* A) [IsLocalHom j] : (edge B L₁ T).𝔸 A₁ →+* (edge B L S).𝔸 A := Edge.map (isHom_map B h k) j

end ArtinSoluble.L.Fam
