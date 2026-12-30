import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
noncomputable section
namespace ArtinSoluble.C.Mix
open Lines
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T : Set (Place p)} {w : Place p}

variable (B) in
theorem exists_base (hw : w ∈ pPlaces p) : ∃ g : 𝔾 p, w = g⁻¹ • B.place 1 := by
  obtain ⟨g, a, -, e⟩ := B.exists_place hw
  exact ⟨ofAbsGaloisRat p g * a⁻¹, by simp [mul_smul, ← B.place_mul, e]⟩

theorem base_mem_above {X : Set QPlace} {g : 𝔾 p} : g⁻¹ • B.place 1 ∈ above p X ↔ B.inducedPlace (toAbsoluteGalois p g) ∈ X := by
  refine ⟨fun ⟨u, hu, x, hx, e⟩ => ?_, fun h => ⟨_, h, g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g), by simp, ?_⟩⟩
  · rw [← inv_smul_eq_iff, ← mul_smul] at e
    simpa [← Place.toGQ_smul_eq_of_smul_ofQ_eq e, hx, ← B.inducedPlace_mul] using hu
  · rw [mul_smul, smul_left_cancel_iff, ← inv_smul_eq_iff, ← B.place_mul, one_mul]; rfl

theorem mixed_subset : above p t.mixed ⊆ above p t.conn := fun _ => Exists.imp fun _ h => ⟨h.1.1, h.2⟩

theorem conn_subset : above p t.conn ⊆ pPlaces p := fun _ ⟨_, hy, _, _, e⟩ => by
  obtain ⟨g, -, rfl⟩ := (B.placesOf_eq _).le hy
  exact e ▸ Place.smul_mem_pPlaces.2 (B.place_mem g)

variable (ht : t.Good) (hK : t.Over K)
include ht hK

theorem stable_conn : IsStable K (above p t.conn) := fun k hk w hw => by
  obtain ⟨g, rfl⟩ := exists_base B (conn_subset hw)
  obtain ⟨a, ha, e⟩ := (B.placesOf_eq _).le (base_mem_above.1 hw)
  rw [← mul_smul, ← inv_inv k, ← mul_inv_rev, base_mem_above]
  exact (B.placesOf_eq _).ge ⟨_, (ht.mul_mem a _ (hK _ (inv_mem hk))).2 ha, by simp only [map_mul, B.inducedPlace_mul, e]⟩

theorem stable_mixed : IsStable K (above p t.mixed) := fun k hk w hw => by
  have := stable_conn ht hK k hk w (mixed_subset hw)
  obtain ⟨g, rfl⟩ := exists_base B (conn_subset (mixed_subset hw))
  obtain ⟨a, ha, e⟩ := (B.placesOf_eq _).le (base_mem_above.1 hw).2
  rw [← mul_smul, ← inv_inv k, ← mul_inv_rev, base_mem_above] at this ⊢
  exact ⟨this, (B.placesOf_eq _).ge ⟨_, mt (ht.mul_mem a _ (hK _ (inv_mem hk))).1 ha, by simp only [map_mul, B.inducedPlace_mul, e]⟩⟩

theorem primeSet_etale (hT : IsLevel K T) : IsPrimeSet K (etale t T) := hT.diff (stable_conn ht hK)

end ArtinSoluble.C.Mix
