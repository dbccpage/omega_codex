import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Coefficients
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Global
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Coinvariants
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Zeta

namespace ArtinSoluble.C.Mix
open Z PadicHodge Zeta Zeta.Flip PowerSeries
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T : Set (Place p)}

theorem Frame.exists_zeta {𝒜} (rich : Aux.Rich K 𝒜) {star : Bool} (h : IsFlip t star) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup)
    (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ ArtinSoluble.eps p g - 1) (fr : Frame t K) (z : P.Roots p) :
    ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E) (u : _) (T₀ : _), (∃ Q, Aux.IsAux K (pPlaces p) 𝒜 Q ∧ T₀ = pPlaces p ∪ Q) ∧
      ∀ (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W],
        (∀ c : ℕ → Rec.CompletedUnramifiedIntegers p E, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b)) → fr.HasZeta z W u T₀ := by
  have le : fixedGrp K ≤ t.k := fun x h => by simpa using hK _ h
  obtain ⟨mem, all, -⟩ := Join.frame_spec (fr := fr) (star := star) fixed (Join.good h) le
  obtain ⟨L, E, _, u, hL, hu, gl⟩ := exists_global h (Join.isOpen_fixed fixed) le (fun a ha => by
      rw [Join.cyc_eq, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap']
      exact (PadicInt.norm_lt_one_iff_dvd _).2 (mu _ ha)) (Join.MixedPrime.g (fr := fr)) mem (fun v hv => by
      obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.1 (all.ge hv)
      exact ⟨i, ⟨a, ha, rfl⟩, fun j ⟨b, hb, e⟩ => Join.MixedPrime.inj fixed j i ⟨_, mul_mem (inv_mem ha) hb, by rw [mul_smul, e, inv_smul_smul]⟩⟩) z
  obtain ⟨u, T₀, isAux, k⟩ := Join.hasZeta rich h hK fixed z hL hu gl
  obtain ⟨F, _, l1, l2⟩ : ∃ F : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] F ∧ E ≤ F ∧ ∀ i, (L i).K ≤ F :=
    ⟨E ⊔ ⨆ i, (L i).K, inferInstance, le_sup_left, iSup_le_iff.1 le_sup_right⟩
  exact ⟨F, ‹_›, u, T₀, isAux, fun W _ _ _ _ _ _ _ hW => k W (fun c => hW fun m => ⟨c m, Join.completedUnramifiedIntegers_mono l1 (c m).2⟩)
    fun i c hc => (hW fun _ => ⟨c, Join.completedUnramifiedIntegers_mono (l2 i) hc⟩).imp fun _ h => h.unique (.const c)⟩

theorem exists_coefficientRing_ultrapower (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra ℤ_[p] W) (_ : Algebra W (𝕌 p)), Coef p W ∧
      ∀ c : ℕ → Rec.CompletedUnramifiedIntegers p E, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b) := by
  obtain ⟨W, a, b, c, d, h, -, -, k, -⟩ := exists_coef_wi' E
  exact ⟨W, a, b, c, d, h, k⟩

end ArtinSoluble.C.Mix
