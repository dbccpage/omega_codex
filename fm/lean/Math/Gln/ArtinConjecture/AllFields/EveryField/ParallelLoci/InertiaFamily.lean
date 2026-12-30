import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble Gal RankInduction₂ LocalAtP
variable {p : ℕ} [hp : Fact p.Prime] (D : Setting p)

theorem nonempty_num : Nonempty (Sh.Num D.K) := by
  have e := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := D.K.G) D.fixed_K
  generalize D.K.G.map (toAbsoluteGalois p).toMonoidHom = H at e
  have o : IsOpen (H : Set GQ) := ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous fun g => ⟨ofAbsGaloisRat p g, by apply toAbsGaloisRat_ofAbsGaloisRat⟩).isOpen_preimage.1
    (show IsOpen (H.comap (toAbsoluteGalois p).toMonoidHom : Set (𝔾 p)) by rw [e]; exact D.K.K.isOpen)
  obtain ⟨K, rfl⟩ : ∃ K : IntermediateField ℚ Qb, K.fixingSubgroup = H := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite K).1 o
  have : NumberField K := ⟨⟩
  exact ⟨.of K (OpenSubgroup.toSubgroup_injective e.symm)⟩

theorem exists_inertia (v : WildPrime D.K) : ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ D.K.ε g.1 ≠ 1 := by
  have u : IsUnit (1 + p : ℤ_[p]) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-p : ℤ_[p]) fun h => PadicInt.p_nonunit ((IsUnit.neg_iff _).1 h)
  obtain ⟨x, m, e⟩ := ArtinSoluble.exists_mem_I_eps_eq (w := v.1.place) v.2 u.unit
  obtain ⟨n, pos, -, k⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := D.K.G) Subgroup.index_ne_zero_of_finite x
  refine ⟨⟨⟨_, k⟩, v.1.place.I_le_D (pow_mem m n)⟩, pow_mem m n, fun h : eps p (x ^ n) = 1 => ?_⟩
  rw [map_pow, e, Units.ext_iff, Units.val_pow_eq_pow_val, u.unit_spec, Units.val_one] at h
  have : (1 + p) ^ n = 1 := mod_cast h
  simp [hp.out.ne_zero, pos.ne'] at this

theorem exists_slice : ∃ (γ : WildPrime D.K → 𝔾 p) (g : ∀ v : WildPrime D.K, Dec v.1), ∀ v,
    (g v).1.1 * carry D v = carry D v * γ (base D v) ∧ (g v).1.1 ∈ v.1.place.I ∧ D.K.ε (g v).1 ≠ 1 := by
  choose γ i ne using exists_inertia D
  choose g e using fun v => Lo.pull_onto (v := v) (γ _)
  refine ⟨fun v => (γ v).1.1, g, fun v => ⟨Lo.pull_iff.1 (e v), ?_, by rw [← Lo.pull_ε, e]; exact ne _⟩⟩
  have := i (base D v)
  rwa [← e, Lo.pull_val, ← Place.mem_I_smul, (open LocalAtP.Lo in carry_spec v).2] at this

end ArtinAllFields.EF.ParallelLoci
