import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8c_cheb
open ArtinSoluble Filter Topology

theorem chebotarev_exists_frobenius_large_char (N' : FrobeniusInertiaGalois₂.Fld) [FiniteDimensional ℚ N']
    (nm : ∀ g h : FrobeniusInertiaGalois₂.G, h ∈ FrobeniusInertiaGalois₂.Gal N' → g * h * g⁻¹ ∈ FrobeniusInertiaGalois₂.Gal N') (g : GQ) (n : ℕ) :
    ∃ v : QPlace, n < v.char ∧ ∃ φ, v.IsFrob φ ∧ φ⁻¹ * g ∈ FrobeniusInertiaGalois₂.Gal N' := by
  have hbot : g⁻¹ ∈ CharactersWithLocalConditions.Gal ⊥ := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.fixingSubgroup_bot]; trivial
  obtain ⟨P, hP, hoff, -, φ, hφ, hg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N' inferInstance
    ⟨bot_le, fun a _ h hh => nm a h hh⟩ g⁻¹ hbot ((Finset.range (n + 1)).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  let v : QPlace := ⟨P, hP⟩
  refine ⟨v, ?_, φ⁻¹, QPlace.isFrob_iff_isFrob_ideal_inv.2 (by rw [inv_inv]; exact hφ), ?_⟩
  · by_contra h
    exact hoff v.char (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), QPlace.char_prime v⟩)
      (QPlace.char_mem v)
  · have h1 := nm g⁻¹ _ (inv_mem hg)
    simpa [mul_assoc] using h1

theorem chebotarev_exists_unramified_place_open_subgroup {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) (g : GQ) (n : ℕ) :
    ∃ v : QPlace, n < v.char ∧ (∀ w : QPlace, w.char = v.char → w.I ≤ U) ∧
      ∀ φ, v.IsFrob φ → φ⁻¹ * g ∈ U := by
  obtain ⟨b, hb⟩ := QPlace.exists_ram_bound hU
  obtain ⟨N, hN, rfl⟩ := GQ.exists_field hU
  haveI := hN
  obtain ⟨N', fd, le, nm⟩ := FrobeniusInertiaGalois₂.exists_normal N
  haveI := fd
  obtain ⟨v, hv, φ, hφ, h⟩ := chebotarev_exists_frobenius_large_char N' nm g (n + b)
  refine ⟨v, by omega, fun w hw => hb w (by omega), fun ψ hψ => ?_⟩
  simpa [mul_assoc] using mul_mem (hb v (by omega) (hψ.isFrob_iff.1 hφ)) (FrobeniusInertiaGalois₂.Gal_anti le h)

theorem cheb_seq {p : ℕ} (g : 𝔾 p) {𝓕 : Set (LimitField p)} (h𝓕 : 𝓕.Countable) (b : ℕ → ℕ) :
    ∃ (v : ℕ → QPlace) (s : ℕ → GQ), (∀ m, b m < (v m).char) ∧ (∀ m, (v m).IsFrob (s m)) ∧
      ∀ K ∈ 𝓕, ∃ M : GaloisSeq p, M.field ≤ K ∧ (Place.ofSeq p v).I ≤ M.field ∧
        (ofSeq p s)⁻¹ * g ∈ M.field := by
  obtain ⟨K, hK⟩ := Set.countable_iff_exists_subset_range.1 h𝓕
  choose M hM using fun i => Cheb.exists_le (K i)
  obtain ⟨t, ht⟩ := Cheb.approx_countable g M
  choose v hb hI hF using fun m => chebotarev_exists_unramified_place_open_subgroup (U := ⨅ i : Fin m, (M i).U m)
    (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => (M i).isOpen m) (t m) (b m)
  choose s hs using fun m => (v m).exists_isFrob
  refine ⟨v, s, hb, hs, fun L hL => ?_⟩
  obtain ⟨i, rfl⟩ := hK hL
  have hle : ∀ᶠ m in NatHyperfilter, ⨅ j : Fin m, (M j).U m ≤ (M i).U m :=
    (Cheb.ae_ge (i + 1)).mono fun m hm => iInf_le (fun j : Fin m => (M j).U m) ⟨i, hm⟩
  refine ⟨M i, hM i, ?_, ?_⟩
  · rw [Place.I_ofSeq]; exact Cheb.limSub_le (hle.mono fun m hm => (hI m _ rfl).trans hm)
  · simpa [mul_assoc] using mul_mem (((M i).ofSeq_mem_field (s⁻¹ * t)).2
      (hle.mono fun m hm => hm (hF m _ (hs m)))) (ht i)

end ArtinGaloisProofs.F8c_cheb
