import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TruncatedHomology
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.Torus
namespace ArtinAllFields.Tr.IsFunctions
open ArtinSoluble Iwasawa IsLocalRing

variable {p j : ℕ} [Fact p.Prime] {W R Γ : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [IsAdicComplete (maximalIdeal W) W] [PComplete p W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {φ : W →+* R}
  {L : Set Γ} {E : ModuleCat.{0} (Iwasawa W Γ)}

theorem kills (hE : IsFunctions φ L E) (hφ : IsTrunc φ p j) (I : Ideal (Iwasawa W Γ)) (i : ℕ) :
    Kills (fun m => I ⊔ augIdeal W L ⊔ maximalIdeal _ ^ m) (tor E I i) := by
  obtain ⟨e, M⟩ := IwasawaLayers.exists_model hE
  simpa only [sup_assoc] using IwasawaLayers.kills_tor (fun _ _ h => sup_le_sup_left (Ideal.pow_le_pow_right h) _) (M.kills hφ hφ.irreducible.maximalIdeal_eq) I i

theorem artinian (hE : IsFunctions φ L E) (hφ : IsTrunc φ p j) (I : Ideal (Iwasawa W Γ)) (i : ℕ) :
    IsArtinian (Iwasawa W Γ) (tor E I i) :=
  let ⟨_, M⟩ := IwasawaLayers.exists_model hE; have := M.artinian hφ hφ.irreducible.maximalIdeal_eq; IwasawaLayers.artinian_tor I i

theorem coregular (hE : IsFunctions φ L E) (hφ : IsTrunc φ p j) (I : Ideal (Iwasawa W Γ)) {r : ℕ} {u : Fin r → Γ} (hu : IsFreeFamily p u)
    (hL : augIdeal W L = augIdeal W (Set.range u)) (f : List (Iwasawa W Γ))
    (reg : RingTheory.Sequence.IsRegular (Iwasawa W Γ ⧸ I) ((p : Iwasawa W Γ) ^ j :: List.ofFn (fun i => of W (u i) - 1) ++ f))
    (fin : maximalIdeal _ ≤ (I ⊔ augIdeal W L ⊔ Ideal.ofList f ⊔ Ideal.span {(p : Iwasawa W Γ) ^ j}).radical) :
    ∃ d, (∀ i, i ≠ d → Subsingleton (tor E I i)) ∧
      Coregular f (tor E I d) (.of _ (Iwasawa W Γ ⧸ I ⊔ augIdeal W L ⊔ Ideal.ofList f ⊔ Ideal.span {(p : Iwasawa W Γ) ^ j})) := by
  obtain ⟨e, M⟩ := IwasawaLayers.exists_model hE
  have s := IwasawaLayers.seq_append.1 (IwasawaLayers.seq_iff.1 (isRegular_of_perm reg List.perm_append_comm).1)
  refine IwasawaLayers.coregular_tor s.1 (fun a m => M.nil hφ hφ.irreducible.maximalIdeal_eq fun h => reg.top_ne_smul ?_)
    fun C h => M.pure hφ (fun g => fin (IwasawaLayers.of_mem_max g)) ?_
  · rw [Ideal.eq_top_of_isUnit_mem (Ideal.ofList _) (Ideal.subset_span (List.mem_append_right _ m)) h, Submodule.top_smul]
  have nz := algebraMap_mem_nonZeroDivisors (G := Γ) (mem_nonZeroDivisors_of_ne_zero hφ.irreducible.ne_zero)
  rw [map_natCast] at nz
  have := (h.congr (Submodule.quotEquivOfEqBot ⊥ rfl).symm).seq s.2 ⟨(pow_mem nz j).1, by rw [bot_sup_eq]; exact IwasawaLayers.seq_free hφ hu⟩
  rw [Ideal.ofList_cons, IwasawaLayers.ofList_aug, ← hL, bot_sup_eq] at this
  rwa [sup_right_comm I, sup_assoc, sup_comm (augIdeal W L)]

end ArtinAllFields.Tr.IsFunctions
