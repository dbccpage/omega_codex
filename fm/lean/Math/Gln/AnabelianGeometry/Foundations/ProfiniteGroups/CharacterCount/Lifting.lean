import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialCentre
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.Isomorphism
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.FreeGroupLifting

namespace PadicSections
namespace G

theorem cgLiftE_holds (l : ℕ) : CharacterLiftingOfFree l := by
  intro D hl hfr H hH χ c hc
  obtain ⟨d, hd1, hd, hHd⟩ := hfr
  have := CgLiftESub_compact H hH
  have hP : CgProL l H := proL_of_isOpen_subgroup hl D.proL H hH
  have htopH : (⊤ : Subgroup H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have htop : CgD l (⊤ : Subgroup H) (H.index * (d - 1) + 1) := by
    rw [CgLiftESubD_map, htopH]; exact hHd H hH
  have hK : ∀ K : Subgroup H, IsOpen (K : Set H) →
      CgD l K (K.index * (H.index * (d - 1) + 1 - 1) + 1) := by
    intro K hKo
    rw [CgLiftESubD_map]
    have hA : IsOpen ((K.map H.subtype : Subgroup D.E) : Set D.E) := by
      rw [Subgroup.coe_map]; exact hH.isOpenMap_subtype_val _ hKo
    have h1 := hHd _ hA
    rw [Subgroup.index_map_subtype] at h1
    have h2 : K.index * (H.index * (d - 1) + 1 - 1) + 1 = K.index * H.index * (d - 1) + 1 := by
      rw [Nat.add_sub_cancel, mul_assoc]
    rw [h2]; exact h1
  obtain ⟨x, hx⟩ := exists_family_separating_cgChar (l := l) (G := H) hl _ htop
  have hfree := freeOfSchreierCount_holds l H _ hl hP (by omega) htop hK x hx
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have : Fact l.Prime := ⟨hl⟩
  have hPg : IsPGroup l (Multiplicative (ZMod (l ^ c))) :=
    IsPGroup.of_card (n := c) (by simp [Nat.card_eq_fintype_card, ZMod.card])
  obtain ⟨φ, hφo, hφx⟩ := hfree.2 (Multiplicative (ZMod (l ^ c))) hPg
    (fun i => Multiplicative.ofAdd (((Multiplicative.toAdd (χ.1 (x i))).val : ℕ) : ZMod (l ^ c)))
  refine ⟨φ, hφo, ?_⟩
  let ρ : Multiplicative (ZMod (l ^ c)) →* Multiplicative (ZMod l) :=
    AddMonoidHom.toMultiplicative
      (ZMod.castHom (dvd_pow_self l (Nat.one_le_iff_ne_zero.mp hc)) (ZMod l)).toAddMonoidHom
  have hker : φ.ker ≤ (ρ.comp φ).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  have heq : ρ.comp φ = χ.1 := by
    refine ext_open hfree.1 _ _ (Subgroup.isOpen_mono hker hφo) χ.2 (fun i => ?_)
    rw [MonoidHom.comp_apply, hφx]
    show Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self l (Nat.one_le_iff_ne_zero.mp hc)) (ZMod l)
      (((Multiplicative.toAdd (χ.1 (x i))).val : ℕ) : ZMod (l ^ c))) = χ.1 (x i)
    rw [map_natCast, ZMod.natCast_zmod_val]
    rfl
  intro h
  have := congrArg (fun f : H →* Multiplicative (ZMod l) => Multiplicative.toAdd (f h)) heq
  exact this

end G
end PadicSections
