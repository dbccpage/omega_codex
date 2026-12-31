import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Transfer.TorsionCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Transfer.CharacterExtension

namespace PadicSections
namespace G

theorem isOpen_ker_mul_inv {P M : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CommGroup M] (ψ θ : P →* M)
    (h1 : IsOpen ((ψ.ker : Subgroup P) : Set P)) (h2 : IsOpen ((θ.ker : Subgroup P) : Set P)) :
    IsOpen (((ψ * θ⁻¹).ker : Subgroup P) : Set P) := by
  apply Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ θ.ker)
  · intro p hp
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hp
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, hp.1, hp.2, inv_one,
      mul_one]
  · rw [Subgroup.coe_inf]; exact h1.inter h2

theorem card_characters_le_sup_zpowers {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (l : ℕ) (hl : 0 < l) (N : Subgroup G) (hN : N.Normal) (hNo : IsOpen (N : Set G)) (g : G)
    (hc : ∀ n ∈ N, g * n = n * g) (b c : ℕ) (hbc : b ≤ c) (hk : ∀ x : G, x ^ (l ^ b) ∈ N)
    [Finite {f : (N ⊔ Subgroup.zpowers g : Subgroup G) →* Multiplicative (ZMod (l ^ c)) //
      IsOpen ((f.ker : Subgroup (N ⊔ Subgroup.zpowers g : Subgroup G)) :
        Set (N ⊔ Subgroup.zpowers g : Subgroup G))}]
    [Finite {ψ : N →* Multiplicative (ZMod (l ^ c)) // IsOpen ((ψ.ker : Subgroup N) : Set N)}]
    [Finite {χ : N →* Multiplicative (ZMod (l ^ b)) // IsOpen ((χ.ker : Subgroup N) : Set N)}] :
    Nat.card {ψ : N →* Multiplicative (ZMod (l ^ c)) // IsOpen ((ψ.ker : Subgroup N) : Set N)} ≤
      Nat.card {f : (N ⊔ Subgroup.zpowers g : Subgroup G) →* Multiplicative (ZMod (l ^ c)) //
        IsOpen ((f.ker : Subgroup (N ⊔ Subgroup.zpowers g : Subgroup G)) :
          Set (N ⊔ Subgroup.zpowers g : Subgroup G))} *
      Nat.card {χ : N →* Multiplicative (ZMod (l ^ b)) //
        IsOpen ((χ.ker : Subgroup N) : Set N)} := by
  set E := powerCharacterExtension (M := Multiplicative (ZMod (l ^ c))) N hN g hc (l ^ b) hk
    with hE
  let Φ : {ψ : N →* Multiplicative (ZMod (l ^ c)) // IsOpen ((ψ.ker : Subgroup N) : Set N)} →
      {f : (N ⊔ Subgroup.zpowers g : Subgroup G) →* Multiplicative (ZMod (l ^ c)) //
        IsOpen ((f.ker : Subgroup (N ⊔ Subgroup.zpowers g : Subgroup G)) :
          Set (N ⊔ Subgroup.zpowers g : Subgroup G))} :=
    fun ψ => ⟨E ψ.1, isOpen_ker_powerCharacterExtension N hN g hc (l ^ b) hk hNo ψ.1 ψ.2⟩
  have hne : Nonempty
      {ψ : N →* Multiplicative (ZMod (l ^ c)) // IsOpen ((ψ.ker : Subgroup N) : Set N)} :=
    ⟨⟨1, by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ⟩⟩
  let s := Function.invFun Φ
  have hs : ∀ ψ, Φ (s (Φ ψ)) = Φ ψ := fun ψ => Function.invFun_eq ⟨ψ, rfl⟩
  have hpow : ∀ ψ, ∀ p : N, (ψ.1 * (s (Φ ψ)).1⁻¹) p ^ (l ^ b) = 1 := by
    intro ψ p
    have h1 := congrArg (fun f => f.1 (Subgroup.inclusion le_sup_left p)) (hs ψ)
    simp only [Φ, hE, powerCharacterExtension_inclusion] at h1
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_pow, inv_pow, h1, mul_inv_cancel]
  let F : {ψ : N →* Multiplicative (ZMod (l ^ c)) // IsOpen ((ψ.ker : Subgroup N) : Set N)} →
      {f : (N ⊔ Subgroup.zpowers g : Subgroup G) →* Multiplicative (ZMod (l ^ c)) //
        IsOpen ((f.ker : Subgroup (N ⊔ Subgroup.zpowers g : Subgroup G)) :
          Set (N ⊔ Subgroup.zpowers g : Subgroup G))} ×
      {ψ : {ψ : N →* Multiplicative (ZMod (l ^ c)) //
        IsOpen ((ψ.ker : Subgroup N) : Set N)} // ∀ p, ψ.1 p ^ (l ^ b) = 1} :=
    fun ψ => (Φ ψ, ⟨⟨ψ.1 * (s (Φ ψ)).1⁻¹,
      isOpen_ker_mul_inv _ _ ψ.2 (s (Φ ψ)).2⟩, hpow ψ⟩)
  have hF : Function.Injective F := by
    intro a1 a2 h
    have h1 : Φ a1 = Φ a2 := congrArg Prod.fst h
    have h2 : a1.1 * (s (Φ a1)).1⁻¹ = a2.1 * (s (Φ a2)).1⁻¹ :=
      congrArg (fun z => z.2.1.1) h
    rw [h1] at h2
    exact Subtype.ext (mul_right_cancel h2)
  calc _ ≤ Nat.card (_ × _) := Nat.card_le_card_of_injective F hF
    _ = _ := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (card_characters_killed_by_pow (P := N) l b c hl hbc)

end G
end PadicSections
