import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportReduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.ConjugationInvariance
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.CyclicQuotient
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_galoisCharacter_extension {l p : ℕ} [Fact l.Prime] (hp : p.Prime)
    {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K)) (n : ℕ)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hchn : ∀ x, ch x ^ n = 1)
    (H : Subgroup (HE.GK K)) (et0 : HE.GK K →* (PadicAlgCl l)ˣ) (hker : et0.ker = H)
    (hHo : IsOpen (H : Set (HE.GK K)))
    (et1 : H →* (PadicAlgCl l)ˣ) (hko : IsOpen ((et1.ker : Subgroup H) : Set H))
    (hin1 : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i : H, HE.InertAt (i : HE.GK K) w → et1 i = 1)
    (hn1 : ∀ h, et1 h ^ n = 1)
    (hin0 : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1)
    (hfr : ∀ x : B.HPlace ka K, x ∉ M → ∀ F, IsFrobeniusOverPlace x F → ∀ (r : ℕ) (hr : F ^ r ∈ H),
      et1 ⟨F ^ r, hr⟩ = ch (piE pi (Finsupp.single x 1)) ^ r) :
    ∃ et' : HE.GK K →* (PadicAlgCl l)ˣ, (∀ h : H, et' h = et1 h) ∧ et' ∈ GaloisCharacterSet l M n ∧
      (∃ D : ℕ, 0 < D ∧ ∀ g, et0 g ^ D = 1) ∧ ∃ x0 : B.HPlace ka K, x0 ∉ M := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hQ : Finite (HE.GK K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have hR : Finite et0.range := by
    rw [← hker] at hQ
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange et0).toEquiv
  have hcyc : IsCyclic et0.range := isCyclic_subgroup_units _
  obtain ⟨γ, hγ⟩ := hcyc.exists_generator
  obtain ⟨g0, hg0⟩ := MonoidHom.mem_range.mp γ.2
  have hnorm : H.Normal := hker ▸ et0.normal_ker
  have hmemH : ∀ g, g ∈ H ↔ et0 g = 1 := fun g => by rw [← hker, MonoidHom.mem_ker]
  obtain ⟨x0, hx0, F0, hF0, hgF⟩ := cFDenL_holds p hp ka K hK H hHo g0 M
  have hF0e : et0 F0 = et0 g0 := by
    rw [hmemH, map_mul, map_inv, inv_mul_eq_one] at hgF; exact hgF.symm
  have hgen : ∀ g, ∃ k : ℕ, (F0 ^ k)⁻¹ * g ∈ H := by
    intro g
    have hm : (⟨et0 g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩ : et0.range) ∈ Subgroup.zpowers γ := hγ _
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hm
    obtain ⟨k, -, hk⟩ := hm
    refine ⟨k, ?_⟩
    rw [hmemH, map_mul, map_inv, map_pow, hF0e, hg0, inv_mul_eq_one]
    have := congrArg Subtype.val hk
    simpa using this
  have hinv := subgroup_character_conj_invariant hp hK pi M ch H hHo et1 hko hfr
  have hc : ∀ (j : ℕ) (hj : F0 ^ j ∈ H), et1 ⟨F0 ^ j, hj⟩ = (ch (piE pi (Finsupp.single x0 1))) ^ j :=
    fun j hj => hfr x0 hx0 F0 hF0 j hj
  obtain ⟨et', hres, hσ⟩ := exists_monoidHom_extension_of_conj_invariant H et1 F0 _ hgen hinv hc
  have hOpenN : IsOpen ((et1.ker.map H.subtype : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
    have : ((et1.ker.map H.subtype : Subgroup (HE.GK K)) : Set (HE.GK K)) =
        Subtype.val '' ((et1.ker : Subgroup H) : Set H) := by
      ext y; simp
    rw [this]; exact hHo.isOpenMap_subtype_val _ hko
  refine ⟨et', hres, ⟨?_, ?_, ?_⟩, ⟨Nat.card et0.range, Nat.card_pos, fun g => ?_⟩, x0, hx0⟩
  · refine Subgroup.isOpen_mono ?_ hOpenN
    rintro y ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hh
    rw [MonoidHom.mem_ker]
    exact (hres h).trans hh
  · intro w hw hM i hi
    have hiH : i ∈ H := (hmemH i).mpr (hin0 w hw i hi)
    rw [show i = ((⟨i, hiH⟩ : H) : HE.GK K) from rfl, hres]
    exact hin1 w hw hM ⟨i, hiH⟩ hi
  · intro g
    obtain ⟨k, hk⟩ := hgen g
    have hg : g = F0 ^ k * ((⟨(F0 ^ k)⁻¹ * g, hk⟩ : H) : HE.GK K) := by
      show g = F0 ^ k * ((F0 ^ k)⁻¹ * g); group
    have he : et' g = et' (F0 ^ k * ((⟨(F0 ^ k)⁻¹ * g, hk⟩ : H) : HE.GK K)) := congrArg et' hg
    rw [he, map_mul, map_pow, hσ, hres, mul_pow, ← pow_mul, mul_comm k n, pow_mul, hchn, one_pow,
      one_mul, hn1]
  · have h1 := pow_card_eq_one' (G := et0.range) (x := ⟨et0 g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩)
    have := congrArg Subtype.val h1
    simpa using this

end FunctionFieldLFunctionRoots
end G
end PadicSections
