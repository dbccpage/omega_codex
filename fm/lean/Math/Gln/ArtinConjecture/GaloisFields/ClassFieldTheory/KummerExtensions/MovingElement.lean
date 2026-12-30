import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.InertiaFixesRoots
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.InertiaMovesRoot
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly
open scoped NumberField
namespace ArtinGaloisProofs.KummerCharacter
variable {p : ℕ} [Fact p.Prime]

theorem field_of_fixed {F : LimitField p} (h : IsFixedField F.toSubgroup) :
    ∃ k : FrobeniusInertiaGalois₂.Fld, FiniteDimensional ℚ k ∧ (∀ y : Qb, InF F y ↔ y ∈ k) ∧
      ∀ g : 𝔾 p, toAbsoluteGalois p g ∈ FrobeniusInertiaGalois₂.Gal k → g ∈ F := by
  set M : Subgroup GQ := F.toSubgroup.map (toAbsoluteGalois p).toMonoidHom with hM
  have e : M.comap (toAbsoluteGalois p).toMonoidHom = F.toSubgroup := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := F.toSubgroup) h
  have hMo : IsOpen (M : Set GQ) := by
    rw [← ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage]
    have := F.isOpen
    change IsOpen (F.toSubgroup : Set (𝔾 p)) at this
    rw [← e] at this
    exact this
  have hMc : IsClosed (M : Set GQ) := Subgroup.isClosed_of_isOpen M hMo
  set k : FrobeniusInertiaGalois₂.Fld := IntermediateField.fixedField M with hk
  have hGal : FrobeniusInertiaGalois₂.Gal k = M := InfiniteGalois.fixingSubgroup_fixedField ⟨M, hMc⟩
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [← InfiniteGalois.isOpen_iff_finite]
    have : k.fixingSubgroup = M := hGal
    rw [this]; exact hMo
  · intro y
    rw [hk, IntermediateField.mem_fixedField_iff]
    constructor
    · rintro hy σ ⟨g, hg, rfl⟩
      exact hy g hg
    · intro hy g hg
      exact hy _ ⟨g, hg, rfl⟩
  · intro g hg
    rw [hGal] at hg
    have : g ∈ M.comap (toAbsoluteGalois p).toMonoidHom := hg
    rw [e] at this
    exact this

theorem nonempty_U (hS : SIn) (D : Setting p) (S : Set (Place p)) (u : Place p) (x : Qb)
    (hSS : IsClassGroupGeneratingSet D.F S) (hu : Tame u) (huS : u ∉ S) (hx : Gen D.F S u x) :
    ∃ g : 𝔾 p, g ∈ D.K1 ∧ (∀ n, FixRoots D.F S n g) ∧ ∃ y : Qb, y ^ p = x ∧ toAbsoluteGalois p g y ≠ y := by
  have hFfix : IsFixedField D.F.toSubgroup := fun g h => D.K_le_F (D.K_fixed g h)
  obtain ⟨k, hkfd, hInF, hlift⟩ := field_of_fixed hFfix
  haveI : NumberField k := NumberField.mk
  obtain ⟨v, hvchar, ⟨g1, hg1, hug⟩, -, hI, -⟩ := hS.Place_IsFixed_exists_qPlace hu.1
  have hvp : v.char ≠ p := by
    intro e
    apply hu.2
    show u.char = Filter.Germ.const p
    rw [hvchar, e]
  haveI := v.isMaximal
  have hg1F : g1 ∈ D.F := hFfix g1 hg1
  have hvS : Place.ofQ p v ∈ u.prime D.F := ⟨g1⁻¹, inv_mem hg1F, by rw [hug, inv_smul_smul]⟩
  have hvS' : Place.ofQ p v ∉ S := by
    intro h
    apply huS
    rw [hug]
    exact hSS.1.stable g1 hg1F _ h
  obtain ⟨hxSU, hxloc⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hxloc v hvS
  have hxk : x ∈ k := (hInF x).1 hxSU.1
  set xk : kˣ := Units.mk0 ⟨x, hxk⟩ (fun h => hxSU.2.1 (congrArg Subtype.val h)) with hxkdef
  have hxx : ((xk : k) : Qb) = x := rfl
  have hord := ord_eq_one (v := v) xk (hxx ▸ h1) (hxx ▸ h2)
    (fun y hy => hxx ▸ h3 y ((hInF y).2 hy))
  obtain ⟨σ, ⟨hσI, hσk⟩, y, hy, hσy⟩ := exists_move (Fact.out : p.Prime) xk hord
  obtain ⟨g, hgI, hgσ⟩ := hI.surjOn hσI
  have hgF : g ∈ D.F := hlift g (by rw [hgσ]; exact hσk)
  have hgK1 : g ∈ D.K1 := D.K1_unram u ⟨hgI, hgF⟩
  refine ⟨g, hgK1, ?_, y, hy, by rw [hgσ]; exact hσy⟩
  intro n y' hy'
  exact inertia_fixes_root_of_unitAt (v := v) (hgσ ▸ hσI) hvp (hy'.1 g hgF) (hy'.2.2 v hvS')
end ArtinGaloisProofs.KummerCharacter
