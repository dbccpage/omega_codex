import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.GrunwaldWang.CyclicExtension
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.GrunwaldWang.LocalExtensions
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

namespace GrunwaldWang₂
omit [Fact p.Prime] in
theorem above_mono {Y Z : Finset ℕ} (h : Y ⊆ Z) : above p Y ⊆ above p Z := fun _ ⟨l, hl, e⟩ => ⟨l, h hl, e⟩

theorem of_family {D₁ : Setting p} {X X' : Finset ℕ} (g : Guards D₁ X X') {ι : Type} [Finite ι] [Nonempty ι]
    (w : ι → Place p) (hw : ∀ i, (w i).IsFixed ∧ w i ∉ above p (X ∪ X'))
    (mu : ∀ i, ∀ x ∈ (w i).D ⊓ D₁.F.toSubgroup, (p : ℤ_[p]) ∣ eps p x - 1)
    (inj : ∀ i k, ∀ h ∈ D₁.F, h • w i = w k → i = k) :
    ∃ F' : LimitField p, Step (insert p X) X' D₁.F F' ∧ F'.toSubgroup.relIndex D₁.F = p ∧
      IsFixedField F'.toSubgroup ∧ (∀ h, h * complexConjugation p * h⁻¹ ∈ F') ∧ ∀ i, ¬ (w i).I ⊓ D₁.F ≤ F' := by
  have hF : IsFixedField D₁.F.toSubgroup := fun h hh => D₁.galois.le (D₁.fixed h hh)
  have hpT : p ∈ X ∪ X' := Finset.mem_union_right _ g.mem
  have sub : insert p X ⊆ X ∪ X' := Finset.insert_subset hpT Finset.subset_union_left
  have loc := fun i => exists_local D₁.F (hw i).1 (fun h => (hw i).2 ⟨p, hpT, h⟩) (mu i)
  choose Y gal deg op nI using loc
  obtain ⟨F', gal', deg', fx', real', spl, eq⟩ := exists_grunwaldWang_cyclic_extension D₁.B.odd hF D₁.real (insert p X) w
    (fun i => ⟨(hw i).1, fun h => (hw i).2 (above_mono sub h)⟩) inj Y gal deg op
  have ram : ∀ i, ¬ (w i).I ⊓ D₁.F ≤ F' := fun i h => nI i fun x hx => by
    rw [← eq i]; exact ⟨(w i).I_le_D hx.1, h hx⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨F', ⟨gal', (by rw [deg']; exact Fact.out), spl, ⟨w i₀, fun h => (hw i₀).2 (above_mono Finset.subset_union_right h),
    (hw i₀).1, ram i₀⟩⟩, deg', fx', real', ram⟩

end GrunwaldWang₂

theorem exists_last {D₁ : Setting p} {X X' : Finset ℕ} (g : Guards D₁ X X') {M : ℕ} {χ : 𝔾 p → ZMod (p ^ M)}
    (hχ : Unr D₁ D₁.F M χ) (inert : Finset (Place p)) (ne : inert.Nonempty) (apart : (inert : Set (Place p)).InjOn (·.prime D₁.F))
    (hin : ∀ w ∈ inert, InertPrimeConditions D₁ D₁.F (X ∪ X') w) :
    ∃ D', Further D₁ X X' D' ∧ IsGaloisExt D₁.F.toSubgroup D'.F ∧ D'.F.toSubgroup.relIndex D₁.F = p ∧
      (∀ w ∈ pPlaces p, w.Split D₁.F D'.F) ∧ (∀ w ∈ inert, ¬ w.I ⊓ D₁.F ≤ D'.F) ∧
      ∀ g ∈ D₁.Γ, ∃ x ∈ D'.Γ, χ x = χ g := by
  have := ne.to_subtype
  obtain ⟨F', s, hr, fx, real, ram⟩ := GrunwaldWang₂.of_family g (ι := inert) Subtype.val (fun w => ⟨(hin _ w.2).1, (hin _ w.2).2.2.2.2⟩) (fun w => (hin _ w.2).2.2.2.1)
    fun a b h hh e => Subtype.ext <| apart a.2 b.2 <| e ▸ Set.ext fun u =>
      ⟨fun ⟨x, hx, k⟩ => ⟨x * h⁻¹, mul_mem hx (inv_mem hh), by rwa [mul_smul, inv_smul_smul]⟩, fun ⟨x, hx, k⟩ => ⟨x * h, mul_mem hx hh, by rwa [mul_smul]⟩⟩
  replace ram := fun w hw => ram ⟨w, hw⟩
  have ab : ∀ {Y Z : Finset ℕ}, Y ⊆ Z → above p Y ⊆ above p Z := fun hYZ _ ⟨l, hl, e⟩ => ⟨l, hYZ hl, e⟩
  have st : ∀ (Y : Finset ℕ) (K : Subgroup (𝔾 p)), IsStable K (above p Y) := fun Y K h _ w ⟨l, hl, e⟩ =>
    ⟨l, hl, by rw [Place.char_smul, e]⟩
  have pAb : ∀ {Y : Finset ℕ}, p ∈ Y → pPlaces p ⊆ above p Y := fun hY w hw => ⟨p, hY, hw⟩
  have tw : Steps (insert p X) X' D₁.F F' := Relation.ReflTransGen.single s
  have le' : F' ≤ D₁.F := fun _ h => s.galois.le h
  have spl : ∀ w ∈ above p (insert p X), w.D ⊓ D₁.F.toSubgroup ≤ F'.toSubgroup := fun w hw => s.split w hw
  have ker : ramKer D₁.F.toSubgroup (above p X') ≤ D₁.Γ :=
    (ramKer_le_iff (st _ _) D₁.isClosed_Γ).2 fun w hw x hx => D₁.mem_Γ.2 ⟨g.unr w hw hx,
      Place.eps_eq_one_of_mem_I (fun h => hw (pAb g.mem h)) hx.1⟩
  have ext : D₁.IsExt F' := ⟨le', fx, real, fun h s' hs => spl (D₁.B.place h)
    (pAb (Finset.mem_insert_self p X) (D₁.B.place_mem h)) ⟨D₁.B.mem_D.2 ⟨s', rfl⟩, hs⟩,
    fun h hh => (Steps.disjoint tw h hh).imp fun x hx => ⟨hx.1, ker hx.2⟩⟩
  have fur : Further D₁ X X' (D₁.extend ext) := ⟨F', ext, Relation.ReflTransGen.mono (fun F₁ F₂ s =>
    ⟨s.galois, s.prime, fun w hw => s.split w (ab (Finset.subset_insert _ _) hw), s.ram⟩) _ _ tw, rfl⟩
  refine ⟨D₁.extend ext, fur, s.galois, hr, fun w hw => spl w (pAb (Finset.mem_insert_self p X) hw), ram, fun x hx => ?_⟩
  exact GrunwaldWang₂.keeps_values g fur hχ x hx

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
