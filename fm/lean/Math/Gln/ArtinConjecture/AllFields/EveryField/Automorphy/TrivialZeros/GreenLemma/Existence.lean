import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Cramer
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ A Q k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing Q] [Field k] {ρ : MatRep F.G ι Λ} {S T : F.Lev} {g : F.G} {q : F.Prime}
variable {f : Λ →+* A} {c : Conds B F ι A} {e w : ι → A}

theorem IsGreen.map (h : IsGreen ρ T q f c e w) (a : A →+* Q) : IsGreen ρ T q (a.comp f) (c.map a) (a ∘ e) (a ∘ w) := by
  let _ := f.toAlgebra
  let _ := (a.comp f).toAlgebra
  obtain ⟨z, hz, b, m, v, rfl, rfl⟩ := h
  exact ⟨z, hz, fun t i => a (b t i), CramerClasses.map_mem m (AlgHom.toLinearMap ⟨a, fun _ => rfl⟩),
    fun i => (CramerClasses.glue_eq (b := fun t i => a (b t i)) i).trans (by rw [CramerClasses.vals_map, ← CramerClasses.glue_eq, v, map_zero]), rfl, rfl⟩

theorem IsGreen.smul (h : IsGreen ρ T q f c e w) (a : A) : IsGreen ρ T q f c (a • e) (a • w) := by
  let _ := f.toAlgebra
  obtain ⟨z, hz, b, m, v, rfl, rfl⟩ := h
  exact ⟨z, hz, a • b, (CramerClasses.syms A ρ _ _).smul_mem a m, fun i => by rw [CramerClasses.glue_eq, map_smul, Pi.smul_apply, ← CramerClasses.glue_eq, v, smul_zero], rfl, rfl⟩

theorem exists_green (h : ρ.IsRep Λ T.set) (ne : (tames T).Nonempty) (cyc : IsCycles f ρ c) (deep : Deep q) (out : q ∉ T.primes)
    (fix : (ρ (frob q)).map f *ᵥ e = e) : ∃ (n : ℕ) (w : _), IsGreen ρ T q f c (xi f ρ T c ^ n • e) w := by
  let _ := f.toAlgebra
  obtain ⟨z, hz⟩ := ne
  obtain ⟨b, m, v, e⟩ := CramerClasses.exists_res h hz cyc deep out fix
  exact ⟨1, _, z, hz, b, m, fun i => (CramerClasses.glue_eq i).trans (congrFun v i), by rwa [pow_one], rfl⟩

end ArtinAllFields.EF.MC.GreenLemmaOverField
