import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.UniformOpenSubgroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem GenB.dense {D : Setting p} (A : D.Cls) [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)]
    (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level) {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ)
    (cont : IsCont R ρ) (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) :
    ∃ (k : ℕ) (gen : Fin k → D.K.G), ∀ (N : ℕ) (g : D.K.G), ∃ w ∈ Subgroup.closure (Set.range gen),
      ∀ M ≤ N, ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set, y g = y w := by
  classical
  obtain ⟨K₁, hK₁, hP, hL⟩ := OpenSubgroupSplitting.key A hp S hρ cont unr
  obtain ⟨s, hsK, hgen⟩ := Cheb.exists_generators hP
  have : (K₁ : Subgroup (𝔾 p)).FiniteIndex := LimitField.finiteIndex K₁
  have : ((K₁ : Subgroup (𝔾 p)).subgroupOf D.K.G).FiniteIndex := inferInstance
  have : Finite (D.K.G ⧸ (K₁ : Subgroup (𝔾 p)).subgroupOf D.K.G) := Subgroup.finite_quotient_of_finiteIndex
  set T : Set D.K.G := {x | (x : 𝔾 p) ∈ s} ∪
    Set.range (fun q : D.K.G ⧸ (K₁ : Subgroup (𝔾 p)).subgroupOf D.K.G => q.out) with hT
  have hTf : T.Finite := by
    refine Set.Finite.union ?_ (Set.finite_range _)
    exact (s.finite_toSet.preimage Subtype.val_injective.injOn)
  obtain ⟨k, f, hf⟩ := hTf.fin_embedding
  refine ⟨k, f, fun N g => ?_⟩
  obtain ⟨L, hG, hU, hy⟩ := hL N
  have hsup := hgen L hG hU
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((K₁ : Subgroup (𝔾 p)).subgroupOf D.K.G) g
  set r := (QuotientGroup.mk g : D.K.G ⧸ (K₁ : Subgroup (𝔾 p)).subgroupOf D.K.G).out with hr
  have hrT : r ∈ Set.range f := by rw [hf]; exact Or.inr ⟨_, rfl⟩
  have hhK : ((h⁻¹ : D.K.G) : 𝔾 p) ∈ (K₁ : Subgroup (𝔾 p)) := by
    have := (h⁻¹).2; rwa [Subgroup.mem_subgroupOf] at this
  have hcl : Subgroup.closure (s : Set (𝔾 p)) ≤ (K₁ : Subgroup (𝔾 p)) :=
    (Subgroup.closure_le _).2 fun x hx => hsK x hx
  obtain ⟨w₀, hw₀, l, hl, he⟩ := OpenSubgroupSplitting.split hcl hG.conj_mem hsup _ hhK
  have hw₀G : w₀ ∈ D.K.G := hK₁ (hcl hw₀)
  have hlG : l ∈ D.K.G := hK₁ (hG.le hl)
  have hx : (⟨w₀, hw₀G⟩ : D.K.G) ∈ Subgroup.closure (Set.range f) := by
    have hsub : (s : Set (𝔾 p)) ⊆ D.K.G.subtype '' Set.range f := by
      intro x hx
      refine ⟨⟨x, hK₁ (hsK x hx)⟩, ?_, rfl⟩
      rw [hf]; exact Or.inl hx
    have h1 : w₀ ∈ (Subgroup.closure (Set.range f)).map D.K.G.subtype := by
      rw [MonoidHom.map_closure]; exact Subgroup.closure_mono hsub hw₀
    obtain ⟨x, hx, hxe⟩ := h1
    have : x = ⟨w₀, hw₀G⟩ := Subtype.ext hxe
    rwa [← this]
  refine ⟨r * ⟨w₀, hw₀G⟩, Subgroup.mul_mem _ (Subgroup.subset_closure hrT) hx, ?_⟩
  intro M hM a ρ' hD y hyS
  have hg : g = r * ⟨w₀, hw₀G⟩ * ⟨l, hlG⟩ := by
    rw [hh]
    apply Subtype.ext
    have he' : ((h : D.K.G) : 𝔾 p)⁻¹ = w₀ * l := by simpa using he
    show (g : 𝔾 p) = ((g * h : D.K.G) : 𝔾 p) * w₀ * l
    rw [mul_assoc, ← he']
    simp
  have hc : ∀ u v : D.K.G, y (u * v) = y u + ρ' u (y v) := fun u v => by
    exact hyS.1.2 u v (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [hg, hc, hy M hM a ρ' hD y hyS ⟨l, hlG⟩ hl, map_zero, add_zero]

end ArtinAllFieldsProofs.UniformLevel
