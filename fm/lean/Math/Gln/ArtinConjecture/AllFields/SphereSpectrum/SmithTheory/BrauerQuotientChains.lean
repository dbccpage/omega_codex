import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.PermutationModules.SplitCoefficients
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeSpace
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K L R G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G} {θ₀ : Torus N K →* Equiv.Perm Q₀}
  {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n : Equiv.Perm Q} {χ : Torus N L →* Rˣ} {χ₀ : Torus N K →* Rˣ} {f : GA L N → Q → R}
  {A : Set (Pos L)} {A₀ : Set (Pos K)}

theorem IsOver.pullFn_mem (h : IsOver X T θ₀ Y S θ i m) (res : ∀ t, χ (part S ∘ ideleMap i ∘ t) = χ₀ (part T ∘ t)) (g) (hf : f ∈ inducedCoefficientModule Y S θ χ) :
    pullFn g i m f ∈ inducedCoefficientModule X T θ₀ χ₀ := PermutationModules.pull_mem h res g hf

variable (Y χ) in
theorem projective_inducedCoefficientModule [Finite Q] (lev : IsLev p S) (sm : Smooth S θ) (sm' : Smooth S χ) : Module.Projective R (inducedCoefficientModule Y S θ χ) :=
  have := PermutationModules.free_coef Y lev sm sm'; inferInstance

variable (Y χ) in
theorem projective_chains [Finite Q] (lev : IsLev p S) (sm : Smooth S θ) (sm' : Smooth S χ) (hA : A = ∅ ∨ A = .univ) : Module.Projective R (Y.sys (inducedCoefficientModule Y S θ χ) A).Ch :=
  (PermutationModules.plain hA).projective (projective_inducedCoefficientModule Y χ lev sm sm')

variable (h : IsFix X T Y S i σ θ₀ θ m n) (res : IsRes T S i σ χ₀ χ) (hA : A = ∅ ∧ A₀ = ∅ ∨ A = .univ ∧ A₀ = .univ)
include h res

theorem IsFix.brauerOnChains_map (x : (Y.sys (inducedCoefficientModule Y S θ χ) .univ).Ch) :
    brauerOnChains i m (Y.sys (inducedCoefficientModule Y S θ χ) ∅) (X.sys (inducedCoefficientModule X T θ₀ χ₀) ∅) (Sys.map _ _ id id x) =
      Sys.map _ _ id id (brauerOnChains i m _ (X.sys (inducedCoefficientModule X T θ₀ χ₀) .univ) x) := by
  have a := PermutationModules.setup h res (.inl ⟨rfl, rfl⟩)
  have b := PermutationModules.setup h res (.inr ⟨rfl, rfl⟩)
  have e (s f) : Sys.map _ _ id id (b.up.gen s f) = a.up.gen s f := (PermutationModules.isMap_quot.map_of (by exact f.2)).trans (by rw [List.map_id]; rfl)
  have e₀ (s f) : Sys.map _ _ id id (b.low.gen s f) = a.low.gen s f := (PermutationModules.isMap_quot.map_of (by exact f.2)).trans (by rw [List.map_id]; rfl)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  refine LinearMap.congr_fun (b.up.ext fun s hs f => ?_) x
  obtain ⟨t, rfl⟩ | n := a.cases s
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, e, a.br_gen_map_and_br_gen_eq_zero.1, b.br_gen_map_and_br_gen_eq_zero.1, e₀]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, e, a.br_gen_map_and_br_gen_eq_zero.2 s hs n, b.br_gen_map_and_br_gen_eq_zero.2 s hs n, map_zero]

include hA

theorem IsFix.brauerOnChains_of (s) (hf : f ∈ inducedCoefficientModule Y S θ χ) :
    brauerOnChains i m (Y.sys (inducedCoefficientModule Y S θ χ) A) (X.sys (inducedCoefficientModule X T θ₀ χ₀) A₀) (Sys.of _ (List.map (vertexEmbeddingMap i) s) f) = Sys.of _ s (pullFn 1 i m f) :=
  (PermutationModules.setup h res hA).br_gen_map_and_br_gen_eq_zero.1 s ⟨f, hf⟩

theorem IsFix.isPerm (char : (p : R) = 0) : IsPerm p (galoisChainAction σ n (Y.sys (inducedCoefficientModule Y S θ χ) A)) (brauerOnChains i m _ (X.sys (inducedCoefficientModule X T θ₀ χ₀) A₀)) :=
  (PermutationModules.setup h res hA).isPerm (PermutationModules.iterate_vertexEmbeddingMap h) (PermutationModules.isSplit_coef h res char)

omit hA in
theorem IsFix.induces (char : (p : R) = 0) {G₀ : Type} [Group G₀] {Z z} {Z₀ : (srcSys G₀ X (inducedCoefficientModule X T θ₀ χ₀)).Ch →ₗ[R] (X.sys (inducedCoefficientModule X T θ₀ χ₀) ∅).Ch}
    (st : BrauerQuotient.IsStrict (𝒮 := inducedCoefficientModule Y S θ χ) X Y i σ (· ∘ n.symm) (· ∘ m) Z Z₀ z) :
    Induces (galoisChainAction σ n _) (brauerOnChains i m _ (X.sys (inducedCoefficientModule X T θ₀ χ₀) .univ)) (brauerOnChains i m _ _) z (Z₀ ∘ₗ Sys.map _ _ (·, 1) id) := by
  have inv := (h.isPerm res (.inl ⟨rfl, rfl⟩) char).isBrauerQuotient.inv
  have e (f : GA L N → Q → R) : pullFn 1 i m f = (· ∘ m) ∘ f ∘ adelicGeneralLinearMap i := funext₂ fun a q => congrArg (f · _) (one_mul _)
  refine (PermutationModules.setup h res (.inr ⟨rfl, rfl⟩)).induces (PermutationModules.iterate_vertexEmbeddingMap h) (PermutationModules.isSplit_coef h res char) (brauerOnChains i m _ _ ∘ₗ z) _
    (fun x => (congrArg _ (st.eqv x)).trans (inv _)) fun t f hf => ?_
  refine (st.br _ inv (fun s f hf => by rw [h.brauerOnChains_of res (.inl ⟨rfl, rfl⟩) s hf, e]) t f f.2 (by rw [← PermutationModules.coe_galoisCoefficientEnd h res, hf])).trans ?_
  rw [LinearMap.comp_apply, PermutationModules.isMap_one.map_of (by exact (PermutationModules.restrictInducedCoefficients h res f).2), ← e]; rfl

end ArtinAllFields.SphereSpectrum.SmithTheory
