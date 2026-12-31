import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Rec.Ab K 𝒢) {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} {d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢}

theorem dense_local (hp : 7 ≤ p) (hs : IsList K s) (z : P.Roots p) (t : Bool) {W σ : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W]
    [Algebra W (Mix.𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (j : 𝒢 →ₜ* G)
    (inj : ∀ g, j g = 1 → IsOfFinOrder g) {h : σ → K.fixingSubgroup → Iwasawa ℤ_[p] 𝒢} (hh : ∀ l, IsUniversalCharCocycle A (h l))
    (Φ : MvPolynomial (Fin a × σ) (Iwasawa W G)) (η : Rec.Char p G) {k} (hη : Rec.HasIntegerWeights (Rec.Char.on (η.comp j) A.art) k)
    (hk : ∀ i, 1 ≤ k (Rec.emb K (s t i))) :
    letI Z := fun (χ : Rec.Char p G) (c : Fin a → commutator K.fixingSubgroup →₀ Qp p) =>
      ∀ f : Iwasawa W G →ₐ[W] Mix.𝕌 p, (∀ g, f (Iwasawa.of W g) = Mix.emb (χ g : Qp p)) →
        Φ.eval₂ f.toRingHom (fun x => Mix.emb (Gal.val (c x.1) fun g => at₀ (χ.comp j) (h x.2 g.1))) = 0
    (∀ χ, IsOfFinOrder (χ / η) → ∀ (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) (c : Fin a → commutator K.fixingSubgroup →₀ Qp p),
      (∀ i, Rec.IsExp K z (A.toGal (χ.comp j)) (s t i) (k (Rec.emb K (s t i))) (e i)) →
      (∀ i l, (c i).sum (fun g x => x • e l g.1.1) = 0) → Z χ c) → ∀ χ c, Z χ c := by
  obtain ⟨R, w, u, hι, hw, hu⟩ := DL.exists_unr p W
  obtain ⟨Z, pol, e⟩ := DL.exists_pol R hw j (fun l (g : commutator K.fixingSubgroup) => h l g.1) Φ
  let _ : NormedAlgebra ℚ_[p] (Mix.𝕌 p) := .restrictScalars ℚ_[p] ℂ_[p] _
  let _ : NormedAlgebra (Qp p) (Mix.𝕌 p) := .restrictScalars (Qp p) ℂ_[p] _
  exact fun H χ c => (e χ c).2 (DL.main A z (fun _ => rfl) R.pt hι u hu hs t j inj pol η hη hk (fun χ o x c a b => (e χ c).1 (H χ o x c a b)) _ _)

end ArtinSoluble.L.CharacterCase
