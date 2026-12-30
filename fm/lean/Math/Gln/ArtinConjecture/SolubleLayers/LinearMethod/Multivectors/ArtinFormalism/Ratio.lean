import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioProducts
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Z Z' : Set (Chars G C)} {f f' Θ Θ' : Chars G C → A}
  [IsFiniteZpModule p G]

theorem IsAnalytic.holMulti {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} (h : IsAnalytic β loc z) (hp : p ≠ 2) :
    HolMulti {χ | ∀ v i, Off (blk β loc χ v i)} fun χ => z χ (blk β loc χ) :=
  have k (U hU χ) (m : χ ∈ {χ | ∀ v i, Off (blk β loc χ v i)} ∩ U) :=
    h.coset hp 1 (.id G) (δ := blk β loc) (fun ψ => congrArg _ (one_mul ψ).symm) (U := U) hU m.2 m.1
  ⟨fun U hU χ m => (k U hU χ m).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, fun _ => id, fun U hU χ m s hs =>
    (k U hU χ m).imp fun _ h => ⟨_, h.1, h.2.2.2 s hs, h.2.1, fun _ _ _ => by rw [one_mul]; rfl⟩⟩

instance ArtinFormalismRatio.neZero_N (W : Basic) : NeZero W.N := ⟨Nat.succ_ne_zero _⟩

theorem proportional [NeZero N] (hp : p ≠ 2) (fit : EdgeOf E loc) (full : Blk.Full loc) {k : ℤ} (hβ : ∀ v i (σ : Emb p (K v)), wt (β v i) σ = k)
    (ne : ∀ v, Pairwise fun i j => ∃ u, IsUnit ((β v i u : A) - β v j u)) {z z' : ∀ χ : Chars G C, Multi (blk β loc χ)}
    (hz : HolMulti Z z) (hz' : HolMulti Z' z') {Fr : ∀ v, Frame (K v)} {t : Bool} (e : IsMult E loc (fun χ => z χ (ePos Fr t _)) Θ)
    (e' : IsMult E loc (fun χ => z' χ (ePos Fr t _)) Θ') (cross : Cross E Θ Θ') {χ χ' : Chars G C} (hχ : χ ∈ Z ∩ Z') (hχ' : χ' ∈ Z ∩ Z')
    (same : ∀ v u, χ' (loc v u) = χ (loc v u)) (x y) : z' χ x * z χ' y = z χ x * z' χ' y := by
  have all {χ : Chars G C} (x : Position (blk β loc χ)) : ∃ X : AllPos A K, X.at (blk β loc χ) = x := by
    choose X h using fun v => ArtinFormalismRatio.exists_ext (Y := fun δ : (K v)ˣ →ₜ* Aˣ => Fin (half (K v)) → H δ) (ArtinFormalismRatio.inj_twist (loc := loc) ne v χ) fun i j => x ⟨v, i, j⟩
    exact ⟨X, funext fun a => congrFun (h a.1 a.2.1) a.2.2⟩
  obtain ⟨x, rfl⟩ := all x
  obtain ⟨y, rfl⟩ := all y
  have a := ArtinFormalismRatio.IsProd.multi (J := fun _ => Fin N) (γ := β) (loc := loc) (fun _ i => i) hz (Z.inter_subset_left (t := Z'))
  have b := ArtinFormalismRatio.IsProd.multi (J := fun _ => Fin N) (γ := β) (loc := loc) (fun _ i => i) hz' (Z.inter_subset_right (t := Z'))
  have off : ∀ χ ∈ Z ∩ Z', ∀ v i, Off (twist (β v i) (loc v) χ) := fun χ m => hz.off χ m.1
  have := ArtinFormalismRatio.main (Fr := Fr) (t := t) hp off (ArtinFormalismRatio.zar_inter_of_zar hz.isZariskiOpen₃ hz'.isZariskiOpen₃) ne hβ a b
    (fun χ c x => ⟨_, ArtinFormalismRatio.at_smul (z χ) c x, ArtinFormalismRatio.at_smul (z' χ) c x⟩) fit full e e' cross hχ hχ' same x y
  exact this

end ArtinSoluble.L.Multivectors
