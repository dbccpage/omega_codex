import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Module AnabelianReciprocityLaw

variable {p : ℕ} [Fact p.Prime]

theorem IsDecomposition.eventually_isNodal {g n : ℕ} {K : Type} [Field K] {X : Extension K}
    {ι : AlgebraicClosure K →+* PadicAlgCl p} {Ψ : Automorphism p → MulAut X.Δ} {V : Subgroup X.Δ}
    {A : Fin (n + 2) → Subgroup X.Δ} (D : IsDecomposition p V A) (piece : ∀ i, IsPiece X ι (A i))
    (surface : IsProSurfaceGroup p g X.Δ) (hg : 1 ≤ g) (hV : IsOpen (V : Set X.Δ))
    (induces : (Marking.id X).Induces ι (localGalois p) Ψ) :
    ∀ᶠ t in generic p V, ∀ (r : ℕ) (b : Basis (Fin r) (PadicAlgCl p) (Member t)), IsNodal (memberMatrix b Ψ) := by
  filter_upwards [eventually_isOpen_ker, D.mayerVietoris, eventually_all.2 fun i =>
    (piece i).eventually_isLocallyIrreducible (D.le i) surface hg hV (D.extend i)] with t ht glue irreducible r b
  have sum : IsSumOfIrreducibles₂ (localGalois p) (fun σ => pullback t t (restrictAut V (Ψ σ)))
      fun i => restriction (D.le i) t :=
    { bijective := (Function.bijective_iff_existsUnique _).2 fun h =>
        (existsUnique_congr fun f => funext_iff.trans (forall_congr' fun i => Subtype.ext_iff)).2 (glue h)
      two_le := fun i => (irreducible i).two_le
      stable := eventually_all.2 fun i => eventually_map.2 <|
        ((piece i).lifts.eventually (D.le i) induces hV ht).mono fun σ ⟨κ, _, h⟩ f hf => by rw [h.apply, hf, map_zero]
      irreducible := fun i => (irreducible i).map_restriction (D.le i) induces hV ht }
  have := sum.finiteDimensional
  obtain ⟨s, hs, -⟩ := sum.exists_section 0
  exact ⟨sum.decomposes b, sum.no_line b, sum.no_hyperplane b, fun τ hτ w hw =>
    (piece 0).hasWeight (D.le 0) induces hV ht (irreducible 0).ne_one (fun f => ⟨s f, hs f⟩) b hτ hw⟩

theorem nodeSplitsMembers (pieces : NodeGivesPieces p) : NodeSplitsMembers p :=
  fun g K _ _ X ι _ weil induces node => (pieces g K X ι weil node).mono fun V ⟨_, _, D, piece⟩ =>
    (D.eventually_isNodal piece weil.surface (one_le_two.trans weil.genus) V.isOpen
      (induces.mono localGalois_le_globalGalois)).frequently

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
