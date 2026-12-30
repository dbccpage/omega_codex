import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.Main
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} (o : Fin d ≃ J) {Γ : Type} [Group Γ] {ρ : Γ →* GL J ℂ}
  {I : Type} [MulAction Γ I] (A : Atlas ρ I)

theorem Atlas.exists_cocycle (hd : d ≠ 0) : ∃ c, A.IsCocycle o A.fracs c ∧
    ∀ α ∈ A.fracs, ∀ Z U₀ F a, Z ⊆ A.Z → A.Z ⊆ U₀ → IsPres o (tors A.L) Z α U₀ F a →
      HasSymbol (fun s => natAlg (tors A.L) (U₀ ∩ meet A.U s)) (fun s => U₀ ∩ meet A.U s) (fun s => c s α) F a := by
  have : Nonempty J := ⟨o ⟨0, by omega⟩⟩
  obtain ⟨c, eq, h⟩ := AlgClass.exists_rep o A
  have mem := fun α m => (h α m).1.1
  simp only [univ_inter] at mem
  exact ⟨c, ⟨le_rfl, fun γ _ => AlgClass.fracs_push A γ, fun α m s l => (mem α m s l).1,
    fun α m s l ν hν => ((mem α m s l).2 ν hν).exists,
    fun α _ s _ γ z _ => (congrFun (eq γ s α) _).trans (congrArg (c s α) (AlgClass.inv_mulVec _ z)),
    fun α m s l z hz => (h α m).1.2 s l z ⟨trivial, hz⟩, fun α m => (h α m).2⟩,
    fun α m Z U₀ F a h1 h2 p => (h α m).sym m (AlgClass.pres_enlarge p h1 h2)⟩

end ArtinSoluble.Z.K
