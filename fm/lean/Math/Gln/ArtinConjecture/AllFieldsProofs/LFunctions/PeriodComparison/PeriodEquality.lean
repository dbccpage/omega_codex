import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
open scoped Classical
namespace ArtinAllFieldsLemmas.PeriodEquality
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G
variable {p : ℕ} [Fact p.Prime]

theorem embOf_mem (B : Base p) (g : GQ) (hg : g ∈ B.E) : K.embOf (fieldE B) g = embE B :=
  RingHom.ext fun x => congrArg Qb.toC (x.2 ⟨g, hg⟩)

theorem typeOf_base (B : Base p) [NumberField (fieldE B)] :
    K.typeOf (fieldE B) (B.type false) = {embE B} := by
  ext σ
  simp only [K.typeOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨?_, fun h => ⟨1, by simp [Base.type, one_mem], ?_⟩⟩
  · rintro ⟨g, hg, rfl⟩
    exact embOf_mem B g (by simpa [Base.type] using hg)
  · rw [h]
    exact embOf_mem B 1 (one_mem _)

theorem period_congr {k : Type} [Field k] [NumberField k] (ι : ℂ →+* ℂ_[p]) {Φ Ψ : Finset (k →+* ℂ)}
    (e : Φ = Ψ) {a b : k →+* ℂ} (ha : a ∈ Φ) (hb : b ∈ Ψ) (ab : a = b) :
    K.period ι Φ ⟨a, ha⟩ = K.period ι Ψ ⟨b, hb⟩ := by
  subst e ab
  rfl

end ArtinAllFieldsLemmas.PeriodEquality

open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G ArtinAllFieldsLemmas.PeriodEquality in
theorem ArtinAllFieldsProofs.Z.G.omegaEqAll_holds : ArtinAllFieldsProofs.Z.G.OmegaEqAll := by
  unfold ArtinAllFieldsProofs.Z.G.OmegaEqAll ArtinAllFieldsProofs.Z.G.OmegaEq
  intro p _ B inst
  have e : K.embOf (fieldE B) 1 = embE B := embOf_mem B 1 (one_mem _)
  have m : K.embOf (fieldE B) 1 ∈ K.typeOf (fieldE B) (B.type false) := by
    rw [typeOf_base, e]; exact Finset.mem_singleton_self _
  unfold periodOf ArtinAllFieldsProofs.Z.Ω
  refine Eq.trans ?_ (dif_pos inst).symm
  refine Eq.trans ?_ (dif_pos m).symm
  exact period_congr B.ι (typeOf_base B).symm _ _ e.symm
