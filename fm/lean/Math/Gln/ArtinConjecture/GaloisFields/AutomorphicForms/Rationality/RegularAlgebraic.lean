import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.F8B_rat

theorem wt_of (b n : ℕ) (hn : n = 2 * b + 1) (A : Multiset ℤ) (hA : A.Nodup) (hc : A.card = n) :
    ∃ a : Fin n → ℤ, Antitone a ∧
      A.map (fun x : ℤ => (x : ℂ)) = Finset.univ.val.map fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) := by
  subst hn
  have hcard : A.toFinset.card = 2 * b + 1 := by rw [Multiset.toFinset_card_of_nodup hA, hc]
  set t := A.toFinset.orderEmbOfFin hcard with ht
  have hmono : StrictMono t := t.strictMono
  have hu : Monotone fun i : Fin (2 * b + 1) => t i - (i : ℕ) := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    have h := hmono (Fin.castSucc_lt_succ (i := i))
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    omega
  refine ⟨fun i => -(t i) - b + (i : ℕ), fun i j hij => ?_, ?_⟩
  · have := hu hij
    simp only at this ⊢
    omega
  · have hA' : A = Finset.univ.val.map fun i => t i := by
      have e1 : (Finset.univ.map t.toEmbedding) = A.toFinset := Finset.map_orderEmbOfFin_univ _ _
      have e2 := congrArg Finset.val e1
      rw [Finset.map_val, Multiset.toFinset_val, Multiset.Nodup.dedup hA] at e2
      exact e2.symm
    rw [hA', Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring

theorem complexParameter_card {K : Type} [Field K] [NumberField K] {n : ℕ} {w : InfinitePlace K} {hw : w.IsComplex}
    {φ : RamanujanSelberg.G K n → ℂ} {P : Multiset (ℤ × ℂ)} (h : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) : P.card = n := by
  unfold ArtinGalois.Aut.HasComplexLocalParameter AutomorphicRepresentationsGL.HasComplexParameter at h
  obtain ⟨a, -, rfl, -⟩ := h
  simp

theorem regularAlgebraic_of_integral_exponents {K : DworkFamily.St.Fld} [NumberField K] [IsTotallyComplex K] (b n : ℕ) (hn : n = 2 * b + 1)
    {φ : RamanujanSelberg.G K n → ℂ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    (hto : ∀ (w : InfinitePlace K) (hw : w.IsComplex) P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P → P = π.parC ⟨w, hw⟩)
    (hpar : ∀ e : K →+* ℂ, ∃ a : Multiset ℤ, a.Nodup ∧ ArtinGalois.Fam.HasEmbeddingParameter e φ (a.map fun x => (2 * x, 0))) :
    π.IsRegularAlgebraic := by
  choose A hA hP using hpar
  have key : ∀ τ : K →+* ℂ, π.inf τ = (A τ).map (fun x : ℤ => (x : ℂ)) ∧ (A τ).card = n := by
    intro τ
    have hw : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
    rcases InfinitePlace.embedding_mk_eq τ with h | h
    · have hc := ((hP τ) _ hw).1 h.symm
      have hq := hto _ hw _ hc
      refine ⟨?_, by simpa using complexParameter_card hc⟩
      rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb π _ hw τ rfl h.symm, ← hq, AutomorphicRepresentationsGL.pz, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp]
      push_cast
      ring
    · have hτ : τ = ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding := by
        rw [h]
        show τ = star (star τ)
        rw [star_star]
      have hne : τ ≠ (InfinitePlace.mk τ).embedding := fun he => by
        exact InfinitePlace.not_isReal_iff_isComplex.2 hw
          (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (hτ.symm.trans he)))
      have hc := ((hP τ) _ hw).2 hτ
      have hq := hto _ hw _ hc
      refine ⟨?_, by simpa using complexParameter_card hc⟩
      rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj π _ hw τ rfl hne, ← hq, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp]
      push_cast
      ring
  choose a ha he using fun τ => wt_of b n hn (A τ) (hA τ) (key τ).2
  exact ⟨a, fun τ => ⟨ha τ, by rw [(key τ).1, he τ]⟩⟩

end ArtinGaloisProofs.F8B_rat
