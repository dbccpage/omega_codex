import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels

theorem galConj : GalConj := by
  intro L _
  refine ⟨fun w P P' hP hP' => ?_, fun P φ φ' hP hφ hφ' => ?_⟩
  · haveI := hP.1; haveI := hP'.1
    exact trans_primes L P P' (hP.2.trans hP'.2.symm)
  · haveI := hP
    have hD : φ ∈ Dec P := frob_Dec hφ
    refine ⟨hD, fun x => ?_⟩
    have h1 : φ' • x - φ • x ∈ P := by
      have := P.sub_mem (hφ'.2 x) (hφ.2 x); simpa using this
    have h2 := (smul_mem_iff_of_Dec (inv_mem hD) _).2 h1
    simpa [smul_sub, mul_smul] using h2

theorem irrGen : IrrGen := by
  intro l a _ H ρb σ hσ hI
  refine TensorProductLifting.irr_gen fun V hV => hI V fun h hh v hv => ?_
  rw [← hσ.2 h hh]; exact hV h hh v hv

theorem commonEig : CommonEig := by
  intro K V _ _ _ _ _ ι _ f hc _
  haveI := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ W : Submodule K V, W ≠ ⊥ ∧ (∀ j, ∀ x ∈ W, f j x ∈ W) ∧
      ∀ i ∈ s, ∃ c : K, ∀ x ∈ W, f i x = c • x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, top_ne_bot, fun _ _ _ => trivial, by simp⟩
    | insert i s _ ih =>
      obtain ⟨W, hW0, hWi, hWs⟩ := ih
      haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
      let g : Module.End K W := (f i).restrict (hWi i)
      obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue g
      obtain ⟨x, hx⟩ := hcv.exists_hasEigenvector
      have hx1 : f i x = c • (x : V) := by
        have := hx.apply_eq_smul
        exact congrArg Subtype.val this
      let W' : Submodule K V := W ⊓ LinearMap.ker (f i - c • LinearMap.id)
      have memW' : ∀ y, y ∈ W' ↔ y ∈ W ∧ f i y = c • y := fun y => by
        simp [W', sub_eq_zero]
      refine ⟨W', ?_, ?_, ?_⟩
      · intro h
        have : (x : V) ∈ W' := (memW' _).2 ⟨x.2, hx1⟩
        rw [h, Submodule.mem_bot] at this
        exact hx.2 (Subtype.ext this)
      · intro j y hy
        obtain ⟨hy1, hy2⟩ := (memW' y).1 hy
        refine (memW' _).2 ⟨hWi j y hy1, ?_⟩
        have := congrArg (fun F : Module.End K V => F y) (hc i j)
        simp only [Module.End.mul_apply] at this
        rw [this, hy2, map_smul]
      · intro i' hi'
        rcases Finset.mem_insert.1 hi' with rfl | hi'
        · exact ⟨c, fun y hy => ((memW' y).1 hy).2⟩
        · obtain ⟨c', hc'⟩ := hWs i' hi'
          exact ⟨c', fun y hy => hc' y ((memW' y).1 hy).1⟩
  obtain ⟨W, hW0, -, hWs⟩ := key Finset.univ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  exact ⟨v, hv0, fun i => let ⟨c, hc'⟩ := hWs i (Finset.mem_univ _); ⟨c, hc' v hv⟩⟩

end TameTaylorWilesSystems.TaylorWilesLevels
