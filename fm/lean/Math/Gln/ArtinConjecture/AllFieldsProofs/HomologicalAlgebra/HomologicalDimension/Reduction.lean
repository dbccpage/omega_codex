import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits Matrix NumberField IsDedekindDomain

theorem homologicalDimensionLEOnAcyclic_mono {Γ : Type} [Group Γ] {b b' : ℕ} (h : HomologicalDimensionLEOnAcyclic Γ b) (hb : b ≤ b') : HomologicalDimensionLEOnAcyclic Γ b' :=
  fun A _ ρ hA i hi => h A ρ hA i (lt_of_le_of_lt hb hi)

theorem ofInjective_of_nodes (hM : MackeyInd) (h : OfInjOfMackey) : OfInjective := h hM

theorem ofFiniteIndex_of_nodes (hS : SomeBound) (hN : NakayamaRim) (hM : MackeyInd)
    (h : ShiftUp) : OfFiniteIndex :=
  h hS hN hM

theorem baseGL_of_nodes (hB : Bridge) (hF : OfFiniteIndex) :
    ∀ N : ℕ, ∃ b0, HomologicalDimensionLEOnAcyclic (GL (Fin N) ℤ) b0 := by
  intro N
  obtain ⟨b0, h⟩ := hB N
  have : (Gamma3 N).FiniteIndex := by
    unfold Gamma3
    infer_instance
  have hc : Countable (Fin N → Fin N → ℤ) := inferInstance
  have : Countable (GL (Fin N) ℤ) :=
    @Function.Injective.countable (GL (Fin N) ℤ) (Fin N → Fin N → ℤ) hc
      (fun g => (g.val : Matrix (Fin N) (Fin N) ℤ)) (fun _ _ h => Units.ext h)
  exact ⟨b0, hF _ (Gamma3 N) b0 h⟩

theorem rat_of_nodes (hB : Bridge) (hF : OfFiniteIndex) (hL : Lattice) (hA : ActionFin)
    (hI : OfInjective) (hO : AwayOne) (hR : RatStep) : Rat :=
  hR (baseGL_of_nodes hB hF) hL hA hI hO

theorem arith_of_nodes (hR : Rat) (hE : ArithEmbed) (hI : OfInjective) : Arith := by
  intro N n r
  choose bf hbf using fun m : ℕ => hR m r
  refine ⟨(Finset.range (N * n + 1)).sup bf, ?_⟩
  intro K _ _ hK S hS Γ hc
  obtain ⟨m, hm0, hmr, f, hf⟩ := hE N K S Γ hc
  have hle : N * Module.finrank ℚ K ≤ N * n := Nat.mul_le_mul_left N hK
  have h1 := hbf (N * Module.finrank ℚ K) m hm0 (hmr.trans hS)
  have h2 := hI _ _ _ h1 f hf
  exact homologicalDimensionLEOnAcyclic_mono h2 (Finset.le_sup (Finset.mem_range.2 (by omega)))

theorem homologicalDimension_bounds_of_lemmas (hM : MackeyInd) (hOI : OfInjOfMackey) (hS : SomeBound)
    (hN : NakayamaRim) (hU : ShiftUp) (hB : Bridge) (hL : Lattice) (hA : ActionFin)
    (hO : AwayOne) (hR : RatStep) (hE : ArithEmbed) :
    OfInjective ∧ OfFiniteIndex ∧ Rat ∧ Arith := by
  have hI := ofInjective_of_nodes hM hOI
  have hF := ofFiniteIndex_of_nodes hS hN hM hU
  have hRat := rat_of_nodes hB hF hL hA hI hO hR
  exact ⟨hI, hF, hRat, arith_of_nodes hRat hE hI⟩

end ArtinAllFieldsProofs.Dim
