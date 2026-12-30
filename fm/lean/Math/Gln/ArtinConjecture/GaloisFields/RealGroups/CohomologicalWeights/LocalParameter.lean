import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.InfinitesimalCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.pipar

theorem rev_cast {N : ℕ} (i : Fin N) : ((Fin.rev i : ℕ) : ℤ) = (N : ℤ) - 1 - (i : ℤ) := by
  rw [Fin.val_rev]; have := i.isLt; omega

theorem loc_par {K : Type} [Field K] [NumberField K] {N : ℕ} (hN : 0 < N) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N))
    (hU : Pi.Unitary) (wt : (K →+* ℂ) → Fin N → ℤ) (hW : Pi.Wt wt) (w : AutomorphicRepresentationsGL.CP K) :
    ∃ (k : Fin N → ℤ) (u : Fin N → ℂ), Pi.parC w = Finset.univ.val.map (fun a => (k a, u a)) ∧
      (∀ a, (u a).re = 0) ∧
      Finset.univ.val.map k = Finset.univ.val.map (fun i => -2 * wt (AutomorphicRepresentationsGL.coE w) i - ((N : ℤ) - 1 - 2 * (i : ℤ))) ∧
      ∀ i, wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w)) i = - wt (AutomorphicRepresentationsGL.coE w) (Fin.rev i) := by
  have hpar : AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC w) Pi.1 (Pi.parC w) := (((LocalHarmonicAnalysis.locAll.2.1 K N Pi).2 w).1 _).2 rfl
  have hms := (RankinSelbergTheory.H.MS_holds K N Pi hN hU).2 w _ hpar
  obtain ⟨a, -, ha, -⟩ := hpar
  have hp : AutomorphicRepresentationsGL.pz (Pi.parC w) = Finset.univ.val.map fun i => -((wt (AutomorphicRepresentationsGL.coE w) i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
    rw [← inf_emb]; exact (hW _).2
  have hq : AutomorphicRepresentationsGL.antiholomorphicExponents (Pi.parC w) = Finset.univ.val.map fun i =>
      -((wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w)) i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
    rw [← inf_conj]; exact (hW _).2
  rw [ha] at hp hq hms
  set wt1 := wt (AutomorphicRepresentationsGL.coE w) with hwt1
  set wt2 := wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w)) with hwt2
  have hz : ∀ i, (a i).2 = 0 := by
    intro i
    have m1 : (a i).2 + ((a i).1 : ℂ) / 2 ∈ Finset.univ.val.map fun i => -((wt1 i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
      rw [← hp]; exact Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2)
        (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
    have m2 : (a i).2 - ((a i).1 : ℂ) / 2 ∈ Finset.univ.val.map fun i => -((wt2 i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
      rw [← hq]; exact Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.2 - (x.1 : ℂ) / 2)
        (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
    obtain ⟨j1, -, e1⟩ := Multiset.mem_map.1 m1
    obtain ⟨j2, -, e2⟩ := Multiset.mem_map.1 m2
    have hb := hms (a i) (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
    have e : 2 * (a i).2 = ((-(wt1 j1 + wt2 j2) - ((N : ℤ) - 1 - (j1 : ℤ) - (j2 : ℤ)) : ℤ) : ℂ) := by
      push_cast
      simp only [AutomorphicRepresentationsGL.rhoB] at e1 e2
      linear_combination -e1 - e2
    set m : ℤ := -(wt1 j1 + wt2 j2) - ((N : ℤ) - 1 - (j1 : ℤ) - (j2 : ℤ)) with hm
    have hre : 2 * (a i).2.re = (m : ℝ) := by
      have := congrArg Complex.re e
      simpa using this
    have hm0 : m = 0 := by
      have h1 : |(m : ℝ)| < 1 := by
        rw [← hre, abs_mul, abs_two]; linarith
      have h2 : |m| < 1 := by exact_mod_cast h1
      rw [abs_lt] at h2; omega
    rw [hm0] at e
    have : (2 : ℂ) * (a i).2 = 0 := by simpa using e
    simpa using this
  have hinj : Function.Injective (fun z : ℤ => (z : ℂ) / 2) := fun x y h => by
    have h' : (x : ℂ) = y := by
      have := congrArg (· * 2) h
      simpa using this
    exact_mod_cast h'
  have hinj2 : Function.Injective (fun z : ℤ => -((z : ℂ) / 2)) := fun x y h => hinj (neg_injective h)
  have hk1 : Finset.univ.val.map (fun i => (a i).1) =
      Finset.univ.val.map (fun i => -2 * wt1 i - ((N : ℤ) - 1 - 2 * (i : ℤ))) := by
    apply Multiset.map_injective hinj
    rw [Multiset.map_map, Multiset.map_map]
    have l1 : ((fun z : ℤ => (z : ℂ) / 2) ∘ fun i => (a i).1) = (fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) ∘ a := by
      funext i; simp [hz i]
    have l2 : ((fun z : ℤ => (z : ℂ) / 2) ∘ fun i => -2 * wt1 i - ((N : ℤ) - 1 - 2 * (i : ℤ))) =
        fun i => -((wt1 i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
      funext i; simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]; push_cast; ring
    rw [l1, l2, ← Multiset.map_map]; exact hp
  have hk2 : Finset.univ.val.map (fun i => (a i).1) =
      Finset.univ.val.map (fun i => 2 * wt2 i + ((N : ℤ) - 1 - 2 * (i : ℤ))) := by
    apply Multiset.map_injective hinj2
    rw [Multiset.map_map, Multiset.map_map]
    have l1 : ((fun z : ℤ => -((z : ℂ) / 2)) ∘ fun i => (a i).1) = (fun x : ℤ × ℂ => x.2 - (x.1 : ℂ) / 2) ∘ a := by
      funext i; simp [hz i]
    have l2 : ((fun z : ℤ => -((z : ℂ) / 2)) ∘ fun i => 2 * wt2 i + ((N : ℤ) - 1 - 2 * (i : ℤ))) =
        fun i => -((wt2 i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
      funext i; simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]; push_cast; ring
    rw [l1, l2, ← Multiset.map_map]; exact hq
  have hfg : (fun i : Fin N => 2 * wt2 i + ((N : ℤ) - 1 - 2 * (i : ℤ))) =
      fun i => -2 * wt1 (Fin.rev i) - ((N : ℤ) - 1 - 2 * ((Fin.rev i : ℕ) : ℤ)) := by
    apply sort_eq
    · intro x y hxy
      have h1 := (hW (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w))).1 hxy.le
      have h2 : (x : ℤ) < y := by exact_mod_cast hxy
      simp only
      rw [← hwt2] at h1
      linarith
    · intro x y hxy
      have h0 : Fin.rev y < Fin.rev x := Fin.rev_lt_rev.2 hxy
      have h1 := (hW (AutomorphicRepresentationsGL.coE w)).1 h0.le
      have h2 : ((Fin.rev y : ℕ) : ℤ) < ((Fin.rev x : ℕ) : ℤ) := by exact_mod_cast h0
      simp only
      rw [← hwt1] at h1
      linarith
    · rw [← hk2, hk1]
      exact (map_rev (fun i => -2 * wt1 i - ((N : ℤ) - 1 - 2 * (i : ℤ)))).symm
  refine ⟨fun i => (a i).1, fun i => (a i).2, ha, fun i => by simp [hz i], hk1, fun i => ?_⟩
  have := congrFun hfg i
  simp only [rev_cast] at this
  linarith

end ArtinGaloisProofs.pipar
