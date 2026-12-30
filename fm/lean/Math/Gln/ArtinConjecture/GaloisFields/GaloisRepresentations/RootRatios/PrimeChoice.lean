import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.RatioIntegrality
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r15_2
open ArtinGalois.ReciprocityTheoremAssembly

theorem tame_isPrimeSet_union {p : ℕ} [Fact p.Prime] (D : Setting p) (S : Set (Place p)) (u : Place p)
    (hS : (Place.char '' S).Finite) : (Place.char '' (S ∪ u.prime D.F)).Finite := by
  rw [Set.image_union]
  exact hS.union (u.isPrimeSet_prime _).finite

theorem main : ArtinGalois.ReciprocityTheoremAssembly.R15_2 := by
  intro hA h2a h2b h112 hCheb p _ 𝓦 hW hOne i k w g α β l x hw hF hr hx
  obtain ⟨hSIn, hExc, hHB, hHF, -, hFE, -, -, -⟩ := hA
  obtain ⟨d, S₀, hd, hS₀, hS₀f, hwS₀, hone⟩ := hOne i k w g α β l x hw hF hr hx
  let D := 𝓦.D i
  let X := 𝓦.Y i k
  let a := 𝓦.ax i k
  obtain ⟨S, 𝒰, hS, hS₀S, hwS, ⟨hUK, hUne, hUop⟩, hU⟩ := h112 p D w S₀ hw.1 hS₀ hS₀f hwS₀
  have hcov := X.cover
  obtain ⟨hTd, -, hTl, hTfin, -⟩ := X.cover
  have hpP : (p : X.T) ∈ a.P := by
    show a.red (p : X.T) = 0
    rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin D.d) (R := ResidueField (𝓦.cf k).O)),
      ← map_natCast (residue (𝓦.cf k).O), (residue_eq_zero_iff _).2 (p_nonunit _), map_zero]
  obtain ⟨hCNL, ⟨Φ⟩, -⟩ := hFE hExc hHB hHF p (𝓦.cf k).O (𝓦.m i) X.T a.P hcov hpP
  obtain ⟨h, hh, het⟩ := exists_h a.seed (hW.et i k)
  have hax : a.ax h ≠ 0 := fun e => hh (by show MvPowerSeries.constantCoeff (a.ax h) = 0; rw [e, map_zero])
  have hh0 : h ≠ 0 := fun e => hax (by rw [e, map_zero])
  have hdeg : ∀ v, Tame v → (X.H v).coeff 0 = 1 ∧ (X.H v).natDegree ≤ p := fun v hv =>
    X.H_deg v hv (by rw [hW.lev]; exact Set.notMem_empty _)
  obtain ⟨hint, hxu⟩ := integral_div a hHB hCNL.1 hdeg hw.1 hr hx
  have step : ∀ g₀ ∈ 𝒰, ∃ a₀ : Fin p → X.T, (∀ c : Fin p, a.ax (a₀ c) =
      (∏ b, (1 - C (ent a g₀ b) * Polynomial.X)).coeff (c + 1)) ∧
      ∀ ix, Φ.wedge (Fin.cons (Φ.e x) fun c => Φ.eT (a₀ c)) ix = 0 := by
    intro g₀ hg₀
    have hg1 : g₀ ∈ D.K1 := hUK hg₀
    have ex : ∀ j : ℕ, ∃ z : Place p, (∀ c, a.ax ((X.H z).coeff c) -
        (∏ b, (1 - C (ent a g₀ b) * Polynomial.X)).coeff c ∈ Ring.jacobson (WeightAlgebra (𝓦.cf k) D.d) ^ j) ∧
        ∀ ix, ∃ s, Φ.eT d * (Φ.e x)⁻¹ * Φ.wedge (Fin.cons (Φ.e x) fun c : Fin p => Φ.eT ((X.H z).coeff (c + 1))) ix =
          (p : Φ.𝕂) ^ j * Φ.e s := by
      intro j
      obtain ⟨M, hM, hMs⟩ := hU g₀ hg₀ (j + 1) j.succ_pos
      obtain ⟨L, hL, hLs⟩ := exists_field a j
      obtain ⟨z, φ, hz, hzS, hzI, hzF, hφ⟩ := hCheb hSIn p D.F (M ⊓ L)
        (fun x hx => D.K_le_F (D.K_fixed x hx)) (fun x hx => ⟨hM x hx, hL x hx⟩) g₀
        (D.K_le_F (D.K1_le_K hg1)) (S ∪ w.prime D.F) (tame_isPrimeSet_union D S w hS.finite)
      obtain ⟨hsp, C₁, hC⟩ := hMs z φ hz hzS (fun x hx => (hzI hx).1) hzF hφ.1
      have hg := hLs _ hφ.2
      have hφ1 : φ ∈ D.K1 := by simpa using mul_mem hg1 hg.1
      have hsK : z.Split D.F D.K := hsp.trans D.K1_le_K
      have hφK : z.IsFrob D.K φ := (hsK.isFrob_iff D.K_le_F).2 hzF
      refine ⟨z, coeff_near a hTl hz ⟨φ, D.K1_le_K hφ1⟩ hφK hg1 hg, fun ix => ?_⟩
      obtain ⟨s, hs⟩ := hone Φ S z (j + 1) C₁ j.succ_pos (Set.union_subset hS₀S hS.pPlaces_subset) ⟨hz, hsp⟩ hC ix
      refine ⟨(p : Hat a.P) * s, ?_⟩
      rw [hs, map_mul, map_natCast, pow_succ, mul_assoc]
    choose z hz1 hz2 using ex
    obtain ⟨a₀, hcl, hwedge⟩ := h2a hExc hHB hHF p (𝓦.cf k).O (𝓦.m i) X.T a.P hcov hpP Φ h hh0 het p x d hxu hd
      (fun j c => (X.H (z j)).coeff (c + 1)) hz2
    exact ⟨a₀, cluster_eq a hTl hcl (t := fun c : Fin p => (∏ b, (1 - C (ent a g₀ b) * Polynomial.X)).coeff (c + 1))
      (fun j c => hz1 j (c + 1)), hwedge⟩
  obtain e := (ZMod.finEquiv p).toEquiv
  let U : Set (Fin 2 × Fin p → Fin D.d → ℤ_[p]) :=
    {v | ∀ s, (fun b => Multiplicative.ofAdd (v (s, e.symm b))) ∈ (fun g j => D.ξ j g) '' 𝒰}
  have hUo : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => hUop.preimage
      (continuous_pi fun b => continuous_ofAdd.comp (continuous_apply _))
  obtain ⟨g₁, hg₁⟩ := hUne
  have hne : U.Nonempty := ⟨fun sc => Multiplicative.toAdd (D.ξ (e sc.2) g₁), fun s => ⟨g₁, hg₁, by funext b; simp⟩⟩
  obtain ⟨v, hv, hli⟩ := exists_sep (by simpa using D.le_d) U hUo hne
  choose gg hgg hgv using hv
  choose a₀ ha₀ hwd using fun s => step (gg s) (hgg s)
  obtain ⟨-, hq⟩ := h2b hExc hHB hHF p (𝓦.cf k).O (𝓦.m i) X.T a.P hcov hpP Φ D.d a.ax a.θ a.univ a.loc a.axO h hax het
    p v (fun sc => a.ψ (e sc.2) (gg sc.1)) a₀ hli (by
      intro s c
      rw [ha₀ s c, ← Equiv.prod_comp e]
      refine congrArg (fun P => Polynomial.coeff P _) (Finset.prod_congr rfl fun j _ => ?_)
      have := congrFun (hgv s) (e j)
      simp only [Equiv.symm_apply_apply] at this
      rw [ent, this])
    x hwd
  exact hq hint

end ArtinGaloisProofs.r15_2

theorem ArtinGalois.ReciprocityTheoremAssembly.r15_2_holds : ArtinGalois.ReciprocityTheoremAssembly.R15_2 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.R15_2
  exact ArtinGaloisProofs.r15_2.main
