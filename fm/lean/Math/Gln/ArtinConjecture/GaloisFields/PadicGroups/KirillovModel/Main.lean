import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.CellSupport
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.KirillovCellSupport
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg

theorem main : ArtinGalois.EllipticWhittakerLocal.KirillovContainsFiniteDoubleCosetSupport := by
  classical
  intro x D m σ hgen f hf hdata
  obtain ⟨ϖ, l, C, hϖ, hl, hinv, hsupp⟩ := hdata
  obtain ⟨W0, ⟨Λ, a0, hΛ, rfl⟩, hW0⟩ := hgen D.ψ D.cont D.ne
  have hP : WhittakerSpaceOfFunctional σ Λ ≠ ⊥ := by
    intro e
    have h0 : Tm σ Λ a0 ∈ WhittakerSpaceOfFunctional σ Λ := ⟨a0, rfl⟩
    rw [e] at h0
    exact hW0 ((Submodule.mem_bot ℂ).1 h0)
  have hWh : ∀ W ∈ WhittakerSpaceOfFunctional σ Λ, W ∈ σ.Wh D.ψ := by
    rintro _ ⟨a, rfl⟩; exact ⟨Λ, a, hΛ, rfl⟩
  obtain ⟨c, -, hcψ⟩ := psi_one D
  have hS1 : (1 : x.G m) ∈ (ArtinGaloisProofs.a5_e1b.LevelCongruenceSet₂ ϖ l : Set (x.G m)) := ⟨0, by unfold ArtinGalois.EllipticWhittakerLocal.InCongruenceSubgroup₂; simp⟩
  obtain ⟨LH, hLH⟩ := exists_principalCongruenceSubgroupGL ((ArtinGaloisProofs.a5_e1b.isOpen_levelSubgroup (n := m) (ϖ := ϖ) l).mem_nhds hS1)
  choose Lu hLu using fun u : x.G m => exists_L u c
  have hL0 : 0 < max (max LH 1) (C.sup Lu) :=
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  generalize hLdef : max (max LH 1) (C.sup Lu) = L at hL0
  have hLH' : LH ≤ L := hLdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hLu' : ∀ u ∈ C, Lu u ≤ L := fun u hu => hLdef ▸ (Finset.le_sup hu).trans (le_max_right _ _)
  obtain ⟨T0, hT0, hcov⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := x.v) (ι := Fin m) L) (integralGLSubgroup_compact (v := x.v) (ι := Fin m))
  have hBex : ∀ u ∈ C, ∃ B, B ∈ WhittakerSpaceOfFunctional σ Λ ∧ ∀ p : x.G (m + 1), p ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v →
      (p ∈ ConjugatedCongruenceSubgroup x m u L → B p = 1) ∧ (B p ≠ 0 → ∃ w, UniT w ∧ w⁻¹ * p ∈ ConjugatedCongruenceSubgroup x m u L) := by
    intro u hu
    have hJc : ConjugatedCongruenceSubgroup x m u L ≤ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) c := fun j hj => by
      have h1 := hLu u _ (principalCongruenceSubgroupGL_anti (hLu' u hu) (mem_conjugatedCongruenceSubgroup.1 hj))
      have e : E x m u * ((E x m u)⁻¹ * j * E x m u) * (E x m u)⁻¹ = j := by group
      rwa [e] at h1
    obtain ⟨B, hB, H⟩ := basic D σ Λ hP hΛ (isOpen_conjugatedCongruenceSubgroup u L) (fun j hj => principalCongruenceSubgroupGL_le₄ _ (hJc hj))
      (fun j hj hu => hcψ j (hJc hj) hu)
    exact ⟨B, hB, H⟩
  choose! Bf hBmem hBp using hBex
  have hrep : ∀ q ∈ (C ×ˢ T0).image (fun p => Quotient.mk (dcS x m L) (p.1 * p.2)),
      ∃ p ∈ C ×ˢ T0, Quotient.mk (dcS x m L) (p.1 * p.2) = q := fun q hq => Finset.mem_image.1 hq
  choose! rep hrepmem hrepeq using hrep
  generalize hQ : (C ×ˢ T0).image (fun p => Quotient.mk (dcS x m L) (p.1 * p.2)) = Q at hrepmem hrepeq
  have key : ∀ (p : x.G m × x.G m) (h : x.G m), p.1 ∈ C → p.2 ∈ T0 → rel x m L (p.1 * p.2) h →
      f (p.1 * p.2) * Bf p.1 (E x m h * (E x m (p.1 * p.2))⁻¹) = f h := by
    rintro p h hu ht ⟨v, hv, n, hn, rfl⟩
    rw [cell_val D σ Λ hΛ hL0 (hT0 _ ht) (hBmem _ hu) (fun p' hp hj => (hBp _ hu p' hp).1 hj) hv hn]
    obtain ⟨X, hX⟩ := hLH n (principalCongruenceSubgroupGL_anti hLH' hn)
    rw [hinv X _ n hX, hf _ v ((unitriangular_iff v).1 hv), superdiagonalSum_eq_sum_sum, mul_comm]
  have hz : ∀ q ∈ Q, ∀ h : x.G m, q ≠ Quotient.mk (dcS x m L) h →
      Bf (rep q).1 (E x m h * (E x m ((rep q).1 * (rep q).2))⁻¹) = 0 := by
    intro q hq h hne
    by_contra hb
    obtain ⟨hu, ht⟩ := Finset.mem_product.1 (hrepmem q hq)
    have hr := cell_supp hL0 (hT0 _ ht) (fun p hp hb' => (hBp _ hu p hp).2 hb') hb
    apply hne
    rw [← hrepeq q hq]
    exact Quotient.sound hr
  refine ⟨∑ q ∈ Q, f ((rep q).1 * (rep q).2) • rt (E x m ((rep q).1 * (rep q).2))⁻¹ (Bf (rep q).1),
    hWh _ (Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _
      (rInv_PW σ Λ _ _ (hBmem _ (Finset.mem_product.1 (hrepmem q hq)).1))), fun h => ?_⟩
  rw [ev_E]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt]
  by_cases hq0 : Quotient.mk (dcS x m L) h ∈ Q
  · rw [Finset.sum_eq_single_of_mem _ hq0 fun q hq hne => by rw [hz q hq h hne, mul_zero]]
    obtain ⟨hu, ht⟩ := Finset.mem_product.1 (hrepmem _ hq0)
    exact key _ h hu ht (Quotient.exact (hrepeq _ hq0))
  · rw [Finset.sum_eq_zero fun q hq => by rw [hz q hq h (fun e => hq0 (e ▸ hq)), mul_zero]]
    by_contra hne
    obtain ⟨u, hu, v, g', X, hv, hX, e⟩ := hsupp h (Ne.symm hne)
    obtain ⟨t, ht, htk⟩ := hcov g' (mem_integralGL_of_inKm hϖ hl hX)
    apply hq0
    have : Quotient.mk (dcS x m L) (u * t) = Quotient.mk (dcS x m L) h :=
      Quotient.sound ⟨v, (unitriangular_iff v).2 hv, t⁻¹ * g', htk, by rw [e]; group⟩
    rw [← this, ← hQ]
    exact Finset.mem_image.2 ⟨(u, t), Finset.mem_product.2 ⟨hu, ht⟩, rfl⟩

end ArtinGaloisProofs.KirillovCellSupport

theorem ArtinGalois.EllipticWhittakerLocal.kirillovModel_holds : ArtinGalois.EllipticWhittakerLocal.Kir := by
  unfold ArtinGalois.EllipticWhittakerLocal.Kir
  exact ArtinGaloisProofs.KirillovCellSupport.main
