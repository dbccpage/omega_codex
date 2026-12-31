import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.UnipotentPoints
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IntegralSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.PW DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k]

theorem int_iff (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : ‖y‖ ≤ 1 ↔ y ∈ w.adicCompletionIntegers k := by
  rw [Valued.toNormedField.norm_le_one_iff]; rfl

theorem conjOf_conjOf₃ (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w := by
  by_contra h
  have h1 : ‖(g.c (g.c (singleTerm₂ w 1))).2 w‖ = ‖(singleTerm₂ w 1).2 (conjOf (conjOf w))‖ := by rw [cnorm hC g, cnorm hC g]
  rw [cc hC g, singleAdele_snd_self, singleAdele_snd_of_ne _ h] at h1
  simp at h1

theorem exists_finset_addChar_eq_one_of_integral (g : GlobalChoices k) : ∃ S : Finset (RamanujanSelberg.Pl k), ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (∀ w ∈ S, x.2 w = 0) →
    (∀ w, ‖x.2 w‖ ≤ 1) → g.ψ x = 1 := by
  let ι0 : (∀ w : RamanujanSelberg.Pl k, w.adicCompletionIntegers k) → RamanujanSelberg.Ad k := fun y =>
    (0, RestrictedProduct.structureMap (fun w : RamanujanSelberg.Pl k => w.adicCompletion k)
      (fun w => (w.adicCompletionIntegers k : Set (w.adicCompletion k))) Filter.cofinite y)
  have hι : Continuous ι0 := Continuous.prodMk continuous_const
    (RestrictedProduct.isEmbedding_structureMap (R := fun w : RamanujanSelberg.Pl k => w.adicCompletion k)
      (A := fun w => (w.adicCompletionIntegers k : Set (w.adicCompletion k))) (𝓕 := Filter.cofinite)).continuous
  have hψc : Continuous fun y => (g.ψ (ι0 y) : ℂ) := by
    have h1 : Continuous g.ψ := by rw [← g.hψ.1 1]; exact (g.Z 1).cont
    exact continuous_subtype_val.comp (h1.comp hι)
  have hU : IsOpen ((fun y => (g.ψ (ι0 y) : ℂ)) ⁻¹' Metric.ball 1 1) := Metric.isOpen_ball.preimage hψc
  have h0 : (0 : ∀ w : RamanujanSelberg.Pl k, w.adicCompletionIntegers k) ∈ (fun y => (g.ψ (ι0 y) : ℂ)) ⁻¹' Metric.ball 1 1 := by
    have : ι0 0 = 0 := rfl
    simp [this]
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU 0 h0
  refine ⟨I, fun x hx1 hxS hxi => ?_⟩
  let y : ∀ w : RamanujanSelberg.Pl k, w.adicCompletionIntegers k := fun w => ⟨x.2 w, (int_iff w _).mp (hxi w)⟩
  have hy : ι0 y = x := ad_ext hx1.symm (by apply RestrictedProduct.ext; intro w; rfl)
  have hpow : ∀ m : ℕ, ‖(g.ψ x : ℂ) ^ m - 1‖ < 1 := by
    intro m
    have hm : (m • y) ∈ (I : Set (RamanujanSelberg.Pl k)).pi u := by
      intro w hw
      have : (m • y) w = 0 := by
        apply Subtype.ext
        show (m • x.2 w : w.adicCompletion k) = 0
        rw [hxS w hw, smul_zero]
      rw [this]; exact (hu w hw).2
    have := hsub hm
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    have hm2 : ι0 (m • y) = m • x := by
      rw [← hy]; exact ad_ext (by show (0 : InfiniteAdeleRing k) = m • 0; rw [smul_zero]) (by apply RestrictedProduct.ext; intro w; rfl)
    rw [hm2, AddChar.map_nsmul_eq_pow] at this
    simpa using this
  have := AdelicSymplecticBasics.no_small (z := (g.ψ x : ℂ)) (Circle.norm_coe _) hpow
  exact Subtype.ext this

theorem two_S : ∃ S : Finset (RamanujanSelberg.Pl k), ∀ w ∉ S, ‖(2 : w.adicCompletion k)‖ = 1 := by
  let h : FiniteAdeleRing (𝓞 k) k := algebraMap k _ (1 / 2 : k)
  have hev := h.2
  have hfin := Filter.eventually_cofinite.mp hev
  refine ⟨hfin.toFinset, fun w hw => ?_⟩
  rw [Set.Finite.mem_toFinset] at hw
  simp only [Set.mem_setOf_eq, not_not] at hw
  have h1 : ‖algebraMap k (w.adicCompletion k) (1 / 2)‖ ≤ 1 := (int_iff w _).mpr hw
  have h2 : ‖(2 : w.adicCompletion k)‖ ≤ 1 := by
    rw [int_iff]
    have : (2 : w.adicCompletion k) = 1 + 1 := by norm_num
    rw [this]; exact add_mem (one_mem _) (one_mem _)
  have h3 : algebraMap k (w.adicCompletion k) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (w.adicCompletion k)) 2, ← map_mul]
    norm_num
  have h4 : ‖algebraMap k (w.adicCompletion k) (1 / 2)‖ * ‖(2 : w.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg (algebraMap k (w.adicCompletion k) (1 / 2)), norm_nonneg (2 : w.adicCompletion k)]

theorem SU_map_ringHom {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (E : ∀ i j : Fin N, i < j → R) :
    (SU E).map f = SU fun i j h => f (E i j h) := by
  ext i j; simp only [SU, map_apply, of_apply]; split_ifs <;> simp

theorem NS_map_ringHom {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (E : ∀ i j : Fin N, i < j → R) :
    (NeumannSeriesInverse E).map f = NeumannSeriesInverse fun i j h => f (E i j h) := by
  have : (NeumannSeriesInverse E).map f = f.mapMatrix (NeumannSeriesInverse E) := rfl
  rw [this, NeumannSeriesInverse, map_sum]
  unfold NeumannSeriesInverse
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_pow]
  show ((SU fun i j h => -E i j h).map f) ^ m = _
  rw [SU_map_ringHom]; simp only [map_neg]

theorem norm_entry_le_one_of_mem_integralGL₂ {w : RamanujanSelberg.Pl k} {N : ℕ} {s : GL (Fin N) (w.adicCompletion k)} (hs : s ∈ RamanujanSelberg.KO w N) (i j : Fin N) :
    ‖s.val i j‖ ≤ 1 ∧ ‖(s⁻¹).val i j‖ ≤ 1 := by
  obtain ⟨h, rfl⟩ := hs
  refine ⟨(int_iff w _).mpr ?_, (int_iff w _).mpr ?_⟩
  · exact (h.val i j).2
  · rw [← map_inv]; exact ((h⁻¹).val i j).2

theorem mem_integralGL_of_norm_entry_le_one {w : RamanujanSelberg.Pl k} {N : ℕ} (s : GL (Fin N) (w.adicCompletion k)) (h1 : ∀ i j, ‖s.val i j‖ ≤ 1)
    (h2 : ∀ i j, ‖(s⁻¹).val i j‖ ≤ 1) : s ∈ RamanujanSelberg.KO w N := by
  let O := w.adicCompletionIntegers k
  let A : Matrix (Fin N) (Fin N) O := of fun i j => ⟨s.val i j, (int_iff w _).mp (h1 i j)⟩
  let B : Matrix (Fin N) (Fin N) O := of fun i j => ⟨(s⁻¹).val i j, (int_iff w _).mp (h2 i j)⟩
  have hinj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin N) (Fin N) O → _) :=
    Matrix.map_injective Subtype.val_injective
  have hA : O.subtype.mapMatrix A = s.val := by ext i j; rfl
  have hB : O.subtype.mapMatrix B = (s⁻¹).val := by ext i j; rfl
  have hAB : A * B = 1 := hinj (by rw [map_mul, hA, hB, map_one]; exact s.mul_inv)
  have hBA : B * A = 1 := hinj (by rw [map_mul, hA, hB, map_one]; exact s.inv_mul)
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  ext i j; rfl

theorem mem_KO_of_eq_UT_of_norm_le_one {w : RamanujanSelberg.Pl k} {N : ℕ} (s : GL (Fin N) (w.adicCompletion k)) (E : ∀ i j : Fin N, i < j → w.adicCompletion k)
    (hs : s.val = UnitriangularOfEntries₂ E) (hE : ∀ i j h, ‖E i j h‖ ≤ 1) : s ∈ RamanujanSelberg.KO w N := by
  let O := w.adicCompletionIntegers k
  let E' : ∀ i j : Fin N, i < j → O := fun i j h => ⟨E i j h, (int_iff w _).mp (hE i j h)⟩
  have hUT : s.val = (UnitriangularOfEntries₂ E').map O.subtype := by rw [hs, map_unitriangularOfEntries]; rfl
  refine mem_integralGL_of_norm_entry_le_one s (fun i j => ?_) (fun i j => ?_)
  · rw [hUT]; exact (int_iff w _).mpr ((UnitriangularOfEntries₂ E') i j).2
  · rw [Matrix.coe_units_inv, hs, inv_unitriangularOfEntries_eq_neumannSeriesInverse]
    have : NeumannSeriesInverse E = (NeumannSeriesInverse E').map O.subtype := by rw [NS_map_ringHom]; rfl
    rw [this]; exact (int_iff w _).mpr ((NeumannSeriesInverse E') i j).2

theorem localComponent_act_one_mem_integralGL (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (x : QL.Tri N → RamanujanSelberg.Ad k) (h1 : ∀ p, ‖(x p).2 w‖ ≤ 1)
    (h2 : ∀ p, ‖(g.c (x p)).2 w‖ ≤ 1) : cpt w (g.act 1 (ux x)) ∈ RamanujanSelberg.KO w N := by
  unfold GlobalChoices.act
  rw [map_mul, map_mul, map_one, mul_one, map_inv]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem_KO_of_eq_UT_of_norm_le_one _ _ (localComponent_unipotentOfEntries w x) fun i j h => h1 _))
    (mem_KO_of_eq_UT_of_norm_le_one _ _ (localComponent_conj_unipotentOfEntries g w x) fun i j h => h2 _)

end ArtinGaloisProofs.LocalOrbitalIntegrals
