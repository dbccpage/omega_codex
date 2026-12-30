import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.PreservedProperties
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_mean
open ArtinGaloisProofs.a5x_avg

local instance bK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r : ℕ}

def Mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℂ) (U : x.G n → ℂ) (W : Ω → x.G n → ℂ) : Prop :=
  LevelW W ∧ (∀ g, Integrable (fun o => f o * W o g) μ) ∧ ∀ g, U g = ∫ o, f o * W o g ∂μ

variable {D} {j : ℕ} {h : r ≤ j} {l : ℕ} {w : (Fin r → x.K) → ℂ}

theorem mean_T {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {U : x.G n → ℂ} {W : Ω → x.G n → ℂ}
    (H : Mean μ f U W) (hw : Continuous w) :
    Mean μ f (T D n r j h l w U) fun o => T D n r j h l w (W o) := by
  obtain ⟨hl, hi, hU⟩ := H
  refine ⟨level hl, ?_⟩
  obtain ⟨V, hV, hW⟩ := hl
  rw [← forall_and]
  intro g
  have hloc : ∀ z₀ : Fin r → x.K, ∃ S, IsOpen S ∧ z₀ ∈ S ∧
      ∀ z ∈ S, ∀ o, W o (g * nG n r j h z) = W o (g * nG n r j h z₀) := by
    intro z₀
    have hc : Continuous fun z => upperUnipotentColumn (x := x) n r j (z - z₀) :=
      (nCol_cont n r j).comp (continuous_id.sub continuous_const)
    obtain ⟨S, hS, hSo, hS0⟩ := mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (x := z₀) (t := V) (by simpa [nCol_zero] using hV))
    refine ⟨S, hSo, hS0, fun z hz o => ?_⟩
    have : nG (x := x) n r j h z = nG n r j h z₀ * nG n r j h (z - z₀) := by
      refine Units.ext ?_
      show upperUnipotentColumn n r j z = upperUnipotentColumn n r j z₀ * upperUnipotentColumn n r j (z - z₀)
      rw [nCol_mul n r j h, add_sub_cancel]
    rw [this, ← mul_assoc]
    exact hW o _ _ (hS hz)
  choose S hSo hS0 hSe using hloc
  have hUe : ∀ a, ∀ z ∈ S a, U (g * nG n r j h z) = U (g * nG n r j h a) := fun a z hz => by
    simp only [hU, hSe a z hz]
  obtain ⟨t, ht⟩ := (box_compact (x := x) (r := r) l).elim_finite_subcover S hSo
    fun z _ => Set.mem_iUnion.2 ⟨z, hS0 z⟩
  suffices key : ∀ s : Finset (Fin r → x.K), ∀ A : Set (Fin r → x.K), MeasurableSet A → A ⊆ box x r l →
      (A ⊆ ⋃ i ∈ s, S i) →
      Integrable (fun o => f o * ∫ z in A, w z * W o (g * nG n r j h z) ∂mu D r) μ ∧
      (∀ o, IntegrableOn (fun z => w z * W o (g * nG n r j h z)) A (mu D r)) ∧
      IntegrableOn (fun z => w z * U (g * nG n r j h z)) A (mu D r) ∧
      (∫ z in A, w z * U (g * nG n r j h z) ∂mu D r) =
        ∫ o, f o * ∫ z in A, w z * W o (g * nG n r j h z) ∂mu D r ∂μ from
    let k := key t _ (box_compact l).measurableSet subset_rfl ht
    ⟨k.1, k.2.2.2⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ hA
    obtain rfl : A = ∅ := Set.subset_eq_empty (by simpa using hA) rfl
    simp
  | @insert a s _ ih =>
    intro A hA hAS hsub
    have hma := (hSo a).measurableSet
    obtain ⟨i1, i2, i3, i4⟩ := ih (A \ S a) (hA.diff hma) (Set.diff_subset.trans hAS) fun z hz => by
      simpa [hz.2] using hsub hz.1
    have hc : ∀ c : ℂ, IntegrableOn (fun z => w z * c) (A ∩ S a) (mu D r) := fun c => by
      have := D.haar
      exact ((hw.mul continuous_const).continuousOn.integrableOn_compact (box_compact l)).mono_set
        (Set.inter_subset_left.trans hAS)
    have split : ∀ (V : x.G n → ℂ), (∀ z ∈ S a, V (g * nG n r j h z) = V (g * nG n r j h a)) →
        IntegrableOn (fun z => w z * V (g * nG n r j h z)) (A \ S a) (mu D r) →
        IntegrableOn (fun z => w z * V (g * nG n r j h z)) A (mu D r) ∧
        (∫ z in A, w z * V (g * nG n r j h z) ∂mu D r) = (∫ z in A ∩ S a, w z ∂mu D r) * V (g * nG n r j h a) +
            ∫ z in A \ S a, w z * V (g * nG n r j h z) ∂mu D r := by
      intro V e hd
      have e' : Set.EqOn (fun z => w z * V (g * nG n r j h z)) (fun z => w z * V (g * nG n r j h a)) (A ∩ S a) :=
        fun z hz => by simp only [e z hz.2]
      have hA' := (hc (V (g * nG n r j h a))).congr_fun e'.symm (hA.inter hma)
      refine ⟨by simpa [Set.inter_union_diff] using hA'.union hd, ?_⟩
      rw [← integral_mul_const, ← setIntegral_congr_fun (hA.inter hma) e',
        ← setIntegral_union Set.disjoint_sdiff_inter.symm (hA.diff hma) hA' hd, Set.inter_union_diff]
    have sW := fun o => split (W o) (fun z hz => hSe a z hz o) (i2 o)
    obtain ⟨u1, u2⟩ := split U (hUe a) i3
    have ef : (fun o => f o * ∫ z in A, w z * W o (g * nG n r j h z) ∂mu D r) = fun o =>
        (∫ z in A ∩ S a, w z ∂mu D r) * (f o * W o (g * nG n r j h a)) +
          f o * ∫ z in A \ S a, w z * W o (g * nG n r j h z) ∂mu D r := by
      funext o
      rw [(sW o).2]
      ring
    refine ⟨?_, fun o => (sW o).1, u1, ?_⟩
    · rw [ef]
      exact ((hi _).const_mul _).add i1
    · rw [ef, integral_add ((hi _).const_mul _) i1, integral_const_mul, ← hU, u2, i4]

theorem columnAverage_eq_weightedMean (c : ℕ) (hc : r ≤ c) (l : ℕ) (V : x.G n → ℂ) :
    columnAverage D n r c l V = T D n r c hc l (fun _ => 1) V := by
  funext g
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [one_mul]
  exact ev_unit V (g * nG n r c hc z)

theorem flatAverage_eq_weightedMean (r' L : ℕ) (V : x.G n → ℂ) : twistedColumnAverage D n r' L V =
    T D n (r' + 1) (r' + 1) le_rfl L (fun z => (D.ψ (-(z (Fin.last r'))) : ℂ)) V := by
  funext g
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * LocalCorrespondence.ev V (g * nG n (r' + 1) (r' + 1) le_rfl z).val = _
  rw [ev_unit]

theorem mean_flat {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {U : x.G n → ℂ} {W : Ω → x.G n → ℂ}
    (H : Mean μ f U W) (r' L : ℕ) : Mean μ f (twistedColumnAverage D n r' L U) fun o => twistedColumnAverage D n r' L (W o) := by
  simp only [flatAverage_eq_weightedMean]
  exact mean_T H (continuous_subtype_val.comp (D.cont.comp (continuous_apply _).neg))

theorem mean_nat {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} (r : ℕ) (lv : ℕ → ℕ) :
    ∀ (L : List ℕ) (U : x.G n → ℂ) (W : Ω → x.G n → ℂ), Mean μ f U W →
      Mean μ f (L.foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) U)
        fun o => L.foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) (W o)
  | [], _, _, H => H
  | a :: L, U, W, H => mean_nat r lv L _ _ (by
      simp only [columnAverage_eq_weightedMean (r + 1 + a) (show r ≤ r + 1 + a by omega)]
      exact mean_T H continuous_const)

end ArtinGaloisProofs.a5x_mean

theorem ArtinGalois.EllipticWhittakerLocal.x4mean_holds : ArtinGalois.EllipticWhittakerLocal.X4mean := by
  unfold ArtinGalois.EllipticWhittakerLocal.X4mean
  intro F k _ _ _ _ _ _ G m r' _ Q Φ E _ L lv g
  obtain ⟨V, hV, hE⟩ := E.level
  have H : ArtinGaloisProofs.a5x_mean.Mean E.μ E.f (Q.InertWhittakerOfTestFunction Φ) E.W :=
    ⟨⟨V, hV, fun o g h hh => (hE o g h hh).1⟩, E.integ, E.mean⟩
  exact (ArtinGaloisProofs.a5x_mean.mean_nat (r' + 1) lv _ _ _ (ArtinGaloisProofs.a5x_mean.mean_flat H r' L)).2.2 g
