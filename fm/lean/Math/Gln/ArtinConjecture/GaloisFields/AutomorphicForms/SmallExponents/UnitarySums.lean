import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par

namespace ArtinGaloisProofs.e_small
variable {x : LocalCorrespondence.LF}

theorem isSum_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {d : ι → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)}
    {s : ι → ℂ} {n : ℕ} {U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum V s U) :
    LocalCorrespondence.WD.IsSum (d := fun k => d (e k)) (fun k => V (e k)) (fun k => s (e k)) U := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨?_, fun k => j (e k), ?_, fun k => hj (e k)⟩
  · rw [hn]; exact (Equiv.sum_comp e d).symm
  · rw [← hsp]; exact Equiv.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin) e

theorem isSum_comp {ι : Type} [Fintype ι] {d : ι → ℕ} {W : ∀ i, LocalCorrespondence.WD x (d i)} {n : ℕ} {U : LocalCorrespondence.WD x n}
    (h : LocalCorrespondence.WD.IsSum W (fun _ => (0 : ℂ)) U) {k : ι → ℕ} {d' : ∀ i, Fin (k i) → ℕ}
    {V : ∀ i l, LocalCorrespondence.WD x (d' i l)} {t : ∀ i, Fin (k i) → ℂ} (hW : ∀ i, LocalCorrespondence.WD.IsSum (V i) (t i) (W i)) :
    LocalCorrespondence.WD.IsSum (ι := Σ i, Fin (k i)) (d := fun p => d' p.1 p.2) (fun p => V p.1 p.2) (fun p => t p.1 p.2) U := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  have hW' : ∀ i, ∃ j' : ∀ l, Matrix (Fin (d i)) (Fin (d' i l)) ℂ, d i = ∑ l, d' i l ∧
      ⨆ l, LinearMap.range (j' l).mulVecLin = ⊤ ∧ ∀ l, (W i).N * j' l = j' l * (V i l).N ∧
        ∀ w, (W i).ρ w * j' l = nrm (t i l) w • (j' l * (V i l).ρ w) := fun i => by
    obtain ⟨a, b, c, e⟩ := hW i
    exact ⟨b, a, c, e⟩
  choose j' hd hsp' hj' using hW'
  refine ⟨?_, fun p => j p.1 * j' p.1 p.2, ?_, fun p => ⟨?_, fun w => ?_⟩⟩
  · rw [hn, Fintype.sum_sigma]; exact Finset.sum_congr rfl (fun i _ => hd i)
  · have key : ∀ i, (⨆ l, LinearMap.range (j i * j' i l).mulVecLin) = LinearMap.range (j i).mulVecLin := by
      intro i
      simp_rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      rw [← Submodule.map_iSup, hsp' i, Submodule.map_top]
    rw [iSup_sigma]
    simp_rw [key]
    exact hsp
  · rw [← Matrix.mul_assoc, (hj p.1).1, Matrix.mul_assoc, (hj' p.1 p.2).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, (hj p.1).2 w, Matrix.smul_mul, Matrix.mul_assoc, (hj' p.1 p.2).2 w]
    simp [LocalCorrespondence.LF.nrm, Matrix.mul_smul, Matrix.mul_assoc]

theorem smallF_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {W : ∀ i, LocalCorrespondence.WD x (d i)} {n : ℕ} {U : LocalCorrespondence.WD x n}
    (h : LocalCorrespondence.WD.IsSum W (fun _ => (0 : ℂ)) U) (hs : ∀ i, SmallF (W i)) : SmallF U := by
  choose k d' V t hV using hs
  let e := (Fintype.equivFin (Σ i, Fin (k i))).symm
  refine ⟨Fintype.card (Σ i, Fin (k i)), fun m => d' (e m).1 (e m).2, fun m => V (e m).1 (e m).2,
    fun m => t (e m).1 (e m).2, fun m => (hV _).1 _, ?_, ?_⟩
  · exact isSum_reindex e (isSum_comp h (fun i => (hV i).2.1))
  · exact isSum_reindex e (isSum_comp h (fun i => (hV i).2.2))

theorem multiset_map_fintype_sum {α β ι : Type} [Fintype ι] (f : α → β) (P : ι → Multiset α) :
    (∑ i, P i).map f = ∑ i, (P i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) P Finset.univ

theorem smallR_sum {ι : Type} [Fintype ι] (P : ι → RealParameter₄) (h : ∀ i, SmallR (P i)) : SmallR (∑ i, P i) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hc
    exact (h i).1 c hi
  · rw [multiset_map_fintype_sum]; exact Finset.sum_congr rfl (fun i _ => (h i).2)

theorem smallC_sum {ι : Type} [Fintype ι] (P : ι → ComplexParameter₅) (h : ∀ i, SmallC (P i)) : SmallC (∑ i, P i) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hc
    exact (h i).1 c hi
  · rw [multiset_map_fintype_sum]; exact Finset.sum_congr rfl (fun i _ => (h i).2)

theorem small_ofSum (r : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) (φ : Fam F)
    (hU : S.Unitary) (hφ : OfSum r S φ) (hf : ∀ i θ, OfForm r (S.f i) θ → Small θ) : Small φ := by
  obtain ⟨θ, hθ, hfin, hre, hco⟩ := hφ
  have hs : ∀ i, Small (θ i) := fun i => hf i (θ i) (hθ i)
  have hx : (fun i => ((S.x i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := funext fun i => by simp [hU i]
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h := hfin v
    rw [hx] at h
    exact smallF_sum h (fun i => (hs i).1 v)
  · rw [hre w hw]
    simp only [hU _, add_zero, Prod.mk.eta, Multiset.map_id']
    exact smallR_sum _ (fun i => (hs i).2.1 w hw)
  · rw [hco w hw]
    simp only [hU _, Complex.ofReal_zero, add_zero, Prod.mk.eta, Multiset.map_id']
    exact smallC_sum _ (fun i => (hs i).2.2 w hw)

end ArtinGaloisProofs.e_small
