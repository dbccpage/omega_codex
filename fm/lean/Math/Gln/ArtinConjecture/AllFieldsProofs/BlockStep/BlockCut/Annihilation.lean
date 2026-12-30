import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem cut_kill (t : Table p ι₀ ι k O) {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} (u : A)
    (odd : 2 < p) (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar)
    (van : ∀ i j, i + (-g - r) = j → ∀ v ∈ cyc Y.E 𝔟 i,
      Φ.i₀ i j (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e₀) i v) ∈ boundary₂ Y.X 𝔟 j) :
    ∀ i, ∀ w ∈ cyc Y.W 𝔟 i, ((u • t.z f fun ν => (op ν).X).f i).hom ((Y.proj.f i).hom w) ∈ boundary₂ Y.X 𝔟 i := by
  let opE : ι → End Y.E := fun ν => (op ν).E
  let opW : ι → End Y.W := fun ν => (op ν).W
  let opX : ι → End Y.X := fun ν => (op ν).X
  let eW := evalWords f (opW ∘ t.lift) t.e
  let eX := evalWords f (opX ∘ t.lift) t.e
  let e0E := evalWords f (opE ∘ t.lift) t.e₀
  let e0X := evalWords f (opX ∘ t.lift) t.e₀
  let lE := evalLetters f opE t.ℓ
  let lX := evalLetters f opX t.ℓ
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have cI : ∀ ν ∈ t.own, IntertwinesModBoundaries 𝔟 (-g - r) Φ.i₀ (Φ.c true • opE ν) ((1 : A) • opX ν) := fun ν hν => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_i₀ ν hν)
  have cCapX : ∀ ν ∈ t.own, ∀ c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capX c) ((1 : A) • opX ν) ((1 : A) • opX ν) := fun ν hν c => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_capX ν hν c)
  have cProj : ∀ ν, IntertwinesModBoundaries 𝔟 0 (mat Y.proj) ((1 : A) • opW ν) ((1 : A) • opX ν) := fun ν => by
    rw [one_smul, one_smul]; exact intertwinesModBoundaries_mat (op ν).proj
  have hsupportWords : ∀ w ∈ t.e₀.support, p - 1 ∣ w.length ∧ ∀ ν ∈ w, t.lift ν ∈ t.own := fun w hw =>
    ⟨(t.idem₀.even w hw).1, fun ν hν => (t.le ((t.idem₀.even w hw).2 ν hν)).2⟩
  have eProj : IntertwinesModBoundaries 𝔟 0 (mat Y.proj) eW eX :=
    intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cProj (t.lift ν)⟩
  have e0I : IntertwinesModBoundaries 𝔟 (-g - r) Φ.i₀ e0E e0X :=
    intertwinesModBoundaries_wordPolyEval (d := p - 1) (laws.root true) (hone _) fun w hw => ⟨(hsupportWords w hw).1, fun ν hν => cI _ ((hsupportWords w hw).2 ν hν)⟩
  have lI : IntertwinesModBoundaries 𝔟 (-g - r) Φ.i₀ (Φ.c true ^ (p - 3) • lE ^ (p - 3)) ((1 : A) ^ (p - 3) • lX ^ (p - 3)) :=
    intertwinesModBoundaries_linearEval_pow (fun ν hν => cI ν (t.support_subset₂ hν)) (p - 3)
  have gCapX : ∀ c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capX c) (e0X * lX ^ (p - 3)) (e0X * lX ^ (p - 3)) := fun c =>
    IntertwinesModBoundaries.mul (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(hsupportWords w hw).1, fun ν hν => cCapX _ ((hsupportWords w hw).2 ν hν) c⟩)
      ((intertwinesModBoundaries_linearEval_pow (fun ν hν => cCapX ν (t.support_subset₂ hν) c) (p - 3)).scal (hone _) (hone _))
  have gZero : ∀ (η : List (Cap r)) (i j l : ℤ), i + (-g - r) = j → j + deg η = l → ∀ v ∈ cyc Y.E 𝔟 i,
      app (e0X * lX ^ (p - 3)) l (word Φ.capX η j l (Φ.i₀ i j v)) ∈ boundary₂ Y.X 𝔟 l := by
    intro η i j l hij hjl v hv
    refine ((intertwinesModBoundaries_word (fun c => (laws.cap_isChainMap c).2.2) gCapX η).mem hjl ((preserves_of_isChainMap laws.iZero_isChainMap i j hij).1 v hv)).1 ?_
    refine (pres_word (fun c => (laws.cap_isChainMap c).2.2) η j l hjl).2 _ ?_
    rw [app_mul]
    have h1 := app_mem_boundaries e0X (lI i j hij v hv)
    rw [one_pow, one_smul, map_sub] at h1
    refine (Submodule.sub_mem_iff_right _ ?_).1 h1
    exact (e0I.mem hij (app_cyc _ hv)).1 (van i j hij _ (app_cyc _ hv))
  intro i w hw
  show app (u • t.z f opX) i ((Y.proj.f i).hom w) ∈ _
  rw [app_smul]
  refine Submodule.smul_mem _ _ ?_
  show app (eX * e0X * lX ^ (p - 1) * eX) i _ ∈ _
  rw [show p - 1 = p - 3 + 2 by omega, pow_add, pow_two]
  simp only [app_mul]
  have h1 := app_mem_boundaries eX (app_mem_boundaries e0X (app_mem_boundaries (lX ^ (p - 3)) (app_mem_boundaries lX (app_mem_boundaries lX (eProj i i (add_zero i) w hw)))))
  simp only [map_sub, mat_same] at h1
  refine (Submodule.sub_mem_iff_right _ ?_).1 h1
  simp only [lX, evalLetters, Finsupp.sum, app_sum, app_smul, map_sum, map_smul]
  refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ν' hν' => Submodule.smul_mem _ _ ?_)
  refine app_mem_boundaries eX ?_
  show app e0X i (app (lX ^ (p - 3)) i _) ∈ _
  rw [← app_mul]
  obtain ⟨K, hK, hnull⟩ := laws.pole ν (po hν) ν' (po hν')
  have h2 := app_mem_boundaries (e0X * lX ^ (p - 3)) (null_app hnull (add_zero i) (app_cyc eW hw))
  simp only [Pi.sub_apply, LinearMap.sub_apply, Finset.sum_apply, LinearMap.sum_apply, mat_same, map_sub, map_sum] at h2
  refine (Submodule.sub_mem_iff_left _ ?_).1 h2
  refine Submodule.sum_mem _ fun η _ => ?_
  rw [comp_app _ _ (rfl : i + (g + r - deg η) = _), comp_app (word Φ.capX η) Φ.i₀ (rfl : i + (g + r - deg η) + (-g - r) = _)]
  exact gZero η _ _ i rfl (by omega) _ ((preserves_of_isChainMap (hK η) _ _ rfl).1 _ (app_cyc eW hw))

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
