import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCutUnitCase.CyclesModuloBoundaries
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCutUnitCase.PolynomialMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularCompressionAlgebra
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

theorem wordPolyEval_algebraMap_comm {k O ι₀ : Type} [Field k] [CommRing O] [Algebra k O] {θ : ι₀ → O} {θ₀ : ι₀ → k}
    (hθ : ∀ ν, θ ν = algebraMap k O (θ₀ ν)) (e : List ι₀ →₀ k) : evalWords id θ e = algebraMap k O (evalWords id θ₀ e) := by
  simp only [evalWords, Finsupp.sum, map_sum, id]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.smul_def, smul_eq_mul, map_mul, map_list_prod, List.map_map]
  congr 2
  exact List.map_congr_left fun ν _ => hθ ν

variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem cut_unit (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} (u : A)
    (odd : 2 < p) (su : Function.Surjective π) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar)
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    (h : IsUnit (t.θ t.Z)) :
    Y.Cut 𝔟 g (u • t.z f fun ν => (op ν).B) (u • t.z f fun ν => (op ν).X) φ 0 := by
  let opE : ι → End Y.E := fun ν => (op ν).E
  let opB : ι → End Y.B := fun ν => (op ν).B
  let opW : ι → End Y.W := fun ν => (op ν).W
  let opX : ι → End Y.X := fun ν => (op ν).X
  let eE := evalWords f (opE ∘ t.lift) t.e
  let eB := evalWords f (opB ∘ t.lift) t.e
  let eW := evalWords f (opW ∘ t.lift) t.e
  let eX := evalWords f (opX ∘ t.lift) t.e
  let e0E := evalWords f (opE ∘ t.lift) t.e₀
  let e0B := evalWords f (opB ∘ t.lift) t.e₀
  let e0W := evalWords f (opW ∘ t.lift) t.e₀
  let e0X := evalWords f (opX ∘ t.lift) t.e₀
  let lE := evalLetters f opE t.ℓ
  let lB := evalLetters f opB t.ℓ
  let lW := evalLetters f opW t.ℓ
  let lX := evalLetters f opX t.ℓ
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have cAug : ∀ ν, IntertwinesModBoundariesUnitCase 𝔟 g Φ.aug ((1 : A) • opB ν) (Φ.c false • opE ν) := fun ν => by
    rw [one_smul]; exact intertwinesModBoundariesUnitCase_of_inter (laws.op_aug ν)
  have cCapB : ∀ ν c, IntertwinesModBoundariesUnitCase 𝔟 (capDeg c) (Φ.capB c) ((1 : A) • opB ν) ((1 : A) • opB ν) := fun ν c => by
    rw [one_smul]; exact intertwinesModBoundariesUnitCase_of_inter (laws.op_capB ν c)
  have cI : ∀ ν ∈ t.own, IntertwinesModBoundariesUnitCase 𝔟 (-g - r) Φ.i₀ (Φ.c true • opE ν) ((1 : A) • opX ν) := fun ν hν => by
    rw [one_smul]; exact intertwinesModBoundariesUnitCase_of_inter (laws.op_i₀ ν hν)
  have cCapX : ∀ ν ∈ t.own, ∀ c, IntertwinesModBoundariesUnitCase 𝔟 (capDeg c) (Φ.capX c) ((1 : A) • opX ν) ((1 : A) • opX ν) := fun ν hν c => by
    rw [one_smul]; exact intertwinesModBoundariesUnitCase_of_inter (laws.op_capX ν hν c)
  have cIncl : ∀ ν, IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.incl) ((1 : A) • opB ν) ((1 : A) • opW ν) := fun ν => by
    rw [one_smul, one_smul]; exact intertwinesModBoundariesUnitCase_mat (op ν).incl
  have cProj : ∀ ν, IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.proj) ((1 : A) • opW ν) ((1 : A) • opX ν) := fun ν => by
    rw [one_smul, one_smul]; exact intertwinesModBoundariesUnitCase_mat (op ν).proj
  have hsupportWords : ∀ w ∈ t.e₀.support, p - 1 ∣ w.length ∧ ∀ ν ∈ w, t.lift ν ∈ t.own := fun w hw =>
    ⟨(t.idem₀.even w hw).1, fun ν hν => (t.le ((t.idem₀.even w hw).2 ν hν)).2⟩
  have eAug : IntertwinesModBoundariesUnitCase 𝔟 g Φ.aug eB eE :=
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩
  have hcommAug : IntertwinesModBoundariesUnitCase 𝔟 g Φ.aug e0B e0E :=
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cAug (t.lift ν)⟩
  have lAug : IntertwinesModBoundariesUnitCase 𝔟 g Φ.aug (lB ^ (p - 1)) (lE ^ (p - 1)) :=
    (intertwinesModBoundariesUnitCase_linearEval_pow (fun ν _ => cAug ν) (p - 1)).scal (hone _) (laws.root false)
  have eCapB : ∀ c, IntertwinesModBoundariesUnitCase 𝔟 (capDeg c) (Φ.capB c) eB eB := fun c =>
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩
  have eIncl : IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.incl) eB eW :=
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cIncl (t.lift ν)⟩
  have hcommIncl : IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.incl) e0B e0W :=
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cIncl (t.lift ν)⟩
  have lIncl : IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.incl) (lB ^ (p - 1)) (lW ^ (p - 1)) :=
    (intertwinesModBoundariesUnitCase_linearEval_pow (fun ν _ => cIncl ν) (p - 1)).scal (hone _) (hone _)
  have eProj : IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.proj) eW eX :=
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cProj (t.lift ν)⟩
  have e0I : IntertwinesModBoundariesUnitCase 𝔟 (-g - r) Φ.i₀ e0E e0X :=
    intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (laws.root true) (hone _) fun w hw => ⟨(hsupportWords w hw).1, fun ν hν => cI _ ((hsupportWords w hw).2 ν hν)⟩
  have lI : IntertwinesModBoundariesUnitCase 𝔟 (-g - r) Φ.i₀ (Φ.c true ^ (p - 3) • lE ^ (p - 3)) ((1 : A) ^ (p - 3) • lX ^ (p - 3)) :=
    intertwinesModBoundariesUnitCase_linearEval_pow (fun ν hν => cI ν (t.support_subset₂ hν)) (p - 3)
  have gCapX : ∀ c, IntertwinesModBoundariesUnitCase 𝔟 (capDeg c) (Φ.capX c) (e0X * lX ^ (p - 3)) (e0X * lX ^ (p - 3)) := fun c =>
    IntertwinesModBoundariesUnitCase.mul (intertwinesModBoundariesUnitCase_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(hsupportWords w hw).1, fun ν hν => cCapX _ ((hsupportWords w hw).2 ν hν) c⟩)
      ((intertwinesModBoundariesUnitCase_linearEval_pow (fun ν hν => cCapX ν (t.support_subset₂ hν) c) (p - 3)).scal (hone _) (hone _))
  let M₀ := evalWords id (t.v ∘ t.lift) t.e₀
  let M₁ := evalWords id (t.v ∘ t.lift) t.e
  let Ml := evalLetters id t.v t.ℓ
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  have rE : IsPolynomiallyRealisedUnitCase π t.v opE M₁ eE := IsPolynomiallyRealisedUnitCase.evalWordPoly_realisedUnitCase sec t.lift t.e
  have r0 : IsPolynomiallyRealisedUnitCase π t.v opE M₀ e0E := IsPolynomiallyRealisedUnitCase.evalWordPoly_realisedUnitCase sec t.lift t.e₀
  have rl : IsPolynomiallyRealisedUnitCase π t.v opE Ml lE := IsPolynomiallyRealisedUnitCase.evalLinear_realisedUnitCase sec t.ℓ
  have rZ : IsPolynomiallyRealisedUnitCase π t.v opE (t.v t.Z) (opE t.Z) := IsPolynomiallyRealisedUnitCase.gen _
  have faith' : ∀ {M x y}, IsPolynomiallyRealisedUnitCase π t.v opE M x → IsPolynomiallyRealisedUnitCase π t.v opE M y → ∀ {i}, ∀ v ∈ cyc Y.E 𝔟 i,
      app x i v - app y i v ∈ boundary₂ Y.E 𝔟 i := by
    rintro M x y ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ i v hv
    have h1 := wordPolyEval_add_and_add π t.v opE (P - Q) Q
    rw [sub_add_cancel] at h1
    have h0 : evalWords π t.v (P - Q) = 0 := by rw [← add_eq_right, ← h1.1, hP, hQ]
    have h2 := null_app (faith _ h0) (add_zero i) hv
    rw [mat_same] at h2
    rw [h1.2, app_add, add_sub_cancel_right]
    exact h2
  have ownT : ∀ {m : ℕ} (ζ : Fin m → k) (𝒮 : Set ι₀), t.𝒯₀ ⊆ 𝒮 → ∀ ν ∈ t.own,
      (t.v ν, t.θ ν) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ 𝒮 1 := by
    intro m ζ 𝒮 h𝒮 ν hν
    refine Submodule.span_le.2 ?_ (t.span ν hν)
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨[a], by simpa using h𝒮 ha, by simp, by simp⟩
  have key0 : ∃ Y₀ y₀, IsPolynomiallyRealisedUnitCase π t.v opE Y₀ y₀ ∧ Y₀ * (M₀ * t.v t.Z * M₀) = M₀ ∧ (M₀ * t.v t.Z * M₀) * Y₀ = M₀ := by
    obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem₀.tri
    have hab' : a.map (algebraMap k O) * b.map (algebraMap k O) = M₀ := by
      rw [← Matrix.map_mul, hab]; exact (wordPolyEval_eq_map_algebraMap hv _).symm
    have hba' : b.map (algebraMap k O) * a.map (algebraMap k O) = 1 := by
      rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hU := tensorSpan_tri hv hθ htri (ownT ζ t.𝒯₀ subset_rfl _ t.Z.2) h fun i hi => by
      have h1 : ζ i ^ (p - 1) = 1 := congrFun hζ i
      rw [pow_one] at hi
      rw [hi, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    rw [← hab']
    exact IsPolynomiallyRealisedUnitCase.corner su hba' (x := e0E) (by rw [hab']; exact r0) (y := e0E * opE t.Z * e0E)
      (by rw [hab']; exact (r0.mul rZ).mul r0) hU
  have key1 : ∃ Y₁ y₁, IsPolynomiallyRealisedUnitCase π t.v opE Y₁ y₁ ∧ Y₁ * (M₁ * (M₀ * Ml ^ (p - 1)) * M₁) = M₁ := by
    obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
    have hab' : a.map (algebraMap k O) * b.map (algebraMap k O) = M₁ := by
      rw [← Matrix.map_mul, hab]; exact (wordPolyEval_eq_map_algebraMap hv _).symm
    have hba' : b.map (algebraMap k O) * a.map (algebraMap k O) = 1 := by
      rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hl : (Ml, evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1 := by
      have h1 : (Ml, evalLetters id t.θ t.ℓ) = ∑ ν ∈ t.ℓ.support, algebraMap k O (t.ℓ ν) • (t.v ν, t.θ ν) := by
        ext <;> simp [Ml, evalLetters, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, algebraMap_smul, Matrix.sum_apply]
      rw [h1]
      exact Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (ownT ζ t.𝒯 (fun a ha => (t.le ha).1) ν (t.support_subset₂ hν))
    have h0 := tensorSpan_evp (v := t.v ∘ t.lift) (θ := t.θ ∘ t.lift) hζ (e := t.e₀) (𝒯 := t.𝒯) fun w hw =>
      ⟨(t.idem₀.even w hw).1, fun ν hν => (t.le ((t.idem₀.even w hw).2 ν hν)).1⟩
    have hU := tensorSpan_tri hv hθ htri (tensorSpan_mul h0 (tensorSpan_pow hl (p - 1)))
      (by
        show IsUnit (evalWords id (t.θ ∘ t.lift) t.e₀ * evalLetters id t.θ t.ℓ ^ (p - 1))
        rw [wordPolyEval_algebraMap_comm hθ, t.idem₀.one, map_one, one_mul]
        exact t.unit.pow _)
      (fun i => by rw [zero_add, one_mul, show ζ i ^ (p - 1) = 1 from congrFun hζ i]; exact one_ne_zero)
    rw [← hab']
    obtain ⟨Y₁, y₁, hy, h1, -⟩ := IsPolynomiallyRealisedUnitCase.corner su hba' (x := eE) (by rw [hab']; exact rE) (y := eE * (e0E * lE ^ (p - 1)) * eE)
      (by rw [hab']; exact (rE.mul (r0.mul (rl.pow _))).mul rE) hU
    exact ⟨Y₁, y₁, hy, h1⟩
  obtain ⟨Y₀, y₀, ry₀, hY₀, hY₀'⟩ := key0
  obtain ⟨Y₁, y₁, ry₁, hY₁⟩ := key1
  have dead : ∀ {a : End Y.B} {a' : End Y.W}, IntertwinesModBoundariesUnitCase 𝔟 0 (mat Y.incl) a a' → ∀ {i}, ∀ y ∈ Y.dead 𝔟 i, app a i y ∈ Y.dead 𝔟 i := by
    intro a a' ha i y hy
    refine ⟨app_cyc a hy.1, ?_⟩
    have h1 := ha.mem (add_zero i) hy.1
    rw [mat_same] at h1
    exact h1.2 (app_mem_boundaries_of_mem a' hy.2)
  have obj55 : ∀ c i j, i + capDeg c = j → ∀ y ∈ Y.dead 𝔟 i, Φ.capB c i j y ∈ Y.dead 𝔟 j := by
    intro c i j hij y hy
    refine ⟨(preserves_of_isChainMap_mat (laws.cap_isChainMap c).1 i j hij).1 y hy.1, ?_⟩
    have h1 := null_app (laws.cap_incl c) hij hy.1
    simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app (Φ.capW c) (mat Y.incl) (add_zero i),
      comp_app (mat Y.incl) (Φ.capB c) hij, mat_same] at h1
    exact (Submodule.sub_mem_iff_right _ ((preserves_of_isChainMap_mat (laws.cap_isChainMap c).2.1 i j hij).2 _ hy.2)).1 h1
  have obj607 : ∀ η i j, i + deg η = j → ∀ y ∈ Y.dead 𝔟 i, word Φ.capB η i j y ∈ Y.dead 𝔟 j := by
    intro η
    induction η with
    | nil =>
      intro i j hij y hy
      obtain rfl : i = j := by simpa [deg] using hij
      simpa [word] using hy
    | cons c η ih =>
      intro i j hij y hy
      rw [deg_cons] at hij
      show (Φ.capB c ∘[deg η] word Φ.capB η) i j y ∈ _
      rw [comp_app _ _ (rfl : i + deg η = _)]
      exact obj55 c _ j (by omega) _ (ih i _ rfl y hy)
  have haugMemBoundary : ∀ i j, i + g = j → ∀ y ∈ Y.dead 𝔟 i, app e0E j (Φ.aug i j y) ∈ boundary₂ Y.E 𝔟 j := by
    intro i j hij y hy
    have hv := (preserves_of_isChainMap_mat laws.augmentation_compatibility i j hij).1 y hy.1
    have h1 := faith' ((ry₀.mul ((r0.mul rZ).mul r0)) ) (hY₀.symm ▸ r0) _ hv
    refine (Submodule.sub_mem_iff_right _ ?_).1 h1
    simp only [app_mul]
    have hy' := dead hcommIncl y hy
    have h2 := null_app laws.Θ_incl hij hy'.1
    simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app Φ.Θ (mat Y.incl) (add_zero i),
      comp_app (mat (op t.Z).E) Φ.aug hij, mat_same] at h2
    have h3 : app (opE t.Z) j (Φ.aug i j (app e0B i y)) ∈ boundary₂ Y.E 𝔟 j :=
      (Submodule.sub_mem_iff_right _ ((preserves_of_isChainMap_mat laws.Theta_isChainMap i j hij).2 _ hy'.2)).1 h2
    have h4 := app_mem_boundaries_of_mem (opE t.Z) (hcommAug i j hij y hy.1)
    rw [map_sub] at h4
    exact app_mem_boundaries_of_mem _ (app_mem_boundaries_of_mem _ ((Submodule.sub_mem_iff_right _ h3).1 h4))
  have eZero : ∀ i j, i + g = j → ∀ y ∈ Y.dead 𝔟 i, app eE j (Φ.aug i j y) ∈ boundary₂ Y.E 𝔟 j := by
    intro i j hij y hy
    have hv := (preserves_of_isChainMap_mat laws.augmentation_compatibility i j hij).1 y hy.1
    have h1 := faith' (ry₁.mul ((rE.mul (r0.mul (rl.pow (p - 1)))).mul rE)) (hY₁.symm ▸ rE) _ hv
    refine (Submodule.sub_mem_iff_right _ ?_).1 h1
    simp only [app_mul]
    refine app_mem_boundaries_of_mem _ (app_mem_boundaries_of_mem _ ?_)
    have h2 := haugMemBoundary i j hij _ (dead lIncl _ (dead eIncl y hy))
    have h3 := lAug i j hij _ (dead eIncl y hy).1
    have h4 := app_mem_boundaries_of_mem (lE ^ (p - 1)) (eAug i j hij y hy.1)
    rw [map_sub] at h4
    have h5 := app_mem_boundaries_of_mem e0E (add_mem h3 h4)
    rw [sub_add_sub_cancel, map_sub] at h5
    exact (Submodule.sub_mem_iff_right _ h2).1 h5
  have lZero : ∀ i, ∀ y ∈ Y.dead 𝔟 i, app lB i (app eB i y) ∈ boundary₂ Y.B 𝔟 i := by
    intro i y hy
    simp only [lB, evalLetters, Finsupp.sum, app_sum, app_smul]
    refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_
    obtain ⟨K, hK, hnull⟩ := laws.ends ν (po hν)
    have h1 := null_app hnull (add_zero i) (app_cyc eB hy.1)
    simp only [Pi.sub_apply, LinearMap.sub_apply, Finset.sum_apply, LinearMap.sum_apply, mat_same] at h1
    refine (Submodule.sub_mem_iff_left _ ?_).1 h1
    refine Submodule.sum_mem _ fun η _ => ?_
    rw [comp_app _ _ (rfl : i + deg η = _), comp_app (K η) Φ.aug (rfl : i + deg η + g = _)]
    refine (preserves_of_isChainMap_mat (hK η) _ i (by omega)).2 _ ?_
    have hw := intertwinesModBoundariesUnitCase_word (fun c => (laws.cap_isChainMap c).1) eCapB η i _ rfl y hy.1
    have h2 := (preserves_of_isChainMap_mat laws.augmentation_compatibility _ _ rfl).2 _ hw
    rw [map_sub] at h2
    refine (Submodule.sub_mem_iff_left _ ?_).1 h2
    have hd := obj607 η i _ rfl y hy
    exact (eAug.mem rfl hd.1).2 (eZero _ _ rfl _ hd)
  have zZero : ∀ i, ∀ y ∈ Y.dead 𝔟 i, app (u • t.z f opB) i y ∈ boundary₂ Y.B 𝔟 i := by
    intro i y hy
    rw [app_smul]
    refine Submodule.smul_mem _ _ ?_
    show app (eB * e0B * lB ^ (p - 1) * eB) i y ∈ _
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ]
    simp only [app_mul]
    exact app_mem_boundaries_of_mem _ (app_mem_boundaries_of_mem _ (app_mem_boundaries_of_mem _ (lZero i y hy)))
  have iZero : ∀ i j, i + (-g - r) = j → ∀ v ∈ cyc Y.E 𝔟 i, Φ.i₀ i j (app e0E i v) ∈ boundary₂ Y.X 𝔟 j := by
    intro i j hij v hv
    have h1 := faith' (((r0.mul rZ).mul r0).mul ry₀) (hY₀'.symm ▸ r0) v hv
    have h2 := (preserves_of_isChainMap_mat laws.iZero_isChainMap i j hij).2 _ h1
    rw [map_sub] at h2
    refine (Submodule.sub_mem_iff_right _ ?_).1 h2
    simp only [app_mul]
    have hx : app e0E i (app y₀ i v) ∈ cyc Y.E 𝔟 i := app_cyc _ (app_cyc _ hv)
    have h3 := null_app laws.i₀_Z hij hx
    simp only [comp_app Φ.i₀ (mat (op t.Z).E) (add_zero i), mat_same] at h3
    exact (e0I.mem hij (app_cyc (opE t.Z) hx)).2 (app_mem_boundaries_of_mem e0X h3)
  have gZero : ∀ (η : List (Cap r)) (i j l : ℤ), i + (-g - r) = j → j + deg η = l → ∀ v ∈ cyc Y.E 𝔟 i,
      app (e0X * lX ^ (p - 3)) l (word Φ.capX η j l (Φ.i₀ i j v)) ∈ boundary₂ Y.X 𝔟 l := by
    intro η i j l hij hjl v hv
    refine ((intertwinesModBoundariesUnitCase_word (fun c => (laws.cap_isChainMap c).2.2) gCapX η).mem hjl ((preserves_of_isChainMap_mat laws.iZero_isChainMap i j hij).1 v hv)).1 ?_
    refine (pres_word (fun c => (laws.cap_isChainMap c).2.2) η j l hjl).2 _ ?_
    rw [app_mul]
    have h1 := app_mem_boundaries_of_mem e0X (lI i j hij v hv)
    rw [one_pow, one_smul, map_sub] at h1
    refine (Submodule.sub_mem_iff_right _ ?_).1 h1
    exact (e0I.mem hij (app_cyc _ hv)).1 (iZero i j hij _ (app_cyc _ hv))
  have projZero : ∀ i, ∀ w ∈ cyc Y.W 𝔟 i, app (u • t.z f opX) i ((Y.proj.f i).hom w) ∈ boundary₂ Y.X 𝔟 i := by
    intro i w hw
    rw [app_smul]
    refine Submodule.smul_mem _ _ ?_
    show app (eX * e0X * lX ^ (p - 1) * eX) i _ ∈ _
    rw [show p - 1 = p - 3 + 2 by omega, pow_add, pow_two]
    simp only [app_mul]
    have h1 := app_mem_boundaries_of_mem eX (app_mem_boundaries_of_mem e0X (app_mem_boundaries_of_mem (lX ^ (p - 3)) (app_mem_boundaries_of_mem lX (app_mem_boundaries_of_mem lX (eProj i i (add_zero i) w hw)))))
    simp only [map_sub, mat_same] at h1
    refine (Submodule.sub_mem_iff_right _ ?_).1 h1
    simp only [lX, evalLetters, Finsupp.sum, app_sum, app_smul, map_sum, map_smul]
    refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ν' hν' => Submodule.smul_mem _ _ ?_)
    refine app_mem_boundaries_of_mem eX ?_
    show app e0X i (app (lX ^ (p - 3)) i _) ∈ _
    rw [← app_mul]
    obtain ⟨K, hK, hnull⟩ := laws.pole ν (po hν) ν' (po hν')
    have h2 := app_mem_boundaries_of_mem (e0X * lX ^ (p - 3)) (null_app hnull (add_zero i) (app_cyc eW hw))
    simp only [Pi.sub_apply, LinearMap.sub_apply, Finset.sum_apply, LinearMap.sum_apply, mat_same, map_sub, map_sum] at h2
    refine (Submodule.sub_mem_iff_left _ ?_).1 h2
    refine Submodule.sum_mem _ fun η _ => ?_
    rw [comp_app _ _ (rfl : i + (g + r - deg η) = _), comp_app (word Φ.capX η) Φ.i₀ (rfl : i + (g + r - deg η) + (-g - r) = _)]
    exact gZero η _ _ i rfl (by omega) _ ((preserves_of_isChainMap_mat (hK η) _ _ rfl).1 _ (app_cyc eW hw))
  refine ⟨projZero, fun i y hy => ⟨0, ?_⟩, fun J i v _ => ?_, fun i y hy hk _ => ?_, fun i v => ⟨0, zero_mem _, ⟨0, ?_⟩, fun J => ?_⟩⟩
  · show app ((u • t.z f opB) * (u • t.z f opB - 1) ^ 0) i y ∈ _
    rw [pow_zero, mul_one]
    exact zZero i y hy
  · simp
  · obtain ⟨n, hn⟩ := hk
    induction n with
    | zero => exact hn
    | succ n ih =>
      refine ih ?_
      have hn' : app ((u • t.z f opB - 1) ^ (n + 1)) i y ∈ boundary₂ Y.B 𝔟 i := hn
      rw [pow_succ, app_mul, app_sub, app_one, map_sub] at hn'
      exact (Submodule.sub_mem_iff_right _ (app_mem_boundaries_of_mem _ (zZero i y hy))).1 hn'
  · simp
  · simp

end ArtinAllFieldsProofs.TriangularCompressionAlgebra
