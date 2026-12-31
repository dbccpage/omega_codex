import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.ConvergentSequences
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}

theorem levelwiseAlgebraMap_indicator (X : Set ℕ) : levelwiseAlgebraMap D c (levelIndicator X) = ind X := by
  funext k
  show algebraMap (LevelWeightDiamondAlgebra D c k) (AbstractLevelHeckeAlgebra D c k) (if k ∈ X then 1 else 0) = (ind X : bT D c) k
  rw [ind_apply]; split_ifs <;> simp

theorem levelwiseAlgebraMap_single (n : ℕ) (u : LevelWeightDiamondAlgebra D c n) :
    (levelwiseAlgebraMap D c (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u)) n = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) u := by
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u n) = _
  rw [Pi.single_eq_same]

theorem cohomologyDim_pos_of_occurs {L : Type} [Field L] {H : Type} (C : Cx D c H) (y : bT D c →+* L) (i : ℕ)
    (hR : ArtinGaloisProofs.f7_74.RanksAttained y C) (hO : C.OccursInDegree i y) : 0 < C.hdim y i := by
  obtain ⟨x, hxG, hxB⟩ := hO
  have hle : C.Bc y i ≤ Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i) := by
    intro b hb
    refine Submodule.subset_span ⟨ArtinGaloisProofs.f7_74.mem_Zc_of_mem_Bc hR hb, fun t => ⟨0, ?_⟩⟩
    simpa using hb
  have hlt : C.Bc y i < Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i) :=
    lt_of_le_of_ne hle fun h => hxB (by
      have : x ∈ C.Bc y i := by rw [h]; exact Submodule.subset_span hxG
      exact this)
  unfold Cx.hdim
  exact Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)

theorem ind_one_of_sub {L : Type} [Field L] (y : bT D c →+* L) {X Y : Set ℕ} (hXY : X ⊆ Y) (hX : y (ind X) = 1) :
    y (ind Y) = 1 := by
  have h1 : (ind X : bT D c) * ind Y = ind X := by rw [ind_mul, Set.inter_eq_left.2 hXY]
  have h2 := congrArg y h1
  rw [map_mul, hX, one_mul] at h2
  exact h2

theorem setup [CanP] (hUp : Up) (hH : ConvergentSequencesHensel) (hBc : ArtinGalois.Fam.F8t_gen.UnobstructedFieldExtension) {H : Type} (C : Cx D c H) (h0 : C.FamilyComplexHypotheses)
    (m : ℕ) (hβ : D.β = m + 1) (χ : Arith D) (hχ : IsOfFinOrder χ.μ) (y0 : bT D c →+* Ql B.p) (hG : C.Good y0)
    (hOv : LiesOverCharacter χ y0) (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hf : IsLim y0 f)
    (hocc : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧ C.OccursInDegree D.β ((f n).comp (prT D c n))) :
    ∃ (A' : Type) (_ : CommRing A') (s' : bS D c →+* A') (θ : bT D c →+* A') (e : List (bT D c × A')) (r rD : ℕ → ℕ)
      (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A') (f' : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A')
      (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'), IsFreeSummandComplex C m s' θ e r rD dD f' g ∧
      ∃ (σ : ℕ → (A' →+* Ql B.p)) (ybX : A' →+* Ql B.p), (∀ᶠ n in NatHyperfilter₂, (σ n).comp θ = (f n).comp (prT D c n)) ∧
        ybX.comp θ = y0 ∧ (∀ a', Tendsto (fun n => σ n a') NatHyperfilter₂ (𝓝 (ybX a'))) ∧ 0 < rD (m + 1) ∧
        ∀ᶠ n in NatHyperfilter₂, ∀ i, C.rk n i = r i := by
  classical
  let Φ := ToConvergentSeqHom f y0 hf
  let s : bS D c →+* Cv B.p := Φ.comp (levelwiseAlgebraMap D c)
  let 𝔯 : Ideal (Cv B.p) := RingHom.ker (convergentSeqLimit (p := B.p))
  have : 𝔯.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨convergentSeqConst q, convergentSeqLimit_cst q⟩)
  let ι : Ql B.p →+* 𝔯.ResidueField := (algebraMap (Cv B.p) 𝔯.ResidueField).comp convergentSeqConst
  have hres : ∀ a : Cv B.p, algebraMap (Cv B.p) 𝔯.ResidueField a = ι (convergentSeqLimit a) := by
    intro a
    show _ = algebraMap _ _ (convergentSeqConst (convergentSeqLimit a))
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    show convergentSeqLimit (a - convergentSeqConst (convergentSeqLimit a)) = 0
    rw [map_sub, convergentSeqLimit_cst, sub_self]
  have hιs : Function.Surjective ι := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.algebraMap_residueField_surjective 𝔯 z
    exact ⟨_, (hres a).symm⟩
  let ιE : Ql B.p ≃+* 𝔯.ResidueField := RingEquiv.ofBijective ι ⟨ι.injective, hιs⟩
  let y : bT D c →+* 𝔯.ResidueField := (algebraMap (Cv B.p) 𝔯.ResidueField).comp Φ
  have hyι : y = ι.comp y0 := by
    ext t
    show algebraMap _ _ (Φ t) = ι (y0 t)
    rw [hres, convergentSeqLimit_toConvergentSeqHom]
  have hU0 : C.IsUnobstructed₂ D.β y0 := hG.2.1
  have hU : C.IsUnobstructed₂ D.β y := by rw [hyι]; exact ((hBc B D c H C _ _ ι y0 D.β).1).2 hU0
  have hy : y.comp (levelwiseAlgebraMap D c) = (algebraMap (Cv B.p) 𝔯.ResidueField).comp s := rfl
  obtain ⟨A', _, _, _, ρ, hρ, r, I, hI, θ, e, hr1, hθ, hlift, he, ⟨rD, dD, f', g, hdd, hrD, -, hdf, hdg, hEE, hgf, hfg,
    hspan, hact⟩, hc⟩ := hUp.f62 B D c H C h0 (Cv B.p) s 𝔯 y hy hU.1
  obtain ⟨rfl, -⟩ := hc hU
  let q := RingEquiv.quotientBot A'
  have hq : ∀ a : A', q (Ideal.Quotient.mk ⊥ a) = a := fun a => RingEquiv.quotientBot_mk a
  let θ' : bT D c →+* A' := q.toRingHom.comp θ
  let s' : bS D c →+* A' := (algebraMap (Cv B.p) A').comp s
  have hθ' : θ'.comp (levelwiseAlgebraMap D c) = s' := by
    ext x
    have := RingHom.congr_fun hθ x
    simp only [RingHom.coe_comp, Function.comp_apply] at this ⊢
    show q (θ (levelwiseAlgebraMap D c x)) = _
    rw [this, hq]
    rfl
  have he' : (e.map fun p => p.2 * θ' p.1).sum = 1 := by
    have := congrArg q he
    rw [map_one, map_list_sum, List.map_map] at this
    rw [← this]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, map_mul, hq]
    rfl
  have hlift' : ρ.comp θ' = y := by
    rw [← hlift]
    ext t
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (θ t)
    simp only [RingHom.coe_comp, Function.comp_apply]
    show ρ (q (θ t)) = _
    rw [← ha, hq, Ideal.Quotient.lift_mk]
  have hS : IsFreeSummandComplex C m s' θ' e r rD dD f' g := by
    refine ⟨hr1, hθ', he', hdd, ?_, hdf, hdg, hEE, hgf, hfg, ?_, ?_⟩
    · rw [hβ] at hrD; exact hrD
    · rw [hβ] at hspan
      ext a b
      have h1 : dD (m + 1) a b ∈ (⊥ : Ideal A') := hspan ▸ Ideal.subset_span ⟨a, b, rfl⟩
      simpa using h1
    · intro t
      have h1 := (hact t).1
      rw [hβ] at h1
      ext i j
      have h2 : (g (m + 1) * matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1)) (fun n => C.opT n (t.at n) (m + 1)) * f' (m + 1)) i j =
          q ((θ t • (1 : Matrix (Fin (rD (m + 1))) (Fin (rD (m + 1))) (A' ⧸ ⊥))) i j) := by
        rw [← h1, Matrix.map_apply, hq]
      rw [h2, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
      congr 1
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  obtain ⟨σ, hσ, hconv⟩ := hH B.p (Cv B.p) convergentSeqEval convergentSeqLimit convergentSeqLimit_tendsto (fun a h => Subtype.ext (funext h))
    (fun s l h => ⟨⟨s, l, h⟩, fun _ => rfl⟩) 𝔯 rfl A' ρ hρ
  let ybX : A' →+* Ql B.p := ιE.symm.toRingHom.comp ρ
  have hybX : ybX.comp θ' = y0 := by
    ext t
    show ιE.symm (ρ (θ' t)) = y0 t
    rw [← RingHom.comp_apply ρ θ', hlift', hyι, RingHom.comp_apply]
    exact ιE.symm_apply_apply (y0 t)
  have hconv' : ∀ a', Tendsto (fun n => σ n a') NatHyperfilter₂ (𝓝 (ybX a')) := by
    intro a'
    have h1 := hconv a' (convergentSeqConst (ybX a')) (by
      show ρ a' = ι (ybX a')
      exact (ιE.apply_symm_apply (ρ a')).symm)
    rwa [convergentSeqLimit_cst] at h1
  have hX : y0 (ind {n | ∀ i, C.rk n i = r i}) = 1 := by
    rw [← hybX, RingHom.comp_apply, ← levelwiseAlgebraMap_indicator, ← RingHom.comp_apply θ', hθ']
    show ybX (s' _) = 1
    rw [hr1, map_one]
  have hR : ArtinGaloisProofs.f7_74.RanksAttained y0 C := fun i =>
    (ArtinGaloisProofs.f7_74.hasAttainedRank_of_ind_eq_one y0 (r := r i) (ind_one_of_sub y0 (Y := {n | C.rk n i = r i}) (fun n (hn : ∀ i, C.rk n i = r i) => hn i) hX)).1
  have hrD : 0 < rD (m + 1) := by
    have hfac : PointFactorsThroughQuotient θ y0 ybX := ⟨ybX.comp q.toRingHom, by ext a; simp [q, hq], by
      rw [← hybX]; rfl⟩
    have hsum : (List.map (fun p => ybX p.2 * y0 p.1) e).sum ≠ 0 := by
      have := congrArg ybX he'
      rw [map_list_sum, List.map_map, map_one] at this
      have h3 : (List.map (fun p => ybX p.2 * y0 p.1) e).sum = 1 := by
        rw [← this, ← hybX]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul]
        rfl
      rw [h3]; exact one_ne_zero
    have h4 := ((hact 0).2 (Ql B.p) y0 ybX (by rw [← hybX, RingHom.comp_assoc, hθ']) hsum).2 hfac
    have h5 := cohomologyDim_pos_of_occurs C y0 D.β hR hU0.1.2.1
    rw [h4.2, hβ] at h5
    exact h5
  have hrank : ∀ᶠ n in NatHyperfilter₂, ∀ i, C.rk n i = r i := by
    filter_upwards [hσ] with n hn
    have h1 : σ n (s' (levelIndicator {n | ∀ i, C.rk n i = r i})) = 1 := by rw [hr1, map_one]
    have h2 : σ n (s' (levelIndicator {n | ∀ i, C.rk n i = r i})) = f n (levelwiseAlgebraMap D c (levelIndicator {n | ∀ i, C.rk n i = r i}) n) := by
      show ((σ n).comp (algebraMap (Cv B.p) A')) _ = _
      rw [hn]; rfl
    rw [h2, levelwiseAlgebraMap_indicator, ind_apply] at h1
    by_contra hc
    rw [if_neg (show n ∉ {n | ∀ i, C.rk n i = r i} from hc), map_zero] at h1
    exact zero_ne_one h1
  refine ⟨A', inferInstance, s', θ', e, r, rD, dD, f', g, hS, σ, ybX, ?_, hybX, hconv', hrD, hrank⟩
  let yn : ℕ → bT D c →+* Ql B.p := fun n => (σ n).comp θ'
  have hyns : ∀ᶠ n in NatHyperfilter₂, (yn n).comp (levelwiseAlgebraMap D c) = (convergentSeqEval n).comp s := by
    filter_upwards [hσ] with n hn
    show (σ n).comp (θ'.comp (levelwiseAlgebraMap D c)) = _
    rw [hθ']
    show ((σ n).comp (algebraMap (Cv B.p) A')).comp s = _
    rw [hn]
  have hind : ∀ᶠ n in NatHyperfilter₂, yn n (ind {n}) = 1 := by
    filter_upwards [hyns] with n hn
    rw [← levelwiseAlgebraMap_indicator, ← RingHom.comp_apply, hn]
    show f n (levelwiseAlgebraMap D c (levelIndicator {n}) n) = 1
    rw [levelwiseAlgebraMap_indicator, ind_apply, if_pos (Set.mem_singleton n), map_one]
  let f1 : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p := fun n => if h : yn n (ind {n}) = 1 then lvl (yn n) n h else f n
  have hf1 : ∀ᶠ n in NatHyperfilter₂, (f1 n).comp (prT D c n) = yn n := by
    filter_upwards [hind] with n hn
    simp only [f1, dif_pos hn]
    exact lvl_comp _ _ _
  have hb := (hact 0).2
  have hocc1 : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((f1 n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((f1 n).comp (prT D c n)) := by
    filter_upwards [hf1, hyns, hocc] with n hn hn2 hn3
    refine ⟨?_, ?_⟩
    · have : (f1 n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = (f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) := by
        ext u
        have h1 : f1 n (levelwiseAlgebraMap D c (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u) n) =
            yn n (levelwiseAlgebraMap D c (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u)) :=
          RingHom.congr_fun hn (levelwiseAlgebraMap D c (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u))
        have h2 : yn n (levelwiseAlgebraMap D c (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u)) =
            convergentSeqEval n (s (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u)) :=
          RingHom.congr_fun hn2 (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n u)
        rw [← h1] at h2
        show f1 n (algebraMap _ _ u) = f n (algebraMap _ _ u)
        rw [← levelwiseAlgebraMap_single n u]
        exact h2
      rw [this]; exact hn3.1
    · rw [hn]
      have hfac : PointFactorsThroughQuotient θ (yn n) (σ n) := ⟨(σ n).comp q.toRingHom, by ext a; simp [q, hq], rfl⟩
      refine (hb (Ql B.p) (yn n) (σ n) ?_ ?_).1.2 hfac
      · show (σ n).comp (θ'.comp (levelwiseAlgebraMap D c)) = _
        rw [hθ']
      · have := congrArg (σ n) he'
        rw [map_list_sum, List.map_map, map_one] at this
        have h3 : (List.map (fun p => σ n p.2 * yn n p.1) e).sum = 1 := by
          rw [← this]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          simp only [Function.comp_apply, map_mul]
          rfl
        rw [h3]
        exact one_ne_zero
  have hlim1 : IsLim y0 f1 := by
    intro t
    have h1 : ybX (θ' t) = y0 t := RingHom.congr_fun hybX t
    rw [← h1]
    refine (hconv' (θ' t)).congr' ?_
    filter_upwards [hf1] with n hn
    exact (RingHom.congr_fun hn t).symm
  have hE := (hUp.f73 B D c H C h0 χ y0 hχ hOv hU0.1.2.1).1 hU0.1 f1 f hocc1 hocc hlim1 hf
  filter_upwards [hE, hf1] with n hn1 hn2
  show yn n = _
  rw [← hn2, hn1]

end ArtinGaloisProofs.F8t_cl
