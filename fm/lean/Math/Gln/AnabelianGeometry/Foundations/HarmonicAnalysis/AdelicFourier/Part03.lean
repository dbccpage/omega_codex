import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.ResidueFieldMap
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {I : Type} [Fintype I]
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem pr_cV_eq_apply_sum (y : I → K) (u : PlaceIndexedVector ka K I) : pr om ψ (cV y) u = ψ (∑ i, om (y i • u i)) := by
  rw [← map_sum]; unfold pr; congr 2; funext V; simp [cV, Finset.sum_apply]

theorem pairingCharacter_add (y : I → K) (u v : PlaceIndexedVector ka K I) : pr om ψ (cV y) (u + v) = pr om ψ (cV y) u * pr om ψ (cV y) v := by
  simp only [pr_cV_eq_apply_sum, Pi.add_apply, smul_add, map_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem mem_RrAA_of_mem_RrA {D : B.HDiv ka K} {a : P ka K → K} (h : a ∈ PadicSections.K.RrA D) : a ∈ PadicSections.K.RepartitionSpace ka K :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨D, h⟩)

theorem weilDifferential_const_eq_zero (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (y z : K) : om (y • fun _ => z) = 0 := hW.2.2.2.2.1 (y * z)

theorem hasDivisorLevel_pr_cV_of_annihilates (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {D : B.HDiv ka K} {y : I → K}
    (h : ∀ i, ∀ a ∈ PadicSections.K.RrA D, om (y i • a) = 0) : HasDivisorLevel D (pr om ψ (cV y : PlaceIndexedVector ka K I)) := fun u z a _ ha => by
  rw [pairingCharacter_add, pairingCharacter_add, pr_cV_eq_apply_sum y a, pr_cV_eq_apply_sum y (cV z), Finset.sum_eq_zero fun i _ => h i _ (ha i),
    Finset.sum_eq_zero (f := fun i => om (y i • cV z i)) fun i _ => weilDifferential_const_eq_zero hW (y i) (z i)]
  simp

theorem exists_hasDivisorLevel_pr_cV (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (y : I → K) : ∃ D, HasDivisorLevel D (pr om ψ (cV y : PlaceIndexedVector ka K I)) := by
  choose E hE using fun i => exists_smul_mem_boundedAdeles hW.2.2.2.1 K0 (y i)
  obtain ⟨D, hD⟩ := (Set.finite_range E).bddBelow
  exact ⟨D, hasDivisorLevel_pr_cV_of_annihilates hW fun i a ha => (hW.2.2.2.2.2.1 K0).2 le_rfl _ (hE i a (boundedAdeles_mono (hD ⟨i, rfl⟩) ha))⟩

theorem mem_riemannRochSpace_of_weilDifferential_eq_zero (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {D : B.HDiv ka K} {y : K}
    (h : ∀ a ∈ PadicSections.K.RrA D, om (y • a) = 0) : y ∈ B.LSp (K0 - D) := by
  by_cases hy : y = 0
  · rw [hy]; exact Submodule.zero_mem _
  obtain ⟨E, hE⟩ := hW.2.2.2.1 y hy
  have h1 : D - E ≤ K0 := (hW.2.2.2.2.2.1 _).1 fun b hb => by
    rw [← smul_inv_smul₀ hy b]
    refine h _ fun V t ht => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hE V t ht]
    calc _ ≤ (V.1.valuation t ^ (E V))⁻¹ * V.1.valuation t ^ (-((D - E) V)) := by gcongr; exact hb V t ht
      _ = _ := by
        rw [← zpow_neg, ← zpow_add₀ (B.Voc_unif_ne_zero V ht)]
        congr 1
        simp only [Finsupp.sub_apply]
        ring
  refine Submodule.subset_span fun V t ht => ?_
  rw [hE V t ht]
  refine zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le ?_
  have := h1 V
  simp only [Finsupp.sub_apply] at this ⊢
  omega

theorem exists_weilDifferential_smul_ne_zero (hF : B.IsFunField ka K) (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {y : K} (hy : y ≠ 0) : ∃ D, ∃ a ∈ PadicSections.K.RrA D, om (y • a) ≠ 0 := by
  obtain ⟨V⟩ : Nonempty (P ka K) := PadicSections.G.ResidueLiftLayer.nonempty_place_of_isFunField₃ hF
  by_contra hn
  obtain ⟨E, hE⟩ := hW.2.2.2.1 y⁻¹ (inv_ne_zero hy)
  have h1 : K0 + Finsupp.single V 1 ≤ K0 := (hW.2.2.2.2.2.1 _).1 fun b hb => by
    rw [← smul_inv_smul₀ hy b]
    by_contra e
    refine hn ⟨K0 + Finsupp.single V 1 - E, _, fun W t ht => ?_, e⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hE W t ht]
    calc _ ≤ W.1.valuation t ^ (E W) * W.1.valuation t ^ (-((K0 + Finsupp.single V 1 : B.HDiv ka K) W)) := by
          gcongr; exact hb W t ht
      _ = _ := by
        rw [← zpow_add₀ (B.Voc_unif_ne_zero W ht)]
        congr 1
        simp only [Finsupp.sub_apply]
        ring
  have := h1 V
  simp at this

omit [Fintype I] in
theorem hasDivisorLevel_mul {D : B.HDiv ka K} {f g : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f) (hg : HasDivisorLevel D g) : HasDivisorLevel D (f * g) :=
  fun u y a hu ha => by
    show f _ * g _ = f _ * g _
    rw [hf u y a hu ha, hg u y a hu ha]

theorem average_mul_character_eq_zero (h0 : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {D : B.HDiv ka K} {f : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f)
    {y : I → K} {i : I} {a : P ka K → K} (ha : a ∈ PadicSections.K.RrA D) (hy : om (y i • a) ≠ 0) : av (f * pr om ψ (cV y)) = 0 := by
  have ex := exists_isRep_of_isGlobalCharacterFrame h0
  obtain ⟨_, _, _, _, hW, hψ⟩ := h0
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨D', hD'⟩ := exists_hasDivisorLevel_pr_cV (ψ := ψ) hW y
  have hg := hasDivisorLevel_mul (hasDivisorLevel_mono hf (inf_le_left : D ⊓ D' ≤ D)) (hasDivisorLevel_mono hD' inf_le_right)
  obtain ⟨R, hR⟩ := ex (D ⊓ D')
  let x : PlaceIndexedVector ka K I := Pi.single i ((c / om (y i • a)) • a)
  have hx : InV D x := fun j => by
    by_cases e : j = i
    · subst e; simpa [x] using Submodule.smul_mem _ _ ha
    · simp [x, e]
  have hp : pr om ψ (cV y) x = ψ c := by
    rw [pr_cV_eq_apply_sum, Finset.sum_eq_single i (fun j _ e => by simp [x, e]) (by simp)]
    simp only [x, Pi.single_eq_same]
    rw [smul_comm, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  have h := sum_transversal_add_right (isFiniteTransversal_of_isRep (I := I) hR) (f := f * pr om ψ (cV y))
    (by rintro g hg' _ ⟨y, a, ha, rfl⟩; rw [← add_assoc]; exact hg g y a hg' ha) (z := x) fun j => mem_RrAA_of_mem_RrA (hx j)
  have e : ∀ u, AdV u → (f * pr om ψ (cV y)) (u + x) = ψ c * (f * pr om ψ (cV y)) u := fun u hu => by
    have := hf u 0 x hu hx
    rw [show u + cV 0 = u from add_zero u] at this
    simp only [Pi.mul_apply, pairingCharacter_add, hp, this]; ring
  rw [Finset.sum_congr rfl fun (u : I → R) _ => e _ fun j => hR.1 _ (u j).2, ← Finset.mul_sum] at h
  rw [average_eq_mean_representatives ex hg hR, eq_zero_of_mul_eq_self_left hc h, zero_div]

theorem average_character_eq_ite (h0 : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (y : I → K) :
    av (pr om ψ (cV y : PlaceIndexedVector ka K I)) = if y = 0 then 1 else 0 := by
  split_ifs with hy
  · refine (adelicFourier_mean_holds ka K Om gen K0 om ψ 0 h0 I _ (exists_hasDivisorLevel_pr_cV h0.2.2.2.2.1 y)).2.2.1 1 fun u _ => ?_
    simp [pr_cV_eq_apply_sum, hy]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    obtain ⟨D, a, ha, e⟩ := exists_weilDifferential_smul_ne_zero h0.2.1 h0.2.2.2.2.1 hi
    simpa using average_mul_character_eq_zero h0 (f := 1) (fun _ _ _ _ _ => rfl) ha e

theorem character_orthogonality_sum_eq_zero (hψ : ψ ≠ 1) (L : Submodule ka K) [Fintype L] (u : PlaceIndexedVector ka K I) {i : I} {a : K} (ha : a ∈ L)
    (h : om (a • u i) ≠ 0) : ∑ y : I → L, pr om ψ (cV (-fun i => (y i).1)) u = 0 := by
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  let χ : AddChar (I → L) Om :=
    { toFun := fun y => pr om ψ (cV (-fun i => (y i).1)) u
      map_zero_eq_one' := by simp [pr_cV_eq_apply_sum]
      map_add_eq_mul' := fun y z => by
        simp only [pr_cV_eq_apply_sum, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib, ← map_add, ← add_smul, Pi.neg_apply,
          Pi.add_apply, Submodule.coe_add, neg_add] }
  refine AddChar.sum_eq_zero_of_ne_one (ψ := χ) (AddChar.ne_one_iff.2 ⟨Pi.single i ((-c / om (a • u i)) • ⟨a, ha⟩), ?_⟩)
  show pr om ψ _ u ≠ 1
  rw [pr_cV_eq_apply_sum, Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp)]
  simpa [smul_assoc, div_mul_cancel₀ _ h] using hc

theorem fourier_inversion_at_zero (h0 : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {D : B.HDiv ka K} [Fintype (B.LSp (K0 - D))] {R : Finset (P ka K → K)}
    (hR : FunctionFieldLFunctionRoots.IsRep D R) {f : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f) :
    ∑ y : I → B.LSp (K0 - D), av (f * pr om ψ (cV (-fun i => (y i).1))) =
      f 0 * (Fintype.card (I → B.LSp (K0 - D)) / (R.card : Om) ^ Fintype.card I) := by
  have ex := exists_isRep_of_isGlobalCharacterFrame h0
  obtain ⟨_, _, _, _, hW, hψ⟩ := h0
  have lv : ∀ y : I → B.LSp (K0 - D), HasDivisorLevel D (pr om ψ (cV (-fun i => (y i).1) : PlaceIndexedVector ka K I)) := fun y =>
    hasDivisorLevel_pr_cV_of_annihilates hW fun i a ha => (hW.2.2.2.2.2.2.1 D a (mem_RrAA_of_mem_RrA ha)).1
      ⟨0, by rwa [show a - PadicSections.K.PrincipalRepartition ka (0 : K) = a from sub_zero a]⟩ _ (Submodule.neg_mem _ (y i).2)
  have z0 : AdV (0 : PlaceIndexedVector ka K I) := fun _ => Submodule.zero_mem _
  obtain ⟨t, ht, hu⟩ := (isFiniteTransversal_of_isRep (I := I) hR).2 0 z0
  simp only [zero_sub, neg_mem_iff] at ht hu
  obtain ⟨z, a, ha, e⟩ := ht
  have ev : ∀ g : PlaceIndexedVector ka K I → Om, HasDivisorLevel D g → g (fun i => (t i).1) = g 0 := fun g hg => by
    rw [e, ← hg 0 z a z0 ha, zero_add]
  rw [Finset.sum_congr rfl fun y _ => average_eq_mean_representatives ex (hasDivisorLevel_mul hf (lv y)) hR, ← Finset.sum_div, Finset.sum_comm,
    ← mul_div_assoc, Finset.sum_eq_single t _ (by simp)]
  · simp only [Pi.mul_apply, ev _ hf, ev _ (lv _)]
    simp [pr_cV_eq_apply_sum, mul_comm]
  · intro s _ hs
    simp only [Pi.mul_apply, ← Finset.mul_sum]
    by_contra hn
    have : ∀ i, ∃ w : K, (s i).1 - PadicSections.K.PrincipalRepartition ka w ∈ PadicSections.K.RrA D := fun i =>
      (hW.2.2.2.2.2.2.1 D _ (hR.1 _ (s i).2)).2 fun b hb => by_contra fun e' =>
        hn (by rw [character_orthogonality_sum_eq_zero hψ _ (fun i => (s i).1) hb e', mul_zero])
    choose w hw using this
    exact hs (hu s ⟨w, _, hw, by ext; simp [cV, PadicSections.K.PrincipalRepartition]⟩)

theorem adelic_fourier_orthogonality_holds : F2 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k h0 I _
  refine ⟨fun y => ⟨exists_hasDivisorLevel_pr_cV h0.2.2.2.2.1 y, average_character_eq_ite h0 y⟩, ?_⟩
  rintro f ⟨D, hf⟩
  obtain ⟨R, hR⟩ := exists_isRep_of_isGlobalCharacterFrame h0 D
  have hW := h0.2.2.2.2.1
  have := h0.1
  have := (hW.1.1 (K0 - D)).1
  have : Finite (B.LSp (K0 - D)) := Module.finite_of_finite ka
  have := Fintype.ofFinite (B.LSp (K0 - D))
  let ι : (I → B.LSp (K0 - D)) → I → K := fun y i => (y i).1
  have hι : Function.Injective ι := fun y z e => funext fun i => Subtype.ext (congrFun e i)
  have hs : {y : I → K | av (f * pr om ψ (cV (-y))) ≠ 0} ⊆ (Finset.univ.image ι : Finset _) := fun y hy => by
    have : ∀ i, y i ∈ B.LSp (K0 - D) := fun i => neg_mem_iff.1 (mem_riemannRochSpace_of_weilDifferential_eq_zero hW fun a ha => by_contra fun e =>
      hy (average_mul_character_eq_zero h0 hf (y := -y) (i := i) ha e))
    exact Finset.mem_image.2 ⟨fun i => ⟨y i, this i⟩, Finset.mem_univ _, rfl⟩
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hι.injOn]
  have h1 := fourier_inversion_at_zero h0 hR (I := I) (f := 1) (fun _ _ _ _ _ => rfl)
  simp only [one_mul, average_character_eq_ite h0, Pi.one_apply] at h1
  rw [Finset.sum_eq_single 0 (fun y _ e => if_neg fun e' => e (hι (neg_eq_zero.1 e'))) (by simp),
    if_pos (neg_eq_zero.2 (show ι 0 = 0 from rfl))] at h1
  rw [fourier_inversion_at_zero h0 hR hf, ← h1, mul_one]
end PadicSections.G.FunctionFieldLanglands.B2
