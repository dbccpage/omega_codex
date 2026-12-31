import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
section
variable {G G' Om T T' : Type} [AddCommGroup G] [AddCommGroup G'] [Field Om] [Fintype T] [Fintype T']
def IsFiniteTransversal (A H : AddSubgroup G) (s : T → G) : Prop := (∀ t, s t ∈ A) ∧ ∀ g ∈ A, ∃! t, g - s t ∈ H

theorem sum_transversal_add_right {A H : AddSubgroup G} {s : T → G} (hs : IsFiniteTransversal A H s) {f : G → Om}
    (hf : ∀ g ∈ A, ∀ h ∈ H, f (g + h) = f g) {z : G} (hz : z ∈ A) : ∑ t, f (s t + z) = ∑ t, f (s t) := by
  choose σ hσ _ using fun t => hs.2 _ (A.add_mem (hs.1 t) hz)
  have hi : Function.Injective σ := fun t t' e => by
    have h := H.sub_mem (hσ t) (hσ t')
    rw [e, show s t + z - s (σ t') - (s t' + z - s (σ t')) = s t - s t' by abel] at h
    exact (hs.2 _ (hs.1 t)).unique (by simp) h
  refine Fintype.sum_bijective σ hi.bijective_of_finite _ _ fun t => ?_
  rw [← hf _ (hs.1 (σ t)) _ (hσ t)]
  congr 1; abel

theorem key_mean_along_surjective_hom {A H : AddSubgroup G} {A' H' : AddSubgroup G'} {s : T → G} {s' : T' → G'} (hs : IsFiniteTransversal A H s)
    (hs' : IsFiniteTransversal A' H' s') {f : G → Om} (hf : ∀ g ∈ A, ∀ h ∈ H, f (g + h) = f g) (φ : G' →+ G)
    (hA : ∀ g ∈ A', φ g ∈ A) (hH : ∀ g ∈ H', φ g ∈ H) (ho : ∀ g ∈ A, ∃ g' ∈ A', φ g' = g) {x : G} (hx : x ∈ A) :
    (Fintype.card T : Om) * ∑ t, f (φ (s' t) + x) = Fintype.card T' * ∑ t, f (s t) := by
  have h1 : ∀ y ∈ A, ∑ t, f (φ (s' t) + y) = ∑ t, f (φ (s' t)) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := ho y hy
    simpa using sum_transversal_add_right hs' (f := fun g => f (φ g))
      (fun g hg h hh => by simpa using hf _ (hA g hg) _ (hH h hh)) hz
  calc _ = ∑ t : T, ∑ t', f (φ (s' t') + s t) := by simp [h1 x hx, h1 _ (hs.1 _)]
    _ = ∑ t' : T', ∑ t, f (s t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [← sum_transversal_add_right hs hf (hA _ (hs'.1 t'))]
      simp only [add_comm]
    _ = _ := by simp
end
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {I I' : Type} [Fintype I] [Fintype I']

theorem boundedAdeles_mono {D D' : B.HDiv ka K} (h : D ≤ D') : PadicSections.K.RrA D ≤ PadicSections.K.RrA D' := by
  intro a ha V t ht
  refine (ha V t ht).trans ?_
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le (neg_le_neg (h V))

variable (ka K I) in
def AdeleVectorSubgroup : AddSubgroup (PlaceIndexedVector ka K I) where
  carrier := {u | AdV u}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun ha hb i => Submodule.add_mem _ (ha i) (hb i)
  neg_mem' := fun ha i => Submodule.neg_mem _ (ha i)

variable (I) in
def DivisorLevelSubgroup (D : B.HDiv ka K) : AddSubgroup (PlaceIndexedVector ka K I) where
  carrier := {u | ∃ y a, InV D a ∧ u = cV y + a}
  zero_mem' := ⟨0, 0, fun _ => Submodule.zero_mem _, by ext; simp [cV]⟩
  add_mem' := by
    rintro _ _ ⟨y, a, h, rfl⟩ ⟨y', a', h', rfl⟩
    exact ⟨y + y', a + a', fun i => Submodule.add_mem _ (h i) (h' i), by ext; simp [cV]; ring⟩
  neg_mem' := by
    rintro _ ⟨y, a, h, rfl⟩
    exact ⟨-y, -a, fun i => Submodule.neg_mem _ (h i), by ext; simp [cV]; ring⟩

theorem isFiniteTransversal_of_isRep {D : B.HDiv ka K} {R : Finset (P ka K → K)} (hR : FunctionFieldLFunctionRoots.IsRep D R) :
    IsFiniteTransversal (AdeleVectorSubgroup ka K I) (DivisorLevelSubgroup I D) (fun (u : I → R) i => (u i).1) := by
  refine ⟨fun u i => hR.1 _ (u i).2, fun g hg => ?_⟩
  choose ρ h1 h2 using fun i => hR.2 _ (hg i)
  choose y hy using fun i => (h1 i).2
  refine ⟨fun i => ⟨ρ i, (h1 i).1⟩, ⟨y, _, hy, by ext; simp [cV, PadicSections.K.PrincipalRepartition]⟩, ?_⟩
  rintro u ⟨y', a, ha, e⟩
  funext i
  refine Subtype.ext (h2 i _ ⟨(u i).2, y' i, ?_⟩)
  convert ha i using 1
  funext V
  have := congrFun (congrFun e i) V
  simp only [cV, PadicSections.K.PrincipalRepartition, Pi.sub_apply, Pi.add_apply] at this ⊢
  rw [this]; ring

theorem card_representatives_ne_zero [CharZero Om] {D : B.HDiv ka K} {R : Finset (P ka K → K)} (hR : FunctionFieldLFunctionRoots.IsRep D R) : (R.card : Om) ≠ 0 := by
  obtain ⟨ρ, h, -⟩ := hR.2 0 (Submodule.zero_mem _)
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨ρ, h.1⟩)

def HasDivisorLevel (D : B.HDiv ka K) (f : PlaceIndexedVector ka K I → Om) : Prop := ∀ u y a, AdV u → InV D a → f (u + cV y + a) = f u

omit [Fintype I] [Field Om] in
theorem hasDivisorLevel_mono {D D' : B.HDiv ka K} {f : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f) (h : D' ≤ D) : HasDivisorLevel D' f :=
  fun u y a hu ha => hf u y a hu fun i => boundedAdeles_mono h (ha i)

theorem average_eq_of_hasAdelicAverage [CharZero Om] (ex : ∀ D : B.HDiv ka K, ∃ R, FunctionFieldLFunctionRoots.IsRep D R) {f : PlaceIndexedVector ka K I → Om} {c : Om}
    (h : HasAdelicAverage f c) : av f = c := by
  obtain ⟨D', h'⟩ : HasAdelicAverage f (av f) := epsilon_spec ⟨c, h⟩
  obtain ⟨D, h⟩ := h
  obtain ⟨R, hR⟩ := ex (D ⊓ D')
  exact mul_left_cancel₀ (pow_ne_zero _ (card_representatives_ne_zero hR)) ((h' _ inf_le_right R hR).symm.trans (h _ inf_le_left R hR))

theorem av_translate_sum_div_card_pow [CharZero Om] {D D' : B.HDiv ka K} {f : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f) {R : Finset (P ka K → K)}
    (hR : FunctionFieldLFunctionRoots.IsRep D R) (φ : PlaceIndexedVector ka K I' →+ PlaceIndexedVector ka K I) (hA : ∀ g, AdV g → AdV (φ g)) (hc : ∀ y, ∃ y', φ (cV y) = cV y')
    (hH : ∀ g, InV D' g → InV D (φ g)) (ho : ∀ g, AdV g → ∃ g', AdV g' ∧ φ g' = g) {x : PlaceIndexedVector ka K I} (hx : AdV x) :
    HasAdelicAverage (fun u => f (φ u + x)) ((∑ u : I → R, f fun i => (u i).1) / (R.card : Om) ^ Fintype.card I) := by
  refine ⟨D', fun E hE R' hR' => ?_⟩
  have h := key_mean_along_surjective_hom (isFiniteTransversal_of_isRep (I := I) hR) (isFiniteTransversal_of_isRep (I := I') hR') (f := f)
    (by rintro g hg _ ⟨y, a, ha, rfl⟩; rw [← add_assoc]; exact hf g y a hg ha) φ hA
    (by
      rintro _ ⟨y, a, ha, rfl⟩
      obtain ⟨y', e⟩ := hc y
      exact ⟨y', φ a, hH a fun i => boundedAdeles_mono hE (ha i), by rw [map_add, e]⟩) ho hx
  simp only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at h
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (card_representatives_ne_zero hR)), mul_comm, h]

theorem hasAdelicAverage_translate [CharZero Om] {D : B.HDiv ka K} {f : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f) {R : Finset (P ka K → K)}
    (hR : FunctionFieldLFunctionRoots.IsRep D R) {x : PlaceIndexedVector ka K I} (hx : AdV x) :
    HasAdelicAverage (fun u => f (u + x)) ((∑ u : I → R, f fun i => (u i).1) / (R.card : Om) ^ Fintype.card I) :=
  av_translate_sum_div_card_pow hf hR (AddMonoidHom.id _) (fun _ h => h) (fun y => ⟨y, rfl⟩) (fun _ h => h) (fun g h => ⟨g, h, rfl⟩) hx

theorem hasAdelicAverage_mean_representatives [CharZero Om] {D : B.HDiv ka K} {f : PlaceIndexedVector ka K I → Om} (hf : HasDivisorLevel D f) {R : Finset (P ka K → K)}
    (hR : FunctionFieldLFunctionRoots.IsRep D R) : HasAdelicAverage f ((∑ u : I → R, f fun i => (u i).1) / (R.card : Om) ^ Fintype.card I) := by
  simpa only [add_zero] using hasAdelicAverage_translate hf hR (x := 0) fun _ => Submodule.zero_mem _

theorem average_eq_mean_representatives [CharZero Om] (ex : ∀ D : B.HDiv ka K, ∃ R, FunctionFieldLFunctionRoots.IsRep D R) {D : B.HDiv ka K} {f : PlaceIndexedVector ka K I → Om}
    (hf : HasDivisorLevel D f) {R : Finset (P ka K → K)} (hR : FunctionFieldLFunctionRoots.IsRep D R) :
    av f = (∑ u : I → R, f fun i => (u i).1) / (R.card : Om) ^ Fintype.card I :=
  average_eq_of_hasAdelicAverage ex (hasAdelicAverage_mean_representatives hf hR)

theorem exists_isRep_of_isGlobalCharacterFrame {gen K0 om} {ψ : AddChar ka Om} (h : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (D : B.HDiv ka K) : ∃ R, FunctionFieldLFunctionRoots.IsRep D R := by
  obtain ⟨_, _, _, _, hW, _⟩ := h
  haveI := (hW.1.1 (K0 - D)).1
  haveI : Finite (B.LSp (K0 - D)) := Module.finite_of_finite ka
  let ph : PadicSections.K.RepartitionSpace ka K → B.LSp (K0 - D) → ka := fun ξ a => om ((a : K) • ξ.1)
  have key : ∀ ξ ρ : PadicSections.K.RepartitionSpace ka K, (∃ f : K, ξ.1 - ρ.1 - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA D) ↔ ph ξ = ph ρ := fun ξ ρ => by
    rw [hW.2.2.2.2.2.2.1 D _ (Submodule.sub_mem _ ξ.2 ρ.2), funext_iff]
    simp only [smul_sub, map_sub, sub_eq_zero, Subtype.forall, ph]
  haveI := Fintype.ofFinite (Set.range ph)
  refine ⟨Finset.univ.image fun w => (Set.rangeSplitting ph w).1, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hξ
    exact Subtype.prop _
  · refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟨ph ⟨ξ, hξ⟩, _, rfl⟩),
      (key ⟨ξ, hξ⟩ _).2 (by rw [Set.apply_rangeSplitting ph])⟩, fun ρ hρ => ?_⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hρ.1
    have := (key ⟨ξ, hξ⟩ _).1 hρ.2
    rw [Set.apply_rangeSplitting ph] at this
    congr 2
    exact Subtype.ext this.symm

theorem exists_smul_mem_boundedAdeles (hd : ∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D) (D : B.HDiv ka K) (c : K) :
    ∃ E : B.HDiv ka K, ∀ a ∈ PadicSections.K.RrA E, c • a ∈ PadicSections.K.RrA D := by
  by_cases hc : c = 0
  · exact ⟨D, fun a _ => by rw [hc, zero_smul]; exact Submodule.zero_mem _⟩
  obtain ⟨E, hE⟩ := hd c hc
  refine ⟨D + E, fun a ha V t ht => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hE V t ht]
  calc _ ≤ V.1.valuation t ^ (E V) * V.1.valuation t ^ (-((D + E) V)) := by gcongr; exact ha V t ht
    _ = _ := by
      rw [← zpow_add₀ (B.Voc_unif_ne_zero V ht)]
      congr 1
      simp only [Finsupp.add_apply]
      ring

variable (ka) in
def MatrixAdeleMap (L : Matrix I I' K) : PlaceIndexedVector ka K I' →+ PlaceIndexedVector ka K I where
  toFun := fun u i V => ∑ j, L i j * u j V
  map_zero' := by ext; simp
  map_add' := fun u v => by ext; simp [mul_add, Finset.sum_add_distrib]

omit [Fintype I] in
theorem matrixAdeleMap_eq (L : Matrix I I' K) (u : PlaceIndexedVector ka K I') (i : I) : MatrixAdeleMap ka L u i = ∑ j, L i j • u j := by
  funext V; simp [MatrixAdeleMap, Finset.sum_apply]

omit [Fintype I] in
theorem matrixAdeleMap_isAdelicFamily (L : Matrix I I' K) (u : PlaceIndexedVector ka K I') (hu : AdV u) : AdV (MatrixAdeleMap ka L u) := fun i => by
  rw [matrixAdeleMap_eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)

theorem adelicFourier_mean_holds : F1 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k h0 I _ f ⟨D, hf⟩
  have ex := exists_isRep_of_isGlobalCharacterFrame h0
  obtain ⟨_, _, _, _, hW, _⟩ := h0
  change HasDivisorLevel D f at hf
  obtain ⟨R, hR⟩ := ex D
  have hm := average_eq_mean_representatives ex hf hR
  have h3 : ∀ c, (∀ u, AdV u → f u = c) → av f = c := fun c hc => by
    rw [hm, Finset.sum_congr rfl fun (u : I → R) _ => hc _ fun i => hR.1 _ (u i).2,
      div_eq_iff (pow_ne_zero _ (card_representatives_ne_zero hR))]
    simp [mul_comm]
  refine ⟨fun c => ⟨fun h => (average_eq_of_hasAdelicAverage ex h).symm, fun h => ?_⟩, fun h => ?_, h3, ?_, fun x hx => ?_, fun I' _ L hL => ?_⟩
  · rw [h, hm]; exact hasAdelicAverage_mean_representatives hf hR
  · by_contra hn
    exact h (h3 0 fun u hu => by_contra fun e => hn ⟨u, hu, e⟩)
  · rintro f' c ⟨D', hf'⟩
    have a1 := hasDivisorLevel_mono hf (inf_le_left : D ⊓ D' ≤ D)
    have a2 := hasDivisorLevel_mono (f := f') hf' (inf_le_right : D ⊓ D' ≤ D')
    have a3 : HasDivisorLevel (D ⊓ D') (c • f + f') := fun u y a hu ha => by
      show c • f _ + f' _ = c • f _ + f' _
      rw [a1 u y a hu ha, a2 u y a hu ha]
    refine ⟨⟨_, a3⟩, ⟨D ⊓ D', fun u y a hu ha => ?_⟩, ?_⟩
    · show f _ * f' _ = f _ * f' _
      rw [a1 u y a hu ha, a2 u y a hu ha]
    · obtain ⟨S, hS⟩ := ex (D ⊓ D')
      rw [average_eq_mean_representatives ex a1 hS, average_eq_mean_representatives ex a2 hS, average_eq_mean_representatives ex a3 hS, ← mul_div_assoc, ← add_div, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      rfl
  · rw [hm]; exact average_eq_of_hasAdelicAverage ex (hasAdelicAverage_translate hf hR hx)
  · choose E hE using fun p : I × I' => exists_smul_mem_boundedAdeles hW.2.2.2.1 D (L p.1 p.2)
    obtain ⟨D', hD'⟩ := (Set.finite_range E).bddBelow
    choose M hM using fun i => hL (Pi.single i 1)
    have h := av_translate_sum_div_card_pow (D' := D') hf hR (MatrixAdeleMap ka L) (matrixAdeleMap_isAdelicFamily L) (fun y => ⟨L.mulVec y, rfl⟩)
      (fun g hg i => by
        rw [matrixAdeleMap_eq]
        exact Submodule.sum_mem _ fun j _ => hE (i, j) _ (boundedAdeles_mono (hD' ⟨(i, j), rfl⟩) (hg j)))
      (fun g hg => ⟨MatrixAdeleMap ka (Matrix.of fun j i => M i j) g, matrixAdeleMap_isAdelicFamily _ g hg, by
        funext i V
        have e : ∀ l, ∑ j, L i j * M l j = (Pi.single l 1 : I → K) i := fun l => congrFun (hM l) i
        show ∑ j, L i j * ∑ l, M l j * g l V = g i V
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, e]
        simp [Pi.single_apply]⟩) (x := 0) fun _ => Submodule.zero_mem _
    simp only [add_zero] at h
    rw [hm]; exact average_eq_of_hasAdelicAverage ex h
end PadicSections.G.FunctionFieldLanglands.B2
