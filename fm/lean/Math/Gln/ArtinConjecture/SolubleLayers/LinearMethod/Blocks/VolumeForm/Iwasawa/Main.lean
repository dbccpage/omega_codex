import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.NaturalComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.Determinant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
namespace ArtinSoluble.L.Blk.IwAux
open Function Filter Topology IsLocalRing
open BlockVolumeForm (NoEps subEps)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R A : Type} [NormedCommRing R] [Algebra (Unr p) R] [cR : Coef p R]
  [CommRing A] [TopologicalSpace A] [Algebra (Unr p) A] {δ : Kˣ →ₜ* Rˣ}

instance : GoodRing p R := by
  have := cR.ultra; have := cR.complete
  refine goodRing fun W m => ?_
  obtain ⟨ε, e, h⟩ := Metric.mem_nhds_iff.1 m
  exact ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one cR.norm_p).eventually_mem (Metric.ball_mem_nhds 0 e)).exists.imp fun n l x =>
    h (mem_ball_zero_iff.2 ((norm_mul_le_of_le le_rfl (cR.norm_le _)).trans_lt (by simpa using l)))

lemma good_adic {I : Ideal A} [IsAdicComplete I A] (h : IsAdic I) (m : (p : A) ∈ I) : GoodRing p A := by
  have : NonarchimedeanRing A := by cases h; exact I.nonarchimedean
  let _ := IsTopologicalAddGroup.rightUniformSpace A
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := h.isAdicComplete_iff.1 ‹_›
  exact goodRing fun W k => (h.hasBasis_nhds_zero.mem_iff.1 k).imp fun n h x => h.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m n))

def mat (χ : K.fixingSubgroup →ₜ* Rˣ) : K.fixingSubgroup →ₜ* Matrix Unit Unit R :=
  ⟨⟨⟨fun g => .of fun _ _ => χ g, by ext; simp⟩, fun _ _ => by ext; simp [Matrix.mul_apply]⟩, continuous_matrix fun _ _ => Units.continuous_val.comp χ.continuous⟩
lemma mat_vec (χ : K.fixingSubgroup →ₜ* Rˣ) (g v) : (mat χ g).mulVec v = (χ g).1 • v := by ext; simp [Matrix.mulVec, dotProduct]; rfl
lemma mem_mat {χ : K.fixingSubgroup →ₜ* Rˣ} {z} : z ∈ cocycles (mat χ) ↔ IsCharacterCocycle₂ χ (z · ()) :=
  and_congr (continuous_pi_iff.trans Unique.forall_iff) (forall₂_congr fun a b => by rw [mat_vec]; exact funext_iff.trans Unique.forall_iff)
lemma mat_eq {χ : K.fixingSubgroup →ₜ* Rˣ} (e : ∀ w, χ (weilToGalois w) = δ (recip w)) (w) : mat χ (weilToGalois w) = ofChar δ w := by ext; exact congrArg Units.val (e w)

lemma cancel (n : NoEps δ) {a b : R} (h : ∀ w, subEps δ w * a = subEps δ w * b) : a = b := by
  simpa using DFunLike.congr_fun (LinearMap.ext_on_range (f := .mulRight R a) (g := .mulRight R b) n h) 1

variable (δ) in
lemma exists_vol : ∃ V : H δ [⋀^Emb p K]→ₗ[R] R, ∀ χ : K.fixingSubgroup →ₜ* Rˣ, (∀ w, χ (weilToGalois w) = δ (recip w)) → NoEps δ → ∀ t (z : Emb p K → _),
    (∀ i, IsCharacterCocycle₂ χ (z i)) → rl χ ⬝ᵥ t * V (fun i => ofGal _ fun g _ => z i g) = Δ t (bd χ) fun i => cochainCoordinates χ (z i) := by
  by_cases h : BlockVolumeForm.IsGal δ ∧ NoEps δ; swap; exact ⟨0, fun χ e n => (h ⟨⟨χ, e⟩, n⟩).elim⟩
  obtain ⟨⟨χ, e⟩, n⟩ := h
  obtain ⟨t, ht⟩ : 1 ∈ LinearMap.range (dotProductBilin R R (rl χ)) :=
    (Ideal.span_le (s := .range (subEps δ)) (I := LinearMap.range (dotProductBilin R R (rl χ)))).2
      (Set.range_subset_iff.2 fun w => ⟨cof χ w, (rl_dotProduct_cof χ w).trans (by rw [e]; rfl)⟩) ((Ideal.eq_top_iff_one _).1 n)
  have h := mat_eq e
  have c (z : cocycles (mat χ)) := mem_mat.1 z.2
  refine (exists_alt (R := R) (Z := cocycles (mat χ)) (H := H δ) (π := ⟨⟨fun z => ofGal _ z.1, fun a b => ofGal_add h a.2 b.2⟩, fun a z => ofGal_smul h z.2 a⟩)
    (fun x => let ⟨z, m, e⟩ := exists_ofGal h x; ⟨⟨z, m⟩, e⟩) ⟨⟨fun z => cochainCoordinates χ (z.1 · ()), fun a b => cochainCoordinates_add (c a).1 (c b).1⟩, fun a z => cochainCoordinates_smul (c z).1 a⟩
    (r := rl χ) (d := bd χ) (t := t) ht (co_sol (co_bd χ)).1 (fun z => (co_sol (c z)).1) fun z o => ((ofGal_eq_zero h z.2).1 o).elim fun v k => ⟨v (), ?_⟩).imp
    fun V k η e' _ t z c => ?_
  · rw [bd, ← cochainCoordinates_smul (co_bd χ).1]; exact congrArg (cochainCoordinates χ) (funext fun g => by simp [k, mat_vec]; ring)
  obtain rfl : χ = η := DFunLike.ext' (denseRange_weilToGalois.equalizer χ.continuous η.continuous (funext fun w => (e w).trans (e' w).symm))
  exact k t fun i => ⟨fun g _ => z i g, mem_mat.2 (c i)⟩

variable (δ) in
def vol : H δ [⋀^Emb p K]→ₗ[R] R := (exists_vol δ).choose

variable [GoodRing p A] {χ : K.fixingSubgroup →ₜ* Aˣ} (f : A →+* R) (cf : Continuous f) (lin : ∀ u, f (algebraMap (Unr p) A u) = algebraMap _ _ u)
  (e : ∀ w, f (χ (weilToGalois w)) = δ (recip w)) (n : NoEps δ)
include lin e in
lemma map_cof (w) : f (rl χ ⬝ᵥ cof χ w) = subEps δ w := by rw [rl_dotProduct_cof, map_sub, e]; exact congrArg _ (lin _)

include cf lin e n in
lemma vol_eq {z : Emb p K → _} (c : ∀ i, IsCharacterCocycle₂ χ (z i)) (w) :
    subEps δ w * vol δ (fun i => ofGal _ fun g _ => f (z i g)) = f (Δ (cof χ w) (bd χ) fun i => cochainCoordinates χ (z i)) := by
  obtain ⟨η, h⟩ : ∃ η : K.fixingSubgroup →ₜ* Rˣ, ∀ g, f (χ g) = η g := ⟨.comp ⟨Units.map f.toMonoidHom, Continuous.units_map _ cf⟩ χ, fun _ => rfl⟩
  obtain ⟨r, k⟩ := natural cf lin h
  rw [← map_cof f lin e, f.map_dotProduct, ← r, vol, (exists_vol δ).choose_spec η (fun w => Units.ext (by rw [← h, e])) n _ (fun i g => f (z i g))
    fun i => ⟨cf.comp (c i).1, fun a b => by simp [(c i).2, h]⟩, map_Δ]
  simp only [← k _ (c _).1, bd, ← k _ (co_bd χ).1]; simp only [comp_def, map_sub, map_one, h]

include cf lin e n in
lemma vol_fox_dotProduct_eq {a : Emb p K → _} {v} (z : ∀ i, rl χ ⬝ᵥ a i = 0) (d : ∀ t, Δ t (bd χ) a = rl χ ⬝ᵥ t * v) :
    vol δ (fun i => ofGal _ fun g _ => f (foxDerivative₂ χ g ⬝ᵥ a i)) = f v := cancel n fun w => by
  rw [vol_eq f cf lin e n fun i => (co_and_crd_fox_dotProduct (z i)).1]; simp only [(co_and_crd_fox_dotProduct (z _)).2]; rw [d, map_mul, map_cof f lin e]

scoped instance : Nonempty (Emb p K) := ⟨K.val⟩

variable (K) in
def iwasawaVolumeForm₂ : BlockVolumeForm.IwasawaVolumeForm K where
  vol := vol
  mero := by
    rintro R _ _ _ δ ⟨χ, e⟩ w x
    choose z c h using fun i => exists_ofGal (mat_eq e) (x i)
    refine ⟨Δ (cof χ w) (bd χ) fun i => cochainCoordinates χ (z i · ()), fun {S _ _ _ f η} k n => ?_⟩
    rw [← vol_eq f k.hom.cont k.hom.comm (fun w => by rw [e, k.eq]) n fun i => mem_mat.1 (c i)]
    exact congrArg (_ * vol η ·) (funext fun i => by rw [comp_apply, ← h]; exact map_ofGal (mat_eq e) k.over (c i))
  span := by
    rintro R _ _ _ δ ⟨χ, e⟩ n o
    obtain ⟨N, a, v, h, rad⟩ := exists_koszul (co_sol (co_bd χ)).1
    have le : Set.range v ⊆ .range (vol δ) := Set.range_subset_iff.2 fun s =>
      ⟨_, vol_fox_dotProduct_eq (.id R) continuous_id (fun _ => rfl) (fun w => congrArg Units.val (e w)) n (h s).1 (h s).2.1⟩
    have t := congrArg₂ (· * ·) o n
    simp only [Ideal.mul_top, Ideal.span_mul_span'] at t
    refine Ideal.radical_eq_top.1 (top_unique (t.ge.trans (Ideal.span_le.2 ?_)))
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := recip_surjective u
    have m := Ideal.radical_mono (Ideal.span_mono le) (rad (foxDerivative₂ χ (weilToGalois u)) (cof χ w))
    rwa [(co_sol (co_bd χ)).2, rl_dotProduct_cof, e, e] at m
  int := by
    intro Λ _ _ _ _ _ _ _ ad np χ
    have := good_adic (p := p) ad np
    obtain ⟨z, b⟩ := co_sol (co_bd χ)
    obtain ⟨N, a, v, h, rad⟩ := exists_koszul z
    have S (M : Type) [AddCommGroup M] [Module Λ M] (n) := sols χ (M ⧸ pw Λ M n) (eventually_of_mem (ad.hasBasis_nhds_zero.mem_of_mem (i := n) trivial) fun r m =>
      (Submodule.mkQ_surjective _).forall.2 fun x => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (by rwa [ringJacobson_eq_maximalIdeal]) trivial))
    let q : Unit ⊕ Option (Emb p K) ≃ NaturalComplexIndex K := (Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm
    refine ⟨N, fun s i g => foxDerivative₂ χ g ⬝ᵥ a s i, v, ⟨fun g => (rows (rl χ) fun i => foxDerivative₂ χ (g i)).det,
      ⟨Unit, inferInstance, inferInstance, _, _, presents (χ := χ.toMonoidHom) q S, fun g => ?_⟩, fun w => Ideal.le_radical ?_, 1, fun s g => ?_⟩,
      fun s i => (co_and_crd_fox_dotProduct ((h s).1 i)).1, fun g w => ?_, fun f _ cf e n s => vol_fox_dotProduct_eq f.toRingHom cf f.commutes e n (h s).1 (h s).2.1⟩
    · refine (Matrix.det_submatrix_equiv_self q _).symm.trans (congrArg Matrix.det ?_); ext (_ | _) <;> rfl
    · exact Set.mem_of_eq_of_mem (rl_dotProduct_cof χ w).symm (mem_minors (span_top S) (fun g => Ideal.subset_span (Set.mem_range.2 ⟨g, rfl⟩)) _)
    · refine (one_mul _).trans ((congrArg Matrix.det ?_).trans ((h s).2.2 _)); ext i (_ | j); exacts [(b _).symm, rfl]
    have m := rad (foxDerivative₂ χ g) (cof χ w)
    rwa [b, rl_dotProduct_cof] at m
end ArtinSoluble.L.Blk.IwAux
