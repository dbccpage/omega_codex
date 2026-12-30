import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.RationalCoordinates
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.UnipotentOrbits

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Support Set Filter Topology Half
open GaussianFoundations.Ideles (Adele arch)
open Function (update)
variable {n j : ℕ} [HasField n] {P : Type} [Divisors P] {E : Type*} [Values E] [Values.IsComplete E] {S : Support P n} (I : Degree S E)
  {c : P → Chain n} {w : ℝ} {l : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {f : Frame n (j + 1) → ℝ} {Λ : Frame n (j + 1)} (h : Leg S c w)

namespace Half

def coords : Frame n j ≃ₜ (Fin j → Fin n → 𝔸) := .piCongrRight fun _ => (adelicCoordinates n).toHomeomorph

@[simp] theorem coords_apply (Λ : Frame n j) (i) : coords Λ i = adelicCoordinates n (Λ i) := rfl

omit [Divisors P] in
theorem near_iff {Q} : Near (halves c w) Q l Λ ↔
    ∃ g : Fin (j + 1) → Test (Fin n) ℝ, (∀ i, (∀ y, 0 ≤ g i y) ∧ g i 0 = 0 ∧ 0 < g i (coords Λ i)) ∧ Q (factors c w .univ g + l) :=
  exists_congr fun _ => and_congr (forall_congr' fun _ => ⟨fun ⟨a, b, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨a, b, d⟩⟩) (by rw [add_comm]; rfl)

theorem mem_domain_iff : coords Λ ∈ domain S c w l ↔ Near (halves c w) S.Proper l Λ := near_iff.symm

include h in
theorem subset_domain (F : Fits S (halves c w) l K) : coords '' K ⊆ domain S c w l := image_subset_iff.2 fun Λ m =>
  (near_iff.1 (F.near Λ m)).imp fun _ => .imp_right (.mk (by simpa [factors, or_imp, forall_and, h.isDiv] using F.div))

theorem isWeight_coords (hf : IsWeight K f) : IsWeight (coords '' K) (f ∘ coords.symm) :=
  ⟨hf.1.comp (map_continuous _), fun z => ⟨_, hf.mem z, coords.apply_symm_apply _⟩⟩

def onFrames (l : Multiset (P → ℝ)) {j : ℕ} : (Frame n (j + 1) → ℝ) →ₗ[ℝ] E := measure I h l ∘ₗ .funLeft ℝ ℝ coords.symm

variable (S c w l) in
def Allowed (f : Frame n (j + 1) → ℝ) : Prop := ∃ K, IsCompact K ∧ IsWeight K f ∧ ∀ Λ ∈ K, coords Λ ∈ domain S c w l ∧ LinearIndependent (Fld n) Λ

variable (l) in
def Keeps (T : Frame n (j + 1) → Frame n (j + 1)) : Prop := ∀ f, Allowed S c w l f → Allowed S c w l (f ∘ T) ∧ onFrames I h l (f ∘ T) = onFrames I h l f

variable {I h} in
theorem Keeps.comp {T U : Frame n (j + 1) → Frame n (j + 1)} (a : Keeps I l h T) (b : Keeps I l h U) : Keeps I l h (T ∘ U) :=
  fun f m => (b _ (a f m).1).imp_right (·.trans (a f m).2)

theorem keeps_scale (i : Fin (j + 1)) (a : (Fld n)ˣ) : Keeps I l h fun Λ => update Λ i (a.1 • Λ i) := by
  have e (a : (Fld n)ˣ) (Λ : Frame n (j + 1)) : coords (update Λ i (a.1 • Λ i)) = scale i a (coords Λ) := funext fun k => by
    obtain rfl | ne := eq_or_ne k i
    exacts [by simp [scale, val_multGL, multIn_adelicCoordinates], by simp [scale, ne]]
  have cont (a : Fld n) : Continuous fun Λ : Frame n (j + 1) => update Λ i (a • Λ i) := by
    simp only [← algebraMap_smul (Adele (Fld n)) a]; fun_prop
  rintro f ⟨K, k, hf, s⟩
  refine ⟨⟨_, k.image (cont a⁻¹.1), ⟨hf.1.comp (cont a), fun z => ⟨_, hf.mem z, by simp⟩⟩, forall_mem_image.2 fun Λ m =>
    ⟨e _ Λ ▸ scale_mem I h i _ (s Λ m).1, ?_⟩⟩, .trans (congrArg (measure I h l) (funext fun v => congrArg f (coords.injective ?_)))
    (measure_scale I h i a (k.image coords.continuous) (image_subset_iff.2 (s · · |>.1)) (isWeight_coords hf)).symm⟩
  · convert (s Λ m).2.units_smul (Pi.mulSingle i a⁻¹) using 1
    ext1 k; obtain rfl | ne := eq_or_ne k i; exacts [by simp [Units.smul_def], by simp [ne]]
  · simp only [e, Homeomorph.apply_symm_apply]

theorem keeps_swap {i k : Fin (j + 1)} (ne : k ≠ i) : Keeps I l h (swap i k) := by
  have e (Λ : Frame n (j + 1)) : coords (swap i k Λ) = swap i k (coords Λ) := funext fun k => by obtain rfl | ne := eq_or_ne k i <;> simp [swap, *]
  have cont : Continuous (swap i k (G := AdelicVector n)) := by unfold swap; fun_prop
  rintro f ⟨K, cK, hf, s⟩
  have z (Λ : Frame n (j + 1)) (m : Λ ∈ K) : coords Λ k ≠ coords Λ i := (adelicCoordinates n).injective.ne ((s Λ m).2.injective.ne ne)
  refine ⟨⟨_, cK.image cont, ⟨hf.1.comp cont, fun z => ⟨_, hf.mem z, swap_swap ne _⟩⟩, forall_mem_image.2 fun Λ m =>
    ⟨e Λ ▸ (exists_swap I h ne (s Λ m).1 (z Λ m)).1, (s Λ m).2.update _ _ ⟨1, one_mem _, .single k 1 - .single i 1, by simp [ne]⟩⟩⟩,
    .trans (congrArg (measure I h l) (funext fun v => congrArg f (coords.injective ?_)))
    (measure_swap I h ne (cK.image coords.continuous) (forall_mem_image.2 fun Λ m => ⟨(s Λ m).1, z Λ m⟩) (isWeight_coords hf)).symm⟩
  simp only [e, Homeomorph.apply_symm_apply]

theorem keeps_shear {i k : Fin (j + 1)} (ne : k ≠ i) (a : Fld n) : Keeps I l h fun Λ => update Λ i (Λ i + a • Λ k) := by
  obtain rfl | z := eq_or_ne a 0
  · simp +contextual [Keeps, Function.comp_def]
  convert (keeps_scale (l := l) I h i (.mk0 a z)).comp ((keeps_swap I h ne).comp (keeps_scale I h i (-(.mk0 a z)⁻¹))) using 1
  ext1 Λ; simp [swap, ne, z, add_comm]

include h in
theorem allowed (F : Fits S (halves c w) l K) (hf : IsWeight K f) : Allowed S c w l f := by
  refine ⟨K, F.compact, hf, fun Λ m => ⟨subset_domain h F ⟨Λ, m, rfl⟩, Fintype.linearIndependent_iff.2 fun a e i => ?_⟩⟩
  refine (map_eq_zero (arch.comp (algebraMap (Fld n) (Adele (Fld n))))).1
    (Fintype.linearIndependent_iff.1 (F.indep Λ m) (fun i => arch (algebraMap _ _ (a i))) (funext fun k => ?_) i)
  replace e := congr(arch ($e k))
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e ⊢
  simpa only [Algebra.smul_def, map_sum, map_mul, map_zero] using e

end Half

def Degree.measures : Measures S (halves c w) E where
  ν l _ := onFrames I h l
  bound F := ((isMeasure I h _).bounded _ (subset_domain h F) (F.compact.image coords.continuous)).imp fun _ B _ hf le => B _ (isWeight_coords hf) fun _ => le _
  bound_cons F H := (exists_bound_cons I h F.div (F.compact.image coords.continuous) (subset_domain h F) H).imp fun _ B u _ d hf le =>
    B u _ _ d (isMeasure I h _) (isWeight_coords hf) fun _ => le _
  add F G hf := measure_add I h (F.compact.image coords.continuous) (subset_domain h F) (subset_domain h G) (isWeight_coords hf)
  smul r F hf := measure_smul I h r (F.compact.image coords.continuous) (subset_domain h F) (isWeight_coords hf)
  null F N hf := measure_null I h (F.compact.image coords.continuous) (subset_domain h F) (isWeight_coords hf)
    (forall_mem_image.2 fun Λ m => near_iff.1 (N Λ m))
  unit F m hf := measure_unit I h m (F.compact.image coords.continuous) (subset_domain h F) (isWeight_coords hf)
  cons {j l K f g} F hf cg ind := by
    obtain rfl | ⟨Λ, m⟩ := K.eq_empty_or_nonempty
    · obtain rfl : f = 0 := funext fun _ => hf.eq_zero id
      simp [← Pi.zero_def]
    refine .trans (congrArg (measure I h l) (funext fun v => ?_)) (measure_cons I h (F.compact.image coords.continuous) (subset_domain h F) (isWeight_coords hf) cg
      fun z => (ind 0 (by simpa) Λ m).ne_zero 0 rfl).symm
    exact congrArg (g · * _) ((adelicCoordinates n).apply_symm_apply (v 0))
  shift {j l K f} γ F hf := by
    have key (s : Finset (Fin j)) : Keeps I l h fun Λ : Frame n (j + 1) => Fin.cons (Λ 0 + ∑ k ∈ s, γ k • Λ k.succ) (Fin.tail Λ) := by
      induction s using Finset.cons_induction with
      | empty => simp +contextual [Keeps, Function.comp_def]
      | cons k s _ ih =>
        convert (keeps_shear I h k.succ_ne_zero (γ k)).comp ih using 1
        ext1 Λ; simp only [Function.comp, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ, Fin.tail, Finset.sum_cons]; abel_nf
    simpa only [algebraMap_smul] using! (key .univ f (allowed h F hf)).2

theorem Degree.measures_prod (F : Fits S (halves c w) l K) {g : Fin (j + 1) → Test (Fin n) ℝ} (s : ∀ Λ, ∏ i, g i (adelicCoordinates n (Λ i)) ≠ 0 → Λ ∈ K) :
    S.Proper (factors c w .univ g + l) ∧ (I.measures h).ν l (fun Λ => ∏ i, g i (adelicCoordinates n (Λ i))) = I.deg (factors c w .univ g + l) :=
  have k := F.compact.image coords.continuous
  have s : ∀ v, tensor g v ≠ 0 → v ∈ coords '' K := coords.surjective.forall.2 fun Λ z => ⟨Λ, s Λ z, rfl⟩
  ⟨(tame_compact I h F.div k (subset_domain h F)).proper s, (isMeasure I h l).eq F.div k (subset_domain h F) (_, _)
    (Submodule.subset_span ⟨g, s, Prod.ext (funext fun v => congrArg (tensor g) (coords.apply_symm_apply v).symm) rfl⟩)⟩

theorem Degree.measures_mul (F : Fits S (halves c w) l K) (hf : IsWeight K f) {γ : Matrix (Fin (j + 1)) (Fin (j + 1)) (Fld n)} (z : γ.det ≠ 0) :
    (I.measures h).ν l (fun Λ => f fun i => ∑ k, γ i k • Λ k) = (I.measures h).ν l f := by
  refine (Matrix.diagonal_transvection_induction_of_det_ne_zero (fun γ => Keeps I l h fun Λ i => ∑ k, γ i k • Λ k) γ z (fun d z => ?_) (fun t => ?_)
    (fun A B _ _ a b => ?_) f (allowed h F hf)).2
  · have key (s : Finset (Fin (j + 1))) : Keeps I l h fun Λ i => if i ∈ s then d i • Λ i else Λ i := by
      induction s using Finset.cons_induction with
      | empty => simp +contextual [Keeps, Function.comp_def]
      | cons k s m ih =>
        convert (keeps_scale I h k (.mk0 (d k) (Finset.prod_ne_zero_iff.1 (Matrix.det_diagonal (d := d) ▸ z) k (by simp)))).comp ih using 1
        ext1 Λ; ext1 i; obtain rfl | ne := eq_or_ne i k; exacts [by simp [m], by simp [ne]]
    simpa [Matrix.diagonal] using key .univ
  · convert keeps_shear (l := l) I h t.hij.symm t.c using 1
    ext1 Λ; ext1 i
    obtain rfl | ne := eq_or_ne t.i i
    · simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, add_smul, Finset.sum_add_distrib, Matrix.one_apply, Matrix.single]
    · simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.one_apply, ne, ne.symm]
  · convert a.comp b using 1
    ext1 Λ; ext1 i
    simp only [Function.comp, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

end FormsAsCovers.Boundary
