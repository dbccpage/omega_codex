import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂ CategoryTheory
open scoped Matrix

variable {A : Type} [CommRing A] {h : ℕ}

def msM {E : Cx A} (deg : Fin h → ℤ) (s : ∀ i, E.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] E.X i) (f : Mat E E) :
    Matrix (Fin h) (Fin h) A :=
  ∑ i ∈ Finset.univ.image deg, LinearMap.toMatrix' (s i ∘ₗ f i i ∘ₗ t i)

abbrev ms {E : Cx A} (deg : Fin h → ℤ) (s : ∀ i, E.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] E.X i) (f : E ⟶ E) :
    Matrix (Fin h) (Fin h) A := msM deg s t (mat f)


theorem blk_apply (deg : Fin h → ℤ) (i : ℤ) (v : Fin h → A) (u : Fin h) :
    blk deg i v u = if deg u = i then v u else 0 := by
  simp [blk, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem toMatrix'_sum_mulVec (s0 : Finset ℤ) (L : ℤ → (Fin h → A) →ₗ[A] (Fin h → A)) (v : Fin h → A) :
    (∑ i ∈ s0, LinearMap.toMatrix' (L i)) *ᵥ v = ∑ i ∈ s0, L i v := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp [Matrix.toLin'_toMatrix']

theorem homologyMatrix_mulVec {E : Cx A} (deg : Fin h → ℤ) (s : ∀ i, E.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] E.X i)
    (ht : ∀ i, t i ∘ₗ blk deg i = t i) (f : Mat E E) (i : ℤ) (v : Fin h → A) (hv : blk deg i v = v) :
    msM deg s t f *ᵥ v = s i (f i i (t i v)) := by
  have z : ∀ i', i' ≠ i → t i' v = 0 := fun i' hi => by
    rw [← LinearMap.congr_fun (ht i') v]
    have : blk deg i' v = 0 := by
      funext u
      rw [blk_apply]
      split_ifs with hu
      · rw [← hv, blk_apply, if_neg (fun e => hi (hu.symm.trans e))]; rfl
      · rfl
    simp [this]
  unfold msM
  rw [toMatrix'_sum_mulVec, Finset.sum_eq_single i]
  · rfl
  · intro b _ hb; simp [z b hb]
  · intro hi
    have : v = 0 := by
      funext u
      rw [← hv, blk_apply, if_neg]
      · rfl
      · intro hu; exact hi (Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩)
    simp [this]

theorem homologyMatrix_eq_of_comp_eq {E : Cx A} (deg : Fin h → ℤ) (s : ∀ i, E.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] E.X i) (f : Mat E E)
    (M : Matrix (Fin h) (Fin h) A) (e : ∀ i, s i ∘ₗ f i i ∘ₗ t i = Matrix.toLin' M ∘ₗ blk deg i) : msM deg s t f = M := by
  have hsum : ∑ i ∈ Finset.univ.image deg, (Matrix.diagonal fun u : Fin h => if deg u = i then (1 : A) else 0) = 1 := by
    ext u v
    rw [Matrix.sum_apply]
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Finset.sum_ite_eq]
      simp
    · simp [huv]
  calc msM deg s t f = ∑ i ∈ Finset.univ.image deg, M * Matrix.diagonal fun u => if deg u = i then (1 : A) else 0 := by
        unfold msM
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e i, blk, ← Matrix.toLin'_mul, LinearMap.toMatrix'_toLin']
    _ = M := by rw [← Finset.mul_sum, hsum, Matrix.mul_one]

structure Model (E : Cx A) (h : ℕ) (γ : A) where
  deg : Fin h → ℤ
  s : ∀ i, E.X i →ₗ[A] (Fin h → A)
  t : ∀ i, (Fin h → A) →ₗ[A] E.X i
  hs : ∀ i, blk deg i ∘ₗ s i = s i
  ht : ∀ i, t i ∘ₗ blk deg i = t i
  hsd : ∀ i, s (i + 1) ∘ₗ (E.d i (i + 1)).hom = 0
  hdt : ∀ i, (E.d i (i + 1)).hom ∘ₗ t i = 0
  hst : ∀ i, s i ∘ₗ t i = γ • blk deg i
  hts : ∀ i, ∃ (ε : A) (a : E.X i →ₗ[A] E.X (i - 1)) (b : E.X (i + 1) →ₗ[A] E.X i), IsUnit ε ∧
    t i ∘ₗ s i - ε • LinearMap.id - (E.d (i - 1) i).hom ∘ₗ a - b ∘ₗ (E.d i (i + 1)).hom = 0

theorem cyc_bot {X : Cx A} {i : ℤ} {x : X.X i} : x ∈ cyc X ⊥ i ↔ dif X i (i + 1) x = 0 := by
  rw [mem_cyc_iff rfl, Submodule.bot_smul, Submodule.mem_bot]

theorem mem_boundaries_bot_iff {X : Cx A} {i : ℤ} {x : X.X i} : x ∈ boundary₂ X ⊥ i ↔ ∃ y, x = dif X (i - 1) i y := by
  rw [mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1)]
  simp only [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero]

theorem chainMap_differential_comm {X Y : Cx A} {n : ℤ} {f : Mat X Y} (hf : IsChainMapMod ⊥ n f) (i i' j j' : ℤ) (e : i + n = j ∧ i + 1 = i' ∧ j + 1 = j') (x : X.X i) :
    f i' j' (dif X i i' x) = n.negOnePow • dif Y j j' (f i j x) := by
  have := hf.entry i i' j j' e
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at this
  simpa using LinearMap.congr_fun this x

namespace Model
variable {E : Cx A} {γ : A} (Mo : Model E h γ)

theorem s_dif (j i : ℤ) (e : j + 1 = i) (x : E.X j) : Mo.s i (dif E j i x) = 0 := by
  subst e; exact LinearMap.congr_fun (Mo.hsd j) x

theorem s_eq_zero_of_mem_boundaries {i : ℤ} {x : E.X i} (hx : x ∈ boundary₂ E ⊥ i) : Mo.s i x = 0 := by
  obtain ⟨y, rfl⟩ := mem_boundaries_bot_iff.1 hx
  exact Mo.s_dif _ _ (sub_add_cancel i 1) y

theorem t_cyc (i : ℤ) (v : Fin h → A) : Mo.t i v ∈ cyc E ⊥ i :=
  cyc_bot.2 (LinearMap.congr_fun (Mo.hdt i) v)

theorem s_blk (i : ℤ) (x : E.X i) : blk Mo.deg i (Mo.s i x) = Mo.s i x := LinearMap.congr_fun (Mo.hs i) x

theorem mulVec_s {f : Mat E E} (hf : IsChainMapMod ⊥ 0 f) {i : ℤ} {ζ : E.X i} (hζ : ζ ∈ cyc E ⊥ i) :
    msM Mo.deg Mo.s Mo.t f *ᵥ Mo.s i ζ = γ • Mo.s i (f i i ζ) := by
  obtain ⟨ε, a, b, -, H⟩ := Mo.hts i
  have ts : ∀ ζ' ∈ cyc E ⊥ i, Mo.t i (Mo.s i ζ') = ε • ζ' + dif E (i - 1) i (a ζ') := fun ζ' h' => by
    have := LinearMap.congr_fun H ζ'
    have d0 : (E.d i (i + 1)).hom ζ' = 0 := cyc_bot.1 h'
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, d0, map_zero, sub_zero,
      LinearMap.zero_apply] at this
    rw [sub_eq_zero] at this
    exact eq_add_of_sub_eq' this
  have sc : ∀ ζ' ∈ cyc E ⊥ i, ε • Mo.s i ζ' = γ • Mo.s i ζ' := fun ζ' h' => by
    have e1 := LinearMap.congr_fun (Mo.hst i) (Mo.s i ζ')
    rw [LinearMap.comp_apply, ts ζ' h', map_add, map_smul, Mo.s_dif _ _ (sub_add_cancel i 1), add_zero, LinearMap.smul_apply,
      Mo.s_blk] at e1
    exact e1
  have hd : f i i (dif E (i - 1) i (a ζ)) = dif E (i - 1) i (f (i - 1) (i - 1) (a ζ)) := by
    simpa using chainMap_differential_comm hf (i - 1) i (i - 1) i (by omega) (a ζ)
  rw [homologyMatrix_mulVec Mo.deg Mo.s Mo.t Mo.ht f i _ (Mo.s_blk i ζ), ts ζ hζ, map_add, map_add, map_smul, map_smul, hd,
    Mo.s_dif _ _ (sub_add_cancel i 1), add_zero]
  exact sc _ (hf.map_cyc hζ i (by omega))

theorem mulVec_s_hom (f : E ⟶ E) {i : ℤ} {ζ : E.X i} (hζ : ζ ∈ cyc E ⊥ i) :
    ms Mo.deg Mo.s Mo.t f *ᵥ Mo.s i ζ = γ • Mo.s i ((f.f i).hom ζ) := by
  rw [ms, Mo.mulVec_s (isCh_zero_mat f) hζ, mat_same]

theorem prod_mulVec_s (L : List (End E)) {i : ℤ} {ζ : E.X i} (hζ : ζ ∈ cyc E ⊥ i) :
    (L.map (ms Mo.deg Mo.s Mo.t)).prod *ᵥ Mo.s i ζ = γ ^ L.length • Mo.s i ((L.prod.f i).hom ζ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      Mo.mulVec_s_hom a (hom_cyc L.prod hζ), List.prod_cons, List.length_cons, pow_succ, smul_smul, End.mul_def]
    simp [mul_comm]

end Model

theorem homologyMatrix_eq_of_degreewise {E : Cx A} (deg : Fin h → ℤ) (s : ∀ i, E.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] E.X i) (f : Mat E E)
    (M : Matrix (Fin h) (Fin h) A) (e : ∀ i, s i ∘ₗ f i i ∘ₗ t i = Matrix.toLin' M ∘ₗ blk deg i) : msM deg s t f = M :=
  homologyMatrix_eq_of_comp_eq deg s t f M e


theorem exists_lift {B W X : Cx A} {incl : B ⟶ W} {proj : W ⟶ X} (hsp : IsSplit incl proj) {j : ℤ} {D : W.X j}
    (hD : D ∈ cyc W ⊥ j) (hp : (proj.f j).hom D ∈ boundary₂ X ⊥ j) :
    ∃ β ∈ cyc B ⊥ j, ∃ q, D = (incl.f j).hom β + dif W (j - 1) j q := by
  obtain ⟨qX, hq⟩ := mem_boundaries_bot_iff.1 hp
  obtain ⟨-, split⟩ := hsp
  obtain ⟨ρ1, σ1, -, hσ1, -⟩ := split (j - 1)
  obtain ⟨ρ, σ, -, -, hsum⟩ := split j
  obtain ⟨ρ', -, hρ', -, -⟩ := split (j + 1)
  have e1 : (proj.f (j - 1)).hom (σ1.hom qX) = qX := by
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hσ1) qX
  set el := D - dif W (j - 1) j (σ1.hom qX) with hel0
  have hpel : (proj.f j).hom el = 0 := by
    rw [hel0, map_sub, hom_dif, e1, hq, sub_self]
  have hel : (incl.f j).hom (ρ.hom el) = el := by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsum) el
    simpa [hpel] using this
  refine ⟨ρ.hom el, ?_, σ1.hom qX, ?_⟩
  · rw [cyc_bot]
    have h1 : (incl.f (j + 1)).hom (dif B j (j + 1) (ρ.hom el)) = 0 :=
      calc (incl.f (j + 1)).hom (dif B j (j + 1) (ρ.hom el)) = dif W j (j + 1) ((incl.f j).hom (ρ.hom el)) := hom_dif incl j (j + 1) _
        _ = dif W j (j + 1) el := by rw [hel]
        _ = 0 := by rw [hel0, map_sub, dif_dif, sub_zero]; exact cyc_bot.1 hD
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hρ') (dif B j (j + 1) (ρ.hom el))
    simpa [h1] using this.symm
  · rw [hel, hel0, sub_add_cancel]

theorem smul_f_hom {K : Cx A} (c : A) (φ : K ⟶ K) (i : ℤ) (a : K.X i) : ((c • φ).f i).hom a = c • (φ.f i).hom a := by
  rfl

variable {r : ℕ} {Y : BoundarySequence A} {ι : Type}

def pE (op : ι → Y.SequenceOperator) (x : List ι) : End Y.E := (x.map fun ν => (op ν).E).prod
def pB (op : ι → Y.SequenceOperator) (x : List ι) : End Y.B := (x.map fun ν => (op ν).B).prod
def pW (op : ι → Y.SequenceOperator) (x : List ι) : End Y.W := (x.map fun ν => (op ν).W).prod
def pX (op : ι → Y.SequenceOperator) (x : List ι) : End Y.X := (x.map fun ν => (op ν).X).prod

section
variable (op : ι → Y.SequenceOperator) (ν : ι) (x : List ι) (i : ℤ)
@[simp] theorem pE_nil_eq_id : pE op [] = 𝟙 _ := rfl
@[simp] theorem pB_nil_eq_id : pB op [] = 𝟙 _ := rfl
@[simp] theorem pW_nil_eq_id : pW op [] = 𝟙 _ := rfl
@[simp] theorem pX_nil_eq_id : pX op [] = 𝟙 _ := rfl
theorem pE_cons_apply (a : Y.E.X i) : ((pE op (ν :: x)).f i).hom a = ((op ν).E.f i).hom (((pE op x).f i).hom a) := by
  simp [pE, End.mul_def]
theorem pB_cons_apply (a : Y.B.X i) : ((pB op (ν :: x)).f i).hom a = ((op ν).B.f i).hom (((pB op x).f i).hom a) := by
  simp [pB, End.mul_def]
theorem pW_cons_apply (a : Y.W.X i) : ((pW op (ν :: x)).f i).hom a = ((op ν).W.f i).hom (((pW op x).f i).hom a) := by
  simp [pW, End.mul_def]
theorem pX_cons_apply (a : Y.X.X i) : ((pX op (ν :: x)).f i).hom a = ((op ν).X.f i).hom (((pX op x).f i).hom a) := by
  simp [pX, End.mul_def]
theorem map_op_eq_self : (x.map fun ν => (op ν).E) = x.map (fun ν => (op ν).E) := rfl
theorem pW_incl_eq_incl_pB (b : Y.B.X i) : ((pW op x).f i).hom ((Y.incl.f i).hom b) = (Y.incl.f i).hom (((pB op x).f i).hom b) := by
  induction x with
  | nil => simp
  | cons ν x ih =>
    rw [pW_cons_apply, ih, pB_cons_apply]
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ => HomologicalComplex.Hom.f φ i) (op ν).incl))
      (((pB op x).f i).hom b)
    simpa using this.symm
theorem pX_proj_eq_proj_pW (w : Y.W.X i) : ((pX op x).f i).hom ((Y.proj.f i).hom w) = (Y.proj.f i).hom (((pW op x).f i).hom w) := by
  induction x with
  | nil => simp
  | cons ν x ih =>
    rw [pX_cons_apply, ih, pW_cons_apply]
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ => HomologicalComplex.Hom.f φ i) (op ν).proj))
      (((pW op x).f i).hom w)
    simpa using this.symm
end

variable {Φ : Maps r Y} {p : ℕ} {g : ℤ} {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator}

theorem i₀_prod (core : Φ.Core p ⊥ g Z dZ op .univ) (x : List ι) {i j : ℤ} (e : i + (-g - r) = j) {ζ : Y.E.X i}
    (hζ : ζ ∈ cyc Y.E ⊥ i) :
    Φ.c true ^ x.length • Φ.i₀ i j (((pE op x).f i).hom ζ) - ((pX op x).f j).hom (Φ.i₀ i j ζ) ∈ boundary₂ Y.X ⊥ j := by
  induction x with
  | nil => simp [(boundary₂ Y.X ⊥ j).zero_mem]
  | cons ν x ih =>
    have hc := (core.op_i₀ ν trivial).map_cyc (hom_cyc (pE op x) hζ) j e
    simp only [Pi.sub_apply, comp_mat_at, mat_comp_at _ _ e, LinearMap.sub_apply, LinearMap.comp_apply] at hc
    rw [smul_f_hom] at hc
    have key : Φ.c true ^ (ν :: x).length • Φ.i₀ i j (((pE op (ν :: x)).f i).hom ζ) - ((pX op (ν :: x)).f j).hom (Φ.i₀ i j ζ) =
        Φ.c true ^ x.length • (Φ.i₀ i j (Φ.c true • ((op ν).E.f i).hom (((pE op x).f i).hom ζ)) -
          ((op ν).X.f j).hom (Φ.i₀ i j (((pE op x).f i).hom ζ))) +
        ((op ν).X.f j).hom (Φ.c true ^ x.length • Φ.i₀ i j (((pE op x).f i).hom ζ) - ((pX op x).f j).hom (Φ.i₀ i j ζ)) := by
      rw [pE_cons_apply, pX_cons_apply]
      simp only [map_smul, map_sub, List.length_cons, pow_succ]
      module
    rw [key]
    exact add_mem (Submodule.smul_mem _ _ hc) (hom_apply_mem_boundaries₃ _ ih)

theorem aug_prod (core : Φ.Core p ⊥ g Z dZ op .univ) (x : List ι) {j i : ℤ} (e : j + g = i) {b : Y.B.X j}
    (hb : b ∈ cyc Y.B ⊥ j) :
    Φ.aug j i (((pB op x).f j).hom b) - Φ.c false ^ x.length • ((pE op x).f i).hom (Φ.aug j i b) ∈ boundary₂ Y.E ⊥ i := by
  induction x with
  | nil => simp [(boundary₂ Y.E ⊥ i).zero_mem]
  | cons ν x ih =>
    have hc := (core.op_aug ν).map_cyc (hom_cyc (pB op x) hb) i e
    simp only [Pi.sub_apply, comp_mat_at, mat_comp_at _ _ e, LinearMap.sub_apply, LinearMap.comp_apply] at hc
    rw [smul_f_hom] at hc
    have key : Φ.aug j i (((pB op (ν :: x)).f j).hom b) - Φ.c false ^ (ν :: x).length • ((pE op (ν :: x)).f i).hom (Φ.aug j i b) =
        (Φ.aug j i (((op ν).B.f j).hom (((pB op x).f j).hom b)) -
          Φ.c false • ((op ν).E.f i).hom (Φ.aug j i (((pB op x).f j).hom b))) +
        Φ.c false • ((op ν).E.f i).hom (Φ.aug j i (((pB op x).f j).hom b) - Φ.c false ^ x.length • ((pE op x).f i).hom (Φ.aug j i b)) := by
      rw [pB_cons_apply, pE_cons_apply]
      simp only [map_smul, map_sub, List.length_cons, pow_succ]
      module
    rw [key]
    exact add_mem hc (Submodule.smul_mem _ _ (hom_apply_mem_boundaries₃ _ ih))

theorem pB_cons_eq_comp (op : ι → Y.SequenceOperator) (ν : ι) (x : List ι) : pB op (ν :: x) = pB op x ≫ (op ν).B := by
  simp [pB, End.mul_def]

theorem inter_cap_letterProd (core : Φ.Core p ⊥ g Z dZ op .univ) (c : Cap r) (x : List ι) :
    Inter ⊥ (capDeg c) (Φ.capB c) (pB op x) (pB op x) := by
  induction x with
  | nil => exact Inter.one
  | cons ν x ih => rw [pB_cons_eq_comp]; exact ih.mul (core.op_capB ν c)

theorem word_letterProd_sub_mem_boundaries (core : Φ.Core p ⊥ g Z dZ op .univ) (η : List (Cap r)) (x : List ι) {j j' : ℤ} (e : j + deg η = j')
    {b : Y.B.X j} (hb : b ∈ cyc Y.B ⊥ j) :
    word Φ.capB η j j' (((pB op x).f j).hom b) - ((pB op x).f j').hom (word Φ.capB η j j' b) ∈ boundary₂ Y.B ⊥ j' := by
  have H := null_word (φ := pB op x) (fun c => (core.cap_isChainMap c).1) (fun c => (core.cap_isChainMap c).1)
    (fun c => inter_cap_letterProd core c x) η
  have := H.map_cyc hb j' e
  simpa [Pi.sub_apply, comp_mat_at, mat_comp_at _ _ e] using this

theorem c_unit (core : Φ.Core p ⊥ g Z dZ op .univ) (hp : 1 < p) (b : Bool) : IsUnit (Φ.c b) := by
  have h1 : Φ.c b ^ (p - 1) = 1 := by
    have := core.root b
    rwa [Ideal.mem_bot, sub_eq_zero] at this
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
  rw [hk, pow_succ] at h1
  exact ⟨⟨Φ.c b, Φ.c b ^ k, by rw [mul_comm]; exact h1, h1⟩, rfl⟩

theorem c_pow (core : Φ.Core p ⊥ g Z dZ op .univ) (b : Bool) {n : ℕ} (hn : p - 1 ∣ n) : Φ.c b ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have := core.root b
  rw [Ideal.mem_bot, sub_eq_zero] at this
  rw [pow_mul, this, one_pow]

def wd (r : ℕ) (a : Fin (r + 1)) : List (Cap r) := ((List.finRange (r + 1)).erase a).map some

theorem len_erase (a : Fin (r + 1)) : ((List.finRange (r + 1)).erase a).length = r := by
  rw [List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]; simp

theorem deg_wd (a : Fin (r + 1)) : deg (wd r a) = r := by
  rw [wd, deg_map_some, len_erase]

theorem alt_wd_ne {a b : Fin (r + 1)} (hb : b ≠ a) : alt (some b :: wd r a) = 0 := by
  have hm : b ∈ (List.finRange (r + 1)).erase a := (List.mem_erase_of_ne hb).2 (List.mem_finRange b)
  obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hm
  have hlen := len_erase a
  unfold alt
  apply Matrix.det_zero_of_row_eq (i := 0) (j := ⟨k + 1, by omega⟩)
  · intro h; have := congrArg Fin.val h; simp at this
  · funext a'
    simp [wd, List.getElem?_map, List.getElem?_eq_getElem hk, hkb]

theorem alt_wd_self (a : Fin (r + 1)) : alt (some a :: wd r a) * alt (some a :: wd r a) = 1 := by
  set L := a :: (List.finRange (r + 1)).erase a with hL
  have hnd : L.Nodup := List.nodup_cons.2 ⟨List.Nodup.not_mem_erase (List.nodup_finRange _), (List.nodup_finRange _).erase _⟩
  have hlen : L.length = r + 1 := by simp [hL]
  have hw : some a :: wd r a = L.map some := by simp [hL, wd]
  set M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := .of fun i a' => if (some a :: wd r a)[i.1]? = some (some a') then 1 else 0 with hM
  have hMe : ∀ i a', M i a' = if L[i.1]'(by omega) = a' then 1 else 0 := fun i a' => by
    simp [hM, hw, List.getElem?_map, List.getElem?_eq_getElem (show i.1 < L.length by omega)]
  have hMM : M * M.transpose = 1 := by
    ext i i'
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hMe, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Matrix.one_apply]
    have := hnd.getElem_inj_iff (i := i.1) (j := i'.1) (hi := by omega) (hj := by omega)
    by_cases h : i = i'
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro e; exact h (Fin.ext (this.1 e))
  have := congrArg Matrix.det hMM
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact this

theorem mat_sum {X Y : Cx A} {α : Type} (s0 : Finset α) (f : α → (X ⟶ Y)) : mat (∑ a ∈ s0, f a) = ∑ a ∈ s0, mat (f a) :=
  map_sum (AddMonoidHom.mk' (mat (X := X) (Y := Y)) mat_add) f s0

def εA (A : Type) [CommRing A] (r : ℕ) (a : Fin (r + 1)) : A := (alt (some a :: wd r a) : A)

theorem εA_sq (a : Fin (r + 1)) : εA A r a * εA A r a = 1 := by
  have := congrArg (Int.cast : ℤ → A) (alt_wd_self a)
  simpa [εA] using this

def WordCombinationW (Φ : Maps r Y) (c : Fin (r + 1) → A) : Mat Y.W Y.W := ∑ a, (c a * εA A r a) • word Φ.capW (wd r a)
def WordCombinationB (Φ : Maps r Y) (c : Fin (r + 1) → A) : Mat Y.B Y.B := ∑ a, (c a * εA A r a) • word Φ.capB (wd r a)

variable (c : Fin (r + 1) → A)

theorem isCh_KW_of_core (core : Φ.Core p ⊥ g Z dZ op .univ) : IsChainMapMod ⊥ r (WordCombinationW Φ c) :=
  IsChainMapMod.sum fun a _ => by have := isCh_deg_word (fun c => (core.cap_isChainMap c).2.1) (wd r a); rw [deg_wd] at this; exact this.smul _

theorem isCh_KB_of_core (core : Φ.Core p ⊥ g Z dZ op .univ) : IsChainMapMod ⊥ r (WordCombinationB Φ c) :=
  IsChainMapMod.sum fun a _ => by have := isCh_deg_word (fun c => (core.cap_isChainMap c).1) (wd r a); rw [deg_wd] at this; exact this.smul _

theorem null_KW_incl_sub_incl_KB (core : Φ.Core p ⊥ g Z dZ op .univ) : Null ⊥ r (WordCombinationW Φ c ∘[0] mat Y.incl - mat Y.incl ∘[r] WordCombinationB Φ c) := by
  have H : ∀ a, Null ⊥ r (word Φ.capW (wd r a) ∘[0] mat Y.incl - mat Y.incl ∘[r] word Φ.capB (wd r a)) := fun a => by
    have := null_word (φ := Y.incl) (fun c => (core.cap_isChainMap c).1) (fun c => (core.cap_isChainMap c).2.1) core.cap_incl (wd r a)
    rwa [deg_wd] at this
  have := Null.sum (s := Finset.univ) fun a _ => (H a).smul (c a * εA A r a)
  refine this.congr fun i j _ => ?_
  simp only [WordCombinationW, WordCombinationB, sum_comp, comp_sum, smul_comp, comp_smul, smul_sub, Finset.sum_sub_distrib]

theorem KB_pB_sub_mem_boundaries (core : Φ.Core p ⊥ g Z dZ op .univ) (x : List ι) {j j' : ℤ} (e : j + r = j') {b : Y.B.X j} (hb : b ∈ cyc Y.B ⊥ j) :
    WordCombinationB Φ c j j' (((pB op x).f j).hom b) - ((pB op x).f j').hom (WordCombinationB Φ c j j' b) ∈ boundary₂ Y.B ⊥ j' := by
  have key : WordCombinationB Φ c j j' (((pB op x).f j).hom b) - ((pB op x).f j').hom (WordCombinationB Φ c j j' b) =
      ∑ a, (c a * εA A r a) • (word Φ.capB (wd r a) j j' (((pB op x).f j).hom b) - ((pB op x).f j').hom (word Φ.capB (wd r a) j j' b)) := by
    simp only [WordCombinationB, Finset.sum_apply, LinearMap.sum_apply, Pi.smul_apply, LinearMap.smul_apply, map_sum, map_smul, smul_sub,
      Finset.sum_sub_distrib]
  rw [key]
  exact sum_mem fun a _ => Submodule.smul_mem _ _ (word_letterProd_sub_mem_boundaries core (wd r a) x (by rw [deg_wd]; exact e) hb)

theorem null_wordCombination_sub_sum (core : Φ.Core p ⊥ g Z dZ op .univ) :
    Null ⊥ 0 (Φ.Θ ∘[r] WordCombinationW Φ c ∘[-g - r] Φ.m - mat (∑ k, c k • dZ k)) := by
  have H : ∀ a, Null ⊥ 0 (Φ.Θ ∘[r] word Φ.capW (wd r a) ∘[-g - r] Φ.m - εA A r a • mat (dZ a)) := fun a => by
    have := core.mirror (wd r a) (deg_wd a)
    have e : ∑ b, alt (some b :: wd r a) • mat (dZ b) = alt (some a :: wd r a) • mat (dZ a) :=
      Finset.sum_eq_single a (fun b _ hb => by rw [alt_wd_ne hb, zero_smul]) (fun h => absurd (Finset.mem_univ a) h)
    rw [e, ← Int.cast_smul_eq_zsmul A] at this
    exact this
  have := Null.sum (s := Finset.univ) fun a _ => (H a).smul (c a * εA A r a)
  refine this.congr fun i j _ => ?_
  have e2 : ∀ a, (c a * εA A r a) • εA A r a • mat (dZ a) = c a • mat (dZ a) := fun a => by
    rw [smul_smul, mul_assoc, εA_sq, mul_one]
  simp only [WordCombinationW, sum_comp, comp_sum, smul_comp, comp_smul, smul_sub, Finset.sum_sub_distrib, e2, mat_sum, mat_smul]

theorem cols_eq {M N : Matrix (Fin h) (Fin h) A} (H : ∀ u, M *ᵥ Pi.single u 1 = N *ᵥ Pi.single u 1) : M = N := by
  ext a u
  have := congrFun (H u) a
  simpa [Matrix.mulVec_single] using this

theorem blk_single (deg : Fin h → ℤ) (u : Fin h) : blk deg (deg u) (Pi.single u (1 : A)) = Pi.single u 1 := by
  funext u'
  rw [blk_apply]
  by_cases e : u' = u
  · subst e; simp
  · simp [e]

theorem Model.s_congr {E : Cx A} {γ : A} (Mo : Model E h γ) {i : ℤ} {x x' : E.X i} (hx : x - x' ∈ boundary₂ E ⊥ i) :
    Mo.s i x = Mo.s i x' := by
  have := Mo.s_eq_zero_of_mem_boundaries hx
  rwa [map_sub, sub_eq_zero] at this

def LetterTransferMap (Φ : Maps r Y) (op : ι → Y.SequenceOperator) (g : ℤ) (c : Fin (r + 1) → A) (x : List ι) : Mat Y.E Y.E :=
  (Φ.Θ ∘[r] WordCombinationW Φ c) ∘[-g - r] (Φ.c true ^ x.length • Φ.m ∘[0] mat (pE op x) - mat (pW op x) ∘[-g - r] Φ.m)

theorem isCh_Fx_of_core (core : Φ.Core p ⊥ g Z dZ op .univ) (x : List ι) : IsChainMapMod ⊥ 0 (LetterTransferMap Φ op g c x) :=
  IsChainMapMod.comp (IsChainMapMod.comp (k := (r : ℤ) + g) core.Theta_isChainMap (isCh_KW_of_core c core) rfl)
    (IsChainMapMod.sub ((IsChainMapMod.comp (k := -g - r) core.m_isChainMap (isCh_zero_mat _) (by omega)).smul _)
      (IsChainMapMod.comp (k := -g - r) (isCh_zero_mat _) core.m_isChainMap (by omega))) (by omega)

theorem Fx_apply_eq (x : List ι) (i : ℤ) (ζ : Y.E.X i) : LetterTransferMap Φ op g c x i i ζ =
    Φ.Θ (i + (-g - r) + r) i (WordCombinationW Φ c (i + (-g - r)) (i + (-g - r) + r)
      (Φ.c true ^ x.length • Φ.m i (i + (-g - r)) (((pE op x).f i).hom ζ) - ((pW op x).f (i + (-g - r))).hom (Φ.m i (i + (-g - r)) ζ))) := by
  simp only [LetterTransferMap]
  rw [comp_at _ _ (i + (-g - r)) i rfl, comp_at _ _ (i + (-g - r) + r) i rfl]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    comp_mat_at, mat_comp_at _ _ rfl]
  rfl

theorem exists_eq_incl_add_dif (core : Φ.Core p ⊥ g Z dZ op .univ) (x : List ι) {i : ℤ} {ζ : Y.E.X i} (hζ : ζ ∈ cyc Y.E ⊥ i) :
    ∃ β ∈ cyc Y.B ⊥ (i + (-g - r)), ∃ q, Φ.c true ^ x.length • Φ.m i (i + (-g - r)) (((pE op x).f i).hom ζ) -
      ((pW op x).f (i + (-g - r))).hom (Φ.m i (i + (-g - r)) ζ) =
      (Y.incl.f (i + (-g - r))).hom β + dif Y.W (i + (-g - r) - 1) (i + (-g - r)) q := by
  have hP : ((pE op x).f i).hom ζ ∈ cyc Y.E ⊥ i := hom_cyc _ hζ
  have pm : ∀ {ξ : Y.E.X i}, ξ ∈ cyc Y.E ⊥ i →
      (Y.proj.f (i + (-g - r))).hom (Φ.m i (i + (-g - r)) ξ) - Φ.i₀ i (i + (-g - r)) ξ ∈ boundary₂ Y.X ⊥ (i + (-g - r)) := fun {ξ} hξ => by
    have := core.proj_m.map_cyc hξ (i + (-g - r)) rfl
    rw [Pi.sub_apply, Pi.sub_apply, mat_comp_at _ _ rfl] at this
    exact this
  refine exists_lift core.split ?_ ?_
  · exact sub_mem (Submodule.smul_mem _ _ (core.m_isChainMap.map_cyc hP _ rfl)) (hom_cyc _ (core.m_isChainMap.map_cyc hζ _ rfl))
  · have e : (Y.proj.f (i + (-g - r))).hom (Φ.c true ^ x.length • Φ.m i (i + (-g - r)) (((pE op x).f i).hom ζ) -
          ((pW op x).f (i + (-g - r))).hom (Φ.m i (i + (-g - r)) ζ)) =
        Φ.c true ^ x.length • ((Y.proj.f (i + (-g - r))).hom (Φ.m i (i + (-g - r)) (((pE op x).f i).hom ζ)) -
            Φ.i₀ i (i + (-g - r)) (((pE op x).f i).hom ζ)) -
          ((pX op x).f (i + (-g - r))).hom ((Y.proj.f (i + (-g - r))).hom (Φ.m i (i + (-g - r)) ζ) - Φ.i₀ i (i + (-g - r)) ζ) +
          (Φ.c true ^ x.length • Φ.i₀ i (i + (-g - r)) (((pE op x).f i).hom ζ) -
            ((pX op x).f (i + (-g - r))).hom (Φ.i₀ i (i + (-g - r)) ζ)) := by
      rw [map_sub, map_smul, ← pX_proj_eq_proj_pW, map_sub]; module
    rw [e]
    exact add_mem (sub_mem (Submodule.smul_mem _ _ (pm hP)) (hom_apply_mem_boundaries₃ _ (pm hζ))) (i₀_prod core x rfl hζ)

theorem core_matrices_model {Φ : Maps r Y} {p : ℕ} {g : ℤ} {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator}
    (core : Φ.Core p ⊥ g Z dZ op .univ) (hp : 1 < p) {γ : A} (hγ : IsUnit γ) (Mo : Model Y.E h γ) (c : Fin (r + 1) → A) :
    ∃ a b : List ι → Matrix (Fin h) (Fin h) A, ∀ x y : List ι, p - 1 ∣ x.length →
      (ms Mo.deg Mo.s Mo.t (∑ k, c k • dZ k) * (x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod + ms Mo.deg Mo.s Mo.t Z * a x) *
          (y.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod * ms Mo.deg Mo.s Mo.t Z =
        ms Mo.deg Mo.s Mo.t Z * (x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod * b y := by
  classical
  obtain ⟨γi, hγi⟩ : ∃ γi, γi * γ = 1 := ⟨↑hγ.unit⁻¹, hγ.val_inv_mul⟩
  have sZ : ∀ {i : ℤ} {ζ : Y.E.X i}, ζ ∈ cyc Y.E ⊥ i → Mo.s i ((Z.f i).hom ζ) = γi • (ms Mo.deg Mo.s Mo.t Z *ᵥ Mo.s i ζ) := by
    intro i ζ hζ; rw [Mo.mulVec_s_hom Z hζ, smul_smul, hγi, one_smul]
  have Pm : ∀ (x : List ι) {i : ℤ} {ζ : Y.E.X i}, ζ ∈ cyc Y.E ⊥ i →
      (x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod *ᵥ Mo.s i ζ = γ ^ x.length • Mo.s i (((pE op x).f i).hom ζ) := by
    intro x i ζ hζ
    have := Mo.prod_mulVec_s (x.map fun ν => (op ν).E) hζ
    rw [List.map_map, List.length_map] at this
    exact this
  have ΘK : ∀ {j i : ℤ} (e : j + r + g = i) {D : Y.W.X j} (β : Y.B.X j) (hβ : β ∈ cyc Y.B ⊥ j) (q : Y.W.X (j - 1)),
      D = (Y.incl.f j).hom β + dif Y.W (j - 1) j q →
      Mo.s i (Φ.Θ (j + r) i (WordCombinationW Φ c j (j + r) D)) = Mo.s i ((Z.f i).hom (Φ.aug (j + r) i (WordCombinationB Φ c j (j + r) β))) := by
    intro j i e D β hβ q hD
    subst hD
    have hTK : IsChainMapMod ⊥ ((r : ℤ) + g) (Φ.Θ ∘[r] WordCombinationW Φ c) := IsChainMapMod.comp core.Theta_isChainMap (isCh_KW_of_core c core) rfl
    have h1 : Φ.Θ (j + r) i (WordCombinationW Φ c j (j + r) (dif Y.W (j - 1) j q)) ∈ boundary₂ Y.E ⊥ i :=
      hTK.map_mem_bdy_of_isCh (mem_boundaries_bot_iff.2 ⟨q, rfl⟩) i (by omega)
    have h2 : WordCombinationW Φ c j (j + r) ((Y.incl.f j).hom β) - (Y.incl.f (j + r)).hom (WordCombinationB Φ c j (j + r) β) ∈ boundary₂ Y.W ⊥ (j + r) := by
      have := (null_KW_incl_sub_incl_KB c core).map_cyc hβ (j + r) rfl
      rw [Pi.sub_apply, Pi.sub_apply, comp_mat_at, mat_comp_at _ _ rfl] at this
      exact this
    have h3 := core.Theta_isChainMap.map_mem_bdy_of_isCh h2 i (by omega)
    have hKB : WordCombinationB Φ c j (j + r) β ∈ cyc Y.B ⊥ (j + r) := (isCh_KB_of_core c core).map_cyc hβ (j + r) rfl
    have h4 : Φ.Θ (j + r) i ((Y.incl.f (j + r)).hom (WordCombinationB Φ c j (j + r) β)) - (Z.f i).hom (Φ.aug (j + r) i (WordCombinationB Φ c j (j + r) β)) ∈
        boundary₂ Y.E ⊥ i := by
      have := core.Θ_incl.map_cyc hKB i (by omega)
      rw [Pi.sub_apply, Pi.sub_apply, comp_mat_at, mat_comp_at _ _ (by omega)] at this
      exact this
    rw [map_add, map_add, map_add, Mo.s_eq_zero_of_mem_boundaries h1, add_zero]
    refine Mo.s_congr ?_
    rw [map_sub] at h3
    have := add_mem h3 h4
    rwa [sub_add_sub_cancel] at this
  have LX : ∀ (x : List ι) (u : Fin h), ∃ β ∈ cyc Y.B ⊥ (Mo.deg u + (-g - r)), ∃ q,
      Φ.c true ^ x.length • Φ.m (Mo.deg u) (Mo.deg u + (-g - r)) (((pE op x).f (Mo.deg u)).hom (Mo.t (Mo.deg u) (Pi.single u 1))) -
        ((pW op x).f (Mo.deg u + (-g - r))).hom (Φ.m (Mo.deg u) (Mo.deg u + (-g - r)) (Mo.t (Mo.deg u) (Pi.single u 1))) =
      (Y.incl.f (Mo.deg u + (-g - r))).hom β + dif Y.W (Mo.deg u + (-g - r) - 1) (Mo.deg u + (-g - r)) q :=
    fun x u => exists_eq_incl_add_dif core x (Mo.t_cyc _ _)
  choose βx hβx qx hqx using LX
  set Ax : List ι → Matrix (Fin h) (Fin h) A := fun x => Matrix.of fun u' u =>
    γi * Mo.s (Mo.deg u) (Φ.aug (Mo.deg u + (-g - r) + r) (Mo.deg u) (WordCombinationB Φ c (Mo.deg u + (-g - r)) (Mo.deg u + (-g - r) + r) (βx x u))) u'
    with hAx
  have augcyc : ∀ {j : ℤ} {β : Y.B.X j}, β ∈ cyc Y.B ⊥ j → ∀ i, j + r + g = i →
      Φ.aug (j + r) i (WordCombinationB Φ c j (j + r) β) ∈ cyc Y.E ⊥ i := fun hβ i e =>
    core.augmentation_compatibility.map_cyc ((isCh_KB_of_core c core).map_cyc hβ _ rfl) i (by omega)
  have hFx : ∀ x, msM Mo.deg Mo.s Mo.t (LetterTransferMap Φ op g c x) = ms Mo.deg Mo.s Mo.t Z * Ax x := fun x => cols_eq fun u => by
    rw [homologyMatrix_mulVec Mo.deg Mo.s Mo.t Mo.ht _ (Mo.deg u) _ (blk_single _ u), Fx_apply_eq,
      ΘK (by omega) (βx x u) (hβx x u) (qx x u) (hqx x u), sZ (augcyc (hβx x u) _ (by omega)), ← Matrix.mulVec_mulVec]
    have : Ax x *ᵥ Pi.single u 1 = γi • Mo.s (Mo.deg u) (Φ.aug (Mo.deg u + (-g - r) + r) (Mo.deg u)
        (WordCombinationB Φ c (Mo.deg u + (-g - r)) (Mo.deg u + (-g - r) + r) (βx x u))) := by
      funext u'; simp [hAx, Matrix.mulVec_single]
    rw [this, Matrix.mulVec_smul]
  have LY : ∀ (y : List ι) (w : Fin h), ∃ β ∈ cyc Y.B ⊥ (Mo.deg w + (-g - r)), ∃ q,
      Φ.m (Mo.deg w) (Mo.deg w + (-g - r)) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))) =
      (Y.incl.f (Mo.deg w + (-g - r))).hom β + dif Y.W (Mo.deg w + (-g - r) - 1) (Mo.deg w + (-g - r)) q := by
    intro y w
    have hζ0 := Mo.t_cyc (Mo.deg w) (Pi.single w 1)
    have hζ1 := hom_cyc Z hζ0
    have hy' := hom_cyc (pE op y) hζ1
    refine exists_lift core.split (core.m_isChainMap.map_cyc hy' _ rfl) ?_
    have pm := core.proj_m.map_cyc hy' (Mo.deg w + (-g - r)) rfl
    rw [Pi.sub_apply, Pi.sub_apply, mat_comp_at _ _ rfl] at pm
    rw [LinearMap.sub_apply, LinearMap.comp_apply] at pm
    have iz := core.i₀_Z.map_cyc hζ0 (Mo.deg w + (-g - r)) (by omega)
    rw [comp_mat_at, LinearMap.comp_apply] at iz
    have ip := i₀_prod core y rfl hζ1
    have h5 : Φ.c true ^ y.length • Φ.i₀ (Mo.deg w) (Mo.deg w + (-g - r))
        (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))) ∈ boundary₂ Y.X ⊥ (Mo.deg w + (-g - r)) := by
      have := add_mem ip (hom_apply_mem_boundaries₃ (pX op y) iz)
      convert this using 1
      exact (sub_add_cancel _ _).symm
    have h6 := (Submodule.smul_mem_iff_of_isUnit _ ((c_unit core hp true).pow _)).1 h5
    have := add_mem pm h6
    convert this using 1
    exact (sub_add_cancel _ _).symm
  choose βy hβy qy hqy using LY
  refine ⟨fun x => -(γ ^ x.length • Ax x), fun y => Matrix.of fun u' w => γ ^ y.length *
      Mo.s (Mo.deg w) (Φ.aug (Mo.deg w + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c (Mo.deg w + (-g - r)) (Mo.deg w + (-g - r) + r) (βy y w))) u',
    fun x y hx => cols_eq fun w => ?_⟩
  have hζ0 : Mo.t (Mo.deg w) (Pi.single w 1) ∈ cyc Y.E ⊥ (Mo.deg w) := Mo.t_cyc (Mo.deg w) (Pi.single w 1)
  have hζ1 : (Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)) ∈ cyc Y.E ⊥ (Mo.deg w) := hom_cyc Z hζ0
  have hy' : (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))) ∈ cyc Y.E ⊥ (Mo.deg w) := hom_cyc (pE op y) hζ1
  have hχ : (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) ∈ cyc Y.E ⊥ (Mo.deg w) := hom_cyc (pE op x) hy'
  have hζyc : (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w))) ∈ cyc Y.E ⊥ (Mo.deg w) := augcyc (hβy y w) (Mo.deg w) (by omega)
  have hPζ : ((pE op x).f (Mo.deg w)).hom (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w))) ∈ cyc Y.E ⊥ (Mo.deg w) := hom_cyc (pE op x) hζyc
  have s1 : Mo.s (Mo.deg w) (((∑ k, c k • dZ k).f (Mo.deg w)).hom (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))))) =
      Mo.s (Mo.deg w) (LetterTransferMap Φ op g c x (Mo.deg w) (Mo.deg w) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) + Mo.s (Mo.deg w) ((Z.f (Mo.deg w)).hom (((pE op x).f (Mo.deg w)).hom (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w))))) := by
    have hm := (null_wordCombination_sub_sum c core).map_cyc hχ (Mo.deg w) (by omega)
    rw [Pi.sub_apply, Pi.sub_apply, mat_same] at hm
    rw [← Mo.s_congr hm]
    have hT : ((Φ.Θ ∘[r] WordCombinationW Φ c) ∘[-g - r] Φ.m) (Mo.deg w) (Mo.deg w) (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) =
        Φ.Θ ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationW Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (Φ.m (Mo.deg w) ((Mo.deg w) + (-g - r)) (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))))) := rfl
    have hmχ : Φ.m (Mo.deg w) ((Mo.deg w) + (-g - r)) (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) = (Φ.c true ^ x.length • Φ.m (Mo.deg w) ((Mo.deg w) + (-g - r)) (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) -
        ((pW op x).f ((Mo.deg w) + (-g - r))).hom (Φ.m (Mo.deg w) ((Mo.deg w) + (-g - r)) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))))) + ((pW op x).f ((Mo.deg w) + (-g - r))).hom (Φ.m (Mo.deg w) ((Mo.deg w) + (-g - r)) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) := by
      rw [sub_add_cancel, c_pow core true hx, one_smul]
    rw [hT, hmχ, map_add, map_add, map_add, Fx_apply_eq]
    congr 1
    have hD : ((pW op x).f ((Mo.deg w) + (-g - r))).hom (Φ.m (Mo.deg w) ((Mo.deg w) + (-g - r)) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) =
        (Y.incl.f ((Mo.deg w) + (-g - r))).hom (((pB op x).f ((Mo.deg w) + (-g - r))).hom (βy y w)) +
          dif Y.W ((Mo.deg w) + (-g - r) - 1) ((Mo.deg w) + (-g - r)) (((pW op x).f ((Mo.deg w) + (-g - r) - 1)).hom (qy y w)) := by
      rw [hqy y w, map_add, pW_incl_eq_incl_pB, hom_dif]
    rw [ΘK (j := (Mo.deg w) + (-g - r)) (i := (Mo.deg w)) (by omega) _ (hom_cyc _ (hβy y w)) _ hD]
    refine Mo.s_congr ?_
    have k1 := KB_pB_sub_mem_boundaries c core x (j' := (Mo.deg w) + (-g - r) + r) rfl (hβy y w)
    have k2 := hom_apply_mem_boundaries₃ Z (core.augmentation_compatibility.map_mem_bdy_of_isCh k1 (Mo.deg w) (by omega))
    have k3 := hom_apply_mem_boundaries₃ Z (aug_prod core x (j := (Mo.deg w) + (-g - r) + r) (i := (Mo.deg w)) (by omega) ((isCh_KB_of_core c core).map_cyc (hβy y w) _ rfl))
    rw [c_pow core false hx, one_smul] at k3
    rw [map_sub, map_sub] at k2
    rw [map_sub] at k3
    have := add_mem k2 k3
    rwa [sub_add_sub_cancel] at this
  have e1 : (ms Mo.deg Mo.s Mo.t Z) *ᵥ Pi.single w 1 = Mo.s (Mo.deg w) ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))) := by
    rw [ms, homologyMatrix_mulVec Mo.deg Mo.s Mo.t Mo.ht _ (Mo.deg w) _ (blk_single _ w), mat_same]
  have e2 : ((y.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod) *ᵥ Mo.s (Mo.deg w) ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))) = γ ^ y.length • Mo.s (Mo.deg w) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))) := Pm y hζ1
  have e3 : ((x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod) *ᵥ Mo.s (Mo.deg w) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))) = γ ^ x.length • Mo.s (Mo.deg w) (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) := Pm x hy'
  have e4 : ms Mo.deg Mo.s Mo.t (∑ k, c k • dZ k) *ᵥ Mo.s (Mo.deg w) (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) = γ • Mo.s (Mo.deg w) (((∑ k, c k • dZ k).f (Mo.deg w)).hom (((pE op x).f (Mo.deg w)).hom (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1)))))) :=
    Mo.mulVec_s_hom (∑ k, c k • dZ k) hχ
  have e5 : (ms Mo.deg Mo.s Mo.t Z) *ᵥ (Ax x *ᵥ Mo.s (Mo.deg w) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) = γ • Mo.s (Mo.deg w) (LetterTransferMap Φ op g c x (Mo.deg w) (Mo.deg w) (((pE op y).f (Mo.deg w)).hom ((Z.f (Mo.deg w)).hom (Mo.t (Mo.deg w) (Pi.single w 1))))) := by
    rw [Matrix.mulVec_mulVec, ← hFx, Mo.mulVec_s (isCh_Fx_of_core c core x) hy']
  have e6 : (ms Mo.deg Mo.s Mo.t Z) *ᵥ Mo.s (Mo.deg w) (((pE op x).f (Mo.deg w)).hom (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w)))) = γ • Mo.s (Mo.deg w) ((Z.f (Mo.deg w)).hom (((pE op x).f (Mo.deg w)).hom (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w))))) :=
    Mo.mulVec_s_hom Z hPζ
  have e7 : ((x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod) *ᵥ Mo.s (Mo.deg w) (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w))) = γ ^ x.length • Mo.s (Mo.deg w) (((pE op x).f (Mo.deg w)).hom (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w)))) := Pm x hζyc
  have e8 : (Matrix.of fun u' w => γ ^ y.length * Mo.s (Mo.deg w) (Φ.aug (Mo.deg w + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c (Mo.deg w + (-g - r)) (Mo.deg w + (-g - r) + r) (βy y w))) u') *ᵥ Pi.single w 1 = γ ^ y.length • Mo.s (Mo.deg w) (Φ.aug ((Mo.deg w) + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c ((Mo.deg w) + (-g - r)) ((Mo.deg w) + (-g - r) + r) (βy y w))) := by
    funext u'; simp [Matrix.mulVec_single]
  show ((ms Mo.deg Mo.s Mo.t (∑ k, c k • dZ k) * ((x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod) + (ms Mo.deg Mo.s Mo.t Z) * -(γ ^ x.length • Ax x)) * ((y.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod) * (ms Mo.deg Mo.s Mo.t Z)) *ᵥ Pi.single w 1 =
    ((ms Mo.deg Mo.s Mo.t Z) * ((x.map fun ν => ms Mo.deg Mo.s Mo.t (op ν).E).prod) * (Matrix.of fun u' w => γ ^ y.length * Mo.s (Mo.deg w) (Φ.aug (Mo.deg w + (-g - r) + r) (Mo.deg w) (WordCombinationB Φ c (Mo.deg w + (-g - r)) (Mo.deg w + (-g - r) + r) (βy y w))) u')) *ᵥ Pi.single w 1
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mul_neg, Matrix.mul_smul]
  rw [e1, e2]
  simp only [Matrix.mulVec_smul]
  rw [e3]
  simp only [Matrix.mulVec_smul]
  rw [e4, s1, e5, e8]
  simp only [Matrix.mulVec_smul]
  rw [e7]
  simp only [Matrix.mulVec_smul]
  rw [e6]
  module

theorem core_matrices {Φ : Maps r Y} {p : ℕ} {g : ℤ} {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator}
    (core : Φ.Core p ⊥ g Z dZ op .univ) (hp : 1 < p) (deg : Fin h → ℤ)
    (s : ∀ i, Y.E.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] Y.E.X i)
    (hs : ∀ i, blk deg i ∘ₗ s i = s i) (ht : ∀ i, t i ∘ₗ blk deg i = t i)
    (hsd : ∀ i, s (i + 1) ∘ₗ (Y.E.d i (i + 1)).hom = 0) (hdt : ∀ i, (Y.E.d i (i + 1)).hom ∘ₗ t i = 0)
    {γ : A} (hγ : IsUnit γ) (hst : ∀ i, s i ∘ₗ t i = γ • blk deg i)
    (hts : ∀ i, ∃ (ε : A) (a : Y.E.X i →ₗ[A] Y.E.X (i - 1)) (b : Y.E.X (i + 1) →ₗ[A] Y.E.X i), IsUnit ε ∧
        t i ∘ₗ s i - ε • LinearMap.id - (Y.E.d (i - 1) i).hom ∘ₗ a - b ∘ₗ (Y.E.d i (i + 1)).hom = 0)
    (c : Fin (r + 1) → A) :
    ∃ a b : List ι → Matrix (Fin h) (Fin h) A, ∀ x y : List ι, p - 1 ∣ x.length →
      (ms deg s t (∑ k, c k • dZ k) * (x.map fun ν => ms deg s t (op ν).E).prod + ms deg s t Z * a x) *
          (y.map fun ν => ms deg s t (op ν).E).prod * ms deg s t Z =
        ms deg s t Z * (x.map fun ν => ms deg s t (op ν).E).prod * b y :=
  core_matrices_model core hp hγ ⟨deg, s, t, hs, ht, hsd, hdt, hst, hts⟩ c

end ArtinAllFieldsProofs.StageRingChange
