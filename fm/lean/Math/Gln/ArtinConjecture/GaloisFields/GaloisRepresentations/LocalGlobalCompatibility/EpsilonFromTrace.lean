import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLemmas
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.LocalReduction
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open LocalCorrespondence (WD)
open Matrix

section loc
variable {x : LocalCorrespondence.LF}

theorem iso_refl {n : ℕ} (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem tr_cast {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by subst h; rfl

theorem N_cast {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).N = 0 ↔ V.N = 0 := by subst h; rfl

def TwJ {n n' : ℕ} (V : WD x n) (V' : WD x n') (c : x.W → ℂ) : Prop :=
  ∃ (j : Matrix (Fin n') (Fin n) ℂ) (j' : Matrix (Fin n) (Fin n') ℂ), j * j' = 1 ∧ j' * j = 1 ∧
    ∀ w, V'.ρ w * j = c w • (j * V.ρ w)

theorem inverse_mul_eq_smul_of_intertwine {n n' : ℕ} {V : WD x n} {V' : WD x n'} {c : x.W → ℂ} {j : Matrix (Fin n') (Fin n) ℂ}
    {j' : Matrix (Fin n) (Fin n') ℂ} (h1 : j * j' = 1) (h2 : j' * j = 1) (hρ : ∀ w, V'.ρ w * j = c w • (j * V.ρ w))
    (w : x.W) : j' * V'.ρ w = c w • (V.ρ w * j') := by
  have := congrArg (fun M => j' * M * j') (hρ w)
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h2, Matrix.one_mul] at this
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one] at this
  exact this

theorem isTwist_symm {n n' : ℕ} {V : WD x n} {V' : WD x n'} {c : x.W → ℂ} (h : TwJ V V' c) (hc : ∀ w, c w ≠ 0) :
    TwJ V' V fun w => (c w)⁻¹ := by
  obtain ⟨j, j', h1, h2, hρ⟩ := h
  refine ⟨j', j, h2, h1, fun w => ?_⟩
  rw [inverse_mul_eq_smul_of_intertwine h1 h2 hρ w, smul_smul, inv_mul_cancel₀ (hc w), one_smul]

theorem isTwist_trans {n n' n'' : ℕ} {V : WD x n} {V' : WD x n'} {V'' : WD x n''} {c c' : x.W → ℂ} (h : TwJ V V' c)
    (h' : TwJ V' V'' c') : TwJ V V'' fun w => c' w * c w := by
  obtain ⟨j, j', h1, h2, hρ⟩ := h
  obtain ⟨k, k', k1, k2, kρ⟩ := h'
  refine ⟨k * j, j' * k', ?_, ?_, fun w => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc j, h1, Matrix.one_mul, k1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc k', k2, Matrix.one_mul, h2]
  · rw [← Matrix.mul_assoc, kρ, Matrix.smul_mul, Matrix.mul_assoc, hρ, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc]

theorem trace_of_isTwist {n n' : ℕ} {V : WD x n} {V' : WD x n'} {c : x.W → ℂ} (h : TwJ V V' c) (w : x.W) :
    V'.tr w = c w * V.tr w := by
  obtain ⟨j, j', h1, h2, hρ⟩ := h
  have e : V'.ρ w = c w • (j * V.ρ w * j') := by
    rw [← Matrix.smul_mul, ← hρ w, Matrix.mul_assoc, h1, Matrix.mul_one]
  simp only [WD.tr, e, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem det_of_isTwist {n : ℕ} {V V' : WD x n} {c : x.W → ℂ} (h : TwJ V V' c) (w : x.W) :
    (V'.ρ w).det = c w ^ n * (V.ρ w).det := by
  obtain ⟨j, j', h1, h2, hρ⟩ := h
  have e : V'.ρ w = c w • (j * V.ρ w * j') := by
    rw [← Matrix.smul_mul, ← hρ w, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hd : j.det * j'.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  rw [e, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin]
  calc c w ^ n * (j.det * (V.ρ w).det * j'.det) = c w ^ n * ((j.det * j'.det) * (V.ρ w).det) := by ring
    _ = _ := by rw [hd, one_mul]

theorem isTwist_one_of_iso {n : ℕ} {U V : WD x n} (h : U.Iso V) : TwJ U V 1 := by
  obtain ⟨X, -, hρ⟩ := h
  exact ⟨X.val, (X⁻¹ : GL (Fin n) ℂ).val, by simp, by simp, fun w => by simp [hρ w]⟩

theorem iso_of_isTwist_one {n : ℕ} {U V : WD x n} (h : TwJ U V 1) (hU : U.N = 0) (hV : V.N = 0) : U.Iso V := by
  obtain ⟨j, j', h1, h2, hρ⟩ := h
  refine ⟨⟨j, j', h1, h2⟩, by simp [hU, hV], fun w => by simpa using hρ w⟩

theorem iso_tr {n : ℕ} {U V : WD x n} (h : U.Iso V) : U.tr = V.tr := by
  funext w; rw [trace_of_isTwist (isTwist_one_of_iso h) w]; simp

theorem iso_N {n : ℕ} {U V : WD x n} (h : U.Iso V) (hU : U.N = 0) : V.N = 0 := by
  obtain ⟨X, hN, -⟩ := h
  rw [hU, Matrix.mul_zero] at hN
  have := congrArg (fun M => M * (X⁻¹ : GL (Fin n) ℂ).val) hN
  simpa [Matrix.mul_assoc] using this

theorem exists_isTwist_one_of_trace_eq (ha : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr) :
    ∃ e : m = n, TwJ (e ▸ U) V 1 := by
  obtain ⟨e, g, hg⟩ := (ha x).1 n m V U h
  refine ⟨e, g.val, (g⁻¹ : GL (Fin n) ℂ).val, by simp, by simp, fun w => by simp [hg w]⟩

theorem isTwist_one_of_trace_eq (ha : ArtinGalois.EL.WDa) {n : ℕ} (V U : WD x n) (h : V.tr = U.tr) : TwJ U V 1 := by
  obtain ⟨e, hj⟩ := exists_isTwist_one_of_trace_eq ha V U h
  exact hj

theorem iso_of_tr (ha : ArtinGalois.EL.WDa) {n : ℕ} (V U : WD x n) (h : V.tr = U.tr) (hV : V.N = 0) (hU : U.N = 0) :
    U.Iso V := iso_of_isTwist_one (isTwist_one_of_trace_eq ha V U h) hU hV

theorem hom_le_of_isTwist {n n' m m' : ℕ} {V : WD x n} {V' : WD x n'} {U : WD x m} {U' : WD x m'} {c : x.W → ℂ}
    (hV : TwJ V V' c) (hU : TwJ U U' c) (hc : ∀ w, c w ≠ 0) : ArtinGalois.EL.hom V' U' ≤ ArtinGalois.EL.hom V U := by
  obtain ⟨j, j', h1, h2, hρ⟩ := hV
  obtain ⟨k, k', k1, k2, kρ⟩ := hU
  let f : Matrix (Fin n') (Fin m') ℂ →ₗ[ℂ] Matrix (Fin n) (Fin m) ℂ :=
    { toFun := fun M => j' * M * k
      map_add' := fun a b => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a b => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hmap : ∀ M ∈ ArtinGalois.EL.Hom V' U', f M ∈ ArtinGalois.EL.Hom V U := by
    intro M hM w
    have e1 : V.ρ w * j' = (c w)⁻¹ • (j' * V'.ρ w) := by
      rw [inverse_mul_eq_smul_of_intertwine h1 h2 hρ w, smul_smul, inv_mul_cancel₀ (hc w), one_smul]
    show V.ρ w * (j' * M * k) = j' * M * k * U.ρ w
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc j',
      hM w, Matrix.mul_assoc, Matrix.mul_assoc, kρ, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (hc w), one_smul]
    simp only [Matrix.mul_assoc]
  let g : ArtinGalois.EL.Hom V' U' →ₗ[ℂ] ArtinGalois.EL.Hom V U := (f.domRestrict _).codRestrict _ fun M => hmap M.1 M.2
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro a b hab
  have : f a.1 = f b.1 := congrArg Subtype.val hab
  have e : ∀ M : Matrix (Fin n') (Fin m') ℂ, j * f M * k' = M := fun M => by
    show j * (j' * M * k) * k' = M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, k1, Matrix.mul_one]
  exact Subtype.ext (by rw [← e a.1, ← e b.1, this])

theorem hom_eq_of_isTwist {n n' m m' : ℕ} {V : WD x n} {V' : WD x n'} {U : WD x m} {U' : WD x m'} {c : x.W → ℂ}
    (hV : TwJ V V' c) (hU : TwJ U U' c) (hc : ∀ w, c w ≠ 0) : ArtinGalois.EL.hom V' U' = ArtinGalois.EL.hom V U :=
  le_antisymm (hom_le_of_isTwist hV hU hc)
    (hom_le_of_isTwist (isTwist_symm hV hc) (isTwist_symm hU hc) fun w => inv_ne_zero (hc w))

theorem mult_le_of_isTwist {n n' : ℕ} {V : WD x n} {V' : WD x n'} {c : x.W → ℂ} (hV : TwJ V V' c) (hc : ∀ w, c w ≠ 0)
    (μ μ' : x.W →* ℂˣ) (hμ : ∀ w, (μ' w : ℂ) = c w * μ w) : ArtinGalois.Par.mult V' μ' ≤ ArtinGalois.Par.mult V μ := by
  obtain ⟨j, j', h1, h2, hρ⟩ := hV
  unfold ArtinGalois.Par.mult
  let f : (Fin n' → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.mulVecLin j'
  have hmap : ∀ y ∈ (⨅ w, LinearMap.ker (V'.ρ w - (μ' w : ℂ) • (1 : LocalCorrespondence.Mat n')).mulVecLin),
      f y ∈ (⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin) := by
    intro y hy
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy ⊢
    intro w
    have e1 : V.ρ w * j' = (c w)⁻¹ • (j' * V'.ρ w) := by
      rw [inverse_mul_eq_smul_of_intertwine h1 h2 hρ w, smul_smul, inv_mul_cancel₀ (hc w), one_smul]
    show V.ρ w *ᵥ (j' *ᵥ y) = (μ w : ℂ) • (j' *ᵥ y)
    rw [Matrix.mulVec_mulVec, e1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hy w, hμ w,
      Matrix.mulVec_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ (hc w), one_mul]
  let g := (f.domRestrict _).codRestrict _ fun y => hmap y.1 y.2
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro a b hab
  have : j' *ᵥ a.1 = j' *ᵥ b.1 := congrArg Subtype.val hab
  have e : ∀ y : Fin n' → ℂ, j *ᵥ (j' *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact Subtype.ext (by rw [← e a.1, ← e b.1, this])

theorem mult_eq_of_isTwist {n n' : ℕ} {V : WD x n} {V' : WD x n'} {c : x.W → ℂ} (hV : TwJ V V' c) (hc : ∀ w, c w ≠ 0)
    (μ μ' : x.W →* ℂˣ) (hμ : ∀ w, (μ' w : ℂ) = c w * μ w) : ArtinGalois.Par.mult V' μ' = ArtinGalois.Par.mult V μ := by
  refine le_antisymm (mult_le_of_isTwist hV hc μ μ' hμ) (mult_le_of_isTwist (isTwist_symm hV hc) (fun w => inv_ne_zero (hc w)) μ' μ ?_)
  intro w; rw [hμ w, ← mul_assoc, inv_mul_cancel₀ (hc w), one_mul]

theorem isTwist_of_isSum_unique {ι : Type} [Fintype ι] [Unique ι] {n n' : ℕ} {V : WD x n} {V' : WD x n'} {z : ℂ}
    (h : WD.IsSum (fun _ : ι => V) (fun _ => z) V') : TwJ V V' (LocalCorrespondence.LF.nrm z) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  simp only [Finset.univ_unique, Finset.sum_singleton] at hn
  have hr : LinearMap.range (Matrix.toLin' (j default)) = ⊤ := by
    rw [iSup_unique] at hsp; exact hsp
  have hsurj : Function.Surjective (Matrix.toLin' (j default)) := LinearMap.range_eq_top.1 hr
  have hinj : Function.Injective (Matrix.toLin' (j default)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).2 hsurj
  let e := LinearEquiv.ofBijective (Matrix.toLin' (j default)) ⟨hinj, hsurj⟩
  refine ⟨j default, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, fun w => (hj default).2 w⟩
  · have : (Matrix.toLin' (j default)).comp e.symm.toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun y => ?_
      show Matrix.toLin' (j default) (e.symm y) = y
      exact e.apply_symm_apply y
    rw [← LinearMap.toMatrix'_toLin' (j default), ← LinearMap.toMatrix'_comp]
    rw [show (Matrix.toLin' (j default)).comp e.symm.toLinearMap = LinearMap.id from this]
    simp
  · have : e.symm.toLinearMap.comp (Matrix.toLin' (j default)) = LinearMap.id := by
      refine LinearMap.ext fun y => ?_
      show e.symm (Matrix.toLin' (j default) y) = y
      exact e.symm_apply_apply y
    rw [← LinearMap.toMatrix'_toLin' (j default), ← LinearMap.toMatrix'_comp]
    rw [show e.symm.toLinearMap.comp (Matrix.toLin' (j default)) = LinearMap.id from this]
    simp

theorem N_isSum {k n : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) (hN : ∀ i, (V i).N = 0) : U.N = 0 := by
  obtain ⟨-, j, hsp, hj⟩ := h
  have hz : ∀ i, U.N * j i = 0 := fun i => by rw [(hj i).1, hN i, Matrix.mul_zero]
  apply Matrix.toLin'.injective
  rw [map_zero]
  apply LinearMap.ext_on_range (v := id) (by
    rw [Set.range_id, Submodule.span_univ]) 
  intro y
  have hy : y ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := trivial
  rw [← hsp] at hy
  refine Submodule.iSup_induction _ (motive := fun y => Matrix.toLin' U.N y = 0) hy ?_ ?_ ?_
  · intro i y hy
    obtain ⟨z, rfl⟩ := hy
    simp [Matrix.mulVec_mulVec, hz i]
  · simp
  · intro a b ha hb; simp only [map_add, ha, hb, add_zero]

theorem N_isTen {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) (hV : V.N = 0)
    (hV' : V'.N = 0) : U.N = 0 := by
  obtain ⟨-, t, hsp, ht⟩ := h
  apply Matrix.toLin'.injective
  rw [map_zero]
  refine LinearMap.ext_on (s := {c | ∃ a b, c = t a b}) hsp ?_
  rintro y ⟨a, b, rfl⟩
  simp [(ht a b).1, hV, hV']

theorem N_isDual {n : ℕ} {V U : WD x n} (h : V.IsDual U) (hV : V.N = 0) : U.N = 0 := by
  obtain ⟨B, hB, -⟩ := h
  rw [hV, Matrix.transpose_zero, Matrix.zero_mul, eq_comm, neg_eq_zero] at hB
  have := congrArg (fun M => (B⁻¹ : GL (Fin n) ℂ).val * M) hB
  simpa [← Matrix.mul_assoc] using this

theorem exists_isTensor₂ {n m : ℕ} (V : WD x n) (V' : WD x m) : ∃ U : WD x (n * m), V.IsTensorProductWD V' U := by
  obtain ⟨U, hU⟩ := (WeilDeligneDictionary.ops x).2.1 n m V V'
  exact ⟨U, (hU U).2 (iso_refl U)⟩

theorem iso_of_isTensor {n m : ℕ} {V : WD x n} {V' : WD x m} {U U' : WD x (n * m)} (h : V.IsTensorProductWD V' U)
    (h' : V.IsTensorProductWD V' U') : U.Iso U' := by
  obtain ⟨U0, hU⟩ := (WeilDeligneDictionary.ops x).2.1 n m V V'
  exact iso_trans (iso_symm ((hU U).1 h)) ((hU U').1 h')

theorem dual_ex {n : ℕ} (V : WD x n) : ∃ U : WD x n, V.IsDual U := by
  obtain ⟨U, hU⟩ := (WeilDeligneDictionary.ops x).2.2.2.1 n V
  exact ⟨U, (hU U).2 (iso_refl U)⟩

theorem dual_iso {n : ℕ} {V U U' : WD x n} (h : V.IsDual U) (h' : V.IsDual U') : U.Iso U' := by
  obtain ⟨U0, hU⟩ := (WeilDeligneDictionary.ops x).2.2.2.1 n V
  exact iso_trans (iso_symm ((hU U).1 h)) ((hU U').1 h')

theorem invLFactor_congr_iso {n : ℕ} {U V : WD x n} (h : U.Iso V) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n U Φ s hΦ, WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n V Φ s hΦ, ((WeilDeligneDictionary.pIso x M n).1 U V).1 h]

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_inv (a : x.W) : LocalCorrespondence.LF.deg a⁻¹ = - LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem inv_stable {n : ℕ} (V : WD x n) (c : ℂ) (Φ : x.W) :
    ∀ a ∈ V.inv, (c • V.ρ Φ).mulVecLin a ∈ V.inv := by
  intro a ha
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at ha ⊢
  intro w hw
  have e : V.ρ w * V.ρ Φ = V.ρ Φ * V.ρ (Φ⁻¹ * w * Φ) := by
    rw [← map_mul, ← map_mul]; congr 1; group
  have hd : LocalCorrespondence.LF.deg (Φ⁻¹ * w * Φ) = 0 := by rw [deg_mul, deg_mul, deg_inv, hw]; ring
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, ha _ hd]

theorem detOn_ne {n : ℕ} (V : WD x n) (c : ℂ) (hc : c ≠ 0) (Φ : x.W) : LocalCorrespondence.detOn (c • V.ρ Φ) V.inv ≠ 0 := by
  unfold LocalCorrespondence.detOn
  rw [dif_pos (inv_stable V c Φ)]
  have hinj : Function.Injective ((c • V.ρ Φ).mulVecLin.restrict (inv_stable V c Φ)) := by
    intro a b hab
    have h1 : (c • V.ρ Φ) *ᵥ a.1 = (c • V.ρ Φ) *ᵥ b.1 := congrArg Subtype.val hab
    have hΦ : V.ρ Φ⁻¹ * V.ρ Φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 := congrArg (fun y => (c⁻¹ • V.ρ Φ⁻¹) *ᵥ y) h1
    simp only [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, hΦ,
      one_smul, Matrix.one_mulVec] at h2
    exact Subtype.ext h2
  have hu : IsUnit ((c • V.ρ Φ).mulVecLin.restrict (inv_stable V c Φ)) :=
    (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  exact (LinearMap.isUnit_det _ hu).ne_zero

theorem q_ne (x : LocalCorrespondence.LF) : x.q ≠ 0 := by
  unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot

theorem q_cpow_ne (x : LocalCorrespondence.LF) (z : ℂ) : (x.q : ℂ) ^ z ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast q_ne x)]; exact Complex.exp_ne_zero _

theorem nrm_ne (z : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm z w ≠ 0 := q_cpow_ne x _

theorem eps_N0 {n : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (V : WD x n) (hN : V.N = 0) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = ε x ψ (V.tr * LocalCorrespondence.LF.nrm s) := by
  have hI : V.inertiaInvariantsKerMonodromy = V.inv := by
    simp [WD.inertiaInvariantsKerMonodromy, hN]
  have hc : -(x.q : ℂ) ^ (-s) ≠ 0 := neg_ne_zero.2 (q_cpow_ne x (-s))
  unfold WD.eps
  rw [hI, div_self (detOn_ne V _ hc Φ), mul_one]

end loc
end ArtinGaloisProofs.WeilDeligneLocalComparison
