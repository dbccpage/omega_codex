import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


open MvPowerSeries

variable {k n : ℕ}

variable (O) in
def renameVariablesHom (e : Fin (k + 1) ↪ Fin (n + 1)) : R0 O k →ₐ[ResidueField O] R0 O n := rename e

variable (O) in
def rootRenameRingHom (e : Fin (k + 1) ↪ Fin (n + 1)) : RootPowerSeriesRing O k →+* RootPowerSeriesRing O n :=
  ((rename (e.prodMap e) : MvPowerSeries (Fin (k + 1) × Fin (k + 1)) (R0 O n) →ₐ[R0 O n] RootPowerSeriesRing O n) :
      MvPowerSeries (Fin (k + 1) × Fin (k + 1)) (R0 O n) →+* RootPowerSeriesRing O n).comp
    (MvPowerSeries.map (σ := Fin (k + 1) × Fin (k + 1)) (renameVariablesHom O e : R0 O k →+* R0 O n))

theorem rootRenameRingHom_C (e : Fin (k + 1) ↪ Fin (n + 1)) (r : R0 O k) : rootRenameRingHom O e (C r) = C (renameVariablesHom O e r) := by
  simp [rootRenameRingHom]

theorem rootRenameRingHom_X (e : Fin (k + 1) ↪ Fin (n + 1)) (i j : Fin (k + 1)) :
    rootRenameRingHom O e (X (i, j)) = X (e i, e j) := by
  simp [rootRenameRingHom]

theorem renR_apply_X (e : Fin (k + 1) ↪ Fin (n + 1)) (i : Fin (k + 1)) : renameVariablesHom O e (X i) = X (e i) := by
  simp [renameVariablesHom, rename_X]

theorem renR_embedding_injective (e : Fin (k + 1) ↪ Fin (n + 1)) : Function.Injective (renameVariablesHom O e) :=
  rename_injective e

theorem rootRenameRingHom_injective (e : Fin (k + 1) ↪ Fin (n + 1)) : Function.Injective (rootRenameRingHom O e) := by
  intro a b h
  have hm : MvPowerSeries.map (σ := Fin (k + 1) × Fin (k + 1)) (renameVariablesHom O e : R0 O k →+* R0 O n) a =
      MvPowerSeries.map (σ := Fin (k + 1) × Fin (k + 1)) (renameVariablesHom O e : R0 O k →+* R0 O n) b :=
    rename_injective (R := R0 O n) (e.prodMap e) h
  ext d : 1
  apply renR_embedding_injective e
  have := congrArg (coeff d) hm
  simpa [coeff_map] using this

variable (O) in
def rootRenameAlgHom (e : Fin (k + 1) ↪ Fin (n + 1)) : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n :=
  { rootRenameRingHom O e with
    commutes' := fun r => by
      show rootRenameRingHom O e (algebraMap O (RootPowerSeriesRing O k) r) = algebraMap O (RootPowerSeriesRing O n) r
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, rootRenameRingHom_C,
        MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      simp [renameVariablesHom, rename_C] }

theorem rootRenameAlgHom_apply (e : Fin (k + 1) ↪ Fin (n + 1)) (a : RootPowerSeriesRing O k) : rootRenameAlgHom O e a = rootRenameRingHom O e a := rfl

theorem renR_subst_comm {τ : Type} [Finite τ] (e : Fin (k + 1) ↪ Fin (n + 1)) (a : τ → R0 O k)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries τ (ResidueField O)) :
    renameVariablesHom O e (subst a F) = subst (fun s => renameVariablesHom O e (a s)) F := by
  have h1 : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have h2 : HasSubst ((X : Fin (n + 1) → R0 O n) ∘ e) := hasSubst_of_constantCoeff_zero (fun s => by simp)
  change rename e (subst a F) = subst (fun s => rename e (a s)) F
  rw [rename_eq_subst, subst_comp_subst_apply h1 h2]
  simp only [← rename_eq_subst]

theorem renR_chr_X (e : Fin (k + 1) ↪ Fin (n + 1)) (c : ℤ_[p]) (i : Fin (k + 1)) :
    renameVariablesHom O e (chr O c (X i)) = chr O c (X (e i)) := by
  unfold chr PowerSeries.subst
  rw [renR_subst_comm e _ (fun _ => by simp)]
  simp [renR_apply_X]

theorem renR_sub2_X (e : Fin (k + 1) ↪ Fin (n + 1)) (i j : Fin (k + 1)) (F : MvPowerSeries (Fin 2) (ResidueField O)) :
    renameVariablesHom O e (sub2 (X i) (X j) F) = sub2 (X (e i)) (X (e j)) F := by
  unfold sub2
  rw [renR_subst_comm e _ (fun s => by split_ifs <;> simp)]
  congr 1
  funext s
  split_ifs <;> simp [renR_apply_X]


end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


open MvPowerSeries

theorem chr_add_2 {τ : Type} (a b : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : constantCoeff f = 0) :
    chr O (a + b) f = chr O a f * chr O b f := by
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  unfold chr
  rw [PowerSeries.binomialSeries_add, map_mul, PowerSeries.subst_mul hs]

theorem chr_zero_3 {τ : Type} (f : MvPowerSeries τ (ResidueField O)) (hf : constantCoeff f = 0) : chr O 0 f = 1 := by
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  unfold chr
  rw [PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom hs, map_one]

theorem chr_conj_mul {τ : Type} (a : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : constantCoeff f = 0) :
    chr O (-a) f * chr O a f = 1 := by
  rw [← chr_add_2 _ _ _ hf, neg_add_cancel, chr_zero_3 _ hf]

theorem c_notMem_E : complexConjugation p ∉ D.E.E := by
  simpa using D.E.complex 1

theorem mul_c_mem {g : 𝔾 p} (hF : g ∈ D.F) (hE : g ∉ D.E.E) : g * (complexConjugation p)⁻¹ ∈ D.F ⊓ D.E.E := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ hF (Subgroup.inv_mem _ D.c_mem), ?_⟩
  have h2 := (Subgroup.mul_mem_iff_of_index_two (H := (D.E.E : Subgroup (𝔾 p))) D.E.index_eq (a := g) (b := (complexConjugation p)⁻¹))
  exact h2.2 (by simp [hE, c_notMem_E])

theorem gamma'_anti (s : Seeds D) {h : 𝔾 p} (hh : h ∈ D.F ⊓ D.E.E) :
    s.γ' (complexConjugation p * h * (complexConjugation p)⁻¹) = -s.γ' h :=
  s.anti'.anti h ⟨s.galois.le hh.1, hh.2⟩

theorem conj_conj (h : 𝔾 p) : complexConjugation p * (complexConjugation p * h * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹ = h := by
  have hc : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_left complexConjugation_sq₂
  rw [hc]
  simp only [← mul_assoc, complexConjugation_sq₂, one_mul]
  rw [mul_assoc, complexConjugation_sq₂, mul_one]


end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


open MvPowerSeries

variable {k n : ℕ}

theorem fv_eq_of_lt (hn : n < 3 * D.N) (M : ℕ) (x : Fin (n + 1)) : fv (O := O) D 0 n M x = X x := by
  unfold fv
  rw [if_neg (by omega)]

theorem kindOf_low (s : Seeds D) {x : ℕ} (hx : x < 3 * D.N) : kindOf s x = s.γ' := by
  unfold kindOf
  rw [if_pos hx]

theorem dec_low (hn : n < 3 * D.N) (x : Fin (n + 1)) : decide (0 + x.1 < 3 * D.N) = true :=
  decide_eq_true (by omega)

theorem chi_low (s : Seeds D) (hn : n < 3 * D.N) (M : ℕ) (x : Fin (n + 1)) (g : 𝔾 p) :
    rootChi O s 0 n M x g = C (chr O (s.γ' g) (X x)) := by
  unfold rootChi
  rw [fv_eq_of_lt hn, kindOf_low s (by omega)]

theorem chi_conj_2 (s : Seeds D) (hn : n < 3 * D.N) (M : ℕ) (x : Fin (n + 1)) {h : 𝔾 p} (hh : h ∈ D.F ⊓ D.E.E) :
    rootChi O s 0 n M x (complexConjugation p * h * (complexConjugation p)⁻¹) * rootChi O s 0 n M x h = 1 := by
  rw [chi_low s hn, chi_low s hn, gamma'_anti s hh, ← map_mul, chr_conj_mul _ _ (by simp), map_one]

theorem E_symm (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (M : ℕ)
    (hn : n < 3 * D.N) (x y : Fin (n + 1)) {h : 𝔾 p} (hh : h ∈ D.F ⊓ D.E.E) :
    rootEntry O s Eu 0 n M x y h = -(rootEntry O s Eu 0 n M y x (complexConjugation p * h * (complexConjugation p)⁻¹) *
      rootChi O s 0 n M x h * rootChi O s 0 n M y h) := by
  have hx := chi_conj_2 (O := O) s hn M x hh
  have hy := chi_conj_2 (O := O) s hn M y hh
  have key : rootChi O s 0 n M y (complexConjugation p * h * (complexConjugation p)⁻¹) * rootChi O s 0 n M x (complexConjugation p * h * (complexConjugation p)⁻¹) *
      rootChi O s 0 n M x h * rootChi O s 0 n M y h = 1 := by
    linear_combination (rootChi O s 0 n M y (complexConjugation p * h * (complexConjugation p)⁻¹) * rootChi O s 0 n M y h) * hx + hy
  unfold rootEntry
  rw [conj_conj]
  linear_combination (-(X (x, y) * C (sub2 (fv D 0 n M x) (fv D 0 n M y)
    (Eu (decide (0 + x.1 < 3 * D.N)) (decide (0 + y.1 < 3 * D.N)) h)))) * key

theorem low_k (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) : k < 3 * D.N := by
  have := Fintype.card_le_of_embedding e
  simp at this
  omega

theorem rootRenameRingHom_rootChi (s : Seeds D) (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) (M M' : ℕ) (i : Fin (k + 1)) (g : 𝔾 p) :
    rootRenameRingHom O e (rootChi O s 0 k M' i g) = rootChi O s 0 n M (e i) g := by
  rw [chi_low s (low_k e hn), chi_low s hn, rootRenameRingHom_C, renR_chr_X]

theorem rootRename_rootE (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) (M M' : ℕ) (i j : Fin (k + 1)) (g : 𝔾 p) :
    rootRenameRingHom O e (rootEntry O s Eu 0 k M' i j g) = rootEntry O s Eu 0 n M (e i) (e j) g := by
  have hk := low_k e hn
  unfold rootEntry
  simp only [map_sub, map_mul, rootRenameRingHom_X, rootRenameRingHom_C, rootRenameRingHom_rootChi s e hn M M', fv_eq_of_lt hn, fv_eq_of_lt hk, dec_low hn, dec_low hk,
    renR_sub2_X]

theorem rootRename_rootZ (s : Seeds D) (zu zc : Bool → Bool → WildPrime D.K → MvPowerSeries (Fin 2) (ResidueField O))
    (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) (M M' : ℕ) (v : WildPrime D.K) (i j : Fin (k + 1)) :
    rootRenameRingHom O e (rootTrivialisingElement O s zu zc 0 k M' v i j) = rootTrivialisingElement O s zu zc 0 n M v (e i) (e j) := by
  have hk := low_k e hn
  unfold rootTrivialisingElement
  simp only [map_sub, map_mul, rootRenameRingHom_X, rootRenameRingHom_C, fv_eq_of_lt hn, fv_eq_of_lt hk, dec_low hn, dec_low hk, renR_sub2_X]


end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


variable {R : Type} [CommRing R] {n : ℕ}

theorem dmul_disc_zero_apply_generic (y z : Mat n R) (i k : Fin (n + 1)) :
    scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => (0 : R)) y z i k =
      if i = k then y i i * z i i else y i i * z i k + y i k * z k k := by
  simp only [scaledMul, Matrix.of_apply]
  split_ifs with h
  · subst h
    rw [Fintype.sum_eq_single i]
    · simp [disc]
    · intro m hm
      simp [disc, hm, Ne.symm hm]
  · rw [Fintype.sum_eq_add i k h]
    · simp [disc, h]
    · intro m hm
      simp [disc, hm.2, Ne.symm hm.1, h]

theorem star_frm_2 (D : Setting p) (g : 𝔾 p) (z : Fin (n + 1) → Fin (n + 1) → R) :
    LocalAtP.star D (disc n) (0 : Fin n → R) (fun _ : Unit => (0 : R)) g (frm z) =
      if g ∈ D.E.E then frm z else frm (fun i k => -z k i) := by
  unfold LocalAtP.star
  split_ifs with hg
  · rfl
  have key : ∀ w : Mat n R, scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => (0 : R)) (frm z)ᵀ w = 1 ↔
      w = frm (fun i k => -z k i) := by
    intro w
    constructor
    · intro hw
      have hd : ∀ i, w i i = 1 := fun i => by
        have := congrFun (congrFun hw i) i
        rw [dmul_disc_zero_apply_generic] at this
        simpa [frm] using this
      ext i k
      by_cases hik : i = k
      · subst hik; simp [frm, hd]
      · have := congrFun (congrFun hw i) k
        rw [dmul_disc_zero_apply_generic] at this
        simp only [hik, if_false, Matrix.transpose_apply, frm, Matrix.of_apply, if_true, one_mul, hd,
          Matrix.one_apply_ne hik, Ne.symm hik] at this
        simp only [frm, Matrix.of_apply, hik, if_false]
        linear_combination this
    · rintro rfl
      ext i k
      rw [dmul_disc_zero_apply_generic]
      by_cases hik : i = k
      · subst hik; simp [frm]
      · simp [frm, hik, Ne.symm hik]
  exact (key _).1 (Classical.epsilon_spec (p := fun w => scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => (0 : R)) (frm z)ᵀ w = 1)
    ⟨_, (key _).2 rfl⟩)


end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


open MvPowerSeries

variable {k n : ℕ}

theorem rE_submatrix_eq_map_rootRenameRingHom (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) (M M' : ℕ) {h : 𝔾 p} (hh : h ∈ D.F ⊓ D.E.E) :
    (rE (rootChi O s 0 n M) (rootEntry O s Eu 0 n M) h).submatrix e e =
      (rE (rootChi O s 0 k M') (rootEntry O s Eu 0 k M') h).map (rootRenameRingHom O e) := by
  refine Matrix.ext fun i j => ?_
  simp only [rE, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, e.injective.eq_iff]
  by_cases hij : i = j
  · simp only [hij, if_true, rootRenameRingHom_rootChi s e hn M M']
  simp only [hij, if_false]
  have hne : e i ≠ e j := fun q => hij (e.injective q)
  rcases lt_or_gt_of_ne hij with hl | hl <;> rcases lt_or_gt_of_ne hne with hl' | hl'
  · simp only [if_pos hl, if_pos hl', rootRename_rootE s Eu e hn M M']
  · simp only [if_pos hl, if_neg (not_lt.2 hl'.le), rootRename_rootE s Eu e hn M M']
    rw [E_symm s Eu M hn (e i) (e j) hh]
  · simp only [if_neg (not_lt.2 hl.le), if_pos hl', map_neg, map_mul, rootRename_rootE s Eu e hn M M', rootRenameRingHom_rootChi s e hn M M']
    rw [E_symm s Eu M hn (e i) (e j) hh]
  · simp only [if_neg (not_lt.2 hl.le), if_neg (not_lt.2 hl'.le), map_neg, map_mul, rootRename_rootE s Eu e hn M M',
      rootRenameRingHom_rootChi s e hn M M']

theorem mkR_submatrix_eq_map_rootRenameRingHom (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) (M M' : ℕ) (g : 𝔾 p) :
    (mkR D (rootChi O s 0 n M) (rootEntry O s Eu 0 n M) g).submatrix e e =
      (mkR D (rootChi O s 0 k M') (rootEntry O s Eu 0 k M') g).map (rootRenameRingHom O e) := by
  unfold mkR
  split_ifs with hF hE
  · exact rE_submatrix_eq_map_rootRenameRingHom s Eu e hn M M' (Subgroup.mem_inf.2 ⟨hF, hE⟩)
  · exact rE_submatrix_eq_map_rootRenameRingHom s Eu e hn M M' (mul_c_mem hF hE)
  · rw [Matrix.submatrix_one_embedding, Matrix.map_one _ (map_zero _) (map_one _)]


end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


variable {R R' : Type} [CommRing R] [CommRing R'] {k n : ℕ}

theorem mkPt_symm (e : Fin (k + 1) ↪ Fin (n + 1)) (φ : R →+* R')
    (χn : Fin (n + 1) → 𝔾 p → R') (En : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R') (ηn : TamePrime D.K → Fin (n + 1) → R')
    (zn : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R')
    (χk : Fin (k + 1) → 𝔾 p → R) (Ek : Fin (k + 1) → Fin (k + 1) → 𝔾 p → R) (ηk : TamePrime D.K → Fin (k + 1) → R)
    (zk : WildPrime D.K → Fin (k + 1) → Fin (k + 1) → R)
    (hr : ∀ g, (mkR D χn En g).submatrix e e = (mkR D χk Ek g).map φ)
    (hχ : ∀ i g, χn (e i) g = φ (χk i g))
    (hz : ∀ v i j, zn v (e i) (e j) = φ (zk v i j))
    (hη : ∀ v (i : Fin (k + 1)), (poly (ηn v) %ₘ ∏ a, (Polynomial.X - Polynomial.C (mkR D χn En (frob v.1) (e a) (e a) - 1))).coeff i =
      φ (ηk v i)) :
    (mkPt D χn En ηn zn 0).along e = (mkPt D χk Ek ηk zk 0).map φ := by
  apply Pl.ext
  · exact (map_zero φ).symm
  · funext v g i
    exact hχ i _
  · funext i
    exact (map_zero φ).symm
  · funext v g
    refine El.ext ?_ ?_
    · refine Matrix.ext fun i j => ?_
      change (Matrix.diagonal fun i => χn i g.1.1) (e i) (e j) = φ ((Matrix.diagonal fun i => χk i g.1.1) i j)
      simp only [Matrix.diagonal_apply, e.injective.eq_iff]
      split_ifs
      · exact hχ i _
      · exact (map_zero φ).symm
    · funext i
      exact (map_zero φ).symm
  · funext g
    refine El.ext ?_ ?_
    · exact hr g.1
    · funext i
      exact (map_zero φ).symm
  · funext v i
    exact hη v i
  · funext v
    refine El.ext ?_ ?_
    · refine Matrix.ext fun i j => ?_
      change scaledMul (disc n) (0 : Fin n → R') (fun _ : Unit => (0 : R')) (mkR D χn En (carry D v))
          (LocalAtP.star D (disc n) (0 : Fin n → R') (fun _ : Unit => (0 : R')) (carry D v) (frm (zn (base D v)))) (e i) (e j) =
        φ (scaledMul (disc k) (0 : Fin k → R) (fun _ : Unit => (0 : R)) (mkR D χk Ek (carry D v))
          (LocalAtP.star D (disc k) (0 : Fin k → R) (fun _ : Unit => (0 : R)) (carry D v) (frm (zk (base D v)))) i j)
      have hm : ∀ a b, mkR D χn En (carry D v) (e a) (e b) = φ (mkR D χk Ek (carry D v) a b) := fun a b => by
        have := congrFun (congrFun (hr (carry D v)) a) b
        simpa using this
      rw [dmul_disc_zero_apply_generic, dmul_disc_zero_apply_generic, star_frm_2, star_frm_2]
      simp only [e.injective.eq_iff]
      split_ifs <;> simp [frm, e.injective.eq_iff, *]
    · funext i
      exact (map_zero φ).symm
  · funext u
    exact (map_zero φ).symm
  · funext g
    exact hr g


end ArtinAllFieldsProofs.GrowthAtP
end
end
