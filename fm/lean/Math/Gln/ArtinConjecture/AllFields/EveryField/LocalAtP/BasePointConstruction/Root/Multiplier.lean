import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing Polynomial
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R R' : Type} [CommRing R] [CommRing R'] {n k : ℕ}

theorem dmul_disc_zero_apply₂ (y w : Mat n R) (i m : Fin (n + 1)) :
    scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => 0) y w i m =
      if i = m then y i i * w i i else y i i * w i m + y i m * w m m := by
  simp only [scaledMul, Matrix.of_apply, disc, Finset.univ_unique, Finset.prod_singleton]
  by_cases him : i = m
  · subst him
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb, Ne.symm hb]
    · simp
  · rw [if_neg him]
    have key : ∀ b, cst (0 : Fin n → R) i b m * (0 : R) ^ ((if i = b then 0 else 1) + (if b = m then 0 else 1) -
        1) * y i b * w b m = (if b = i then y i i * w i m else 0) + (if b = m then y i m * w m m else 0) := by
      intro b
      by_cases hbi : b = i
      · subst hbi; simp [him]
      · by_cases hbm : b = m
        · subst hbm; simp [hbi, Ne.symm hbi]
        · simp [hbi, hbm, Ne.symm hbi]
    rw [Finset.sum_congr rfl fun b _ => key b, Finset.sum_add_distrib, if_neg him]
    simp

theorem star_frm (g : 𝔾 p) (z : Fin (n + 1) → Fin (n + 1) → R) :
    ArtinAllFields.EF.LocalAtP.star D (disc n) (0 : Fin n → R) (fun _ : Unit => 0) g (frm z) =
      if g ∈ D.E.E then frm z else frm fun i m => - z m i := by
  unfold ArtinAllFields.EF.LocalAtP.star
  split_ifs with hg
  · rfl
  · have hex : ∃ w, scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => 0) (frm z)ᵀ w = 1 := by
      refine ⟨frm fun i m => - z m i, ?_⟩
      ext i m
      rw [dmul_disc_zero_apply₂]
      by_cases h : i = m
      · subst h; simp [frm]
      · simp [frm, h, Ne.symm h, Matrix.one_apply]
    have hs := Classical.epsilon_spec hex
    generalize Classical.epsilon (fun w => scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => 0) (frm z)ᵀ w = 1) = W at hs ⊢
    have hd : ∀ j, W j j = 1 := by
      intro j
      have := congrFun (congrFun hs j) j
      rw [dmul_disc_zero_apply₂] at this
      simpa [frm] using this
    ext i m
    by_cases h : i = m
    · subst h; simp [frm, hd]
    · have := congrFun (congrFun hs i) m
      rw [dmul_disc_zero_apply₂] at this
      simp only [frm, Matrix.transpose_apply, Matrix.of_apply, h, if_false, if_true, Ne.symm h, Matrix.one_apply, hd] at this
      simp only [frm, Matrix.of_apply, h, if_false]
      linear_combination this

variable (φ : R' →+* R) (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e)
include he

theorem mkR_submatrix_eq_map (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R)
    (χ' : Fin (k + 1) → 𝔾 p → R') (E' : Fin (k + 1) → Fin (k + 1) → 𝔾 p → R')
    (hχ : ∀ x g, φ (χ' x g) = χ (e x) g) (hE : ∀ x y g, φ (E' x y g) = E (e x) (e y) g) (g : 𝔾 p) :
    (mkR D χ E g).submatrix e e = (mkR D χ' E' g).map φ := by
  have key : ∀ g', (rE χ E g').submatrix e e = (rE χ' E' g').map φ := by
    intro g'
    ext x y
    simp only [rE, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, he.injective.eq_iff, he.lt_iff_lt]
    split_ifs <;> simp [hχ, hE]
  unfold mkR
  split_ifs
  · exact key g
  · exact key _
  · ext x y
    simp [Matrix.one_apply, he.injective.eq_iff]

theorem submatrix_dmul_disc_zero (y w : Mat n R) (y' w' : Mat k R') (hy : y.submatrix e e = y'.map φ) (hw : w.submatrix e e = w'.map φ) :
    (scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => 0) y w).submatrix e e =
      (scaledMul (disc k) (0 : Fin k → R') (fun _ : Unit => 0) y' w').map φ := by
  ext x m
  have hy' : ∀ a b, y (e a) (e b) = φ (y' a b) := fun a b => congrFun (congrFun hy a) b
  have hw' : ∀ a b, w (e a) (e b) = φ (w' a b) := fun a b => congrFun (congrFun hw a) b
  simp only [Matrix.submatrix_apply, Matrix.map_apply, dmul_disc_zero_apply₂, he.injective.eq_iff]
  split_ifs <;> simp [hy', hw']

theorem frm_along (z : Fin (n + 1) → Fin (n + 1) → R) (z' : Fin (k + 1) → Fin (k + 1) → R')
    (hz : ∀ x y, φ (z' x y) = z (e x) (e y)) : (frm z).submatrix e e = (frm z').map φ := by
  ext x y
  simp only [frm, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, he.injective.eq_iff]
  split_ifs <;> simp [hz]

theorem mkPt_along (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (η : TamePrime D.K → Fin (n + 1) → R)
    (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (χ' : Fin (k + 1) → 𝔾 p → R') (E' : Fin (k + 1) → Fin (k + 1) → 𝔾 p → R') (η' : TamePrime D.K → Fin (k + 1) → R')
    (z' : WildPrime D.K → Fin (k + 1) → Fin (k + 1) → R')
    (hχ : ∀ x g, φ (χ' x g) = χ (e x) g) (hE : ∀ x y g, φ (E' x y g) = E (e x) (e y) g)
    (hz : ∀ w x y, φ (z' w x y) = z w (e x) (e y))
    (hη : ∀ v i, φ (η' v i) = (poly (η v) %ₘ ∏ a, (X - C (mkR D χ E (frob v.1) (e a) (e a) - 1))).coeff i) :
    (mkPt D χ E η z 0).along e = (mkPt D χ' E' η' z' 0).map φ := by
  have hR := mkR_submatrix_eq_map (D := D) φ e he χ E χ' E' hχ hE
  have hS : ∀ v, (ArtinAllFields.EF.LocalAtP.star D (disc n) (0 : Fin n → R) (fun _ : Unit => 0) (carry D v) (frm (z (base D v)))).submatrix e e =
      (ArtinAllFields.EF.LocalAtP.star D (disc k) (0 : Fin k → R') (fun _ : Unit => 0) (carry D v) (frm (z' (base D v)))).map φ := by
    intro v
    rw [star_frm, star_frm]
    split_ifs
    · exact frm_along φ e he _ _ (hz _)
    · exact frm_along φ e he _ _ (fun x y => by simp [hz])
  apply ArtinAllFields.EF.LocalAtP.Pl.ext
  · simp [Pl.along, Pl.push, Pl.map, mkPt]
  · funext v g i
    simp [Pl.along, Pl.push, Pl.map, mkPt, hχ]
  · funext j
    simp [Pl.along, Pl.push, Pl.map, mkPt]
  · funext v g
    simp only [Pl.along, Pl.push, Pl.map, mkPt, Sol.map, Loc.map, Loc.c, El.map]
    congr 1
    · ext x y
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.diagonal_apply, he.injective.eq_iff]
      split_ifs <;> simp [hχ]
    · funext j; simp
  · funext g
    simp only [Pl.along, Pl.push, Pl.map, mkPt, Sol.map, El.map]
    congr 1
    · exact hR g.1
    · funext j; simp
  · funext v i
    simp only [Pl.along, Pl.push, Pl.map, mkPt, Sol.map, Function.comp_apply]
    exact (hη v i).symm
  · funext v
    simp only [Pl.along, Pl.push, Pl.map, mkPt, Sol.map, El.map]
    congr 1
    · exact submatrix_dmul_disc_zero φ e he _ _ _ _ (hR _) (hS v)
    · funext j; simp
  · funext u
    simp [Pl.along, Pl.push, Pl.map, mkPt]
  · funext g
    simp only [Pl.along, Pl.push, Pl.map, mkPt, Function.comp_apply]
    exact hR g

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem exists_phi {n k : ℕ} (e : Fin (k + 1) ↪ Fin (n + 1)) (ψ : R0 O k →+* R0 O n) (hψ : Function.Injective ψ)
    (hC : ∀ r : ResidueField O, ψ (MvPowerSeries.C r) = MvPowerSeries.C r) :
    ∃ φ : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n, Function.Injective φ ∧ (∀ r, φ (MvPowerSeries.C r) = MvPowerSeries.C (ψ r)) ∧
      ∀ x y, φ (MvPowerSeries.X (x, y)) = MvPowerSeries.X (e x, e y) := by
  let E2 : Fin (k + 1) × Fin (k + 1) ↪ Fin (n + 1) × Fin (n + 1) := e.prodMap e
  let φ0 : RootPowerSeriesRing O k →+* RootPowerSeriesRing O n := (MvPowerSeries.rename (R := R0 O n) E2).toRingHom.comp (MvPowerSeries.map ψ)
  have hmapC : ∀ r, φ0 (MvPowerSeries.C r) = MvPowerSeries.C (ψ r) := by
    intro r
    simp [φ0, MvPowerSeries.map_C, MvPowerSeries.rename_C]
  have hO : ∀ r : O, φ0 (algebraMap O (RootPowerSeriesRing O k) r) = algebraMap O (RootPowerSeriesRing O n) r := by
    intro r
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, hmapC, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.algebraMap_apply, hC]
  refine ⟨{ φ0 with commutes' := hO }, ?_, ?_, ?_⟩
  · have hm : Function.Injective (MvPowerSeries.map (σ := Fin (k + 1) × Fin (k + 1)) ψ) := by
      intro f g hfg
      refine MvPowerSeries.ext fun d => ?_
      have := congrArg (MvPowerSeries.coeff d) hfg
      simpa [MvPowerSeries.coeff_map] using hψ this
    exact (MvPowerSeries.rename_injective E2).comp hm
  · exact hmapC
  · intro x y
    show φ0 _ = _
    simp [φ0, MvPowerSeries.map_X, MvPowerSeries.rename_X, E2]

theorem eval_poly_C {n m : ℕ} (e : Fin (n + 1) → R0 O m) (t : R0 O m) :
    (poly fun i => (MvPowerSeries.C (e i) : RootPowerSeriesRing O m)).eval (MvPowerSeries.C t) = MvPowerSeries.C (∑ i, e i * t ^ i.1) := by
  unfold poly
  simp [Polynomial.eval_finsetSum, map_sum, map_mul, map_pow]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF.RankInduction₂ Polynomial

theorem coeff_poly {R : Type} [CommRing R] {n : ℕ} (η : Fin (n + 1) → R) (i : Fin (n + 1)) : (poly η).coeff i = η i := by
  unfold poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

theorem natDegree_poly_le {R : Type} [CommRing R] {n : ℕ} (η : Fin (n + 1) → R) : (poly η).natDegree ≤ n := by
  unfold poly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

theorem chart_along {R : Type} [CommRing R] [IsDomain R] {n k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (ρ : Fin (n + 1) → R)
    (hρ : Function.Injective (ρ ∘ e)) (η : Fin (n + 1) → R) (η' : Fin (k + 1) → R)
    (hη : ∀ a, (poly η).eval (ρ (e a)) = (poly η').eval (ρ (e a))) (i : Fin (k + 1)) :
    η' i = (poly η %ₘ ∏ a, (X - C (ρ (e a)))).coeff i := by
  set m : R[X] := ∏ a, (X - C (ρ (e a))) with hm
  have hmon : m.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hdeg : m.natDegree = k + 1 := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _]
    simp
  have hne : m ≠ 1 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hr : (poly η %ₘ m).natDegree < k + 1 := by
    rw [← hdeg]
    exact Polynomial.natDegree_modByMonic_lt _ hmon hne
  have hev : ∀ a, (poly η %ₘ m).eval (ρ (e a)) = (poly η').eval (ρ (e a)) := by
    intro a
    have h0 : m.eval (ρ (e a)) = 0 := by
      rw [hm, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    have := Polynomial.modByMonic_add_div (poly η) m
    rw [← hη a]
    conv_rhs => rw [← this]
    simp [h0]
  have heq : poly η %ₘ m = poly η' := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := ρ ∘ e) hρ hev ?_
    simp only [Fintype.card_fin]
    exact max_lt hr (Nat.lt_succ_of_le (natDegree_poly_le η'))
  rw [heq, coeff_poly]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem sh_val {n c k : ℕ} (hck : c + k ≤ n) (y : Fin (k + 1)) : (sh (n := n) c y).1 = c + y.1 := by
  unfold sh
  simp only [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem sh_lt_iff {n c k : ℕ} (hck : c + k ≤ n) (y y' : Fin (k + 1)) : sh (n := n) c y < sh c y' ↔ y < y' := by
  rw [Fin.lt_def, Fin.lt_def, sh_val hck, sh_val hck]
  omega

theorem sh_injective {n c k : ℕ} (hck : c + k ≤ n) : Function.Injective (sh (n := n) (k := k) c) := by
  intro y y' h
  have := congrArg Fin.val h
  rw [sh_val hck, sh_val hck] at this
  exact Fin.ext (by omega)

variable (O D) in
def shiftedMultiplier (a c k n : ℕ) : R0 O n :=
  ∏ y : Fin (k + 1), if 3 * D.N ≤ a + c + y.1 then MvPowerSeries.X (sh c y) * ∏ y' : Fin (k + 1),
    (if 3 * D.N ≤ a + c + y'.1 ∧ y < y' then MvPowerSeries.X (sh c y) - MvPowerSeries.X (sh c y') else 1) else 1

theorem shiftedMultiplier_dvd {a c k n : ℕ} (hck : c + k ≤ n) : shiftedMultiplier O D a c k n ∣ mix (O := O) D a n := by
  have hinj := sh_injective (n := n) (k := k) hck
  let G : Fin (n + 1) → Fin (n + 1) → R0 O n := fun z z' =>
    if 3 * D.N ≤ a + z'.1 ∧ z < z' then MvPowerSeries.X z - MvPowerSeries.X z' else 1
  let F : Fin (n + 1) → R0 O n := fun z => if 3 * D.N ≤ a + z.1 then MvPowerSeries.X z * ∏ z' : Fin (n + 1), G z z' else 1
  have hmix : mix (O := O) D a n = ∏ z, F z := rfl
  have hsub : ∀ z : Fin (n + 1), (∏ y' : Fin (k + 1), G z (sh c y')) ∣ ∏ z', G z z' := by
    intro z
    rw [← Finset.prod_image (s := Finset.univ) (g := sh c) (f := G z) (fun x _ y _ h => hinj h)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have hterm : ∀ y : Fin (k + 1), (if 3 * D.N ≤ a + c + y.1 then MvPowerSeries.X (sh c y) * ∏ y' : Fin (k + 1),
      (if 3 * D.N ≤ a + c + y'.1 ∧ y < y' then MvPowerSeries.X (sh c y) - MvPowerSeries.X (sh c y') else 1) else 1 : R0 O n) ∣
      F (sh c y) := by
    intro y
    have hc : (3 * D.N ≤ a + c + y.1) ↔ (3 * D.N ≤ a + (sh (n := n) c y).1) := by rw [sh_val hck]; omega
    simp only [F]
    by_cases h : 3 * D.N ≤ a + c + y.1
    · rw [if_pos h, if_pos (hc.mp h)]
      refine mul_dvd_mul_left _ (dvd_trans (dvd_of_eq ?_) (hsub (sh c y)))
      refine Finset.prod_congr rfl fun y' _ => ?_
      simp only [G, sh_val hck, sh_lt_iff hck, ← add_assoc]
    · rw [if_neg h]
      exact one_dvd _
  rw [hmix]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun y _ => hterm y) ?_
  rw [← Finset.prod_image (s := Finset.univ) (g := sh c) (f := F) (fun x _ y _ h => hinj h)]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

variable (O D) in
def sig (a n c k : ℕ) (Q : R0 O n) (x : Fin (k + 1)) : R0 O n :=
  if 3 * D.N ≤ a + n ∧ a + c + x.1 < 3 * D.N then MvPowerSeries.X (sh c x) * Q else MvPowerSeries.X (sh c x)

theorem hasSubst_sig (a n c k : ℕ) (Q : R0 O n) : MvPowerSeries.HasSubst (sig O D a n c k Q) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun x => ?_
  unfold sig
  split_ifs <;> simp

theorem subst_mix {a n c k : ℕ} (hck : c + k ≤ n) (Q : R0 O n) :
    MvPowerSeries.subst (sig O D a n c k Q) (mix (O := O) D (a + c) k) = shiftedMultiplier O D a c k n := by
  have hσ := hasSubst_sig (O := O) (D := D) a n c k Q
  have hX : ∀ y : Fin (k + 1), 3 * D.N ≤ a + c + y.1 →
      MvPowerSeries.subst (sig O D a n c k Q) (MvPowerSeries.X y : R0 O k) = MvPowerSeries.X (sh c y) := by
    intro y hy
    rw [MvPowerSeries.subst_X hσ]
    unfold sig
    rw [if_neg (by omega)]
  unfold mix shiftedMultiplier
  rw [← MvPowerSeries.substAlgHom_apply hσ, map_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [map_mul, map_prod, MvPowerSeries.substAlgHom_apply, hX y hy]
    congr 1
    refine Finset.prod_congr rfl fun y' _ => ?_
    split_ifs with hy'
    · rw [map_sub, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, hX y hy, hX y' (by omega)]
    · exact map_one _
  · exact map_one _

theorem subst_parameterSeries {a n c k M M' : ℕ} (hck : c + k ≤ n) (Q : R0 O n)
    (hQ1 : 3 * D.N ≤ a + c + k → mix (O := O) D a n ^ M = shiftedMultiplier O D a c k n ^ M' * Q)
    (hQ2 : ¬ 3 * D.N ≤ a + c + k → Q = mix (O := O) D a n ^ M) (x : Fin (k + 1)) :
    MvPowerSeries.subst (sig O D a n c k Q) (fv (O := O) D (a + c) k M' x) = fv (O := O) D a n M (sh c x) := by
  have hσ := hasSubst_sig (O := O) (D := D) a n c k Q
  have hv := sh_val (n := n) hck x
  have hk := x.2
  unfold fv
  by_cases h1 : 3 * D.N ≤ a + c + k ∧ a + c + x.1 < 3 * D.N
  · rw [if_pos h1, if_pos (by omega), ← MvPowerSeries.substAlgHom_apply hσ, map_mul, map_pow,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, subst_mix hck, MvPowerSeries.subst_X hσ, hQ1 h1.1]
    unfold sig
    rw [if_pos (by omega)]
    ring
  · rw [if_neg h1, MvPowerSeries.subst_X hσ]
    unfold sig
    by_cases h2 : 3 * D.N ≤ a + n ∧ a + c + x.1 < 3 * D.N
    · rw [if_pos h2, if_pos (by omega), hQ2 (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem subst_chr {τ τ' : Type} [Finite τ] (σ : τ → MvPowerSeries τ' (ResidueField O)) (hσ : MvPowerSeries.HasSubst σ)
    (u : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst σ (chr O u f) = chr O u (MvPowerSeries.subst σ f) := by
  unfold chr PowerSeries.subst
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hf) hσ]

theorem subst_sub2 {k n : ℕ} (σ : Fin (k + 1) → R0 O n) (hσ : MvPowerSeries.HasSubst σ) (u v : R0 O k)
    (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0) (F : MvPowerSeries (Fin 2) (ResidueField O)) :
    MvPowerSeries.subst σ (sub2 u v F) = sub2 (MvPowerSeries.subst σ u) (MvPowerSeries.subst σ v) F := by
  unfold sub2
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by split_ifs <;> assumption) hσ]
  congr 1
  funext i
  split_ifs <;> rfl

theorem fv_constantCoeff_eq (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv
  split_ifs <;> simp

theorem exists_Q {a n c k M M' : ℕ} (hck : c + k ≤ n) (hM : M' ≤ M) :
    ∃ Q : R0 O n, (3 * D.N ≤ a + c + k → mix (O := O) D a n ^ M = shiftedMultiplier O D a c k n ^ M' * Q) ∧
      (¬ 3 * D.N ≤ a + c + k → Q = mix (O := O) D a n ^ M) := by
  by_cases h : 3 * D.N ≤ a + c + k
  · obtain ⟨R, hR⟩ := shiftedMultiplier_dvd (O := O) (D := D) (a := a) hck
    refine ⟨shiftedMultiplier O D a c k n ^ (M - M') * R ^ M, fun _ => ?_, fun h' => absurd h h'⟩
    rw [hR, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hM]
  · exact ⟨_, fun h' => absurd h' h, fun _ => rfl⟩

end ArtinAllFieldsProofs.GrowthAtP
end
end
