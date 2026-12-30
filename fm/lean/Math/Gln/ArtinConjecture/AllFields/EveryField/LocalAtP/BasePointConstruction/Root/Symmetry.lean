import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.SymmetryGeneric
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

variable {n : ℕ}

theorem charP_res_2 : CharP (ResidueField O) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (residue O)]
  exact (Ideal.Quotient.eq_zero_iff_mem).2 (IsScal.p_mem (p := p) (O := O))

theorem res_unit_ne (u : ℤ_[p]ˣ) : ((residue O).comp (padicIntHom p O)) (u : ℤ_[p]) ≠ 0 :=
  ((u.isUnit.map ((residue O).comp (padicIntHom p O)))).ne_zero

theorem binom_nsmul (u : ℤ_[p]) (N : ℕ) :
    PowerSeries.binomialSeries ℤ_[p] (N • u) = (PowerSeries.binomialSeries ℤ_[p] u) ^ N := by
  induction N with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ N ih => rw [succ_nsmul, PowerSeries.binomialSeries_add, ih, pow_succ]

theorem binom_coeff_zero (c : ℤ_[p]) :
    PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O))) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff]
  simp

theorem binom_coeff_one (c : ℤ_[p]) :
    PowerSeries.coeff 1 ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O))) =
      ((residue O).comp (padicIntHom p O)) c := by
  rw [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff]
  simp

theorem binom_ne_one (c : ℤ_[p]) (hc : c ≠ 0) :
    (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) ≠ 1 := by
  have := charP_res_2 (O := O) (p := p)
  have hC : CharP (PowerSeries (ResidueField O)) p := (RingHom.charP_iff PowerSeries.C PowerSeries.C_injective p).1 this
  set ρ := (residue O).comp (padicIntHom p O)
  set u := PadicInt.unitCoeff hc
  set m := c.valuation
  have hcu : c = (p ^ m : ℕ) • (u : ℤ_[p]) := by
    rw [nsmul_eq_mul, mul_comm]
    push_cast
    exact PadicInt.unitCoeff_spec hc
  set Y := (PowerSeries.binomialSeries ℤ_[p] (u : ℤ_[p])).map ρ - 1
  have hB : (PowerSeries.binomialSeries ℤ_[p] (u : ℤ_[p])).map ρ = Y + 1 := by simp [Y]
  rw [hcu, binom_nsmul, map_pow, hB, add_pow_char_pow, one_pow]
  intro h
  have hY : Y ^ p ^ m = 0 := by linear_combination h
  have hY0 : Y = 0 := pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 hY
  have h1 := congrArg (PowerSeries.coeff 1) hY0
  simp only [Y, map_sub, PowerSeries.coeff_one, map_zero, one_ne_zero, if_false, sub_zero] at h1
  exact res_unit_ne (O := O) u ((binom_coeff_one (O := O) (u : ℤ_[p])).symm.trans h1)

theorem chr_X_inj (c : ℤ_[p]) (hc : c ≠ 0) : Function.Injective (fun x : Fin (n + 1) => chr O c (MvPowerSeries.X x : R0 O n)) := by
  intro x y hxy
  by_contra hne
  set B := (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O))
  let σx : Fin (n + 1) → PowerSeries (ResidueField O) := fun z => if z = x then PowerSeries.X else 0
  have hσ : HasSubst σx := hasSubst_of_constantCoeff_zero (fun z => by
    by_cases hz : z = x
    · simp [σx, hz, PowerSeries.X]
    · simp [σx, hz])
  have hX : ∀ z : Fin (n + 1), HasSubst (fun _ : Unit => (X z : R0 O n)) :=
    fun z => hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hx : subst σx (chr O c (X x : R0 O n)) = B := by
    unfold chr PowerSeries.subst
    rw [subst_comp_subst_apply (hX x) hσ]
    simp only [subst_X hσ, σx, if_pos rfl]
    have : (fun _ : Unit => (PowerSeries.X : PowerSeries (ResidueField O))) = MvPowerSeries.X := by
      funext u
      rfl
    rw [this, subst_self]
    rfl
  obtain ⟨Z, hZ⟩ : PowerSeries.X ∣ B - 1 := PowerSeries.X_dvd_iff.2 (by simp [B, binom_coeff_zero])
  have hy : subst σx (chr O c (X y : R0 O n)) = 1 := by
    unfold chr PowerSeries.subst
    rw [subst_comp_subst_apply (hX y) hσ]
    simp only [subst_X hσ, σx, if_neg (Ne.symm hne)]
    have hB1 : B = 1 + PowerSeries.X * Z := by rw [← hZ]; ring
    change subst (fun _ : Unit => (0 : PowerSeries (ResidueField O))) B = 1
    rw [hB1, ← coe_substAlgHom HasSubst.zero, map_add, map_mul, map_one]
    have h0 : substAlgHom (R := ResidueField O) HasSubst.zero (PowerSeries.X : PowerSeries (ResidueField O)) =
        (0 : PowerSeries (ResidueField O)) := by
      rw [coe_substAlgHom]
      exact subst_X HasSubst.zero ()
    rw [h0, zero_mul, add_zero]
  have := congrArg (subst σx) hxy
  rw [hx, hy] at this
  exact binom_ne_one c hc this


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


open Polynomial

variable {k n : ℕ}

theorem poly_coeff {R : Type} [CommRing R] (a : Fin (n + 1) → R) (i : Fin (n + 1)) : (poly a).coeff i.1 = a i := by
  unfold poly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg (fun h => hb (Fin.ext h).symm)) (by simp)]
  simp

theorem poly_eval {R : Type} [CommRing R] (a : Fin (n + 1) → R) (x : R) : (poly a).eval x = ∑ i, a i * x ^ i.1 := by
  simp [poly, Polynomial.eval_finsetSum]

theorem poly_degree {R : Type} [CommRing R] (a : Fin (n + 1) → R) : (poly a).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
  Polynomial.degree_sum_fin_lt a


theorem eval_modByMonic_root {R : Type} [CommRing R] (f q : R[X]) (x : R) (hx : q.eval x = 0) :
    (f %ₘ q).eval x = f.eval x := by
  have hmod : f %ₘ q + q * (f /ₘ q) = f := modByMonic_add_div f q
  conv_rhs => rw [← hmod]
  rw [eval_add, eval_mul, hx, zero_mul, add_zero]

theorem interp {R : Type} [CommRing R] [IsDomain R] {k : ℕ} (w : Fin (k + 1) → R) (hw : Function.Injective w)
    (f : R[X]) (b : Fin (k + 1) → R) (hfb : ∀ a, f.eval (w a) = (poly b).eval (w a)) :
    f %ₘ ∏ a, (X - C (w a)) = poly b := by
  have hq : (∏ a, (X - C (w a))).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have hqdeg : (∏ a, (X - C (w a))).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hq.ne_zero, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image w)
  · rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (poly_degree _))
    rw [← hqdeg]
    exact degree_modByMonic_lt _ hq
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [eval_modByMonic_root _ _ _ (by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)), hfb]

theorem chart_rename (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (e : Fin (k + 1) ↪ Fin (n + 1)) (hn : n < 3 * D.N) (M M' : ℕ) (v : TamePrime D.K)
    (en : Fin (n + 1) → R0 O n) (ek : Fin (k + 1) → R0 O k)
    (hen : v.1 ∉ s.S.primes → en = 0) (hek : v.1 ∉ s.S.primes → ek = 0)
    (sn : ∀ x : Fin (n + 1), chr O (kindOf s (0 + x.1) (tau v.1)) (fv D 0 n M x) =
      1 + ∑ i : Fin (n + 1), en i * (chr O (kindOf s (0 + x.1) (frob v.1)) (fv D 0 n M x) - 1) ^ i.1)
    (sk : ∀ x : Fin (k + 1), chr O (kindOf s (0 + x.1) (tau v.1)) (fv D 0 k M' x) =
      1 + ∑ i : Fin (k + 1), ek i * (chr O (kindOf s (0 + x.1) (frob v.1)) (fv D 0 k M' x) - 1) ^ i.1)
    (i : Fin (k + 1)) :
    (poly (fun j => (MvPowerSeries.C (en j) : RootPowerSeriesRing O n)) %ₘ ∏ a, (Polynomial.X - Polynomial.C
      (mkR D (rootChi O s 0 n M) (rootEntry O s Eu 0 n M) (frob v.1) (e a) (e a) - 1))).coeff i =
      rootRenameRingHom O e (MvPowerSeries.C (ek i)) := by
  have hF : (frob v.1 : 𝔾 p) ∈ D.F ⊓ D.E.E := le_inf D.K_le_F D.K.le (frob v.1).2
  have hk := low_k e hn
  have hdiag : ∀ a, mkR D (rootChi O s 0 n M) (rootEntry O s Eu 0 n M) (frob v.1) (e a) (e a) =
      rootChi O s 0 n M (e a) (frob v.1) := by
    intro a
    have h1 : (frob v.1 : 𝔾 p) ∈ D.F := (Subgroup.mem_inf.1 hF).1
    have h2 : (frob v.1 : 𝔾 p) ∈ D.E.E := (Subgroup.mem_inf.1 hF).2
    simp [mkR, h1, h2, rE]
  simp only [hdiag]
  by_cases hv : v.1 ∈ s.S.primes
  swap
  · rw [hen hv, hek hv]
    simp [poly]
  have hc : s.γ' (frob v.1) ≠ 0 := (s.deep v.1 hv v.2).2.1
  have hW : ∀ x : Fin (n + 1), rootChi O s 0 n M x (frob v.1) - 1 =
      MvPowerSeries.C (chr O (s.γ' (frob v.1)) (MvPowerSeries.X x) - 1) := by
    intro x
    rw [chi_low s hn, map_sub, map_one]
  have hWk : ∀ x : Fin (k + 1), rootChi O s 0 n M (e x) (frob v.1) - 1 =
      rootRenameRingHom O e (MvPowerSeries.C (chr O (s.γ' (frob v.1)) (MvPowerSeries.X x) - 1)) := by
    intro x
    rw [hW, rootRenameRingHom_C]
    simp [renR_chr_X]
  have hinj : Function.Injective fun a : Fin (k + 1) => rootChi O s 0 n M (e a) (frob v.1) - 1 := by
    intro a b hab
    simp only [hW] at hab
    have h1 := MvPowerSeries.C_injective hab
    have h2 : chr O (s.γ' (frob v.1)) (MvPowerSeries.X (e a) : R0 O n) = chr O (s.γ' (frob v.1)) (MvPowerSeries.X (e b)) := by
      simpa using h1
    exact e.injective (chr_X_inj _ hc h2)
  have hsn : ∀ x : Fin (n + 1), ∑ i : Fin (n + 1), en i * (chr O (s.γ' (frob v.1)) (MvPowerSeries.X x) - 1) ^ i.1 =
      chr O (s.γ' (tau v.1)) (MvPowerSeries.X x) - 1 := by
    intro x
    have := sn x
    rw [fv_eq_of_lt hn, kindOf_low s (by omega)] at this
    rw [this]
    ring
  have hsk : ∀ x : Fin (k + 1), ∑ i : Fin (k + 1), ek i * (chr O (s.γ' (frob v.1)) (MvPowerSeries.X x) - 1) ^ i.1 =
      chr O (s.γ' (tau v.1)) (MvPowerSeries.X x) - 1 := by
    intro x
    have := sk x
    rw [fv_eq_of_lt hk, kindOf_low s (by omega)] at this
    rw [this]
    ring
  have hl : ∀ a : Fin (k + 1), (poly (fun j => (MvPowerSeries.C (en j) : RootPowerSeriesRing O n))).eval (rootChi O s 0 n M (e a) (frob v.1) - 1) =
      MvPowerSeries.C (chr O (s.γ' (tau v.1)) (MvPowerSeries.X (e a)) - 1) := by
    intro a
    rw [poly_eval, hW (e a)]
    simp only [← map_pow, ← map_mul, ← map_sum, hsn]
  have hr : ∀ a : Fin (k + 1), (poly (fun j => rootRenameRingHom O e (MvPowerSeries.C (ek j)))).eval (rootChi O s 0 n M (e a) (frob v.1) - 1) =
      MvPowerSeries.C (chr O (s.γ' (tau v.1)) (MvPowerSeries.X (e a)) - 1) := by
    intro a
    rw [poly_eval, hWk a]
    simp only [← map_pow, ← map_mul, ← map_sum, hsk]
    rw [rootRenameRingHom_C]
    simp [renR_chr_X]
  rw [interp (fun a => rootChi O s 0 n M (e a) (frob v.1) - 1) hinj _ (fun j => rootRenameRingHom O e (MvPowerSeries.C (ek j)))
    (fun a => (hl a).trans (hr a).symm), poly_coeff]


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

theorem root_symm (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (n : ℕ) (hn : n < 3 * D.N) (k : ℕ) (e : Fin (k + 1) ↪ Fin (n + 1)) :
    ∃ φ : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n, Function.Injective φ ∧ (rootPt O s l h 0 n).along e = (rootPt O s l h 0 k).map φ := by
  refine ⟨rootRenameAlgHom O e, rootRenameRingHom_injective e, ?_⟩
  exact mkPt_symm (D := D) e (rootRenameRingHom O e) _ _ _ _ _ _ _ _
    (fun g => mkR_submatrix_eq_map_rootRenameRingHom s _ e hn _ _ g)
    (fun i g => (rootRenameRingHom_rootChi s e hn _ _ i g).symm)
    (fun v i j => (rootRename_rootZ s _ _ e hn _ _ v i j).symm)
    (fun v i => chart_rename s _ e hn _ _ v _ _
      ((exists_M (O := O) s h 0 n).choose_spec (RootBound₂ O s h 0 n) (M0_le_rootBound s h 0 n) v).choose_spec.2.1
      ((exists_M (O := O) s h 0 k).choose_spec (RootBound₂ O s h 0 k) (M0_le_rootBound s h 0 k) v).choose_spec.2.1
      ((exists_M (O := O) s h 0 n).choose_spec (RootBound₂ O s h 0 n) (M0_le_rootBound s h 0 n) v).choose_spec.2.2
      ((exists_M (O := O) s h 0 k).choose_spec (RootBound₂ O s h 0 k) (M0_le_rootBound s h 0 k) v).choose_spec.2.2 i)

end ArtinAllFieldsProofs.GrowthAtP
end
end
