import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.BasePointCharacter
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem chr_unit_ne_one (u : ℤ_[p]ˣ) (g : PowerSeries (ResidueField O)) (hg0 : PowerSeries.constantCoeff g = 0) (hg : g ≠ 0) :
    chr O (u : ℤ_[p]) g ≠ 1 := by
  classical
  have hex : ∃ d, PowerSeries.coeff d g ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hg (PowerSeries.ext fun m => by simpa using hne m)
  have hdne : PowerSeries.coeff (Nat.find hex) g ≠ 0 := Nat.find_spec hex
  have hlt : ∀ m < Nat.find hex, PowerSeries.coeff m g = 0 := fun m hm => by
    have := Nat.find_min hex hm
    push Not at this
    exact this
  set d := Nat.find hex with hd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso; apply hdne; rw [h0]; simpa using hg0
    · exact h0
  obtain ⟨h, hh⟩ : (PowerSeries.X : PowerSeries (ResidueField O)) ^ d ∣ g := PowerSeries.X_pow_dvd_iff.2 hlt
  have hpow : ∀ j, j ≠ 1 → PowerSeries.coeff d (g ^ j) = 0 := by
    intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have : j = 0 := by omega
      subst this
      simp [PowerSeries.coeff_one, show d ≠ 0 by omega]
    · rw [hh, mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul', if_neg]
      intro hle
      have : d * 2 ≤ d * j := Nat.mul_le_mul_left d hj2
      omega
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  intro h1
  have hc := congrArg (PowerSeries.coeff d) h1
  have hsum : PowerSeries.coeff d (chr O (u : ℤ_[p]) g) =
      PowerSeries.coeff 1 ((PowerSeries.binomialSeries ℤ_[p] (u : ℤ_[p])).map ((residue O).comp (padicIntHom p O))) *
        PowerSeries.coeff d g := by
    unfold chr
    have := PowerSeries.coeff_subst hs ((PowerSeries.binomialSeries ℤ_[p] (u : ℤ_[p])).map ((residue O).comp (padicIntHom p O)))
      (Finsupp.single () d)
    change PowerSeries.coeff d _ = _ at this
    rw [this, finsum_eq_single _ 1]
    · simp only [pow_one, smul_eq_mul]
      rfl
    · intro j hj
      have := hpow j hj
      change PowerSeries.coeff d (g ^ j) = 0 at this
      simp only [smul_eq_mul]
      rw [show (MvPowerSeries.coeff (Finsupp.single () d)) (g ^ j) = PowerSeries.coeff d (g ^ j) from rfl, this, mul_zero]
  rw [hsum, PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff,
    Ring.choose_one_right, smul_eq_mul, mul_one] at hc
  have hu : (residue O) (padicIntHom p O (u : ℤ_[p])) ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]
    exact fun hm => (IsLocalRing.mem_maximalIdeal _).1 hm ((u.isUnit).map (padicIntHom p O))
  exact mul_ne_zero hu hdne hc

theorem chr_eq_one (b : ℤ_[p]) (g : PowerSeries (ResidueField O)) (hg0 : PowerSeries.constantCoeff g = 0) (hg : g ≠ 0)
    (h : chr O b g = 1) : b = 0 := by
  by_contra hb
  have hspec := PadicInt.unitCoeff_spec hb
  have hgc : MvPowerSeries.constantCoeff g = 0 := hg0
  have e : chr O b g = chr O (PadicInt.unitCoeff hb : ℤ_[p]) g ^ (p ^ b.valuation) := by
    rw [← chr_nat_mul_2 O _ _ g hgc]
    congr 1
    exact hspec.trans (by push_cast; ring)
  rw [e] at h
  have : CharP (ResidueField O) p := BaseChange₃.FormalExpansion.charP_residue O
  have : CharP (PowerSeries (ResidueField O)) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField O) (PowerSeries (ResidueField O))).injective p
  have h2 : (chr O (PadicInt.unitCoeff hb : ℤ_[p]) g - 1) ^ (p ^ b.valuation) = 0 := by
    rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact chr_unit_ne_one _ g hg0 hg (sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 h2))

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

theorem constantCoeff_fv_basePoint (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv D a n M x : R0 O n) = 0 := by
  unfold fv
  split_ifs <;> simp

theorem chr_at_zero {τ : Type} (c : ℤ_[p]) : chr O c (0 : MvPowerSeries τ (ResidueField O)) = 1 := by
  unfold chr
  ext e
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (map_zero _)), finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff]
  · intro d hd
    simp [zero_pow hd]

theorem subst_chr_prod {n : ℕ} (a M : ℕ) (b : Fin (n + 1) → ℤ_[p]) (φ : Fin (n + 1) → PowerSeries (ResidueField O))
    (hφ : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0) (h : ∏ x, chr O (b x) (fv D a n M x : R0 O n) = 1) :
    ∏ x, chr O (b x) (MvPowerSeries.subst φ (fv D a n M x : R0 O n)) = 1 := by
  have hs : MvPowerSeries.HasSubst φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hφ
  have h' := congrArg (MvPowerSeries.substAlgHom (R := ResidueField O) hs) h
  rw [map_prod, map_one] at h'
  rw [← h']
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [MvPowerSeries.coe_substAlgHom, chr_subst O _ _ (constantCoeff_fv_basePoint a n M x) φ hs]

theorem chr_prod_plain (a n M : ℕ) (b : Fin (n + 1) → ℤ_[p]) (h : ∏ x, chr O (b x) (fv D a n M x : R0 O n) = 1)
    (x₀ : Fin (n + 1)) (hx₀ : ¬ (3 * D.N ≤ a + n ∧ a + x₀.1 < 3 * D.N)) : b x₀ = 0 := by
  classical
  set φ : Fin (n + 1) → PowerSeries (ResidueField O) := fun y => if y = x₀ then PowerSeries.X else 0 with hφdef
  have hφ : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0 := by
    intro i; simp only [hφdef]; split_ifs
    · exact PowerSeries.constantCoeff_X
    · simp
  have hs : MvPowerSeries.HasSubst φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hφ
  have h1 := subst_chr_prod a M b φ hφ h
  rw [Fintype.prod_eq_single x₀] at h1
  · have e : MvPowerSeries.subst φ (fv D a n M x₀ : R0 O n) = PowerSeries.X := by
      unfold fv
      rw [if_neg hx₀, MvPowerSeries.subst_X hs]
      simp [hφdef]
    rw [e] at h1
    exact chr_eq_one (b x₀) PowerSeries.X PowerSeries.constantCoeff_X PowerSeries.X_ne_zero h1
  · intro y hy
    have e : MvPowerSeries.subst φ (fv D a n M y : R0 O n) = 0 := by
      unfold fv
      split_ifs
      · rw [← MvPowerSeries.coe_substAlgHom hs, map_mul, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs]
        simp [hφdef, hy]
      · rw [MvPowerSeries.subst_X hs]
        simp [hφdef, hy]
    rw [e]
    exact chr_at_zero _

theorem chr_prod_mixed (a n M : ℕ) (b : Fin (n + 1) → ℤ_[p]) (h : ∏ x, chr O (b x) (fv D a n M x : R0 O n) = 1)
    (x₀ : Fin (n + 1)) (hx₀ : 3 * D.N ≤ a + n ∧ a + x₀.1 < 3 * D.N) : b x₀ = 0 := by
  classical
  have hpl : ∀ y : Fin (n + 1), 3 * D.N ≤ a + y.1 → b y = 0 := fun y hy => chr_prod_plain a n M b h y (by omega)
  set φ : Fin (n + 1) → PowerSeries (ResidueField O) := fun y =>
    if y = x₀ then PowerSeries.X else if 3 * D.N ≤ a + y.1 then PowerSeries.X ^ (y.1 + 2) else 0 with hφdef
  have hφ : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0 := by
    intro i; simp only [hφdef]; split_ifs
    · exact PowerSeries.constantCoeff_X
    · exact (map_pow PowerSeries.constantCoeff _ _).trans (by simp)
    · simp
  have hs : MvPowerSeries.HasSubst φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hφ
  set σ := MvPowerSeries.substAlgHom (R := ResidueField O) hs with hσdef
  have hσ : ∀ x : R0 O n, MvPowerSeries.subst φ x = σ x := fun x => by rw [hσdef, MvPowerSeries.coe_substAlgHom]
  have hX : ∀ y, σ (MvPowerSeries.X y) = φ y := fun y => by rw [← hσ]; exact MvPowerSeries.subst_X hs y
  have hsec : ∀ y : Fin (n + 1), 3 * D.N ≤ a + y.1 → φ y = PowerSeries.X ^ (y.1 + 2) := by
    intro y hy
    have : y ≠ x₀ := fun e => by subst e; omega
    simp [hφdef, this, hy]
  have hm : σ (mix (O := O) D a n) ≠ 0 := by
    unfold mix
    simp only [map_prod, apply_ite σ, map_mul, map_sub, map_one, hX]
    refine Finset.prod_ne_zero_iff.2 fun y _ => ?_
    split_ifs with hy
    · refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun y' _ => ?_)
      · rw [hsec y hy]; exact pow_ne_zero _ PowerSeries.X_ne_zero
      · split_ifs with hy'
        · rw [hsec y hy, hsec y' hy'.1]
          intro heq
          have := congrArg (PowerSeries.coeff (y.1 + 2)) (sub_eq_zero.1 heq)
          have hne : y.1 ≠ y'.1 := Fin.val_ne_of_ne (ne_of_lt hy'.2)
          simp [PowerSeries.coeff_X_pow, hne] at this
        · exact one_ne_zero
    · exact one_ne_zero
  have h1 := subst_chr_prod a M b φ hφ h
  simp only [hσ] at h1
  rw [Fintype.prod_eq_single x₀] at h1
  · have e : σ (fv D a n M x₀ : R0 O n) = PowerSeries.X * σ (mix (O := O) D a n) ^ M := by
      unfold fv
      rw [if_pos hx₀, map_mul, map_pow, hX]
      simp [hφdef]
    rw [e] at h1
    refine chr_eq_one (b x₀) _ ?_ (mul_ne_zero PowerSeries.X_ne_zero (pow_ne_zero _ hm)) h1
    simp
  · intro y hy
    by_cases hk : 3 * D.N ≤ a + y.1
    · have e : σ (fv D a n M y : R0 O n) = PowerSeries.X ^ (y.1 + 2) := by
        unfold fv
        rw [if_neg (by omega), hX, hsec y hk]
      rw [e, hpl y hk]
      exact chr_zero_4 O _ ((map_pow PowerSeries.constantCoeff _ _).trans (by simp))
    · have e : σ (fv D a n M y : R0 O n) = 0 := by
        unfold fv
        rw [if_pos ⟨hx₀.1, by omega⟩, map_mul, hX]
        simp [hφdef, hy, hk]
      rw [e]
      exact chr_at_zero _

theorem chr_prod_eq_one (a n M : ℕ) (b : Fin (n + 1) → ℤ_[p])
    (h : ∏ x, chr O (b x) (fv D a n M x : R0 O n) = 1) : ∀ x, b x = 0 := by
  intro x₀
  by_cases hx₀ : 3 * D.N ≤ a + n ∧ a + x₀.1 < 3 * D.N
  · exact chr_prod_mixed a n M b h x₀ hx₀
  · exact chr_prod_plain a n M b h x₀ hx₀

theorem prod_chr_fv_pow_injective (a n M : ℕ) (c : Fin (n + 1) → ℤ_[p]) (hc : ∀ x, c x ≠ 0) :
    Function.Injective fun e : Fin (n + 1) → ℕ => ∏ x, chr O (c x) (fv D a n M x : R0 O n) ^ e x := by
  intro e e' he
  simp only at he
  have hf := constantCoeff_fv_basePoint (O := O) (D := D) a n M
  have key : ∀ e : Fin (n + 1) → ℕ, ∏ x, chr O (c x) (fv D a n M x : R0 O n) ^ e x =
      ∏ x, chr O ((e x : ℤ_[p]) * c x) (fv D a n M x : R0 O n) := fun e =>
    Finset.prod_congr rfl fun x _ => (chr_nat_mul_2 O _ _ _ (hf x)).symm
  rw [key, key] at he
  have h1 : ∏ x, chr O ((e x : ℤ_[p]) * c x - (e' x : ℤ_[p]) * c x) (fv D a n M x : R0 O n) = 1 := by
    have := congrArg (· * ∏ x, chr O (-((e' x : ℤ_[p]) * c x)) (fv D a n M x : R0 O n)) he
    simp only [← Finset.prod_mul_distrib, chr_mul_neg O _ _ (hf _), Finset.prod_const_one] at this
    rw [← this]
    exact Finset.prod_congr rfl fun x _ => by rw [sub_eq_add_neg, chr_add_3 O _ _ _ (hf x)]
  have h2 := chr_prod_eq_one a n M _ h1
  funext x
  have h3 : ((e x : ℤ_[p]) - e' x) * c x = 0 := by rw [sub_mul]; exact h2 x
  have h4 : (e x : ℤ_[p]) = e' x := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (hc x))
  exact_mod_cast h4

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

attribute [-simp] CompatibilityTheory.Module.Basis.repr_reindex in
theorem base_of_pre_spans (s : Seeds D) {a n : ℕ}
    {R' : Type} [CommRing R'] [IsDomain R'] [Algebra O R'] [Algebra (R0 O n) R'] [IsScalarTower O (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) :
    SpansAt (fun g : D.Γ => (uP O D Unit n).r g) ⊤ (RingHom.ker (P.hom O)) := by
  classical
  let Y : D.Γ → Mat n (FractionRing R') := fun g => (P.r g).map (algebraMap R' (FractionRing R'))
  have hsp : Submodule.span (FractionRing R') (Set.range Y) = ⊤ := by
    refine span_top_of Y ?_ ?_ ?_ ?_
    · ext i k
      simp only [Y, Matrix.map_apply, OneMemClass.coe_one, root_one hP]
      by_cases hik : i = k
      · subst hik; simp
      · simp [Matrix.one_apply_ne hik]
    · intro g h
      ext i k
      have hg := Γ_mem (D := D) g.1 g.2
      have hh := Γ_mem (D := D) h.1 h.2
      simp only [Y, Matrix.map_apply, Subgroup.coe_mul, mulAtOrigin, Matrix.of_apply]
      split_ifs with hik
      · subst hik; rw [root_mul_diag hP hg.1 hh.1 hg.2, map_mul]
      · rw [root_mul_off hP hg.1 hh.1 hg.2 hik, map_add, map_mul, map_mul]
    · intro x y hxy
      obtain ⟨g₀, hg₀, hγ, hγ'⟩ := s.ne
      obtain ⟨M, hM, -⟩ := hP.chars
      have hmem := Γ_mem (D := D) g₀ hg₀
      refine ⟨⟨g₀, hg₀⟩, fun heq => hxy ?_⟩
      have heq' : P.r g₀ x x = P.r g₀ y y := IsFractionRing.injective R' (FractionRing R') heq
      rw [hM g₀ ⟨hmem.1, hmem.2⟩ x, hM g₀ ⟨hmem.1, hmem.2⟩ y] at heq'
      have hc : ∀ z : Fin (n + 1), kindOf s (a + z.1) g₀ ≠ 0 := by
        intro z
        unfold kindOf
        split_ifs
        · exact hγ'
        · exact hγ
      have e1 : ∀ z : Fin (n + 1), (∏ i, chr O (kindOf s (a + i.1) g₀) (fv D a n M i : R0 O n) ^
          (Pi.single z 1 : Fin (n + 1) → ℕ) i) = chr O (kindOf s (a + z.1) g₀) (fv D a n M z : R0 O n) := by
        intro z
        simp [Pi.single_apply, pow_ite]
      have key := prod_chr_fv_pow_injective a n M _ hc (a₁ := Pi.single x 1) (a₂ := Pi.single y 1)
        (by simp only; rw [e1, e1]; exact hP.inj heq')
      by_contra hne
      have := congrFun key x
      simp [hne] at this
    · intro x y hxy c
      obtain ⟨g, hg, hne⟩ := hP.cls x y hxy c
      exact ⟨⟨g, hg⟩, by simpa [Y, map_sub] using hne⟩
  obtain ⟨g, hdet⟩ : ∃ g : Fin (n + 1) × Fin (n + 1) → D.Γ, (Matrix.of fun a b => Y (g b) a.1 a.2).det ≠ 0 := by
    let st := Matrix.stdBasis (FractionRing R') (Fin (n + 1)) (Fin (n + 1))
    obtain ⟨b, h⟩ : ∃ b : Module.Basis (Fin (n + 1) × Fin (n + 1)) (FractionRing R') (Mat n (FractionRing R')),
        ∀ i, ∃ g, Y g = b i :=
      ⟨(Module.Basis.ofSpan hsp.ge).reindex ((Module.Basis.ofSpan hsp.ge).indexEquiv st),
        fun i => Module.Basis.ofSpan_subset hsp.ge ⟨_, (Module.Basis.reindex_apply ..).symm⟩⟩
    choose g h using h
    refine ⟨g, fun m => (st.isUnit_det b).ne_zero ?_⟩
    rw [st.det_apply, ← m]
    congr 1
    ext
    simp [Module.Basis.toMatrix_apply, ← h, st, Matrix.stdBasis]
  refine (JetLifting.spans_iff (RingHom.ker_isPrime _)).2 ⟨g, fun hm => hdet ?_⟩
  rw [RingHom.mem_ker] at hm
  have e2 : P.hom O (Matrix.of fun a b => (uP O D Unit n).r (g b) a.1 a.2).det =
      (Matrix.of fun a b => P.r (g b) a.1 a.2).det := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [hom_uP_r P hP.ev]
  have e3 : (Matrix.of fun a b => Y (g b) a.1 a.2) =
      (algebraMap R' (FractionRing R')).mapMatrix (Matrix.of fun a b => P.r (g b) a.1 a.2) := by
    ext a b
    simp [Y]
  rw [e3, ← RingHom.map_det, ← e2, hm, map_zero]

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

theorem base_of_pre_indep (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) {a n : ℕ}
    {R' : Type} [CommRing R'] [IsDomain R'] [Algebra O R'] [Algebra (R0 O n) R'] [IsScalarTower O (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) (v : D.K.Prime) (hv : v.place ∈ A.set) :
    Function.Injective fun e : Fin (n + 1) → ℕ => ∏ i, (atP (RingHom.ker (P.hom O))).r (frob v) i i ^ e i := by
  obtain ⟨M, hM, -⟩ := hP.chars
  have hmem : ((frob v : D.K.G) : 𝔾 p) ∈ D.F ⊓ D.E.E := D.K_le_k (frob v).2
  have hc : ∀ x : Fin (n + 1), kindOf s (a + x.1) (frob v) ≠ 0 := by
    intro x
    unfold kindOf
    split_ifs
    · exact (h v hv).2.1
    · exact (h v hv).1
  have key : ∀ e : Fin (n + 1) → ℕ, ιq O P (∏ i, (atP (RingHom.ker (P.hom O))).r (frob v) i i ^ e i) =
      algebraMap R' (FractionRing R') (algebraMap (R0 O n) R'
        (∏ i, chr O (kindOf s (a + i.1) (frob v)) (fv D a n M i : R0 O n) ^ e i)) := by
    intro e
    simp only [map_prod, map_pow, ιq_atP_r P hP.ev, hM _ hmem]
  intro e e' he
  have he' := congrArg (ιq O P) he
  simp only at he'
  rw [key, key] at he'
  exact prod_chr_fv_pow_injective a n M _ hc (hP.inj (IsFractionRing.injective R' (FractionRing R') he'))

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

theorem base_of_pre_sep (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) {a n : ℕ}
    {R' : Type} [CommRing R'] [IsDomain R'] [Algebra O R'] [Algebra (R0 O n) R'] [IsScalarTower O (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) (v : D.K.Prime) (hv : v.place ∈ A.set) :
    ((atP (RingHom.ker (P.hom O))).charpoly (disc n) (frob v)).Separable := by
  have : (RingHom.ker (P.hom O)).IsPrime := RingHom.ker_isPrime _
  rw [charpoly_disc _ (atP_ker_l_eq_zero P hP.ev hP.l), Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  have hi := base_of_pre_indep s h hP v hv
  have e1 : ∀ z : Fin (n + 1), (∏ i, (atP (RingHom.ker (P.hom O))).r (frob v) i i ^ (Pi.single z 1 : Fin (n + 1) → ℕ) i) =
      (atP (RingHom.ker (P.hom O))).r (frob v) z z := by
    intro z
    simp [Pi.single_apply, pow_ite]
  have := @hi (Pi.single x 1) (Pi.single y 1) (by simp only; rw [e1, e1, hxy])
  by_contra hne
  have := congrFun this x
  simp [Pi.single_apply, hne] at this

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

theorem base_of_pre (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) {a n : ℕ}
    {R' : Type} [CommRing R'] [IsDomain R'] [Algebra O R'] [Algebra (R0 O n) R'] [IsScalarTower O (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) : IsPBase (disc n) A (RingHom.ker (P.hom O)) (quiet D (a + n)) :=
  { prime := RingHom.ker_isPrime _
    spans := base_of_pre_spans s hP
    sep := fun v hv => base_of_pre_sep s h hP v hv
    level := hP.sol
    indep := fun v hv => base_of_pre_indep s h hP v hv }

end ArtinAllFieldsProofs.GrowthAtP
end
end
