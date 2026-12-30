import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Multiplier
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.SubstitutionInjective
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem dist_charP_residue : CharP (ResidueField O) p := by
  have h0 : ((p : ℕ) : ResidueField O) = 0 := by
    rw [← map_natCast (residue O), residue_eq_zero_iff]
    exact IsScal.p_mem
  exact (CharP.charP_iff_prime_eq_zero (Fact.out)).mpr h0

theorem dist_binomialSeries_nsmul (w : ℤ_[p]) (N : ℕ) :
    PowerSeries.binomialSeries ℤ_[p] (N • w) = PowerSeries.binomialSeries ℤ_[p] w ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [succ_nsmul, PowerSeries.binomialSeries_add, ih, pow_succ]

theorem dist_chr_nsmul {τ : Type} (w : ℤ_[p]) (N : ℕ) (g : MvPowerSeries τ (ResidueField O))
    (hg : MvPowerSeries.constantCoeff g = 0) : chr O (N • w) g = chr O w g ^ N := by
  unfold chr
  rw [dist_binomialSeries_nsmul, map_pow, PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero hg)]

theorem dist_chr_zero {τ : Type} (u : ℤ_[p]) : chr O u (0 : MvPowerSeries τ (ResidueField O)) = 1 := by
  unfold chr
  rw [PowerSeries.subst_zero_eq_C_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff, map_one, map_one]
  exact map_one _

theorem dist_chr_unit_ne_one {τ : Type} (w : ℤ_[p]) (hw : IsUnit w) (g : MvPowerSeries τ (ResidueField O))
    (hg : MvPowerSeries.constantCoeff g = 0) (hg0 : g ≠ 0) : chr O w g ≠ 1 := by
  set φ := (residue O).comp (padicIntHom p O) with hφ
  set B := (PowerSeries.binomialSeries ℤ_[p] w).map φ with hBdef
  have hc0 : PowerSeries.coeff 0 B = 1 := by
    rw [hBdef, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Ring.choose_zero_right, one_smul, map_one]
  have hc1 : PowerSeries.coeff 1 B = φ w := by
    rw [hBdef, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Ring.choose_one_right, smul_eq_mul, mul_one]
  set T := PowerSeries.mk fun k => PowerSeries.coeff (k + 2) B with hT
  have hB : B = PowerSeries.C (1 : ResidueField O) + PowerSeries.X * (PowerSeries.C (φ w) + PowerSeries.X * T) := by
    ext k
    rcases k with _ | _ | k
    · simp [hc0]
    · simp [hc1, PowerSeries.coeff_succ_X_mul]
    · simp [hT, PowerSeries.coeff_succ_X_mul]
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero hg
  have he : chr O w g = 1 + g * (MvPowerSeries.C (φ w) + g * PowerSeries.subst g T) := by
    change PowerSeries.subst g B = _
    rw [hB, PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_add ha, PowerSeries.subst_mul ha,
      PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_X ha, map_one]
  intro h1
  rw [he, add_eq_left] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact hg0 h
  · have h' := congrArg MvPowerSeries.constantCoeff h
    rw [map_add, map_mul, hg, zero_mul, add_zero, MvPowerSeries.constantCoeff_C, map_zero] at h'
    exact (hw.map φ).ne_zero h'

theorem dist_chr_ne_one {τ : Type} (u : ℤ_[p]) (hu : u ≠ 0) (g : MvPowerSeries τ (ResidueField O))
    (hg : MvPowerSeries.constantCoeff g = 0) (hg0 : g ≠ 0) : chr O u g ≠ 1 := by
  have := dist_charP_residue (p := p) (O := O)
  have : CharP (MvPowerSeries τ (ResidueField O)) p :=
    charP_of_injective_ringHom (f := MvPowerSeries.C) (fun a b h => by simpa using congrArg MvPowerSeries.constantCoeff h) p
  have hu' : u = (p ^ u.valuation : ℕ) • (PadicInt.unitCoeff hu : ℤ_[p]) := by
    rw [nsmul_eq_mul, mul_comm]
    push_cast
    exact PadicInt.unitCoeff_spec hu
  rw [hu', dist_chr_nsmul _ _ _ hg]
  intro h
  have h2 : (chr O (PadicInt.unitCoeff hu : ℤ_[p]) g - 1) ^ (p ^ u.valuation) = 0 := by
    rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact dist_chr_unit_ne_one _ (Units.isUnit _) g hg hg0 (sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h2))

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

variable (O) in
def distKill {n : ℕ} (z : Fin (n + 1)) : Fin (n + 1) → R0 O n := fun i => if i = z then 0 else MvPowerSeries.X i

theorem dist_hasSubst_kill {n : ℕ} (z : Fin (n + 1)) : MvPowerSeries.HasSubst (distKill O z) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by unfold distKill; split_ifs <;> simp

theorem dist_kill_X {n : ℕ} (z i : Fin (n + 1)) :
    MvPowerSeries.subst (distKill O z) (MvPowerSeries.X i : R0 O n) = distKill O z i :=
  MvPowerSeries.subst_X (dist_hasSubst_kill z) i

theorem constantCoeff_fv_vertex (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv
  split_ifs <;> simp

theorem dist_subst_chr {τ τ' : Type} [Finite τ] (σ : τ → MvPowerSeries τ' (ResidueField O)) (hσ : MvPowerSeries.HasSubst σ)
    (u : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst σ (chr O u f) = chr O u (MvPowerSeries.subst σ f) := by
  unfold chr PowerSeries.subst
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hf) hσ]

theorem subst_distKill_fv_self (a n M : ℕ) (z : Fin (n + 1)) :
    MvPowerSeries.subst (distKill O z) (fv (O := O) D a n M z) = 0 := by
  unfold fv
  split_ifs
  · rw [MvPowerSeries.subst_mul (dist_hasSubst_kill z), dist_kill_X]
    simp [distKill]
  · rw [dist_kill_X]
    simp [distKill]

theorem dist_X_ne {n : ℕ} {y y' : Fin (n + 1)} (h : y ≠ y') : (MvPowerSeries.X y : R0 O n) ≠ MvPowerSeries.X y' := by
  intro e
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) e
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl, if_neg] at h1
  · exact one_ne_zero h1
  · intro h'
    exact h (Finsupp.single_left_injective one_ne_zero h')

theorem dist_X_ne_zero {n : ℕ} (y : Fin (n + 1)) : (MvPowerSeries.X y : R0 O n) ≠ 0 := by
  intro e
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) e
  rw [MvPowerSeries.coeff_X, if_pos rfl, map_zero] at h1
  exact one_ne_zero h1

theorem dist_mix_ne_zero (a n : ℕ) : mix (O := O) D a n ≠ 0 := by
  unfold mix
  rw [Finset.prod_ne_zero_iff]
  intro y _
  split_ifs
  · refine mul_ne_zero (dist_X_ne_zero y) ?_
    rw [Finset.prod_ne_zero_iff]
    intro y' _
    split_ifs with h
    · exact sub_ne_zero.2 (dist_X_ne (ne_of_lt h.2))
    · exact one_ne_zero
  · exact one_ne_zero

theorem dist_kill_mix (a n : ℕ) (z : Fin (n + 1)) (hz : a + z.1 < 3 * D.N) :
    MvPowerSeries.subst (distKill O z) (mix (O := O) D a n) = mix (O := O) D a n := by
  have ha := dist_hasSubst_kill (O := O) z
  have hX : ∀ i, i ≠ z → MvPowerSeries.substAlgHom ha (MvPowerSeries.X i : R0 O n) = MvPowerSeries.X i := fun i hi => by
    rw [MvPowerSeries.coe_substAlgHom, dist_kill_X]
    simp [distKill, hi]
  rw [← MvPowerSeries.coe_substAlgHom ha]
  unfold mix
  rw [map_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  split_ifs with hy
  · have hyz : y ≠ z := by
      rintro rfl
      omega
    rw [map_mul, map_prod, hX y hyz]
    congr 1
    refine Finset.prod_congr rfl fun y' _ => ?_
    split_ifs with hy'
    · have hyz' : y' ≠ z := by
        rintro rfl
        omega
      rw [map_sub, hX y hyz, hX y' hyz']
    · exact map_one _
  · exact map_one _

theorem subst_distKill_fv_of_ne (a n M : ℕ) (z w : Fin (n + 1)) (hzw : z ≠ w)
    (hc : ¬ (3 * D.N ≤ a + n ∧ a + w.1 < 3 * D.N) ∨ a + z.1 < 3 * D.N) :
    MvPowerSeries.subst (distKill O z) (fv (O := O) D a n M w) ≠ 0 := by
  have ha := dist_hasSubst_kill (O := O) z
  unfold fv
  split_ifs with hw
  · have hz : a + z.1 < 3 * D.N := hc.resolve_left (not_not.2 hw)
    rw [MvPowerSeries.subst_mul ha, MvPowerSeries.subst_pow ha, dist_kill_mix a n z hz, dist_kill_X]
    simp only [distKill, if_neg (Ne.symm hzw)]
    exact mul_ne_zero (dist_X_ne_zero w) (pow_ne_zero _ (dist_mix_ne_zero a n))
  · rw [dist_kill_X]
    simp only [distKill, if_neg (Ne.symm hzw)]
    exact dist_X_ne_zero w

theorem dist_chr_sep (a n M : ℕ) (z w : Fin (n + 1)) (hzw : z ≠ w)
    (hc : ¬ (3 * D.N ≤ a + n ∧ a + w.1 < 3 * D.N) ∨ a + z.1 < 3 * D.N) (uz uw : ℤ_[p]) (huw : uw ≠ 0) :
    chr O uz (fv (O := O) D a n M z) ≠ chr O uw (fv (O := O) D a n M w) := by
  have ha := dist_hasSubst_kill (O := O) z
  intro e
  have e' := congrArg (MvPowerSeries.subst (distKill O z)) e
  rw [dist_subst_chr _ ha _ _ (constantCoeff_fv_vertex a n M z), dist_subst_chr _ ha _ _ (constantCoeff_fv_vertex a n M w),
    subst_distKill_fv_self, dist_chr_zero] at e'
  refine dist_chr_ne_one uw huw _ ?_ (subst_distKill_fv_of_ne a n M z w hzw hc) e'.symm
  exact MvPowerSeries.constantCoeff_subst_eq_zero ha (fun i => by unfold distKill; split_ifs <;> simp)
    (constantCoeff_fv_vertex a n M w)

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

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem chr_frob_injective (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n M : ℕ) (v : TamePrime D.K)
    (hv : v.1 ∈ s.S.primes) :
    Function.Injective fun x : Fin (n + 1) => chr O (kindOf s (a + x.1) (frob v.1)) (fv (O := O) D a n M x) := by
  have hA : v.1.place ∈ A.set := by
    rcases l.mem _ (s.S.mem_primes.1 hv) with hw | hw
    · exact (v.2 hw).elim
    · exact hw
  obtain ⟨hγ, hγ', -⟩ := h v.1 hA
  have hu : ∀ m : ℕ, kindOf s m (frob v.1) ≠ 0 := fun m => by
    unfold kindOf
    split_ifs
    · exact hγ'
    · exact hγ
  intro x y e
  by_contra hxy
  by_cases hc : ¬ (3 * D.N ≤ a + n ∧ a + y.1 < 3 * D.N) ∨ a + x.1 < 3 * D.N
  · exact dist_chr_sep a n M x y hxy hc _ _ (hu _) e
  · rw [not_or, not_not, not_lt] at hc
    exact dist_chr_sep a n M y x (Ne.symm hxy) (Or.inl fun h' => by omega) _ _ (hu _) e.symm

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

theorem root_sub (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n c k : ℕ) (hck : c + k ≤ n) :
    ∃ φ : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n, Function.Injective φ ∧ (rootPt O s l h a n).along (sh c) = (rootPt O s l h (a + c) k).map φ := by
  obtain ⟨Q, hQ1, hQ2⟩ := exists_Q (O := O) (D := D) (a := a) (M := RootBound₂ O s h a n) (M' := RootBound₂ O s h (a + c) k) hck (Mr_summand_le s h hck)
  have hσ := hasSubst_sig (O := O) (D := D) a n c k Q
  set σ := sig O D a n c k Q with hσdef
  let ψ : R0 O k →+* R0 O n := (MvPowerSeries.substAlgHom (R := ResidueField O) hσ).toRingHom
  have hψ : ∀ r, ψ r = MvPowerSeries.subst σ r := fun r => MvPowerSeries.substAlgHom_apply hσ r
  have hψinj : Function.Injective ψ := by
    intro f g hfg
    rw [hψ, hψ] at hfg
    exact sig_injective hck Q hQ1 hQ2 hfg
  have hψC : ∀ r : ResidueField O, ψ (MvPowerSeries.C r) = MvPowerSeries.C r := fun r =>
    (MvPowerSeries.substAlgHom (R := ResidueField O) hσ).commutes r
  let e : Fin (k + 1) ↪ Fin (n + 1) := ⟨sh c, sh_injective hck⟩
  obtain ⟨φ, hφinj, hφC, hφX⟩ := exists_phi e ψ hψinj hψC
  refine ⟨φ, hφinj, ?_⟩
  have hfv : ∀ x, MvPowerSeries.subst σ (fv (O := O) D (a + c) k (RootBound₂ O s h (a + c) k) x) = fv (O := O) D a n (RootBound₂ O s h a n) (sh c x) :=
    subst_parameterSeries hck Q hQ1 hQ2
  have hidx : ∀ x : Fin (k + 1), a + (sh (n := n) c x).1 = a + c + x.1 := by
    intro x; rw [sh_val hck]; ring
  have hchr : ∀ x u, ψ (chr O u (fv (O := O) D (a + c) k (RootBound₂ O s h (a + c) k) x)) = chr O u (fv (O := O) D a n (RootBound₂ O s h a n) (sh c x)) := by
    intro x u
    rw [hψ, subst_chr σ hσ _ _ (fv_constantCoeff_eq _ _ _ _), hfv]
  have hs2 : ∀ x y F, ψ (sub2 (fv (O := O) D (a + c) k (RootBound₂ O s h (a + c) k) x) (fv (O := O) D (a + c) k (RootBound₂ O s h (a + c) k) y) F) =
      sub2 (fv (O := O) D a n (RootBound₂ O s h a n) (sh c x)) (fv (O := O) D a n (RootBound₂ O s h a n) (sh c y)) F := by
    intro x y F
    rw [hψ, subst_sub2 σ hσ _ _ (fv_constantCoeff_eq _ _ _ _) (fv_constantCoeff_eq _ _ _ _), hfv, hfv]
  have hχ : ∀ x g, φ (rootChi O s (a + c) k (RootBound₂ O s h (a + c) k) x g) = rootChi O s a n (RootBound₂ O s h a n) (sh c x) g := by
    intro x g
    unfold rootChi
    rw [hφC, hchr, hidx]
  have hE : ∀ x y g, φ (rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose (a + c) k (RootBound₂ O s h (a + c) k) x y g) =
      rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose a n (RootBound₂ O s h a n) (sh c x) (sh c y) g := by
    intro x y g
    unfold rootEntry
    simp only [map_sub, map_mul, hφX, hφC, hs2, hχ, hidx]
    rfl
  have hz : ∀ w x y, φ (rootTrivialisingElement O s (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose
      (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose_spec.choose (a + c) k (RootBound₂ O s h (a + c) k) w x y) =
      rootTrivialisingElement O s (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose
      (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose_spec.choose a n (RootBound₂ O s h a n) w (sh c x) (sh c y) := by
    intro w x y
    unfold rootTrivialisingElement
    simp only [map_sub, map_mul, hφX, hφC, hs2, hidx]
    rfl
  have hdiag : ∀ (v : TamePrime D.K) (χ : Fin (n + 1) → 𝔾 p → RootPowerSeriesRing O n) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → RootPowerSeriesRing O n) (x : Fin (n + 1)),
      mkR D χ E (frob v.1) x x = χ x (frob v.1) := by
    intro v χ E x
    unfold mkR
    rw [if_pos (D.K_le_F (frob v.1).2), if_pos (D.K.le (frob v.1).2)]
    simp [rE]
  have hη : ∀ (v : TamePrime D.K) (i : Fin (k + 1)), φ (MvPowerSeries.C (rootCharts O s h (a + c) k v i)) =
      (ArtinAllFields.EF.RankInduction₂.poly (fun i => (MvPowerSeries.C (rootCharts O s h a n v i) : RootPowerSeriesRing O n)) %ₘ ∏ b : Fin (k + 1), (Polynomial.X - Polynomial.C
        (mkR D (rootChi O s a n (RootBound₂ O s h a n)) (rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose a n (RootBound₂ O s h a n)) (frob v.1)
          (sh c b) (sh c b) - 1))).coeff i := by
    intro v i
    have spec : (∀ i, MvPowerSeries.constantCoeff (rootCharts O s h a n v i) = 0) ∧ (v.1 ∉ s.S.primes → rootCharts O s h a n v = 0) ∧
        ∀ x, chr O (kindOf s (a + x.1) (tau v.1)) (fv (O := O) D a n (RootBound₂ O s h a n) x) =
          1 + ∑ i, rootCharts O s h a n v i * (chr O (kindOf s (a + x.1) (frob v.1)) (fv (O := O) D a n (RootBound₂ O s h a n) x) - 1) ^ i.1 :=
      ((exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n) v).choose_spec
    have spec' : (∀ i, MvPowerSeries.constantCoeff (rootCharts O s h (a + c) k v i) = 0) ∧ (v.1 ∉ s.S.primes → rootCharts O s h (a + c) k v = 0) ∧
        ∀ x, chr O (kindOf s (a + c + x.1) (tau v.1)) (fv (O := O) D (a + c) k (RootBound₂ O s h (a + c) k) x) =
          1 + ∑ i, rootCharts O s h (a + c) k v i * (chr O (kindOf s (a + c + x.1) (frob v.1)) (fv (O := O) D (a + c) k (RootBound₂ O s h (a + c) k) x) - 1) ^ i.1 :=
      ((exists_M (O := O) s h (a + c) k).choose_spec (RootBound₂ O s h (a + c) k) (M0_le_rootBound s h (a + c) k) v).choose_spec
    rw [hφC]
    by_cases hv : v.1 ∈ s.S.primes
    · refine chart_along (sh c) (fun x => mkR D (rootChi O s a n (RootBound₂ O s h a n))
        (rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose a n (RootBound₂ O s h a n)) (frob v.1) x x - 1) ?_ _
        (fun i => MvPowerSeries.C (ψ (rootCharts O s h (a + c) k v i))) ?_ i
      · intro x y hxy
        simp only [Function.comp_apply, hdiag, sub_left_inj] at hxy
        unfold rootChi at hxy
        exact sh_injective hck (chr_frob_injective s l h a n (RootBound₂ O s h a n) v hv (MvPowerSeries.C_injective hxy))
      · intro b
        have hρb : mkR D (rootChi O s a n (RootBound₂ O s h a n)) (rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose a n (RootBound₂ O s h a n))
            (frob v.1) (sh c b) (sh c b) - 1 = MvPowerSeries.C (chr O (kindOf s (a + c + b.1) (frob v.1))
              (fv (O := O) D a n (RootBound₂ O s h a n) (sh c b)) - 1) := by
          rw [hdiag]
          unfold rootChi
          rw [hidx, map_sub, map_one]
        show (ArtinAllFields.EF.RankInduction₂.poly _).eval _ = (ArtinAllFields.EF.RankInduction₂.poly _).eval _
        rw [hρb, eval_poly_C, eval_poly_C]
        congr 1
        have e1 := spec.2.2 (sh c b)
        rw [hidx] at e1
        have e3 := congrArg ψ (spec'.2.2 b)
        simp only [map_add, map_one, map_sum, map_mul, map_pow, map_sub, hchr] at e3
        linear_combination e3 - e1
    · have h0 : rootCharts O s h a n v = 0 := spec.2.1 hv
      have h0' : rootCharts O s h (a + c) k v = 0 := spec'.2.1 hv
      simp [h0, h0', ArtinAllFields.EF.RankInduction₂.poly]
  unfold rootPt
  exact mkPt_along φ.toRingHom (sh c) (fun x y hxy => (sh_lt_iff hck x y).2 hxy) _ _ _ _ _ _ _ _ hχ hE hz hη

end ArtinAllFieldsProofs.GrowthAtP
end
end
