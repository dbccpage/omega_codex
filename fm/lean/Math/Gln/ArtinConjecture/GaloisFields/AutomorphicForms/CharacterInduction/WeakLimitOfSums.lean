import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.FiniteNormData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AutomorphicInductionCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate
variable {F : Type} [Field F] [NumberField F]

theorem datS_eq_sum_datF {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) : isobaricSumDatum S = ∑ i, cuspFormDatum (S.f i) := by
  funext v m
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU i]; simp

theorem form_g (hI : IsSemidefiniteInnerProduct) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : G (cuspFormDatum f) :=
  g_pair hI (hO F f f hf hf).2 (hL F f hf)

theorem ip_datF_datF_eq_ite_near (hI : IsSemidefiniteInnerProduct) (hO : Orth) (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) :
    ip (cuspFormDatum f) (cuspFormDatum g) = if Near f g then 1 else 0 := ip_eq_of_pair hI (hO F f g hf hg).2

theorem ip_datF_eq_of_near (hI : IsSemidefiniteInnerProduct) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {a : Dat F} (ha : G a) (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (h : Near f g) : ip a (cuspFormDatum g) = ip a (cuspFormDatum f) :=
  ip_congr_ae_right hI (form_g hI hO hL f hf) (hL F g hg) h ha

def cnt {r : ℕ} (f : Fin r → RamanujanSelberg.Form F) (π : RamanujanSelberg.Form F) : ℕ := ∑ i, if Near (f i) π then 1 else 0

theorem sum_g (hI : IsSemidefiniteInnerProduct) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {a : Dat F} (ha : G a) {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) : G (isobaricSumDatum S) := by
  rw [datS_eq_sum_datF hS.1]
  exact g_sum hI _ _ ha fun i _ => form_g hI hO hL _ (hS.2 i)

theorem ip_datS_datF_eq_cnt (hI : IsSemidefiniteInnerProduct) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) (π : RamanujanSelberg.Form F) (hπ : Sph π.φ) :
    ip (isobaricSumDatum S) (cuspFormDatum π) = (cnt S.f π : ℂ) := by
  rw [datS_eq_sum_datF hS.1, ip_sum_left₂ hI _ _ (form_g hI hO hL π hπ) fun i _ => form_g hI hO hL _ (hS.2 i), cnt, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_datF_datF_eq_ite_near hI hO _ π (hS.2 i) hπ]
  split_ifs <;> simp

theorem bessel (hI : IsSemidefiniteInnerProduct) {ι : Type} (s : Finset ι) (r : ι → Dat F) (M : ℝ) (hM : 0 < M) (hr : ∀ i ∈ s, G (r i))
    (hd : ∀ i ∈ s, ∃ n : ℕ, ip (r i) (r i) = n ∧ (n : ℝ) ≤ M) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (r i) (r j) = 0)
    {y : Dat F} (hy : G y) : ∑ i ∈ s, ‖ip (r i) y‖ ^ 2 ≤ M * (ip y y).re := by
  set z : ι → ℂ := fun i => ((1 / M : ℝ) : ℂ) * star (ip (r i) y) with hz
  set w : Dat F := ∑ i ∈ s, z i • r i with hw
  have hg : ∀ i ∈ s, G (z i • r i) := fun i hi => g_smul hI _ (hr i hi)
  have hwg : G w := g_sum hI _ _ hy hg
  have e1 : ip w y = ((1 / M * ∑ i ∈ s, ‖ip (r i) y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, ip_sum_left₂ hI _ _ hy hg, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ip_smul_left₂ hI _ (hr i hi) hy, hz]
    push_cast
    rw [mul_assoc, Complex.star_def, Complex.conj_mul']
  have e2 : ∀ i ∈ s, ip (r i) w = star (z i) * ip (r i) (r i) := by
    intro i hi
    rw [hw, ip_sum_right₂ hI _ _ (hr i hi) hg, Finset.sum_eq_single i]
    · rw [ip_conj_symm hI (g_smul hI _ (hr i hi)) (hr i hi), ip_smul_left₂ hI _ (hr i hi) (hr i hi), star_mul',
        ← ip_conj_symm hI (hr i hi) (hr i hi)]
    · intro j hj hne
      rw [ip_conj_symm hI (hg j hj) (hr i hi), ip_smul_left₂ hI _ (hr j hj) (hr i hi), ho j hj i hi hne, mul_zero, star_zero]
    · exact fun h => (h hi).elim
  have e3 : (ip w w).re ≤ 1 / M * ∑ i ∈ s, ‖ip (r i) y‖ ^ 2 := by
    rw [show ip w w = ∑ i ∈ s, ip (z i • r i) w from by rw [← ip_sum_left₂ hI _ _ hwg hg], Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨n, hn, hnM⟩ := hd i hi
    rw [ip_smul_left₂ hI _ (hr i hi) hwg, e2 i hi, hn, ← mul_assoc, Complex.star_def, Complex.mul_conj']
    have e : ((‖z i‖ : ℂ) ^ 2 * (n : ℂ)).re = ‖z i‖ ^ 2 * n := by norm_cast
    rw [e, hz, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    calc (1 / M) ^ 2 * ‖ip (r i) y‖ ^ 2 * n ≤ (1 / M) ^ 2 * ‖ip (r i) y‖ ^ 2 * M :=
          mul_le_mul_of_nonneg_left hnM (by positivity)
      _ = 1 / M * ‖ip (r i) y‖ ^ 2 := by field_simp
  have h := innerProduct_self_re_nonneg hI (g_sub hI hy hwg)
  rw [ip_sub_left₂ hI hy hwg (g_sub hI hy hwg), ip_sub_right₂ hI hy hy hwg, ip_sub_right₂ hI hwg hy hwg, ip_conj_symm hI hwg hy, e1,
    Complex.star_def, Complex.conj_ofReal] at h
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  have h' : 1 / M * ∑ i ∈ s, ‖ip (r i) y‖ ^ 2 ≤ (ip y y).re := by linarith
  rw [one_div_mul_eq_div, div_le_iff₀ hM] at h'
  linarith

theorem weak_small (hI : IsSemidefiniteInnerProduct) (r : ℕ → Dat F) (i₀ : ℕ) (M : ℝ) (hM : 0 < M) (hr : ∀ i ≥ i₀, G (r i))
    (hp : ∀ i ≥ i₀, ∀ j ≥ i₀, ∃ n : ℕ, ip (r i) (r j) = n ∧ (n : ℝ) ≤ M ∧ (i ≠ j → n = 0))
    {y : Dat F} (hy : G y) {ε : ℝ} (hε : 0 < ε) : ∃ i ≥ i₀, ‖ip (r i) y‖ < ε := by
  by_contra hc
  push Not at hc
  obtain ⟨N, hN⟩ := exists_nat_gt (M * (ip y y).re / ε ^ 2)
  have hs : ∀ i ∈ Finset.Ico i₀ (i₀ + N), i ≥ i₀ := fun i hi => (Finset.mem_Ico.1 hi).1
  have h := bessel hI (Finset.Ico i₀ (i₀ + N)) r M hM (fun i hi => hr i (hs i hi))
    (fun i hi => by obtain ⟨n, h1, h2, -⟩ := hp i (hs i hi) i (hs i hi); exact ⟨n, h1, h2⟩)
    (fun i hi j hj hne => by obtain ⟨n, h1, -, h3⟩ := hp i (hs i hi) j (hs j hj); rw [h1, h3 hne]; simp) hy
  have h2 := (Finset.card_nsmul_le_sum (Finset.Ico i₀ (i₀ + N)) (fun i => ‖ip (r i) y‖ ^ 2) (ε ^ 2)
    fun i hi => pow_le_pow_left₀ hε.le (hc i (hs i hi)) 2).trans h
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at h2
  rw [div_lt_iff₀ (by positivity)] at hN
  linarith

theorem near_refl (f : RamanujanSelberg.Form F) : Near f f := ae_refl _

theorem near_iff {f g : RamanujanSelberg.Form F} (h : Near f g) (π : RamanujanSelberg.Form F) : Near π f ↔ Near π g :=
  ⟨fun h' => ae_trans h' h, fun h' => ae_trans h' (ae_symm h)⟩

theorem limit_sum (hI : IsSemidefiniteInnerProduct) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {a : Dat F} (ha : G a)
    (hz : ∀ π : RamanujanSelberg.Form F, Sph π.φ → ∃ n : ℤ, ip a (cuspFormDatum π) = n)
    (hw : ∀ y : Dat F, G y → ∀ ε : ℝ, 0 < ε → ∃ S, IsSum S ∧ ‖ip (isobaricSumDatum S) y - ip a y‖ < ε) :
    ∃ S, IsSum S ∧ ip (a - isobaricSumDatum S) (a - isobaricSumDatum S) = 0 := by
  have hn : ∀ π : RamanujanSelberg.Form F, Sph π.φ → ∃ n : ℕ, ip a (cuspFormDatum π) = n := by
    intro π hπ
    obtain ⟨n, hn⟩ := hz π hπ
    obtain ⟨S, hS, hlt⟩ := hw _ (form_g hI hO hL π hπ) 1 one_pos
    rw [ip_datS_datF_eq_cnt hI hO hL hS π hπ, hn, ← Int.cast_natCast, ← Int.cast_sub, Complex.norm_intCast] at hlt
    have h1 : |(cnt S.f π : ℤ) - n| < 1 := by exact_mod_cast hlt
    exact ⟨cnt S.f π, by rw [hn, show n = (cnt S.f π : ℤ) by rw [abs_lt] at h1; omega]; push_cast; rfl⟩
  choose c hc using hn
  let P : ℕ → Prop := fun r => ∃ f : Fin r → RamanujanSelberg.Form F, ∃ hf : ∀ i, Sph (f i).φ, ∀ j, cnt f (f j) ≤ c (f j) (hf j)
  let B : ℕ := ⌈(ip a a).re⌉₊
  have hP : ∀ r, P r → r ≤ B := by
    rintro r ⟨f, hf, hb⟩
    let S : RamanujanSelberg.RealIsobaricSum F := ⟨r, f, fun _ => 0⟩
    have hS : IsSum S := ⟨fun _ => rfl, hf⟩
    have hSg := sum_g hI hO hL ha hS
    have h := innerProduct_self_re_nonneg hI (g_sub hI ha hSg)
    have e1 : ip a (isobaricSumDatum S) = ((∑ j, c (f j) (hf j) : ℕ) : ℂ) := by
      rw [datS_eq_sum_datF hS.1, ip_sum_right₂ hI _ _ ha fun i _ => form_g hI hO hL _ (hf i), Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => hc _ (hf j)
    have e2 : ip (isobaricSumDatum S) (isobaricSumDatum S) = ((∑ j, cnt f (f j) : ℕ) : ℂ) := by
      conv_lhs => arg 2; rw [datS_eq_sum_datF hS.1]
      rw [ip_sum_right₂ hI _ _ hSg fun i _ => form_g hI hO hL _ (hf i), Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => ip_datS_datF_eq_cnt hI hO hL hS _ (hf j)
    rw [ip_sub_left₂ hI ha hSg (g_sub hI ha hSg), ip_sub_right₂ hI ha ha hSg, ip_sub_right₂ hI hSg ha hSg, ip_conj_symm hI ha hSg, e1, e2,
      star_natCast] at h
    simp only [Complex.sub_re, Complex.natCast_re] at h
    have l1 : ((∑ j, cnt f (f j) : ℕ) : ℝ) ≤ ((∑ j, c (f j) (hf j) : ℕ) : ℝ) :=
      Nat.cast_le.2 (Finset.sum_le_sum fun j _ => hb j)
    have l2 : (r : ℝ) ≤ ((∑ j, cnt f (f j) : ℕ) : ℝ) := by
      refine Nat.cast_le.2 ?_
      calc r = ∑ _j : Fin r, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
      refine le_trans (by rw [if_pos (near_refl (f j))]) (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j))
    exact_mod_cast ((by linarith : (r : ℝ) ≤ (ip a a).re).trans (Nat.le_ceil _))
  have h0 : P 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  set r := Nat.findGreatest P B
  obtain ⟨f, hf, hb⟩ : P r := Nat.findGreatest_spec (Nat.zero_le B) h0
  let S : RamanujanSelberg.RealIsobaricSum F := ⟨r, f, fun _ => 0⟩
  have hS : IsSum S := ⟨fun _ => rfl, hf⟩
  have hSg := sum_g hI hO hL ha hS
  have near_c : ∀ (π σ : RamanujanSelberg.Form F) (h1 : Sph π.φ) (h2 : Sph σ.φ), Near π σ → c π h1 = c σ h2 := fun π σ h1 h2 h => by
    have := ip_datF_eq_of_near hI hO hL ha π σ h1 h2 h
    rw [hc π h1, hc σ h2] at this
    exact_mod_cast this.symm
  have cnt_eq : ∀ {π σ : RamanujanSelberg.Form F}, Near π σ → cnt f π = cnt f σ := fun h =>
    Finset.sum_congr rfl fun i _ => by rw [if_congr (near_iff h (f i)) rfl rfl]
  have key : ∀ (π : RamanujanSelberg.Form F) (h : Sph π.φ), cnt f π = c π h := by
    intro π hπ
    refine le_antisymm ?_ ?_
    · by_cases hj : ∃ j, Near (f j) π
      · obtain ⟨j, hj⟩ := hj
        rw [← cnt_eq hj, ← near_c _ _ (hf j) hπ hj]; exact hb j
      · push Not at hj
        simp [cnt, hj]
    · by_contra hlt
      push Not at hlt
      have hP' : P (r + 1) := by
        refine ⟨Fin.cons π f, fun i => ?_, fun i => ?_⟩
        · refine Fin.cases ?_ (fun j => ?_) i
          · exact hπ
          · exact hf j
        · have hx : ∀ σ, cnt (Fin.cons π f : Fin (r + 1) → RamanujanSelberg.Form F) σ = (if Near π σ then 1 else 0) + cnt f σ :=
            fun σ => by rw [cnt, cnt, Fin.sum_univ_succ]; rfl
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero, hx, if_pos (near_refl π)]; omega
          · simp only [Fin.cons_succ, hx]
            split_ifs with hn
            · rw [← cnt_eq hn, ← near_c π (f j) hπ (hf j) hn]; omega
            · simpa using hb j
      exact absurd (Nat.le_findGreatest (hP _ hP') hP') (Nat.not_succ_le_self r)
  refine ⟨S, hS, ?_⟩
  have hd := g_sub hI ha hSg
  have horth : ∀ π : RamanujanSelberg.Form F, Sph π.φ → ip (a - isobaricSumDatum S) (cuspFormDatum π) = 0 := fun π hπ => by
    rw [ip_sub_left₂ hI ha hSg (form_g hI hO hL π hπ), hc π hπ, ip_datS_datF_eq_cnt hI hO hL hS π hπ]
    simp only [show cnt S.f π = c π hπ from key π hπ, sub_self]
  have hT : ∀ T : RamanujanSelberg.RealIsobaricSum F, IsSum T → ip (isobaricSumDatum T) (a - isobaricSumDatum S) = 0 := fun T hT => by
    rw [ip_conj_symm hI hd (sum_g hI hO hL ha hT), datS_eq_sum_datF hT.1,
      ip_sum_right₂ hI _ _ hd fun i _ => form_g hI hO hL _ (hT.2 i), Finset.sum_eq_zero fun i _ => horth _ (hT.2 i), star_zero]
  rw [ip_sub_left₂ hI ha hSg hd, hT S hS, sub_zero, ← norm_eq_zero]
  by_contra hne
  obtain ⟨T, hTs, hlt⟩ := hw _ hd _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
  rw [hT T hTs, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

end ArtinGaloisProofs.AutomorphicInductionCharacters
