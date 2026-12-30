import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.PoincareSeriesEigenvalues
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.NormalizerElement
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerBound
noncomputable section
open Classical Matrix ComplexOrder
namespace PadicSections.G.FunctionFieldLanglands.Cv
open B2 WhittakerUnfolding NormalizerElement
theorem w8_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → W8 := by
  intro kf kl ka K Om _ _ _ _ F k hF ⟨ι⟩ x hx D hc hy ht ho g₀ hg₀
  have E := PoincareSeriesEigenforms.enf kf kl hF
  have E' : GodementJacquetCoefficient.HeckeEigenvalueFrame F.gen (K0 F) F.om F.ψ F.pi := ⟨kf, kl, hF.1, hF.2.1⟩
  have := hF.1.1
  have := hF.1.2.2.1
  have := fin_res kf hF x
  have := Fintype.ofFinite (Fin (k + 1) → Lo.κ x.1)
  have xv := (ne_and_notMem_of_notMem_places hx).1
  have l0 : ∀ V, V ∉ ({F.v, x} : Finset _) → lvl F x V = 0 := fun V hV => by simp at hV; simp [lvl, hV]
  obtain ⟨y0, y1⟩ := (HeckeRootBoundMain.forall_ym_lc_iff_lYm D).1 hy
  have tj : ∀ g, IsAdelicFamily g → ∀ u ∈ J0 hF (k + 1), ∀ ξ, D (g * u) ξ = F.ps F.v (ell (F.pi F.v) (u F.v)) * D g (rm x (u x) *ᵥ ξ) := fun g hg u hu ξ => by
    let u' : Fam ka K (k + 1) := fun V => if V ∈ ({F.v, x} : Finset _) then 1 else u V
    have e : u = u' * Pi.mulSingle F.v (u F.v) * Pi.mulSingle x (u x) := funext fun V => by
      by_cases h1 : V = F.v
      · subst h1; simp [u', xv.symm]
      · by_cases h2 : V = x
        · subst h2; simp [u', xv]
        · simp [u', h1, h2]
    have e1 : ∀ ξ, D (g * u') ξ = D g ξ := fun ξ => (hc ξ).2.2.1 g u' hg fun V => by
      simp only [u']; split_ifs with hV
      exacts [cong_one _ _, l0 V hV ▸ cong_zero (hu.1 V)]
    obtain ⟨h, hh⟩ := hu.1 x
    rw [← e1, ell, ← ht _ _ _ hu.2, ← hh, rm_map_eq_map_residue, ← y1, HeckeRootBoundMain.iK, hh, mul_assoc g, mul_assoc g, ← e]
  let cj : Om →+* Om := ι.symm.toRingHom.comp ((starRingEnd ℂ).comp ι.toRingHom)
  have c1 : ∀ a, ι (cj a) = starRingEnd ℂ (ι a) := fun a => ι.apply_symm_apply _
  have c2 : ∀ a, cj (F.ps F.v a) = F.ps F.v (-a) := fun a => ι.injective (by
    rw [c1, AdditiveCharacterFrame.ps, AdditiveCharacterFrame.ps, Pi.single_neg, map_neg]
    exact (AddChar.map_neg_eq_conj (ι.toMonoidHom.compAddChar F.ψ) _).symm)
  obtain ⟨b, e, n, e1, n1, ab, db, ub, cb, nb, zb⟩ := exists_b (k := k) hF
  have az : ∀ j : ℤ, IsAdelicFamily (b ^ j) := fun j => ab.subset fun V hV c => hV (zpow_mem c j)
  let φ : ResidueVectorForm Om x k := fun g => if IsAdelicFamily g then fun ξ => cj (D (g * (b ^ ((dg g - dg g₀) / e))⁻¹) ξ) else 0
  have p0 : ∀ g, ¬ IsAdelicFamily g → φ g = 0 := fun g hg => if_neg hg
  have p1 : ∀ u ∈ J0 hF (k + 1), ∀ ξ g, φ (g * u) ξ = F.ps F.v (-ell (F.pi F.v) (u F.v)) * φ g (rm x (u x) *ᵥ ξ) := fun u hu ξ g => by
    simp only [φ, ad_mul_iff (ad_K hu.1), GodementJacquetCoefficient.degree_mul_of_mem_Kx g hu.1]
    split_ifs with hg
    · generalize (dg g - dg g₀) / e = j
      have q : ∀ V, V ≠ F.v → (b ^ j * u * (b ^ j)⁻¹) V = u V := fun V hV => by
        rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, (Commute.zpow_left (cb V hV (u V)) j).eq, mul_inv_cancel_right]
      have r := normalizesIwahoriCharacter_zpow nb j (u F.v)
      beta_reduce
      rw [show g * u * (b ^ j)⁻¹ = g * (b ^ j)⁻¹ * (b ^ j * u * (b ^ j)⁻¹) by group, tj _ (ad_mul hg (ad_inv (az j))) (b ^ j * u * (b ^ j)⁻¹) ⟨fun V => ?_, r.1.2 hu.2⟩, q x xv, map_mul, c2, ← r.2]
      · rfl
      · by_cases c : V = F.v
        · subst c; exact mem_Kg_of_iwahori (unV hF _) (r.1.2 hu.2)
        · rw [q V c]; exact hu.1 V
    · simp
  have p2 : ∀ g, φ (g * b) = φ g := fun g => by
    simp only [φ, ad_mul_iff ab]
    split_ifs with hg
    · rw [E'.dg_mul_of_isAdelicFamily hg ab, (E'.isDeg_iff_dg_eq ab).1 db, add_sub_right_comm, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by omega), _root_.zpow_add_one]
      simp [mul_assoc]
    · rfl
  have sv : ∀ h, Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) h → ∀ ξ g, φ (g * Pi.mulSingle F.v h) ξ = F.ps F.v (-ell (F.pi F.v) h) * φ g ξ := fun h hh ξ g => by
    rw [p1 _ ⟨single_K (mem_Kg_of_iwahori (unV hF _) hh), by rwa [Pi.mulSingle_eq_same]⟩, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne xv, residueMatrix_one₂, one_mulVec]
  have gc := (E'.g0 (k + 1)).2.1
  obtain ⟨-, -, -, -, -, -, -, c0, -, -, fs, -, -, -, -, -, -, -, cl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sc, -⟩ := id kf
  have p3 : ∀ ξ, IsCuspFormWithoutCentralCharacter (lvl F x) fun g => φ g ξ := fun ξ => by
    have s1 := ConverseTheoremTwists.simpleSupercuspidalType_of_iwahori_equivariant (f := fun g => φ g ξ) (hF.2.1 _) (fr_inv (frame_v hF (kG1 kf))) fun g u _ hu => sv u hu ξ g
    refine sc ka K Om _ _ _ _ k hF.1 _ F.v _ lvl_nonneg (fun g hg γ => ?_) (fun g h _ hh => ?_) ⟨_, _, s1.1, s1.2.1, s1.2.2.1, fun g hg h hh a => s1.2.2.2 g hg h hh a False.elim⟩
    · simp only [φ, if_pos hg, if_pos (ad_mul (gc γ).1 hg), E'.dg_mul_of_isAdelicFamily (gc γ).1 hg, (E'.isDeg_iff_dg_eq (gc γ).1).1 (gc γ).2, zero_add, mul_assoc]
      exact congrArg _ ((hc ξ).2.1 _ (ad_mul hg (ad_inv (az _))) γ)
    · obtain ⟨a, b, c⟩ := lvl_J0 hF (kG1 kf) hx hh
      simp only [p1 h a, b, c, one_mul, one_mulVec]
  have p4 : ∀ m : ℕ, IsDeg (b ^ m) (m * e : ℕ) ∧ ∀ g, φ (g * b ^ m) = φ g := fun m => by
    induction m with
    | zero => exact ⟨by simpa using deg_K (g := (1 : Fam ka K (k + 1))) fun _ => one_mem _, by simp⟩
    | succ m ih => exact ⟨by rw [pow_succ, add_mul, one_mul, Nat.cast_add]; exact deg_mul ih.1 db, fun g => by rw [pow_succ, ← mul_assoc, p2, ih.2]⟩
  obtain ⟨m, f, _, A, _, -, -, f1, f2⟩ := cl ka K Om _ _ _ _ k hF.1 F.sq (lvl F x) (n * e) (b ^ n) E.sq lvl_nonneg (Nat.mul_pos n1 e1) (zpow_natCast b n ▸ az n) zb (p4 n).1
  choose c hc' using fun ξ => f1 _ (p3 ξ) fun g _ => by rw [← Subgroup.mem_center_iff.1 zb, (p4 n).2]
  obtain ⟨I, s, u, u1, u2⟩ := parts E c0 _ l0 p0 c f A hc' fun i => ⟨(f2 i).1, fun V hV => ((f2 i).2.2.2 V hV).1⟩
  have u3 : ∀ j, ∑ ξ, DegreeClassIntegral (lvl F x) (dg g₀) ((fun g => u j g ξ) * fun g => D g ξ) = 0 := fun j => by
    obtain ⟨⟨A', a⟩, r⟩ := u2 j
    rw [← degreeClassIntegral_sum_mul fs hF hc, ← ho A' 1 (u j) (dg g₀) ⟨(HeckeRootBoundMain.forall_ym_lc_iff_lYm _).2 ⟨fun g => ?_, fun g h ξ => ?_⟩, fun ξ => ⟨(a ξ).1, ConverseTheoremTwists.eq_zero_or_eigenform_of_eigen_cuspidal E (by simp) (ConverseTheoremTwists.ex_off hF (ne_and_notMem_of_notMem_places hx).2) (a ξ), fun g h hh => ?_, fun b' g hb => ?_⟩⟩]
    · simp only [finsum_eq_sum_of_fintype, mul_comm]
    · simpa using r 1 1 0 0 0 (by simp) (fun g => by simp only [φ]; split_ifs <;> simp [y0]) g
    · simpa using r (Pi.mulSingle x (HeckeRootBoundMain.iK x h)) 1 1 ξ (HeckeRootBoundMain.rK x h *ᵥ ξ) (fun V hV => by simp at hV; simp [hV]) (fun g => by
        rw [p1 _ (single_J0 hF xv ⟨h, rfl⟩), Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne xv.symm, rm_map_eq_map_residue, ell_one, neg_zero, ps_zero, mul_one]) g
    · exact (r (Pi.mulSingle F.v h) (F.ps F.v (ell (F.pi F.v) h)) 1 ξ ξ (fun V hV => by simp at hV; simp [hV]) (fun g => by
        rw [sv h hh, mul_right_comm, ps_neg]) g).trans (one_mul _)
    · rw [ub b' hb]
      simpa using r b 1 1 ξ ξ (fun V hV => cb V (by simp at hV; exact hV.1)) (fun g => by rw [p2, mul_comm]) g
  have u4 : ∑ ξ, ι (DegreeClassIntegral (lvl F x) (dg g₀) fun g => D g ξ * cj (D g ξ)) = 0 := by
    rw [← map_sum, ι.map_eq_zero_iff, ← Finset.sum_eq_zero (s := Finset.univ) fun (j : s) _ => u3 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← degreeClassIntegral_sum_mul fs hF fun _ => hc ξ]
    refine (HeckeRootBoundMain.degreeClassIntegral_eq_const_mul 1 fun g hg hd => ?_).trans (one_mul _)
    rw [← Finset.sum_mul, Finset.sum_coe_sort s fun j => u j g ξ, ← Finset.sum_apply, ← Finset.sum_apply, ← u1]
    simp [φ, hg, (E'.isDeg_iff_dg_eq hg).1 hd, mul_comm]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ξ _ => by
    rw [E'.degreeClassIntegral_mul_eq_sum_div_card (hc ξ), map_sum]
    exact Finset.sum_nonneg fun c _ => by
      rw [map_div₀, map_mul, c1, map_natCast, Complex.mul_conj]
      exact_mod_cast div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)] at u4
  exact funext fun ξ => (map_eq_zero cj).1 (E'.pos F.v ι (H := fun g => cj (D g ξ)) (hc ξ) (fun g => by rw [c1, Complex.conj_conj]) hg₀ (ι.map_eq_zero_iff.1 (u4 ξ (Finset.mem_univ _))))
end PadicSections.G.FunctionFieldLanglands.Cv
