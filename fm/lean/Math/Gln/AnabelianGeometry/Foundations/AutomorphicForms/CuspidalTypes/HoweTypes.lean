import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.FiniteDimensionHowe
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClassesLemmas
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {π : Kˣ}

theorem apply_mul_eq_prod_superdiagonalLevelCharacter_mul {T N} {φ : Fam ka K (k + 1) → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (hN : ∀ V ∉ T, N V = 0) (t : HoweAt om ψ pi T m φ)
    {g u : Fam ka K (k + 1)} (hg : IsAdelicFamily g) (hK : ∀ V, u V ∈ Kx _ V) (hu : ∀ V ∈ T, Cong V m (u V)) : φ (g * u) = (∏ x ∈ T, SuperdiagonalLevelCharacter om ψ (pi x) m x (u x)) * φ g := by
  refine affineSimpleCoord_prod (χ := fun x => SuperdiagonalLevelCharacter om ψ (pi x) m x) (fun g u hg h1 h2 => h.2.2.1 _ u hg fun V => ?_) t hg hK hu
  by_cases e : V ∈ T
  · rw [h2 V e]; exact cong_one _ _
  · rw [hN V e]; exact cong_zero_of_mem_Kx₂ (h1 V)

theorem howeTypes_of_howe : CuspFormsFiniteSupport → Howe → CuspidalTypeRealization := by
  intro fs hw ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK sq A hsq ⟨_, φ, hφ⟩
  have br := localGroups_of_constantExtension constant_extension_holds
  obtain ⟨ln, ex⟩ := hw ka K Om gen K0 om ψ k fr sq pi T A hsq un hK
  obtain ⟨m₀, ex⟩ := ex φ hφ
  obtain ⟨N₀, ⟨-, -, -, ⟨M, hM, hz⟩, -⟩, -⟩ := hφ
  refine ⟨M, m₀, hM, ?_⟩
  rintro m hm D Φ ok rfl rfl ⟨hm1, ⟨g₀, -, p0⟩, p1⟩ ⟨W', lf, tn⟩
  obtain ⟨f, ef, f3, f4⟩ := ex m hm
  obtain ⟨N, f1, ⟨g₁, ad, h0⟩, f2⟩ := id ef
  have := fr.1
  have := fr.2.2.1
  have hB := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  let γ : Fam ka K (k + 1) := Pi.mulSingle D.z g₀
  have ip : ∀ x ∈ D.T, IsTranslatedHoweType om ψ pi m D x (γ x) := fun x e => by
    by_cases q : x = D.z
    · simpa only [γ, q, Pi.mulSingle_eq_same] using p0
    · simpa only [γ, Pi.mulSingle_eq_of_ne q] using p1 x e q
  have γ0 : ∀ x ∉ D.T, γ x = 1 := fun x e => Pi.mulSingle_eq_of_ne (fun q : x = D.z => e (q ▸ ok.1)) _
  have nl := fun x e => (ok.2.2.2.2 x e).1
  have n0 : ∀ {x}, D.N x = 0 ↔ x ∉ D.T := fun {x} => ⟨fun h hx => by have := (nl x hx).1; omega, ok.2.2.2.1 x⟩
  have kb : ∀ x {h : GL (Fin (k + 1)) K}, h ∈ Kb (one ka K) x (D.N x) ↔ Cong x (D.N x) h := fun x _ => mem_Kb_one_iff_cong br fr (un x) (tn.1 x)
  have γJ := fun x e => onePlusExtendedSubalgebra_mono (nl_and_subset_of_mem_support ok e).2.2 (ip x e).2.2.2.1
  have γK : ∀ x, γ x ∈ Kx _ x := fun x => if e : x ∈ D.T then mem_Kx_of_mem_JJ_one fr (un x) (nl_and_subset_of_mem_support ok e).1 (γJ x e) else γ0 x e ▸ one_mem _
  let Hx : P ka K → Subgroup (GL (Fin (k + 1)) K) := fun x => if x ∈ D.T then OnePlusExtendedSubalgebra (one ka K) (D.i x) else Kx _ x
  let H : Subgroup (Fam ka K (k + 1)) := Subgroup.pi Set.univ Hx
  let J : Subgroup (Fam ka K (k + 1)) := Subgroup.closure {h | IsInPrincipalCongruenceLevel D.N h}
  have hH : ∀ u, u ∈ H ↔ (∀ V ∉ D.T, u V ∈ Kx _ V) ∧ ∀ V ∈ D.T, u V ∈ OnePlusExtendedSubalgebra (one ka K) (D.i V) := fun u =>
    ⟨fun h => ⟨fun V e => by simpa [Hx, e] using h V trivial, fun V e => by simpa [Hx, e] using h V trivial⟩, fun h V _ => by
      by_cases e : V ∈ D.T
      exacts [by simpa [Hx, e] using h.2 V e, by simpa [Hx, e] using h.1 V e]⟩
  have hC : ∀ u ∈ H, ∀ V ∈ D.T, Cong V m (u V) := fun u h V e => ((ip V e).2.1 _).1 (((hH u).1 h).2 V e)
  have hK' : ∀ u ∈ H, ∀ V, u V ∈ Kx _ V := fun u h V => if e : V ∈ D.T then (hC u h V e).1 else ((hH u).1 h).1 V e
  have eJ : J = Subgroup.pi Set.univ fun x => Kb (one ka K) x (D.N x) := le_antisymm ((Subgroup.closure_le _).2 fun h hh x _ => (kb x).2 (hh x))
    fun h hh => Subgroup.subset_closure fun x => (kb x).1 (hh x trivial)
  have hJ : ∀ h ∈ J, IsInPrincipalCongruenceLevel D.N h := fun h hh x => (kb x).1 ((eJ ▸ hh) x trivial)
  have le : J ≤ H := fun h hh => (hH h).2 ⟨fun V _ => (hJ h hh V).1, fun V e => mem_onePlusExtendedSubalgebra_one_of_sub_one_mem ((nl V e).2.2 _ (hJ h hh V))⟩
  have ix : J.relIndex H = ∏ x ∈ D.T, (Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.i x)) := by
    rw [eJ]
    refine (relIndex_pi_eq_prod D.T _ Hx fun x e h hh => (kb x).2 ?_).trans (Finset.prod_congr rfl fun x e => by simp [Hx, e])
    rw [n0.2 e]; exact cong_zero_of_mem_Kx₂ (by simpa [Hx, e] using hh)
  obtain ⟨S, cS, hS⟩ := exists_finset_cosets_card_relIndex le (ix ▸ Finset.prod_ne_zero_iff.2 fun x e => relIndex_Kb_onePlusExtendedSubalgebra_ne_zero br fr (un x) (nl x e))
  let χ := fun u : Fam ka K (k + 1) => ∏ x ∈ D.T, SuperdiagonalLevelCharacter om ψ (pi x) m x (u x)
  have x1 : ∀ h ∈ J, χ h = 1 := fun h hh => Finset.prod_eq_one fun x e => superdiagonalLevelCharacter_eq_one_of_cong fr (hK x e) (un x) ((ip x e).1 ▸ hJ h hh x)
  have xm : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b := fun a ha b hb =>
    (Finset.prod_congr rfl fun x e => superdiagonalLevelCharacter_mul fr (hK x e) (un x) (hC a ha x e) (hC b hb x e)).trans Finset.prod_mul_distrib
  have hΦ : ∀ u : Fam ka K (k + 1), IsAdelicFamily (γ * u) → Φ (γ * u) = if u ∈ H then (χ u)⁻¹ / S.card else 0 := fun u hu => by
    have kb' : ∀ x ∉ D.T, (γ * u) x ∈ Kb (one ka K) x 0 ↔ u x ∈ Kx _ x := fun x e => by
      rw [Pi.mul_apply, γ0 x e, one_mul, ← n0.2 e, kb, n0.2 e]; exact ⟨fun h => h.1, cong_zero_of_mem_Kx₂⟩
    rw [tn.2.2.2 (γ * u) (γ * u) hu fun x V e => by rw [ov_one_iff.1 e, inv_mul_cancel]; exact cong_one _ _]
    refine (if_congr (forall₂_congr kb') (Finset.prod_congr rfl fun x e => local_function_superdiagonalLevelCharacter br (localWeightCharacters_of_premises constant_extension_holds br) fr (un x) ok e (lf x e) (ip x e) (u x)) rfl).trans ?_
    rw [Finset.prod_ite_zero, ← ite_and]
    refine if_congr (hH u).symm ?_ rfl
    rw [Finset.prod_div_distrib, cS, ix, Nat.cast_prod, Finset.prod_inv_distrib]
  let Y := Submodule.span Om {φ | IsCuspidalEigenform D sq A φ}
  have : Module.Finite Om Y := finite_span_isCuspidalEigenform_howe fs br fr ok
  have va : ∀ f ∈ Y, ∀ g, ¬ IsAdelicFamily g → f g = 0 := fun f hf g hg => (eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf).elim (fun e => congrFun e g) fun h => h.2.1 g hg
  have jj : ∀ f ∈ Y, ∀ h, IsInPrincipalCongruenceLevel D.N h → ∀ g, f (g * h) = f g := fun f hf h hh g => by
    by_cases hg : IsAdelicFamily g
    · exact (eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf).elim (fun e => by simp [e]) fun G => G.1.2.2.1 g h hg hh
    · rw [va f hf g hg, va f hf _ fun e => hg ((ad_iff (isAdelicFamily_of_KN hh)).1 e)]
  have tr : ∀ f ∈ Y, ∀ h : Fam ka K (k + 1), (∀ V, h V ∈ Kx _ V) → (fun g => f (g * h)) ∈ Y := fun f hf h hh => by
    let d : Fam ka K (k + 1) := fun V => if V ∈ D.T then h V else 1
    have d1 : ∀ V, d V ∈ Kx _ V := fun V => by simp only [d]; split_ifs; exacts [hh V, one_mem _]
    have ad := ad_of_forall_mem_Kx d1
    have : (fun g => f (g * h)) = fun g => f (g * d) := funext fun g => by
      rw [← jj f hf (d⁻¹ * h) (fun V => ?_) (g * d), mul_assoc, mul_inv_cancel_left]
      by_cases e : V ∈ D.T
      · simpa [d, e] using cong_one V (D.N V)
      · simpa [d, e, n0.2 e] using cong_zero_of_mem_Kx₂ (hh V)
    rw [this]
    rcases eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf with rfl | G
    · exact Y.zero_mem
    exact Submodule.subset_span ⟨cuspForm_translate_of_conj_level G.1 ad tn.1 fun u hu V => by simpa using cong_conj_of_mem_Kx (inv_mem (d1 V)) (hu V), fun g hg => G.2.1 _ fun e => hg ((ad_iff ad).1 e),
      fun g => by simpa only [mul_assoc] using G.2.2.1 _, fun V hV => heckeEigenAt_translate_of_apply_eq_one (G.2.2.2 V hV) ad (if_neg (n0.1 hV))⟩
  have f5 : ∀ g, IsAdelicFamily g → f (CentralElementAtPlace D.z D.t D.M * g) = f g := by
    clear f1 h0 f2 f3 ef
    intro g hg
    induction f4 using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨d, hd, rfl⟩ := hf
      beta_reduce
      rw [← hz _ (CentralElementAtPlace D.z D.t 1) (ad_mul hg (ad_off _ hd)) (isAdelicFamily_centralElementAtPlace _ _ _) (Subgroup.mem_center_iff.2 fun y => (centralElementAtPlace_mul_comm _ _ _ y).symm)]
      simp [CentralElementAtPlace, mul_assoc, Pi.mulSingle_pow]
    | zero => simp
    | add a b _ _ h h' => simp [h, h']
    | smul c a _ h => simp [h]
  have f6 : ∀ h ∈ H, ∀ g, IsAdelicFamily g → f (g * h) = χ h * f g := fun h hh g hg =>
    apply_mul_eq_prod_superdiagonalLevelCharacter_mul (isC0_of_isFiniteOrderCuspForm₂ f1) (fun V hV => (f2 V fun e => hV (mem_valuationSubring_set_iff.1 e)).1) f3 hg (hK' h hh) (hC h hh)
  have f7 : IsCuspFormWithoutCentralCharacter D.N f := ⟨tn.1, f1.2.1, fun g h hg hh => by
    have : h ∈ J := Subgroup.subset_closure hh
    rw [f6 h (le this) g hg, x1 h this, one_mul], f1.2.2.2.2⟩
  have f8 : IsCuspidalEigenform D sq A fun g => if IsAdelicFamily g then f g else 0 := by
    refine ⟨affineSimpleCoord_congr hB f7 fun g hg => if_pos hg, fun g hg => if_neg hg, fun g => ?_, fun V hV => ?_⟩
    · have : IsAdelicFamily (CentralElementAtPlace D.z D.t D.M * g) ↔ IsAdelicFamily g := by rw [centralElementAtPlace_mul_comm]; exact ad_iff (isAdelicFamily_centralElementAtPlace _ _ _)
      simp only [az_one_eq_centralElementAtPlace, this]
      split_ifs with hg
      exacts [f5 g hg, rfl]
    · have := (f2 V fun e => n0.1 hV (mem_valuationSubring_set_iff.1 e)).2
      refine ⟨this.1, fun n s hs g hg => ?_⟩
      simp only [ad_iff (ad_single _ _), hg, if_true]
      exact this.2 n s hs g hg
  obtain ⟨n, hn, -, gn⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (relIndex_Kb_onePlusExtendedSubalgebra_ne_zero br fr (un _) (nl_and_subset_of_mem_support ok ok.1).1) (γJ _ ok.1)
  obtain ⟨Q, q1, q2⟩ := exists_operator_trace_isOfFinOrder le hS (Y := Y) (γ := γ) (fun f hf h hh => tr f hf h (hK' h hh)) (fun f hf h hh => jj f hf h (hJ h hh)) x1 xm
    (fun h hh => ⟨(hH _).2 ⟨fun V _ => mul_mem (mul_mem (inv_mem (γK V)) (hK' h hh V)) (γK V), fun V e => ((ip V e).2.1 _).2 (cong_conj_of_mem_kx (γK V) (hC h hh V e))⟩,
      Finset.prod_congr rfl fun x e => superdiagonalLevelCharacter_conj (ip x e).2.2.1 (inv_mem (ip x e).2.2.2.1) _⟩) (fun f hf => tr f hf γ γK) hn
    (Subgroup.subset_closure fun V => by
      by_cases q : V = D.z
      · subst q; exact (kb _).1 gn.1
      · simpa only [γ, Pi.pow_apply, Pi.mulSingle_eq_of_ne q, one_pow] using cong_one V _)
    (Submodule.subset_span f8) (fun e => h0 (by simpa [ad] using congrFun e g₁))
    (fun h hh g => by
      simp only [ad_iff (ad_of_forall_mem_Kx (hK' h hh))]
      split_ifs with hg
      exacts [f6 h hh g hg, (mul_zero _).symm])
    fun f' hf e => by
      by_cases z : f' = 0
      · exact ⟨0, by simp [z]⟩
      have G := (eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf).resolve_left z
      obtain ⟨g, hg⟩ := Function.ne_iff.1 z
      obtain ⟨c, hc⟩ := ln m (by omega) f f' ef ⟨D.N, isFiniteOrderCuspForm_of_central_invariant fr un G.1 ok.2.1 hM G.2.1 (az_one_eq_centralElementAtPlace (D := D) ▸ G.2.2.1), ⟨g, by_contra fun e => hg (G.2.1 g e), hg⟩,
        fun V hV => have := n0.2 fun e => hV ⟨V, e, rfl⟩; ⟨this, G.2.2.2 V this⟩⟩ f3 fun x hx g _ h hh => by
          refine (e _ ((Subgroup.mulSingle_mem_pi _ _).2 fun _ => by simpa [Hx, hx] using ((ip x hx).2.1 _).2 hh) g).trans ?_
          simp only [χ]
          rw [Finset.prod_eq_single_of_mem x hx fun y hy ne => by rw [Pi.mulSingle_eq_of_ne ne]; exact superdiagonalLevelCharacter_eq_one_of_cong fr (hK y hy) (un y) (cong_one _ _), Pi.mulSingle_eq_same]
          rfl
      refine ⟨c, funext fun g => ?_⟩
      by_cases a : IsAdelicFamily g
      · simp [a, hc g a]
      · simp [a, G.2.1 g a]
  refine (trace_eq_linearMap_trace_of_agree (X := one ka K) (Y := Y) va Q fun f g _ => ?_).symm ▸ q1
  have o : ∀ c, c ∈ S ↔ c.out ∈ H := fun c => by rw [← hS, QuotientGroup.out_eq']
  have e := finsum_coset_out_mul_left (J := J) (fun u => (if γ⁻¹ * u ∈ H then (χ (γ⁻¹ * u))⁻¹ / S.card else 0) * f.1 (g * u)) (fun u h hh => by
    simp only [← mul_assoc, H.mul_mem_cancel_right (le hh), jj _ f.2 h (hJ h hh)]
    split_ifs with a
    exacts [by rw [xm _ a _ (le hh), x1 _ hh, mul_one], rfl]) γ
  refine (q2 f g).trans (Eq.trans ?_ (e.trans (finsum_congr fun c => ?_)))
  · simp only [inv_mul_cancel_left, ← o, mul_assoc]
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun c hc => by_contra fun n => hc (by simp [show c ∉ S from n])]
    exact Finset.sum_congr rfl fun c hc => by rw [if_pos hc]
  · rw [finsum_eq_if]
    by_cases a : IsAdelicFamily c.out
    · rw [if_pos a, ← hΦ _ (by rwa [mul_inv_cancel_left]), mul_inv_cancel_left]; rfl
    · rw [if_neg a, if_neg fun b => a (by simpa using ad_mul (ad_of_forall_mem_Kx γK) (ad_of_forall_mem_Kx (hK' _ b))), zero_mul]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
