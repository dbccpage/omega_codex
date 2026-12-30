import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.FiniteDimension
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem mem_Kb_iff_cong_of_affineGeneric (br : ClosureApproximationDescent) (E : AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ) (x : P ka K) {h : GL (Fin (k + 1)) K} : h ∈ Kb (one ka K) x (D.N x) ↔ Cong x (D.N x) h :=
  ((br ka K (one ka K) ℚ (k + 1) (local_hyp_one_of_isUnif E.fr (E.un x)).ok (by omega) x _ (E.nn x)).1 h).trans ⟨fun H => H x rfl, fun H _ e => ov_one_iff.1 e ▸ H⟩

theorem relIndex_Kb_JJ_ne_zero (br : ClosureApproximationDescent) (E : AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ) {J : NonUnitalMatrixSubalgebra ka K (k + 1)} (hJ : IsNilpotentLevelSubalgebra x (D.N x) J) : (Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) J) ≠ 0 := fun e =>
  (br ka K (one ka K) ℚ (k + 1) (local_hyp_one_of_isUnif E.fr (E.un x)).ok (by omega) x _ (E.nn x)).2.2.2 (Subgroup.relIndex_eq_zero_of_le_right
    (fun _ hh => Subgroup.subset_closure fun _ e => ov_one_iff.1 e ▸ cong_zero_of_mem_Kx₂ (E.kx hJ hh)) e)

theorem local_value_eq_character_div_relIndex [Fintype (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)] (br : ClosureApproximationDescent) (wl : WeightLiftsMatch) (E : AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ) {W'} (hx : x ∈ D.T) (lf : IsNormTraceLift₂ (one ka K) D x (W' x)) (δ : GL (Fin (k + 1)) K) :
    bx (one ka K) D 0 W' x δ = if δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x) then (if x = v then ∑ l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ, gaussSum ω Ψ ^ (k + 1) * ω⁻¹ (∏ i, l i : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) *
      (LocalTypeCharacter om ψ pi m Ψ l v δ)⁻¹ else (LocalTypeCharacter om ψ pi m Ψ 1 x δ)⁻¹) / ((Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.i x)) : Om) else 0 := by
  have := E.fr.2.2.1
  obtain ⟨n1, n2, n3, -⟩ := E.ok.2.2.2.2 x hx
  have le : ∀ y ∈ D.i x, y ∈ D.J x := fun y hy => show y ∈ (D.J x).toSubmodule from n3 ▸ Submodule.mem_sup_right hy
  have cw := (((wl ka K (one ka K) Om (k + 1) (local_hyp_one_of_isUnif E.fr (E.un x)).ok (by omega) E.fr.2.2.2.1 D D.N E.ok fun x V e => by rw [ov_one_iff.1 e]).1 x hx).2 _ lf).1
  have w : δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.J x) → W' x δ = D.W x δ := fun h => (cw δ h).2.2 δ (by
    show δ⁻¹ * (δ * 1) ∈ _
    rw [inv_mul_cancel_left]; exact one_mem _)
  have e : bx (one ka K) D 0 W' x δ = if δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.J x) then D.W x δ / ((Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.J x)) : Om) else 0 := by
    simp only [bx, sc, mul_zero, zpow_zero, map_one, one_mul, ite_self, wt]
    split_ifs with h
    exacts [by rw [w h], rfl]
  rw [e]
  by_cases hv : x = v
  · subst hv
    have : D.J x = D.i x := NonUnitalSubalgebra.toSubmodule_injective (by rw [n3, E.ty.2.2.2.2.1]; exact sup_eq_right.2 (bot_le (a := D.i x)))
    rw [this, if_pos rfl]
    split_ifs with h
    · have i := affineSimpleCoord_mem (E.iv.1 h)
      rw [E.ty.2.2.2.2.2.2.1 δ h ⟨∏ j, AffineSimpleCoord (pi x) δ j, prod_mem fun j _ => i j⟩ (by simp only [Fin.prod_univ_castSucc, affineSimpleCoord_castSucc, affineSimpleCoord_last]), ← residueClass_coe, (residueClass_sum_and_prod i).2,
        pow_mul, ← Nat.cast_pow, ← (E.hB.2.2.2.2.2.2.1 x).2, Nat.card_eq_fintype_card, card_pow_mul_char_prod_eq_sum_gaussSum E.ty.2.1 E.ne]
      simp only [LocalTypeCharacter, if_true]
    · rfl
  · obtain ⟨-, p1, -, -, p2⟩ := E.ip hx hv
    have p3 := p2 δ
    rw [one_mul, ← p1] at p3
    have q := Subgroup.relIndex_mul_relIndex (Kb (one ka K) x (D.N x)) (OnePlusExtendedSubalgebra (one ka K) (D.i x)) (OnePlusExtendedSubalgebra (one ka K) (D.J x)) (fun h hh => (E.x1 (l := 1) hx ((mem_Kb_iff_cong_of_affineGeneric br E x).1 hh)).1) (onePlusExtendedSubalgebra_mono le)
    have q0 : (((OnePlusExtendedSubalgebra (one ka K) (D.i x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.J x)) : ℕ) : Om) ≠ 0 :=
      Nat.cast_ne_zero.2 (right_ne_zero_of_mul (q ▸ relIndex_Kb_JJ_ne_zero br E ⟨n1.1, n2, fun h hh => le _ (n1.2.2 h hh)⟩))
    rw [p3, ← q, if_neg hv, LocalTypeCharacter, if_neg hv, AddChar.map_neg_eq_inv]
    by_cases h : δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x)
    · rw [if_pos (onePlusExtendedSubalgebra_mono le h), if_pos h, if_pos h, Nat.cast_mul, mul_comm, mul_div_mul_right _ _ q0]
    · simp [h]

theorem spectralSupport_first_of_premises : CuspFormsFiniteSupport → E0 → ClosureApproximationDescent → WeightLiftsMatch → ShiftedKernelIntegralCoefficient := by
  intro fs _ br wl ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK sq m D v ω hsq ok hT ty Φ ⟨W', lf, tn⟩
  subst hT
  obtain ⟨Ψ, E⟩ := exists_affineGenericHypotheses fr un hK ok ty
  have := finite_residueField_place₂ (local_hyp_one_of_isUnif fr (un v)).ok v
  have := Fintype.ofFinite (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)
  have := fr.2.2.1
  refine ⟨gaussSum ω Ψ ^ (k + 1) * (Fintype.card (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ : Om) ^ k, mul_ne_zero (pow_ne_zero _ (gaussSum_ne_zero_of_nontrivial (by simp) ty.2.1 (AddChar.IsPrimitive.of_ne_one E.ne)))
    (by simp), ((isIntegral_gaussSum ω Ψ).pow _).mul ((isIntegral_natCast _).pow _), fun A => ?_⟩
  let Hx : P ka K → Subgroup (GL (Fin (k + 1)) K) := fun x => if x ∈ D.T then OnePlusExtendedSubalgebra (one ka K) (D.i x) else Kx _ x
  let H : Subgroup (Fam ka K (k + 1)) := Subgroup.pi Set.univ Hx
  let J : Subgroup (Fam ka K (k + 1)) := Subgroup.closure {h | IsInPrincipalCongruenceLevel D.N h}
  have hH : ∀ u, u ∈ H ↔ (∀ V ∉ D.T, u V ∈ Kx _ V) ∧ ∀ V ∈ D.T, u V ∈ OnePlusExtendedSubalgebra (one ka K) (D.i V) := fun u =>
    ⟨fun h => ⟨fun V e => by simpa [Hx, e] using h V trivial, fun V e => by simpa [Hx, e] using h V trivial⟩, fun h V _ => by
      by_cases e : V ∈ D.T
      exacts [by simpa [Hx, e] using h.2 V e, by simpa [Hx, e] using h.1 V e]⟩
  have hK' : ∀ u ∈ H, ∀ V, u V ∈ Kx _ V := fun u h V => if e : V ∈ D.T then E.kx (E.nl e) (((hH u).1 h).2 V e) else ((hH u).1 h).1 V e
  have eJ : J = Subgroup.pi Set.univ fun x => Kb (one ka K) x (D.N x) := le_antisymm ((Subgroup.closure_le _).2 fun h hh x _ => (mem_Kb_iff_cong_of_affineGeneric br E x).2 (hh x))
    fun h hh => Subgroup.subset_closure fun x => (mem_Kb_iff_cong_of_affineGeneric br E x).1 (hh x trivial)
  have hJ : ∀ h ∈ J, IsInPrincipalCongruenceLevel D.N h := fun h hh x => (mem_Kb_iff_cong_of_affineGeneric br E x).1 ((eJ ▸ hh) x trivial)
  have le : J ≤ H := fun h hh => (hH h).2 ⟨fun V _ => (hJ h hh V).1, fun V e => (E.x1 (l := 1) e (hJ h hh V)).1⟩
  have ix : J.relIndex H = ∏ x ∈ D.T, (Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.i x)) := by
    rw [eJ]
    refine (relIndex_pi_eq_prod D.T _ Hx fun x e h hh => (mem_Kb_iff_cong_of_affineGeneric br E x).2 ?_).trans (Finset.prod_congr rfl fun x e => by simp [Hx, e])
    rw [E.n0.2 e]; exact cong_zero_of_mem_Kx₂ (by simpa [Hx, e] using hh)
  obtain ⟨S, cS, hS⟩ := exists_finset_cosets_card_relIndex le (ix ▸ Finset.prod_ne_zero_iff.2 fun x e => relIndex_Kb_JJ_ne_zero br E (E.nl e))
  let χ := fun (l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) (u : Fam ka K (k + 1)) => ∏ x ∈ D.T, LocalTypeCharacter om ψ pi m Ψ l x (u x)
  let co := fun l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ => gaussSum ω Ψ ^ (k + 1) * ω⁻¹ (∏ i, l i : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ)
  have hΦ : ∀ u : Fam ka K (k + 1), IsAdelicFamily u → Φ u = if u ∈ H then ∑ l, co l * ((χ l u)⁻¹ / S.card) else 0 := fun u hu => by
    have kb : ∀ x ∉ D.T, u x ∈ Kb (one ka K) x 0 ↔ u x ∈ Kx _ x := fun x e => by
      rw [← E.n0.2 e, mem_Kb_iff_cong_of_affineGeneric br E, E.n0.2 e]; exact ⟨fun h => h.1, cong_zero_of_mem_Kx₂⟩
    rw [tn.2.2.2 u u hu fun x V e => by rw [ov_one_iff.1 e, inv_mul_cancel]; exact cong_one _ _, Finset.prod_congr rfl fun x e => local_value_eq_character_div_relIndex br wl E e (lf x e) (u x),
      Finset.prod_ite_zero, ← ite_and]
    refine if_congr ((and_congr (forall₂_congr kb) Iff.rfl).trans (hH u).symm) ?_ rfl
    rw [Finset.prod_div_distrib, cS, ix, Nat.cast_prod, ← Finset.mul_prod_erase _ _ ty.1, if_pos rfl, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [χ, co]
    rw [← Finset.mul_prod_erase _ (fun x => LocalTypeCharacter om ψ pi m Ψ l x (u x)) ty.1, mul_inv, ← Finset.prod_inv_distrib, mul_assoc, mul_div_assoc]
    congr 3
    exact Finset.prod_congr rfl fun x e => by simp only [LocalTypeCharacter, if_neg (Finset.mem_erase.1 e).1]
  let Y := Submodule.span Om {φ | IsCuspidalEigenform D sq A φ}
  let Z := fun l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ => Submodule.span Om {φ | IsCuspidalEigenform D sq A φ ∧ TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) φ}
  have : Module.Finite Om Y := finite_span_isCuspidalEigenform_affineGeneric fs br E
  have ZY : ∀ l, Z l ≤ Y := fun l => Submodule.span_mono fun _ h => h.1
  have : ∀ l, Module.Finite Om (Z l) := fun l => Submodule.finiteDimensional_of_le (ZY l)
  have va : ∀ f ∈ Y, ∀ g, ¬ IsAdelicFamily g → f g = 0 := fun f hf g hg => (eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf).elim (fun e => congrFun e g) fun h => h.2.1 g hg
  have jj : ∀ f ∈ Y, ∀ h, IsInPrincipalCongruenceLevel D.N h → ∀ g, f (g * h) = f g := fun f hf h hh g => by
    by_cases hg : IsAdelicFamily g
    · exact (eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf).elim (fun e => by simp [e]) fun G => G.1.2.2.1 g h hg hh
    · rw [va f hf g hg, va f hf _ fun e => hg ((ad_iff (isAdelicFamily_of_KN hh)).1 e)]
  have av := fun l => exists_averaging_trace_eq_finrank le hS (Y := Y) (Z := Z l) (χ := χ l) (fun f hf h hh => by
      let d : Fam ka K (k + 1) := fun V => if V ∈ D.T then h V else 1
      have d1 : ∀ V, d V ∈ Kx _ V := fun V => by simp only [d]; split_ifs; exacts [hK' h hh V, one_mem _]
      have ad := ad_of_forall_mem_Kx d1
      have : (fun g => f (g * h)) = fun g => f (g * d) := funext fun g => by
        rw [← jj f hf (d⁻¹ * h) (fun V => ?_) (g * d), mul_assoc, mul_inv_cancel_left]
        by_cases e : V ∈ D.T
        · simpa [d, e] using cong_one V (D.N V)
        · simpa [d, e, E.n0.2 e] using cong_zero_of_mem_Kx₂ (hK' h hh V)
      rw [this]
      rcases eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf with rfl | G
      · exact Y.zero_mem
      exact Submodule.subset_span ⟨cuspForm_translate_of_conj_level G.1 ad E.nn fun u hu V => by simpa using cong_conj_of_mem_Kx (inv_mem (d1 V)) (hu V), fun g hg => G.2.1 _ fun e => hg ((ad_iff ad).1 e),
        fun g => by simpa only [mul_assoc] using G.2.2.1 _, fun V hV => heckeEigenAt_translate_of_apply_eq_one (G.2.2.2 V hV) ad (if_neg (E.n0.1 hV))⟩)
    (fun f hf h hh => jj f hf h (hJ h hh)) (fun h hh => Finset.prod_eq_one fun x e => (E.x1 e (hJ h hh x)).2)
    (fun a ha b hb => (Finset.prod_congr rfl fun x e => E.xm e (((hH a).1 ha).2 x e) (((hH b).1 hb).2 x e)).trans Finset.prod_mul_distrib) fun f => by
      refine ⟨fun hf => ⟨ZY l hf, fun h hh g => ?_⟩, fun ⟨hf, e⟩ => ?_⟩
      · induction hf using Submodule.span_induction with
        | mem f hf =>
          by_cases hg : IsAdelicFamily g
          · simpa using E.pr (d := 1) hf.1.1 (fun _ => E.n0.2) (fun _ _ => rfl) (by simpa using hf.2) hg ((hH h).1 hh).1 ((hH h).1 hh).2
          · rw [hf.1.2.1 g hg, hf.1.2.1 _ fun e => hg ((ad_iff (ad_of_forall_mem_Kx (hK' h hh))).1 e), mul_zero]
        | zero => simp
        | add a b _ _ h h' => simp [h, h', mul_add]
        | smul c a _ h => simp [h, mul_left_comm]
      · rcases eq_zero_or_isCuspidalEigenform_of_mem_span br fr hf with rfl | G
        · exact zero_mem _
        refine Submodule.subset_span ⟨G, fun x hx g _ h hh => (e _ ((Subgroup.mulSingle_mem_pi _ _).2 fun _ => by simpa [Hx, hx] using hh) g).trans ?_⟩
        simp only [χ]
        rw [Finset.prod_eq_single_of_mem x hx fun y hy ne => by rw [Pi.mulSingle_eq_of_ne ne]; exact (E.x1 hy (cong_one _ _)).2, Pi.mulSingle_eq_same]
  choose Q q1 q2 using av
  have dim : ∀ l l', ∏ i, l i = ∏ i, l' i → Module.finrank Om (Z l) ≤ Module.finrank Om (Z l') := fun l l' e => by
    obtain ⟨d, -, hd⟩ := E.tor (sq := sq) (A := A) e
    rw [← LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft Om Om (Equiv.mulRight d))]
    exact Submodule.finrank_mono (Submodule.map_span_le _ _ _ |>.2 fun f hf => Submodule.subset_span (hd f hf.1 hf.2))
  have R : ∀ (f : Y) g, ((∑ l, co l • Q l) f).1 g = Rop (one ka K) D.N Φ f.1 g := fun f g => by
    have o : ∀ c, c ∈ S ↔ c.out ∈ H := fun c => by rw [← hS, QuotientGroup.out_eq']
    show _ = ∑ᶠ (c : Fam ka K (k + 1) ⧸ J) (_ : IsAdelicFamily c.out), Φ c.out * f.1 (g * c.out)
    rw [finsum_eq_sum_of_support_subset (s := S)]
    swap
    · refine fun c hc => by_contra fun n => hc ?_
      beta_reduce
      rw [finsum_eq_if]
      split_ifs with a
      exacts [by rw [hΦ _ a, if_neg fun e => n ((o c).2 e), zero_mul], rfl]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, q2, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    have a := ad_of_forall_mem_Kx (hK' _ ((o c).1 hc))
    rw [finsum_eq_if, if_pos a, hΦ _ a, if_pos ((o c).1 hc), Finset.sum_mul]
    simp only [mul_assoc]
  have ex : ∃ T : Y →ₗ[Om] Y, ∀ φ g, IsAdelicFamily g → (T φ).1 g = Rop (one ka K) D.N Φ φ.1 g := ⟨_, fun f g _ => R f g⟩
  have ch : ex.choose = ∑ l, co l • Q l := LinearMap.ext fun f => Subtype.ext (funext fun g => if hg : IsAdelicFamily g then (ex.choose_spec f g hg).trans (R f g).symm else
    (va _ (Subtype.property _) g hg).trans (va _ (Subtype.property _) g hg).symm)
  refine (dif_pos ex : trc (one ka K) Y _ = _).trans ?_
  rw [ch, map_sum, finsum_eq_sum_of_fintype, mul_assoc, ← sum_apply_prod_eq_card_pow_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  beta_reduce
  rw [map_smul, q1, E.ys, smul_eq_mul, ← mul_assoc, le_antisymm (dim l _ (prod_lastCoordUnit _).symm) (dim _ l (prod_lastCoordUnit _))]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
