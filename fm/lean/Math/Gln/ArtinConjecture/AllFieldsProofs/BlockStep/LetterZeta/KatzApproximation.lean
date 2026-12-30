import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LetterZeta.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

open scoped Classical

namespace ArtinAllFieldsProofs.StageZetaIntegrals

open IsLocalRing Filter
open ArtinSoluble ArtinSoluble.Iwasawa
open ArtinAllFields ArtinAllFields.Pat
open ArtinAllFields.Cx (IsClassFn)
open _root_.ArtinAllFields.Cx

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

theorem exists_mass (κ : KroneckerClassFamily E W) (T : F.Lev) (i : StageIndex₂) :
    ∃ (s : Finset (Qt T.LevelClassGroup i.1)) (w : Qt T.LevelClassGroup i.1 → W), ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra W B],
      (p : B) ^ (i.1 + 1) = 0 → ∀ κB : (F.side i.2).KroneckerData B,
      (∀ a U, Zeta.kernel κB 1 1 a U = algebraMap W B (Zeta.kernel (κ F i.2) 1 1 a U)) →
      ∀ f : Qt T.LevelClassGroup i.1 → B, Zeta.zetaOne κB (T.st i.2) (fun x => f (toCl T i x)) = ∑ q ∈ s, algebraMap W B (w q) * f q := by
  obtain ⟨κ₀, k⟩ := Zeta.exists_kernel_eq_map (κ F i.2) (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(p : W) ^ (i.1 + 1)}))
  have := Fintype.ofFinite (Qt T.LevelClassGroup i.1)
  choose w hw using fun q => Ideal.Quotient.mk_surjective (Zeta.zetaOne κ₀ (T.st i.2) fun x => if toCl T i x = q then 1 else 0)
  refine ⟨.univ, w, fun B _ _ _ nil κB e f => ?_⟩
  have np : IsNilpotent (p : B) := ⟨_, nil⟩
  let g : W ⧸ Ideal.span {(p : W) ^ (i.1 + 1)} →ₐ[ℤ_[p]] B := Ideal.Quotient.liftₐ _ (toAlg W np) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    show algebraMap W B _ = 0
    simp [nil]
  have lin : ClsLin (T.st i.2) (Zeta.zetaOne κB (T.st i.2)) := fun _ _ => Zeta.zetaOne_lin _ (T.isLev_st _) np
  rw [lin.sum f (fun q => cls_toCl i fun a => g (if a = q then 1 else 0)) (cls_const 0)
    (funext fun x => by simp [apply_ite]), lin.zero, add_zero]
  refine Finset.sum_congr rfl fun q _ => (mul_comm ..).trans (congrArg (· * f q) ?_)
  refine (Zeta.zetaOne_map κ₀ (T.isLev_st _) (nil_quot _) g (κ' := κB) (fun a U => ?_)
    (cls_toCl i fun a => if a = q then 1 else 0)).trans ?_
  · rw [e, k]; rfl
  · rw [← hw q]; rfl

variable (W) in
theorem limitToIntegers_surjective : Function.Surjective (ultraLimitHom W) := fun z => by
  obtain ⟨a, e⟩ := (UltraRing.mk_surjective (A := UltraRing W)).comp UltraRing.mk_surjective.comp_left z
  exact ⟨fun i => a i.1 i.2, e⟩

variable {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : EF.Sh.StageRingProduct R →+* A}

theorem exists_hom (l : Pat.IsLim StageUltrafilter₃ x) : ∃ o : OO W →+* A, ∀ w, o (ultraLimitHom W w) = x fun i => algebraMap W _ (w i) := by
  let X : (StageIndex₂ → W) →+* A := x.comp (RingHom.pi fun i => (algebraMap W (R i.1)).comp (Pi.evalRingHom _ i))
  refine ⟨_, (ultraLimitHom W).liftOfSurjective_comp_apply (limitToIntegers_surjective W) ⟨X, fun w hw => RingHom.mem_ker.2 ?_⟩⟩
  refine IsHausdorff.haus' (I := maximalIdeal A) _ fun n => SModEq.zero.2 ?_
  rw [smul_eq_mul, Ideal.mul_top]
  have h := (ultraLimitHom_eq_zero_iff (W := W) (a := w)).1 hw n
  choose b hb using fun i : StageIndex₂ => show ∃ b : R i.1, (p : W) ^ n ∣ w i → algebraMap W (R i.1) (w i) = (p : R i.1) ^ n * b from
    if k : (p : W) ^ n ∣ w i then k.elim fun c e => ⟨algebraMap W _ c, fun _ => by simp [e]⟩ else ⟨0, fun k' => absurd k' k⟩
  show x (fun i => algebraMap W _ (w i)) ∈ _
  rw [l.congr (b := ((p : EF.Sh.StageRingProduct R)) ^ n * b) (h.mono fun i k => hb i k), map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p A) n)

theorem hom_unique {o o' : OO W →+* A} (h : ∀ w, o (ultraLimitHom W w) = o' (ultraLimitHom W w)) : o = o' :=
  RingHom.ext ((limitToIntegers_surjective W).forall.2 h)

theorem sub_mem_pow (l : Pat.IsLim StageUltrafilter₃ x) {n : ℕ} {a b : EF.Sh.StageRingProduct R}
    (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (p : R i.1) ^ n ∣ a i - b i) : x a - x b ∈ maximalIdeal A ^ n := by
  choose c hc using fun i : StageIndex₂ => show ∃ c : R i.1, (p : R i.1) ^ n ∣ a i - b i → a i - b i = (p : R i.1) ^ n * c from
    if k : (p : R i.1) ^ n ∣ a i - b i then k.elim fun c e => ⟨c, fun _ => e⟩ else ⟨0, fun k' => absurd k' k⟩
  rw [← map_sub, show a - b = fun i => a i - b i from rfl, l.congr (b := ((p : EF.Sh.StageRingProduct R)) ^ n * c) (h.mono fun i k => hc i k), map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p A) n)

theorem katz_masses (κ : KroneckerClassFamily E W) (T : F.Lev) {s : ∀ i : StageIndex₂, Finset (Qt T.LevelClassGroup i.1)} {w : ∀ i : StageIndex₂, Qt T.LevelClassGroup i.1 → W}
    (e : ∀ (i : StageIndex₂) (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra W B],
      (p : B) ^ (i.1 + 1) = 0 → ∀ κB : (F.side i.2).KroneckerData B,
      (∀ a U, Zeta.kernel κB 1 1 a U = algebraMap W B (Zeta.kernel (κ F i.2) 1 1 a U)) →
      ∀ f : Qt T.LevelClassGroup i.1 → B, Zeta.zetaOne κB (T.st i.2) (fun x => f (toCl T i x)) = ∑ q ∈ s i, algebraMap W B (w i q) * f q) :
    (real κ).katz T = limitIwasawa W _ fun i => ∑ q ∈ s i, w i q • of W q.out := by
  rw [← lim_red, katz_eq]
  refine congrArg (lim W T.LevelClassGroup) (funext fun i : StageIndex₂ => ?_)
  rw [e i _ StageRing.p_pow (κ.kr F T.LevelClassGroup i) (fun a U => by rw [KroneckerClassFamily.zetaKernel_eq_ker]; rfl) fun q => (StageRing.of W q).val]
  simp only [map_sum, Algebra.smul_def, map_mul, red_algebraMap, red_of, QuotientGroup.out_eq']

theorem zetaOne_up (D : EF.Sh.Num F) (κ₀ : KroneckerClassFamily E W) {κ : D.KroneckerClassFamily₂ W} (h : D.IsEventuallySameKroneckerClass κ₀ κ) (T : F.Lev)
    {s : ∀ i : StageIndex₂, Finset (Qt T.LevelClassGroup i.1)} {w : ∀ i : StageIndex₂, Qt T.LevelClassGroup i.1 → W}
    (e : ∀ (i : StageIndex₂) (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra W B],
      (p : B) ^ (i.1 + 1) = 0 → ∀ κB : (F.side i.2).KroneckerData B,
      (∀ a U, Zeta.kernel κB 1 1 a U = algebraMap W B (Zeta.kernel (κ₀ F i.2) 1 1 a U)) →
      ∀ f : Qt T.LevelClassGroup i.1 → B, Zeta.zetaOne κB (T.st i.2) (fun x => f (toCl T i x)) = ∑ q ∈ s i, algebraMap W B (w i q) * f q)
    (st : ∀ j, EF.Sh.IsSt p (R j)) (n : ℕ) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ κi : D.X.KroneckerData (R i.1),
      (∀ a U, Zeta.kernel κi 1 1 a U = algebraMap W _ (Zeta.kernel (κ i.2) 1 1 a U)) →
      ∀ f : Qt T.LevelClassGroup i.1 → R i.1, IsClassFn (D.lev T i.2) (fun a => f (toCl T i (EF.Sh.FixedFieldPlaces.up F D.fld i.2 a))) ∧
        (p : R i.1) ^ n ∣ Zeta.zetaOne κi (D.lev T i.2) (fun a => f (toCl T i (EF.Sh.FixedFieldPlaces.up F D.fld i.2 a))) -
          ∑ q ∈ s i, algebraMap W _ (w i q) * f q := by
  have good : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, EF.Sh.StageRingComparison.SameKroneckerClass (κ i.2) (F.side i.2) (κ₀ F i.2) (EF.Sh.FixedFieldPlaces.up F D.fld i.2)
      (EF.Sh.FixedFieldPlaces.placeToStage F D.fld i.2) ∧ EF.Sh.FixedFieldPlaces.placeToStage F D.fld i.2 '' D.lev T i.2 = T.st i.2 ∧
      (∀ {Y : Type} (g : StageIdeles F i → Y), IsClassFn (T.st i.2) g → IsClassFn (D.lev T i.2) (g ∘ EF.Sh.FixedFieldPlaces.up F D.fld i.2)) := by
    refine StageUltrafilter₃.of_forall fun j => ?_
    filter_upwards [h.same, EF.Sh.FixedFieldPlaces.placeToStage_lev D T, EF.Sh.FixedFieldPlaces.ae_same D] with m a b s
    exact ⟨a, b, fun g hg => (s.classFn _ _).1 (b ▸ hg)⟩
  filter_upwards [good, eventually_le n] with i ⟨sk, lv, cls⟩ hn κi hκ f
  have cl := cls _ (cls_toCl i f)
  refine ⟨cl, Ideal.mem_span_singleton.1 ?_⟩
  set J := Ideal.span {(p : R i.1) ^ n}
  have hB : (p : R i.1 ⧸ J) ^ n = 0 := Ideal.Quotient.mk_singleton_self _
  have nB : IsNilpotent (p : R i.1 ⧸ J) := ⟨n, hB⟩
  obtain ⟨κD, kD⟩ := Zeta.exists_kernel_eq_map κi (Ideal.Quotient.mkₐ ℤ_[p] J)
  obtain ⟨κF, kF⟩ := Zeta.exists_kernel_eq_map (κ₀ F i.2) (toAlg W nB)
  rw [← Ideal.Quotient.eq, map_sum]
  have h1 := Zeta.zetaOne_map κi (D.isLev _ _) (st i.1).nil (Ideal.Quotient.mkₐ ℤ_[p] J) (κ' := κD) (kD 1 1) cl
  refine h1.symm.trans ?_
  have h2 := zetaOne_sameKroneckerClass sk nB (κB := κD) (κB' := κF) (fun a U => by rw [kD, hκ]; rfl) (fun a U => by rw [kF]; rfl)
    (D.isLev _ _) (la := fun x => Ideal.Quotient.mk J (f (toCl T i x))) (cls _ (cls_toCl i fun q => Ideal.Quotient.mk J (f q)))
  rw [lv, e i _ (pow_eq_zero_of_le (by omega) hB) κF (fun a U => by rw [kF]; rfl) fun q => Ideal.Quotient.mk J (f q)] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun q _ => ?_)
  rw [map_mul]
  rfl

theorem integ_katz (D : EF.Sh.Num F) (κ₀ : KroneckerClassFamily E W) {κ : D.KroneckerClassFamily₂ W} (h : D.IsEventuallySameKroneckerClass κ₀ κ) {T : F.Lev} (l : Pat.IsLim StageUltrafilter₃ x)
    (st : ∀ j, EF.Sh.IsSt p (R j)) {o : OO W →+* A} (ho : ∀ w, o (ultraLimitHom W w) = x fun i => algebraMap W _ (w i))
    {f : T.LevelClassGroup → A} (hf : CyclicPatchedModules.IsLetter f) {la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1} (a : D.Approx x f la)
    (κi : ∀ i : StageIndex₂, D.X.KroneckerData (R i.1))
    (hκ : ∀ i : StageIndex₂, ∀ b U, Zeta.kernel (κi i) 1 1 b U = algebraMap W _ (Zeta.kernel (κ i.2) 1 1 b U)) :
    x (fun i => Zeta.zetaOne (κi i) (D.lev T i.2) (la i)) = CyclicPatchedModules.integ (mapCoeff _ o ((real κ₀).katz T)) f := by
  choose s w e using exists_mass κ₀ T
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal A) _ fun n => SModEq.zero.2 ?_)
  rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨U, hU⟩ := hf n
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  choose c hc using fun q : T.LevelClassGroup ⧸ U.toSubgroup => l.surj (f q.out)
  have step : ∀ g : T.LevelClassGroup, f g - x (c g) ∈ maximalIdeal A ^ n := fun g => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    rw [hc, ← neg_sub, hu]
    exact neg_mem (hU g u u.2)
  let st' (i : StageIndex₂) (b : (Af D.K)ˣ) : R i.1 := c ((toCl T i (EF.Sh.FixedFieldPlaces.up F D.fld i.2 b)).out : T.LevelClassGroup) i
  obtain ⟨r, g, hg, eg⟩ := l.exists_gen (𝔟 := maximalIdeal A ^ n) (f := fun i b => la i b - st' i b) fun b => by
    have m := step (limCl T fun i => EF.Sh.FixedFieldPlaces.up F D.fld i.2 (b i))
    rw [← a.lim_up] at m
    rw [show (fun i => la i (b i) - st' i (b i)) = (fun i => la i (b i)) - (fun i => st' i (b i)) from rfl, map_sub]
    convert m using 2
    exact l.congr ((out_toCl U fun i => EF.Sh.FixedFieldPlaces.up F D.fld i.2 (b i)).mono fun i k => congrArg (c · i) k)
  let co (i : StageIndex₂) := Function.invFun fun v : Fin r → R i.1 => ∑ t, v t * g t i
  let ft (t : Fin r) (i : StageIndex₂) (b : (Af D.K)ˣ) : R i.1 := co i (la i b - st' i b) t
  have hla (i : StageIndex₂) : la i = ∑ t, g t i • ft t i + st' i := funext fun b => eq_add_of_sub_eq (by
    rw [Finset.sum_apply]
    exact ((Function.invFun_eq (Ideal.mem_span_range_iff_exists_fun.1 (eg i b))).symm.trans
      (Finset.sum_congr rfl fun _ _ => mul_comm ..)))
  have good := zetaOne_up D κ₀ h T e st n
  have h1 : x (fun i => Zeta.zetaOne (κi i) (D.lev T i.2) (la i)) - x (fun i => Zeta.zetaOne (κi i) (D.lev T i.2) (st' i))
      ∈ maximalIdeal A ^ n := by
    rw [← map_sub, l.congr (b := ∑ t, g t * fun i => Zeta.zetaOne (κi i) (D.lev T i.2) (ft t i)) (good.mono fun i k => ?_), map_sum]
    · exact Ideal.sum_mem _ fun t _ => by rw [map_mul]; exact Ideal.mul_mem_right _ _ (hg t)
    · have cs : IsClassFn (D.lev T i.2) (st' i) := (k (κi i) (hκ i) fun q => c (q.out : T.LevelClassGroup) i).1
      have lin : ClsLin (D.lev T i.2) (Zeta.zetaOne (κi i) (D.lev T i.2)) :=
        fun _ _ => Zeta.zetaOne_lin _ (D.isLev _ _) (st i.1).nil
      rw [Pi.sub_apply, sub_eq_iff_eq_add, Finset.sum_apply]
      exact lin.sum _ (fun t => cls_comp₂ (a.cls i) cs fun u v => co i (u - v) t) cs (hla i)
  have h2 : x (fun i => Zeta.zetaOne (κi i) (D.lev T i.2) (st' i)) -
      x (fun i => ∑ q ∈ s i, algebraMap W _ (w i q) * c (q.out : T.LevelClassGroup) i) ∈ maximalIdeal A ^ n :=
    sub_mem_pow l (good.mono fun i k => (k (κi i) (hκ i) fun q => c (q.out : T.LevelClassGroup) i).2)
  have h3 : x (fun i => ∑ q ∈ s i, algebraMap W _ (w i q) * c (q.out : T.LevelClassGroup) i) =
      (proj U (mapCoeff _ o ((real κ₀).katz T))).coeff.sum fun g b => b * x (c g) := by
    rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _, katz_masses κ₀ T e]
    simp only [proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom, coeff_limitIwasawa, ho, ← map_mul, ← map_sum]
    refine congrArg x (funext fun i : StageIndex₂ => ?_)
    simp [Finsupp.single_apply, Finset.sum_mul, apply_ite (algebraMap W _), Finset.sum_comm (s := Finset.univ)]
  have h4 := hf.integ_spec (mapCoeff _ o ((real κ₀).katz T)) n U (fun q => x (c q)) step
  rw [h3] at h2
  have := sub_mem (add_mem h1 h2) h4
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using this

end ArtinAllFieldsProofs.StageZetaIntegrals
