import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.HeckeEigenvalues
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
def ConstantTermConditionAt (j : ℕ) (φ : Fam ka K k → Om) (g : Fam ka K k) : Prop := ∃ D₀ : B.HDiv ka K, ∀ D ≤ D₀, ∀ R, FunctionFieldLFunctionRoots.IsRep D R →
    ∀ nu : (Fin k × Fin k → R) → Fam ka K k, (∀ u, FunctionFieldLanglands.IsParabolicUnipotentBlock j (fun ab => (u ab).1) (nu u)) → ∑ u, φ (nu u * g) = 0
theorem ConstantTermConditionAt.add {j : ℕ} {φ φ' : Fam ka K k → Om} {g} (c : Om) (h : ConstantTermConditionAt j φ g) (h' : ConstantTermConditionAt j φ' g) : ConstantTermConditionAt j (fun x => c * φ x + φ' x) g := by
  obtain ⟨D, h⟩ := h
  obtain ⟨D', h'⟩ := h'
  refine ⟨D ⊓ D', fun D₁ h1 R hR nu hn => ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h _ (h1.trans inf_le_left) R hR nu hn, h' _ (h1.trans inf_le_right) R hR nu hn]; simp
theorem ConstantTermConditionAt.sum {j : ℕ} {I : Type} (s : Finset I) (c : I → Om) {φ : I → Fam ka K k → Om} {g} (h : ∀ i ∈ s, ConstantTermConditionAt j (φ i) g) : ConstantTermConditionAt j (fun x => ∑ i ∈ s, c i * φ i x) g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add _ (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem c0_add {N} {φ φ' : Fam ka K k → Om} (c : Om) (h : IsCuspFormWithoutCentralCharacter N φ) (h' : IsCuspFormWithoutCentralCharacter N φ') : IsCuspFormWithoutCentralCharacter N fun x => c * φ x + φ' x :=
  ⟨h.1, fun g a γ => by simp only [h.2.1 g a, h'.2.1 g a], fun g u a b => by simp only [h.2.2.1 g u a b, h'.2.2.1 g u a b],
    fun j a b g hg => ConstantTermConditionAt.add c (h.2.2.2 j a b g hg) (h'.2.2.2 j a b g hg)⟩
theorem au_top_of_isC0₂ {N} {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨h.1, fun g a γ _ u b => by
  rw [mul_assoc, h.2.1 _ (adelic_mul a (ad_of_forall_mem_Kx fun V => (b V).1)), h.2.2.1 g u a b]⟩
theorem one_mem_level_congruence (N : B.HDiv ka K) : IsInPrincipalCongruenceLevel N (1 : Fam ka K k) := fun V => cong_one₂ V _
def cH : GL (Fin k) K →* Fam ka K k := ⟨⟨cst, rfl⟩, fun _ _ => rfl⟩
theorem mem_cG {g : Fam ka K k} : g ∈ cG ka (⊤ : Subgroup (GL (Fin k) K)) ↔ ∃ γ, cst γ = g := by
  have : cG ka (⊤ : Subgroup (GL (Fin k) K)) = (cH (ka := ka)).range := by
    rw [← Subgroup.closure_eq (cH (ka := ka)).range]; unfold cG; congr 1; ext; simp [cH]; rfl
  rw [this]; rfl
def Ker (N : B.HDiv ka K) (e : ℤ) (κ : Fam ka K k → Om) : Prop := (∀ y h h', IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → κ (h * y * h') = κ y) ∧ IsRightInvariantFiniteSupport (AdelicCongruenceSubgroup k N) (cut e κ)
def KernelConvolution₃ (N : B.HDiv ka K) (e : ℤ) (κ f : Fam ka K k → Om) (g : Fam ka K k) : Om := CosetSum₅ (AdelicCongruenceSubgroup k N) fun y => cut e κ y * f (g * y)
theorem cut_ad {e} {κ : Fam ka K k → Om} {y} (h : cut e κ y ≠ 0) : IsAdelicFamily y := by_contra fun a => h (if_neg fun b => a b.1)
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem cut_eq (e : ℤ) (κ : Fam ka K k → Om) (y) : cut e κ y = if IsAdelicFamily y ∧ dg y = e then κ y else 0 :=
  if_congr (and_congr_right fun a => E.isDeg_iff_dg_eq a) rfl rfl
theorem jn {N : B.HDiv ka K} (hN : 0 ≤ N) {h : Fam ka K k} : h ∈ AdelicCongruenceSubgroup k N ↔ IsInPrincipalCongruenceLevel N h := ((E.g0 k).2.2 N hN).1 h
theorem family_degree_one : dg (1 : Fam ka K k) = 0 := (E.isDeg_iff_dg_eq ((E.g0 k).2.1 1).1).1 ((E.g0 k).2.1 1).2
theorem family_degree_inv {g : Fam ka K k} (h : IsAdelicFamily g) : dg g⁻¹ = -dg g := by
  have := E.dg_mul_of_isAdelicFamily h (ad_inv h)
  rw [mul_inv_cancel, E.family_degree_one] at this; omega
theorem dg_eq_zero_of_forall_mem_Kx {g : Fam ka K k} (h : ∀ V, g V ∈ Kx k V) : dg g = 0 := by simpa [E.family_degree_one] using degree_mul_of_mem_Kx 1 h
variable {N : B.HDiv ka K} {e : ℤ} {κ f : Fam ka K k → Om}
theorem fi_cut_mul_translate (hκ : Ker N e κ) (hf : IsCuspFormWithoutCentralCharacter N f) {g} (hg : IsAdelicFamily g) : IsRightInvariantFiniteSupport (AdelicCongruenceSubgroup k N) fun y => cut e κ y * f (g * y) := by
  refine hκ.2.mono (fun y h hh => ?_) fun _ => left_ne_zero_of_mul
  simp only [hκ.2.1 y h hh]
  by_cases a : cut e κ y = 0
  · simp [a]
  · rw [← mul_assoc, hf.2.2.1 _ _ (adelic_mul hg (cut_ad a)) ((E.jn hf.1).1 hh)]
theorem isC0_cn_of_isC0 (hκ : Ker N e κ) (hf : IsCuspFormWithoutCentralCharacter N f) : IsCuspFormWithoutCentralCharacter N (KernelConvolution₃ N e κ f) := by
  have ex : KernelConvolution₃ N e κ f = fun g => ∑ c ∈ hκ.2.2.toFinset, cut e κ c.out * f (g * c.out) := funext fun g =>
    finsum_eq_sum_of_support_subset _ fun c hc => by simpa using left_ne_zero_of_mul hc
  refine ⟨hf.1, fun g a γ => ?_, fun g h a b => ?_, fun j a b g hg => ?_⟩
  · rw [ex]
    exact Finset.sum_congr rfl fun c hc => by rw [mul_assoc, hf.2.1 _ (adelic_mul a (cut_ad (by simpa using hc)))]
  · refine Eq.trans ?_ (Sm_comp_mul_left _ (E.fi_cut_mul_translate hκ hf a).1 h).1
    have hK : ∀ V, h V ∈ Kx k V := fun V => (b V).1
    refine finsum_congr fun c => ?_
    have := hκ.1 c.out h 1 b (one_mem_level_congruence N)
    rw [mul_one] at this
    simp only [mul_assoc, E.cut_eq, this, ad_mul_iff' (ad_of_forall_mem_Kx hK)]
    by_cases a : IsAdelicFamily c.out
    · rw [E.dg_mul_of_isAdelicFamily (ad_of_forall_mem_Kx hK) a, E.dg_eq_zero_of_forall_mem_Kx hK, zero_add]
    · simp [a]
  · rw [ex]
    refine ConstantTermConditionAt.sum (j := j) (g := g) hκ.2.2.toFinset (fun c => cut e κ c.out) (φ := fun c g => f (g * c.out)) fun c hc => ?_
    simpa only [ConstantTermConditionAt, mul_assoc] using hf.2.2.2 j a b _ (adelic_mul hg (cut_ad (by simpa using hc)))
theorem integral_unfolding_eq_convolution (v : P ka K) (hκ : Ker N e κ) (hf : IsCuspFormWithoutCentralCharacter N f) {g} (hg : IsAdelicFamily g) :
    DegreeClassIntegral N (dg g + e) (fun g' => f g' * ∑ᶠ γ, κ (g⁻¹ * cst γ * g')) = KernelConvolution₃ N e κ f g := by
  have := E.fr.2.2.1
  have G := E.g0 k
  obtain ⟨t1, t2⟩ := Sm_comp_mul_left _ (E.fi_cut_mul_translate hκ hf hg).1 g⁻¹
  have t3 := t2 (E.fi_cut_mul_translate hκ hf hg)
  simp only [mul_inv_cancel_left] at t1 t3
  have fs := (ms_bot_eq_sm_and_fs_bot_iff _ t3.1).2.2 t3
  have u := ((E.kf.2.1 _ Om (cG ka ⊤) (AdelicCongruenceSubgroup k N) ⊥ bot_le _ fs.1 fun y hy => ((G.2.2 N hf.1).2.2.1 y
    ((ad_mul_iff' (ad_inv hg)).1 (cut_ad (left_ne_zero_of_mul hy)))).1).2.1 fs).2
  rw [KernelConvolution₃, ← t1, ← (ms_bot_eq_sm_and_fs_bot_iff _ t3.1).1, ← u, ((G.2.2 N hf.1).2.2.2 _ _ _).2]
  · congr 1
    funext y
    let q : GL (Fin k) K ≃ cG ka (⊤ : Subgroup (GL (Fin k) K)) ⧸ (⊥ : Subgroup (Fam ka K k)).subgroupOf _ := Equiv.ofBijective
      (fun γ => ((⟨cst γ, mem_cG.2 ⟨γ, rfl⟩⟩ : cG ka (⊤ : Subgroup (GL (Fin k) K)))⁻¹ : cG ka ⊤)) ⟨fun a b h => by
        have := QuotientGroup.eq.1 h
        simp only [Subgroup.bot_subgroupOf, Subgroup.mem_bot, inv_inv, mul_inv_eq_one, Subtype.mk.injEq] at this
        exact congrFun this v, fun c => by
        obtain ⟨γ, h⟩ := mem_cG.1 (c.out⁻¹).2
        exact ⟨γ, by simp only [h, Subtype.coe_eta, inv_inv, QuotientGroup.out_eq']⟩⟩
    have hq : ∀ γ, (((q γ).out⁻¹ : cG ka ⊤) : Fam ka K k) = cst γ := fun γ => by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (q γ))
      simp only [Subgroup.bot_subgroupOf, Subgroup.mem_bot, mul_inv_eq_one] at this
      rw [this]
    rw [DoubleCosetMass.po, ← finsum_comp_equiv q]
    simp only [hq, E.cut_eq, ad_mul_iff' (ad_inv hg), ad_mul_iff' (G.2.1 _).1]
    by_cases a : IsAdelicFamily y
    · have : ∀ γ, dg (g⁻¹ * (cst γ * y)) = e ↔ dg y = dg g + e := fun γ => by
        rw [E.dg_mul_of_isAdelicFamily (ad_inv hg) (adelic_mul (G.2.1 _).1 a), E.dg_mul_of_isAdelicFamily (G.2.1 _).1 a, E.family_degree_inv hg, (E.isDeg_iff_dg_eq (G.2.1 _).1).1 (G.2.1 γ).2]; omega
      simp only [this, hf.2.1 y a, mul_assoc]
      split_ifs
      · rw [mul_comm, finsum_mul]
      · simp
    · simp [a]
  · refine ⟨hf.1, fun y a γ b h c => ?_⟩
    simp only [(au_top_of_isC0₂ hf).2 y a γ b h c]
    rw [← finsum_comp_equiv (Equiv.mulRight γ) (f := fun γ => κ (g⁻¹ * cst γ * y))]
    congr 1
    refine finsum_congr fun δ => ?_
    rw [← hκ.1 (g⁻¹ * cst (Equiv.mulRight γ δ) * y) 1 h (one_mem_level_congruence N) c]
    congr 1
    funext V; simp [cst, mul_assoc]
theorem fs_cut {φ : Fam ka K k → Om} (hφ : IsCuspFormWithoutCentralCharacter N φ) (d : ℤ) : {c : Cls N k | (IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d) ∧ φ (Quot.out c) ≠ 0}.Finite :=
  (E.kf.2.2.2.2.2.2.2.2.2.2.1 ka K Om gen K0 om ψ k E.fr N d).subset fun _ h => ⟨h.1.1, h.1.2, φ, hφ, h.2⟩
theorem degreeClassIntegral_mul_eq_sum_div_card {φ : Fam ka K k → Om} (hφ : IsCuspFormWithoutCentralCharacter N φ) (d : ℤ) (F : Fam ka K k → Om) : DegreeClassIntegral N d (fun g => φ g * F g) =
    ∑ c ∈ (E.fs_cut hφ d).toFinset, φ c.out * F c.out / (Nat.card {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)} : Om) := by
  rw [DegreeClassIntegral, finsum_eq_sum_of_support_subset (s := (E.fs_cut hφ d).toFinset)]
  · exact Finset.sum_congr rfl fun c hc => finsum_eq_if.trans (if_pos ((Set.Finite.mem_toFinset _).1 hc).1)
  · intro c hc
    rw [Function.mem_support, finsum_eq_if] at hc
    split_ifs at hc with h
    · simpa [h] using left_ne_zero_of_mul (div_ne_zero_iff.1 hc).1
    · simp at hc
theorem pos (v : P ka K) (ι : Om ≃+* ℂ) {H φ : Fam ka K k → Om} (hφ : IsCuspFormWithoutCentralCharacter N φ) (h : ∀ g, ι (φ g) = starRingEnd ℂ (ι (H g))) {g} (hg : IsAdelicFamily g)
    (h0 : DegreeClassIntegral N (dg g) (fun g => φ g * H g) = 0) : H g = 0 := by
  have G := (E.g0 k).2.2 N hφ.1
  rw [E.degreeClassIntegral_mul_eq_sum_div_card hφ] at h0
  have h1 := congrArg ι h0
  simp only [map_sum, map_div₀, map_mul, h, ← Complex.normSq_eq_conj_mul_self, map_natCast, map_zero] at h1
  norm_cast at h1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)] at h1
  by_contra n0
  have iv := (G.2.2.2 (dg g) φ (au_top_of_isC0₂ hφ)).1
  let L : Cls N k → Om := Quot.lift (cut (dg g) φ) fun a b ⟨γ, u, hu, e⟩ => by rw [e, iv a _ (mem_cG.2 ⟨γ, rfl⟩) u ((G.1 u).2 hu)]
  let c : Cls N k := Quot.mk _ g
  have e1 : cut (dg g) φ c.out = cut (dg g) φ g := congrArg L c.out_eq
  have z : ∀ g, φ g = 0 ↔ H g = 0 := fun g => by rw [← ι.map_eq_zero_iff, h]; simp
  rw [E.cut_eq _ _ g, if_pos ⟨hg, rfl⟩, cut] at e1
  split_ifs at e1 with a
  · have b : φ c.out ≠ 0 := e1 ▸ mt (z g).1 n0
    have q := h1 c (by simpa using ⟨a, b⟩)
    have fi := (G.2.2.1 _ a.1).1
    have : Finite {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)} := Finite.of_injective (β := DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) (AdelicCongruenceSubgroup k N) c.out)
      (fun γ => ⟨⟨cst γ.1, mem_cG.2 ⟨_, rfl⟩⟩, (G.1 _).2 γ.2⟩) fun a b e => Subtype.ext (congrFun (congrArg (fun x => x.1.1) e) v)
    have : Nonempty {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)} := ⟨⟨1, by
      rw [show cst 1 = (1 : Fam ka K k) from rfl, mul_one, inv_mul_cancel]; exact one_mem_level_congruence N⟩⟩
    have := Nat.card_pos (α := {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)})
    rw [div_eq_zero_iff, Nat.cast_eq_zero, Complex.normSq_eq_zero, ι.map_eq_zero_iff, ← z] at q
    exact q.elim b this.ne'
  · exact n0 ((z g).1 e1.symm)
theorem godementJacquet_functional_equation_at_point {f : Fam ka K (k + 1) → Om} (v : P ka K) (hι : Nonempty (Om ≃+* ℂ)) {Φ Φ' : AdelicMatrixFamily ka K (k + 1) → Om} (hf : IsCuspFormWithoutCentralCharacter N f) (ft : IsMatrixFourierTransform₂ om ψ gen Φ Φ')
    (h1 : ∀ y h h', IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → Φ (fun V => (h V).val * y V * (h' V).val) = Φ y)
    (k1 : Ker N e fun y => Φ fun V => (y V).val) (k2 : Ker N e fun y => Φ' fun V => (y V)⁻¹.val)
    (hc : 2 ≤ k + 1 ∨ ∃ (z : Fam ka K (k + 1)) (c : Om), c ≠ 1 ∧ (∀ V, z V ∈ Kx (k + 1) V) ∧ (∀ g, g * z = z * g) ∧ ∀ g, IsAdelicFamily g → f (g * z) = c * f g) {g} (hg : IsAdelicFamily g) :
    KernelConvolution₃ N e (fun y => Φ fun V => (y V).val) f g = (Nat.card ka : Om) ^ (((k + 1 : ℕ) : ℤ) * e) * KernelConvolution₃ N e (fun y => Φ' fun V => (y V)⁻¹.val) f g := by
  obtain ⟨ι⟩ := hι
  have := E.fr.2.2.1
  have hH := c0_add (-(Nat.card ka : Om) ^ (((k + 1 : ℕ) : ℤ) * e)) (E.isC0_cn_of_isC0 k2 hf) (E.isC0_cn_of_isC0 k1 hf)
  let σ : Om →+* Om := ι.symm.toRingHom.comp ((starRingEnd ℂ).comp ι.toRingHom)
  have hφ := (E.kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ka K Om gen K0 om ψ k E.fr Om σ N _ 0).1 hH
  have := E.pos v ι hφ (fun g => ι.apply_symm_apply _) hg ?_
  · linear_combination this
  have gj := E.kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ka K Om gen K0 om ψ _ E.fr N _ f Φ Φ' (dg g) (dg g + e) hφ hf ft h1 ?_
  · rw [E.degreeClassIntegral_mul_eq_sum_div_card hφ, E.degreeClassIntegral_mul_eq_sum_div_card hφ, add_sub_cancel_left, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at gj
    rw [E.degreeClassIntegral_mul_eq_sum_div_card hφ]
    refine (Finset.sum_congr rfl fun c hc => ?_).trans gj
    have a := ((Set.Finite.mem_toFinset _).1 hc).1
    rw [← E.integral_unfolding_eq_convolution v k1 hf a.1, ← E.integral_unfolding_eq_convolution v k2 hf a.1, (E.isDeg_iff_dg_eq a.1).1 a.2]
    have : ∀ g', MatrixThetaSeries Φ' g' c.out = ∑ᶠ γ, Φ' fun V => (((Quot.out c)⁻¹ * cst γ * g' : Fam ka K (k + 1)) V)⁻¹.val := fun g' => by
      rw [MatrixThetaSeries, ← finsum_comp_equiv (Equiv.inv _)]
      simp [cst, mul_assoc]
    simp only [this]
    change _ = _ * DegreeClassIntegral N _ (fun g' => f g' * ∑ᶠ γ, Φ fun V => (((Quot.out c)⁻¹ * cst γ * g' : Fam ka K (k + 1)) V).val) / _ - _
    ring
  refine hc.imp_right fun ⟨z, c, c1, zK, zc, hz⟩ => by_contra fun n0 => c1 (σ.injective ?_)
  have G := (E.g0 (k + 1)).2.2 N hφ.1
  rw [(G.2.2.2 _ _ (au_top_of_isC0₂ hφ)).2] at n0
  rw [map_one]
  refine eigenvalue_eq_one_of_ms_ne_zero E.kf.1 _ _ _ z _ (G.2.2.2 _ _ (au_top_of_isC0₂ hφ)).1 (fun y hy => (G.2.2.1 y (cut_ad hy)).1) ?_ (fun y => ?_) n0
  · have : MulAut.conj z = 1 := by ext1 y; simp [← zc]
    rw [this, one_smul]
  · have : ∀ κ, IsAdelicFamily y → KernelConvolution₃ N e κ f (y * z) = c * KernelConvolution₃ N e κ f y := fun κ a => by
      rw [KernelConvolution₃, KernelConvolution₃, ← Sm_const_mul]
      congr 1; funext w
      by_cases b : cut e κ w = 0
      · simp [b]
      · rw [mul_assoc y, ← zc, ← mul_assoc y, hz _ (adelic_mul a (cut_ad b))]; ring
    simp only [E.cut_eq, ad_mul_iff (ad_of_forall_mem_Kx zK), degree_mul_of_mem_Kx y zK]
    split_ifs with a
    · simp only [Function.comp, this _ a.1, ← map_mul]; congr 1; ring
    · simp
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
