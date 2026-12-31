import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.IntegralLinearity
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N N' : B.HDiv ka K} {φ f : Fam ka K k → Om}

theorem finite_cosets_out_mem_of_relIndex_ne_zero {G : Type} [Group G] {J J' : Subgroup G} (h : J'.relIndex J ≠ 0) : {c : G ⧸ J' | c.out ∈ (J : Set G)}.Finite := by
  have : (J'.subgroupOf J).FiniteIndex := ⟨h⟩
  refine (Set.finite_range fun c : J ⧸ J'.subgroupOf J => ((c.out : G) : G ⧸ J')).subset fun c hc => ⟨((⟨c.out, hc⟩ : J) : J ⧸ _), ?_⟩
  obtain ⟨x, e⟩ := QuotientGroup.mk_out_eq_mul (J'.subgroupOf J) ⟨c.out, hc⟩
  simp only [e, Subgroup.coe_mul]
  rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.1 x.2), QuotientGroup.out_eq']

theorem heckeEigenAt_translate_integral {sq : Om} {V : P ka K} {A} (h : IsCuspFormWithoutCentralCharacter N f) (hV : N V = 0) (hE : EigAt sq f V A) {y : Fam ka K k} (hy : ∀ W, y W ∈ Kx k W) :
    EigAt sq (fun g => f (g * y)) V A := by
  refine ⟨hE.1, fun n t ht g hg => ?_⟩
  have a : IsAdelicFamily (g * Function.update y V 1) := adelic_mul hg (ad_of_forall_mem_Kx fun W => by
    by_cases e : W = V
    · subst e; simp
    · simpa [e] using hy W)
  have s : ∀ x, f (g * Pi.mulSingle V x * y) = f (g * Function.update y V 1 * Pi.mulSingle V x) := fun x => by
    refine Eq.trans ?_ (h.2.2.1 _ _ (adelic_mul a (isAdelicFamily_placeInclusionGL x)) ((kn_placeInclusionGL_iff_mem_Kg hV _).2 (hy V)))
    congr 1
    funext W
    by_cases e : W = V
    · subst e; simp
    · simp [e]
  have s1 := s 1
  rw [Pi.mulSingle_one, mul_one, mul_one] at s1
  simp only [s, s1]
  exact hE.2 n t ht _ a

theorem eigAt_sum_mul {sq : Om} {V : P ka K} {A} (hA : A.card = k) {I : Type} (T : Finset I) (c : I → Om) (f : I → Fam ka K k → Om) (hE : ∀ i ∈ T, EigAt sq (f i) V A)
    (hf : ∀ t : Kˣ, B.IsUnif V (t : K) → ∀ n, {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | Lo.Len V.1 t c.out n}.Finite) : EigAt sq (fun g => ∑ i ∈ T, c i * f i g) V A := by
  refine ⟨hA, fun n t ht g hg => ?_⟩
  lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])
  have s : ∀ φ : Fam ka K k → Om, IntegralCosetSum V t n φ g = ∑ c ∈ (hf t ht n).toFinset, φ (g * PlaceInclusionGL k V c.out) := fun φ => finsum_mem_eq_finite_toFinset_sum _ (hf t ht n)
  refine (s fun g => ∑ i ∈ T, c i * f i g).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, ← s, mul_left_comm]
  exact congrArg _ ((hE i hi).2 n t ht g hg)

theorem ad_and_exists_translate_eq_mul (h : IsCuspFormWithoutCentralCharacter N φ) (S : Finset (P ka K)) (y : Fam ka K k) (h0 : ∀ V, V ∉ S → Cong V (N V) (y V))
    (h1 : ∀ V ∈ S, ∃ a, ∀ g, IsAdelicFamily g → φ (g * Pi.mulSingle V (y V)) = a * φ g) : IsAdelicFamily y ∧ ∃ a, ∀ g, IsAdelicFamily g → φ (g * y) = a * φ g := by
  induction S using Finset.induction_on generalizing y with
  | empty => exact ⟨ad_of_forall_mem_Kx fun V => (h0 V (by simp)).1, 1, fun g hg => by rw [one_mul, h.2.2.1 g y hg fun V => h0 V (by simp)]⟩
  | insert V S hV ih =>
    obtain ⟨ay, a, ha⟩ := ih (Function.update y V 1) (fun W hW => by
      by_cases e : W = V
      · subst e; simpa using cong_one₂ W _
      · simpa [e] using h0 W (by simp [e, hW])) fun W hW => by
        rw [Function.update_of_ne (by rintro rfl; exact hV hW)]; exact h1 W (by simp [hW])
    obtain ⟨b, hb⟩ := h1 V (by simp)
    have e : y = Function.update y V 1 * Pi.mulSingle V (y V) := funext fun W => by
      by_cases e : W = V
      · subst e; simp
      · simp [e]
    exact ⟨e ▸ adelic_mul ay (isAdelicFamily_placeInclusionGL _), b * a, fun g hg => by rw [e, ← mul_assoc, hb _ (adelic_mul hg ay), ha g hg, mul_assoc]⟩

theorem exists_eigenform_projection (g0 : G0) (fs : CuspFormsFiniteSupport) (lv : MassLevelChange) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    (hN : 0 ≤ N) (h : IsCuspFormWithoutCentralCharacter N' φ) (hf : IsFiniteOrderCuspForm (N + N') f) {x} (ax : IsAdelicFamily x) (nx : φ x ≠ 0) (hχ : ∀ y, IsInPrincipalCongruenceLevel N y → ∃ a, ∀ g, IsAdelicFamily g → φ (g * y) = a * φ g) :
    ∃ F : Fam ka K k → Om, IsFiniteOrderCuspForm (N + N') F ∧ (∀ y a, IsInPrincipalCongruenceLevel N y → (∀ g, IsAdelicFamily g → φ (g * y) = a * φ g) → ∀ g, IsAdelicFamily g → a * F (g * y) = F g) ∧
      (∀ d, IsLeftRightInvariantOfLevel ⊤ N (φ * F) ∧ DegreeClassIntegral N d (φ * F) = DegreeClassIntegral (N + N') d (φ * f)) ∧ ∀ sq V A, (N + N') V = 0 → EigAt sq f V A →
      (∀ t : Kˣ, B.IsUnif V (t : K) → ∀ n, {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | Lo.Len V.1 t c.out n}.Finite) → EigAt sq F V A := by
  have := fr.2.2.1
  have le := adelicCongruenceSubgroup_add_le_and_relIndex_ne_zero (k := k) g0 fr hN h.1
  have h' : IsCuspFormWithoutCentralCharacter (N + N') φ := add_comm N N' ▸ cuspForm_level_add h hN
  have au := isLeftRightInvariantOfLevel_mul (isC0_au_top h') (au_top_of_isFiniteOrderCuspForm hf)
  have hs := finiteSupport_degree_part_cusp_mul g0 fs fr h au
  obtain ⟨g1, gc, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, -, gI⟩ := gN N hN
  obtain ⟨gJ', -, -, gI'⟩ := gN _ hf.1
  have fi := finite_cosets_out_mem_of_relIndex_ne_zero le.2
  have kc : ∀ c ∈ fi.toFinset, IsInPrincipalCongruenceLevel N c.out := fun c hc => (gJ _).1 (fi.mem_toFinset.1 hc)
  have ak : ∀ {M : B.HDiv ka K} {y : Fam ka K k}, IsInPrincipalCongruenceLevel M y → IsAdelicFamily y := fun a => ad_of_forall_mem_Kx fun V => (a V).1
  have ky : ∀ y, IsInPrincipalCongruenceLevel N y → ∀ g, IsAdelicFamily g → φ (g * y) = φ (x * y) / φ x * φ g := fun y hy g hg => by
    obtain ⟨a, ha⟩ := hχ y hy
    rw [ha g hg, ha x ax, mul_div_cancel_right₀ _ nx]
  let F : Fam ka K k → Om := fun g => ∑ c ∈ fi.toFinset, φ (x * c.out) / φ x * f (g * c.out)
  have r : ∀ y a, IsInPrincipalCongruenceLevel N y → (∀ g, IsAdelicFamily g → φ (g * y) = a * φ g) → ∀ g, IsAdelicFamily g → a * F (g * y) = F g := fun y a hy ha g hg => by
    have iv : IsBiInvariant₂ ⊥ (AdelicCongruenceSubgroup k (N + N')) fun u => if IsAdelicFamily u then φ (x * u) / φ x * f (g * u) else 0 := fun u γ hγ w hw => by
      rw [Subgroup.mem_bot.1 hγ, one_mul]
      replace hw := (gJ' w).1 hw
      refine if_ctx_congr ((AdelicSubgroup ka K k).mul_mem_cancel_right (ak hw)) (fun a => ?_) fun _ => rfl
      rw [← mul_assoc, ← mul_assoc, h'.2.2.1 _ _ (adelic_mul ax a) hw, hf.2.2.1 _ _ (adelic_mul hg a) hw]
    have := heckeOperator_translate (p := y) (Y₀ := AdelicCongruenceSubgroup k N) (Y := AdelicCongruenceSubgroup k N) (fun y hy h hh => mul_mem hy (le.1 hh))
      (fun u => ((AdelicCongruenceSubgroup k N).mul_mem_cancel_left ((gJ y).2 hy)).symm) iv y
    rw [hecke_operator_eq_sum fi, hecke_operator_eq_sum fi, mul_inv_cancel] at this
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun c hc => ?_).trans (this.trans (Finset.sum_congr rfl fun c hc => ?_))
    · rw [if_pos (adelic_mul (ak hy) (ak (kc c hc))), ← mul_assoc x, ← mul_assoc g, ky _ (kc c hc) _ (adelic_mul ax (ak hy)), ha x ax]
      field_simp
    · rw [one_mul, if_pos (ak (kc c hc))]
  have l : ∀ g, IsAdelicFamily g → ∀ γ, F (cst γ * g) = F g := fun g hg γ =>
    Finset.sum_congr rfl fun c hc => by rw [mul_assoc, (isC0_of_isFiniteOrderCuspForm hf).2.1 _ (adelic_mul hg (ak (kc c hc)))]
  refine ⟨F, ⟨hf.1, l, fun g y hg hy => ?_, ?_, fun j a b g hg => ?_⟩, r, fun d => ?_, fun sq V A hV hE ht =>
    eigAt_sum_mul hE.1 _ _ _ (fun c hc => heckeEigenAt_translate_integral (isC0_of_isFiniteOrderCuspForm hf) hV hE fun W => (kc c hc W).1) ht⟩
  · simpa using r y 1 (kn_of_kn_add hN h.1 hy) (fun g hg => by rw [one_mul, h'.2.2.1 _ _ hg hy]) g hg
  · obtain ⟨M, hM, e⟩ := hf.2.2.2.1
    exact ⟨M, hM, fun g z hg hz cz => Finset.sum_congr rfl fun c hc => by rw [mul_assoc, e _ _ (adelic_mul hg (ak (kc c hc))) hz cz]⟩
  · choose! D hD using fun c (hc : c ∈ fi.toFinset) => hf.2.2.2.2 j a b _ (adelic_mul hg (ak (kc c hc)))
    obtain ⟨E, hE⟩ := (fi.toFinset.image D).bddBelow
    refine ⟨E, fun D' hD' R hR nu hn => ?_⟩
    simp only [F, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c hc => by
      rw [← Finset.mul_sum, hD c hc D' (hD'.trans (hE (Finset.mem_coe.2 (Finset.mem_image_of_mem D hc)))) R hR nu hn, mul_zero]
  · have a2 : IsLeftRightInvariantOfLevel ⊤ N (φ * F) := ⟨hN, fun g hg γ _ y hy => by
      have a := adelic_mul hg (ak hy)
      rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, h.2.1 _ a, l _ a, ← r y _ hy (ky y hy) g hg, ky y hy g hg]; ring⟩
    refine ⟨a2, ?_⟩
    rw [(gI d _ a2).2, (gI' d _ au).2, ← ((lv _ Om _ _ _ le.1 le.2 _).2 (hs d)).2]
    congr 1
    funext g
    rw [hecke_operator_eq_sum fi, cut]
    have e : ∀ c ∈ fi.toFinset, (IsAdelicFamily (g * c.out) ∧ IsDeg (g * c.out) d) ↔ (IsAdelicFamily g ∧ IsDeg g d) := fun c hc =>
      and_congr ((AdelicSubgroup ka K k).mul_mem_cancel_right (ak (kc c hc))) (by rw [isDeg_mul_of_mem_Kx g fun V => (kc c hc V).1])
    split_ifs with a
    · rw [Pi.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [cut, if_pos ((e c hc).2 a), Pi.mul_apply, ky _ (kc c hc) g a.1]; ring
    · exact (Finset.sum_eq_zero fun c hc => if_neg (mt (e c hc).1 a)).symm
end PadicSections.G.FunctionFieldLanglands.B2
