import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.ColengthOne
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)} {Om : Type} [Field Om]

theorem finsum_mul_finite_and_comm {A B : Type} (f : A → Om) (F : A → B → Om) (hf : {a | f a ≠ 0}.Finite) (hF : ∀ a, {b | F a b ≠ 0}.Finite) :
    {b | ∑ᶠ a, f a * F a b ≠ 0}.Finite ∧ ∑ᶠ b, ∑ᶠ a, f a * F a b = ∑ᶠ a, f a * ∑ᶠ b, F a b := by
  have e : ∀ y : A → Om, ∑ᶠ a, f a * y a = ∑ a ∈ hf.toFinset, f a * y a := fun y =>
    finsum_eq_sum_of_support_subset _ fun a ha => by simpa using left_ne_zero_of_mul ha
  simp only [e]
  refine ⟨(hf.biUnion fun a _ => hF a).subset fun b hb => ?_, ?_⟩
  · obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact Set.mem_biUnion (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  · rw [finsum_sum_comm _ _ fun a _ => (hF a).subset fun b hb => right_ne_zero_of_mul hb]
    simp only [mul_finsum]

theorem finsum_mul_finsum_mul_comm {A B : Type} (f : A → Om) (g : B → Om) (F : A → B → Om) (hf : {a | f a ≠ 0}.Finite) (hg : {b | g b ≠ 0}.Finite) :
    ∑ᶠ a, f a * ∑ᶠ b, g b * F a b = ∑ᶠ b, g b * ∑ᶠ a, f a * F a b := by
  rw [← (finsum_mul_finite_and_comm f _ hf fun a => hg.subset fun b hb => left_ne_zero_of_mul hb).2]
  simp only [mul_finsum, mul_left_comm]

theorem exists_isGlobalCharacterFrame [Finite ka] (hF : B.IsFunField ka K) {gen K0 om} (h : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) : ∃ ψ, IsGlobalCharacterFrame ka K ℂ gen K0 om ψ :=
  ⟨_, ‹_›, hF, inferInstance, inferInstance, h, AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive ka one_ne_zero⟩

theorem finite_cosets_ne_zero [Finite ka] (hF : B.IsFunField ka K) (hE : TwoPlaceOperatorRelation) (V : P ka K) {j : ℤ} (hj : j = 1 ∨ j = -1) :
    {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite := by
  obtain ⟨gen, K0, om, hW⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds ka K hF
  obtain ⟨ψ, h⟩ := exists_isGlobalCharacterFrame hF hW
  have := (hE ka K ℂ gen K0 om ψ k h V V j j 0 fun _ _ _ _ => rfl).1
  rcases hj with rfl | rfl <;> simpa [fj_neg_one_eq_fj_one_inv, hecke_one_eq_ite_colengthOne hF] using this

theorem kr_cons_eq_finsum (V : P ka K) (j l) (Φ : Fam ka K k → Om) (u) : kr ((V, j) :: l) Φ u =
    ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, fj V j c.out * kr l Φ ((Pi.mulSingle V c.out)⁻¹ * u) := by simp [kr, hk]

theorem eq_ite_prod_of_cong (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) {u} (hu : IsAdelicFamily u) (c : P ka K → G X k)
    (hc : ∀ x ∈ T, ∀ V, liesOverPlace₄ X x V → Cong V (N x) ((c x)⁻¹ * u V)) :
    Φ u = if ∀ V, ¬ liesOverSet X T V → u V ∈ Kx k V then ∏ x ∈ T, Φx x (c x) else 0 := by
  have h1 := fun V => ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  choose d hd using fun x => (hB ka K X ℚ k hX hk x (N x) (H.1 x)).2.1 u
  rw [H.2.2.2 u (fun x => if x ∈ T then c x else d x) hu fun x V hV => by split_ifs with e; exacts [hc x e V hV, hd x V hV]]
  refine if_congr ⟨fun e V hV => ?_, fun e x hx => ?_⟩ (Finset.prod_congr rfl fun x hx => by rw [if_pos hx]) rfl
  · obtain ⟨x, hx, -⟩ := h1 V
    have h2 : x ∉ T := fun c => hV ⟨x, c, hx⟩
    have := e x h2
    rw [if_neg h2] at this
    simpa using mul_mem (mem_level_zero_iff_forall_over.1 this V hx) (hd x V hx).1
  · rw [if_neg hx]
    refine mem_level_zero_iff_forall_over.2 fun V hV => ?_
    simpa using mul_mem (e V fun ⟨y, hy, hy'⟩ => hx ((h1 V).unique hy' hV ▸ hy)) (inv_mem (hd x V hV).1)

theorem kernel_singleton_eq_hecke (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (h1 : 1 ≤ k) {N} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) {V} (hV : ¬ liesOverSet X T V) {u} (hu : IsAdelicFamily u) :
    kr [(V, -1)] Φ u = hk V 1 Φ u := by
  choose d hd using fun x => (hB ka K X ℚ k hX h1 x (N x) (H.1 x)).2.1 u
  obtain ⟨y, hy⟩ : ∃ y, ∀ u', IsAdelicFamily u' → (∀ W ≠ V, u' W = u W) → Φ u' = if u' V ∈ Kx k V then y else 0 := by
    refine ⟨if ∀ W ≠ V, ¬ liesOverSet X T W → u W ∈ Kx k W then ∏ x ∈ T, Φx x (d x) else 0, fun u' a e => ?_⟩
    rw [eq_ite_prod_of_cong h hB hX h1 H a d fun x hx W hW => e W (by rintro rfl; exact hV ⟨x, hx, hW⟩) ▸ hd x W hW, ← ite_and]
    refine if_congr ⟨fun c => ⟨c V hV, fun W a b => e W a ▸ c W b⟩, fun c W b => ?_⟩ rfl rfl
    by_cases a : W = V
    · exact a ▸ c.1
    · exact e W a ▸ c.2 W a b
  have e1 : ∀ c, Φ ((Pi.mulSingle V c)⁻¹ * u) = if c⁻¹ * u V ∈ Kx k V then y else 0 := fun c => by
    rw [hy _ (B2.adelic_mul (isAdelicFamily_inv₂ (B2.adelic_mulSingle _ _)) hu) fun W e => by simp [e]]; simp
  have e2 : ∀ c, Φ (u * Pi.mulSingle V c) = if c⁻¹ * (u V)⁻¹ ∈ Kx k V then y else 0 := fun c => by
    rw [hy _ (B2.adelic_mul hu (B2.adelic_mulSingle _ _)) fun W e => by simp [e], ← _root_.mul_inv_rev]; simp only [inv_mem_iff]; simp
  simp only [kr, hk, one_mul, e1, e2, ← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [finsum_eq_single _ (u V : G X k ⧸ Kx k V) fun c e => by simp [e], finsum_eq_single _ (((u V)⁻¹ : G X k) : G X k ⧸ Kx k V) fun c e => by simp [e]]
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (u V)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (u V)⁻¹
  rw [if_pos rfl, if_pos rfl, ha, hb, fj_neg_one_eq_fj_one_inv, hecke_one_eq_ite_colengthOne hX.2.2.1, hecke_one_eq_ite_colengthOne hX.2.2.1, ← isColengthOne_mul_mul_iff a.2 b.2]
  simp

theorem kernel_foldr_hecke_eq_hecke [Finite ka] (hF : B.IsFunField ka K) (hE : TwoPlaceOperatorRelation) {Φ : Fam ka K k → Om} {V} (h : ∀ u, IsAdelicFamily u → kr [(V, -1)] Φ u = hk V 1 Φ u) (l : List (P ka K)) :
    ∀ u, IsAdelicFamily u → kr [(V, -1)] (l.foldr (hk · 1) Φ) u = hk V 1 (l.foldr (hk · 1) Φ) u := by
  induction l with
  | nil => exact h
  | cons W l ih =>
    intro u hu
    rw [List.foldr_cons]
    generalize l.foldr (hk · 1) Φ = Ψ at ih
    have e1 : kr [(V, -1)] (hk W 1 Ψ) u = hk W 1 (kr [(V, -1)] Ψ) u := by
      simp only [kr, hk, one_mul, mul_assoc]
      exact finsum_mul_finsum_mul_comm _ _ _ (finite_cosets_ne_zero hF hE V (Or.inr rfl)) (finite_cosets_ne_zero hF hE W (Or.inl rfl))
    have e2 : hk W 1 (kr [(V, -1)] Ψ) u = hk W 1 (hk V 1 Ψ) u :=
      finsum_congr fun c => by rw [ih _ (B2.adelic_mul hu (B2.adelic_mulSingle _ _))]
    rw [e1, e2]
    by_cases e : W = V
    · rw [e]
    simp only [hk]
    rw [finsum_mul_finsum_mul_comm _ _ _ (finite_cosets_ne_zero hF hE V (Or.inl rfl)) (finite_cosets_ne_zero hF hE W (Or.inl rfl))]
    simp only [mul_assoc, (Pi.mulSingle_commute e _ _).eq]

theorem kernel_map_eq_foldr_hecke [Finite ka] (hF : B.IsFunField ka K) (hE : TwoPlaceOperatorRelation) {Φ : Fam ka K k → Om} (l : List (P ka K))
    (h : ∀ V ∈ l, ∀ u, IsAdelicFamily u → kr [(V, -1)] Φ u = hk V 1 Φ u) : ∀ u, IsAdelicFamily u → kr (l.map (·, -1)) Φ u = l.foldr (hk · 1) Φ u := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons V l ih =>
    intro u hu
    rw [List.foldr_cons, ← kernel_foldr_hecke_eq_hecke hF hE (h V (by simp)) l u hu, List.map_cons, kr_cons_eq_finsum, kr_cons_eq_finsum]
    exact finsum_congr fun c => by rw [ih (fun W hW => h W (by simp [hW])) _ (B2.adelic_mul (isAdelicFamily_inv₂ (B2.adelic_mulSingle _ _)) hu)]; rfl

def IsKernelSumOfModules (T : Finset (P ka K)) (s : Kˣ) (Ψ : ExtendedMatrixFamily X k → Om) (w : AffineRingSubmodule X T k → AffineRingSubmodule X T k → Om) : Prop := ∀ g g' L L', IsModuleOfFamily X T s g L → IsModuleOfFamily X T s g' L' →
  {δ : G X k | Ψ (g⁻¹ * cst δ * g') ≠ 0}.Finite ∧ ∑ᶠ δ : G X k, Ψ (g⁻¹ * cst δ * g') = w L L'

theorem mo_mul_mulSingle {s g L V} (h : IsModuleOfFamily X T s g L) (hV : ¬ liesOverSet X T V) (c : G X k) : IsModuleOfFamily X T s (g * Pi.mulSingle V c) (FamilyModule T (g * Pi.mulSingle V c)) :=
  mo_iff_ad_and_eq_familyModule.2 ⟨B2.adelic_mul h.1 (B2.adelic_mulSingle _ _), fun W hW => by
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (by rintro rfl; exact hV hW), mul_one, h.2.1 W hW], rfl⟩

theorem kernelSum_of_colengthOne : E0 → ClosureApproximationDescent → TwoPlaceOperatorRelation → DistinctLegsProduct → SupportedCharpolySet → AdelicFamilyFactOverPlaceSet → ModuleHeckeComparison → ModuleSumComparisonFact := by
  intro h hB hE _ hP _ _ ka K _ _ _ X Om _ _ k hX h1 N T s up dn Φ Φx g g' L L' hT hΦ hl hg hg'
  have H := placesAboveFinite_of_nonempty h hX hT
  have := H.fin
  have ad : ∀ {g g' : ExtendedMatrixFamily X k} δ, IsAdelicFamily g → IsAdelicFamily g' → IsAdelicFamily (g⁻¹ * cst δ * g') := fun δ a b =>
    B2.adelic_mul (B2.adelic_mul (isAdelicFamily_inv₂ a) (isAdelicFamily_const H.F δ)) b
  have p0 : IsKernelSumOfModules T s Φ fun A A' => ∑ᶠ (δ : G X k) (_ : ∀ v : Fin k → X.L, δ.val *ᵥ v ∈ A ↔ v ∈ A'), ∏ x ∈ T, Φx x δ := fun g g' L L' hg hg' => by
    refine ⟨(hP ka K X Om k hX h1 N T Φ Φx hΦ).2 g g' hg.1 hg'.1, finsum_congr fun δ => ?_⟩
    obtain ⟨a, b, rfl⟩ := mo_iff_ad_and_eq_familyModule.1 hg
    obtain ⟨a', b', rfl⟩ := mo_iff_ad_and_eq_familyModule.1 hg'
    rw [finsum_eq_if, eq_ite_prod_of_cong h hB hX h1 hΦ (ad δ a a') (fun _ => δ) fun x hx V hV => ?_]
    · refine if_congr ?_ rfl rfl
      have e := familyModule_eq_iff H a (B2.adelic_mul (isAdelicFamily_const H.F δ) a')
      have e2 : ∀ v, δ.val *ᵥ v ∈ FamilyModule T (cst δ * g') ↔ v ∈ FamilyModule T g' := fun v => forall₂_congr fun V _ => mulVec_mem_columnLattice_mul_iff
      rw [mul_assoc]
      refine e.symm.trans ⟨fun c => c ▸ e2, fun c => Submodule.ext fun v => ?_⟩
      have : δ.val *ᵥ (δ⁻¹.val *ᵥ v) = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [← this, c, e2]
    · have e : io X (sc k s) = sc k (Units.map (algebraMap K X.L : K →* X.L) s) := by
        ext i j; simp [io, sc, Matrix.diagonal_apply, apply_ite]; tauto
      simp only [Pi.mul_apply, Pi.inv_apply, cst, b V ⟨x, hx, hV⟩, b' V ⟨x, hx, hV⟩, e]
      rw [mul_assoc, ← scalar_mul_comm_gl, inv_mul_cancel_left, inv_mul_cancel]
      exact B2.cong_one₂ _ _
  have p1 : ∀ (l : List (P X.kb X.L)) w, (∀ V ∈ l, V.deg = 1 ∧ ¬ liesOverSet X T V) → IsKernelSumOfModules T s Φ w →
      IsKernelSumOfModules T s (l.foldr (hk · 1) Φ) fun A L' => cn X T l L' (w A) := fun l w hl p => by
    induction l with
    | nil => exact p
    | cons V l ih =>
      have ih := ih fun W hW => hl W (by simp [hW])
      obtain ⟨v1, v2⟩ := hl V (by simp)
      intro g g' L L' hg hg'
      have := finsum_mul_finite_and_comm (Om := Om) _ _ (finite_cosets_ne_zero H.F hE V (Or.inl rfl)) fun c => (ih _ _ _ _ hg (mo_mul_mulSingle hg' v2 c.out)).1
      simp only [← mul_assoc] at this
      refine ⟨this.1, this.2.trans ?_⟩
      simp only [mul_assoc _ g']
      exact hk_one_eq_cn_singleton H v1 v2 (fun g' M hM => (ih _ _ _ _ hg hM).2) hg'
  have p2 : ∀ (l : List (P X.kb X.L)) w, (∀ V ∈ l, V.deg = 1 ∧ ¬ liesOverSet X T V) → IsKernelSumOfModules T s (kr (lgs [] dn) Φ) w →
      IsKernelSumOfModules T s (kr (lgs l dn) Φ) fun L L' => cn X T l L (w · L') := fun l w hl p => by
    induction l with
    | nil => exact p
    | cons V l ih =>
      have ih := ih fun W hW => hl W (by simp [hW])
      obtain ⟨v1, v2⟩ := hl V (by simp)
      intro g g' L L' hg hg'
      have := finsum_mul_finite_and_comm (Om := Om) _ _ (finite_cosets_ne_zero H.F hE V (Or.inl rfl)) fun c => (ih _ _ _ _ (mo_mul_mulSingle hg v2 c.out) hg').1
      simp only [show lgs (V :: l) dn = (V, 1) :: lgs l dn from rfl, kr_cons_eq_finsum, ← mul_assoc, ← _root_.mul_inv_rev]
      exact ⟨this.1, this.2.trans (hk_one_eq_cn_singleton H v1 v2 (fun g M hM => (ih _ _ _ _ hM hg').2) hg)⟩
  have q := p1 dn _ (fun V hV => hl V (by simp [hV])) p0
  have q2 : ∀ w, IsKernelSumOfModules T s (dn.foldr (hk · 1) Φ) w → IsKernelSumOfModules T s (kr (lgs [] dn) Φ) w := fun w q g g' L L' a b => by
    simp only [show lgs [] dn = dn.map (·, -1) from rfl,
      fun δ => kernel_map_eq_foldr_hecke H.F hE dn (fun V hV u hu => kernel_singleton_eq_hecke h hB hX h1 hΦ (hl V (by simp [hV])).2 hu) _ (ad δ a.1 b.1)]
    exact q g g' L L' a b
  exact (p2 up _ (fun V hV => hl V (by simp [hV])) (q2 _ q) g g' L L' hg hg').2
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
