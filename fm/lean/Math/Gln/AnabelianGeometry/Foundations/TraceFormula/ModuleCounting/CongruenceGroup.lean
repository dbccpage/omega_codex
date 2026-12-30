import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelSum
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)} {Om : Type} [Field Om]

theorem congruence_inv {V : P ka K} {N} {g : GL (Fin k) K} (h : Cong V N g) : Cong V N g⁻¹ := by simpa using cong_mul_inv (B2.cong_one₂ V N) h
theorem congruence_mul {V : P ka K} {N} {g h : GL (Fin k) K} (a : Cong V N g) (b : Cong V N h) : Cong V N (g * h) := by simpa using cong_mul_inv a (congruence_inv b)

theorem doubleCoset_mk_eq_iff₂ {N : B.HDiv ka K} {g g' : Fam ka K k} : (Quot.mk _ g : Cls N k) = Quot.mk _ g' ↔ ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g' = cst γ * g * h := by
  refine Quot.eq.trans (Equivalence.eqvGen_iff ⟨fun g => ⟨1, 1, fun _ => B2.cong_one₂ _ _, by ext1; simp [cst]⟩, ?_, ?_⟩)
  · rintro _ _ ⟨γ, h, a, rfl⟩
    exact ⟨γ⁻¹, h⁻¹, fun V => congruence_inv (a V), by ext1; simp [cst, mul_assoc]⟩
  · rintro _ _ _ ⟨γ, h, a, rfl⟩ ⟨γ', h', a', rfl⟩
    exact ⟨γ' * γ, h * h', fun V => congruence_mul (a V) (a' V), by ext1; simp [cst, mul_assoc]⟩

theorem congr_scalar_iff_exists_congruence {V : P ka K} {t : K} (ht : B.IsUnif V t) {N E : ℤ} (hN : 1 ≤ N) {s : Kˣ} (hs : V.1.valuation (s : K) = V.1.valuation t ^ E)
    (y : Matrix (Fin k) (Fin k) K) : (∀ i j, V.1.valuation (y i j - (sc k s).val i j) ≤ V.1.valuation t ^ (E + N)) ↔ ∃ w, Cong V N w ∧ y = (sc k s * w).val := by
  have e : ∀ z : Matrix (Fin k) (Fin k) K, (∀ i j, V.1.valuation (((sc k s).val * z) i j - (sc k s).val i j) ≤ V.1.valuation t ^ (E + N)) ↔
      z - 1 ∈ BoundedValuationMatrices k V (V.1.valuation t ^ N) := fun z => forall₂_congr fun i j => by
    have : ((sc k s).val * z) i j - (sc k s).val i j = s * (z - 1) i j := by
      simp [sc, mul_sub, Matrix.one_apply, Matrix.diagonal_apply]
    rw [this, map_mul, hs, zpow_add₀ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht).ne', mul_le_mul_iff_right₀ (zpow_pos (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht) _)]
  constructor
  · intro h
    rw [← Units.mul_inv_cancel_left (sc k s) y] at h ⊢
    obtain ⟨w, a, b⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices ht hN ((e _).1 h)
    exact ⟨w, a, by rw [Units.val_mul, b, add_sub_cancel]⟩
  · rintro ⟨w, a, rfl⟩
    exact (e _).2 (a.2 t ht)

def IsIntegralCongruentScalar (T : Finset (P ka K)) (N' : B.HDiv X.kb X.L) (σ : G X k) (u : ExtendedMatrixFamily X k) : Prop :=
  (∀ V, ¬ liesOverSet X T V → IsIntegralMatrixAtPlace V (u V)) ∧ ∀ V, liesOverSet X T V → Cong V (N' V) (σ⁻¹ * u V)

theorem card_isIntegralCongruentScalar (H : PlacesAboveFinite X T) (hR : RiemannRochDualLattice) {s : X.Lˣ} {N' E K0 : B.HDiv X.kb X.L} {gen om} {d : ℤ} {b : ℕ} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData X.kb X.L gen K0 om)
    (hE : ∀ V t, B.IsUnif V t → if liesOverSet X T V then 1 ≤ N' V ∧ V.1.valuation (s : X.L) = V.1.valuation t ^ E V else N' V = 0 ∧ E V = 0)
    (hb : (b : ℤ) = k * (k * (1 - gen - E.deg - N'.deg) + d)) {g : ExtendedMatrixFamily X k} (hg : IsAdelicFamily g) (hd : IsDeg g d)
    (h0 : ∀ v : Fin k → X.L, (∀ i, (fun V => ((g V)⁻¹.val *ᵥ v) i) ∈ PadicSections.K.RrA (K0 + E + N')) → v = 0) :
    Nat.card {γ : G X k // IsIntegralCongruentScalar T N' (sc k s) (cst γ * g)} = Nat.card X.kb ^ b := by
  have := H.fin
  obtain ⟨ψ, fr⟩ := exists_isGlobalCharacterFrame H.F hW
  let r : Fin k → Fin k → P X.kb X.L → X.L := fun i j V => if liesOverSet X T V then (sc k s).val i j else 0
  choose n h1 h2 using fun i => hR _ _ _ gen K0 om ψ k fr g d (0 - (E + N')) (r i) hg hd
    (fun j => mem_rrAA_of_finite_nonintegral H.F _ (H.ft.subset fun V hV => by_contra fun c => hV (by simp only [r]; rw [if_neg (show ¬ liesOverSet X T V from c)]; exact zero_mem _)))
    (by simpa only [zero_sub, sub_neg_eq_add, ← add_assoc] using h0)
  have h3 : b = ∑ i, n i := by
    zify
    simp only [h1, hb, FunctionFieldLFunctionRoots.divisor_deg_sub₇, FunctionFieldLFunctionRoots.divisor_deg_add₇, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show B.HDiv.deg (0 : B.HDiv X.kb X.L) = 0 by simp [B.HDiv.deg]]
    ring
  have key : ∀ y : Matrix (Fin k) (Fin k) X.L, (∀ i j, (fun V => (y i ᵥ* (g V).val) j - r i j V) ∈ PadicSections.K.RrA (0 - (E + N'))) ↔
      (∀ V, ¬ liesOverSet X T V → ∀ i j, (y * (g V).val) i j ∈ V.1) ∧ ∀ V, liesOverSet X T V → ∃ w, Cong V (N' V) w ∧ y * (g V).val = (sc k s * w).val := fun y => by
    have e : ∀ V i j, (y i ᵥ* (g V).val) j = (y * (g V).val) i j := fun _ _ _ => rfl
    simp only [PadicSections.K.mem_repartitions_iff, e, zero_sub, Finsupp.neg_apply, neg_neg, Finsupp.add_apply, r]
    refine ⟨fun h => ⟨fun V hV i j => ?_, fun V hV => ?_⟩, fun h i j V t ht => ?_⟩
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
      have := hE V t ht
      rw [if_neg hV] at this
      simpa [hV, this, V.1.valuation_le_one_iff] using h i j V t ht
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
      have := hE V t ht
      rw [if_pos hV] at this
      exact (congr_scalar_iff_exists_congruence ht this.1 this.2 _).1 fun i j => by simpa only [if_pos hV] using h i j V t ht
    · have := hE V t ht
      split_ifs at this ⊢ with hV
      · exact (congr_scalar_iff_exists_congruence ht this.1 this.2 _).2 (h.2 V hV) i j
      · simpa [this, V.1.valuation_le_one_iff] using h.1 V hV i j
  have k2 : ∀ γ : G X k, IsIntegralCongruentScalar T N' (sc k s) (cst γ * g) ↔ ∀ i j, (fun V => (γ.val i ᵥ* (g V).val) j - r i j V) ∈ PadicSections.K.RrA (0 - (E + N')) := fun γ => by
    rw [key]
    refine and_congr Iff.rfl (forall₂_congr fun V _ => ⟨fun h => ⟨_, h, by rw [mul_inv_cancel_left]; rfl⟩, fun ⟨w, a, b⟩ => ?_⟩)
    rwa [show (cst γ * g : ExtendedMatrixFamily X k) V = sc k s * w from Units.ext b, inv_mul_cancel_left]
  rw [h3, ← Finset.prod_pow_eq_pow_sum, ← funext h2, ← Nat.card_pi]
  refine Nat.card_eq_of_bijective (fun γ i => ⟨γ.1.val i, (k2 _).1 γ.2 i⟩) ⟨fun a b e => ?_, fun y => ?_⟩
  · exact Subtype.ext (Units.ext (funext fun i => congrArg Subtype.val (congrFun e i)))
  · obtain ⟨V, hV⟩ := H.ex
    obtain ⟨w, -, e⟩ := ((key (Matrix.of fun i => (y i).1)).1 fun i => (y i).2).2 V hV
    have e2 : (sc k s * w * (g V)⁻¹).val = Matrix.of fun i => (y i).1 := by rw [Units.val_mul, ← e, Units.mul_inv_cancel_right]
    exact ⟨⟨sc k s * w * (g V)⁻¹, (k2 _).2 (by rw [e2]; exact fun i => (y i).2)⟩, funext fun i => Subtype.ext (congrFun e2 i)⟩

theorem io_sc_eq_sc_map (s : Kˣ) : io X (sc k s) = sc k (Units.map (algebraMap K X.L : K →* X.L) s) := by
  ext i j; simp [io, sc, Matrix.diagonal_apply, apply_ite]; tauto

theorem moduleCountFormula_of_riemannRochDualLattice : E0 → OrbitSumFubini → RiemannRochDualLattice → AdelicFamilyFactOverPlaceSet → ModuleCountFormula := by
  intro h _ hR _ ka K _ _ _ X Om _ _ k hX h1 T s N' E K0 gen om d b c F f hT hW hE hc hb hI hf h0
  have H := placesAboveFinite_of_nonempty h hX hT
  have := H.fin
  obtain ⟨a0, b0, c0⟩ := mo_iff_ad_and_eq_familyModule.1 (isModuleOfFamily_standardModule (k := k) H s)
  set g0 : ExtendedMatrixFamily X k := fun V => if liesOverSet X T V then io X (sc k s) else 1 with hg0
  have d0 : IsDeg g0 (k * E.deg) := ⟨(k : ℤ) • E, FunctionFieldLFunctionRoots.divisor_deg_zsmul₄ _ _, fun V t ht => by
    have := hE V t ht
    simp only [hg0]
    split_ifs at this ⊢
    · rw [io_sc_eq_sc_map]; simp [sc, this.2, mul_comm (k : ℤ), _root_.zpow_mul]
    · simp [this.2]⟩
  have dg : ∀ g M, IsModuleOfFamily X T s g M → M ≤ M0 X T k → (ix X T M (M0 X T k) = Nat.card X.kb ^ c ↔ IsDeg g d) := fun g M hM hl => by
    obtain ⟨a, b, rfl⟩ := mo_iff_ad_and_eq_familyModule.1 hM
    obtain ⟨e, he⟩ := exists_isDeg H.F (B2.adelic_mul (isAdelicFamily_inv₂ a0) a)
    have h2 := ix_familyModule_eq_card_pow_deg H a0 a (fun V hV => (b0 V hV).trans (b V hV).symm) (c0 ▸ hl) he
    have h3 := isDeg_mul d0 he
    rw [mul_inv_cancel_left] at h3
    rw [c0, h2.2, Nat.pow_right_inj Finite.one_lt_card]
    exact ⟨fun e => by convert h3; omega, fun e => by have := isDeg_unique H.F e h3; omega⟩
  have kn : ∀ u u' : ExtendedMatrixFamily X k, IsAdelicFamily u → IsAdelicFamily u' → IsIntegralCongruentScalar T N' (io X (sc k s)) u →
      (IsInPrincipalCongruenceLevel N' (u⁻¹ * u') ↔ IsIntegralCongruentScalar T N' (io X (sc k s)) u' ∧ FamilyModule T u = FamilyModule T u') := fun u u' a a' p => by
    rw [familyModule_eq_iff H a a']
    refine ⟨fun e => ⟨⟨fun V hV => ?_, fun V hV => ?_⟩, fun V _ => (e V).1⟩, fun e V => ?_⟩
    · simpa using isIntegralAtPlace_mul (p.1 V hV) (mem_kx_iff_isIntegralAtPlace.1 (e V).1).1
    · simpa [mul_assoc] using congruence_mul (p.2 V hV) (e V)
    by_cases hV : liesOverSet X T V
    · simpa [mul_assoc] using congruence_mul (congruence_inv (p.2 V hV)) (e.1.2 V hV)
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
      have := hE V t ht
      rw [if_neg hV] at this
      exact this.1 ▸ cong_zero_of_mem_Kx₂ (e.2 V hV)
  have gd : ∀ g M, IsModuleOfFamily X T s g M → (M ≤ M0 X T k ↔ IsIntegralCongruentScalar T N' (io X (sc k s)) g) := fun g M hM => by
    obtain ⟨a, b, rfl⟩ := mo_iff_ad_and_eq_familyModule.1 hM
    rw [c0, familyModule_le_iff H a0 a, IsIntegralCongruentScalar, and_iff_left fun V hV => by rw [b V hV, inv_mul_cancel]; exact B2.cong_one₂ _ _]
    exact forall₂_congr fun V hV => by rw [columnLattice_le_iff_isIntegralAtPlace]; simp [hg0, hV]
  have mv : ∀ (g : ExtendedMatrixFamily X k) γ w, IsInPrincipalCongruenceLevel N' w → IsAdelicFamily g ∧ IsDeg g d → IsAdelicFamily (cst γ * g * w) ∧ IsDeg (cst γ * g * w) d := fun g γ w a b =>
    ⟨B2.adelic_mul (B2.adelic_mul (isAdelicFamily_const H.F γ) b.1) (B2.ad_of_forall_mem_Kx fun V => (a V).1), by
      rw [B2.isDeg_mul_of_mem_Kx _ fun V => (a V).1]; simpa using isDeg_mul (isDeg_cst_zero H.F γ) b.2⟩
  have hfin := finite_submodules_of_index H a0 (pow_ne_zero c (Nat.card_pos (α := X.kb)).ne')
  rw [← c0] at hfin
  have hS := fun M => hfin.mem_toFinset (a := M)
  generalize hfin.toFinset = S at hS
  simp only [Set.mem_ofPred_eq] at hS
  choose! gm hgm using fun M (hM : M ∈ S) => (adelesAndModules_of_constantExtension h ka K X Om k hX h1 T s hT).2.1 M ((hS M).1 hM).1
    (((hS M).1 hM).2.trans_ne (pow_ne_zero c Nat.card_pos.ne'))
  have gm1 : ∀ M ∈ S, IsAdelicFamily (gm M) ∧ IsDeg (gm M) d := fun M hM => ⟨(hgm M hM).1, (dg _ _ (hgm M hM) ((hS M).1 hM).1).1 ((hS M).1 hM).2⟩
  have gm2 := fun M hM => (gd _ _ (hgm M hM)).1 ((hS M).1 hM).1
  have gm3 := fun M hM => (mo_iff_ad_and_eq_familyModule.1 (hgm M hM)).2.2
  let cl : AffineRingSubmodule X T k → Cls N' k := fun M => Quot.mk _ (gm M)
  simp only [← hS]
  rw [finsum_mem_finset_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := cl) fun M hM => Finset.mem_image_of_mem cl hM,
    ← finsum_eq_sum_of_support_subset (s := S.image cl) _ fun y hy => ?_, DegreeClassIntegral, mul_finsum]
  swap
  · obtain ⟨M, hM, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨M, Finset.mem_filter.1 hM⟩)
  refine finsum_congr fun y => ?_
  have hy := Quot.out_eq y
  generalize Quot.out y = g at hy
  subst hy
  set Y := S.filter fun M => cl M = Quot.mk _ g with hY
  rw [finsum_eq_if]
  split_ifs with hg
  swap
  · rw [mul_zero, Finset.sum_eq_zero fun M hM => (hg ?_).elim]
    obtain ⟨γ, w, a, e⟩ := doubleCoset_mk_eq_iff₂.1 (Finset.mem_filter.1 hM).2
    exact e ▸ mv _ γ w a (gm1 M (Finset.mem_filter.1 hM).1)
  have ac := fun γ => B2.adelic_mul (isAdelicFamily_const H.F γ) hg.1
  choose γ w hw e using fun M : Y => doubleCoset_mk_eq_iff₂.1 (Finset.mem_filter.1 M.2).2.symm
  have hYS : ∀ M : Y, M.1 ∈ S := fun M => (Finset.mem_filter.1 M.2).1
  rw [Finset.sum_congr rfl (g := fun _ => F g) fun M hM => by
    rw [← hf _ _ (hgm M (hYS ⟨M, hM⟩)), e ⟨M, hM⟩, (hI _ (ac _)).2 _ (hw _), (hI g hg.1).1], Finset.sum_const, nsmul_eq_mul]
  by_cases hF : F g = 0
  · simp [hF]
  have cnt := card_isIntegralCongruentScalar H hR (s := Units.map (algebraMap K X.L : K →* X.L) s) hW hE hb hg.1 hg.2 fun v => h0 g v hg.1 hg.2 hF
  rw [← io_sc_eq_sc_map] at cnt
  have k1 : ∀ (M : Y) a, IsInPrincipalCongruenceLevel N' (g⁻¹ * cst a * g) ↔ IsIntegralCongruentScalar T N' (io X (sc k s)) (cst (γ M * a) * g) ∧ M.1 = FamilyModule T (cst (γ M * a) * g) := fun M a => by
    have := kn _ _ (gm1 M (hYS M)).1 (ac (γ M * a)) (gm2 M (hYS M))
    rw [← gm3 M (hYS M), e] at this
    rw [← this]
    exact forall_congr' fun V => ⟨fun p => by simpa [cst, mul_assoc] using congruence_mul (congruence_inv (hw M V)) p,
      fun p => by simpa [cst, mul_assoc] using congruence_mul (hw M V) p⟩
  have k2 : Nat.card (Y × {a // IsInPrincipalCongruenceLevel N' (g⁻¹ * cst a * g)}) = Nat.card X.kb ^ b := by
    rw [← cnt]
    refine Nat.card_eq_of_bijective (fun p => ⟨γ p.1 * p.2.1, ((k1 _ _).1 p.2.2).1⟩) ⟨fun ⟨M, a⟩ ⟨M', a'⟩ e => ?_, fun ⟨δ, hδ⟩ => ?_⟩
    · have e' : γ M * a.1 = γ M' * a'.1 := congrArg Subtype.val e
      obtain rfl : M = M' := Subtype.ext (by rw [((k1 M _).1 a.2).2, ((k1 M' _).1 a'.2).2, e'])
      rw [Subtype.ext (mul_left_cancel e')]
    · have m1 : IsModuleOfFamily X T s (fun V => if liesOverSet X T V then io X (sc k s) else (cst δ * g : ExtendedMatrixFamily X k) V) (FamilyModule T (cst δ * g)) :=
        ⟨isAdelicFamily_ite H (ac δ) _, fun V hV => if_pos hV, fun v => forall₂_congr fun V hV => by simp only [if_neg hV]; rfl⟩
      have m2 := (gd _ _ m1).2 ⟨fun V hV => by simpa only [if_neg hV] using hδ.1 V hV, fun V hV => by
        simp only [if_pos hV, inv_mul_cancel]; exact B2.cong_one₂ _ _⟩
      have m3 := (mv g δ _ ((kn _ _ (ac δ) m1.1 hδ).2 ⟨(gd _ _ m1).1 m2, (mo_iff_ad_and_eq_familyModule.1 m1).2.2⟩) hg).2
      rw [mul_inv_cancel_left] at m3
      have m4 := (hS _).2 ⟨m2, (dg _ _ m1 m2).2 m3⟩
      let M : Y := ⟨_, Finset.mem_filter.2 ⟨m4, (doubleCoset_mk_eq_iff₂.2 ⟨δ, _, (kn _ _ (ac δ) (gm1 _ m4).1 hδ).2 ⟨gm2 _ m4, gm3 _ m4⟩, (mul_inv_cancel_left _ _).symm⟩).symm⟩⟩
      exact ⟨(M, ⟨(γ M)⁻¹ * δ, (k1 M _).2 (by rw [mul_inv_cancel_left]; exact ⟨hδ, rfl⟩)⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩
  rw [Nat.card_prod, Nat.card_eq_finsetCard] at k2
  have k3 := right_ne_zero_of_mul (k2.trans_ne (pow_ne_zero b Nat.card_pos.ne'))
  rw [← Nat.cast_pow, ← k2, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 k3)]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
