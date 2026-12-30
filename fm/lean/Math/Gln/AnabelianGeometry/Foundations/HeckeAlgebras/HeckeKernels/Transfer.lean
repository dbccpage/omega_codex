import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwoLegs
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem ringHom_comp_heckeOperator {R : Type} [Field R] (f : Om →+* R) (V : P ka K) (j : ℤ) (φ : Fam ka K k → Om) : f ∘ hk V j φ = hk V j (f ∘ φ) := by
  have e : ∀ j (c : GL (Fin k) K), f (fp V j c) = fp V j c := fun j c => by
    unfold fp; split_ifs <;> simp
  funext g
  refine (f.toAddMonoidHom.map_finsum_of_injective f.injective _).trans (finsum_congr fun c => (map_mul f _ _).trans (congrArg (· * _) ?_))
  unfold fj; split_ifs <;> exact e _ _

theorem heckeKernelTransfer_of_premises : E0 → ClosureApproximationDescent → FunctionFieldLFunctionRoots.WeilDifferentialExists → TwoPlaceOperatorRelation → H2 := by
  intro _ _ _ hE ka K _ _ _ X Om _ _ k hX _ V V' j j' φ
  have := hX.1
  refine ⟨finite_coset_support_fj hE hX.2.2.1 V j, fun c h ha => ⟨by simpa using fj_biinvariant ha (one_mem _), by simpa using fj_biinvariant (one_mem _) ha⟩, fun hφ hj hj' => ?_⟩
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := AlgebraicClosure Om) hX.2.2.1
  refine (algebraMap Om (AlgebraicClosure Om)).injective.comp_left ?_
  simp only [ringHom_comp_heckeOperator]
  exact (hE _ _ _ gen K0 om ψ k F V V' j j' _ fun g h a b => congrArg (algebraMap Om (AlgebraicClosure Om)) (hφ g h a b)).2.1 hj hj'

variable {X : Ce ka K}
theorem heckeOperator_comm_of_unramified [CharZero Om] (H : H2) (hX : X.IsValidConstantExtension) (h1 : 1 ≤ k) {N : B.HDiv X.kb X.L} {φ : ExtendedMatrixFamily X k → Om} (hφ : ∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → φ (g * h) = φ g)
    {V W j i u} (hV : N V = 0) (hW : N W = 0) (hj : j ≠ 0) (hi : i ≠ 0) (hu : IsAdelicFamily u) : hk V j (hk W i φ) u = hk W i (hk V j φ) u := by
  have e2 : ∀ V W i j, hk V j (hk W i φ) u = hk V j (hk W i fun g => if IsAdelicFamily g then φ g else 0) u := fun V W i j =>
    hk_congr_on_fj_support fun c _ => hk_congr_on_fj_support fun c _ => (if_pos (ad_mul (ad_mul hu (ad_single _ _)) (ad_single _ _))).symm
  rw [e2, e2, (H ka K X Om k hX h1 V W j i _).2.2 (fun g h h1 h2 => ?_) hj hi]
  simp only [ad_mul_iff (isAdelicFamily_of_mem_level h2)]
  split_ifs with e
  · refine hφ g h e fun U => ?_
    by_cases a : U = V
    · subst a; rw [hV]; exact h2 U
    by_cases b : U = W
    · subst b; rw [hW]; exact h2 U
    rw [h1 U a b]; exact cong_one _ _
  · rfl

theorem kernel_eq_hecke_of_support_at_place {N : B.HDiv ka K} {Ψ : Fam ka K k → Om} {V j u} (H : IsBiinvariant₂ N Ψ) (h : ∀ u, IsAdelicFamily u → Ψ u ≠ 0 → u V ∈ Kx k V) (hj : j ≠ 0) (hV : N V = 0) (hu : IsAdelicFamily u) :
    kr [(V, j)] Ψ u = hk V (-j) Ψ u := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (u V)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (u V)⁻¹
  rw [kr_cons_eq_finsum, hk, finsum_eq_single _ (u V : GL (Fin k) K ⧸ Kx k V) fun c e => by_contra fun z => e ?_,
    finsum_eq_single _ (((u V)⁻¹ : GL (Fin k) K) : GL (Fin k) K ⧸ Kx k V) fun c e => by_contra fun z => e ?_, ha, hb]
  · rw [Pi.mulSingle_mul, Pi.mulSingle_mul, _root_.mul_inv_rev, mul_assoc, ← mul_assoc u, kr,
      (H _ _ (isAdelicFamily_mulSingle_inv_mul hu _ _) (kn_inv (kn_mulSingle hV a.2))).1, (H _ _ (ad_mul hu (ad_single _ _)) (kn_mulSingle hV b.2)).2,
      ← one_mul (u V * _), ← one_mul (_⁻¹ * b.1), ← mul_assoc, ← mul_assoc, fj_biinvariant (one_mem _) a.2, fj_biinvariant (one_mem _) b.2, fj_neg_inv hj]
    congr 2
    funext W
    by_cases e : W = V
    · subst e; simp
    · simp [e]
  · rw [← c.out_eq', eq_comm, QuotientGroup.eq]
    simpa using h _ (ad_mul hu (ad_single _ _)) (right_ne_zero_of_mul z)
  · rw [← c.out_eq', QuotientGroup.eq]
    simpa using h _ (isAdelicFamily_mulSingle_inv_mul hu _ _) (right_ne_zero_of_mul z)

theorem kernelTransfer_of_heckeTransfer : E0 → ClosureApproximationDescent → DistinctLegsProduct → SupportedCharpolySet → H2 → K2 := by
  intro h hB _ hF H ka K _ _ _ X Om _ _ k hX h1 N N' T Φ Φx l u hP hΦ hl hu
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  have off : ∀ V, ¬ liesOverSet X T V → N' V = 0 := fun V e => by
    rw [hP _ V ((hb _ V).2 rfl)]; exact hΦ.2.1 _ fun a => e ⟨_, a, (hb _ V).2 rfl⟩
  have fin := fun V j => (H ka K X Om k hX h1 V V j j 0).1
  have k1 : IsInPrincipalCongruenceLevel N' (1 : ExtendedMatrixFamily X k) := fun _ => cong_one _ _
  have bi : ∀ l : List (P X.kb X.L × ℤ), (∀ a ∈ l, a.2 ≠ 0 ∧ ¬ liesOverSet X T a.1) → IsBiinvariant₂ N' (kr l Φ) := fun l hl => by
    induction l with
    | nil => exact fun u a hu ha => ⟨by simpa [kr] using productOfLocalFunctions_level_biinvariant h hB hX h1 hP hΦ hu ha k1, by simpa [kr] using productOfLocalFunctions_level_biinvariant h hB hX h1 hP hΦ hu k1 ha⟩
    | cons a l ih => exact biinvariant_kernel (ih fun b hb => hl b (by simp [hb])) (off _ (hl a (by simp)).2)
  have sw : ∀ l : List (P X.kb X.L × ℤ), (∀ a ∈ l, a.2 ≠ 0 ∧ ¬ liesOverSet X T a.1) → ∀ V j W i u, j ≠ 0 → i ≠ 0 → ¬ liesOverSet X T V → ¬ liesOverSet X T W → IsAdelicFamily u →
      kr ((V, j) :: (W, i) :: l) Φ u = kr ((W, i) :: (V, j) :: l) Φ u := fun l hl V j W i u hj hi hV hW hu => by
    have := heckeOperator_comm_of_unramified H hX h1 (φ := fun g => kr l Φ (g⁻¹ * u)) (fun g c hg hc => by
      rw [_root_.mul_inv_rev, mul_assoc]; exact (bi l hl _ _ (ad_mul (isAdelicFamily_inv₂ hg) hu) (kn_inv hc)).1) (off V hV) (off W hW) hj hi (isAdelicFamily_of_mem_level k1)
    simpa only [kr_cons_eq_finsum, hk, one_mul, _root_.mul_inv_rev, mul_assoc] using this
  refine ⟨fun c hc => bi l hl u c hu hc, fun l' p => ?_, fun V j hj hV => ?_, fun g hg => ?_⟩
  · induction p generalizing u with
    | nil => rfl
    | cons a _ ih =>
      rw [kr_cons_eq_finsum, kr_cons_eq_finsum]
      exact finsum_congr fun c => congrArg _ (ih _ (fun b hb => hl b (by simp [hb])) (isAdelicFamily_mulSingle_inv_mul hu _ _))
    | swap a c l => exact sw l (fun b hb => hl b (by simp [hb])) _ _ _ _ u (hl a (by simp)).1 (hl c (by simp)).1 (hl a (by simp)).2 (hl c (by simp)).2 hu
    | trans p _ i1 i2 => exact (i2 u (fun a ha => hl a (p.mem_iff.2 ha)) hu).trans (i1 u hl hu)
  · induction l generalizing u with
    | nil => exact kernel_eq_hecke_of_support_at_place (bi [] hl) (fun u hu z => (mem_kx_and_exists_cong_of_tn_ne_zero h hB hX h1 hΦ hu z).1 V hV) hj (off V hV) hu
    | cons a l ih =>
      have hl' := fun b (hb : b ∈ l) => hl b (by simp [hb])
      rw [sw l hl' V j a.1 a.2 u hj (hl a (by simp)).1 hV (hl a (by simp)).2 hu, kr_cons_eq_finsum,
        finsum_congr fun c => congrArg _ (ih _ hl' (isAdelicFamily_mulSingle_inv_mul hu _ _))]
      simp only [kr, hk, one_mul, mul_assoc]
      exact finsum_mul_finsum_mul_comm _ _ _ (fin _ _) (fin _ _)
  · induction l generalizing g with
    | nil => exact (hF ka K X Om k hX h1 N T Φ Φx hΦ).2 g u hg hu
    | cons a l ih =>
      refine ((fin a.1 a.2).biUnion fun c _ => ih (fun b hb => hl b (by simp [hb])) (g * Pi.mulSingle a.1 c.out) (ad_mul hg (ad_single _ _))).subset fun δ z => ?_
      obtain ⟨c, p, q⟩ := exists_fj_ne_zero_of_kr_cons_ne_zero z
      exact Set.mem_biUnion p (by simpa only [Set.mem_ofPred_eq, _root_.mul_inv_rev, mul_assoc] using q)

theorem heckeKernel_transfer_implications : E0 → ClosureApproximationDescent → (FunctionFieldLFunctionRoots.WeilDifferentialExists → TwoPlaceOperatorRelation → H2) ∧ (DistinctLegsProduct → SupportedCharpolySet → H2 → K2) := fun a b => ⟨heckeKernelTransfer_of_premises a b, kernelTransfer_of_heckeTransfer a b⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
