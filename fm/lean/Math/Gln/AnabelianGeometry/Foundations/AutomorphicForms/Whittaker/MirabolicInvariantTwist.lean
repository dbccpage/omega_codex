import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.ConstantTermVanishing
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.MirabolicSum
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.Part06
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part03
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part04
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part02
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem finite_setOf_pr_cV_eq_one (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {I : Type} [Fintype I] (D : B.HDiv ka K) :
    {y : I → K | ∀ a : PlaceIndexedVector ka K I, InV D a → pr om ψ (cV y) a = 1}.Finite := by
  obtain ⟨_, _, _, _, hW, hψ⟩ := fr
  have := (hW.1.1 (K0 - D)).1
  have : Finite (B.LSp (K0 - D)) := Module.finite_of_finite ka
  refine (Set.Finite.pi' fun _ : I => (Set.toFinite (B.LSp (K0 - D) : Set K))).subset fun y hy i => mem_riemannRochSpace_of_weilDifferential_eq_zero hW fun a ha => by_contra fun h => ?_
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  let x : PlaceIndexedVector ka K I := Pi.single i ((c / om (y i • a)) • a)
  have hx : InV D x := fun j => by
    by_cases e : j = i
    · subst e; simpa [x] using Submodule.smul_mem _ _ ha
    · simp [x, e]
  refine hc (Eq.trans ?_ (hy x hx))
  rw [pr_cV_eq_apply_sum, Finset.sum_eq_single i (fun j _ e => by simp [x, e]) (by simp)]
  simp only [x, Pi.single_eq_same]
  rw [smul_comm, map_smul, smul_eq_mul, div_mul_cancel₀ _ h]

theorem coeff_eq_zero_of_sum_pr_cV_eq_zero (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {I ι : Type} [Fintype I] {ρ : ι → I → K} (hρ : Function.Injective ρ) (s : Finset ι) (w : ι → Om)
    (h : ∀ u : PlaceIndexedVector ka K I, AdV u → ∑ c ∈ s, pr om ψ (cV (ρ c)) u * w c = 0) : ∀ c ∈ s, w c = 0 := fun c hc => by
  have F := adelicFourier_mean_holds ka K Om gen K0 om ψ 0 fr I
  have S : ∀ y : I → K, IsInvariantModDivisorAndRational (pr om ψ (cV y : PlaceIndexedVector ka K I)) := exists_hasDivisorLevel_pr_cV fr.2.2.2.2.1
  obtain ⟨p, q⟩ := average_finset_sum adelicFourier_mean_holds fr (fun d u => pr om ψ (cV (ρ d - ρ c) : PlaceIndexedVector ka K I) u * w d)
    (fun d => ((F _ (S _)).2.2.2.1 (fun _ => w d) 0 ⟨0, fun _ _ _ _ _ => rfl⟩).2.1) s
  rw [(F _ p).2.2.1 0 fun u hu => ?_] at q
  · simp only [average_mul_const₂ adelicFourier_mean_holds fr (S _), average_character_eq_ite fr, sub_eq_zero, hρ.eq_iff] at q
    simpa [hc] using q.symm
  · rw [← mul_zero (pr om ψ (cV (-ρ c)) u), ← h u hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [← mul_assoc, pr_cV_eq_apply_sum, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib, ← map_add, ← add_smul, Pi.neg_apply, Pi.sub_apply, neg_add_eq_sub]

theorem uc_lastColumnUnipotent (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {u : PlaceIndexedVector ka K (Fin (k + 1))} (h : AdV u) : IsUnipotentTrivialColumns₃ (k + 1) (LastColumnUnipotent u) := by
  have := fr.1
  rw [lastColumnUnipotent_eq_uj_succ]; exact uc_uj_of_ad (isAdelicFamily_unipotent_of_adelic (FunctionFieldLFunctionRoots.base_holds ka K fr.2.1) fun _ => h _)

theorem psN_lastColumnUnipotent {u : PlaceIndexedVector ka K (Fin (k + 1))} (h : IsUnipotentTrivialColumns₃ (k + 1) (LastColumnUnipotent u)) : psN om ψ (LastColumnUnipotent u) = pr om ψ (cV (LastRowVector k K)) u := by
  rw [unipotent_character_eq_pairing_lastRowVector h]
  congr 1
  funext i V
  simp [LastColumnUnipotent, LastColumnIndex, blockUpperTriangularGL_val]

theorem apply_lastColumnUnipotent_mul_eq_pr_mul (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {F : Fam ka K (k + 1 + 1) → Om} (hF : ∀ g, IsAdelicFamily g → ∀ n, IsUnipotentTrivialColumns₃ (k + 1) n → F (n * g) = psN om ψ n * F g)
    (γ : GL (Fin (k + 1)) K) {u : PlaceIndexedVector ka K (Fin (k + 1))} (hu : AdV u) {x} (hx : IsAdelicFamily x) :
    F (cst (BlockUpperTriangularGL γ 0 (1 : GL (Fin 1) K)) * (LastColumnUnipotent u * x)) =
      pr om ψ (cV (Matrix.vecMul (LastRowVector k K) γ.val)) u * F (cst (BlockUpperTriangularGL γ 0 (1 : GL (Fin 1) K)) * x) := by
  have := fr.1
  have a : AdV (fun i V => ∑ j, γ.val i j * u j V : PlaceIndexedVector ka K _) := fun i => by
    convert Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => Submodule.smul_mem _ (γ.val i j) (hu j) using 1
    funext V; simp
  have e := pr_neg_sum_mul_eq_pr_neg_vecMul (om := om) (ψ := ψ) (-LastRowVector k K) γ.val u
  rw [Matrix.neg_vecMul, neg_neg, neg_neg] at e
  rw [← mul_assoc, ← lastColumnUnipotent_mul_const_block, mul_assoc, hF _ (adelic_mul (ConstantExtensionBaseChange.isAdelicFamily_const fr.2.1 _) hx) _ (uc_lastColumnUnipotent fr a), psN_lastColumnUnipotent (uc_lastColumnUnipotent fr a), e]

theorem mir_iff_mem_Pm {γ : GL (Fin (k + 1)) K} : IsMirabolicMatrix γ ↔ γ ∈ MirabolicSubgroup₃ k K := by rw [pm_eq_mirabolicSubgroup, mir_iff_vecMul_lastRowVector, mem_mirabolicSubgroup_iff]
theorem Nk_succ_le_Pm : UpperUnitriangularSubgroup₂ (k + 1) K ≤ MirabolicSubgroup₃ k K := nk_le_mirabolicSubgroup.trans pm_eq_mirabolicSubgroup.ge
theorem mem_unipotent_iff_upper {γ : GL (Fin k) K} : γ ∈ UpperUnitriangularSubgroup₂ k K ↔ Lo.Up γ := by
  rw [unipotent_eq_partialUnipotentSubgroup_zero]; exact ⟨fun h a b => h a b (Nat.zero_le _), fun h a b _ => h a b⟩

theorem blockUpperTriangularGL_mem_Nk_iff {c : GL (Fin k) K} {u} : BlockUpperTriangularGL c u (1 : GL (Fin 1) K) ∈ UpperUnitriangularSubgroup₂ (k + 1) K ↔ c ∈ UpperUnitriangularSubgroup₂ k K := by
  simp only [mem_unipotent_iff_upper, Lo.Up, blockUpperTriangularGL_val, Fin.forall_fin_add, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  refine ⟨fun h a b t => ((h.1 a).1 b t).trans (if_congr (Fin.castAdd_injective _ _).eq_iff rfl rfl), fun h => ⟨fun a => ⟨fun b t =>
    (h a b t).trans (if_congr (Fin.castAdd_injective _ 1).eq_iff.symm rfl rfl), fun b t => ?_⟩, fun a => ⟨fun b _ => (if_neg fun t => ?_).symm, fun b _ => ?_⟩⟩⟩
  · have : k + b ≤ a := t
    omega
  · have : k + a = b := congrArg Fin.val t
    omega
  · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact (if_pos rfl).symm

theorem exists_eq_blockUpperTriangularGL_of_mir {T : GL (Fin (k + 1)) K} (h : IsMirabolicMatrix T) : ∃ c u, T = BlockUpperTriangularGL c u (1 : GL (Fin 1) K) := by
  set M := T.val.submatrix finSumFinEquiv finSumFinEquiv with hM
  have e : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 1 := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · rw [Subsingleton.elim i 0]; exact (h j.castSucc).trans (if_neg (Fin.castSucc_lt_last j).ne)
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact (h (Fin.last k)).trans (if_pos rfl)
  have d : M.toBlocks₁₁.det ≠ 0 := by
    have := T.det_ne_zero
    rwa [← Matrix.det_submatrix_equiv_self finSumFinEquiv, ← hM, e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at this
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, M.toBlocks₁₂, Units.ext ?_⟩
  rw [blockUpperTriangularGL_val]
  exact Eq.trans (by simp [hM]) (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) e)

theorem exists_uc_mul_bd_psN_mul {n : Fam ka K (k + 1 + 1)} (h : Up n) : ∃ (m : Fam ka K (k + 1 + 1)) (c : Fam ka K (k + 1)), IsUnipotentTrivialColumns₃ (k + 1) m ∧ Up c ∧
    n = m * bd c (1 : Fam ka K 1) ∧ psN om ψ n = psN om ψ m * psN om ψ c := by
  choose c u e using fun V => exists_eq_blockUpperTriangularGL_of_mir (mir_iff_mem_Pm.2 (Nk_succ_le_Pm (mem_unipotent_iff_upper.2 (h.2 V))))
  have hm : IsUnipotentTrivialColumns₃ (k + 1) (LastColumnUnipotent fun i V => u V i 0) := by
    have : IsAdelicFamily (LastColumnUnipotent fun i V => u V i 0) := h.1.subset fun V p q => p ((blockUpperTriangularGL_mem_kg_iff (O := V.1)).2
      ⟨one_mem _, fun i _ => ((blockUpperTriangularGL_mem_kg_iff (O := V.1)).1 (e V ▸ q)).2.1 i 0, one_mem _⟩)
    rw [lastColumnUnipotent_eq_uj_succ] at this ⊢
    exact uc_uj_of_ad this
  refine ⟨_, c, hm, ⟨h.1.subset fun V p q => p ((blockUpperTriangularGL_mem_kg_iff (O := V.1)).1 (e V ▸ q)).1, fun V => mem_unipotent_iff_upper.1 (blockUpperTriangularGL_mem_Nk_iff.1 (e V ▸ mem_unipotent_iff_upper.2 (h.2 V)))⟩, funext fun V => ?_, ?_⟩
  · rw [e, Pi.mul_apply, blockDiagonal_apply_place, LastColumnUnipotent, blockUpperTriangularGL_mul]
    congr 1
    · simp
    · ext i j; simp [Subsingleton.elim j 0]
    · simp
  · rw [psN_lastColumnUnipotent hm, psN, pr, psN, ← AddChar.map_add_eq_mul, ← map_add]
    congr 2
    funext V
    rw [Fin.sum_univ_castSucc, add_comm, e, blockUpperTriangularGL_val, Pi.add_apply]
    congr 1
    · rw [show (Fin.last k).succ = Fin.natAdd (k + 1) (0 : Fin 1) from rfl, Fin.castSucc]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      simp [cV, LastRowVector, Pi.single_apply]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show i.castSucc.succ = Fin.castAdd 1 i.succ from rfl, show i.castSucc.castSucc = Fin.castAdd 1 i.castSucc from rfl]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

theorem bijOn_mir_cosets_blockUpperTriangularGL : Set.BijOn (fun p : (GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K) × (GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) =>
    (QuotientGroup.mk (BlockUpperTriangularGL (Quotient.out p.1 * Quotient.out p.2) 0 (1 : GL (Fin 1) K)) : GL (Fin (k + 1 + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1 + 1) K))
    {p | IsMirabolicMatrix (Quotient.out p.2)} {c | IsMirabolicMatrix (Quotient.out c)} := by
  refine ⟨fun p _ => ?_, fun p hp q hq e => ?_, fun d hd => ?_⟩
  · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (k + 1 + 1) K) (BlockUpperTriangularGL (Quotient.out p.1 * Quotient.out p.2) 0 (1 : GL (Fin 1) K))
    exact mir_iff_mem_Pm.2 (hn ▸ mul_mem (blockUpperTriangularGL_zero_one_mem_pm _) (Nk_succ_le_Pm n.2))
  · have e := QuotientGroup.eq.1 e
    rw [blockUpperTriangularGL_inv, blockUpperTriangularGL_mul, inv_mul_cancel, blockUpperTriangularGL_mem_Nk_iff] at e
    have e1 : p.1 = q.1 := by
      rw [← QuotientGroup.out_eq' p.1, ← QuotientGroup.out_eq' q.1, QuotientGroup.eq]
      convert mul_mem (mul_mem (mir_iff_mem_Pm.1 hp) (Nk_succ_le_Pm e)) (inv_mem (mir_iff_mem_Pm.1 hq)) using 1
      group
    refine Prod.ext e1 ?_
    rw [← QuotientGroup.out_eq' p.2, ← QuotientGroup.out_eq' q.2, QuotientGroup.eq]
    convert e using 1
    rw [e1]; group
  · obtain ⟨x, u, e⟩ := exists_eq_blockUpperTriangularGL_of_mir hd
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (MirabolicSubgroup₃ k K) x
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (k + 1) K) m.1⁻¹
    refine ⟨(QuotientGroup.mk x, QuotientGroup.mk m.1⁻¹), mir_iff_mem_Pm.2 (hn ▸ mul_mem (inv_mem m.2) (Nk_succ_le_Pm n.2)), ?_⟩
    beta_reduce
    rw [← QuotientGroup.out_eq' d, QuotientGroup.eq, e, hm, hn, blockUpperTriangularGL_inv, blockUpperTriangularGL_mul, inv_mul_cancel, blockUpperTriangularGL_mem_Nk_iff]
    convert inv_mem n.2 using 1
    group

theorem vecMul_lastRowVector_coset_injective : Function.Injective fun c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K => Matrix.vecMul (LastRowVector k K) (Quotient.out c)⁻¹.val := fun c c' e => by
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
  refine pm_eq_mirabolicSubgroup.ge ?_
  rw [mem_mirabolicSubgroup_iff, Units.val_mul, ← Matrix.vecMul_vecMul]
  exact (congrArg (Matrix.vecMul · _) e).trans (vecMul_vecMul_inv_cancel _ (Quotient.out c')⁻¹)

theorem isWh_eq_mul_of_eq_mul (wu : WhittakerFunctionUniqueness₂) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {φ W φ' W' : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) (h' : IsWhittakerFunction₂ om ψ φ' W') (c : Om)
    (e : ∀ g, IsAdelicFamily g → φ g = c * φ' g) (g) : W g = c * W' g := by
  have U := wu ka K Om gen K0 om ψ k fr
  have := congrFun ((U _ _ φ W ((U _ _ _ _ h').2.1 (-c) h)).1 fun g hg => by simp [e g hg]) g
  simpa [neg_add_eq_zero, eq_comm] using this

theorem exists_Pm_invariant_psN_conj_bd {m : Fam ka K (k + 1 + 1)} (h : IsUnipotentTrivialColumns₃ (k + 1) m) : ∃ τ : Fam ka K (k + 1) → Om, τ 1 = psN om ψ m ∧ (∀ p x, (∀ V, p V ∈ MirabolicSubgroup₃ k K) → τ (p * x) = τ x) ∧
    ∀ x, IsAdelicFamily x → ∃ m', IsUnipotentTrivialColumns₃ (k + 1) m' ∧ psN om ψ m' = τ x ∧ bd x (1 : Fam ka K 1) * m = m' * bd x (1 : Fam ka K 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = LastColumnUnipotent u := ⟨_, (eq_uj_of_uc h le_rfl).trans (uj_eq_lastColumnUnipotent _)⟩
  refine ⟨fun x => ψ (om fun V => Matrix.vecMul (LastRowVector k K) (x V).val ⬝ᵥ fun j => u j V), ?_, fun p x hp => ?_, fun x hx => ?_⟩
  · simp only [psN_lastColumnUnipotent h, Pi.one_apply, Units.val_one, Matrix.vecMul_one]; rfl
  · simp only [Pi.mul_apply, Units.val_mul, ← Matrix.vecMul_vecMul, fun V => (mem_mirabolicSubgroup_iff _).1 (pm_eq_mirabolicSubgroup.le (hp V))]
  · have e : bd x (1 : Fam ka K 1) * LastColumnUnipotent u = LastColumnUnipotent (mv (fun V => (x V).val) u) * bd x (1 : Fam ka K 1) := by
      funext V
      simp only [Pi.mul_apply, LastColumnUnipotent, blockDiagonal_apply_place, blockUpperTriangularGL_mul, Pi.one_apply]
      congr 1
      · simp
      · simp only [Units.val_one, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero]
        ext; simp [Matrix.mul_apply, mv]
    have a : IsAdelicFamily (bd x (1 : Fam ka K 1)) := isAdelicFamily_blockDiagonal_iff.2 ⟨hx, Set.finite_empty.subset fun V p => p (one_mem _)⟩
    have b := adelic_mul (adelic_mul a h.1.1) (isAdelicFamily_inv a)
    rw [e, mul_inv_cancel_right, lastColumnUnipotent_eq_uj_succ] at b
    have c := uc_uj_of_ad b
    rw [← lastColumnUnipotent_eq_uj_succ] at c
    refine ⟨_, c, ?_, e⟩
    simp only [psN_lastColumnUnipotent c, ← Matrix.dotProduct_mulVec]; rfl

theorem isWh_mul_of_Pm_invariant {φ W τ : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ om ψ φ W) (t : ∀ p x, (∀ V, p V ∈ MirabolicSubgroup₃ k K) → τ (p * x) = τ x) :
    IsWhittakerFunction₂ om ψ (fun x => τ x * φ x) fun x => τ x * W x := by
  refine ⟨fun n g hn hg => ?_, fun g hg => ?_, fun g hg => ⟨(h.2.2 g hg).1.subset fun c hc => ⟨hc.1, right_ne_zero_of_mul hc.2⟩, ?_⟩⟩ <;> beta_reduce
  · rw [h.1 n g hn hg, t _ _ fun V => Nk_succ_le_Pm (mem_unipotent_iff_upper.2 (hn.2 V)), mul_left_comm]
  · rw [h.2.1 g hg, mul_zero]
  · rw [(h.2.2 g hg).2, ← smul_eq_mul, smul_finsum]
    refine finsum_congr fun c => ?_
    rw [smul_finsum]
    exact finsum_congr fun hc => by rw [t (cst _) _ fun _ => inv_mem (mir_iff_mem_Pm.1 hc), smul_eq_mul]
end PadicSections.G.FunctionFieldLanglands.B2
