import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.MirabolicInvariantTwist
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem whittaker_mirabolic_induction_step (w1 : W1) (wu : WhittakerFunctionUniqueness₂) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (ih : ∀ N (φ : Fam ka K (k + 1) → Om), IsMirabolicCuspidal₂ N φ → ∃ W, IsWhittakerFunction₂ om ψ φ W)
    {N} {φ : Fam ka K (k + 1 + 1) → Om} (hφ : IsMirabolicCuspidal₂ N φ) : ∃ φ₁ W : Fam ka K (k + 1 + 1) → Om, IsWhittakerFunction₂ om ψ φ W ∧ ∀ g, IsAdelicFamily g →
      (∃ N', IsMirabolicCuspidal₂ N' fun h : Fam ka K (k + 1) => φ₁ (bd h (1 : Fam ka K 1) * g)) ∧ (φ₁ g ≠ 0 → ∃ n : Fam ka K _, IsUnipotentTrivialColumns₃ (k + 1) n ∧ φ (n * g) ≠ 0) ∧
      IsWhittakerFunction₂ om ψ (fun h : Fam ka K (k + 1) => φ₁ (bd h (1 : Fam ka K 1) * g)) fun h => W (bd h (1 : Fam ka K 1) * g) := by
  obtain ⟨f, hf⟩ := w1 ka K Om gen K0 om ψ k fr N φ hφ
  have := fr.1
  have aC : ∀ {n} γ, IsAdelicFamily (cst γ : Fam ka K n) := fun γ => ConstantExtensionBaseChange.isAdelicFamily_const fr.2.1 γ
  have aB : ∀ {x : Fam ka K (k + 1)}, IsAdelicFamily x → IsAdelicFamily (bd x (1 : Fam ka K 1)) := fun p => isAdelicFamily_blockDiagonal_iff.2 ⟨p, aC 1⟩
  have mB : ∀ x y : Fam ka K (k + 1), bd (x * y) (1 : Fam ka K 1) = bd x 1 * bd y 1 := fun x y => by
    rw [← (blockDiagonal_properties_holds ka K Om gen K0 om ψ (k + 1) fr 1 _ _ _ _).1, one_mul]
  have b1 : bd (1 : Fam ka K (k + 1)) (1 : Fam ka K 1) = 1 := funext fun _ => blockUpperTriangularGL_one
  have k1 : ∀ {n} M, IsInPrincipalCongruenceLevel M (1 : Fam ka K n) := fun _ _ => cong_one₂ _ _
  have fc := fun γ u hu x hx => apply_lastColumnUnipotent_mul_eq_pr_mul fr (fun g hg => (hf g hg).2.1) γ (u := u) hu (x := x) hx
  have fP : ∀ g, IsAdelicFamily g → ∀ γ ∈ MirabolicSubgroup₃ k K, f (bd (cst γ) (1 : Fam ka K 1) * g) = f g := fun g hg γ hγ => by
    obtain ⟨M, hM⟩ := (hf g hg).1
    simpa only [mul_one, b1, one_mul] using hM.1.2 1 (aC 1) γ hγ 1 (k1 _)
  have fK : ∀ g, IsAdelicFamily g → ∀ κ, IsInPrincipalCongruenceLevel N κ → f (g * κ) = f g := fun g hg κ hκ => by
    have ag := adelic_mul hg (ad_of_kn hκ)
    have fin := (hf g hg).2.2.2.1.union (hf _ ag).2.2.2.1
    have ex : ∀ x, IsAdelicFamily x → {c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K | f (bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * x) ≠ 0} ⊆ fin.toFinset → ∀ u, AdV u →
        φ (LastColumnUnipotent u * x) = ∑ c ∈ fin.toFinset, pr om ψ (cV (Matrix.vecMul (LastRowVector k K) (Quotient.out c)⁻¹.val)) u * f (bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * x) :=
      fun x hx hs u hu => (hf _ (adelic_mul (uc_lastColumnUnipotent fr hu).1.1 hx)).2.2.2.2.trans ((finsum_congr fun c => fc _ u hu x hx).trans
        (finsum_eq_sum_of_support_subset _ fun c hc => hs (right_ne_zero_of_mul hc)))
    have key := coeff_eq_zero_of_sum_pr_cV_eq_zero fr vecMul_lastRowVector_coset_injective fin.toFinset (fun c => f (bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * (g * κ)) - f (bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * g))
      (fun u hu => by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← ex g hg (by simp) u hu, ← ex _ ag (by simp) u hu, ← hφ.1.2 _ (adelic_mul (uc_lastColumnUnipotent fr hu).1.1 hg) 1 (one_mem _) κ hκ,
          show (cst 1 : Fam ka K _) = 1 from rfl, one_mul, mul_assoc, sub_self]) (QuotientGroup.mk 1)
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (MirabolicSubgroup₃ k K) 1
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, hm, one_mul, fP _ hg _ (inv_mem m.2), fP _ ag _ (inv_mem m.2), sub_eq_zero] at key
    by_contra t
    refine t (key (by_contra fun s => ?_))
    simp only [not_or, not_not] at s
    exact t (s.2.trans s.1.symm)
  choose! X hX using fun g hg => (hf g hg).1.elim fun M hM => ih M _ hM
  let W : Fam ka K (k + 1 + 1) → Om := fun g => if IsAdelicFamily g then X g 1 else 0
  have w0 : ∀ g, IsAdelicFamily g → W g = X g 1 := fun g hg => if_pos hg
  have wX : ∀ g, IsAdelicFamily g → ∀ h, W (bd h (1 : Fam ka K 1) * g) = X g h := fun g hg h => by
    by_cases hh : IsAdelicFamily h
    · have a := adelic_mul (aB hh) hg
      simpa only [one_mul, ← w0 _ a] using isWh_eq_mul_of_eq_mul wu fr (hX _ a) ((wu ka K Om gen K0 om ψ k fr _ _ 0 0 (hX g hg)).2.2 h hh) 1
        (fun x _ => by rw [one_mul, mB, mul_assoc]) 1
    · rw [(hX g hg).2.1 h hh]
      exact if_neg fun e => hh (isAdelicFamily_blockDiagonal_iff.1 (by simpa using adelic_mul e (isAdelicFamily_inv hg))).1
  have wK : ∀ g, IsAdelicFamily g → ∀ κ, IsInPrincipalCongruenceLevel N κ → W (g * κ) = W g := fun g hg κ hκ => by
    have ag := adelic_mul hg (ad_of_kn hκ)
    rw [w0 _ ag, w0 _ hg, isWh_eq_mul_of_eq_mul wu fr (hX _ ag) (hX _ hg) 1 (fun x hx => by rw [one_mul, ← mul_assoc, fK _ (adelic_mul (aB hx) hg) _ hκ]) 1, one_mul]
  have wU : ∀ g, IsAdelicFamily g → ∀ m, IsUnipotentTrivialColumns₃ (k + 1) m → W (m * g) = psN om ψ m * W g := fun g hg m hm => by
    obtain ⟨τ, t1, t2, t3⟩ := exists_Pm_invariant_psN_conj_bd (om := om) (ψ := ψ) hm
    have a := adelic_mul hm.1.1 hg
    rw [w0 _ a, w0 _ hg, isWh_eq_mul_of_eq_mul wu fr (hX _ a) (isWh_mul_of_Pm_invariant (hX _ hg) t2) 1 (fun x hx => ?_) 1, one_mul, t1]
    obtain ⟨m', p, q, r⟩ := t3 x hx
    rw [one_mul, ← mul_assoc, r, mul_assoc, (hf _ (adelic_mul (aB hx) hg)).2.1 _ p, q]
  have wN : ∀ n g, Up n → IsAdelicFamily g → W (n * g) = psN om ψ n * W g := fun n g hn hg => by
    obtain ⟨m, c, p, q, r, s⟩ := exists_uc_mul_bd_psN_mul (om := om) (ψ := ψ) hn
    rw [s, r, mul_assoc, wU _ (adelic_mul (aB q.1) hg) _ p, wX _ hg, w0 _ hg, mul_assoc, ← (hX g hg).1 c 1 q (aC 1), mul_one]
  refine ⟨f, W, ⟨wN, fun g hg => if_neg hg, fun g hg => ?_⟩, fun g hg => ⟨(hf g hg).1, (hf g hg).2.2.1, by simpa only [wX g hg] using hX g hg⟩⟩
  let G := fun c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K => bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * g
  have aG : ∀ c, IsAdelicFamily (G c) := fun c => adelic_mul (aB (aC _)) hg
  have e1 : ∀ c (y : GL (Fin (k + 1)) K), X (G c) (cst y⁻¹ * 1) = W (cst (BlockUpperTriangularGL (Quotient.out c * y)⁻¹ 0 (1 : GL (Fin 1) K)) * g) := fun c y => by
    rw [← wX _ (aG c), mul_one, ← mul_assoc, ← mB, mul_inv_rev]; rfl
  have e2 : ∀ x : GL (Fin (k + 1)) K, W (cst (Quotient.out (QuotientGroup.mk (BlockUpperTriangularGL x 0 (1 : GL (Fin 1) K)) : GL (Fin (k + 1 + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1 + 1) K))⁻¹ * g) =
      W (cst (BlockUpperTriangularGL x⁻¹ 0 (1 : GL (Fin 1) K)) * g) := fun x => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (k + 1 + 1) K) (BlockUpperTriangularGL x 0 (1 : GL (Fin 1) K))
    have := wN (cst n.1⁻¹) _ ⟨aC _, fun _ => mem_unipotent_iff_upper.1 (inv_mem n.2)⟩ (adelic_mul (aC (BlockUpperTriangularGL x⁻¹ 0 (1 : GL (Fin 1) K))) hg)
    rw [show psN om ψ (cst n.1⁻¹) = 1 from (congrArg ψ (fr.2.2.2.2.1.2.2.2.2.1 (∑ i : Fin (k + 1), n.1⁻¹.val i.castSucc i.succ))).trans ψ.map_zero_eq_one, one_mul] at this
    rw [← this, hn, mul_inv_rev, blockUpperTriangularGL_inv, Matrix.mul_zero, Matrix.zero_mul, neg_zero, inv_one, ← mul_assoc]; rfl
  obtain ⟨N', l, -, hN⟩ := exists_level_conj_mem (FunctionFieldLFunctionRoots.base_holds ka K fr.2.1) hφ.1.1 hg
  have fin : {p : (GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K) × (GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) | IsMirabolicMatrix (Quotient.out p.2) ∧ X (G p.1) (cst (Quotient.out p.2)⁻¹ * 1) ≠ 0}.Finite := by
    refine (((finite_setOf_pr_cV_eq_one fr (-N')).preimage vecMul_lastRowVector_coset_injective.injOn).biUnion fun c _ => ((hX _ (aG c)).2.2 1 (aC 1)).1.image (Prod.mk c)).subset
      fun p hp => Set.mem_biUnion (x := p.1) (fun a ha => ?_) ⟨p.2, hp, rfl⟩
    have z := hp.2
    rw [e1] at z
    have q := apply_lastColumnUnipotent_mul_eq_pr_mul fr wU (Quotient.out p.1 * Quotient.out p.2)⁻¹ (adV_of_inV ha) hg
    have r : IsInPrincipalCongruenceLevel N' (LastColumnUnipotent a) := by
      rw [lastColumnUnipotent_eq_uj_succ]; exact kn_uj_of_inV_neg (hφ.1.1.trans l) fr.2.2.2.2.1.2.2.1 fun _ => ha _
    rw [show LastColumnUnipotent a * g = g * (g⁻¹ * LastColumnUnipotent a * g) by group, ← mul_assoc, wK _ (adelic_mul (aC _) hg) _ (hN _ r)] at q
    have := mul_right_cancel₀ z (q.symm.trans (one_mul _).symm)
    rwa [mul_inv_rev, Units.val_mul, ← Matrix.vecMul_vecMul, (mem_mirabolicSubgroup_iff _).1 (pm_eq_mirabolicSubgroup.le (inv_mem (mir_iff_mem_Pm.1 hp.1)))] at this
  refine ⟨(fin.image _).subset fun d hd => (bijOn_mir_cosets_blockUpperTriangularGL.surjOn hd.1).imp fun p hp => ⟨⟨hp.1, ?_⟩, hp.2⟩, ?_⟩
  · obtain ⟨-, rfl⟩ := hp
    rw [e1, ← e2]; exact hd.2
  · refine Eq.trans ?_ (finsum_mem_eq_of_bijOn (f := fun p => X (G p.1) (cst (Quotient.out p.2)⁻¹ * 1)) _ bijOn_mir_cosets_blockUpperTriangularGL fun p _ => by rw [e1, e2])
    rw [(hf g hg).2.2.2.2, finsum_curry _ (fin.subset fun p hp => by
      simp only [Function.mem_support, finsum_eq_if] at hp; exact ite_ne_right_iff.1 hp)]
    refine finsum_congr fun c => Eq.trans ?_ ((hX _ (aG c)).2.2 1 (aC 1)).2
    simp only [b1, one_mul, G]

theorem mirabolicWhittakerExistence_of_uniqueness : W1 → WhittakerFunctionUniqueness₂ → MirabolicWhittakerExistence := by
  intro w1 wu ka K Om _ _ _ _ gen K0 om ψ k fr
  induction k with
  | succ k ih => exact fun N φ h => (whittaker_mirabolic_induction_step w1 wu fr ih h).elim fun _ ⟨W, hW⟩ => ⟨W, hW.1⟩
  | zero =>
    intro N φ _
    have m : ∀ γ : GL (Fin (0 + 1)) K, IsMirabolicMatrix γ → γ = 1 := fun γ h => by
      ext a b
      rw [Subsingleton.elim (α := Fin 1) a 0, Subsingleton.elim (α := Fin 1) b 0]; exact h 0
    have s : ∀ c : GL (Fin (0 + 1)) K ⧸ UpperUnitriangularSubgroup₂ (0 + 1) K, IsMirabolicMatrix (Quotient.out c) → c = QuotientGroup.mk 1 := fun c h => by
      rw [← m _ h, QuotientGroup.out_eq']
    refine ⟨fun g => if IsAdelicFamily g then φ g else 0, fun n g hn _ => ?_, fun g hg => if_neg hg, fun g hg => ⟨(Set.finite_singleton _).subset fun c hc => s c hc.1, ?_⟩⟩
    · obtain rfl : n = 1 := funext fun V => m _ (mir_iff_mem_Pm.2 (Nk_succ_le_Pm (mem_unipotent_iff_upper.2 (hn.2 V))))
      rw [show psN om ψ (1 : Fam ka K (0 + 1)) = 1 from (congrArg ψ om.map_zero).trans ψ.map_zero_eq_one, one_mul, one_mul]
    · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (0 + 1) K) 1
      have t := mir_iff_mem_Pm.2 (Nk_succ_le_Pm n.2)
      simp only [finsum_eq_if]
      rw [finsum_eq_single _ _ fun c hc => if_neg fun h => hc (s c h), hn, one_mul, if_pos t, m _ t, inv_one,
        show (cst 1 : Fam ka K _) = 1 from rfl, one_mul, if_pos hg]
end PadicSections.G.FunctionFieldLanglands.B2
