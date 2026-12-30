import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.UnipotentCovering
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.LevelSubgroups
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k j : ℕ}

theorem finite_doubleCoset_subgroupOf_of_finite_cover {G : Type} [Group G] (Γ J H : Subgroup G) {Y : Set G} (hY : Y.Finite)
    (h : ∀ n ∈ H, ∃ γ ∈ Γ, γ ∈ H ∧ ∃ y ∈ Y, y⁻¹ * (γ * n) ∈ J) : Finite (DoubleCosetMass.DoubleCosetQuotient₃ (Γ.subgroupOf H) (J.subgroupOf H)) := by
  choose γ h1 h2 y h3 h4 using fun n : H => h n n.2
  haveI := hY.to_subtype
  refine Finite.of_injective (fun c => (⟨y (Quot.out c), h3 _⟩ : Y)) fun c c' e => ?_
  have e' : y (Quot.out c) = y (Quot.out c') := congrArg Subtype.val e
  rw [← Quot.out_eq c, ← Quot.out_eq c']
  generalize Quot.out c = a at e'
  generalize Quot.out c' = b at e'
  refine Quot.sound ⟨⟨_, h2 b⟩⁻¹ * ⟨_, h2 a⟩, Subgroup.mem_subgroupOf.2 (mul_mem (inv_mem (h1 b)) (h1 a)),
    (⟨_, h2 a⟩ * a)⁻¹ * (⟨_, h2 b⟩ * b), Subgroup.mem_subgroupOf.2 ?_, by group⟩
  have := mul_mem (inv_mem (h4 a)) (h4 b)
  rw [e'] at this
  simpa [mul_assoc] using this

theorem mem_Nk_iff_up {x : GL (Fin k) K} : x ∈ UpperUnitriangularSubgroup₂ k K ↔ Lo.Up x := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  rw [unipotent_eq_partialUnipotentSubgroup_zero] at h
  exact fun a b q => h a b (Nat.zero_le _) q

theorem upperUnipotent_mul {x y : Fam ka K k} (hx : Up x) (hy : Up y) : Up (x * y) :=
  ⟨isAdelicFamily_mul hx.1 hy.1, fun V => upperUnipotent_mul₃ (hx.2 V) (hy.2 V)⟩
theorem upperUnipotent_inv {x : Fam ka K k} (hx : Up x) : Up x⁻¹ :=
  ⟨adelic_inv hx.1, fun V => mem_Nk_iff_up.1 (inv_mem (mem_Nk_iff_up.2 (hx.2 V)))⟩

theorem uc_entry_eq_ite_of_lt {x : Fam ka K k} (hx : IsUnipotentTrivialColumns₃ j x) (V) (a b : Fin k) (hb : (b : ℕ) < j) : (x V).val a b = if a = b then 1 else 0 := by
  by_cases q : a = b
  · exact hx.1.2 V a b q.ge
  · simp [q, hx.2 V a b q hb]

theorem mul_unipotent_column_apply {y : Fam ka K k} (hy : IsUnipotentTrivialColumns₃ j y) (x : GL (Fin k) K) (V) (a b : Fin k) (hb : (b : ℕ) < j) : (x * y V).val a b = x.val a b := by
  simp [Matrix.mul_apply, uc_entry_eq_ite_of_lt hy V _ b hb]

theorem unipotent_mul_upper_apply {x : Fam ka K k} (hx : IsUnipotentTrivialColumns₃ j x) {w : GL (Fin k) K} (hw : Lo.Up w) (V) (a b : Fin k) (hb : (b : ℕ) < j) :
    (x V * w).val a b = w.val a b := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a, hx.1.2 V a a le_rfl]
  · simp
  · intro c _ hc
    rcases le_or_gt c b with r | r
    · rw [hx.2 V a c hc.symm (lt_of_le_of_lt r hb), zero_mul]
    · simp [hw c b r.le, r.ne']
  · simp

theorem superdiagonal_mul_of_unipotent {x y : GL (Fin (k + 1)) K} (hx : Lo.Up x) (hy : Lo.Up y) (i : Fin k) :
    (x * y).val i.castSucc i.succ = x.val i.castSucc i.succ + y.val i.castSucc i.succ := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i.succ i.castSucc Fin.castSucc_lt_succ.ne', hx _ _ le_rfl, hy _ _ le_rfl]
  · simp
  · intro c _ hc
    rcases le_or_gt c i.castSucc with r | r
    · simp [hx _ c r, hc.2.symm]
    · simp [hy c _ (Fin.castSucc_lt_iff_succ_le.1 r), hc.1]
  · simp
  · simp

theorem exists_block_row_vecMul_mem_adeleLattice {E : B.HDiv ka K} (hE : ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ f : K, ξ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA E)
    {n : Fam ka K k} (hn : Up n) (j : ℕ) (a : Fin k) (m : ℕ) : ∃ y : Fin k → K, (∀ b, b ≤ a ∨ (b : ℕ) < j → y b = if a = b then 1 else 0) ∧
      ∀ b : Fin k, a < b → j ≤ b → (b : ℕ) < m → (fun V => ∑ l, y l * (n V).val l b) ∈ PadicSections.K.RrA E := by
  induction m with
  | zero => exact ⟨fun b => if a = b then 1 else 0, fun _ _ => rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨y, h1, h2⟩ := ih
    by_cases q : (a : ℕ) < m ∧ m < k ∧ j ≤ m
    · let c : Fin k := ⟨m, q.2.1⟩
      have hac : a < c := q.1
      obtain ⟨f, hf⟩ := hE _ (Submodule.sum_mem _ (t := Finset.univ) fun l _ => Submodule.smul_mem _ (y l) (entry_mem_adeles_of_isAdelicFamily hn.1 l c))
      refine ⟨fun l => y l - if l = c then f else 0, fun b hb => ?_, fun b hb hj hm => ?_⟩
      · have : b < c := hb.elim (fun h => h.trans_lt hac) fun h => h.trans_le q.2.2
        simp [this.ne, h1 b hb]
      · have hbc : b ≤ c := Nat.lt_succ_iff.1 hm
        have e : ∀ V, (n V).val c b = if c = b then 1 else 0 := fun V => hn.2 V c b hbc
        rcases hbc.eq_or_lt with r | r
        · subst r
          convert hf using 1
          funext V
          simp [sub_mul, e, PadicSections.K.PrincipalRepartition]
        · convert h2 b hb hj r using 1
          funext V
          simp [sub_mul, e, r.ne']
    · refine ⟨y, h1, fun b hb hj hm => h2 b hb hj ?_⟩
      have : (a : ℕ) < b := hb
      have := b.2
      omega

theorem exists_block_unipotent_mul_mem_conj_maximalCompact {E : B.HDiv ka K} (h0 : 0 ≤ E) (hE : ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ f : K, ξ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA E)
    {pi : P ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {n : Fam ka K k} (hn : IsUnipotentTrivialColumns₃ j n) :
    ∃ γ, Lo.Up γ ∧ (∀ a b : Fin k, a ≠ b → (b : ℕ) < j → γ.val a b = 0) ∧
      IsInPrincipalCongruenceLevel 0 ((tp pi fun i : Fin k => ((i : ℕ) : ℤ) • E)⁻¹ * (cst γ * n) * tp pi fun i : Fin k => ((i : ℕ) : ℤ) • E) := by
  choose y h1 h2 using fun a => exists_block_row_vecMul_mem_adeleLattice hE hn.1 j a k
  have hd : (Matrix.of y).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular, Finset.prod_eq_one]
    · exact one_ne_zero
    · intro a _
      simpa using h1 a a (.inl le_rfl)
    · intro a b q
      simpa [(show b < a from q).ne'] using h1 a b (.inl (le_of_lt q))
  let γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  have hγ : Lo.Up γ := fun a b q => h1 a b (.inl q)
  have hγ' : ∀ a b : Fin k, a ≠ b → (b : ℕ) < j → γ.val a b = 0 := fun a b p q => (h1 a b (.inr q)).trans (if_neg p)
  refine ⟨γ, hγ, hγ', kn_zero_iff_forall_mem_kx.2 fun V => ?_⟩
  refine (mem_kx_iff_of_up ((local_unipotent_conj_pow_iff (pi V) _).2 (upperUnipotent_mul₃ hγ (hn.1.2 V)))).2 fun a b q => ?_
  have e := pw_inv_mul_mul_pw_sub_one_apply (pi V) (fun i : Fin k => (((i : ℕ) : ℤ) • E) V) (γ * n V) a b
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne q.ne, sub_zero, sub_zero] at e
  rw [e, ← V.1.valuation_le_one_iff, map_mul, map_zpow₀]
  have h3 : V.1.valuation ((γ * n V).val a b) ≤ V.1.valuation (pi V : K) ^ (-(E V)) := by
    rcases le_or_gt j b with r | r
    · exact h2 a b q r b.2 V _ (hpi V)
    · rw [mul_unipotent_column_apply hn γ V a b r, hγ' a b q.ne r, map_zero]
      exact zero_le
  have h4 := B.Voc_unif_ne_zero V (hpi V)
  refine (mul_le_mul_left h3 _).trans ?_
  rw [← zpow_add₀ h4]
  refine zpow_le_one₀ (zero_lt_iff.2 h4) (hpi V).1.le ?_
  have h5 : (0 : ℤ) ≤ E V := h0 V
  have h6 : ((a : ℕ) : ℤ) + 1 ≤ (b : ℕ) := by exact_mod_cast (show (a : ℕ) < b from q)
  simp only [Finsupp.smul_apply, smul_eq_mul]
  nlinarith

variable (ka K k j) in
def UnipotentColumnSubgroup : Subgroup (Fam ka K k) where
  carrier := {n | IsUnipotentTrivialColumns₃ j n}
  one_mem' := ⟨⟨Set.finite_empty.subset fun V h => h (one_mem _), fun V a b _ => by simp [Matrix.one_apply]⟩,
    fun V a b h _ => by simp [h]⟩
  mul_mem' := fun {x y} hx hy => ⟨upperUnipotent_mul hx.1 hy.1, fun V a b h q => (mul_unipotent_column_apply hy (x V) V a b q).trans (hx.2 V a b h q)⟩
  inv_mem' := fun {x} hx => ⟨upperUnipotent_inv hx.1, fun V a b h q => by
    refine (mul_unipotent_column_apply hx (x V)⁻¹ V a b q).symm.trans ?_
    rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_ne h]⟩

theorem unipotentGroupFacts_holds : UnipotentGroupFacts := by
  intro ka K Om _ _ _ _ gen K0 om ψ k hF
  obtain ⟨-, gc, gN⟩ := adelic_group_properties_holds ka K Om gen K0 om ψ (k + 1) hF
  refine ⟨fun n n' h h' => ?_, fun γ h => ⟨⟨(gc γ).1, fun _ => mem_Nk_iff_up.1 h⟩, ?_⟩, fun j => ⟨UnipotentColumnSubgroup ka K (k + 1) j, fun _ => Iff.rfl, fun n hn u hu => ?_, fun N g hN hg => ?_⟩⟩
  · rw [psN, psN, psN, ← AddChar.map_add_eq_mul, ← map_add]
    congr 2
    funext V
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => superdiagonal_mul_of_unipotent (h.2 V) (h'.2 V) i
  · exact (congrArg ψ (hF.2.2.2.2.1.2.2.2.2.1 (∑ i : Fin k, γ.val i.castSucc i.succ))).trans ψ.map_zero_eq_one
  · refine ⟨upperUnipotent_mul (upperUnipotent_mul hu hn.1) (upperUnipotent_inv hu), fun V a b h q => ?_⟩
    have e : (u V * (n V * (u V)⁻¹)).val a b = (u V * (u V)⁻¹).val a b := by
      rw [Units.val_mul, Matrix.mul_apply, Units.val_mul (u V), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (unipotent_mul_upper_apply hn ((upperUnipotent_inv hu).2 V) V c b q)
    rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne h, ← mul_assoc] at e
    exact e
  obtain ⟨E, h0, hE⟩ := exists_divisor_adeles_eq_field_add hF
  choose t ht using hF.2.2.2.2.1.2.2.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun q => B.Voc_unif_ne_zero V (ht V) (by simp [q])
  have hpi : ∀ V, B.IsUnif V (pi V : K) := ht
  obtain ⟨d, hd⟩ : ∃ d, d = tp pi fun i : Fin (k + 1) => ((i : ℕ) : ℤ) • E := ⟨_, rfl⟩
  obtain ⟨-, N', n1, -, n2⟩ := (gN N hN).2.2.1 (d⁻¹ * g) (isAdelicFamily_mul (adelic_inv (hd ▸ adelic_torus_power pi _)) hg)
  obtain ⟨R, R1, R2⟩ := exists_finite_cover_of_relIndex_ne_zero (gN N' (hN.trans n1)).2.1
  refine finite_doubleCoset_subgroupOf_of_finite_cover _ _ _ (R1.image fun r => d * r * d⁻¹) fun n hn => ?_
  obtain ⟨γ, c1, c2, c3⟩ := exists_block_unipotent_mul_mem_conj_maximalCompact h0 hE hpi hn
  rw [← hd] at c3
  obtain ⟨r, r1, r2⟩ := R2 _ ((mem_congruenceSubgroup_iff_level _ _).2 c3)
  refine ⟨cst γ, Subgroup.subset_closure ⟨γ, mem_Nk_iff_up.2 c1, rfl⟩, ⟨⟨(gc γ).1, fun _ => c1⟩, fun _ => c2⟩, _, ⟨r, r1, rfl⟩,
    _, (mem_congruenceSubgroup_iff_level _ _).2 (n2 _ ((mem_congruenceSubgroup_iff_level _ _).1 r2)), ?_⟩
  show g * _ * g⁻¹ = _
  group
end PadicSections.G.FunctionFieldLanglands.B2
