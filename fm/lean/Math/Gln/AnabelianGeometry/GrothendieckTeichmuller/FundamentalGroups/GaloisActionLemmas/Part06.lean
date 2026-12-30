import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open Polynomial IntermediateField
variable {m : ProfiniteInt₃} {B : Fam} {K L : Type} [Field K] [Field L] [Algebra K L]

theorem splits_of {d : ℕ} (h : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) (p : K[X]) :
    p.natDegree ≤ d → p.Splits := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun _ => Splits.zero
  | unit u hu => exact fun _ => Splits.of_natDegree_le_one (by rw [natDegree_eq_zero_of_isUnit hu]; omega)
  | mul a i ha hi ih =>
    intro t
    rw [natDegree_mul hi.ne_zero ha] at t
    exact (Splits.of_natDegree_le_one (h i hi (by omega)).le).mul (ih (by omega))

theorem PolynomialEquivariance.zero (s : InductionStepSetting m B K L) {p : K[X]} (hp : p.natDegree ≤ s.d) (h : aeval s.α p = 0) : p = 0 := by
  by_contra n
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h) n
  have := s.hd.2.2
  omega

theorem exists_poly [FiniteDimensional K L] {α : L} (h : (minpoly K α).natDegree = Module.finrank K L) (b : L) :
    ∃ p : K[X], p.natDegree < Module.finrank K L ∧ aeval α p = b := by
  have int : IsIntegral K α := .of_finite K α
  have top : K⟮α⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq K α).2 h
  obtain ⟨p, hp, e⟩ := (adjoin.powerBasis int).exists_eq_aeval ⟨b, top ▸ mem_top⟩
  refine ⟨p, h ▸ hp, ?_⟩
  have := congrArg (algebraMap K⟮α⟯ L) e
  rw [← aeval_algebraMap_apply] at this
  exact this.symm

theorem PolynomialEquivariance.poly (s : InductionStepSetting m B K L) (b : L) : ∃ p : K[X], p.natDegree ≤ s.d ∧ aeval s.α p = b := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [s.hd.2.1]; omega)
  obtain ⟨p, h, e⟩ := exists_poly (s.hd.2.2.trans s.hd.2.1.symm) b
  exact ⟨p, by have := s.hd.2.1; omega, e⟩

theorem galoisActionLemma_holds : StandardLiftsSimpleZeros := by
  intro m B K L _ _ _ s
  have : CharZero K := s.σ.charZero
  have d0 := s.hd.1
  have nd : ∀ (c : K) (h : K[X]), h.natDegree ≤ s.d → (C c * X ^ s.d + h).natDegree ≤ s.d := fun c h t =>
    natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) t
  have z : ∀ (c : K) (h : K[X]), h.degree < s.d → algebraMap K L c * s.α ^ s.d + aeval s.α h = 0 → c = 0 ∧ h = 0 := by
    intro c h t e
    have e1 := PolynomialEquivariance.zero s (nd c h (natDegree_le_of_degree_le t.le)) (by simpa using e)
    have e2 := congrArg (coeff · s.d) e1
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_self, coeff_eq_zero_of_degree_lt t, coeff_zero, mul_one,
      add_zero] at e2
    exact ⟨e2, by simpa [e2] using e1⟩
  refine ⟨fun b => ?_, fun g g0 dg e n => g0 ?_, fun b => ?_⟩
  · refine existsUnique_of_exists_of_unique ?_ ?_
    · obtain ⟨p, hp, rfl⟩ := PolynomialEquivariance.poly s b
      refine ⟨(0, p.coeff s.d, p - C (p.coeff s.d) * X ^ s.d), ⟨rfl, (degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_⟩,
        by simp [val, fv, ← aeval_def]⟩
      rcases hk.eq_or_lt with rfl | t
      · simp
      · simp [coeff_X_pow, t.ne', coeff_eq_zero_of_natDegree_lt (hp.trans_lt t)]
    · rintro ⟨_, a, h⟩ ⟨_, a', h'⟩ ⟨⟨rfl, t⟩, e⟩ ⟨⟨rfl, t'⟩, e'⟩
      obtain ⟨u, v⟩ := z (a - a') (h - h') ((degree_sub_le _ _).trans_lt (max_lt t t')) (by
        simp only [val, fv, ← aeval_def, map_zero, map_sub] at e e' ⊢
        linear_combination e - e')
      rw [sub_eq_zero.1 u, sub_eq_zero.1 v]
  · obtain ⟨u, v⟩ := z _ _ (degree_le_natDegree.trans_lt (by
      have := natDegree_derivative_le g.2.2
      exact_mod_cast (by omega))) n
    obtain ⟨u', v'⟩ := z g.2.1 g.2.2 (degree_le_natDegree.trans_lt (by
      rw [derivative_eq_zero.1 v]; exact_mod_cast d0)) (by simpa [val, fv, u, ← aeval_def] using e)
    exact Prod.ext u (Prod.ext u' v')
  · obtain ⟨p, hp, rfl⟩ := PolynomialEquivariance.poly s b
    refine ⟨p.leadingCoeff, p.roots.toList, ?_⟩
    conv_lhs => rw [(splits_of s.spl p hp).eq_prod_roots]
    simp [map_multiset_prod]

theorem h5_holds : H5 := by
  intro zr ng ge el qd m B sy K L _ _ _ _ _ ι σ E sp g
  by_cases h1 : Function.Surjective (algebraMap K L)
  · let e := RingEquiv.ofBijective (algebraMap K L) ⟨(algebraMap K L).injective, h1⟩
    have := zr B E _ _ e.symm.toRingHom _ _ g
    have e1 : (ι.comp (algebraMap K L)).comp e.symm.toRingHom = ι :=
      RingHom.ext fun x => congrArg ι (e.apply_symm_apply x)
    rw [e1] at this
    exact ⟨_, E, RingHom.ext fun x => congrArg σ (e.symm_apply_apply x), this, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨α, hα⟩ := not_forall.1 h1
  have int : IsIntegral K α := .of_finite K α
  have n1 : (minpoly K α).natDegree ≠ 1 := fun t => hα (minpoly.natDegree_eq_one_iff.1 t)
  have dg : (minpoly K α).natDegree = Module.finrank K L :=
    (minpoly.natDegree_le α).eq_or_lt.resolve_right fun t => n1 (sp _ (minpoly.irreducible int) t)
  have p0 := minpoly.natDegree_pos int
  obtain ⟨γ, hγ⟩ := (ge m B sy K _ σ).2 E g.1
  have sp' : ∀ p : K[X], Irreducible p → p.natDegree ≤ Module.finrank K L - 1 → p.natDegree = 1 :=
    fun p hp t => sp p hp (by omega)
  obtain ⟨σ', γ', e, gg, old, qc⟩ := ng m B K L ⟨ι, σ, E, γ, α, Module.finrank K L - 1, sy, by omega, sp', g.1,
    qd m B sy K _ σ E _ g sp', hγ⟩
  obtain ⟨E', pre, gv⟩ := (ge m B sy L ι σ').1 γ' gg
  refine ⟨σ', E', e, ⟨pre, el m B sy K L ι σ' E' α dg sp pre (qc E' gv)⟩, fun I _ a b p hp => ?_⟩
  let j : K ↪ L := ⟨_, (algebraMap K L).injective⟩
  rw [hγ.2 I a b p hp, gv I (a.trans j) (b.trans j) p hp, old I a (a.trans j) fun _ => rfl,
    old I b (b.trans j) fun _ => rfl]

end PadicSections.GrothendieckTeichmullerTheory.X.D

namespace PadicSections.GrothendieckTeichmullerTheory.EquivariantTuples
open Polynomial X.D

theorem qc_mono {K : Type} [Field K] {ι σ : K →+* ℂ} {E : Fam} {A A' : Set K[X]} (h : A ⊆ A') (q : EquivariantOnPolynomialClass ι σ E A') :
    EquivariantOnPolynomialClass ι σ E A := fun I J _ _ _ S f hf => q I J S f fun j => h (hf j)

theorem weaklyEquivariant_mono {K : Type} [Field K] {ι σ : K →+* ℂ} {E : Fam} {A A' : Set K[X]} (h : A ⊆ A') (q : WeaklyEquivariant ι σ E A') :
    WeaklyEquivariant ι σ E A := fun J _ f hf => q J f fun j => h (hf j)

theorem equivarianceConclusion_holds : EquivarianceConclusion := by
  intro Bs k cl fz ws ge lim q1 q2 m B sy K _ ι σ E d g sp
  have one : EquivariantOnPolynomialClass ι σ E {h | h.natDegree ≤ 1} := g.2
  have all : ∀ n, n + 1 ≤ d → EquivariantOnPolynomialClass ι σ E {h | h.natDegree ≤ n + 1} := by
    intro n
    induction n with
    | zero => exact fun _ => one
    | succ n ih =>
      intro hn
      have spl : ∀ p : K[X], p.natDegree ≤ n + 1 + 1 → p.Splits := fun p t => splits_of sp p (t.trans hn)
      have mem : ∀ e : K[X], e ∈ degreeLE K ((n + 1 : ℕ) : WithBot ℕ) ↔ e.natDegree ≤ n + 1 := fun e =>
        mem_degreeLE.trans natDegree_le_iff_degree_le.symm
      refine ws Bs k.rp k.pa k.mo cl fz ge lim m B sy K ι σ E g.1 _ (fun c => by simp) (weaklyEquivariant_mono ?_
        (q2 Bs k B K K ι σ E g.1 (degreeLE K ((n + 1 : ℕ) : WithBot ℕ)) (X ^ (n + 1 + 1)) (by rw [mem]; simp)
          (fun c => by rw [mem]; simp) (fun y e he => spl _ ?_) (qc_mono ?_ one)
          (weaklyEquivariant_mono (fun h t => t.imp id (mem h).1) (q1 Bs k B K ι σ E g.1 (n + 1) n.succ_pos spl (ih (by omega))))))
      · intro h t
        refine ⟨h.coeff (n + 1 + 1), h - h.coeff (n + 1 + 1) • X ^ (n + 1 + 1), (mem _).2
          (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_), by ring⟩
        rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | u
        · simp
        · simp [coeff_X_pow, u.ne', coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt t u)]
      · exact natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans (natDegree_X_pow_le _))
          (((mem e).1 he).trans (by omega))
      · rintro _ ⟨y, b, rfl⟩
        rw [smul_eq_C_mul]; exact natDegree_linear_le
  rcases d with _ | d
  · exact qc_mono (A := {h | h.natDegree ≤ 0}) (A' := {h | h.natDegree ≤ 1})
      (fun h (t : h.natDegree ≤ 0) => t.trans zero_le_one) one
  · exact all d le_rfl

theorem galoisActionAuxStatement_holds : GaloisActionAuxStatement := by
  intro Bs k cl fz ws ge lim e1 q2 m B sy K L _ _ _ _ ι σ E α dg sp pre qc
  have all : ∀ n, n < Module.finrank K L → EquivariantOnPolynomialClass ι σ E (SlopePolynomials K α n) := by
    intro n
    induction n with
    | zero =>
      refine fun _ => qc_mono ?_ qc
      rintro _ ⟨a, b, t, rfl⟩
      exact .inr ⟨a.coeff 0, b, by rw [eq_C_of_natDegree_le_zero t]; simp⟩
    | succ n ih =>
      intro hn
      let V : Submodule K L[X] :=
        { carrier := SlopePolynomials K α n
          zero_mem' := ⟨0, 0, by simp, by simp⟩
          add_mem' := by
            rintro _ _ ⟨a, b, t, rfl⟩ ⟨a', b', t', rfl⟩
            exact ⟨a + a', b + b', natDegree_add_le_of_degree_le t t', by simp only [map_add]; ring⟩
          smul_mem' := by
            rintro y _ ⟨a, b, t, rfl⟩
            exact ⟨y • a, y • b, (natDegree_smul_le _ _).trans t, by
              rw [map_smul, ← smul_C, ← smul_C, smul_add, smul_mul_assoc]⟩ }
      refine ws Bs k.rp k.pa k.mo cl fz ge lim m B sy L ι σ E pre _ (fun c => ⟨0, c, by simp, by simp⟩) (weaklyEquivariant_mono ?_
        (q2 Bs k B K L ι σ E pre V (C (α ^ (n + 1)) * X) ?_ (fun c => ⟨0, c, by simp, by simp⟩) ?_ (qc_mono ?_ qc)
          (e1 Bs k B K L ι σ E pre α n (dg ▸ hn)
            (fun p t => splits_of (d := n + 1) (fun p hp u => sp p hp (by omega)) p t) qc (ih (by omega)))))
      · rintro _ ⟨h, b, t, rfl⟩
        refine ⟨h.coeff (n + 1), _, ⟨h - h.coeff (n + 1) • X ^ (n + 1), b,
          natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_, rfl⟩, ?_⟩
        · rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | u
          · simp
          · simp [coeff_X_pow, u.ne', coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt t u)]
        · rw [map_sub, map_smul, map_pow (aeval α), aeval_X, C_sub, ← smul_C, ← smul_mul_assoc]; ring
      · rintro ⟨a, b, t, e⟩
        have e2 := congrArg (coeff · 1) e
        simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero] at e2
        have ne : X ^ (n + 1) - a ≠ 0 := fun u => by
          rw [← sub_eq_zero.1 u, natDegree_X_pow] at t; omega
        have := natDegree_le_of_dvd (minpoly.dvd K α (p := X ^ (n + 1) - a) (by simp [e2])) ne
        have := natDegree_sub_le_of_le (natDegree_X_pow_le (R := K) (n + 1)) t
        omega
      · rintro y _ ⟨a, b, -, rfl⟩
        refine Splits.of_natDegree_le_one (natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_)
          natDegree_linear_le)
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      · rintro _ ⟨y, b, rfl⟩
        exact .inr ⟨y, b, by rw [Algebra.smul_def]; rfl⟩
  have p0 : 0 < Module.finrank K L := Module.finrank_pos
  refine qc_mono (A := {h | h.natDegree ≤ 1}) (fun h t => ?_) (all (Module.finrank K L - 1) (by omega))
  obtain ⟨p, hp, e⟩ := exists_poly dg (h.coeff 1)
  exact ⟨p, h.coeff 0, by omega, by rw [e]; exact eq_X_add_C_of_natDegree_le_one t⟩

end PadicSections.GrothendieckTeichmullerTheory.EquivariantTuples
