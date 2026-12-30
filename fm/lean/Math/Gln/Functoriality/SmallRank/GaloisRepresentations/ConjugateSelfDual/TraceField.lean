import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
open Polynomial
open scoped Classical Matrix
noncomputable section
namespace UnitaryTraceFormula.RationalityImaginaryTower
variable {G : Type} [Group G] {F : Type} [Field F] {N : ℕ}

lemma fin_sums (A : Set F) (hA : A.Finite) (n : ℕ) :
    {t : F | ∃ m : Multiset F, m.card = n ∧ (∀ a ∈ m, a ∈ A) ∧ t = m.sum}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (0 : F)).subset ?_
    rintro t ⟨m, h, -, rfl⟩
    simp [Multiset.card_eq_zero.1 h]
  | succ n ih =>
    refine (Set.Finite.image2 (· + ·) hA ih).subset ?_
    rintro t ⟨m, h, h', rfl⟩
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < m.card)
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha
    refine ⟨a, h' a (Multiset.mem_cons_self _ _), m'.sum, ⟨m', by simpa using h, fun b hb => h' b (Multiset.mem_cons_of_mem hb), rfl⟩, ?_⟩
    simp

lemma trace_fin [IsAlgClosed F] (f : F[X]) (hf : f ≠ 0) :
    {t : F | ∃ A : Matrix (Fin N) (Fin N) F, aeval A f = 0 ∧ t = A.trace}.Finite := by
  refine (fin_sums {a | f.IsRoot a} (Polynomial.finite_setOfPred_isRoot hf) N).subset ?_
  rintro t ⟨A, h, rfl⟩
  refine ⟨A.charpoly.roots, ?_, fun a ha => ?_, ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have h1 : a ∈ spectrum F A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots ha)
    have h2 := spectrum.subset_polynomial_aeval A f ⟨a, h1, rfl⟩
    rw [h] at h2
    by_contra hne
    refine (spectrum.mem_iff.1 h2) ?_
    simpa using (IsUnit.mk0 _ hne).map (algebraMap F (Matrix (Fin N) (Fin N) F))
  · exact Matrix.trace_eq_sum_roots_charpoly A

def IsMultiplicativeOn₃ (K : Subgroup G) (R : G → GL (Fin N) F) : Prop := ∀ a ∈ K, ∀ b ∈ K, R (a * b) = R a * R b

lemma map_pow_of_isMultiplicativeOn {K : Subgroup G} {R : G → GL (Fin N) F} (h : IsMultiplicativeOn₃ K R) {x : G} (hx : x ∈ K) (m : ℕ) :
    R (x ^ m) = R x ^ m := by
  induction m with
  | zero =>
    have := h 1 K.one_mem 1 K.one_mem
    simpa using this
  | succ m ih => rw [pow_succ, h _ (pow_mem hx m) _ hx, ih, pow_succ]

def Gd (K C : Subgroup G) (R₀ R : G → GL (Fin N) F) : Prop :=
  IsMultiplicativeOn₃ K R ∧ ∃ X : GL (Fin N) F, ∀ g ∈ C, R g = X * R₀ g * X⁻¹

lemma charpoly_mul_mul_inv (Y : GL (Fin N) F) (B : GL (Fin N) F) : (Y * B * Y⁻¹).val.charpoly = B.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

lemma tr_fin [IsAlgClosed F] (K C : Subgroup G) [C.Normal] [C.FiniteIndex] (R₀ : G → GL (Fin N) F) {x : G} (hx : x ∈ K) :
    {t : F | ∃ R, Gd K C R₀ R ∧ t = (R x).val.trace}.Finite := by
  have hm : C.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  set m := C.index
  let f : F[X] := expand F m (R₀ (x ^ m)).val.charpoly
  have hf : f ≠ 0 := (Polynomial.Monic.expand (Nat.pos_of_ne_zero hm) (Matrix.charpoly_monic _)).ne_zero
  refine (trace_fin (N := N) f hf).subset ?_
  rintro t ⟨R, ⟨h, Y, hY⟩, rfl⟩
  refine ⟨(R x).val, ?_, rfl⟩
  have e1 : (R (x ^ m)).val = (R x).val ^ m := by rw [map_pow_of_isMultiplicativeOn h hx]; simp
  have e2 : (R (x ^ m)).val.charpoly = (R₀ (x ^ m)).val.charpoly := by
    rw [hY _ (Subgroup.pow_index_mem C x)]
    exact charpoly_mul_mul_inv Y _
  have : aeval (R x).val f = aeval ((R x).val ^ m) (R₀ (x ^ m)).val.charpoly := by
    exact Polynomial.expand_aeval _ _ _
  rw [this, ← e1, ← e2, Matrix.aeval_self_charpoly]

theorem tr_det (K C : Subgroup G) (hCK : C ≤ K) [C.Normal] [C.FiniteIndex] (R₀ : G → GL (Fin N) F) :
    ∃ (I : Type) (_ : Finite I) (x : I → G), (∀ i, x i ∈ K) ∧ ∀ R R', Gd K C R₀ R → Gd K C R₀ R' →
      (∀ i, (R (x i)).val.trace = (R' (x i)).val.trace) → ∀ g ∈ K, (R g).val.trace = (R' g).val.trace := by
  have fg : (Submodule.span F ((fun c : C => (R₀ c).val) '' Set.univ)).FG := IsNoetherian.noetherian _
  obtain ⟨S, hS, hS'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  have hb : ∀ A : S, ∃ b : C, (R₀ b).val = A.1 := fun A => by
    obtain ⟨b, -, e⟩ := hS A.2
    exact ⟨b, e⟩
  choose b hb using hb
  let u : G ⧸ C → G := fun q => if h : ∃ y ∈ K, (y : G ⧸ C) = q then h.choose else 1
  have hu : ∀ q, u q ∈ K := fun q => by
    by_cases h : ∃ y ∈ K, (y : G ⧸ C) = q
    · simp only [u, dif_pos h]; exact h.choose_spec.1
    · simp only [u, dif_neg h]; exact K.one_mem
  have hu' : ∀ g ∈ K, (u (g : G ⧸ C) : G ⧸ C) = g := fun g hg => by
    have h : ∃ y ∈ K, (y : G ⧸ C) = g := ⟨g, hg, rfl⟩
    simp only [u, dif_pos h]; exact h.choose_spec.2
  have : Finite (G ⧸ C) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨(G ⧸ C) × S, inferInstance, fun i => u i.1 * (b i.2).1, fun i => mul_mem (hu _) (hCK (b i.2).2), ?_⟩
  intro R R' h h' e g hg
  have hc : (u (g : G ⧸ C))⁻¹ * g ∈ C := QuotientGroup.eq.1 (hu' g hg)
  set q := (g : G ⧸ C)
  set c := (u q)⁻¹ * g
  have eg : g = u q * c := by simp [c]
  have hmem : (R₀ c).val ∈ Submodule.span F (S : Set (Matrix (Fin N) (Fin N) F)) := by
    rw [← hS']
    exact Submodule.subset_span ⟨⟨c, hc⟩, trivial, rfl⟩
  obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 hmem
  have key : ∀ R, Gd K C R₀ R → (R g).val.trace = ∑ A : S, a A.1 * (R (u q * (b A).1)).val.trace := by
    rintro R ⟨hR, Y, hY⟩
    have e1 : (R c).val = ∑ A : S, a A.1 • (R (b A).1).val := by
      rw [hY c hc]
      simp only [Units.val_mul]
      rw [← ha, ← Finset.sum_coe_sort S, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hY _ (b A).2]
      simp only [Units.val_mul, hb]
      simp
    rw [eg, hR _ (hu q) _ (hCK hc)]
    simp only [Units.val_mul]
    rw [e1, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hR _ (hu q) _ (hCK (b A).2)]
    simp [Matrix.trace_smul]
  rw [key R h, key R' h']
  exact Finset.sum_congr rfl fun A _ => by rw [e (q, A)]

theorem fld_of (M : Subfield ℂ) (fM : FiniteDimensional ℚ M) (X : Set ℂ) {T : Type} [Finite T] (c : (ℂ ≃+* ℂ) → T)
    (h : ∀ s t : ℂ ≃+* ℂ, (∀ a ∈ M, s a = a) → (∀ a ∈ M, t a = a) → c s = c t → ∀ x ∈ X, s x = t x) :
    ∃ M' : Subfield ℂ, FiniteDimensional ℚ M' ∧ X ⊆ M' := by
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := fM }
  let res : (ℂ ≃+* ℂ) → (M →+* ℂ) := fun s => (s : ℂ →+* ℂ).comp M.subtype
  let pick : (M →+* ℂ) → (ℂ ≃+* ℂ) := fun e => if h : ∃ s, res s = e then h.choose else RingEquiv.refl ℂ
  have hp : ∀ s, res (pick (res s)) = res s := fun s => by
    have h : ∃ s', res s' = res s := ⟨s, rfl⟩
    simp only [pick, dif_pos h]; exact h.choose_spec
  let d : (ℂ ≃+* ℂ) → ℂ ≃+* ℂ := fun s => s.trans (pick (res s)).symm
  have hd : ∀ s, ∀ a ∈ M, d s a = a := fun s a ha => by
    have := congrArg (fun e : M →+* ℂ => e ⟨a, ha⟩) (hp s)
    simp only [res, RingHom.comp_apply] at this
    simp only [d, RingEquiv.trans_apply]
    rw [RingEquiv.symm_apply_eq]
    exact this.symm
  refine UnitaryBaseChange.ClozelConjugateForm.fld X ((M →+* ℂ) × T) (fun s => (res s, c (d s))) ?_
  intro s t e x hx
  have e1 : res s = res t := congrArg Prod.fst e
  have e2 : c (d s) = c (d t) := congrArg Prod.snd e
  have := h _ _ (hd s) (hd t) e2 x hx
  simp only [d, RingEquiv.trans_apply, e1] at this
  exact (pick (res t)).symm.injective this
end UnitaryTraceFormula.RationalityImaginaryTower
