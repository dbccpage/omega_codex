import Gln.AnabelianGeometry.TeichmullerForms.Hecke.SmoothPoints

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.GaloisPoints
open Filter Topology Asymptotics Polynomial

variable {B α : Type*} [CommRing B]

def bounded (l : Filter α) (Ψ : α → B →+* ℂ) : Subring B where
  carrier := {b | (Ψ · b) =O[l] fun _ => (1 : ℝ)}
  zero_mem' := (isBigO_const_one ℝ 0 l).congr_left fun _ => (map_zero _).symm
  one_mem' := (isBigO_const_one ℝ 1 l).congr_left fun _ => (map_one _).symm
  add_mem' h h' := (IsBigO.add h h').congr_left fun _ => (map_add ..).symm
  neg_mem' h := (IsBigO.neg_left h).congr_left fun _ => (map_neg ..).symm
  mul_mem' h h' := (IsBigO.mul h h').congr (fun _ => (map_mul ..).symm) fun _ => one_mul _

theorem mem_bounded_of_monic {l : Filter α} {Ψ : α → B →+* ℂ} {P : B[X]} {b : B} (hP : P.Monic)
    (hb : P.IsRoot b) (h : ∀ n, P.coeff n ∈ bounded l Ψ) : b ∈ bounded l Ψ := by
  refine (IsBigO.of_norm_le (g := fun a => ∑ n ∈ .range P.natDegree, ‖Ψ a (P.coeff n)‖ + 1) fun a => ?_).trans
    ((IsBigO.fun_sum fun n _ => IsBigO.norm_left (h n)).add (isBigO_refl _ _))
  have : ‖Ψ a b‖₊ ≤ ∑ n ∈ .range P.natDegree, ‖Ψ a (P.coeff n)‖₊ + 1 := by
    refine ((hb.map (f := Ψ a)).norm_lt_cauchyBound (hP.map _).ne_zero).le.trans ?_
    simp only [cauchyBound, (hP.map (Ψ a)).leadingCoeff, hP.natDegree_map, nnnorm_one, div_one, coeff_map,
      add_le_add_iff_right]
    exact Finset.sup_le fun n hn => Finset.single_le_sum_of_canonicallyOrdered (f := fun n => ‖Ψ a (P.coeff n)‖₊) hn
  simpa using NNReal.coe_le_coe.2 this

theorem exists_tendsto {l : Ultrafilter α} {Ψ : α → B →+* ℂ} (h : ∀ b, b ∈ bounded l Ψ) :
    ∃ φ : B →+* ℂ, ∀ b, Tendsto (Ψ · b) l (𝓝 (φ b)) := by
  have (b : B) : ∃ z, Tendsto (Ψ · b) l (𝓝 z) := by
    obtain ⟨c, hc⟩ := IsBigO.bound (h b)
    exact ((isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' (l.map (Ψ · b))
      (hc.mono fun a ha => by simpa using ha)).imp fun _ => And.right
  choose φ hφ using this
  exact ⟨{ monoidHomOfTendsto φ Ψ (tendsto_pi_nhds.2 hφ), addMonoidHomOfTendsto φ Ψ (tendsto_pi_nhds.2 hφ) with },
    hφ⟩

theorem exists_extension {R : Type*} [CommRing R] {f : R →+* B} (hf : f.IsIntegral) (hi : Function.Injective f)
    (φ : R →+* ℂ) : ∃ ψ : B →+* ℂ, ∀ a, ψ (f a) = φ a := by
  algebraize [f]
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal B)
    (Ideal.comap_bot_le_of_injective _ hi)
  have : Q.LiesOver (RingHom.ker φ) := ⟨e.symm⟩
  let _ := φ.kerLift.toAlgebra
  have : FaithfulSMul (R ⧸ RingHom.ker φ) ℂ := (faithfulSMul_iff_algebraMap_injective ..).2 φ.kerLift_injective
  have : Algebra.IsIntegral (R ⧸ RingHom.ker φ) (B ⧸ Q) := .tower_top R
  have : Module.IsTorsionFree (R ⧸ RingHom.ker φ) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  let ψ : B ⧸ Q →ₐ[R ⧸ RingHom.ker φ] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩

theorem eventually_ne (φ ψ : B →+* ℂ) {a b : B} (h : φ a ≠ ψ a ∨ φ b ≠ ψ b) :
    ∀ᶠ n : ℕ in atTop, φ (n • a + b) ≠ ψ (n • a + b) := by
  by_cases e : φ a = ψ a
  · exact .of_forall fun n => by simpa [e] using h
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [(Nat.cast_injective (R := ℂ)).tendsto_cofinite.eventually
    (eventually_cofinite_ne ((ψ b - φ b) / (φ a - ψ a)))] with n hn h
  simp only [map_add, nsmul_eq_mul, map_mul, map_natCast] at h
  exact hn (eq_div_of_mul_eq (sub_ne_zero.2 e) (by linear_combination h))

theorem exists_separating (N : AddSubgroup B) (φ : B →+* ℂ) (Ψ : α → B →+* ℂ) (T : Finset α)
    (h : ∀ i ∈ T, ∃ b ∈ N, φ b ≠ Ψ i b) : ∃ a ∈ N, ∀ i ∈ T, φ a ≠ Ψ i a := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert j T _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨a, ha, h₁⟩ := ih h.2
    obtain ⟨b, hb, h₂⟩ := h.1
    obtain ⟨n, hn⟩ := ((eventually_ne _ _ (a := a) (.inr h₂)).and
      (T.eventually_all.2 fun i hi => eventually_ne _ _ (b := b) (.inl (h₁ i hi)))).exists
    exact ⟨_, add_mem (nsmul_mem ha n) hb, hn⟩

variable {G : Type*} [Group G] [MulSemiringAction G B] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

variable (B) in
theorem exists_charpoly {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    ∃ T : Finset G, (∀ σ ∈ T, σ ∉ H) ∧ ∀ b ∈ FixedPoints.addSubgroup H B, ∃ P : B[X], P.Monic ∧
      (∀ n (σ : G), σ • P.coeff n = P.coeff n) ∧ ∀ (φ : B →+* ℂ) z, P.IsRoot b ∧
        (P.map φ).eval z = (z - φ b) * ∏ σ ∈ T, (z - φ (σ • b)) := by
  classical
  have := H.quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (G ⧸ H)
  refine ⟨(Finset.univ.erase ((1 : G) : G ⧸ H)).image Quotient.out,
    Finset.forall_mem_image.2 fun q hq h => Finset.ne_of_mem_erase hq ?_, fun b hb => ?_⟩
  · rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
    simpa using h
  have e (σ : G) : (σ : G ⧸ H).out • b = σ • b := by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H σ
    rw [e, mul_smul]
    exact congrArg _ (hb h)
  refine ⟨∏ q : G ⧸ H, (X - C (q.out • b)), monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
    fun n σ => ?_, fun φ z => ?_⟩
  · rw [← coeff_smul, Finset.smul_prod']
    refine congrArg (Polynomial.coeff · n) ?_
    refine Fintype.prod_equiv (MulAction.toPerm σ : Equiv.Perm (G ⧸ H)) _ _ fun q => ?_
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
    simp [e, smul_sub, mul_smul]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : G) : G ⧸ H)),
      Finset.prod_image (κ := G ⧸ H) Quotient.out_injective.injOn]
    simp [e, Polynomial.map_prod, eval_prod]

variable (ho : ∀ b : B, IsOpen (MulAction.stabilizer G b : Set G))
include ho

theorem exists_conjugate {φ ψ : B →+* ℂ} (h : ∀ b, (∀ σ : G, σ • b = b) → ψ b = φ b) :
    ∃ σ : G, ∀ b, ψ b = φ (σ • b) := by
  classical
  by_contra! hne
  choose b hb using hne
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun σ : G => {τ | (σ⁻¹ * τ) • b σ = b σ})
    (fun σ => (ho (b σ)).preimage (continuous_const_mul σ⁻¹)) fun σ _ => Set.mem_iUnion.2 ⟨σ, by simp⟩
  let H := ⨅ σ : S, MulAction.stabilizer G (b σ)
  obtain ⟨T, -, hT⟩ := exists_charpoly B (H := H)
    (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun σ => ho (b σ))
  obtain ⟨a, ha, hne⟩ := exists_separating (FixedPoints.addSubgroup H B) ψ
    (fun σ => φ.comp (MulSemiringAction.toRingHom G B σ)) (insert 1 T) fun τ _ => by
      obtain ⟨σ, hσ, e : _ = _⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ τ))
      rw [mul_smul, inv_smul_eq_iff] at e
      exact ⟨b σ, fun h => Subgroup.mem_iInf.1 h.2 ⟨σ, hσ⟩, by simpa [e] using hb σ⟩
  obtain ⟨P, -, hP, e⟩ := hT a ha
  have : P.map ψ = P.map φ := ext fun n => by simpa using h _ (hP n)
  have e' := (e φ (ψ a)).2
  rw [← this, (e ψ _).2, sub_self, zero_mul] at e'
  rw [Finset.forall_mem_insert] at hne
  exact mul_ne_zero (sub_ne_zero.2 (by simpa using hne.1))
    (Finset.prod_ne_zero_iff.2 fun σ hσ => sub_ne_zero.2 (hne.2 σ hσ)) e'.symm

theorem analyticAt_of_unramified {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ψ : E → B →+* ℂ} {x : E} {H : Subgroup G} (hH : IsOpen (H : Set G))
    (hu : ∀ σ : G, (∀ b, Ψ x (σ • b) = Ψ x b) → σ ∈ H)
    (ha : ∀ b, (∀ σ : G, σ • b = b) → AnalyticAt ℂ (Ψ · b) x)
    (hc : ∀ b ∈ FixedPoints.addSubgroup H B, ContinuousAt (Ψ · b) x) {b : B}
    (hb : b ∈ FixedPoints.addSubgroup H B) : AnalyticAt ℂ (Ψ · b) x := by
  obtain ⟨T, hTH, hT⟩ := exists_charpoly B hH
  let φ (σ : G) := (Ψ x).comp (MulSemiringAction.toRingHom G B σ)
  have simple (a) (haH : a ∈ FixedPoints.addSubgroup H B) (h : ∀ σ ∈ T, Ψ x a ≠ φ σ a) :
      AnalyticAt ℂ (Ψ · a) x := by
    obtain ⟨P, -, hP, e⟩ := hT a haH
    refine SmoothPoints.analyticAt_of_implicit (hc a haH) fun v hv => ?_
    have h₁ := hv (fun q => (P.map (Ψ q.1)).eval q.2) (by
      simp only [eval_map, eval₂_eq_sum_range]
      exact Finset.analyticAt_fun_sum _ fun n _ =>
        ((ha _ (hP n)).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow n))
      (.of_forall fun y => (e (Ψ y) 0).1.map)
    simp only [fun z => (e (Ψ x) z).2, add_sub_cancel_left, smul_eq_mul] at h₁
    have h₂ : DifferentiableAt ℂ (fun t : ℂ => ∏ σ ∈ T, (Ψ x a + t * v - Ψ x (σ • a))) 0 := by fun_prop
    have h₃ : ∏ σ ∈ T, (Ψ x a - Ψ x (σ • a)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ hσ => sub_ne_zero.2 (h σ hσ)
    simpa [h₃] using ((hasDerivAt_mul_const v).mul h₂.hasDerivAt).unique h₁
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨a, haH, h⟩ := exists_separating (FixedPoints.addSubgroup H B) (Ψ x) φ T fun σ hσ => by
    by_contra! h
    obtain ⟨τ, hτ⟩ := exists_conjugate (G := H) (fun b => (ho b).preimage continuous_subtype_val) h
    exact hTH σ hσ ((H.mul_mem_cancel_right τ.2).1 (hu _ fun b => by rw [mul_smul]; exact (hτ b).symm))
  obtain ⟨n, hn⟩ := (T.eventually_all.2 fun σ hσ => eventually_ne _ _ (b := b) (.inl (h σ hσ))).exists
  exact ((simple _ (add_mem (nsmul_mem haH n) hb) hn).sub
    ((analyticAt_const (v := (n : ℂ))).mul (simple a haH h))).congr (.of_forall fun y => by simp)

end MainClauses.AnabelianReciprocity.Forms.Hecke.GaloisPoints
