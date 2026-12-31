import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Finset
section
variable {E A : Type} [Group E] [CommGroup A] [MulDistribMulAction E A] {I J : Subgroup E} [Fintype (I ⧸ J.subgroupOf I)]
open Classical in
theorem c1_a (u : E → A) (g : E) : co I J u g = ∏ c : I ⧸ J.subgroupOf I, ∏ d : I ⧸ J.subgroupOf I, (c.out : E) • if (c.out : E)⁻¹ * g * d.out ∈ J then u ((c.out : E)⁻¹ * g * d.out) else 1 := by
  simp only [co, finprod_eq_if, finprod_eq_prod_of_fintype, apply_ite (HSMul.hSMul _), smul_one]
omit [Fintype (I ⧸ J.subgroupOf I)] in
theorem c1_q {c d : I ⧸ J.subgroupOf I} (h : (c.out : E)⁻¹ * d.out ∈ J) : c = d := c.out_eq'.symm.trans (((QuotientGroup.eq (s := J.subgroupOf I)).2 h).trans d.out_eq')
theorem c1_f (u : E → A) {g : E} (σ : (I ⧸ J.subgroupOf I) ≃ (I ⧸ J.subgroupOf I)) (δ : (I ⧸ J.subgroupOf I) → I ⧸ J.subgroupOf I) (h : ∀ c, ((σ c).out : E)⁻¹ * g * (δ c).out ∈ J) :
    co I J u g = ∏ c, ((σ c).out : E) • u (((σ c).out : E)⁻¹ * g * (δ c).out) := by
  rw [c1_a, ← σ.prod_comp]
  refine prod_congr rfl fun c _ => (Fintype.prod_eq_single (δ c) fun d o => ?_).trans (by rw [if_pos (h c)])
  rw [if_neg fun m => o (c1_q (by simpa [mul_assoc] using J.mul_mem (J.inv_mem m) (h c))), smul_one]
omit [Fintype (I ⧸ J.subgroupOf I)] in
theorem c1_p {x : E} (m : x ∈ I) : ∃ π : (I ⧸ J.subgroupOf I) ≃ (I ⧸ J.subgroupOf I), ∀ c, (c.out : E)⁻¹ * x * (π c).out ∈ J :=
  ⟨MulAction.toPerm (⟨x, m⟩ : I)⁻¹, fun c => by
    have : c.out⁻¹ * (⟨x, m⟩ * ((⟨x, m⟩ : I)⁻¹ • c).out) ∈ J.subgroupOf I := QuotientGroup.eq.1 (by rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', QuotientGroup.out_eq', smul_inv_smul])
    rw [mul_assoc]; exact this⟩
variable {u : E → A} (h : ∀ x ∈ J, ∀ y ∈ J, u (x * y) = u x * x • u y)
include h
theorem c1_co {x y : E} (m : x ∈ I) (n : y ∈ I) : co I J u (x * y) = co I J u x * x • co I J u y := by
  obtain ⟨π, a⟩ := c1_p (J := J) m
  obtain ⟨ρ, b⟩ := c1_p (J := J) n
  have e : ∀ c : I ⧸ J.subgroupOf I, (c.out : E)⁻¹ * (x * y) * (ρ (π c)).out = ((c.out : E)⁻¹ * x * (π c).out) * (((π c).out : E)⁻¹ * y * (ρ (π c)).out) := fun c => by group
  rw [c1_f u (.refl _) (ρ ∘ π) fun c => (e c).symm ▸ J.mul_mem (a c) (b _), c1_f u (.refl _) π a, c1_f u π (ρ ∘ π) fun c => b _, smul_prod', ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  simp only [Equiv.refl_apply, Function.comp_apply]
  rw [e, h _ (a c) _ (b _), smul_mul', smul_smul, smul_smul]
  congr 2
  group
theorem c1_tw [i : I.Normal] [j : J.Normal] (g : E) : ∃ a : A, ∀ x ∈ I, co I J (tw g u) x = tw g (co I J u) x * (x • a / a) := by
  let s : (I ⧸ J.subgroupOf I) → I ⧸ J.subgroupOf I := fun c => (⟨g⁻¹ * c.out * g, i.conj_mem' _ c.out.2 g⟩ : I)
  have s1 : ∀ c, ((s c).out : E)⁻¹ * (g⁻¹ * c.out * g) ∈ J := fun c => (QuotientGroup.eq (s := J.subgroupOf I)).1 (s c).out_eq'
  let σ := Equiv.ofBijective s (Finite.injective_iff_bijective.1 fun c d e => c1_q (by
    have := j.conj_mem _ (J.mul_mem (J.inv_mem (s1 c)) (e ▸ s1 d)) g
    simpa [mul_assoc] using this))
  refine ⟨∏ c, (g * (s c).out) • u (((s c).out : E)⁻¹ * (g⁻¹ * c.out * g)), fun x m => ?_⟩
  obtain ⟨π, a⟩ := c1_p (J := J) m
  have b : ∀ c, ((s c).out : E)⁻¹ * (g⁻¹ * x * g) * (s (π c)).out ∈ J := fun c => by
    simpa [mul_assoc] using J.mul_mem (J.mul_mem (s1 c) (j.conj_mem' _ (a c) g)) (J.inv_mem (s1 (π c)))
  rw [c1_f _ (.refl _) π a, tw, c1_f u σ (s ∘ π) b, smul_prod']
  nth_rewrite 1 [← π.prod_comp fun c => (g * (s c).out) • u (((s c).out : E)⁻¹ * (g⁻¹ * c.out * g))]
  rw [smul_prod', ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  have := congrArg ((g * (s c).out) • ·) ((h _ (s1 c) _ (j.conj_mem' _ (a c) g)).symm.trans ((congrArg u (by group)).trans (h _ (b c) _ (s1 (π c)))))
  simp only [smul_mul', smul_smul] at this
  rw [← mul_div_assoc, eq_div_iff_mul_eq', mul_comm]
  simp only [tw, smul_smul]
  convert this using 3 <;> simp [mul_assoc, σ]
end
theorem c1_holds : C1 := by
  classical
  intro E A _ _ _ _ _ I J _ _ _ r o
  have : (J.subgroupOf I).FiniteIndex := ⟨r⟩
  have := Fintype.ofFinite (I ⧸ J.subgroupOf I)
  refine ⟨fun u h => ⟨⟨?_, fun x m y n => c1_co h.2 m n⟩, c1_tw h.2⟩, fun u v => ⟨funext fun g => ?_, fun e => funext fun g => ?_⟩, fun a b e x m => ?_, fun B _ _ f u e => funext fun g => ?_⟩
  · have F : IsLocallyConstant fun y : I => if y.1 ∈ J then u y else 1 := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
      by_cases m : y.1 ∈ J
      · rw [← o.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, m⟩, Filter.eventually_map]
        filter_upwards [(h.1.comp_continuous (f := fun z : (J.subgroupOf I : Set I) => ⟨z.1.1, z.2⟩) (by fun_prop)).eventually_eq ⟨y, m⟩] with z e
        rw [if_pos m, if_pos (show z.1.1 ∈ J from z.2)]; exact e
      · filter_upwards [((J.subgroupOf I).isClosed_of_isOpen o).isOpen_compl.mem_nhds m] with z e
        rw [if_neg m, if_neg (show z.1 ∉ J from e)]
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    filter_upwards [Filter.eventually_all.2 fun c : I ⧸ J.subgroupOf I => Filter.eventually_all.2 fun d : I ⧸ J.subgroupOf I =>
      (F.comp_continuous (f := fun z : I => c.out⁻¹ * z * d.out) (by fun_prop)).eventually_eq y] with z e
    rw [c1_a, c1_a]
    exact prod_congr rfl fun c _ => prod_congr rfl fun d _ => congrArg _ (by simpa using e c d)
  · simp only [Pi.mul_apply, c1_a, ← prod_mul_distrib, ← smul_mul']
    exact prod_congr rfl fun c _ => prod_congr rfl fun d _ => congrArg _ (by split_ifs <;> simp)
  · rw [c1_a, c1_a]
    exact prod_congr rfl fun c _ => prod_congr rfl fun d _ => congrArg _ (if_ctx_congr .rfl (fun m => e m) fun _ => rfl)
  · obtain ⟨π, k⟩ := c1_p (J := J) m
    rw [finprod_eq_prod_of_fintype] at e
    rw [c1_f _ (.refl _) π k]
    rw [e, smul_prod', ← π.prod_comp fun c => x • c.out.1 • a, ← prod_div_distrib]
    exact prod_congr rfl fun c _ => by simp [smul_div', smul_smul, mul_assoc]
  · simp only [Function.comp_apply, c1_a, map_prod, e, apply_ite f, map_one]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
