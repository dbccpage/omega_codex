import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {G Om : Type} [Group G] [Field Om]

theorem exists_finset_cosets_card_relIndex {J H : Subgroup G} (le : J ≤ H) (h : J.relIndex H ≠ 0) : ∃ S : Finset (G ⧸ J), S.card = J.relIndex H ∧ ∀ g : G, (g : G ⧸ J) ∈ S ↔ g ∈ H := by
  have e : MulAction.stabilizer H ((1 : G) : G ⧸ J) = J.subgroupOf H := by
    ext x
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, eq_comm]
    exact (QuotientGroup.eq (a := 1) (b := x.1 * 1)).trans (by simp)
  have c := MulAction.index_stabilizer H ((1 : G) : G ⧸ J)
  rw [e] at c
  have f := Set.finite_of_ncard_ne_zero fun e => h (c.trans e)
  refine ⟨f.toFinset, (c.trans (Set.ncard_eq_toFinset_card _ f)).symm, fun g => ?_⟩
  rw [Set.Finite.mem_toFinset]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hg => ⟨⟨g, hg⟩, congrArg QuotientGroup.mk (mul_one g)⟩⟩
  have : ((x.1 * 1 : G) : G ⧸ J) = g := hx
  simpa using mul_mem x.2 (le (QuotientGroup.eq.1 this))

theorem relIndex_pi_eq_prod {I : Type} (T : Finset I) (J H : I → Subgroup G) (h : ∀ i ∉ T, H i ≤ J i) :
    (Subgroup.pi Set.univ J).relIndex (Subgroup.pi Set.univ H) = ∏ i ∈ T, (J i).relIndex (H i) := by
  let f : Subgroup.pi Set.univ H → ∀ i : T, H i ⧸ (J i).subgroupOf (H i) := fun u i => QuotientGroup.mk ⟨u.1 i, u.2 i trivial⟩
  have hf : Function.Surjective f := fun y => ⟨⟨fun i => if h : i ∈ T then (y ⟨i, h⟩).out else 1, fun i _ => by
    beta_reduce; split_ifs; exacts [Subtype.property _, (H i).one_mem]⟩, funext fun i => by simp [f]⟩
  have e : QuotientGroup.leftRel ((Subgroup.pi Set.univ J).subgroupOf (Subgroup.pi Set.univ H)) = Setoid.ker f := by
    ext a b
    rw [QuotientGroup.leftRel_apply, Setoid.ker_def, funext_iff]
    simp only [f, QuotientGroup.eq]
    exact ⟨fun H i => H i trivial, fun H i _ => if hi : i ∈ T then H ⟨i, hi⟩ else h i hi ((a⁻¹ * b).2 i trivial)⟩
  rw [← Finset.prod_coe_sort]
  refine Eq.trans ?_ (Nat.card_pi (β := fun i : T => H i ⧸ (J i).subgroupOf (H i)))
  rw [← Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf), ← e]
  rfl

theorem exists_averaging_trace_eq_finrank [CharZero Om] {J H : Subgroup G} (le : J ≤ H) {S : Finset (G ⧸ J)} (hS : ∀ g : G, (g : G ⧸ J) ∈ S ↔ g ∈ H) {Y Z : Submodule Om (G → Om)} [Module.Finite Om Y]
    (hY : ∀ f ∈ Y, ∀ h ∈ H, (fun g => f (g * h)) ∈ Y) (hJ : ∀ f ∈ Y, ∀ h ∈ J, ∀ g, f (g * h) = f g) {χ : G → Om} (x1 : ∀ h ∈ J, χ h = 1)
    (xm : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b) (hZ : ∀ f, f ∈ Z ↔ f ∈ Y ∧ ∀ h ∈ H, ∀ g, f (g * h) = χ h * f g) :
    ∃ P : Y →ₗ[Om] Y, LinearMap.trace Om Y P = Module.finrank Om Z ∧ ∀ f g, (P f).1 g = ∑ c ∈ S, (χ c.out)⁻¹ / S.card * f.1 (g * c.out) := by
  have o : ∀ c, c ∈ S ↔ c.out ∈ H := fun c => by rw [← hS, QuotientGroup.out_eq']
  have x0 : ∀ a ∈ H, χ a ≠ 0 := fun a ha => left_ne_zero_of_mul_eq_one (b := χ a⁻¹) (by rw [← xm a ha _ (inv_mem ha), mul_inv_cancel, x1 _ (one_mem _)])
  let Q : (G → Om) →ₗ[Om] G → Om := ∑ c ∈ S, ((χ c.out)⁻¹ / S.card) • LinearMap.funLeft Om Om (· * c.out)
  have q : ∀ f g, Q f g = ∑ c ∈ S, (χ c.out)⁻¹ / S.card * f (g * c.out) := fun f g => by simp [Q, LinearMap.funLeft_apply]
  have hQ : ∀ f ∈ Y, Q f ∈ Y := fun f hf => by
    simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun c hc => Y.smul_mem _ (hY f hf _ ((o c).1 hc))
  refine ⟨Q.restrict hQ, ?_, fun f g => q f g⟩
  have pr : LinearMap.IsProj (Z.comap Y.subtype) (Q.restrict hQ) := by
    refine ⟨fun f => (hZ _).2 ⟨hQ _ f.2, fun h hh g => ?_⟩, fun f hf => Subtype.ext (funext fun g => ?_)⟩
    · show Q f _ = _ * Q f _
      rw [q, q, Finset.mul_sum]
      refine Finset.sum_equiv (MulAction.toPerm h) (fun c => ?_) fun c hc => ?_
      · rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, hS, o, smul_eq_mul, H.mul_mem_cancel_left hh]
      · obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J (h • c.out)
        have hc := (o c).1 hc
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, hj, smul_eq_mul, xm _ (mul_mem hh hc) _ (le j.2), x1 _ j.2, xm _ hh _ hc, ← mul_assoc g, hJ _ f.2 _ j.2, mul_assoc g]
        have := x0 h hh
        field_simp
    · show Q f _ = _
      have n : (S.card : Om) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((hS 1).2 (one_mem _)))
      rw [q, Finset.sum_congr rfl (g := fun _ => f.1 g / S.card) fun c hc => ?_, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ n]
      have := x0 _ ((o c).1 hc)
      rw [show f.1 _ = _ from ((hZ _).1 hf).2 _ ((o c).1 hc) g]
      simp only [Submodule.subtype_apply]
      field_simp
  rw [pr.trace, (Submodule.comapSubtypeEquivOfLe fun f hf => ((hZ f).1 hf).1).finrank_eq]

variable {F : Type} [Field F] [Fintype F] {ω : MulChar F Om} {Ψ : AddChar F Om}

theorem card_mul_char_eq_sum_gaussSum (h : ω ≠ 1) (h' : Ψ ≠ 1) (a : F) : (Fintype.card F : Om) * ω a = ∑ l : Fˣ, gaussSum ω Ψ * ω⁻¹ l * (Ψ (l * a))⁻¹ := by
  have e : ∑ l : Fˣ, ω⁻¹ l * (Ψ (l * a))⁻¹ = gaussSum ω⁻¹ (Ψ⁻¹.mulShift a) :=
    Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun x hx => by rw [MulChar.map_nonunit _ hx, zero_mul]) fun l => by
      rw [AddChar.mulShift_apply, AddChar.inv_apply', mul_comm a]
  simp only [mul_assoc, ← Finset.mul_sum, e]
  by_cases ha : a = 0
  · rw [ha, AddChar.mulShift_zero, gaussSum_one_right (inv_ne_one.2 h), MulChar.map_zero, mul_zero, mul_zero]
  · rw [← Units.val_mk0 ha, gaussSum_mulShift_eq, inv_inv, ← gaussSum_mul_gaussSum_eq_card h (AddChar.IsPrimitive.of_ne_one h')]
    ring

theorem card_pow_mul_char_prod_eq_sum_gaussSum (h : ω ≠ 1) (h' : Ψ ≠ 1) {n : ℕ} (a : Fin n → F) :
    (Fintype.card F : Om) ^ n * ω (∏ i, a i) = ∑ l : Fin n → Fˣ, gaussSum ω Ψ ^ n * ω⁻¹ (∏ i, l i : Fˣ) * (Ψ (∑ i, l i * a i))⁻¹ := by
  have e : ∀ y : Fin n → F, Ψ (∑ i, y i) = ∏ i, Ψ (y i) := fun y => map_prod Ψ.toMonoidHom (fun i => Multiplicative.ofAdd (y i)) _
  have : ∏ i, ((Fintype.card F : Om) * ω (a i)) = _ := Finset.prod_congr rfl fun i _ => card_mul_char_eq_sum_gaussSum h h' (a i)
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ] at this
  simpa [e, Finset.prod_mul_distrib] using this

theorem isIntegral_gaussSum (ω : MulChar F Om) (Ψ : AddChar F Om) : IsIntegral ℤ (gaussSum ω Ψ) := by
  have key : ∀ a : Om, IsOfFinOrder a → IsIntegral ℤ a := fun a h => by
    obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
    exact IsIntegral.of_pow hn (e ▸ isIntegral_one)
  refine IsIntegral.sum _ fun a _ => IsIntegral.mul ?_ (key _ (Ψ.toMonoidHom.isOfFinOrder (isOfFinOrder_of_finite (Multiplicative.ofAdd a))))
  by_cases ha : a = 0
  · rw [ha, MulChar.map_zero]; exact isIntegral_zero
  · exact key _ ((ω.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 a ha)))

theorem sum_apply_prod_eq_card_pow_mul_sum {U : Type} [CommGroup U] [Fintype U] (k : ℕ) (f : U → Om) : ∑ l : Fin (k + 1) → U, f (∏ i, l i) = (Fintype.card U : Om) ^ k * ∑ a, f a := by
  rw [← (Fin.consEquiv fun _ => U).sum_comp, Fintype.sum_prod_type_right, Finset.sum_congr rfl (g := fun _ => ∑ a, f a) fun r _ => ?_]
  · simp
  · exact Fintype.sum_equiv (Equiv.mulRight (∏ i, r i)) _ _ fun a => by simp [Fin.consEquiv]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
