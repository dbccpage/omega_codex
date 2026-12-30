import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PrimeDegreeStep

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.b1_b21

lemma exists_dual_ne {V : Type} [AddCommGroup V] (l : ℕ) [Fact l.Prime] [Module (ZMod l) V] {v : V}
    (hv : v ≠ 0) : ∃ φ : V →+ ZMod l, φ v ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[ZMod l] ZMod l, φ v ≠ 0 := by
    by_contra h; push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod l) _).1 h)
  exact ⟨φ.toAddMonoidHom, hφ⟩

lemma exists_addChar {A : Type} [AddCommGroup A] [Finite A] (l : ℕ) [Fact l.Prime] (h : l ∣ Nat.card A) :
    ∃ φ : A →+ ZMod l, φ ≠ 0 := by
  classical
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  letI : Fintype A := Fintype.ofFinite A
  have hA : l ∣ Fintype.card A := by rw [← Nat.card_eq_fintype_card]; exact h
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card l hA
  let f : A →+ A := { toFun := fun a => l • a, map_zero' := smul_zero _, map_add' := fun a b => smul_add _ _ _ }
  have hninj : ¬ Function.Injective f := fun hinj => by
    have h0 : f x = f 0 := by simp [f, ← hx, addOrderOf_nsmul_eq_zero]
    have := hinj h0
    rw [this, addOrderOf_zero] at hx
    exact (Fact.out : l.Prime).one_lt.ne hx
  have hnsurj : ¬ Function.Surjective f := fun hs => hninj (Finite.injective_iff_surjective.2 hs)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ f.range := by
    by_contra h; push Not at h; exact hnsurj fun y => h y
  have hV : ∀ y : A ⧸ f.range, l • y = 0 := fun y => by
    induction y using QuotientAddGroup.induction_on with | H a => ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨a, rfl⟩
  letI : Module (ZMod l) (A ⧸ f.range) := AddCommMonoid.zmodModule hV
  have hv0 : (QuotientAddGroup.mk v : A ⧸ f.range) ≠ 0 := by rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨φ, hφ⟩ := exists_dual_ne l hv0
  refine ⟨φ.comp (QuotientAddGroup.mk' f.range), fun h0 => hφ ?_⟩
  have := DFunLike.congr_fun h0 v
  simpa using this

theorem exists_char {Γ : Type} [Group Γ] (D B : Subgroup Γ)
    (hcomm : ∀ a ∈ D, ∀ b ∈ D, a * b * a⁻¹ * b⁻¹ ∈ B) (l : ℕ) (hl : l.Prime) (hne : B.relIndex D ≠ 0)
    (hdvd : l ∣ B.relIndex D) :
    ∃ χ : Γ → ZMod l, (∀ a ∈ D, ∀ b ∈ D, χ (a * b) = χ a + χ b) ∧ (∀ g ∈ D, g ∈ B → χ g = 0) ∧
      ∃ g ∈ D, χ g ≠ 0 := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  let N : Subgroup D := B.subgroupOf D
  have hN : N.Normal := ⟨fun n hn g => by
    simp only [N, Subgroup.mem_subgroupOf] at hn ⊢
    have h1 := hcomm g g.2 n n.2
    have : ((g * n * g⁻¹ : D) : Γ) = (g * n * g⁻¹ * n⁻¹) * n := by simp [mul_assoc]
    rw [this]
    exact B.mul_mem h1 hn⟩
  letI : CommGroup (D ⧸ N) := { (inferInstance : Group (D ⧸ N)) with
    mul_comm := fun x y => by
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      simp only [N, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]
      have := hcomm (b : Γ)⁻¹ (D.inv_mem b.2) (a : Γ)⁻¹ (D.inv_mem a.2)
      simpa [mul_assoc] using this }
  have hcard : Nat.card (Additive (D ⧸ N)) = B.relIndex D := rfl
  have : Finite (Additive (D ⧸ N)) := Nat.finite_of_card_ne_zero (hcard ▸ hne)
  obtain ⟨φ, hφ⟩ := exists_addChar (A := Additive (D ⧸ N)) l (hcard ▸ hdvd)
  let χ : Γ → ZMod l := fun g => if h : g ∈ D then φ (Additive.ofMul (QuotientGroup.mk (⟨g, h⟩ : D) : D ⧸ N)) else 0
  refine ⟨χ, fun a ha b hb => ?_, fun g hg hgB => ?_, ?_⟩
  · simp only [χ, dif_pos ha, dif_pos hb, dif_pos (D.mul_mem ha hb)]
    rw [← map_add, ← ofMul_mul, ← QuotientGroup.mk_mul]
    rfl
  · simp only [χ, dif_pos hg]
    have : (QuotientGroup.mk (⟨g, hg⟩ : D) : D ⧸ N) = 1 := by
      rw [QuotientGroup.eq_one_iff]; simpa [N, Subgroup.mem_subgroupOf] using hgB
    rw [this, ofMul_one, map_zero]
  · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hφ
    obtain ⟨⟨g, hg⟩, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    refine ⟨g, hg, ?_⟩
    simp only [χ, dif_pos hg]
    rw [hq]; simpa using hv

end ArtinGaloisProofs.b1_b21
