import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.DegreeCharacters
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Twists
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
open KOfA
variable {K G : Type} [Field K] [Group G]
private def pi (τ : MatrixRepresentation₂ K G) : MonoidAlgebra K G →ₐ[K] Matrix (Fin τ.1) (Fin τ.1) K := MonoidAlgebra.lift K _ G ((Units.coeHom _).comp τ.2)
private theorem pi_of (τ : MatrixRepresentation₂ K G) (g : G) : pi τ (MonoidAlgebra.single g 1) = (τ.2 g).val := by simp [pi]
private theorem surjective_of_irreducible {τ : MatrixRepresentation₂ K G} (h : τ.Irr) : Function.Surjective (pi τ) := fun x => by
  have : Submodule.span K (Set.range fun g => (τ.2 g).val) ≤ LinearMap.range (pi τ).toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact ⟨_, pi_of τ g⟩)
  exact this (h.2 ▸ Submodule.mem_top)
private theorem sep {σ τ : MatrixRepresentation₂ K G} (hσ : σ.Irr) (hτ : τ.Irr) (h : σ.tr ≠ τ.tr) : ∃ x, pi σ x = 0 ∧ pi τ x = 1 := by
  have : Nonempty (Fin τ.1) := ⟨⟨0, hτ.1⟩⟩
  have : Nonempty (Fin σ.1) := ⟨⟨0, hσ.1⟩⟩
  let I : TwoSidedIdeal (Matrix (Fin τ.1) (Fin τ.1) K) := TwoSidedIdeal.mk' {y | ∃ x, pi σ x = 0 ∧ pi τ x = y} ⟨0, by simp⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, h', rfl⟩; exact ⟨a + b, by simp [h, h']⟩) (by rintro _ ⟨a, h, rfl⟩; exact ⟨-a, by simp [h]⟩)
    (by rintro y _ ⟨a, h, rfl⟩; obtain ⟨b, rfl⟩ := surjective_of_irreducible hτ y; exact ⟨b * a, by simp [h]⟩)
    (by rintro _ y ⟨a, h, rfl⟩; obtain ⟨b, rfl⟩ := surjective_of_irreducible hτ y; exact ⟨a * b, by simp [h]⟩)
  have hI : ∀ y, y ∈ I ↔ ∃ x, pi σ x = 0 ∧ pi τ x = y := fun y => by simp [I]
  rcases eq_bot_or_eq_top I with e | e
  · exfalso
    obtain ⟨s, hs⟩ := (surjective_of_irreducible hσ).hasRightInverse
    have h1 : ∀ a, pi τ (s (pi σ a)) = pi τ a := fun a => by
      have := (hI _).2 ⟨s (pi σ a) - a, by rw [map_sub, hs, sub_self], rfl⟩
      rwa [e, TwoSidedIdeal.mem_bot, map_sub, sub_eq_zero] at this
    let f : Matrix (Fin σ.1) (Fin σ.1) K →ₐ[K] Matrix (Fin τ.1) (Fin τ.1) K :=
      { toFun := fun y => pi τ (s y)
        map_one' := by simpa using h1 1
        map_zero' := by simpa using h1 0
        map_mul' := fun a b => by simpa [hs a, hs b] using h1 (s a * s b)
        map_add' := fun a b => by simpa [hs a, hs b] using h1 (s a + s b)
        commutes' := fun c => by simpa only [AlgHom.commutes] using h1 (algebraMap _ _ c) }
    have hf : Function.Bijective f := ⟨f.toRingHom.injective, fun y => by obtain ⟨b, rfl⟩ := surjective_of_irreducible hτ y; exact ⟨_, h1 b⟩⟩
    refine h (funext fun g => ?_)
    rw [MatrixRepresentation₂.tr, MatrixRepresentation₂.tr, ← pi_of, ← pi_of, ← h1]
    exact (Matrix.trace_map (AlgEquiv.ofBijective f hf) _).symm
  · exact (hI 1).1 (e ▸ TwoSidedIdeal.mem_top _)
theorem k2_indep [CharZero K] {ι : Type} [Fintype ι] (σ : ι → MatrixRepresentation₂ K G) (hσ : ∀ i, (σ i).Irr) (t : ι → K) (h : ∀ g, ∑ i, t i * (σ i).tr g = 0)
    (τ : MatrixRepresentation₂ K G) (hτ : τ.Irr) : ∑ i with (σ i).tr = τ.tr, t i = 0 := by
  have h1 : ∀ s : Finset ι, ∃ x, pi τ x = 1 ∧ ∀ i ∈ s, (σ i).tr ≠ τ.tr → pi (σ i) x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert a s _ ih =>
      obtain ⟨x, u, v⟩ := ih
      by_cases e : (σ a).tr = τ.tr
      · exact ⟨x, u, by simpa [e] using v⟩
      obtain ⟨y, u', v'⟩ := sep (hσ a) hτ e
      refine ⟨x * y, by simp [u, v'], fun i hi e => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [u']
      · simp [v i hi e]
  obtain ⟨x, u, v⟩ := h1 Finset.univ
  have h2 : ∀ ρ : MatrixRepresentation₂ K G, (pi ρ x).trace = x.coeff.sum fun g c => c * ρ.tr g := fun ρ => by
    simp [pi, MonoidAlgebra.lift_apply, Finsupp.sum, MatrixRepresentation₂.tr, Matrix.trace_sum]
  have h3 : ∑ i, t i * (pi (σ i) x).trace = 0 := by
    simp only [h2, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun g _ => by simp only [mul_left_comm (t _), ← Finset.mul_sum, h, mul_zero]
  have h4 : (τ.1 : K) ≠ 0 := Nat.cast_ne_zero.2 (by have := hτ.1; omega)
  refine mul_right_cancel₀ h4 ?_
  rw [zero_mul, ← h3, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with e
  · rw [h2, e, ← h2, u]; simp
  · simp [v i (Finset.mem_univ _) e]
theorem k2_holds : K2 := by
  intro K G _ _ _ _ M _ dg N d ρ _ hI hT
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  let ψ : AddChar (ZMod M) K := AddChar.zmodChar M hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root M hζ
  let χ : ZMod M → Multiplicative (ZMod M) →* K := fun k => (ψ.mulShift k).toMonoidHom
  have hχ : ∀ k x, χ k x = ψ (k * x.toAdd) := fun _ _ => rfl
  let St : Fin N → AddSubgroup (ZMod M) := fun i =>
    { carrier := {a | ∀ k, (∀ g, (ρ i g).val.trace = χ k (dg g) * (ρ i g).val.trace) → k * a = 0}
      zero_mem' := fun k _ => mul_zero _
      add_mem' := fun ha hb k hk => by rw [mul_add, ha k hk, hb k hk, add_zero]
      neg_mem' := fun ha k hk => by rw [mul_neg, ha k hk, neg_zero] }
  have hc : ∀ i, ∃ c : ℕ, ∀ a : ℕ, c ∣ a ↔ (a : ZMod M) ∈ St i := fun i =>
    ⟨addOrderOf ((1 : ZMod M) : ZMod M ⧸ St i), fun a => by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_one]⟩
  choose c hc using hc
  refine ⟨c, fun i => (hc i M).2 (by simp), fun a => ⟨fun i g hg ha => ?_, fun t ht i ha => ?_⟩⟩
  · by_contra h0
    refine ha ((hc i a).2 fun k hk => ?_)
    have := hk g
    rw [hg, hχ, toAdd_ofAdd, eq_comm, mul_eq_right₀ h0] at this
    exact (hψ.zmod_char_eq_one_iff M _).1 this
  · let σ : Fin N × ZMod M → MatrixRepresentation₂ K G := fun x => MatrixRepresentation₂.tw ⟨d x.1, ρ x.1⟩ ((χ x.2).comp dg).toHomUnits
    have hσ : ∀ x g, (σ x).tr g = χ x.2 (dg g) * (ρ x.1 g).val.trace := fun x g => MatrixRepresentation₂.tw_tr _ _ _
    have := k2_indep σ (fun x => MatrixRepresentation₂.tw_irr _ (hI x.1)) (fun x => t x.1 * ψ (-(x.2 * a))) (fun g => ?_) ⟨d i, ρ i⟩ (hI i)
    · rw [Finset.sum_congr rfl (g := fun _ => t i) fun x hx => ?_, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at this
      · refine this.resolve_left (Finset.ne_empty_of_mem (a := (i, 0)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun g => ?_⟩))
        rw [hσ, hχ]; simp [MatrixRepresentation₂.tr]
      · obtain ⟨j, k⟩ := x
        have h1 : ∀ g, (ρ i g).val.trace = χ k (dg g) * (ρ j g).val.trace := fun g => ((hσ _ g).symm.trans (congrFun (Finset.mem_filter.1 hx).2 g)).symm
        obtain rfl := hT i j _ h1
        simp [(hc i a).1 ha k h1]
    · have e : ∑ x : Fin N × ZMod M, t x.1 * ψ (-(x.2 * a)) * (σ x).tr g = (∑ i, t i * (ρ i g).val.trace) * ∑ k, ψ (k * ((dg g).toAdd - a)) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hσ, hχ, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      rw [e, AddChar.sum_mulShift _ hψ]
      split_ifs with h
      · rw [ht g (by rw [← sub_eq_zero.1 h]; rfl), zero_mul]
      · simp
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
