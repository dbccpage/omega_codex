import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
theorem sz_ind {p : ℕ} [Fact p.Prime] {G P : Type} [Group G] [Group P] [Finite P] (ρ : G →* MulAut P) (H : Subgroup G) (hP : IsPGroup p P) (hi : ¬ p ∣ H.index) (K : Subgroup P) :
    (∀ x, ∀ a ∈ K, ρ x a ∈ K) → (∀ h ∈ H, ∀ a ∈ K, ρ h a = a) → ∀ c : G → P, (∀ x, c x ∈ K) → (∀ x y, c (x * y) = c x * ρ x (c y)) → (∀ h ∈ H, c h = 1) → ∃ a, ∀ x, c x = a * (ρ x a)⁻¹ := by
  induction K using WellFoundedLT.induction with | _ K ih => ?_
  intro st fx c m co tr
  by_cases o : K = ⊥
  · exact ⟨1, fun x => by simpa [o] using m x⟩
  have := hP.isNilpotent
  have : H.FiniteIndex := ⟨fun e => hi (e ▸ dvd_zero p)⟩
  have := Fintype.ofFinite (G ⧸ H)
  let r : G → K →* K := fun x => ((ρ x).toMonoidHom.comp K.subtype).codRestrict K fun a => st x a a.2
  let f : G → Abelianization K := fun x => .of ⟨c x, m x⟩
  have f1 : ∀ x y, f (x * y) = f x * Abelianization.map (r x) (f y) := fun x y => by
    rw [Abelianization.map_of, ← map_mul]
    exact congrArg _ (Subtype.ext (co x y))
  have f2 : ∀ x (q : G ⧸ H), f (x • q).out = f (x * q.out) := fun x q => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (x * q.out)
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out] at e
    exact congrArg Abelianization.of (Subtype.ext (show c _ = c _ by rw [e, co _ h.1, tr _ h.2, map_one, mul_one, smul_eq_mul]))
  have su : Function.Surjective (Abelianization.of : K →* _) := QuotientGroup.mk_surjective
  let w := ((hP.to_subgroup K).of_surjective _ su).powEquiv' hi
  have w1 : ∀ z, w z = z ^ H.index := fun _ => rfl
  obtain ⟨A, hA⟩ := w.surjective (∏ q : G ⧸ H, f q.out)
  obtain ⟨a, rfl⟩ := su A
  have f3 : ∀ x, f x * Abelianization.map (r x) (.of a) = .of a := fun x => w.injective <| by
    rw [hA, w1, mul_pow, ← map_pow (Abelianization.map (r x)), ← w1 (.of a), hA]
    conv_rhs => rw [← Equiv.prod_comp (MulAction.toPerm x) fun q : G ⧸ H => f q.out]
    simp only [MulAction.toPerm_apply, f2, f1, Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ, index, Nat.card_eq_fintype_card]
  obtain ⟨b, hb⟩ := ih ⁅K, K⁆ (Group.IsSolvable.commutator_lt_of_ne_bot o) (fun x => by
      have s : K.map (ρ x).toMonoidHom ≤ K := map_le_iff_le_comap.2 (st x)
      exact map_le_iff_le_comap.1 ((map_commutator K K _).le.trans (commutator_mono s s)))
    (fun h t z u => fx h t z ((Group.IsSolvable.commutator_lt_of_ne_bot o).le u)) (fun x => a.1⁻¹ * (c x * ρ x a)) (fun x => by
      rw [← map_subtype_commutator, ← Abelianization.ker_of]
      refine ⟨a⁻¹ * (⟨c x, m x⟩ * r x a), ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, ← Abelianization.map_of, f3, map_inv, inv_mul_cancel])
    (fun x y => by simp [co, mul_assoc]) fun h t => by simp [tr h t, fx h t a a.2]
  refine ⟨a * b, fun x => ?_⟩
  rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc b, ← hb]
  group
theorem sz_holds : PrimeToPCocycles := by
  intro p _ G P _ _ _ ρ H c hP n hi co tr
  let K : Subgroup P := ⨅ h : H, (ρ h).toMonoidHom.eqLocus (.id P)
  have k : ∀ a, a ∈ K ↔ ∀ h ∈ H, ρ h a = a := fun a => mem_iInf.trans ⟨fun o h t => o ⟨h, t⟩, fun o h => o h h.2⟩
  have e : ∀ h x : G, h * x = x * (x⁻¹ * h * x) := fun h x => by group
  refine sz_ind ρ H hP hi K (fun x a o => (k _).2 fun h t => ?_) (fun h t a o => (k a).1 o h t) c (fun x => (k _).2 fun h t => ?_) co tr
  · rw [← MulAut.mul_apply, ← map_mul, e, map_mul, MulAut.mul_apply, (k a).1 o _ (n.conj_mem' h t x)]
  · have := co h x
    rw [e, co, tr _ (n.conj_mem' h t x), tr h t] at this
    simpa using this.symm
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
