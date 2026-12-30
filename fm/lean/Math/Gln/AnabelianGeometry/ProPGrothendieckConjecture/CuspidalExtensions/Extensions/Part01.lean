import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
theorem exists_toAddCircle_eq_of_nsmul_eq_zero (N : ℕ) [NeZero N] (x : UnitAddCircle) (h : N • x = 0) : ∃ j : ZMod N, ZMod.toAddCircle j = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h' : ((N • y : ℝ) : UnitAddCircle) = 0 := h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
  refine ⟨m, ?_⟩
  rw [ZMod.toAddCircle_intCast]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  congr 1
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
  rw [hm]; field_simp
theorem exists_zmod_lift_of_nsmul_eq_zero {B : Type} [AddCommGroup B] (N : ℕ) [NeZero N] (h : B →+ UnitAddCircle) (H : ∀ b, N • h b = 0) :
    ∃ l : B →+ ZMod N, ∀ b, ZMod.toAddCircle (l b) = h b := by
  choose l hl using fun b => exists_toAddCircle_eq_of_nsmul_eq_zero N _ (H b)
  exact ⟨AddMonoidHom.mk' l fun a b => ZMod.toAddCircle_injective N (by rw [map_add, hl, hl, hl, map_add]), hl⟩
theorem zmod_nsmul_eq_zero_of_dvd (N M : ℕ) (h : N ∣ M) (x : ZMod N) : M • x = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 h, zero_mul]
theorem functionalsExtendToMeasures_holds : FunctionalsExtendToMeasures := by
  classical
  intro p _ X I _ _ _ Z h0 hadd hθ
  have nz (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let j (k : ℕ) : (I → LocallyConstant X (ZMod (p ^ k))) →+ (I → X → UnitAddCircle) :=
    AddMonoidHom.mk' (fun ψ i t => ZMod.toAddCircle (ψ i t)) fun a b => by funext i t; simp
  have up (k k' : ℕ) (hk : k ≤ k') ψ r (h : Z k ψ r) : ∃ ψ' r', Z k' ψ' r' ∧ j k' ψ' = j k ψ ∧ ZMod.toAddCircle r' = ZMod.toAddCircle r := by
    obtain ⟨l, hl⟩ := exists_zmod_lift_of_nsmul_eq_zero (p ^ k') (ZMod.toAddCircle (N := p ^ k)) fun b => by rw [← map_nsmul, zmod_nsmul_eq_zero_of_dvd _ _ (pow_dvd_pow p hk), map_zero]
    exact ⟨fun i => (ψ i).map l, l r, hθ k k' l ψ _ r h fun _ _ => rfl, funext fun i => funext fun t => hl _, hl _⟩
  let Γ : AddSubgroup ((I → X → UnitAddCircle) × UnitAddCircle) :=
    { carrier := {y | y = 0 ∨ ∃ k ψ r, Z k ψ r ∧ y = (j k ψ, ZMod.toAddCircle r)}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro _ _ (rfl | ⟨k, ψ, r, h, rfl⟩) hb
        · rwa [zero_add]
        rcases hb with rfl | ⟨k', ψ', r', h', rfl⟩
        · rw [add_zero]; exact Or.inr ⟨k, ψ, r, h, rfl⟩
        obtain ⟨a, b, c1, c2, c3⟩ := up k (k + k') (by omega) ψ r h
        obtain ⟨a', b', d1, d2, d3⟩ := up k' (k + k') (by omega) ψ' r' h'
        exact Or.inr ⟨_, _, _, hadd _ _ _ _ _ c1 d1, by rw [map_add, map_add, c2, c3, d2, d3]; rfl⟩
      neg_mem' := by
        rintro _ (rfl | ⟨k, ψ, r, h, rfl⟩)
        · exact Or.inl neg_zero
        · exact Or.inr ⟨k, -ψ, -r, hθ k k (-AddMonoidHom.id _) ψ _ r h fun _ _ => rfl, by rw [map_neg, map_neg]; rfl⟩ }
  have inj : Function.Injective ((AddMonoidHom.fst _ _).comp Γ.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, rfl | ⟨k, ψ, r, h, rfl⟩⟩ hy
    · rfl
    have hy' : j k ψ = 0 := hy
    obtain rfl : ψ = 0 := by
      ext i t
      exact ZMod.toAddCircle_injective _ ((congrFun (congrFun hy' i) t).trans (map_zero _).symm)
    obtain rfl := h0 k r h
    exact Subtype.ext (by simp)
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom _ inj ((AddMonoidHom.snd _ _).comp Γ.subtype)
  have ex (k : ℕ) := exists_zmod_lift_of_nsmul_eq_zero (p ^ k) (f.comp (j k)) fun b => by
    rw [← map_nsmul, show (p ^ k) • b = 0 by ext i t; exact zmod_nsmul_eq_zero_of_dvd _ _ dvd_rfl _, map_zero]
  choose l hl using ex
  refine ⟨fun i k φ => l k (Pi.single i φ), fun i => ⟨fun k φ ψ => by beta_reduce; rw [Pi.single_add, map_add], fun k k' θ φ ψ h => ?_⟩, fun k ψ r h => ?_⟩
  · obtain ⟨c, hc⟩ := exists_toAddCircle_eq_of_nsmul_eq_zero (p ^ k) (ZMod.toAddCircle (θ 1)) (by rw [← map_nsmul, ← map_nsmul, zmod_nsmul_eq_zero_of_dvd _ _ dvd_rfl, map_zero, map_zero])
    have e (x : ZMod (p ^ k)) : ZMod.toAddCircle (θ x) = c.val • ZMod.toAddCircle x := by
      have h1 : x = x.val • (1 : ZMod (p ^ k)) := by simp
      rw [h1, map_nsmul, map_nsmul, ← hc, ← map_nsmul, ← map_nsmul]
      congr 1; simp [mul_comm]
    apply ZMod.toAddCircle_injective
    rw [e, hl, hl, ← map_nsmul, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_nsmul]
    congr 1
    funext i' t
    change ZMod.toAddCircle (Pi.single (M := fun _ => LocallyConstant X (ZMod (p ^ k'))) i ψ i' t) = c.val • ZMod.toAddCircle (Pi.single (M := fun _ => LocallyConstant X (ZMod (p ^ k))) i φ i' t)
    by_cases hi : i' = i
    · subst hi; simp [h, e]
    · simp [hi]
  · apply ZMod.toAddCircle_injective
    rw [← map_sum, Finset.univ_sum_single, hl]
    exact DFunLike.congr_fun hf ⟨_, Or.inr ⟨k, ψ, r, h, rfl⟩⟩
theorem cuspidal_extension_lemma_two : OneMeasureBoundsAll := by
  classical
  intro p _ X I _ _ _ R x o hx ho H
  have o0 (i k) : o i k 0 = 0 := by simpa using (ho i).1 k 0 0
  obtain ⟨m, hm, h⟩ := functionalsExtendToMeasures_holds p X Unit (fun k φ r => ∃ ψ : I → LocallyConstant X (ZMod (p ^ k)), (∀ i s t, R s t → ψ i s = ψ i t) ∧
      (∀ t, φ () t = ∑ i, (ψ i (x i t) - ψ i t)) ∧ r = ∑ i, o i k (ψ i))
    (by rintro k _ ⟨ψ, a, b, rfl⟩; exact H k ψ a fun t => (b t).symm)
    (by
      rintro k φ φ' _ _ ⟨ψ, a, b, rfl⟩ ⟨ψ', a', b', rfl⟩
      refine ⟨ψ + ψ', fun i s t h => by simp [a i s t h, a' i s t h], fun t => ?_, by simp [(ho _).1, Finset.sum_add_distrib]⟩
      simp only [Pi.add_apply, LocallyConstant.add_apply, b, b', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (by
      rintro k k' θ φ φ' _ ⟨ψ, a, b, rfl⟩ h
      refine ⟨fun i => (ψ i).map θ, fun i s t h => congrArg θ (a i s t h), fun t => by simp [h, b], ?_⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => ((ho i).2 k k' θ _ _ fun _ => rfl).symm)
  refine ⟨m (), hm (), fun i k φ ψ h1 h2 => ?_⟩
  have := h k (fun _ => ψ - φ) _ ⟨Pi.single i φ, fun i' s t hr => by by_cases hi : i' = i <;> simp [hi, h1 s t hr], fun t => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, ← h2]; rfl, rfl⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, o0]) (by simp)] at this
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.single_eq_same] at this
  rw [← this, eq_sub_iff_add_eq, ← (hm _).1, sub_add_cancel]
theorem thD4 : D4 := by
  intro p _ Q _ _ _ q m hm H
  obtain ⟨m', h1, h2⟩ := cuspidal_extension_lemma_two p Q Unit (fun s t => s = t * q) (fun _ t => q * t) (fun _ => m) (fun _ => continuous_const_mul q) (fun _ => hm)
    fun k ψ a b => by
      simp only [Finset.univ_unique, Finset.sum_singleton] at b ⊢
      exact H k _ (fun t => a _ _ _ rfl) fun t => sub_eq_zero.1 (b t)
  exact ⟨m', h1, fun k φ ψ a b => h2 () k φ ψ (by rintro _ t rfl; exact a t) b⟩
end ProPGrothendieck.CuspidalExtension
