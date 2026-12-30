import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Module LinearMap

def twistedShift {K Γ : Type} [Field K] [Group Γ] (c : K) (t : Γ) : Module.End K (Γ → K) := c • LinearMap.funLeft K K (t * ·)

theorem twistedShift_pow_apply {K Γ : Type} [Field K] [Group Γ] (c : K) (t : Γ) (n : ℕ) (x : Γ → K) (σ : Γ) : (twistedShift c t ^ n) x σ = c ^ n * x (t ^ n * σ) := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change c * (twistedShift c t ^ n) x (t * σ) = _
    rw [ih, pow_succ' c, pow_succ t, mul_assoc, mul_assoc]

theorem twistedShift_sub_one_eq_zero_of_sq {K Γ : Type} [Field K] [CharZero K] [Group Γ] [Finite Γ] (c : K) (t : Γ) (x : Γ → K) (h : (twistedShift c t - 1) ((twistedShift c t - 1) x) = 0) : (twistedShift c t - 1) x = 0 := by
  set A := twistedShift c t
  set y := (A - 1) x with hy
  have e : A y = y := by simpa [sub_eq_zero] using h
  have e' : ∀ n, (A ^ n) y = y := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, e, ih]
  have p : ∀ z, (A ^ orderOf t) z = c ^ orderOf t • z := fun z => funext fun σ => by
    rw [twistedShift_pow_apply, pow_orderOf_eq_one, one_mul]; rfl
  by_cases q : c ^ orderOf t = 1
  · have g := congrArg (fun B : Module.End K (Γ → K) => B x) (geom_sum_mul A (orderOf t))
    simp only [Module.End.mul_apply, ← hy, LinearMap.sum_apply, e', LinearMap.sub_apply, p, q, one_smul, Module.End.one_apply, sub_self, Finset.sum_const, Finset.card_range] at g
    rw [← Nat.cast_smul_eq_nsmul K, smul_eq_zero] at g
    exact g.resolve_left (Nat.cast_ne_zero.2 (orderOf_pos t).ne')
  · have g : (c ^ orderOf t - 1) • y = 0 := by rw [sub_smul, ← p, e', one_smul, sub_self]
    exact (smul_eq_zero.1 g).resolve_left (sub_ne_zero.2 q)

theorem map_range_twistedShift_sub_one {K Γ : Type} [Field K] [CharZero K] [Group Γ] [Finite Γ] (c : K) (t : Γ) : (range (twistedShift c t - 1)).map (twistedShift c t - 1) = range (twistedShift c t - 1) := by
  set T := twistedShift c t - 1
  rw [← range_comp]
  refine Submodule.eq_of_le_of_finrank_eq (range_comp_le_range _ _) ?_
  have k : ker (T ∘ₗ T) = ker T := le_antisymm (fun x h => twistedShift_sub_one_eq_zero_of_sq c t x h) (ker_le_ker_comp _ _)
  have a := finrank_range_add_finrank_ker (T ∘ₗ T)
  have b := finrank_range_add_finrank_ker T
  rw [k] at a
  omega

theorem card_le_two_mul_finrank_range_twistedShift {K Γ : Type} [Field K] [CharZero K] [Group Γ] [Finite Γ] (c : K) (t : Γ) (ht : t ≠ 1) : Nat.card Γ ≤ 2 * finrank K (range (twistedShift c t - 1)) := by
  set T := twistedShift c t - 1 with hT
  have := Fintype.ofFinite Γ
  obtain ⟨d, hd⟩ := exists_injective_nat Γ
  have ev : ∀ x σ, T x σ = c * x (t * σ) - x σ := fun x σ => rfl
  have i : Function.Injective (T.rangeRestrict ∘ₗ LinearMap.mulLeft K (fun σ => (d σ : K)) ∘ₗ (ker T).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    ext σ
    have h1 : c * (d (t * σ) * x.1 (t * σ)) - d σ * x.1 σ = 0 := congrFun (congrArg Subtype.val h) σ
    have h2 : c * x.1 (t * σ) - x.1 σ = 0 := congrFun x.2 σ
    have h3 : ((d (t * σ) : K) - d σ) * x.1 σ = 0 := by linear_combination h1 - d (t * σ) * h2
    refine (mul_eq_zero.1 h3).resolve_left fun e => ht ?_
    simpa using hd (Nat.cast_injective (sub_eq_zero.1 e))
  have a := LinearMap.finrank_le_finrank_of_injective i
  have b := finrank_range_add_finrank_ker T
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at b
  omega

theorem cyclotomicCharacter_eq_one_of_fixesPowerRoots {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Ω ≃+* Ω) (h : FixesPowerRootsOfUnity p s) : cyclotomicCharacter Ω p s = 1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [← cyclotomicCharacter.spec p s z hz.pow_eq_one, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_one, h m z hz.pow_eq_one]

def fixingPrimePowerRootsOfUnity (l : ℕ) (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] : Subgroup (Ω ≃ₐ[F] Ω) where
  carrier := {g | FixesPowerRootsOfUnity l g}
  one_mem' _ _ _ := rfl
  mul_mem' ha hb n z e := by rw [AlgEquiv.mul_apply, hb n z e, ha n z e]
  inv_mem' {g} h n z e := g.injective (by rw [h n z e]; exact g.apply_symm_apply z)

theorem conj_mem_fixingPrimePowerRootsOfUnity {l : ℕ} {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (s g : Ω ≃ₐ[F] Ω) (h : g ∈ fixingPrimePowerRootsOfUnity l F Ω) : s * g * s⁻¹ ∈ fixingPrimePowerRootsOfUnity l F Ω := fun n z e => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h n (s⁻¹ z) (by rw [← map_pow, e, map_one])]
  exact s.apply_symm_apply z

theorem subnormalKummerSpanBound_holds : SubnormalKummerSpanBound := by
  intro l _ F Ω _ _ _ _ _ f hf M _ _ a n B _ ht hB s hs hM
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have fx : ∀ g ∈ M.fixingSubgroup, ∀ x : M, g x = x := fun g h x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2
  have nm : M.fixingSubgroup.Normal := M.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  set t := (AlgEquiv.restrictNormalHom M s)⁻¹ with htd
  have t1 : t ≠ 1 := fun e => hM (M.restrictNormalHom_ker ▸ inv_eq_one.1 e)
  set T := twistedShift ((cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) : ℚ_[l]) t - 1 with hT
  let v : (Ω ≃ₐ[F] Ω) → (M ≃ₐ[F] M) → ℚ_[l] := fun g σ => f g (σ a)
  have cj : ∀ g : Ω ≃ₐ[F] Ω, FixesPowerRootsOfUnity l g → T (v g) = v (s * g * s⁻¹) - v g := fun g h => funext fun σ => by
    have e : s ((t * σ) a : M) = σ a := by
      have := s.restrictNormal_commutes M ((t * σ) a)
      change ((AlgEquiv.restrictNormalHom M s * (t * σ)) a : Ω) = _ at this
      rw [htd, mul_inv_cancel_left] at this
      exact this.symm
    have := hf.cj g (s * g * s⁻¹) s.toRingEquiv ((t * σ) a : M) h fun x => by simp
    change f _ (s _) = _ at this
    rw [e] at this
    change _ * f g _ - f g _ = f _ _ - f g _
    rw [this]
  have ad : ∀ g ∈ M.fixingSubgroup, ∀ h ∈ M.fixingSubgroup, g ∈ fixingPrimePowerRootsOfUnity l F Ω → h ∈ fixingPrimePowerRootsOfUnity l F Ω → v (g * h) = v g + v h := fun g g1 h h1 g2 h2 => funext fun σ => by
    obtain ⟨κ, -, k⟩ := hf.co (σ a)
    have e := (k g (fx g g1 _)).2 h (fx h h1 _)
    rw [cyclotomicCharacter_eq_one_of_fixesPowerRoots g.toRingEquiv g2, (k g (fx g g1 _)).1 g2, (k h (fx h h1 _)).1 h2, (k _ (fx _ (mul_mem g1 h1) _)).1 (mul_mem g2 h2)] at e
    simpa using e
  have key : range T ≤ ConjugateKummerClassSpan l f a B := by
    induction n generalizing B with
    | zero => rw [show B = ⊤ from hB, ht]; exact le_top
    | succ n ih =>
      obtain ⟨-, A, le, h, hA⟩ := hB
      have i := ih A hA (le hs)
      rcases h with h | h
      · refine i.trans (Submodule.span_le.2 ?_)
        rintro _ ⟨g, g0, g1, g2, rfl⟩
        obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h g0
        have : v (g ^ m) ∈ ConjugateKummerClassSpan l f a B := Submodule.subset_span ⟨_, hm.1, pow_mem g1 m, pow_mem (show g ∈ fixingPrimePowerRootsOfUnity l F Ω from g2) m, rfl⟩
        rw [show v (g ^ m) = (m : ℚ_[l]) • v g from funext fun σ => hf.pow g _ m g2] at this
        exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m0.ne')).1 this
      · rw [← map_range_twistedShift_sub_one]
        refine (Submodule.map_mono i).trans (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
        rintro _ ⟨g, g0, g1, g2, rfl⟩
        have u1 := mul_mem (nm.conj_mem g g1 s) (inv_mem g1)
        have u2 := mul_mem (conj_mem_fixingPrimePowerRootsOfUnity s g g2) (inv_mem (show g ∈ fixingPrimePowerRootsOfUnity l F Ω from g2))
        have e := ad _ u1 g g1 u2 g2
        rw [inv_mul_cancel_right] at e
        change T (v g) ∈ ConjugateKummerClassSpan l f a B
        rw [cj g g2, e, add_sub_cancel_right]
        refine Submodule.subset_span ⟨_, ?_, u1, u2, rfl⟩
        have : g * s⁻¹ * g⁻¹ ∈ B := h.conj_mem ⟨s⁻¹, le (inv_mem hs)⟩ (inv_mem hs) ⟨g, g0⟩
        simpa only [mul_assoc] using mul_mem hs this
  have r : Nat.card (M ≃ₐ[F] M) ≤ 2 * finrank ℚ_[l] (range T) := card_le_two_mul_finrank_range_twistedShift _ t t1
  refine ⟨r.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono key)), ?_⟩
  by_contra q
  push Not at q
  have z : range T = ⊥ := by
    rw [← map_range_twistedShift_sub_one, eq_bot_iff]
    refine (Submodule.map_mono key).trans (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    rintro _ ⟨g, g0, g1, g2, rfl⟩
    change T (v g) = 0
    rw [cj g g2, sub_eq_zero]
    exact funext (q g g0 g1 g2)
  rw [z, finrank_bot] at r
  exact absurd r (Nat.not_le.2 Nat.card_pos)
end ProPGrothendieck.Birational₂
