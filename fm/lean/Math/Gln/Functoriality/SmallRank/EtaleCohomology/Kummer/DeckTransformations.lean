import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' Y₁ Y₁' Z : SmallScheme₂}
theorem kap_fn_comp (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  rw [fn, Scheme.Hom.comp_appTop]; rfl
theorem kap_fn_id (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]
theorem kap_fn_pow (a : X ⟶ Y) (t : Γ(Y, ⊤)) (n : ℕ) : fn a (t ^ n) = fn a t ^ n := map_pow a.appTop.hom _ _
theorem kap_fn_mul (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul a.appTop.hom _ _
theorem kap_expand_finite (n : ℕ) (hn : n ≠ 0) : (Polynomial.expand ℤ n).toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite (fun q => ?_) (RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ _) ?_)
  · induction q using Polynomial.induction_on with
    | C a => simpa using (Polynomial.expand ℤ n).toRingHom.isIntegralElem_map (x := Polynomial.C a)
    | add p q hp hq => exact hp.add _ hq
    | monomial k a h =>
      rw [pow_succ, ← mul_assoc]
      exact h.mul _ ⟨Polynomial.X ^ n - Polynomial.C Polynomial.X, Polynomial.monic_X_pow_sub_C _ hn, by simp⟩
  · rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ (Polynomial ℤ)), RingHom.finiteType_algebraMap]
    infer_instance
theorem kap_model (n : ℕ) (u : Γ(Y, ⊤)) :
    ∃ (Y' : SmallScheme₂) (π : Y' ⟶ Y) (z : Γ(Y', ⊤)), IsKum n π z u ∧ (n ≠ 0 → IsFinite π) := by
  let t : Γ(Sp (Polynomial ℤ), ⊤) := (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X
  have U : ∀ (T : SmallScheme₂) (s : Γ(T, ⊤)), ∃! a : T ⟶ Sp (Polynomial ℤ), fn a t = s := fun T s => by
    obtain ⟨a, ⟨-, h⟩, h'⟩ := isA1_spec ℤ T (specZIsTerminal.from T) fun _ => s
    exact ⟨a, h (), fun b hb => h' b ⟨specZIsTerminal.hom_ext _ _, fun _ => hb⟩⟩
  let p := specMapOfRingHom₂ (Polynomial.expand ℤ n).toRingHom
  have hp : fn p t = t ^ n := by
    have := congrArg (fun f => f.hom Polynomial.X)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.expand ℤ n).toRingHom))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    refine this.symm.trans ?_
    rw [← map_pow]; congr 1; simp
  obtain ⟨a, ha, -⟩ := U Y u
  refine ⟨pullback a p, pullback.fst a p, fn (pullback.snd a p) t, ⟨?_, fun T g s hs => ?_⟩, fun hn => ?_⟩
  · rw [← kap_fn_pow, ← hp, ← kap_fn_comp, ← pullback.condition, kap_fn_comp, ha]
  · obtain ⟨b, hb, hb'⟩ := U T s
    have w : g ≫ a = b ≫ p := (U T (s ^ n)).unique (by rw [kap_fn_comp, ha, hs]) (by rw [kap_fn_comp, hp, kap_fn_pow, hb])
    refine ⟨pullback.lift g b w, ⟨pullback.lift_fst _ _ _, by rw [← kap_fn_comp, pullback.lift_snd, hb]⟩, ?_⟩
    rintro c ⟨h1, h2⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst, h1]
    · rw [pullback.lift_snd]; exact hb' _ ((kap_fn_comp _ _ _).trans h2)
  · have : IsFinite p := (IsFinite.SpecMap_iff _).2 (kap_expand_finite n hn)
    infer_instance
variable {n : ℕ} {π : Y' ⟶ Y} {z : Γ(Y', ⊤)} {u ζ : Γ(Y, ⊤)}
theorem kap_ext (h : IsKum n π z u) {T : SmallScheme₂} {a b : T ⟶ Y'} (h₁ : a ≫ π = b ≫ π) (h₂ : fn a z = fn b z) : a = b :=
  (h.2 T (b ≫ π) (fn b z) (by rw [← kap_fn_pow, h.1, kap_fn_comp])).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
theorem kap_finite (h : IsKum n π z u) (hn : n ≠ 0) : IsFinite π := by
  obtain ⟨Y₀, π₀, z₀, h₀, hf⟩ := kap_model n u
  have := hf hn
  obtain ⟨e, ⟨e₁, e₂⟩, -⟩ := h₀.2 _ π z h.1
  obtain ⟨e', ⟨e₁', e₂'⟩, -⟩ := h.2 _ π₀ z₀ h₀.1
  have : IsIso e := ⟨e', kap_ext h (by simp [e₁, e₁']) (by rw [kap_fn_comp, e₂', e₂, kap_fn_id]),
    kap_ext h₀ (by simp [e₁, e₁']) (by rw [kap_fn_comp, e₂, e₂', kap_fn_id])⟩
  rw [← e₁]; infer_instance
structure kap_Deck (π : Y' ⟶ Y) (z : Γ(Y', ⊤)) (ζ : Γ(Y, ⊤)) (σ : Y' ⟶ Y') : Prop where
  w : σ ≫ π = π
  z : fn σ z = fn π ζ * z
theorem kap_exists_deck (h : IsKum n π z u) (hζ : ζ ^ n = 1) : ∃ σ, kap_Deck π z ζ σ := by
  obtain ⟨σ, ⟨a, b⟩, -⟩ := h.2 _ π (fn π ζ * z) (by
    rw [mul_pow, ← kap_fn_pow, hζ, h.1]; simp [fn])
  exact ⟨σ, a, b⟩
theorem kap_fib_field {Ω R : Type} [Field Ω] [IsAlgClosed Ω] [Tor Λ n] {ω U : Ω} (hω : Prim n ω) (hU : U ≠ 0)
    (val : R → Ω) (nx : R → R) (inj : Function.Injective val) (h₁ : ∀ r, val r ^ n = U)
    (h₂ : ∀ s, s ^ n = U → ∃ r, val r = s) (h₃ : ∀ r, val (nx r) = ω * val r) : ∃ (idx : R → Λ) (r₀ : R),
    (∀ r, idx (nx r) = idx r + 1) ∧ ∀ P : R → Prop, P r₀ → (∀ r, P r → P (nx r)) → ∀ r, P r := by
  have hn : n ≠ 0 := Tor.ne Λ
  have : NeZero n := ⟨hn⟩
  have hp : IsPrimitiveRoot ω n := IsPrimitiveRoot.mk_of_lt ω (Nat.pos_of_ne_zero hn) hω.1
    fun l a b e => (hω.2 l a b).ne_zero (sub_eq_zero.2 e)
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq U (Nat.pos_of_ne_zero hn)
  obtain ⟨r₀, rfl⟩ := h₂ s₀ hs₀
  have h0 : val r₀ ≠ 0 := fun e => hU (by rw [← hs₀, e, zero_pow hn])
  have H : ∀ r, ∃ i : ℕ, val r = ω ^ i * val r₀ := fun r => by
    obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one (ξ := val r / val r₀) (by rw [div_pow, h₁, h₁, div_self hU])
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ h0]⟩
  choose i hi using H
  refine ⟨fun r => (i r : Λ), r₀, fun r => ?_, fun P P₀ hP r => ?_⟩
  · have e : ω ^ i (nx r) = ω ^ (i r + 1) :=
      mul_right_cancel₀ h0 (by rw [← hi, h₃, hi r]; ring)
    rw [(hp.isOfFinOrder hn).pow_eq_pow_iff_modEq, ← hp.eq_orderOf] at e
    have c : ∀ j : ℕ, (j : Λ) = (j % n : ℕ) := fun j => by
      conv_lhs => rw [← Nat.mod_add_div j n]
      rw [Nat.cast_add, Nat.cast_mul, Tor.tor (n := n), zero_mul, add_zero]
    dsimp only
    rw [c (i (nx r)), e, ← c, Nat.cast_succ]
  · have : ∀ (k : ℕ) r, val r = ω ^ k * val r₀ → P r := by
      intro k
      induction k with
      | zero => intro r hr; rw [inj (hr.trans (by simp) : val r = val r₀)]; exact P₀
      | succ k ih =>
        intro r hr
        obtain ⟨r', hr'⟩ := h₂ (ω ^ k * val r₀) (by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hω.1, one_pow, one_mul, h₁])
        rw [inj (hr.trans (by rw [h₃, hr']; ring) : val r = val (nx r'))]
        exact hP _ (ih _ hr')
    exact this _ r (hi r)
theorem kap_fib [Tor Λ n] (h : IsKum n π z u) (hζ : Prim n ζ) (hu : IsUnit u) {σ} (hσ : kap_Deck π z ζ σ) (x : GPt Y) :
    ∃ (idx : {r // r ≫ π = x.x} → Λ) (r₀ : {r // r ≫ π = x.x}),
    (∀ r, idx ⟨r.1 ≫ σ, by rw [Category.assoc, hσ.w, r.2]⟩ = idx r + 1) ∧ ∀ P : {r // r ≫ π = x.x} → Prop, P r₀ →
      (∀ r, P r → P ⟨r.1 ≫ σ, by rw [Category.assoc, hσ.w, r.2]⟩) → ∀ r, P r := by
  let φ : Γ(Sp x.Ω, ⊤) ≃+* x.Ω := (Scheme.ΓSpecIso (.of x.Ω)).commRingCatIsoToRingEquiv
  refine kap_fib_field (n := n) (ω := φ (fn x.x ζ)) (U := φ (fn x.x u)) ((hζ.fn x.x).map φ.toRingHom)
    ((hu.map x.x.appTop.hom).map φ).ne_zero (fun r => φ (fn r.1 z)) _
    (fun r r' e => Subtype.ext (kap_ext h (r.2.trans r'.2.symm) (φ.injective e))) (fun r => ?_) (fun s hs => ?_)
    fun r => ?_
  · rw [← map_pow, ← kap_fn_pow, h.1, ← kap_fn_comp, r.2]
  · obtain ⟨r, ⟨a, b⟩, -⟩ := h.2 _ x.x (φ.symm s) (φ.injective (by rw [map_pow, φ.apply_symm_apply, hs]))
    exact ⟨⟨r, a⟩, by rw [b, φ.apply_symm_apply]⟩
  · dsimp only
    rw [kap_fn_comp, hσ.z, kap_fn_mul, ← kap_fn_comp, r.2, map_mul]
end EtaleCohomologyTheory
