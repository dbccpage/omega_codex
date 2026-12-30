import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem Mz_pushforward {m : TestFunctionFunctional p X} (hm : IsPadicMeasure₂ m) (f : C(X, Y)) : IsPadicMeasure₂ (fun k φ => m k (φ.comap f) : TestFunctionFunctional p Y) :=
  ⟨fun k φ ψ => hm.1 k (φ.comap f) (ψ.comap f), fun k k' θ _ _ h => hm.2 k k' θ _ _ fun t => h (f t)⟩
theorem Mz_sub_measure {m m' : TestFunctionFunctional p X} (hm : IsPadicMeasure₂ m) (hm' : IsPadicMeasure₂ m') : IsPadicMeasure₂ (fun k φ => m k φ - m' k φ : TestFunctionFunctional p X) :=
  ⟨fun k φ ψ => by simp only [hm.1, hm'.1]; ring, fun k k' θ φ ψ h => by
    simp only [map_sub, hm.2 k k' θ φ ψ h, hm'.2 k k' θ φ ψ h]⟩
theorem Mz_padicInt_smul {m : TestFunctionFunctional p X} (hm : IsPadicMeasure₂ m) (u : ℤ_[p]) : IsPadicMeasure₂ (fun k φ => PadicInt.toZModPow k u * m k φ : TestFunctionFunctional p X) := by
  refine ⟨fun k φ ψ => by simp only [hm.1]; ring, fun k k' θ φ ψ h => ?_⟩
  have : NeZero (p ^ (k + k')) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have H : ∀ j ≤ k + k', PadicInt.toZModPow j u = ((PadicInt.toZModPow (k + k') u).val : ZMod (p ^ j)) := fun j hj => by
    rw [ZMod.natCast_val, PadicInt.cast_toZModPow _ _ hj]
  simp only
  rw [hm.2 k k' θ φ ψ h, H k (by omega), H k' (by omega), ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
end
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
def leftTranslationMap₂ (x : Q) : C(Q, Q) := ⟨fun t => x * t, by fun_prop⟩
theorem isLocallyConstant_comap_leftTranslationMap {R : Type} (φ : LocallyConstant Q R) : IsLocallyConstant fun x : Q => φ.comap (leftTranslationMap₂ x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have := (isCompact_univ (X := Q)).eventually_forall_of_forall_eventually (x₀ := x) (P := fun y t => φ (y * t) = φ (x * t)) fun t _ => by
    have h1 := (φ.isLocallyConstant.comp_continuous (f := fun z : Q × Q => z.1 * z.2) (by fun_prop)).eventually_eq (x, t)
    have h2 := (φ.isLocallyConstant.comp_continuous (f := fun z : Q × Q => x * z.2) (by fun_prop)).eventually_eq (x, t)
    filter_upwards [h1, h2] with z a b using a.trans b.symm
  filter_upwards [this] with y hy
  ext t
  exact hy t trivial
theorem cocycle_twist_sub_eq_translation_sub (h1 : D1) (S : ProPSurfaceGroup p (g + 2) 0 Q) (σ : Q ≃ₜ* Q) (u : ℤ_[p]) (q : Q) (hq : σ q = q) (ha : SameAbelianizationClass p q (S.a 0))
    (e : Q → ℤ_[p]) (he : ∀ x, e (σ x) = u * e x) (c : Q → TestFunctionFunctional p Q) (hc : IsCosetMeasureCocycle q c)
    (hm : ∀ x k r, c x k (LocallyConstant.const _ r) = PadicInt.toZModPow k (e x) * r) :
    ∃ m, IsPadicMeasure₂ m ∧ ∀ x k (φ φ' ψ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ t = φ' (σ t)) →
      (∀ t, ψ t = φ (x * t)) → c (σ x) k φ' - PadicInt.toZModPow k u * c x k φ = m k ψ - m k φ := by
  let s : C(Q, Q) := ⟨σ.symm, σ.symm.continuous_toFun⟩
  have hq' : σ.symm q = q := by rw [σ.symm_apply_eq, hq]
  obtain ⟨m, hm1, hm2⟩ := h1 p g Q S q (fun x k φ => c (σ x) k (φ.comap s) - PadicInt.toZModPow k u * c x k φ) ha
    ⟨fun x => Mz_sub_measure (Mz_pushforward (hc.1 _) s) (Mz_padicInt_smul (hc.1 x) u),
      fun k φ => ((hc.2.1 k (φ.comap s)).comp_continuous σ.continuous_toFun).comp₂ (hc.2.1 k φ)
        fun a b => a - PadicInt.toZModPow k u * b,
      fun x y k φ ψ h h' => by
        simp only
        rw [map_mul, hc.2.2 x y k φ ψ h h', hc.2.2 (σ x) (σ y) k (φ.comap s) (ψ.comap s)
          (fun t => by change φ (σ.symm _) = φ (σ.symm _); rw [map_mul, hq', h])
          (fun t => by change ψ (σ.symm _) = φ (σ.symm _); rw [map_mul, σ.symm_apply_apply, h'])]
        ring⟩
    fun x k r => by
      have : (LocallyConstant.const Q r).comap s = LocallyConstant.const Q r := rfl
      beta_reduce
      rw [this, hm, hm, he, map_mul]
      ring
  refine ⟨m, hm1, fun x k φ φ' ψ h h' h'' => ?_⟩
  have : φ.comap s = φ' := by ext t; change φ (σ.symm t) = _; rw [h', σ.apply_symm_apply]
  rw [← hm2 x k φ ψ h h'', this]
theorem existsUnique_padic_character_of_generators (hk : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g 0 Q) (a b : Fin g → ℤ_[p]) :
    ∃! l : Q →ₜ* Multiplicative ℤ_[p], (∀ i, l (S.a i) = ofAdd (a i)) ∧ ∀ i, l (S.b i) = ofAdd (b i) := by
  obtain ⟨h1, h2, -⟩ := hk.2.2.1 p
  obtain ⟨l, hl, hu⟩ := hk.2.1 p g 0 Q S _ h2 (fun i => ofAdd (a i)) (fun i => ofAdd (b i)) Fin.elim0 (by
    simp [rel])
  exact ⟨l, ⟨hl.1, hl.2.1⟩, fun l' h => hu l' ⟨h.1, h.2, fun i => i.elim0⟩⟩
theorem exists_character_dual_to_b_zero (hk : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p (g + 2) 0 Q) (σ : Q ≃ₜ* Q) (u : ℤ_[p]) (q : Q) (hx : S.HasCuspExponent σ u) (hq : σ q = q) (ha : SameAbelianizationClass p q (S.a 0)) :
    ∃ e : Q →ₜ* Multiplicative ℤ_[p], (∀ i, e (S.a i) = 1) ∧ (∀ i ≠ 0, e (S.b i) = 1) ∧ e (S.b 0) = ofAdd 1 ∧
      ∀ x, toAdd (e (σ x)) = u * toAdd (e x) := by
  obtain ⟨e, ⟨e1, e2⟩, -⟩ := existsUnique_padic_character_of_generators hk S 0 (Pi.single 0 1)
  have hq' : σ.symm q = q := by rw [σ.symm_apply_eq, hq]
  have H : ∀ l : Q →ₜ* Multiplicative ℤ_[p], S.om l (e ∘ σ) = u * toAdd (l (S.a 0)) := fun l => by
    have := hx.2 (l.comp (σ.symm : Q →ₜ* Q)) e (fun i => i.elim0) fun i => i.elim0
    have h3 : (l.comp (σ.symm : Q →ₜ* Q)) ∘ σ = l := by
      funext t; change l (σ.symm (σ t)) = _; rw [σ.symm_apply_apply]
    have h4 : (l.comp (σ.symm : Q →ₜ* Q)) (S.a 0) = l (S.a 0) := by
      rw [← ha, ← ha]; change l (σ.symm q) = _; rw [hq']
    rw [h3] at this
    rw [this, ← h4]
    simp [ProPSurfaceGroup.om, e1, e2, Pi.single_apply]
  let f : Q →ₜ* Multiplicative ℤ_[p] :=
    { toFun := fun x => ofAdd (u * toAdd (e x))
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_add, ofAdd_add]
      continuous_toFun := by fun_prop }
  have := (existsUnique_padic_character_of_generators hk S 0 (Pi.single 0 u)).unique (y₁ := e.comp (σ : Q →ₜ* Q)) (y₂ := f)
    ⟨fun j => by
      obtain ⟨l, ⟨l1, l2⟩, -⟩ := existsUnique_padic_character_of_generators hk S 0 (Pi.single j 1)
      have := H l
      change e (σ _) = _
      simpa [ProPSurfaceGroup.om, l1, l2, Pi.single_apply] using this, fun j => by
      obtain ⟨l, ⟨l1, l2⟩, -⟩ := existsUnique_padic_character_of_generators hk S (Pi.single j 1) 0
      have := H l
      change e (σ _) = _
      apply toAdd.injective
      simpa [ProPSurfaceGroup.om, l1, l2, Pi.single_apply, eq_comm (a := j)] using this⟩
    ⟨fun j => by change ofAdd (u * toAdd (e _)) = _; simp [e1], fun j => by
      change ofAdd (u * toAdd (e _)) = _; simp [e2, Pi.single_apply]⟩
  refine ⟨e, e1, fun i hi => by simp [e2, hi], by simp [e2], fun x => ?_⟩
  exact congrArg toAdd (DFunLike.congr_fun this x)
theorem isOfFinOrder_exponent_of_fixed_element (hk : SurfaceGroupBasicProperties) (h1 : D1) (h2 : D2) (h3 : D3) (h4 : D4) (h5 : D5) (h6 : D6) (S : ProPSurfaceGroup p (g + 2) 0 Q) (σ : Q ≃ₜ* Q) (u : ℤ_[p]ˣ) (q : Q)
    (hx : S.HasCuspExponent σ u) (hq : σ q = q) (ha : SameAbelianizationClass p q (S.a 0)) : IsOfFinOrder u := by
  by_contra hu
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_character_dual_to_b_zero hk S σ u q hx hq ha
  have eq : e q = 1 := (ha e).trans (e1 0)
  obtain ⟨c, hc, hm, hz⟩ := h2 p g Q S q e ha e1 e2 e3
  obtain ⟨m, -, m2⟩ := cocycle_twist_sub_eq_translation_sub h1 S σ u q hq ha _ e4 c hc hm
  have hb := h3 p g Q S σ u q (c q) (hc.1 q) hq hu fun k φ ψ r l h => by
    have := m2 q k ψ φ ψ (fun t => by rw [h, h, map_mul, hq, r]) h (fun t => by rw [h, h, map_mul, hq, l])
    rwa [sub_self, hq, sub_eq_zero] at this
  replace hz := hz hb
  obtain ⟨n, n1, n2⟩ := h4 p Q q (c q) (hc.1 q) hb
  obtain ⟨d, hd⟩ : ∃ d : Q → TestFunctionFunctional p Q, d = fun x k φ => c x k φ - (n k (φ.comap (leftTranslationMap₂ x)) - n k φ) := ⟨_, rfl⟩
  have dc : IsCosetMeasureCocycle q d := by
    subst hd
    refine ⟨fun x => Mz_sub_measure (hc.1 x) (Mz_sub_measure (Mz_pushforward n1 _) n1),
      fun k φ => (hc.2.1 k φ).comp₂ (isLocallyConstant_comap_leftTranslationMap φ) fun a b => a - (n k b - n k φ), fun x y k φ ψ h h' => ?_⟩
    have a1 : φ.comap (leftTranslationMap₂ x) = ψ := by ext t; exact (h' t).symm
    have a2 : φ.comap (leftTranslationMap₂ (x * y)) = ψ.comap (leftTranslationMap₂ y) := by ext t; change φ (x * y * t) = ψ (y * t); rw [h', mul_assoc]
    simp only
    rw [a1, a2, hc.2.2 x y k φ ψ h h']
    ring
  have dm : ∀ x k r, d x k (LocallyConstant.const _ r) = PadicInt.toZModPow k (toAdd (e x)) * r := fun x k r => by
    have : (LocallyConstant.const Q r).comap (leftTranslationMap₂ x) = LocallyConstant.const Q r := rfl
    rw [hd]; simp only; rw [this, hm, sub_self, sub_zero]
  have dq : ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → d q k φ = 0 := fun k φ h => by
    rw [hd]; simp only; rw [n2 k φ (φ.comap (leftTranslationMap₂ q)) h fun _ => rfl, sub_self]
  have de : ∀ x y, e x = e y → ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ s t, e s = e t → φ s = φ t) → d x k φ = d y k φ := by
    intro x y h k φ hφ
    have hh : e (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have := dc.2.2 y (y⁻¹ * x) k φ (φ.comap (leftTranslationMap₂ y)) (fun t => hφ _ _ (by rw [map_mul, eq, mul_one])) fun _ => rfl
    have hφ' : ∀ s t, e s = e t → φ.comap (leftTranslationMap₂ y) s = φ.comap (leftTranslationMap₂ y) t := fun s t h =>
      hφ (y * s) (y * t) (by rw [map_mul, map_mul, h])
    have a : (φ.comap (leftTranslationMap₂ y)).comap (leftTranslationMap₂ (y⁻¹ * x)) = φ.comap (leftTranslationMap₂ y) := by
      ext t; exact hφ' (_ * t) t (by rw [map_mul, hh, one_mul])
    rw [mul_inv_cancel_left] at this
    rw [this, add_eq_left, hd]; simp only; rw [a, hz _ hh k _ hφ', sub_self, sub_self]
  obtain ⟨M, M1, M2⟩ := cocycle_twist_sub_eq_translation_sub h1 S σ u q hq ha _ e4 d dc dm
  have hq' : σ.symm q = q := by rw [σ.symm_apply_eq, hq]
  obtain ⟨s, hs⟩ := h5 p g Q S q M ha M1 fun k φ ψ h h' => by
    have := M2 q k φ (φ.comap ⟨σ.symm, σ.symm.continuous_toFun⟩) ψ h
      (fun t => by change _ = φ (σ.symm _); rw [σ.symm_apply_apply]) h'
    rw [hq, dq k φ h, dq k _ (fun t => by change φ (σ.symm _) = φ (σ.symm _); rw [map_mul, hq', h]), mul_zero, sub_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  obtain ⟨β, hβ, -⟩ := (hk.2.2.1 p).2.2 Q S.pro (S.b 0)
  have eβ : ∀ t, e (β t) = t := fun t => DFunLike.congr_fun (continuous_hom_padicInt_ext_one (e.comp β).toMonoidHom (MonoidHom.id _)
    (e.comp β).continuous_toFun continuous_id (by change e (β _) = _; rw [hβ, e3]; rfl)) t
  let E : C(Q, ℤ_[p]) := ⟨fun x => toAdd (e x), by fun_prop⟩
  have hE : ∀ k (φ : LocallyConstant ℤ_[p] (ZMod (p ^ k))) t, φ.comap E t = φ (toAdd (e t)) := fun _ _ _ => rfl
  have hr : ∀ k (φ : LocallyConstant ℤ_[p] (ZMod (p ^ k))) t, φ.comap E (t * q) = φ.comap E t := fun k φ t => by
    rw [hE, hE, map_mul, eq, mul_one]
  refine hu (h6 p (fun x k φ => d (β (ofAdd x)) k (φ.comap E)) u s (fun x => Mz_pushforward (dc.1 _) E)
    (fun k φ => (dc.2.1 k (φ.comap E)).comp_continuous (f := fun x : ℤ_[p] => β (ofAdd x)) (by fun_prop))
    (fun x y k φ ψ h => ?_) (fun k r => ?_) fun x k φ ψ h => ?_)
  · beta_reduce
    rw [ofAdd_add, map_mul]
    exact dc.2.2 _ _ k _ _ (hr k φ) fun t => by rw [hE, hE, h, map_mul, eβ]; rfl
  · have := dm (β (ofAdd 1)) k r
    rw [eβ, toAdd_ofAdd, RingHom.map_one, one_mul] at this
    exact this
  · have := M2 (β (ofAdd x)) k (ψ.comap E) (φ.comap E) ((ψ.comap E).comap (leftTranslationMap₂ (β (ofAdd x)))) (hr k ψ)
      (fun t => by rw [hE, hE, h, e4]) fun _ => rfl
    rw [hs k _ (hr k ψ), hs k _ (fun t => by
      change ψ.comap E (_ * (t * q)) = ψ.comap E (_ * t); rw [← mul_assoc, hr])] at this
    have a : ((ψ.comap E).comap (leftTranslationMap₂ (β (ofAdd x)))) 1 = φ (u * x) := by
      change ψ.comap E (_ * 1) = _; rw [mul_one, hE, eβ, h]; rfl
    have b : ψ.comap E 1 = φ 0 := by rw [hE, map_one, h, toAdd_one, mul_zero]
    beta_reduce
    rw [de _ (σ (β (ofAdd x))) (by apply toAdd.injective; rw [e4, eβ, eβ]; rfl) k _ (fun s t hh => by rw [hE, hE, hh]),
      sub_eq_iff_eq_add'.1 this, a, b, mul_sub]
end
theorem fixedElementExponent_of_surfaceGroupBasicProperties : SurfaceGroupBasicProperties → FixedElementExponent := by
  intro hk hDB hPW hRD h1 h2 h3 h4 h5 h6 p _
  have cl : ∀ (g : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g 0 F) (σ : F ≃ₜ* F) (u : ℤ_[p]ˣ) (q : F),
      2 ≤ g → S.HasCuspExponent σ u → q ≠ 1 → σ q = q → IsOfFinOrder u := by
    intro g F _ _ _ S σ u q hg hx h hq
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
    obtain ⟨h, k, O, _, _, _, T, τ, x, hk0, a, b, c⟩ := hRD p g F S σ u q hx h hq
    exact (isOfFinOrder_exponent_of_fixed_element hk h1 h2 h3 h4 h5 h6 T τ _ x a b c).of_pow hk0.ne'
  intro g n F _ _ _ S σ u q hg hx h hq
  cases n with
  | zero => exact cl g F S σ u q (by omega) hx h hq
  | succ n =>
    obtain ⟨a, k, hk0, b⟩ := hPW p g _ F S σ u hg hx
    obtain ⟨ρ, hρ⟩ : ∃ ρ : F ≃ₜ* F, (ρ : F → F) = σ^[k] := by
      clear a b hk0
      induction k with
      | zero => exact ⟨.refl F, rfl⟩
      | succ k ih =>
        obtain ⟨ρ, hρ⟩ := ih
        exact ⟨σ.trans ρ, by rw [Function.iterate_succ, ← hρ]; rfl⟩
    obtain ⟨Q, _, _, _, T, i, τ, hi, c, d⟩ := hDB p g n F S ρ (u ^ k) (by omega) (hρ ▸ a k) (hρ ▸ b)
    refine (cl _ Q T τ _ (i q) (by omega) c (fun hh => h (hi (hh.trans (map_one i).symm))) ?_).of_pow hk0.ne'
    rw [d, hρ, Function.iterate_fixed hq]
end ProPGrothendieck.CuspidalExtension
