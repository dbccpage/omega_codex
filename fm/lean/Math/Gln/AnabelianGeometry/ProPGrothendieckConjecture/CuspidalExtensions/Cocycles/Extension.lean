import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.MeasureExistence

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
theorem e2_nhds {R : Type} (φ : LocallyConstant Q R) : ∀ᶠ u in nhds (1 : Q), ∀ s t, φ (s * u * t) = φ (s * t) := by
  have := (isCompact_univ (X := Q × Q)).eventually_forall_of_forall_eventually (x₀ := (1 : Q))
    (P := fun u y => φ (y.1 * u * y.2) = φ (y.1 * y.2)) (fun y _ => by
      have h1 := (φ.isLocallyConstant.comp_continuous (f := fun z : Q × Q × Q => z.2.1 * z.1 * z.2.2) (by fun_prop)).eventually_eq (1, y)
      have h2 := (φ.isLocallyConstant.comp_continuous (f := fun z : Q × Q × Q => z.2.1 * z.2.2) (by fun_prop)).eventually_eq (1, y)
      filter_upwards [h1, h2] with z a b
      simp only [Function.comp, mul_one] at a b
      exact a.trans b.symm)
  filter_upwards [this] with u hu s t using hu (s, t) trivial
theorem e2_ext (hZ : SurfaceGroupCoefficientLemma) (hB : BoundaryPairsWithRelation) (S : ProPSurfaceGroup p g 0 Q) (q : Q) (ma mb : Fin g → TestFunctionFunctional p Q) (ha : ∀ i, IsPadicMeasure₂ (ma i)) (hb : ∀ i, IsPadicMeasure₂ (mb i)) (k : ℕ)
    (H : ∀ (ξ : LocallyConstant Q (ZMod (p ^ k))) ψ ω, (∀ t, ξ (t * q) = ξ t) → IsDualChain₂ S.a S.b (fun x t => ξ t - ξ (x⁻¹ * t)) ψ ω →
        ∑ i, (ma i k (ψ i) + mb i k (ω i)) = 0)
    (φ : LocallyConstant Q (ZMod (p ^ k))) (hφ : ∀ t, φ (t * q) = φ t) :
    ∃ d : Q → Q → ZMod (p ^ k), (∀ s, IsLocallyConstant (d · s)) ∧ (∀ x y s, d (x * y) s = d x s + d y (s * x)) ∧
      (∀ i s, d (S.a i) s = ma i k (leftTranslateTestFn s φ)) ∧ ∀ i s, d (S.b i) s = mb i k (leftTranslateTestFn s φ) := by
  classical
  let V : AddSubgroup (LocallyConstant Q (ZMod (p ^ k))) :=
    { carrier := {ψ | (∀ t, ψ (t * q) = ψ t) ∧ ∀ u, (∀ s t, φ (s * u * t) = φ (s * t)) → ∀ s t, ψ (s * u * t) = ψ (s * t)}
      zero_mem' := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := fun h h' => ⟨fun t => by simp [h.1, h'.1], fun u hu s t => by simp [h.2 u hu, h'.2 u hu]⟩
      neg_mem' := fun h => ⟨fun t => by simp [h.1], fun u hu s t => by simp [h.2 u hu]⟩ }
  have hT : ∀ x, ∀ ψ ∈ V, leftTranslateTestFn x ψ ∈ V := fun x ψ h =>
    ⟨fun t => by simp only [leftTranslateTestFn_apply, ← mul_assoc, h.1], fun u hu s t => by simp only [leftTranslateTestFn_apply, ← mul_assoc, h.2 u hu]⟩
  let T : Q → V →+ V := fun x => ⟨⟨fun ψ => ⟨leftTranslateTestFn x ψ, hT x _ ψ.2⟩, rfl⟩, fun _ _ => rfl⟩
  let ρ : Q →* Module.End (ZMod (p ^ k)) (V →+ ZMod (p ^ k)) :=
    { toFun := fun x => ⟨⟨fun f => f.comp (T x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      map_one' := by
        ext f ψ
        exact congrArg f (Subtype.ext (LocallyConstant.ext fun t => congrArg ψ.1 (one_mul t)))
      map_mul' := fun x y => by
        ext f ψ
        exact congrArg f (Subtype.ext (LocallyConstant.ext fun t => congrArg ψ.1 (mul_assoc x y t))) }
  let M : ∀ m : TestFunctionFunctional p Q, IsPadicMeasure₂ m → V →+ ZMod (p ^ k) := fun m h => ⟨⟨fun ψ => m k ψ, e2_zero h k⟩, fun _ _ => h.1 k _ _⟩
  obtain ⟨o, h1, h2, h3, h4, -⟩ := hZ p g 0 Q S k _ ρ (fun i => M _ (ha i)) (fun i => M _ (hb i)) (fun i => i.elim0)
    (fun z => by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have := (continuous_const_mul x⁻¹).continuousAt (x := x) (by rw [inv_mul_cancel]; exact e2_nhds φ)
      filter_upwards [this] with y hy
      refine Eq.trans ?_ hx
      ext ψ
      refine congrArg z (Subtype.ext (LocallyConstant.ext fun t => ?_))
      have := ψ.2.2 _ hy x t
      rwa [mul_inv_cancel_left] at this)
    (fun D _ π o a b c g1 g2 g3 _ => by
      ext ξ
      let ψ : Fin g → V := fun i => T (wa S.a S.b i) (T (dA S.a S.b i)⁻¹ ξ - ξ)
      let ω : Fin g → V := fun i => T (S.b i * (wa S.a S.b i)⁻¹ * dA S.a S.b i)⁻¹ (ξ - T (dB S.a S.b i)⁻¹ ξ)
      have hD : IsDualChain₂ S.a S.b (fun x t => ξ.1 t - ξ.1 (x⁻¹ * t)) (fun i => ψ i) (fun i => ω i) := fun i t => by
        constructor
        · change _ = - (ξ.1 (_ * (_ * _)) - ξ.1 (_ * _))
          simp only [mul_inv_cancel_left, neg_sub]
        · change _ = (ξ.1 (_ * _) - ξ.1 (_ * (_ * _)))
          simp only [inv_mul_cancel_left]
      have := hB g Q _ D π V (fun x φ => if h : φ ∈ V then o x ⟨φ, h⟩ else 0) a b c ξ (fun i => ψ i) (fun i => ω i)
        (fun x φ h φ' e => by rw [show φ' = leftTranslateTestFn x φ from LocallyConstant.ext e]; exact hT _ _ h)
        (fun x φ h φ' h' => by rw [dif_pos h, dif_pos h', dif_pos (add_mem h h'), ← map_add]; rfl)
        (fun x y φ h φ' e => by
          rw [show φ' = leftTranslateTestFn (π x) φ from LocallyConstant.ext e, dif_pos h, dif_pos h, dif_pos (hT _ _ h), g1]; rfl)
        ξ.2 (by simpa only [(g2 _).1, (g3 _).1] using hD)
      simp only [SetLike.coe_mem, dif_pos, (g2 _).2, (g3 _).2] at this
      exact neg_eq_zero.1 (this.symm.trans (H ξ _ _ ξ.2.1 hD)))
  have hV : φ ∈ V := ⟨hφ, fun _ h => h⟩
  refine ⟨fun x s => o x (T s ⟨φ, hV⟩), fun s => h1.comp (· (T s ⟨φ, hV⟩)), fun x y s => ?_, fun i s => by beta_reduce; rw [h3]; rfl, fun i s => by beta_reduce; rw [h4]; rfl⟩
  beta_reduce; rw [h2]
  have E : T x (T s ⟨φ, hV⟩) = T (s * x) ⟨φ, hV⟩ := Subtype.ext (LocallyConstant.ext fun t => congrArg φ (mul_assoc s x t).symm)
  rw [← E]; rfl
end
theorem thE2 : SurfaceGroupBasicProperties → SurfaceGroupCoefficientLemma → FunctionalsExtendToMeasures → CyclesFromUniqueCocycles → BoundaryPairsWithRelation → E2 := by
  intro hK hZ hX hC hB p _ g Q _ _ _ S q e hq ea eb e0
  obtain ⟨ma, mb, ha, hb, H, ca, cb⟩ := e2_meas hK hX hC S q hq
  obtain ⟨r, hr, hr'⟩ := e2_ret hK S q hq
  choose d d1 d2 d3 d4 using fun k (φ : LocallyConstant Q (ZMod (p ^ k))) =>
    e2_ext hZ hB S q ma mb ha hb k (H k) (φ.comap r) fun t => congrArg φ (hr t)
  refine ⟨fun x k φ => d k φ x 1, ⟨fun x => ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ?_⟩, fun k φ => d1 k φ 1, fun x y k φ ψ h h' => ?_⟩, fun x k c => ?_⟩
  · exact e2_uniq S (d k (φ + ψ)) (fun x s => d k φ x s + d k ψ x s) (d1 _ _) (fun s => (d1 _ _ s).add (d1 _ _ s)) (d2 _ _)
      (fun x y s => by simp only [d2]; ring) (fun i s => by simp only [d3]; rw [← (ha i).1]; rfl)
      (fun i s => by simp only [d4]; rw [← (hb i).1]; rfl) x 1
  · exact e2_uniq S (d k' ψ) (fun x s => θ (d k φ x s)) (d1 _ _) (fun s => (d1 _ _ s).comp θ) (d2 _ _)
      (fun x y s => by simp only [d2, map_add]) (fun i s => by simp only [d3]; exact (ha i).2 _ _ θ _ _ fun t => h _)
      (fun i s => by simp only [d4]; exact (hb i).2 _ _ θ _ _ fun t => h _) x 1
  · have E : ∀ s, leftTranslateTestFn s (ψ.comap r) = leftTranslateTestFn (x * s) (φ.comap r) := fun s => LocallyConstant.ext fun t => by
      change ψ (r (s * t)) = φ (r (x * s * t))
      rw [hr' _ φ h, hr' _ ψ fun t => by rw [h', h', ← mul_assoc, h], h', mul_assoc]
    have := e2_uniq S (d k ψ) (fun y s => d k φ y (x * s)) (d1 _ _) (fun s => d1 _ _ _) (d2 _ _)
      (fun x y s => by simp only [d2, mul_assoc]) (fun i s => by simp only [d3, E]) (fun i s => by simp only [d4, E]) y 1
    simp only [d2, this, mul_one, one_mul]
  · refine e2_uniq S (d k _) (fun x _ => PadicInt.toZModPow k (toAdd (e x)) * c) (d1 _ _)
      (fun _ => ((isLocallyConstant_toZModPow₉ k).comp_continuous (f := fun y : Q => toAdd (e y)) (by fun_prop)).comp (· * c)) (d2 _ _)
      (fun x y s => by simp [add_mul]) (fun i s => ?_) (fun i s => ?_) x 1
    · rw [d3]; refine (ca i k c).trans ?_; simp [ea]
    · rw [d4]; refine (cb i k c).trans ?_
      split_ifs with h
      · simp [h, e0]
      · simp [eb i h]
end ProPGrothendieck.CuspidalExtension
