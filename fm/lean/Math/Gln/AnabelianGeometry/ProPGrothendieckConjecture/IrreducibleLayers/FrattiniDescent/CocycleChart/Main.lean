import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleChart.UniformCoefficient

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
theorem y2_bd {V R : Type} [Group V] [CommRing R] {h : ℕ} {x : Fin h ⊕ Fin h → V} (s : rel (x ∘ .inl) (x ∘ .inr) = 1) {χ ψ : V →* R} {v c b : V → R} (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (hc : ∀ s t, c (s * t) = c s + χ s * c t)
    (hb : ∀ s t, b (s * t) = b s + ψ s * χ s * b t + v s * χ s * c t) {B : R} (k : ∀ M : _ → GL (Fin 3) R, (∀ i, (M i).1 = unipotentShapeMatrix χ ψ v c (x i) ((b ∘ x) i)) → (rel (M ∘ .inl) (M ∘ .inr)).1 = unipotentShapeMatrix χ ψ v c 1 B) : b 1 = B := by
  have b1 : b 1 = 0 := by simpa [twistedCocycle_one hv] using hb 1 1
  let φ : V →* Matrix (Fin 3) (Fin 3) R := ⟨⟨fun y => unipotentShapeMatrix _ _ v c y (b y), b1 ▸ y2_one hv hc⟩, fun s t => by rw [y2_mul hv hc, ← hb]⟩
  have := k (φ.toHomUnits ∘ x) fun i => rfl
  rw [Function.comp_assoc, Function.comp_assoc, ← PadicSimpsonCocycles.map_surface_relator₃, s] at this
  exact congrFun (congrFun this 0) 2
theorem exists_cocycle_chart {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {h : ℕ} (q : Fin h) {x : Fin h ⊕ Fin h → V} {χ : V →* R} {ξ : _ → R} {γ : V → _ → R}
    (γ1 : ∀ y, ∀ c ∈ ContinuousTwistedCocycles χ, c y = ∑ i, γ y i * c (x i)) (fz : ∀ w, mu ξ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w) : ∃ z : _ → ContinuousTwistedCocycles χ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ y, ∑ a, c (x a) * (z a).1 y = ξ (.inl q) * c y := by
  classical
  choose z z1 z2 using fun a => (fz (Pi.single a (symplecticRow ξ (.inr q)) - Pi.single (.inr q) (symplecticRow ξ a))).1 (by
    rw [mu_eq_symplecticRow_dotProduct, dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self])
  refine ⟨fun a => ⟨_, z1 a⟩, fun c m y => ?_⟩
  have k := (mu_eq_symplecticRow_dotProduct _ _).symm.trans ((fz _).2 ⟨c, m, rfl⟩)
  simp only [fun a => γ1 y _ (z1 a), Finset.mul_sum]
  rw [γ1 y c m, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show ∀ a, z a (x i) = _ from fun a => congrFun (z2 a) i, mul_left_comm _ (γ y i), ← Finset.mul_sum]
  congr 1
  simp only [dotProduct, Function.comp_apply, mul_comm _ (c _)] at k
  by_cases e : i = .inr q <;> simp [e, Pi.single_apply, mul_sub, k, mul_comm _ (c _), -Fintype.sum_sum_type] <;> rfl
theorem y2_rel {G : Type} [Group G] {h : ℕ} (M : Fin h ⊕ Fin h → G) : FreeGroup.lift M (rel (.of ∘ .inl) (.of ∘ .inr)) = rel (M ∘ .inl) (M ∘ .inr) := by
  rw [PadicSimpsonCocycles.map_surface_relator₃]
  congr 1 <;> exact funext fun i => FreeGroup.lift_apply_of
theorem y2_of (f2 : ProPGrothendieck.IR.F2) (f3 : ProPGrothendieck.IR.F3) : ProPGrothendieck.IR.Y2 := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf hi hG O h x χ hO hx χ₁ χ₂ c₁ c₂ hχ n
  classical
  obtain ⟨f1, fz, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ hO hx
  obtain ⟨h2, kb, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ hO hx
  choose γ γ1 _ using f1
  choose α β F using f2 p Q g a b G hp pp sf hi hG O h x χ hO hx
  replace f3 := f3 p Q g a b G hp pp sf hi hG O h x χ hO hx
  obtain ⟨o, s, cχ, hx⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have eq : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] (φ ψ : O →* R), Continuous φ → Continuous ψ → (∀ i, φ (x i) = ψ (x i)) → φ = ψ := fun φ ψ c d e =>
    MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ pp o) s (φ.eqLocus ψ) (isClosed_eq c d) (by rintro (i | i) <;> exact e _))
  obtain ⟨r₁, a₁, b₁⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, true)) (by simp)
  obtain ⟨r₂, a₂, b₂⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, false)) (by simp)
  obtain ⟨r₃, a₃, b₃⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => (1 + X (i, true)) * (1 + X (i, false)) - 1) (by simp)
  obtain rfl : r₁.toMonoidHom.comp χ = χ₁ := eq _ _ (a₁.comp cχ) c₁ fun i => by simp [hx, b₁, hχ]
  obtain rfl : r₂.toMonoidHom.comp χ = χ₂ := eq _ _ (a₂.comp cχ) c₂ fun i => by simp [hx, b₂, (hχ i).2]
  have e3 : ∀ y, r₃ (χ y) = r₂ (χ y) * r₁ (χ y) := DFunLike.congr_fun (eq (r₃.toMonoidHom.comp χ) (r₂.toMonoidHom.comp χ * r₁.toMonoidHom.comp χ) (a₃.comp cχ) (c₂.mul c₁) fun i => by
    simp [hx, b₁, b₂, b₃, mul_comm])
  let q : Fin h := ⟨0, by omega⟩
  obtain ⟨z₁, h₁⟩ := exists_cocycle_chart q (γ1 · _ r₁ a₁) (fz _ r₁ a₁)
  obtain ⟨z₂, h₂⟩ := exists_cocycle_chart q (γ1 · _ r₂ a₂) (fz _ r₂ a₂)
  have x0 : ∀ i, (X i : MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]) ≠ 0 := fun i e => by simpa using congrArg (coeff (.single i 1)) e
  obtain ⟨α₀, β₀, F0⟩ := y2_free x (r₁.toMonoidHom.comp χ) (r₂.toMonoidHom.comp χ) (fun y => r₁ ∘ γ y) (fun y => r₂ ∘ γ y) (rel (.of ∘ .inl) (.of ∘ .inr))
  simp only [y2_rel, s.2.1] at F0
  have F1 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : _ →+* R), Continuous e → ∀ y,
      y2F x ((e.comp r₁).toMonoidHom.comp χ) ((e.comp r₂).toMonoidHom.comp χ) e y (r₃ ∘ α y) (β y) := fun R _ _ _ _ e ce y v m c m' b cb hb =>
    F y R e (e.comp r₁) (e.comp r₂) (e.comp r₃) v c b ce (ce.comp a₁) (ce.comp a₂) (ce.comp a₃) (fun i => by simp [b₁, b₂, b₃]) m' m cb fun s t => by simp [hb, e3]
  have F2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : _ →+* R), Continuous e →
      y2F x ((e.comp r₁).toMonoidHom.comp χ) ((e.comp r₂).toMonoidHom.comp χ) e 1 α₀ β₀ := fun R _ _ _ _ e e1 v m c m' b _ hb =>
    y2_bd (χ := e.toMonoidHom.comp (r₁.toMonoidHom.comp χ)) (ψ := e.toMonoidHom.comp (r₂.toMonoidHom.comp χ)) s.2.1 (continuous_and_cocycle_of_mem_Zc₂ m).2 (continuous_and_cocycle_of_mem_Zc₂ m').2 hb fun M =>
      F0 _ e v c (b ∘ x) M (continuous_and_cocycle_of_mem_Zc₂ m).2 (continuous_and_cocycle_of_mem_Zc₂ m').2 (γ1 · _ (e.comp r₂) (e1.comp a₂) v m) (γ1 · _ (e.comp r₁) (e1.comp a₁) c m')
  refine (y2_core x _ _ _ z₁ z₂ _ _ ((b₁ _).trans_ne (x0 _)) ((b₂ _).trans_ne (x0 _)) h₁ h₂ c₁ ?_ (fun y => r₃ ∘ α y) β α₀ β₀ (F1 _ (.id _) continuous_id) ?_ n).elim fun f ⟨f0, hf⟩ => ?_
  · rintro k ⟨⟨_, ⟨c, hc, rfl⟩, k1⟩, k2⟩
    have ck : Continuous k := continuous_induced_rng.2 (((hG c hc).1.comp continuous_subtype_val).congr fun y => (k1 y).symm)
    have mk : ∀ u v, k (u * v) = k u * k v := fun u v => Subtype.ext (by simp [k1])
    have ek : ∀ y, χ (k y) = χ y := fun y => by
      rw [← inv_mul_cancel_right (k y) y, map_mul, (kb _).2.1.2 fun l cl => by simp [k2 l cl], one_mul]
    exact ⟨fun c => comp_mem_continuousTwistedCocycles₂ ck mk fun y => congrArg r₁ (ek y), fun c => comp_mem_continuousTwistedCocycles₂ ck mk fun y => congrArg r₂ (ek y)⟩
  · refine fun v m c m' w e => (f3 _ (.id _) r₁ r₂ v c w continuous_id a₁ a₂ (fun i => by simp [b₁, b₂]) m' m).2 fun M hM => Units.ext ?_
    rw [F0 _ (.id _) v c w M (continuous_and_cocycle_of_mem_Zc₂ m).2 (continuous_and_cocycle_of_mem_Zc₂ m').2 (γ1 · _ r₂ a₂ v m) (γ1 · _ r₁ a₁ c m') fun i => by simp [hM, unipotentShapeMatrix, hx], e]
    exact y2_one (continuous_and_cocycle_of_mem_Zc₂ m).2 (continuous_and_cocycle_of_mem_Zc₂ m').2
  obtain ⟨g, g0, hg⟩ := y2_pt f f0
  refine ⟨g, g0, fun ev ψ' χ' ψ n ce e0 c' t' t u' u y => ?_⟩
  have k : ∀ y, ‖ψ' y - 1‖ < 1 := fun y => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := n) (by simp [show ψ' y ^ p ^ n = 1 from DFunLike.congr_fun t' y])
  obtain ⟨e, e1, e2, e4⟩ := hg ev (fun i => ψ' (x i)) (fun i => ψ' (x i)⁻¹) ce e0 fun i => ⟨by rw [← map_mul, mul_inv_cancel, map_one], k _, k _, by
    have := congrArg constantCoeff (show ψ (x i) ^ p ^ n = 1 from DFunLike.congr_fun t (x i))
    rw [map_pow, u, constantCoeff_C, map_one] at this
    simpa [hx] using HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (a := ev (χ (x i))) (e := n) (by simp [this])⟩
  obtain rfl : (e.comp r₁).toMonoidHom.comp χ = χ' := eq _ _ (e1.comp c₁) c' fun i => by simp [hx, b₁, e2, u']
  obtain rfl : (e.comp r₂).toMonoidHom.comp χ = ψ := eq _ _ (e1.comp c₂) (funext u ▸ WithPiTopology.continuous_C.comp (ce.comp cχ)) fun i => by simp [hx, b₂, e2, u]
  have : IsDomain (MvPowerSeries (Fin h ⊕ Fin h) ℂ_[p]) := NoZeroDivisors.to_isDomain _
  exact e4 (hf _ e _ _ e1 (fun _ => rfl) (fun _ => rfl) (F1 _ e e1) (F2 _ e e1) y)
end ProPGrothendieck.IR
