import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.CocycleObstruction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.TraceDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions DualNumber TrivSqZeroExt
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def isContinuousAdditiveMap (m : V → ℂ_[p]) : Prop := Continuous m ∧ ∀ u v, m (u * v) = m u + m v
def isContinuousRightCocycle (ψ : V →* ℂ_[p]) (a : V → ℂ_[p]) : Prop := Continuous a ∧ ∀ u v, a (u * v) = a v + a u * ψ v
def cupProductCochain : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → V → ℂ_[p] := .mk₂ _ (fun a c u v => a u * c v) (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [mul_assoc])
  (fun _ _ _ => by ext; simp [mul_add]) fun _ _ _ => by ext; simp [mul_left_comm]
theorem mkQ_Bc_eq_zero_iff_smul_character_sub_one {R : Type} [CommRing R] [TopologicalSpace R] {ψ : V →* R} (c : ContinuousTwistedCocycles ψ) : ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ c = 0 ↔ ∃ t : R, c.1 = t • (⇑ψ - 1) :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_span_singleton.trans (exists_congr fun _ => eq_comm))
theorem mkQ_Bc_eps_smul_eq_zero {Ψ : V →* ℂ_[p][ε]} {ψ : V →* ℂ_[p]} (e1 : ∀ y, (Ψ y).fst * ψ y = 1) (c : ContinuousTwistedCocycles Ψ) {t} (h : ∀ y, (c.1 y).fst * ψ y = t * (ψ y - 1)) :
    ((TwistedCoboundaries Ψ).submoduleOf (ContinuousTwistedCocycles Ψ)).mkQ ((ε : ℂ_[p][ε]) • c) = 0 := by
  refine (mkQ_Bc_eq_zero_iff_smul_character_sub_one _).2 ⟨inr (-t), funext fun y => ?_⟩
  have : (c.1 y).fst = -t * ((Ψ y).fst - 1) := by linear_combination (Ψ y).fst * h y - ((c.1 y).fst - t) * e1 y
  rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ext <;> simp [this, mul_comm]
theorem cocycleObstruction_isContinuousActionFixing {K I W : Type} [Field K] [AddCommGroup W] [Module K W] (t F' F : I → W →ₗ[K] K) (key : ∀ c d c' d', t c c' + t d d' = 0 → F' c c' + F' d d' = F c c' + F d d') :
    ∃ s : K, ∀ c, F' c = F c + s • t c := by
  by_cases h : ∃ d d', t d d' ≠ 0
  · obtain ⟨d, d', h⟩ := h
    refine ⟨(F' d d' - F d d') / t d d', fun c => LinearMap.ext fun c' => ?_⟩
    have := key c d c' ((-t c c' / t d d') • d') (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h, add_neg_cancel])
    simp only [map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply] at this ⊢
    linear_combination this
  · push Not at h
    exact ⟨0, fun c => LinearMap.ext fun c' => by simpa using key c c c' 0 (by simp [h])⟩
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {g : ℕ} {x : Fin g ⊕ Fin g → V}
theorem twoCocycle_split_of_obstruction_eq_zero (hP : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) (fx : ∀ w, mu (fun i => ψ (x i) - 1) w = 0 → ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) :
    ∃ ob : (V → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ l e, isContinuousAdditiveMap l → ob (cupProductCochain l e) = mu (l ∘ x) (e ∘ x)) ∧ (∀ a, isContinuousRightCocycle ψ a → (∀ c ∈ ContinuousTwistedCocycles ψ, ob (cupProductCochain a c) = 0) → ∃ s, ∀ y, a y = s * (ψ y - 1)) ∧
    (∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), (∀ a b, e (a * b) = e a + e b + z a b) → ob z = 0) ∧
    ∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ob z = 0 → ∃ e : V → ℂ_[p], Continuous e ∧ ∀ a b, e (a * b) = e a + e b + z a b := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := exists_obstruction_two_cocycle_coboundary hP sf
  let ob : (V → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨fun z => ∑ k, (z (u k) (x k) - z (v k) (x k)), fun _ _ => by simp [Finset.sum_add_distrib]; ring⟩, fun _ _ => by simp [mul_sub, mul_add, Finset.mul_sum]⟩
  have o : ∀ z, ob z = ∑ k, (z (u k) (x k) - z (v k) (x k)) := fun z => rfl
  refine ⟨ob, fun l e a => ?_, fun a ha h => ?_, by simpa only [o] using h3, by simpa only [o] using h4⟩
  · have : ∀ i, l (u (.inl i)) = 0 ∧ l (v (.inl i)) = l (x (.inr i)) ∧ l (u (.inr i)) = l (x (.inl i)) ∧ l (v (.inr i)) = 0 :=
      h2 (Multiplicative ℂ_[p]) (.mk' (fun y => .ofAdd (l y)) a.2)
    rw [o, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [cupProductCochain, this i]; ring
  let L : (V → ℂ_[p]) → (Fin g ⊕ Fin g → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun a => ∑ k, (a (u k) - a (v k)) • .proj k
  have e : ∀ a w, L a w = ∑ k, (a (u k) - a (v k)) * w k := fun a w => by simp [L]
  have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => L ψ) (K := L a) fun w m => by
    have : ∀ i, ψ (u (.inl i)) = 1 ∧ ψ (v (.inl i)) = ψ (x (.inr i)) ∧ ψ (u (.inr i)) = ψ (x (.inl i)) ∧ ψ (v (.inr i)) = 1 := by
      simpa [Units.ext_iff] using h2 _ ψ.toHomUnits
    obtain ⟨c, m', rfl⟩ := fx w (.trans (by
      rw [e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [this i]; ring) ((Submodule.mem_iInf _).1 m ()))
    exact .trans (by simp [e, o, cupProductCochain, sub_mul]) (h c m')
  rw [Set.range_const, Submodule.mem_span_singleton] at this
  obtain ⟨s, hs⟩ := this
  have n : ∀ y, ψ y ≠ 0 := fun y => (ψ.toHomUnits y).ne_zero
  have a1 : a 1 = 0 := by simpa using ha.2 1 1
  refine ⟨s, h1 ⟨⟨⟨{y | a y = s * (ψ y - 1)}, fun {y z} (b : _ = _) (c : _ = _) => show _ = _ by rw [ha.2, b, c, map_mul]; ring⟩, by simp [a1]⟩, fun {y} (b : _ = _) => ?_⟩
    (isClosed_eq ha.1 (by fun_prop)) fun k => ?_⟩
  · have := ha.2 y y⁻¹
    have t := map_mul ψ y y⁻¹
    rw [mul_inv_cancel, map_one] at t
    rw [mul_inv_cancel, a1, b] at this
    show _ = _
    linear_combination s * t - this
  · classical
    have b := LinearMap.congr_fun hs (Pi.single k 1)
    simp only [LinearMap.smul_apply, e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul] at b
    have := ha.2 (u k * (v k)⁻¹) (v k)
    have t := map_mul ψ (u k * (v k)⁻¹) (v k)
    rw [inv_mul_cancel_right] at t this
    exact mul_right_cancel₀ (n (v k)) (by linear_combination s * t - this - b)
theorem obstruction_cupProductCochain_formula (hP : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) (fx : ∀ w, mu (fun i => ψ (x i) - 1) w = 0 → ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w)
    {l m₀ : V → ℂ_[p]} (hl : isContinuousAdditiveMap l) (hm : isContinuousAdditiveMap m₀) (m0 : mu (l ∘ x) (m₀ ∘ x) ≠ 0) {k : V → V} (mk : ∀ u v, k (u * v) = k u * k v) (kl : ∀ y, l (k y) = l y) (km : ∀ y, m₀ (k y) = m₀ y)
    (Φ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (f1 : ∀ m, isContinuousAdditiveMap m → Φ m = mu (l ∘ x) (m ∘ x)) : ∃ ob Q : (V → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (∀ a, isContinuousRightCocycle ψ a → (∀ c ∈ ContinuousTwistedCocycles ψ, ob (cupProductCochain a c) = 0) → ∃ s, ∀ y, a y = s * (ψ y - 1)) ∧ (∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), (∀ a b, e (a * b) = e a + e b + z a b) → ob z = 0) ∧
    (∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ob z = 0 → ∃ e : V → ℂ_[p], Continuous e ∧ ∀ a b, e (a * b) = e a + e b + z a b) ∧
    (∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ob (fun u v => z (k u) (k v)) = ob z) ∧
    ∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), Continuous e → (∀ a b, e (a * b) = e a + e b + z a b) → Q z = ob (cupProductCochain l e) - Φ e := by
  obtain ⟨ob, o1, o2, o3, o4⟩ := twoCocycle_split_of_obstruction_eq_zero hP sf cψ fx
  have l1 : l 1 = 0 := by simpa using hl.2 1 1
  have oi : ∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ob (fun u v => z (k u) (k v)) = ob z := fun z c h => by
    have t : ob ((ob z / mu (l ∘ x) (m₀ ∘ x)) • cupProductCochain l m₀) = ob z := by rw [map_smul, o1 _ _ hl, smul_eq_mul, div_mul_cancel₀ _ m0]
    generalize ob z / _ = s at t
    obtain ⟨f, -, hf⟩ := o4 (z - s • cupProductCochain l m₀) (c.sub (continuous_const.mul ((hl.1.fst').mul (hm.1.snd'))))
      ⟨fun a => by simp [cupProductCochain, l1, h.1], fun a b c => by simp [cupProductCochain, hl.2, hm.2]; linear_combination h.2 a b c⟩ (by rw [map_sub, t, sub_self])
    have := o3 ((fun u v => z (k u) (k v)) - s • cupProductCochain l m₀) (f ∘ k) fun a b => by simp [mk, hf, cupProductCochain, kl, km]
    rwa [map_sub, t, sub_eq_zero] at this
  let δ : C(V, ℂ_[p]) →ₗ[ℂ_[p]] V → V → ℂ_[p] := ⟨⟨fun e u v => e (u * v) - e u - e v, fun _ _ => by ext; simp; ring⟩, fun _ _ => by ext; simp; ring⟩
  obtain ⟨Q, hQ⟩ : (ob ∘ₗ cupProductCochain l - Φ) ∘ₗ ContinuousMap.coeFnLinearMap ℂ_[p] ∈ δ.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun m h => sub_eq_zero.2 ((o1 l m hl).trans (f1 m ⟨m.2, fun u v => by
      have : m (u * v) - m u - m v = 0 := congrFun₂ h u v
      linear_combination this⟩).symm)
  have q : ∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), Continuous e → (∀ a b, e (a * b) = e a + e b + z a b) → Q z = ob (cupProductCochain l e) - Φ e := fun z e c h =>
    .trans (congrArg Q (funext₂ fun u v => show _ = e (u * v) - e u - e v by rw [h]; ring)) (LinearMap.congr_fun hQ ⟨e, c⟩)
  exact ⟨ob, Q, o2, o3, o4, oi, q⟩
omit [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem dualNumber_cocycle_components {Ψ : V →* ℂ_[p][ε]} {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) {l : V → ℂ_[p]} (e1 : ∀ y, (Ψ y).fst * ψ y = 1) (e2 : ∀ y, (Ψ y).snd = (Ψ y).fst * l y) :
    ∃ α β : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]] V → ℂ_[p], (∀ c y, α c y = (c.1 y).fst * ψ y) ∧ (∀ c y, β c y = (c.1 y).snd * ψ y) ∧ (∀ c, isContinuousRightCocycle ψ (α c)) ∧ (∀ c, Continuous (β c)) ∧
    (∀ c u v, β c (u * v) = β c v + β c u * ψ v + l u * α c v) ∧ ∀ c, α ((ε : ℂ_[p][ε]) • c) = 0 ∧ β ((ε : ℂ_[p][ε]) • c) = α c := by
  let α : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]] V → ℂ_[p] := ⟨⟨fun c y => (c.1 y).fst * ψ y, fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  let β : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]] V → ℂ_[p] := ⟨⟨fun c y => (c.1 y).snd * ψ y, fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  have hα : ∀ c y, α c y = (c.1 y).fst * ψ y := fun _ _ => rfl
  have hβ : ∀ c y, β c y = (c.1 y).snd * ψ y := fun _ _ => rfl
  have a1 : ∀ c, isContinuousRightCocycle ψ (α c) := fun c => ⟨(TrivSqZeroExt.continuous_fst.comp (continuous_and_cocycle_of_mem_Zc₂ c.2).1).mul cψ, fun u v => by
    simp [hα, (continuous_and_cocycle_of_mem_Zc₂ c.2).2]; linear_combination (c.1 v).fst * ψ v * e1 u⟩
  have b1 : ∀ c, Continuous (β c) := fun c => (TrivSqZeroExt.continuous_snd.comp (continuous_and_cocycle_of_mem_Zc₂ c.2).1).mul cψ
  clear_value α β
  have b2 : ∀ c u v, β c (u * v) = β c v + β c u * ψ v + l u * α c v := fun c u v => by
    simp [hα, hβ, (continuous_and_cocycle_of_mem_Zc₂ c.2).2, e2]; linear_combination ((c.1 v).snd * ψ v + l u * (c.1 v).fst * ψ v) * e1 u
  exact ⟨α, β, hα, hβ, a1, b1, b2, fun c => ⟨funext fun y => by rw [hα, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; simp, funext fun y => by
    rw [hα, hβ, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; simp⟩⟩
theorem snd_eq_zero_of_det_trace_on_cohomology (hP : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {Ψ : V →* ℂ_[p][ε]} {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) (fx : ∀ w, mu (fun i => ψ (x i) - 1) w = 0 → ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w)
    {l m₀ : V → ℂ_[p]} (hl : isContinuousAdditiveMap l) (hm : isContinuousAdditiveMap m₀) (m0 : mu (l ∘ x) (m₀ ∘ x) ≠ 0) (e1 : ∀ y, (Ψ y).fst * ψ y = 1) (e2 : ∀ y, (Ψ y).snd = (Ψ y).fst * l y)
    {k : V → V} (ck : Continuous k) (mk : ∀ u v, k (u * v) = k u * k v) (kψ : ∀ y, ψ (k y) = ψ y) (kl : ∀ y, l (k y) = l y) (km : ∀ y, m₀ (k y) = m₀ y)
    (Φ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (f1 : ∀ m, isContinuousAdditiveMap m → Φ m = mu (l ∘ x) (m ∘ x)) (f2 : ∀ c ∈ ContinuousTwistedCocycles ψ, Φ c = 0) (f3 : ∀ a, isContinuousRightCocycle ψ a → Φ a = 0)
    (f4 : ∀ e a a', isContinuousRightCocycle ψ a → isContinuousRightCocycle ψ a' → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ c' ∈ ContinuousTwistedCocycles ψ, Continuous e → (∀ u v, e (u * v) = e u + e v + (a u * c v + a' u * c' v)) → Φ (e ∘ k) = Φ e)
    {r : ℕ} (b : Module.Basis (Fin r) ℂ_[p][ε] (TwistedFirstCohomology Ψ)) (b' : Module.Basis (Fin r) ℂ_[p] (TwistedFirstCohomology ψ)) (A) (hA : IsActionOnCohomology Ψ k A) (γ : ℂ_[p][ε]) (e : γ * LinearMap.det A = LinearMap.trace _ _ A ^ r) : γ.snd = 0 := by
  obtain ⟨ob, Q, o2, o3, o4, oi, q⟩ := obstruction_cupProductCochain_formula hP sf cψ fx hl hm m0 mk kl km Φ f1
  obtain ⟨α, β, hα, hβ, a1, b1, b2, ab⟩ := dualNumber_cocycle_components cψ e1 e2
  have l1 : l 1 = 0 := by simpa using hl.2 1 1
  have a0 : ∀ c, α c 1 = 0 := fun c => by simpa using (a1 c).2 1 1
  have b0 : ∀ c, β c 1 = 0 := fun c => by simpa [l1] using b2 c 1 1
  let F : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]] Module.Dual ℂ_[p] (ContinuousTwistedCocycles ψ) := ((cupProductCochain.compr₂ ob).compl₁₂ β (ContinuousTwistedCocycles ψ).subtype) + (cupProductCochain.compr₂ Q).compl₁₂ α (ContinuousTwistedCocycles ψ).subtype
  have hF : ∀ c c', F c c' = ob (cupProductCochain (β c) c'.1) + Q (cupProductCochain (α c) c'.1) := fun _ _ => rfl
  have Fe : ∀ c c', F ((ε : ℂ_[p][ε]) • c) c' = ob (cupProductCochain (α c) c'.1) := fun c c' => by rw [hF, (ab c).1, (ab c).2]; simp
  clear_value F
  let κ : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ := (LinearMap.funLeft _ _ k).restrict fun z => comp_mem_continuousTwistedCocycles₂ ck mk kψ
  have kk : ∀ c y, (κ c).1 y = c.1 (k y) := fun _ _ => rfl
  clear_value κ
  choose K K1 K2 using hA
  have ak : ∀ c y, α (K c) y = α c (k y) := fun c y => by simp [hα, K1, kψ]
  have bk : ∀ c y, β (K c) y = β c (k y) := fun c y => by simp [hβ, K1, kψ]
  have key : ∀ c d c' d', F ((ε : ℂ_[p][ε]) • c) c' + F ((ε : ℂ_[p][ε]) • d) d' = 0 → F (K c) (κ c') + F (K d) (κ d') = F c c' + F d d' := fun c d c' d' h => by
    obtain ⟨c1, c2⟩ := continuous_and_cocycle_of_mem_Zc₂ c'.2
    obtain ⟨d1, d2⟩ := continuous_and_cocycle_of_mem_Zc₂ d'.2
    rw [Fe, Fe, ← map_add] at h
    obtain ⟨e, h1, h2⟩ := o4 _ ((((a1 c).1.fst').mul (c1.snd')).add (((a1 d).1.fst').mul (d1.snd')))
      ⟨fun a => by simp [cupProductCochain, a0], fun u v w => by simp [cupProductCochain, (a1 _).2, c2, d2]; ring⟩ h
    have t := oi (cupProductCochain (β c) c'.1 + cupProductCochain (β d) d'.1 + cupProductCochain l e) (((((b1 c).fst').mul (c1.snd')).add (((b1 d).fst').mul (d1.snd'))).add
      ((hl.1.fst').mul (h1.snd'))) ⟨fun a => by simp [cupProductCochain, b0, l1], fun u v w => by simp [cupProductCochain, b2, c2, d2, h2, hl.2]; ring⟩
    rw [show (fun u v => _) = cupProductCochain (β (K c)) (κ c').1 + cupProductCochain (β (K d)) (κ d').1 + cupProductCochain l (e ∘ k) from funext₂ fun u v => by simp [cupProductCochain, bk, kl, kk]] at t
    have q1 := q _ e h1 h2
    have q2 := q (cupProductCochain (α (K c)) (κ c').1 + cupProductCochain (α (K d)) (κ d').1) (e ∘ k) (h1.comp ck) fun u v => by simp [cupProductCochain, ak, kk, mk, h2]
    simp only [hF, map_add, f4 e _ _ (a1 c) (a1 d) _ c'.2 _ d'.2 h1 h2] at t q1 q2 ⊢
    linear_combination t + q2 - q1
  obtain ⟨s, hs⟩ := cocycleObstruction_isContinuousActionFixing (fun c => F ((ε : ℂ_[p][ε]) • c)) (fun c => κ.dualMap (F (K c))) F key
  have i := Submodule.dualQuotEquivDualAnnihilator ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))
  have := Module.Finite.of_basis b'
  have := i.finiteDimensional
  refine snd_eq_zero_of_mul_det_eq_trace_pow_linearMap (Submodule.mkQ _) (Submodule.mkQ_surjective _) b A F κ.dualMap ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).dualAnnihilator
    (by rw [← i.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_eq_card_basis b', Fintype.card_fin]) s (fun c h => LinearMap.ext fun c' => ?_) (fun c h => ?_)
    (fun c => (Submodule.mem_dualAnnihilator _).2 fun c' h => ?_) (fun c => ⟨K c, K2 c, hs c⟩) γ e
  · obtain ⟨t, ht⟩ := (mkQ_Bc_eq_zero_iff_smul_character_sub_one c).1 h
    obtain ⟨c1, c2⟩ := continuous_and_cocycle_of_mem_Zc₂ c'.2
    have w : ∀ a b, c'.1 (a * b) = c'.1 a + c'.1 b + cupProductCochain (⇑ψ - 1) c'.1 a b := fun a b => by simp only [cupProductCochain, c2, LinearMap.mk₂_apply, Pi.sub_apply, Pi.one_apply]; ring
    rw [hF, show α c = -t.fst • (⇑ψ - 1) by ext y; simp [hα, ht]; linear_combination t.fst * e1 y,
      show β c = t.fst • l - t.snd • (⇑ψ - 1) by ext y; simp [hβ, ht, e2]; linear_combination (t.fst * l y + t.snd) * e1 y]
    generalize ⇑ψ - 1 = η at w
    simp [q _ _ c1 w, o3 _ _ w, f2 _ c'.2]
  · obtain ⟨t, ht⟩ := o2 _ (a1 c) fun c' m => (Fe c ⟨c', m⟩).symm.trans (LinearMap.congr_fun h _)
    exact mkQ_Bc_eps_smul_eq_zero e1 c fun y => (hα c y).symm.trans (ht y)
  · obtain ⟨t, ht⟩ := (mkQ_Bc_eq_zero_iff_smul_character_sub_one c').1 ((Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))).2 h)
    have w := o3 (cupProductCochain (β c) (⇑ψ - 1) + cupProductCochain l (α c)) (β c) fun u v => by simp [cupProductCochain, b2]; ring
    rw [hF, ht, map_smul, map_smul, map_smul, map_smul, q _ _ (a1 c).1 fun u v => by simp [cupProductCochain, (a1 c).2]; ring, f3 _ (a1 c), sub_zero, ← smul_add, ← map_add, w, smul_zero]
end ProPGrothendieck.IR
