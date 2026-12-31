import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Parts.Part01

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology FreeAbelianGroup Module
section
variable {p : ℕ} [Fact p.Prime] {κ E E' E'' : Type} [AddCommGroup E] [Module ℂ_[p] E] [AddCommGroup E'] [Module ℂ_[p] E'] [AddCommGroup E''] [Module ℂ_[p] E''] (U : Filter κ)
variable (p) in
def tmW (a : κ → E) (x : E) : Prop := ∀ l : Dual ℂ_[p] E, Tendsto (fun z => l (a z)) U (𝓝 (l x))
variable {U} {a : κ → E} {x y : E}
theorem weakLimit_unique [U.NeBot] (h : tmW p U a x) (h' : tmW p U a y) : x = y :=
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by rw [map_sub, tendsto_nhds_unique (h l) (h' l), sub_self])
theorem weakLimit_sum {I : Type} [Fintype I] {a : I → κ → E} {x : I → E} (h : ∀ i, tmW p U (a i) (x i)) : tmW p U (fun z => ∑ i, a i z) (∑ i, x i) := fun l => by
  simpa only [map_sum] using tendsto_finsetSum _ fun i _ => h i l
theorem weakLimit_map (h : tmW p U a x) (L : E →ₗ[ℂ_[p]] E') : tmW p U (fun z => L (a z)) (L x) := fun l => h (l ∘ₗ L)
theorem weakLimit_bilinear [Module.Finite ℂ_[p] E] (h : tmW p U a x) {c : κ → E'} {y : E'} (h' : tmW p U c y) (b : E →ₗ[ℂ_[p]] E' →ₗ[ℂ_[p]] E'') : tmW p U (fun z => b (a z) (c z)) (b x y) := fun l => by
  let β := finBasis ℂ_[p] E
  have k : ∀ u w, l (b u w) = ∑ i, β.coord i u * (l ∘ₗ b (β i)) w := fun u w => by
    conv_lhs => rw [← β.sum_repr u]
    simp [-Basis.sum_repr, LinearMap.sum_apply]
  simp only [k]
  exact tendsto_finsetSum _ fun i _ => (h _).mul (h' _)
theorem exists_weakLimit_of_finite [Module.Finite ℂ_[p] E] (h : ∀ l : Dual ℂ_[p] E, ∃ t, Tendsto (fun z => l (a z)) U (𝓝 t)) : ∃ x, tmW p U a x := by
  let β := finBasis ℂ_[p] E
  choose t ht using h
  refine ⟨∑ i, t (β.coord i) • β i, fun l => ?_⟩
  have k : ∀ u, l u = ∑ i, β.coord i u * l (β i) := fun u => by
    conv_lhs => rw [← β.sum_repr u]
    simp [-Basis.sum_repr]
  simp only [map_sum, map_smul, smul_eq_mul, k (a _)]
  exact tendsto_finsetSum _ fun i _ => (ht _).mul_const _
omit [Module ℂ_[p] E] [Module ℂ_[p] E'] in
theorem map_freeAbelianGroup_lift {α F : Type} [FunLike F E E'] [AddMonoidHomClass F E E'] (L : F) (f : α → E) (a) : L (lift f a) = lift (L ∘ f) a :=
  DFunLike.congr_fun (lift_ext ((L : E →+ E').comp (lift f)) (lift (L ∘ f)) fun x => by simp) a
theorem exists_dual_extending_weak_limit [U.NeBot] (e : κ → Dual ℂ_[p] E) : ∃ R : Dual ℂ_[p] E, ∀ f t, Tendsto (e · f) U (𝓝 t) → R f = t := by
  let T : Submodule ℂ_[p] E := ⟨⟨⟨{f | ∃ t, Tendsto (e · f) U (𝓝 t)}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by simpa using a.add b⟩⟩, 0, by simp⟩, fun c _ ⟨_, a⟩ => ⟨_, by simpa using a.const_mul c⟩⟩
  choose t ht using fun f : T => f.2
  obtain ⟨R, h⟩ := LinearMap.exists_extend (p := T) ⟨⟨t, fun f g => tendsto_nhds_unique (ht _) (by simpa using (ht f).add (ht g))⟩, fun c f => tendsto_nhds_unique (ht _) (by simpa using (ht f).const_mul c)⟩
  exact ⟨R, fun f s o => (LinearMap.congr_fun h ⟨f, s, o⟩).trans (tendsto_nhds_unique (ht _) o)⟩
theorem weakLimit_lift {α : Type} {f : κ → α → E} {g : α → E} (h : ∀ s, tmW p U (f · s) (g s)) (a) : tmW p U (fun z => lift (f z) a) (lift g a) := fun l => by
  induction a using FreeAbelianGroup.induction_on with
  | zero => simpa using tendsto_const_nhds
  | of s => simpa using h s l
  | neg s e => simpa using e.neg
  | add _ _ a b => simpa using a.add b
end
section
variable {p : ℕ} [Fact p.Prime] {I G κ A : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : FreeGroup I →* G} {r : FreeGroup I}
  {D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)} (hD : tmF D) {v : G →* G} {U : Filter κ} [U.NeBot] {w : κ → I → FreeGroup I} {m : κ → FreeAbelianGroup (FreeGroup I)}
  [Ring A] [Algebra ℂ_[p] A] [Module.Finite ℂ_[p] A] {ρ : G →* A}
include hD
theorem exists_jacobian_cocycle_on_generators (h1 : ∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (v (π (.of i))))) (h2 : ∀ f : G → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0))
    (hc : ∀ l : Dual ℂ_[p] A, Continuous (l ∘ ρ)) (hv : ∀ y, ρ (v y) = ρ y) (hx : ∀ (a : κ → _) (l : Dual ℂ_[p] A), ∃ t, Tendsto (fun z => lift (l ∘ ρ ∘ π) (a z)) U (𝓝 t)) :
    ∃ (J : I → I → A) (μ : A), tmW p U (fun z => lift (ρ.comp π) (∑ i, D (w z i) i - m z - 1)) (∑ i, J i i - μ - 1) ∧ (∀ j, ∑ i, lift (ρ.comp π) (D r i) * J i j = μ * lift (ρ.comp π) (D r j)) ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ_[p] M] [Module A M] [IsScalarTower ℂ_[p] A M] (c : G → M), isTwistedCocycle ρ c → (∀ l : Dual ℂ_[p] M, Continuous (l ∘ c)) → ∀ i, c (v (π (.of i))) = ∑ j, J i j • c (π (.of j)) := by
  have ex : ∀ a : κ → _, ∃ x, tmW p U (fun z => lift (ρ.comp π) (a z)) x := fun a => exists_weakLimit_of_finite fun l => by simpa only [map_freeAbelianGroup_lift, MonoidHom.coe_comp] using hx a l
  choose L hL using ex
  refine ⟨fun i j => L (fun z => D (w z i) j), L m, fun l => ?_, fun j => ?_, fun M _ _ _ _ c h k i => ?_⟩
  · simp only [map_sub, map_sum, one_def, lift_apply_of, map_one]
    exact ((tendsto_finsetSum _ fun i _ => hL _ l).sub (hL m l)).sub tendsto_const_nhds
  · have t : ∀ s, Tendsto (fun z => π (FreeGroup.lift (w z) s)) U (𝓝 (v (π s))) := fun s => by
      induction s with
      | C1 => simpa using tendsto_const_nhds
      | of i => simpa using h1 i
      | inv_of i e => simpa using e.inv
      | mul _ _ a b => simpa using a.mul b
    refine weakLimit_unique (weakLimit_sum fun i => weakLimit_bilinear (weakLimit_lift (f := fun z => (ρ.comp π).comp (FreeGroup.lift (w z))) (g := ρ.comp π) (fun s l => ?_) (D r i)) (hL fun z => D (w z i) j) (LinearMap.mul ℂ_[p] A)) fun l => ?_
    · simpa [hv, Function.comp_def] using ((hc l).tendsto _).comp (t s)
    have := (h2 _ (hc l) j).add (weakLimit_map (hL m) (LinearMap.mulRight ℂ_[p] (lift (ρ.comp π) (D r j))) l)
    rw [zero_add] at this
    refine this.congr fun z => ?_
    have e := twistedCocycle_eq_fox_sum hD (φ := (ρ.comp π).comp (FreeGroup.lift (w z))) (c := fun s => lift (ρ.comp π) (D (FreeGroup.lift (w z) s) j)) (fun s t => by
      beta_reduce; rw [map_mul]; exact (fox_derivative_cocycle_and_generator_values hD _ j).1 _ _) r
    simp only [FreeGroup.lift_apply_of, smul_eq_mul] at e
    simp only [LinearMap.mul_apply', ← e, LinearMap.mulRight_apply]
    rw [Function.comp_assoc, ← map_freeAbelianGroup_lift, ← map_add, ← MonoidHom.coe_comp, ← liftMonoid_coe, map_sub, map_mul, sub_add_cancel]
  · refine weakLimit_unique (U := U) (a := fun z => c (π (w z i))) (fun l => ((k l).tendsto _).comp (h1 i)) ?_
    have := weakLimit_sum fun j => weakLimit_map (hL fun z => D (w z i) j) ((LinearMap.toSpanSingleton A M (c (π (.of j)))).restrictScalars ℂ_[p])
    refine (congrArg (tmW p U · _) (funext fun z => ?_)).mpr this
    exact twistedCocycle_eq_fox_sum hD (φ := ρ.comp π) (c := c ∘ π) (fun s t => by simpa using h _ _) _
omit hD [Fintype I] [DecidableEq I] [IsTopologicalGroup G] [Algebra ℂ_[p] A] [Module.Finite ℂ_[p] A] in
theorem cocycle_eq_zero_of_generators_eq_zero₂ (d : DenseRange π) {M : Type} [AddCommGroup M] [Module ℂ_[p] M] [Module A M] {c : G → M} (h : isTwistedCocycle ρ c) (k : ∀ l : Dual ℂ_[p] M, Continuous (l ∘ c)) (z : ∀ i, c (π (.of i)) = 0) (y : G) : c y = 0 := by
  have t : ∀ s, c (π s) = 0 := fun s => by
    induction s with
    | C1 => rw [map_one, isTwistedCocycle_apply_one h]
    | of i => exact z i
    | inv_of i e => rw [map_inv, isTwistedCocycle_apply_inv h, e, smul_zero, neg_zero]
    | mul _ _ a b => rw [map_mul, h, a, b, smul_zero, add_zero]
  exact (forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => congrFun (d.equalizer (k l) continuous_const (funext fun s => by simp [t])) y
end
open LinearMap in
theorem trace_comp_eq_trace_sum_diag_sub {B W I : Type} [CommRing B] [AddCommGroup W] [Module B W] [Module.Free B W] [Module.Finite B W] [Fintype I] [DecidableEq I] (d e : I → End B W) {a b : I} (n : a ≠ b)
    (ua : IsUnit (e a)) (ub : IsUnit (d b)) (z : ∑ i, d i * e i = 0) : ∃ (r : ℕ) (ι : (Fin r → B) →ₗ[B] (I → W)) (o : (I → W) →ₗ[B] (Fin r → B)), (∀ x, o (ι x) = x) ∧ (∀ x, ∑ i, d i (ι x i) = 0) ∧
      (∀ ξ : I → W, ∑ i, d i (ξ i) = 0 → (o ξ = 0 ↔ ∃ w, ∀ i, ξ i = e i w)) ∧ ∀ (J : I → I → End B W) μ, (∀ j, ∑ i, d i * J i j = μ * d j) → (∀ i, e i = ∑ j, J i j * e j) →
        trace B _ (o ∘ₗ (pi fun i => ∑ j, J i j ∘ₗ proj j) ∘ₗ ι) = trace B W (∑ i, J i i - μ - 1) := by
  obtain ⟨e', e1⟩ := ua.exists_left_inv
  obtain ⟨d', d1⟩ := ub.exists_left_inv
  have e2 : e a * e' = 1 := ua.mul_right_cancel (by rw [mul_assoc, e1, mul_one, one_mul])
  have d2 : d b * d' = 1 := ub.mul_right_cancel (by rw [mul_assoc, d1, mul_one, one_mul])
  replace e1 := LinearMap.congr_fun e1
  replace e2 := LinearMap.congr_fun e2
  replace d1 := LinearMap.congr_fun d1
  replace d2 := LinearMap.congr_fun d2
  replace z := LinearMap.congr_fun z
  simp only [End.mul_apply, End.one_apply, LinearMap.sum_apply, LinearMap.zero_apply] at e1 e2 d1 d2 z
  obtain ⟨dd, hd⟩ : ∃ dd : (I → W) →ₗ[B] W, ∀ ξ, dd ξ = ∑ i, d i (ξ i) := ⟨∑ i, d i ∘ₗ proj i, fun ξ => by simp [LinearMap.sum_apply]⟩
  have ds : ∀ x, dd (Pi.single b x) = d b x := fun x => by
    rw [hd, Finset.sum_eq_single b (fun j _ o => by rw [Pi.single_eq_of_ne o, map_zero]) (by simp), Pi.single_eq_same]
  let s := single B (fun _ : I => W) b ∘ₗ d'
  let q := e' ∘ₗ proj (φ := fun _ : I => W) a
  obtain ⟨r, rs, ex, r1, r2, r3, r4⟩ : ∃ (r : ℕ) (rs : (I → W) →ₗ[B] (Fin r → B)) (ex : (Fin r → B) →ₗ[B] (I → W)), (∀ η, η a = 0 → ex (rs η) = η - Pi.single b (η b)) ∧ (∀ x, rs (ex x) = x) ∧
      (∀ x, ex x a = 0) ∧ ∀ y, rs (Pi.single b y) = 0 := by
    let β := ((Free.chooseBasis B ({i // i ≠ a ∧ i ≠ b} → W)).reindex (Fintype.equivFin _)).equivFun
    refine ⟨_, β.toLinearMap ∘ₗ funLeft B W Subtype.val, (pi fun i => if h : i ≠ a ∧ i ≠ b then proj ⟨i, h⟩ else 0) ∘ₗ β.symm.toLinearMap, fun η h => funext fun i => ?_,
      fun x => β.eq_symm_apply.1 (funext fun i => by simp [funLeft_apply, i.2, -Basis.equivFun_symm_apply]), fun x => by simp, fun y => β.map_eq_zero_iff.2 (funext fun i => Pi.single_eq_of_ne i.2.2 _)⟩
    by_cases x : i = a
    · simp [x, h, n]
    by_cases y : i = b <;> simp [x, y, funLeft_apply]
  have k1 : ∀ ξ, dd ((1 - s ∘ₗ dd) ξ) = 0 := fun ξ => by simp [s, ds, d2]
  have de : ∀ w, dd (pi e w) = 0 := fun w => (hd _).trans (z w)
  have io : ((1 - s ∘ₗ dd) ∘ₗ ex) ∘ₗ (rs ∘ₗ (1 - pi e ∘ₗ q)) = 1 - s ∘ₗ dd - pi e ∘ₗ q := LinearMap.ext fun ξ => by
    simp only [comp_apply]
    rw [r1 _ (by simp [q, e2])]
    simp [s, ds, d1, de, Pi.single_sub]
    abel
  refine ⟨_, (1 - s ∘ₗ dd) ∘ₗ ex, rs ∘ₗ (1 - pi e ∘ₗ q), fun x => ?_, fun x => (hd _).symm.trans (k1 _), fun ξ h => ⟨fun o => ⟨q ξ, fun i => ?_⟩, ?_⟩, fun J μ h1 h2 => ?_⟩
  · simp [s, q, r2, r3, r4, n]
  · have := congrFun (LinearMap.congr_fun io ξ) i
    rw [comp_apply, o, map_zero] at this
    simpa [hd, h, sub_eq_zero] using this.symm
  · rintro ⟨w, h⟩
    obtain rfl : ξ = pi e w := funext h
    simp [q, e1]
  obtain ⟨T, hT⟩ : ∃ T, T = pi fun i => ∑ j, J i j ∘ₗ proj (φ := fun _ : I => W) j := ⟨_, rfl⟩
  have Ta : ∀ ξ i, T ξ i = ∑ j, J i j (ξ j) := fun ξ i => by simp [hT, LinearMap.sum_apply]
  have Ts : ∀ x i j, T (Pi.single j x) i = J i j x := fun x i j => by
    rw [Ta, Finset.sum_eq_single j (fun j _ o => by rw [Pi.single_eq_of_ne o, map_zero]) (by simp), Pi.single_eq_same]
  rw [← hT, trace_comp_comm', comp_assoc, io, comp_sub, comp_sub, map_sub, map_sub, map_sub, map_sub, ← comp_assoc dd, ← comp_assoc q, trace_comp_comm' dd, trace_comp_comm' q]
  congr 2
  · have : T ∘ₗ (1 : End B (I → W)) = ∑ i, (T ∘ₗ single B (fun _ : I => W) i) ∘ₗ proj i := LinearMap.ext fun ξ => by
      simp [LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single]
    rw [this, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [trace_comp_comm']; exact congrArg _ (LinearMap.ext fun x => Ts x i i)
  · refine congrArg _ (LinearMap.ext fun x => ?_)
    have := LinearMap.congr_fun (h1 b) (d' x)
    simpa [LinearMap.sum_apply, s, hd, Ts, d2] using this
  · refine LinearMap.ext fun x => ?_
    have := LinearMap.congr_fun (h2 a) x
    simp only [LinearMap.sum_apply, End.mul_apply] at this
    simp [q, Ta, ← this, e1]
theorem isTwistedCocycle_sub_one {G A : Type} [Group G] [Ring A] (ρ : G →* A) : isTwistedCocycle ρ (ρ · - 1) := fun s t => by
  beta_reduce; rw [map_mul, smul_eq_mul, mul_sub, mul_one, sub_add_sub_cancel']
theorem existsUnique_coordinates_of_cocycle {p : ℕ} [Fact p.Prime] {I G Y B W : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G] {π : FreeGroup I →* G} {r : FreeGroup I} {D} (hD : tmF D) (P1 : DenseRange π) (P2 : π r = 1)
    [CommRing B] [Algebra ℂ_[p] B] [AddCommGroup W] [Module B W] [Module ℂ_[p] W] [IsScalarTower ℂ_[p] B W] [Module.Free B W] [Module.Finite B W] {ρ : G →* End B W} {v' : G →* G} {v : Y → Y} {j : G → Y}
    (vv : ∀ y, j (v' y) = v (j y)) (vc : Continuous v') (hc : ∀ l : Dual ℂ_[p] _, Continuous (l ∘ ρ)) (hv : ∀ y, ρ (v' y) = ρ y) {J : I → I → End B W} {ν : End B W}
    (j2 : ∀ k, ∑ i, lift (ρ.comp π) (D r i) * J i k = ν * lift (ρ.comp π) (D r k))
    (j3 : ∀ (M : Type) [AddCommGroup M] [Module ℂ_[p] M] [Module (End B W) M] [IsScalarTower ℂ_[p] (End B W) M] (c : G → M), isTwistedCocycle ρ c → (∀ l : Dual ℂ_[p] M, Continuous (l ∘ c)) → ∀ i, c (v' (π (.of i))) = ∑ k, J i k • c (π (.of k)))
    {a b} (ne : a ≠ b) (ua : IsUnit (ρ (π (.of a)) - 1)) (ub : IsUnit (lift (ρ.comp π) (D r b))) {Q : (Y → W) → Prop} (q1 : ∀ d, Q d → (∀ l : Dual ℂ_[p] _, Continuous fun y => l (d (j y))) ∧ isTwistedCocycle ρ fun y => d (j y))
    (q2 : ∀ c, isTwistedCocycle (ρ.comp π) c → c r = 0 → ∃ d, Q d ∧ ∀ i, d (j (π (.of i))) = c (.of i)) {E : (Y → W) → Prop} (hE : ∀ d, E d ↔ ∃ w, ∀ y, d (j y) = ρ y w - w) :
    ∃ (N : ℕ) (c : Fin N → Y → W) (K : Matrix (Fin N) (Fin N) B), (∀ i, Q (c i) ∧ E (c i ∘ v - ∑ k, K k i • c k)) ∧ K.trace = LinearMap.trace B W (∑ i, J i i - ν - 1) ∧
      ∀ d : Y → W, (∀ l : Dual ℂ_[p] _, Continuous fun y => l (d (j y))) → (isTwistedCocycle ρ fun y => d (j y)) → ∃! a : Fin N → B, E (d - ∑ k, a k • c k) := by
  have zr : ∀ (M : Type) [AddCommGroup M] [Module (End B W) M] (c : G → M), isTwistedCocycle ρ c → ∑ i, lift (ρ.comp π) (D r i) • c (π (.of i)) = 0 := fun M _ _ c e =>
    (twistedCocycle_eq_fox_sum hD (c := c ∘ π) (fun s t => by simpa using e _ _) _).symm.trans ((congrArg c P2).trans (isTwistedCocycle_apply_one e))
  have b1 := isTwistedCocycle_sub_one ρ
  obtain ⟨N, ι, o, l1, l2, l3, l4⟩ := trace_comp_eq_trace_sum_diag_sub (fun i => lift (ρ.comp π) (D r i)) (fun i => ρ (π (.of i)) - 1) ne ua ub (zr _ _ b1)
  have tr := l4 J ν j2 fun i => by
    have := j3 _ _ b1 (fun l => ((hc l).sub continuous_const).congr fun y => (map_sub l _ _).symm) i
    rwa [hv] at this
  generalize hT : (LinearMap.pi fun i => ∑ j, J i j ∘ₗ LinearMap.proj j) = T at tr
  have ex : ∀ k, ∃ d, Q d ∧ ∀ i, d (j (π (.of i))) = ι (Pi.single k 1) i := fun k => by
    obtain ⟨e1, e2⟩ := isTwistedCocycle_sum_foxDerivative hD (ρ.comp π) (ι (Pi.single k 1))
    exact (q2 _ e1 (l2 _)).imp fun d h => ⟨h.1, fun i => (h.2 i).trans (e2 i)⟩
  choose c c1 c2 using ex
  let Z : Submodule B (Y → W) := ⟨⟨⟨{d | (∀ l : Dual ℂ_[p] _, Continuous fun y => l (d (j y))) ∧ isTwistedCocycle ρ fun y => d (j y)}, fun x y => ⟨fun l => ((x.1 l).add (y.1 l)).congr fun y => (map_add l _ _).symm, fun s t => by
    have := congrArg₂ (· + ·) (x.2 s t) (y.2 s t)
    simpa only [Pi.add_apply, smul_add, add_add_add_comm] using this⟩⟩, fun l => by simpa using continuous_const, fun s t => by simp⟩,
    fun b _ x => ⟨fun l => x.1 (l ∘ₗ (LinearMap.lsmul B _ b).restrictScalars _), fun s t => by
      have := congrArg (b • ·) (x.2 s t)
      simpa only [Pi.smul_apply, smul_add, End.smul_def, map_smul] using this⟩⟩
  have cz : ∀ k, c k ∈ Z := fun k => q1 _ (c1 k)
  have key : ∀ d ∈ Z, ∀ x : Fin N → B, E (d - ∑ k, x k • c k) ↔ x = o fun i => d (j (π (.of i))) := fun d q x => by
    have q' : d - ∑ k, x k • c k ∈ Z := sub_mem q (sum_mem fun j _ => Z.smul_mem _ (cz j))
    have e : (fun i => (d - ∑ k, x k • c k) (j (π (.of i)))) = (fun i => d (j (π (.of i)))) - ι x := funext fun i => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [Finset.sum_apply, c2, map_sum]
    have := l3 _ (zr _ _ q'.2)
    rw [e, map_sub, l1, sub_eq_zero] at this
    rw [eq_comm, this, hE]
    generalize d - ∑ k, x k • c k = f at q'
    refine exists_congr fun y => ⟨fun t i => t _, fun t z => sub_eq_zero.1 (cocycle_eq_zero_of_generators_eq_zero₂ (p := p) (ρ := ρ) P1 (c := fun z => f (j z) - (ρ z - 1) y) (fun s t => ?_) (fun l => ?_) (fun i => sub_eq_zero.2 (t i)) z)⟩
    · have u1 := q'.2 s t
      have u2 := b1 s t
      beta_reduce at u1 u2 ⊢
      rw [u1, u2, smul_sub _ (f (j t)), LinearMap.add_apply, add_sub_add_comm]; rfl
    · exact ((q'.1 l).sub ((hc (l ∘ₗ (LinearMap.applyₗ y).restrictScalars _)).sub (continuous_const (y := l y)))).congr fun z => by simp
  refine ⟨N, c, LinearMap.toMatrix' (o ∘ₗ T ∘ₗ ι), fun i => ⟨c1 i, (key _ ⟨fun l => ?_, fun s t => ?_⟩ _).2 ?_⟩, ?_, fun d x y => ?_⟩
  · simpa only [Function.comp_def, vv] using ((cz i).1 l).comp vc
  · simpa only [Function.comp_def, ← map_mul, vv, hv] using (cz i).2 (v' s) (v' t)
  · refine funext fun j => (LinearMap.toMatrix'_apply _ _ _).trans (congrFun (congrArg o (funext fun t => ?_)) j)
    have := j3 _ _ (cz i).2 (cz i).1 t
    simp only [vv, c2] at this
    simp [← hT, this, LinearMap.sum_apply]
  · rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix', tr]
  · simp only [key d ⟨x, y⟩]
    exact existsUnique_eq
end ProPGrothendieck.IR.J2
