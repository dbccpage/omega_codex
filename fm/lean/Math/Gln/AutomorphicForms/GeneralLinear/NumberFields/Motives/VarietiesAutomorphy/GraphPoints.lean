import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LefschetzSteps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Fibre Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset Contract Local Local.Value TensorProduct

theorem minors {C ι : Type} [CommRing C] [Fintype ι] (B : Matrix ι ι ℤ) {U x x' : ι → C} {d : C} (l : ∀ a b, U a * x b = U b * x a) (g : ∀ a, x' a = ∑ c, d * B a c * x c) (a o) :
    (∑ b, B a b • U b) * x' o = (∑ b, B o b • U b) * x' a := by
  rw [g, g, sum_mul_sum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  simp only [zsmul_eq_mul]
  linear_combination (d * B a b * B o c) * l b c

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [FaithfulSMul A Qbar] [Ring Λ] [BigLength Λ] {G : Local A} {Q : G.Value Λ}
  (scalar : ∀ a : A, Q.scalar (algebraMap A _ a) = (action Q .one).op fun _ => a • 1)
include scalar

variable {P : Factor} {m : ℕ} (X : Variety A) [e : Embedded X (P.power m)] [Jets.Base X] {L : Layout ((P.power m).prod (P.power m)) G} {p j : ℕ} [Fact p.Prime] {N : G.I → ℕ}

set_option maxHeartbeats 400000 in
theorem times_le_markB {σ : Qbar →+* Qbar} (hu : L.u = (N · • Sum.elim (fun _ => p ^ j) 1)) (conj : L.conj = Sum.elim (fun _ => σ) fun _ => .id _) (big : Tendsto N G.filter atTop)
    {R : Subalgebra A Qbar} (fg : R.toSubmodule.FG) (x y x' : Fin m → P.Var → R) (hy : ∀ k a, σ (x k a) = y k a)
    (B : Matrix P.Var P.Var ℤ) (M' : Matrix P.Var P.Var R) (d₀ : ℤ) (hx : ∀ k a, x' k a = ∑ b, M' a b * x k b) (unit : ∀ k, ∃ a, IsCoprime (x' k a) p)
    (null : ∀ h > (0 : ℝ), Null Q (p ^ ⌈h * N ·⌉₊) ∧ (∀ k a, Null Q ((y k a ^ p ^ j - x k a) ^ ⌈h * N ·⌉₊)) ∧ ∀ a b, Null Q ((M' a b - d₀ * B a b) ^ ⌈h * N ·⌉₊))
    {s : Fin m ⊕ Fin m → ℝ} {δ : ℝ} (pos : 0 ≤ s) (small : ∑ k, s k < δ)
    (T : Fin m ⊕ Fin m → Set (MvPolynomial P.Var Qbar)) (mem : ∀ k a b, .X a * .C (Sum.elim x x' k b).1 - .X b * .C (Sum.elim x x' k a).1 ∈ T k) (c) :
    times L Q (fun i => graphB e (p ^ j) B ^ ⌈δ * N i⌉₊) c ≤ (L.mark (X.prod X) Q ⊥ fun | .inl k => [(T (.inl k), s (.inl k))] | .inr k => [(T (.inr k), s (.inr k))]).comap (.proj ()) := by
  set M : ((P.power m).prod (P.power m)).Mark := fun | .inl k => [(T (.inl k), s (.inl k))] | .inr k => [(T (.inr k), s (.inr k))]
  obtain ⟨D, _, _, r, ι, ψ, left, right, ind⟩ : ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (r : R →+* D) (ι : (X.prod X).A →+* D) (ψ : D →ₐ[A] Qbar ⊗[A] (X.prod X).A),
      (∀ t, ψ (r t) = t.1 • 1) ∧ (∀ f, ψ (ι f) = 1 ⊗ₜ f) ∧ ∀ C : Submodule A (Qbar ⊗[A] (X.prod X).A), (∀ (t : R) f, t.1 ⊗ₜ f ∈ C) → ∀ b, ψ b ∈ C := by
    generalize X.prod X = Y
    exact ⟨R ⊗[A] Y.A, inferInstance, inferInstance, Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.includeRight.toRingHom, Algebra.TensorProduct.map R.val (.id ..),
      fun t => Algebra.algebraMap_eq_smul_one t.1, fun _ => rfl, fun C h b => b.inductionOn h fun _ _ a b => by rw [map_add]; exact add_mem a b⟩
  let ξ (k : Fin m) (a b : P.Var) : D := ι ((e.two.system (.inl k)).val a) * r (y k b) - ι ((e.two.system (.inl k)).val b) * r (y k a)
  let η (k : Fin m) (a b : P.Var) : D := ι ((e.two.system (.inr k)).val a) * r (x' k b) - ι ((e.two.system (.inr k)).val b) * r (x' k a)
  let z : Option (Fin m × P.Var ⊕ P.Var × P.Var) → R := (·.elim p (Sum.elim (fun t => y t.1 t.2 ^ p ^ j - x t.1 t.2) fun t => M' t.1 t.2 - d₀ * B t.1 t.2))
  let K (k : Fin m ⊕ Fin m) : Ideal D := .span (.range (uncurry (Sum.elim ξ η k)))
  let I := Sum.elim (fun k => K k ^ Sum.elim (fun _ => p ^ j) 1 k) fun t => Ideal.span {r (z t)}
  have graph : (graphB e (p ^ j) B).map ι ≤ univ.sup I := Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun ⟨k, a, b⟩ => by
    obtain ⟨C, _, π, ker⟩ : ∃ (C : Type) (_ : CommRing C) (π : D →+* C), ∀ f, π f = 0 ↔ f ∈ univ.sup I := ⟨_, _, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
    have zero (t) {f} (m : f ∈ I t) := (ker f).2 (le_sup (f := I) (mem_univ t) m)
    refine (ker (ι _)).1 ?_
    obtain _ | _ := subsingleton_or_nontrivial C
    · exact Subsingleton.elim ..
    have : CharP C p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [z, Option.elim, map_natCast] using zero (.inr none) (Ideal.mem_span_singleton_self _))
    obtain ⟨o, u⟩ := unit k
    replace u : IsUnit (π (r (x' k o))) := by simpa only [map_natCast, CharP.cast_eq_zero, isCoprime_zero_right] using (u.map r).map π
    have f (a) : π (r (y k a)) ^ p ^ j = π (r (x k a)) := by
      simpa only [z, Option.elim, Sum.elim_inl, map_sub, map_pow, sub_eq_zero] using zero (.inr (some (.inl (k, a)))) (Ideal.mem_span_singleton_self _)
    have g (a b) : π (r (M' a b)) = d₀ * B a b := by
      simpa only [z, Option.elim, Sum.elim_inr, map_sub, map_mul, map_intCast, sub_eq_zero] using zero (.inr (some (.inr (a, b)))) (Ideal.mem_span_singleton_self _)
    replace g (a) : π (r (x' k a)) = ∑ b, d₀ * B a b * π (r (x k b)) := by simp only [hx, map_sum, map_mul, g]
    have l (a o) := zero (.inl (.inl k)) (Ideal.pow_mem_pow (I := K (.inl k)) (x := ξ k a o) (Ideal.subset_span ⟨(a, o), rfl⟩) (p ^ j))
    have r (a) := zero (.inl (.inr k)) (Ideal.pow_mem_pow (I := K (.inr k)) (x := η k a o) (Ideal.subset_span ⟨(a, o), rfl⟩) 1)
    simp only [ξ, η, map_pow, map_sub, map_mul, sub_pow_char_pow, mul_pow, f, pow_one, sub_eq_zero] at l r
    replace l (a) := minors B l g a o
    simp only [equationB, ← Embedded.two_inl, ← Embedded.two_inr, map_pow, map_sub, map_mul, map_sum, map_zsmul]
    change _ * π (ι ((e.two.system (.inr k)).val b)) - _ * π (ι ((e.two.system (.inr k)).val a)) = 0
    exact (u.mul u).mul_right_eq_zero.1 (by linear_combination congr($(l a) * $(r b)) - congr($(l b) * $(r a)))
  have marks (i k) : I (.inl k) ^ ⌈s k * N i⌉₊ ≤ (((M.turn L.conj).ideal (L.u i)).map e.two.bar).comap ψ := by
    refine (pow_mul ..).ge.trans <| (Ideal.pow_le_pow_right (m := ⌈s k * L.u i k⌉₊) (Nat.ceil_le.2 ?_)).trans ?_
    · rw [congr_fun₂ hu, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_comm]; gcongr; exact Nat.le_ceil _
    obtain k | k := k
    on_goal 1 => have := pow_le_ideal e.two (M := M) L.conj (L.u i) (k := .inl k) rfl (fun a : P.Var => (x k a).1) (mem (.inl k))
    on_goal 2 => have := pow_le_ideal e.two (M := M) L.conj (L.u i) (k := .inr k) rfl (fun a : P.Var => (x' k a).1) (mem (.inr k))
    all_goals
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      refine le_trans (Ideal.pow_right_mono ?_ _) this
      refine Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun t => Ideal.mem_comap.2 <| Ideal.subset_span ⟨t, ?_⟩
      simp [ξ, η, Function.uncurry, left, right, smul_tmul', conj, hy, -Embedded.two_inl, -Embedded.two_inr]
  obtain ⟨h, ph, l⟩ := exists_pos_mul_lt (sub_pos.2 small) (Fintype.card (Option (Fin m × P.Var ⊕ P.Var × P.Var)))
  let n (i t) := ⌈Sum.elim s (fun _ : Option (Fin m × P.Var ⊕ P.Var × P.Var) => h) t * N i⌉₊
  have room : ∀ᶠ i in G.filter, ∑ t, n i t < ⌈δ * N i⌉₊ := by
    have := (tendsto_finsetSum univ fun t _ => tendsto_nat_ceil_mul_div_atTop (a := Sum.elim s (fun _ : Option (Fin m × P.Var ⊕ P.Var × P.Var) => h) t) (Sum.rec pos (fun _ => ph.le) t)).comp
      (tendsto_natCast_atTop_atTop.comp big)
    filter_upwards [this.eventually_lt_const (u := δ) (by simpa [lt_sub_iff_add_lt'] using l), big.eventually_gt_atTop 0] with i l p
    exact Nat.lt_ceil.2 ((div_lt_iff₀ (Nat.cast_pos.2 p)).1 (by rwa [Nat.cast_sum, sum_div]))
  refine (times_eq ..).trans_le <| iSup₂_le fun v hv => Set.range_subset_iff.2 fun q => mem_mark.2 fun _ ω l kill => ?_
  obtain ⟨Ω, fg, inside⟩ : ∃ Ω : Submodule A Qbar, Ω.FG ∧ ∀ (t : R) (c : _ → A), t * ∑ k, c k • ω k ∈ Ω :=
    ⟨_, fg.mul (Submodule.fg_span (Set.finite_range ω)), fun t c => Submodule.mul_mem_mul t.2 ((Submodule.mem_span_range_iff_exists_fun A).2 ⟨c, rfl⟩)⟩
  refine .trans (by simp [action, toVec]) <| LinearMap.congr_fun (sum_eq_zero_of_null scalar L.frame (z := fun t i => (z t).1 ^ ⌈h * N i⌉₊)
    (Option.rec (null h ph).1 (Sum.rec (fun _ => (null h ph).2.1 ..) fun _ => (null h ph).2.2 ..)) fg ω (fun k => pair (l k) v) (room.mono fun i room a b => ?_)) q
  let φ : Qbar ⊗[A] (X.prod X).A →ₗ[Qbar] Qbar := ∑ k, ω k • (l k i a).baseChange Qbar
  have val (t f) : φ (t ⊗ₜ f) = t * ∑ k, l k i a f • ω k := by simp [φ, mul_sum, mul_comm]
  have : ι (v i b) ∈ (((M.turn L.conj).ideal (L.u i)).map e.two.bar).comap ψ ⊔ .span (.range fun t => r (z t) ^ ⌈h * N i⌉₊) :=
    ((Ideal.map_pow ..).trans_le <| (Ideal.pow_right_mono graph _).trans <| (Ideal.pow_le_pow_right room).trans <| (pow_iSup_le univ I (n i)).trans <| Finset.sup_le <|
      Sum.rec (fun k _ => le_sup_of_le_left (marks i k)) fun t _ => le_sup_of_le_right ((Ideal.span_singleton_pow ..).trans_le (Ideal.span_mono (Set.singleton_subset_iff.2 ⟨t, rfl⟩))))
      (Ideal.mem_map_of_mem ι (hv i b).2)
  obtain ⟨f, hf, _, hg, eq⟩ := Submodule.mem_sup.1 this
  obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
  replace ind (b) : φ (ψ b) ∈ Ω := ind (Ω.comap (φ.restrictScalars A)) (fun t f => show φ _ ∈ Ω by rw [val]; exact inside ..) b
  refine ⟨fun t => ⟨_, ind (g t)⟩, ?_⟩
  simpa [left, right, val, pair, smul_pow, show φ (ψ f) = 0 by simpa [φ] using kill i a _ hf] using congr(φ (ψ $eq.symm))

end GeneralLinearForms.Link.VarietiesAutomorphy
