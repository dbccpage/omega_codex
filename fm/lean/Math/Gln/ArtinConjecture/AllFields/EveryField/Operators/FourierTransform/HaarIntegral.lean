import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.HaarJacobian
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
variable (j : ℕ) [hj : Fact j.Prime] {ι V C G G' : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V] (B : Module.Basis ι ℚ V) [Field C] [CharZero C]
  [AddCommGroup G] [AddCommGroup G'] {f : V → C} {s s' w : C} {r r' : ℚ} {x : V} {m : ℕ}

theorem cs_eq {H : AddSubgroup G} {F : G → C} (h : HasCosetSum H F s) {x y} (m : x - y ∈ H) : F x = F y := by
  obtain ⟨_, e, -⟩ := h
  rw [e, e, QuotientAddGroup.eq_iff_sub_mem.2 m]

theorem cs_lift {H : AddSubgroup G} {φ : G' →+ G} {f : G' → C} (h : HasCosetSum (H.comap φ) f s) : ∃ F, HasCosetSum H F s ∧ ∀ x, F (φ x) = f x := by
  obtain ⟨I, _, y, c, rfl, rfl⟩ := h.rep
  exact ⟨fun x => ∑ i, if x - φ (y i) ∈ H then c i else 0, .sum _ fun i => .one (φ (y i)) fun _ => ⟨(if_pos ·), (if_neg ·)⟩, by simp⟩

def IntegralAtPrimeSubring : Subring ℚ := (PadicInt.subring j).comap (Rat.castHom _)
def O : AddSubgroup V := (AddSubgroup.pi .univ fun _ => (IntegralAtPrimeSubring j).toAddSubgroup).comap B.equivFun.toAddMonoidHom
variable (C) in
def md : ℚ →*₀ C := ⟨⟨fun r => ((padicNorm j r : ℚ) : C)⁻¹, by simp⟩, by simp, by simp [mul_comm]⟩

def HasHaarIntegral (f : V → C) (w : C) : Prop := ∃ g : Module.End ℚ V, g.det ≠ 0 ∧ HasCosetSum (O j B) (fun x => f (g x)) (md j C g.det * w)
def int (f : V → C) : C := Classical.epsilon (HasHaarIntegral j B f)
def node (m : ℕ) (c : ι → Fin (j ^ (2 * m))) : V := ∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • B d
def rs (m : ℕ) (f : V → C) : C := (∑ c, f (node j B m c)) / (j ^ m) ^ Fintype.card ι

structure IsSchwartzOfLevel (r : ℚ) (f : V → C) : Prop where
  ne : r ≠ 0
  per : ∀ a ∈ O j B, Periodic f (r • a)
  bdd : ∀ x, f x ≠ 0 → r • x ∈ O j B

def small : Filter ℚ := (𝓝[≠] (0 : ℚ_[j])).comap Rat.cast

theorem small_mem (t : ℚ) : ∀ᶠ r in small j, r * t ∈ IntegralAtPrimeSubring j := by
  have : Tendsto (fun r : ℚ_[j] => ‖r * t‖) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact (((this.eventually_le_const one_pos).filter_mono nhdsWithin_le_nhds).comap _).mono fun r h => by simpa [IntegralAtPrimeSubring] using h
theorem small_ne : ∀ᶠ r in small j, r ≠ 0 := (eventually_mem_nhdsWithin.comap _).mono fun r h => by simpa using h
theorem small_pow : Tendsto (fun m : ℕ => (j : ℚ) ^ m) atTop (small j) := tendsto_comap_iff.2 <| tendsto_nhdsWithin_iff.2
  ⟨by simpa [comp_def] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := j)), by simp [hj.out.ne_zero]⟩

variable {j B}
theorem modulus_eq_zpow_padicValRat (h : r ≠ 0) : md j C r = j ^ padicValRat j r := by simp [md, h]
theorem md_self_eq : md j C j = j := by simp [md]
theorem modulus_neg₂ : md j C (-r) = md j C r := by simp [md]
theorem mem_O : x ∈ O j B ↔ ∀ i, B.repr x i ∈ IntegralAtPrimeSubring j := Set.mem_univ_pi
theorem mem_integralAtPrimeSubring_iff : r ∈ IntegralAtPrimeSubring j ↔ ¬ j ∣ r.den := ⟨fun h d => PadicInt.prime_p.not_unit (isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (PadicInt.isUnit_den r h)), Padic.norm_rat_le_one⟩
theorem smul_O (h : r ∈ IntegralAtPrimeSubring j) (m : x ∈ O j B) : r • x ∈ O j B := mem_O.2 fun i => by simpa using mul_mem h (mem_O.1 m i)
theorem basis_O (i) : B i ∈ O j B := mem_O.2 fun k => by simp [Finsupp.single_apply, ite_mem]
theorem repr_node (c i) : B.repr (node j B m c) i = (c i : ℕ) / (j : ℚ) ^ m := by rw [node, B.repr_sum_self]

variable (j B) in
theorem small_O (x : V) : ∀ᶠ r in small j, r • x ∈ O j B := (eventually_all.2 fun i => small_mem j (B.repr x i)).mono fun _ h => by simpa [mem_O] using h

variable (j B) in
theorem small_form (g : V →ₗ[ℚ] ℚ) : ∀ᶠ r in small j, ∀ x ∈ O j B, r * g x ∈ IntegralAtPrimeSubring j := (eventually_all.2 fun i => small_mem j (g (B i))).mono fun r h x m => by
  rw [← B.sum_repr x, map_sum, Finset.mul_sum]
  exact sum_mem fun i _ => by rw [map_smul, smul_eq_mul, mul_left_comm]; exact mul_mem (mem_O.1 m i) (h i)

variable (j B) in
theorem small_map {κ V' : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup V'] [Module ℚ V'] (B' : Module.Basis κ ℚ V') (g : V →ₗ[ℚ] V') :
    ∀ᶠ r in small j, ∀ x ∈ O j B, r • g x ∈ O j B' :=
  (eventually_all.2 fun i => small_form j B (B'.coord i ∘ₗ g)).mono fun _ h x m => mem_O.2 fun i => by simpa using h i x m

theorem jac {g : Module.End ℚ V} (d : g.det ≠ 0) (h : HasCosetSum (O j B) f s) (h' : HasCosetSum (O j B) (fun x => f (g x)) s') : s' = md j C g.det * s := by
  let H : AddSubgroup (ι → ℚ_[j]) := .pi .univ fun _ => (PadicInt.subring j).toAddSubgroup
  let φ : V →+ ι → ℚ_[j] := ((Rat.castHom ℚ_[j]).toAddMonoidHom.compLeft ι).comp B.equivFun.toAddMonoidHom
  have eq : (H : Set (ι → ℚ_[j])) = Metric.closedBall 0 1 := by ext; simp [H, AddSubgroup.mem_pi, pi_norm_le_iff_of_nonneg]
  have o : IsOpen (H : Set (ι → ℚ_[j])) := eq ▸ IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  obtain ⟨F, h, e⟩ := cs_lift (H := H) (φ := φ) h
  obtain ⟨F', h', e'⟩ := cs_lift (H := H) (φ := φ) h'
  let G := Matrix.toLin' ((Rat.castHom ℚ_[j]).mapMatrix (g.toMatrix B B))
  have dt : G.det = (g.det : ℚ) := by rw [LinearMap.det_toLin', ← RingHom.map_det, LinearMap.det_toMatrix]; rfl
  have cm x : G (φ x) = φ (g x) := funext fun i => ((Rat.castHom ℚ_[j]).map_mulVec _ (B.repr x) i).symm.trans (by rw [LinearMap.toMatrix_mulVec_repr]; rfl)
  obtain rfl : F' = fun x => F (G x) := funext fun y => by
    obtain ⟨x, a, b⟩ := (DenseRange.piMap fun _ : ι => Padic.denseRange_ratCast j).exists_mem_open
      ((o.inter (o.preimage G.continuous_of_finiteDimensional)).preimage (continuous_sub_right y)) ⟨y, by simp⟩
    obtain ⟨x, rfl⟩ := B.equivFun.surjective x
    rw [← cs_eq h' (x := φ x) a, e', ← e, ← cm]; exact cs_eq h (by rw [← map_sub]; exact b)
  rw [h.jacobian o (eq ▸ isCompact_closedBall _ _) G (by simpa [dt]) h', dt, modulus_eq_zpow_padicValRat d, Padic.valuation_ratCast]

theorem exists_mul {g : Module.End ℚ V} (B : Module.Basis ι ℚ V) (d : g.det ≠ 0) (k) : g ∣ k :=
  have := Module.Finite.of_basis B; ((LinearMap.isUnit_iff_isUnit_det g).2 d.isUnit).dvd

namespace HasHaarIntegral
theorem cs (h : HasHaarIntegral j B f w) {g : Module.End ℚ V} (d : g.det ≠ 0) (k : HasCosetSum (O j B) (fun x => f (g x)) s) : s = md j C g.det * w := by
  obtain ⟨a, a0, h⟩ := h
  obtain ⟨b, rfl⟩ := exists_mul B a0 g
  rw [map_mul] at d
  rw [jac (right_ne_zero_of_mul d) h k, map_mul, map_mul]; ring

theorem unique (h : HasHaarIntegral j B f w) : HasHaarIntegral j B f s → s = w := fun ⟨_, d, k⟩ => mul_left_cancel₀ ((map_ne_zero _).2 d) (h.cs d k)
theorem eq (h : HasHaarIntegral j B f w) : int j B f = w := h.unique (Classical.epsilon_spec ⟨w, h⟩)

theorem comp (h : HasHaarIntegral j B f w) {g : Module.End ℚ V} (d : g.det ≠ 0) : HasHaarIntegral j B (fun x => f (g x)) (md j C g.det * w) := by
  obtain ⟨a, a0, h⟩ := h
  obtain ⟨b, rfl⟩ := exists_mul B d a
  rw [map_mul] at a0
  rw [map_mul, map_mul, mul_assoc, mul_left_comm] at h
  exact ⟨b, right_ne_zero_of_mul a0, h⟩

theorem mul (h : HasHaarIntegral j B f w) (c : C) : HasHaarIntegral j B (fun x => c * f x) (c * w) := h.imp fun _ h => ⟨h.1, mul_left_comm c _ w ▸ h.2.map (.mulLeft c)⟩

theorem shift (h : HasHaarIntegral j B f w) (y : V) : HasHaarIntegral j B (fun x => f (x + y)) w := h.imp fun g h => ⟨h.1, by
  obtain ⟨b, e⟩ := exists_mul B h.1 1
  simpa only [map_add, show g (b y) = y from congr($e y).symm] using h.2.shift (b y)⟩
end HasHaarIntegral

theorem det_smul (B : Module.Basis ι ℚ V) (r : ℚ) : (r • 1 : Module.End ℚ V).det = r ^ Fintype.card ι := by simp [Module.finrank_eq_card_basis B]

theorem hasHaarIntegral_of_hasCosetSum (r0 : r ≠ 0) (h : HasCosetSum (O j B) (fun x => f (r • x)) s) : HasHaarIntegral j B f (s / md j C r ^ Fintype.card ι) :=
  ⟨r • 1, by rw [det_smul B, map_pow, mul_div_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).2 r0))]; exact ⟨pow_ne_zero _ r0, h⟩⟩

theorem exists_digit (h : (j : ℚ) ^ m * r ∈ IntegralAtPrimeSubring j) : ∃ c : Fin (j ^ m), ∀ d : Fin (j ^ m), r - (d : ℕ) / (j : ℚ) ^ m ∈ IntegralAtPrimeSubring j ↔ d = c := by
  obtain ⟨z, e⟩ : ∃ z : ℤ_[j], (z : ℚ_[j]) = ((j : ℚ) ^ m * r : ℚ) := ⟨⟨_, h⟩, rfl⟩
  refine ⟨⟨(PadicInt.toZModPow m z).val, ZMod.val_lt _⟩, fun d => ?_⟩
  trans z - (d : ℕ) ∈ RingHom.ker (PadicInt.toZModPow m)
  · rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← Padic.norm_p_pow, PadicInt.norm_def, ← div_le_one (norm_pos_iff.2 (NeZero.ne _)), ← norm_div]
    simp [IntegralAtPrimeSubring, e, sub_div, NeZero.ne j]
  rw [RingHom.sub_mem_ker_iff, map_natCast, ← (ZMod.val_injective _).eq_iff, ZMod.val_cast_of_lt d.2, Fin.ext_iff, eq_comm]

theorem cs_digits (per : ∀ a ∈ O j B, Periodic f a) (bdd : ∀ x, f x ≠ 0 → (j : ℚ) ^ m • x ∈ O j B) :
    HasCosetSum (O j B) f (∑ c : ι → Fin (j ^ m), f (∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • B d)) := by
  let y (c : ι → Fin (j ^ m)) := ∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • B d
  have := HasCosetSum.sum (H := O j B) .univ (f := fun c x => if x - y c ∈ O j B then f x else 0) (m := fun c => f (y c)) fun c =>
    .one (y c) fun x => ⟨fun k => by simpa [k] using per _ k (y c), (if_neg ·)⟩
  convert this using 2 with x
  by_cases z : f x = 0; · simp [z]
  choose c e using fun i => exists_digit (j := j) (m := m) (r := B.repr x i) (by simpa using mem_O.1 (bdd x z) i)
  simp only [mem_O, y, map_sub, Finsupp.sub_apply, B.repr_sum_self, e, ← funext_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

namespace IsSchwartzOfLevel
theorem mono (h : IsSchwartzOfLevel j B r f) (ne : r' ≠ 0) (m : r' * r⁻¹ ∈ IntegralAtPrimeSubring j) : IsSchwartzOfLevel j B r' f :=
  ⟨ne, fun a k => by simpa only [smul_smul, mul_comm r, inv_mul_cancel_right₀ h.1] using h.per _ (smul_O m k),
    fun x k => by simpa only [smul_smul, inv_mul_cancel_right₀ h.1] using smul_O m (h.bdd x k)⟩

theorem ev (h : IsSchwartzOfLevel j B r f) : ∀ᶠ t in small j, IsSchwartzOfLevel j B t f := ((small_ne j).and (small_mem j r⁻¹)).mono fun _ k => h.mono k.1 k.2

theorem hasHaarIntegral_riemannSum (h : IsSchwartzOfLevel j B ((j : ℚ) ^ m) f) : HasHaarIntegral j B f (rs j B m f) := by
  have := hasHaarIntegral_of_hasCosetSum h.1 (cs_digits (j := j) (B := B) (m := 2 * m) (f := fun x => f ((j : ℚ) ^ m • x)) (fun a k x => by simp only [smul_add, h.per a k _])
    fun x k => by rw [two_mul, pow_add, mul_smul]; exact h.bdd _ k)
  have e (c : ℚ) : (j : ℚ) ^ m * (c / j ^ (2 * m)) = c / j ^ m := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ h.1]
  simp only [Finset.smul_sum, smul_smul, e, map_pow, md_self_eq] at this
  exact this

theorem has (h : IsSchwartzOfLevel j B r f) : HasHaarIntegral j B f (int j B f) := ((small_pow j).eventually h.ev).exists.elim fun _ h => h.hasHaarIntegral_riemannSum.eq ▸ h.hasHaarIntegral_riemannSum

theorem comp (h : IsSchwartzOfLevel j B r f) (g : V ≃ₗ[ℚ] V) : ∃ t, IsSchwartzOfLevel j B t fun x => f (g x) := by
  obtain ⟨t, t0, a, b⟩ := ((small_pow j).eventually ((small_ne j).and ((small_map j B B g.toLinearMap).and (small_map j B B g.symm.toLinearMap)))).exists
  exact ⟨_, mul_ne_zero h.1 t0, fun y k x => by simpa [mul_smul] using h.per _ (a y k) (g x), fun x k => by simpa [smul_smul, mul_comm] using b _ (h.bdd _ k)⟩

theorem cs (h : IsSchwartzOfLevel j B r f) (r0 : r' ≠ 0) {H : AddSubgroup V} (mem : ∀ x, x ∈ H ↔ r'⁻¹ • x ∈ O j B) (per : ∀ a ∈ H, Periodic f a) :
    HasCosetSum H f (md j C r' ^ Fintype.card ι * int j B f) := by
  obtain ⟨m, z⟩ := ((small_pow j).eventually (small_mem j (r * r')⁻¹)).exists
  have k := cs_digits (j := j) (B := B) (m := m) (f := fun x => f (r' • x)) (fun a k x => by simp only [smul_add, per (r' • a) (by simpa [mem, r0]) _])
    fun x k => by simpa only [smul_smul, inv_mul_cancel_right₀ (mul_ne_zero h.1 r0)] using smul_O z (h.bdd _ k)
  rw [h.has.cs (g := r' • 1) (by rw [det_smul B]; exact pow_ne_zero _ r0) k, det_smul B, map_pow] at k
  rw [show H = (O j B).comap (r'⁻¹ • .id V) from AddSubgroup.ext mem]
  simpa [r0] using k.comap (r'⁻¹ • .id V) fun y => ⟨r' • y, by simp [r0]⟩
end IsSchwartzOfLevel

variable (j B C) in
theorem eventually_int_eq_riemannSum (r) : ∀ᶠ m in atTop, ∀ f : V → C, IsSchwartzOfLevel j B r f → int j B f = rs j B m f :=
  ((small_pow j).eventually (small_mem j r⁻¹)).mono fun _ k _ h => (h.mono (NeZero.ne _) k).hasHaarIntegral_riemannSum.eq

theorem IsSchwartzOfLevel.rs (h : IsSchwartzOfLevel j B r f) : ∀ᶠ m in atTop, int j B f = rs j B m f := (eventually_int_eq_riemannSum j C B r).mono fun _ k => k f h
theorem riemannSum_const_mul₂ (c : C) : rs j B m (fun x => c * f x) = c * rs j B m f := by simp only [rs, ← Finset.mul_sum, mul_div_assoc]
theorem riemannSum_sum₂ {I : Type} (t : Finset I) (f : I → V → C) : rs j B m (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, rs j B m (f i) := by rw [rs, Finset.sum_comm, Finset.sum_div]; rfl
theorem int_zero : int j B (fun _ => (0 : C)) = 0 := HasHaarIntegral.eq ⟨1, by simp, by simpa using .zero⟩

theorem sum_chars (e : AddChar ℚ C) {q : ℕ} {t : ι → ℚ} (h : ∀ i, e (q * t i) = 1) :
    ∑ c : ι → Fin q, e (∑ i, (c i : ℕ) * t i) = if ∀ i, e (t i) = 1 then (q : C) ^ Fintype.card ι else 0 := by
  have a (r : ι → ℚ) : e (∑ i, r i) = ∏ i, e (r i) := map_sum e.toAddMonoidHom r .univ
  have b i : ∑ c : Fin q, e ((c : ℕ) * t i) = if e (t i) = 1 then (q : C) else 0 := by
    simp only [← nsmul_eq_mul, e.map_nsmul_eq_pow] at h ⊢
    split_ifs with k; · simp [k]
    rw [← Finset.sum_range, geom_sum_eq k, h, sub_self, zero_div]
  simpa only [Fintype.prod_sum, Fintype.prod_ite_zero, a, Finset.prod_const, Finset.card_univ] using Finset.prod_congr (s₁ := .univ) rfl fun i _ => b i

end ArtinAllFields.EF.Op.FourierTransform₂
