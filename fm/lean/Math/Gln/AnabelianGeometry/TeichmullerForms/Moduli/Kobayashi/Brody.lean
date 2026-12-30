import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Meromorphic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Filter Topology Metric DiscField

structure IsGermRing {Λ : Type} [Field Λ] (D : Λ →+ Λ) (B : Subring Λ) : Prop where
  leibniz : ∀ a b, D (a * b) = D a * b + a * D b
  map_mem : ∀ {a}, a ∈ B → D a ∈ B
  mem_of_root : ∀ {a m} (b : Fin m → Λ), (∀ k, b k ∈ B) → a ^ m = ∑ k, b k * a ^ k.1 → a ∈ B
  isLocal : ∀ {a}, a ∈ B → a ≠ 0 ∧ a⁻¹ ∈ B ∨ (1 + a)⁻¹ ∈ B

def stalk {z : ℂ} (hz : z ∈ ball 0 1) : Subring DiscField where
  carrier := {a | ∃ c, a.HasValue z c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
  one_mem' := ⟨_, hasValue_one hz⟩
  zero_mem' := ⟨_, hasValue_zero hz⟩

theorem isGermRing_stalk {z : ℂ} (hz : z ∈ ball 0 1) : IsGermRing derivative (stalk hz) where
  leibniz := derivative_mul
  map_mem := fun ⟨_, h⟩ => h.hasDerivAt.imp fun _ => And.left
  mem_of_root _ hb h := (exists_hasValue_of_root hz (fun k => (hb k).choose_spec) h).imp fun _ => And.left
  isLocal := fun ⟨c, h⟩ => (ne_or_eq c 0).imp (fun hc => ⟨h.ne_zero hc, _, h.inv hc⟩)
    fun hc => ⟨_, ((hasValue_one hz).add h).inv (by simp [hc])⟩

structure Rescaling {I : Type} (l : Ultrafilter I) where
  centre : I → ℂ
  radius : I → ℝ
  pos : ∀ i, 0 < radius i
  subset : ∀ i, ball (centre i) (radius i) ⊆ ball 0 1

variable {I : Type} {l : Ultrafilter I}

variable (l) in
def constGerm : (I → ℂ) →+* Germ (l : Filter I) DiscField := (Germ.coeRingHom _).comp (const.compLeft I)

namespace Rescaling
variable (Z : Rescaling l)

def near : Filter (I × ℂ) :=
  (𝓝[>] (0 : ℝ)).bind fun r => (l : Filter I).bind fun i => (𝓟 (ball (Z.centre i) (r * Z.radius i))).map (i, ·)

theorem eventually_near {P : I × ℂ → Prop} :
    (∀ᶠ p in Z.near, P p) ↔ ∃ r > 0, ∀ᶠ i in l, ∀ z ∈ ball (Z.centre i) (r * Z.radius i), P (i, z) := by
  simp only [near, eventually_bind, eventually_map, eventually_principal]
  refine ⟨fun h => (eventually_mem_nhdsWithin.and h).exists, fun ⟨r, hr, h⟩ => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  exact h.mono fun i hi z hz => hi z (ball_subset_ball (mul_le_mul_of_nonneg_right hs.2 (Z.pos i).le) hz)

theorem eventually_mem_ball : ∀ᶠ p in Z.near, p.2 ∈ ball (Z.centre p.1) (Z.radius p.1) :=
  Z.eventually_near.2 ⟨1, one_pos, by simp⟩

theorem eventually_fst {P : I → Prop} (h : ∀ᶠ i in l, P i) : ∀ᶠ p in Z.near, P p.1 :=
  Z.eventually_near.2 ⟨1, one_pos, h.mono fun _ hi _ _ => hi⟩

theorem eventually_centre {P : I × ℂ → Prop} (h : ∀ᶠ p in Z.near, P p) : ∀ᶠ i in l, P (i, Z.centre i) :=
  let ⟨_, hr, h⟩ := Z.eventually_near.1 h
  h.mono fun i hi => hi _ (mem_ball_self (mul_pos hr (Z.pos i)))

def IsBounded (a : I → DiscField) : Prop := ∃ C, ∀ᶠ p in Z.near, ∃ c, (a p.1).HasValue p.2 c ∧ ‖c‖ ≤ C

theorem isBounded_const {c : I → ℂ} : Z.IsBounded (const <| c ·) ↔ ∃ C, ∀ᶠ i in l, ‖c i‖ ≤ C := by
  refine exists_congr fun C => ⟨fun h => (Z.eventually_centre h).mono fun i ⟨d, h, hd⟩ => ?_, fun h => ?_⟩
  · rwa [(hasValue_const h.1 _).unique h]
  · filter_upwards [Z.eventually_mem_ball, Z.eventually_fst h] with p hp h
    exact ⟨_, hasValue_const (Z.subset _ hp) _, h⟩

def ring : Subring (Germ (l : Filter I) DiscField) := .map (Germ.coeRingHom _)
  { carrier := {a | Z.IsBounded a}
    mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ =>
      ⟨_, (h.and h').mono fun _ ⟨⟨_, h, e⟩, _, h', e'⟩ => ⟨_, h.mul h', norm_mul_le_of_le e e'⟩⟩
    add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ =>
      ⟨_, (h.and h').mono fun _ ⟨⟨_, h, e⟩, _, h', e'⟩ => ⟨_, h.add h', norm_add_le_of_le e e'⟩⟩
    neg_mem' := fun ⟨C, h⟩ => ⟨C, h.mono fun _ ⟨_, h, e⟩ => ⟨_, h.neg, by simpa⟩⟩
    one_mem' := ⟨_, Z.eventually_mem_ball.mono fun _ h => ⟨_, hasValue_one (Z.subset _ h), le_rfl⟩⟩
    zero_mem' := ⟨_, Z.eventually_mem_ball.mono fun _ h => ⟨_, hasValue_zero (Z.subset _ h), le_rfl⟩⟩ }

theorem coe_mem_ring {a : I → DiscField} : (a : Germ (l : Filter I) DiscField) ∈ Z.ring ↔ Z.IsBounded a := by
  refine ⟨fun ⟨b, ⟨C, h⟩, e⟩ => ⟨C, ?_⟩, fun h => ⟨a, h, rfl⟩⟩
  filter_upwards [h, Z.eventually_fst (Germ.coe_eq.1 e)] with p h e using e ▸ h

theorem constGerm_mem_ring {c : I → ℂ} : constGerm l c ∈ Z.ring ↔ ∃ C, ∀ᶠ i in l, ‖c i‖ ≤ C :=
  Z.coe_mem_ring.trans Z.isBounded_const

def derivation : Germ (l : Filter I) DiscField →+ Germ (l : Filter I) DiscField :=
  .mk' (fun a => constGerm l (Z.radius ·) * a.map derivative) fun a b => Germ.inductionOn₂ a b fun a b =>
    Germ.coe_eq.2 (.of_forall fun i => by simp [mul_add])

theorem derivation_constGerm (c : I → ℂ) : Z.derivation (constGerm l c) = 0 :=
  Germ.coe_eq.2 (.of_forall fun i => by simp [derivative_const])

variable {Z} {a : I → DiscField}

theorem IsBounded.exists_mapsTo (h : Z.IsBounded a) : ∃ C > 0, ∃ r > 0, ∀ᶠ i in l,
    ∀ z ∈ ball (Z.centre i) (r * Z.radius i), (a i).HasValue z ((a i).value z) ∧
      DifferentiableOn ℂ (a i).value (ball z (r * Z.radius i)) ∧
      Set.MapsTo (a i).value (ball z (r * Z.radius i)) (closedBall ((a i).value z) C) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨r, hr, h⟩ := Z.eventually_near.1 h
  refine ⟨max (C + C) 1, by simp, r / 2, by positivity, h.mono fun i hi z hz => ?_⟩
  have H (w) (hw : w ∈ ball z (r / 2 * Z.radius i)) := hi w (ball_subset_ball' (by linarith [mem_ball.1 hz]) hw)
  obtain ⟨c, hc, hC⟩ := H z (mem_ball_self (pos_of_mem_ball hz))
  rw [hc.value_eq]
  refine ⟨hc, fun w hw => ?_, fun w hw => ?_⟩ <;> obtain ⟨d, hd, hD⟩ := H w hw
  · exact hd.differentiableAt.differentiableWithinAt
  · rw [hd.value_eq, mem_closedBall_iff_norm]
    exact le_max_of_le_left (norm_sub_le_of_le hD hC)

theorem IsBounded.inv (h : Z.IsBounded a) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ᶠ i in l, ∃ c, (a i).HasValue (Z.centre i) c ∧ ε ≤ ‖c‖) :
    (a : Germ (l : Filter I) DiscField) ≠ 0 ∧ (a : Germ (l : Filter I) DiscField)⁻¹ ∈ Z.ring := by
  refine ⟨fun e => ?_, (Z.coe_mem_ring (a := a⁻¹)).2 ⟨(ε / 2)⁻¹, ?_⟩⟩
  · obtain ⟨i, ⟨c, hc, hi⟩, e⟩ := (h0.and (Germ.coe_eq.1 e)).exists
    exact hc.ne_zero (norm_pos_iff.1 (hε.trans_le hi)) e
  obtain ⟨C, hC, r, hr, h⟩ := h.exists_mapsTo
  refine Z.eventually_near.2 ⟨min r (ε * r / (2 * C)), by positivity, ?_⟩
  filter_upwards [h, h0] with i h ⟨c, hc, h0⟩ z hz
  have hρ := Z.pos i
  rw [mem_ball, min_mul_of_nonneg _ _ hρ.le, lt_min_iff] at hz
  obtain ⟨-, hd, hm⟩ := h _ (mem_ball_self (by positivity))
  have : dist ((a i).value z) c ≤ ε / 2 := by
    grw [← hc.value_eq, Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz.1, hz.2]
    exact le_of_eq (by field_simp)
  have : ε / 2 ≤ ‖(a i).value z‖ := by
    rw [dist_eq_norm'] at this
    linarith [norm_sub_norm_le c ((a i).value z)]
  exact ⟨_, (h z hz.1).1.inv (norm_pos_iff.1 (by linarith)), by rw [norm_inv]; gcongr⟩

variable (Z) in
theorem isGermRing : IsGermRing Z.derivation Z.ring where
  leibniz a b := Germ.inductionOn₂ a b fun a b =>
    Germ.coe_eq.2 (.of_forall fun i => by simp [derivative_mul]; ring)
  map_mem := by
    rintro _ ⟨a, h : Z.IsBounded a, rfl⟩
    obtain ⟨C, hC, r, hr, h⟩ := h.exists_mapsTo
    refine Z.coe_mem_ring.2 ⟨C / r, Z.eventually_near.2 ⟨r, hr, h.mono fun i h z hz => ?_⟩⟩
    obtain ⟨h, hd, hm⟩ := h z hz
    obtain ⟨d, h, e⟩ := h.hasDerivAt
    have hρ := Z.pos i
    refine ⟨_, (hasValue_const h.1 (Z.radius i)).mul h, ?_⟩
    grw [norm_mul, Complex.norm_of_nonneg hρ.le, ← e.deriv,
      Complex.norm_deriv_le_div_of_mapsTo_ball hd hm (by positivity)]
    exact le_of_eq (by field_simp)
  mem_of_root {a m} b hb h := by
    obtain ⟨a, rfl⟩ : ∃ a', Germ.coeRingHom _ a' = a := Quot.exists_rep a
    choose b' hb e using fun k => Subring.mem_map.1 (hb k)
    choose C hC using fun k => show ∃ _, _ from hb k
    simp only [← e, ← map_pow, ← map_mul, ← map_sum] at h
    refine Z.coe_mem_ring.2 ⟨max 1 (∑ k, C k), ?_⟩
    filter_upwards [eventually_all.2 hC, Z.eventually_mem_ball, Z.eventually_fst (Germ.coe_eq.1 h)] with p hC hp h
    choose d hd hC using hC
    obtain ⟨c, hc, h⟩ := exists_hasValue_of_root (a := a p.1) (Z.subset _ hp) hd (by simpa using h)
    refine ⟨c, hc, le_max_iff.2 ((le_total _ _).imp_right fun h1 => ?_)⟩
    refine le_of_mul_le_mul_right (a := ‖c‖ ^ m) ?_ (by positivity)
    calc _ = ‖∑ k, d k * c ^ (k.1 + 1)‖ := by simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, ← h]; simp [mul_comm]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (hC k) (by simpa using pow_le_pow_right₀ h1 k.2)
  isLocal := by
    rintro a ha
    have h1 := add_mem (one_mem _) ha
    obtain ⟨a, h : Z.IsBounded a, rfl⟩ := ha
    refine (l.eventually_or.1 ?_).imp (h.inv one_half_pos)
      fun e => (((Z.coe_mem_ring (a := 1 + a)).1 h1).inv one_half_pos e).2
    filter_upwards [Z.eventually_centre h.choose_spec] with i ⟨c, hc, _⟩
    refine (le_total (1 / 2) ‖c‖).imp (fun h => ⟨c, hc, h⟩) fun h => ⟨_, (hasValue_one hc.1).add hc, ?_⟩
    linarith [show 1 ≤ ‖1 + c‖ + ‖c‖ by simpa using norm_sub_le (1 + c) c]

end Rescaling

theorem exists_ball_norm_le {V : Type} [NormedAddCommGroup V] {f : ℂ → V} (hf : ContinuousOn f (ball 0 1))
    (h0 : f 0 ≠ 0) {m : ℕ} (hm : m ≠ 0) : ∃ z, ∃ ρ > 0, ∃ L > 0, ball z ρ ⊆ ball 0 1 ∧ ‖f 0‖ ≤ L ^ m ∧
      ‖f z‖ * (ρ / L) ^ m = 4⁻¹ ^ m ∧ ∀ w ∈ ball z ρ, ‖f w‖ ≤ 2 ^ m * ‖f z‖ := by
  obtain ⟨z, hz, h⟩ := (isCompact_closedBall (0 : ℂ) 2⁻¹).exists_isMaxOn (f := fun z => (2⁻¹ - ‖z‖) ^ m * ‖f z‖)
    (by simp) (.mul (by fun_prop) (hf.mono (closedBall_subset_ball (by norm_num))).norm)
  obtain ⟨ρ, e⟩ : ∃ ρ, 2⁻¹ - ‖z‖ = 2 * ρ := ⟨(2⁻¹ - ‖z‖) / 2, by ring⟩
  simp only [isMaxOn_iff, mem_closedBall_zero_iff, e] at h hz
  have h1 : 2⁻¹ ^ m * ‖f 0‖ ≤ (2 * ρ) ^ m * ‖f z‖ := by simpa using h 0
  obtain ⟨hρ, hfz⟩ : ρ ≠ 0 ∧ f z ≠ 0 := by simpa [hm] using (lt_of_lt_of_le (a := 0) (by positivity) h1).ne'
  replace hρ : 0 < ρ := lt_of_le_of_ne' (by linarith) hρ
  obtain ⟨s, hs, es⟩ : ∃ s > 0, s ^ m = ‖f z‖ := ⟨_, by positivity, Real.rpow_inv_natCast_pow (norm_nonneg _) hm⟩
  refine ⟨z, ρ, hρ, 4 * ρ * s, by positivity, ball_subset_ball' (by simp; linarith), ?_, ?_, fun w hw => ?_⟩
  · rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← es, ← mul_pow, ← mul_pow] at h1
    exact h1.trans_eq (by congr 1; ring)
  · rw [← es, ← mul_pow]; congr 1; field_simp
  · have := norm_lt_of_mem_ball hw
    refine le_of_mul_le_mul_left (a := ρ ^ m) (le_trans ?_ ((h w (by linarith)).trans_eq (by ring))) (by positivity)
    gcongr; linarith

variable (l) in
theorem exists_rescaling {J : Type} [Fintype J] {m : ℕ} (hm : m ≠ 0) (f : J → I → DiscField)
    (hf : ∀ j i, ∀ z ∈ ball 0 1, (f j i).HasValue z ((f j i).value z)) (h0 : ∀ i, ∃ j, (f j i).value 0 ≠ 0) :
    ∃ (Z : Rescaling l) (L : I → ℂ), (∀ j i, ‖(f j i).value 0‖ ≤ ‖L i‖ ^ m) ∧
      ∃ u : J → Germ (l : Filter I) DiscField, (∀ j, u j = f j * (constGerm l (Z.radius ·) / constGerm l L) ^ m) ∧
        (∀ j, u j ∈ Z.ring) ∧ ∃ j, u j ≠ 0 ∧ (u j)⁻¹ ∈ Z.ring := by
  choose z ρ hρ L hL hs h1 h2 h3 using fun i => exists_ball_norm_le (f := fun z j => (f j i).value z)
    (continuousOn_pi.2 fun j z hz => (hf j i z hz).differentiableAt.continuousAt.continuousWithinAt)
    (Function.ne_iff.2 (h0 i)) hm
  let Z : Rescaling l := ⟨z, ρ, hρ, hs⟩
  let u (j i) := f j i * (const (ρ i) / const (L i)) ^ m
  have hu (j i w) (hw : w ∈ ball (z i) (ρ i)) :
      ∃ c, (u j i).HasValue w c ∧ ‖c‖ = ‖(f j i).value w‖ * (ρ i / L i) ^ m := by
    simp only [u, ← map_div₀]
    exact ⟨_, (hf j i w (hs i hw)).mul ((hasValue_const (hs i hw) _).pow m), by simp [abs_of_pos, hρ i, hL i]⟩
  have hb (j) : Z.IsBounded (u j) := ⟨2 ^ m * 4⁻¹ ^ m, Z.eventually_mem_ball.mono fun (i, w) hw =>
    (hu j i w hw).imp fun c => And.imp_right fun e => by
      rw [e, ← h2 i, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_trans (norm_le_pi_norm (fun j => (f j i).value w) j) (h3 i w hw))
        (pow_pos (div_pos (hρ i) (hL i)) _).le⟩
  refine ⟨Z, (L ·), fun j i => ?_, (u ·), fun _ => rfl, fun j => Z.coe_mem_ring.2 (hb j),
    (Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ?_)).imp fun j => (hb j).inv (ε := 4⁻¹ ^ m) (by positivity)⟩
  · rw [Complex.norm_of_nonneg (hL i).le]
    exact le_trans (norm_le_pi_norm (fun j => (f j i).value 0) j) (h1 i)
  · have := (h0 i).nonempty
    obtain ⟨j, hj⟩ := (IsGreatest.pi_norm fun j => (f j i).value (z i)).1
    exact ⟨j, (hu j i _ (mem_ball_self (hρ i))).imp fun c => And.imp_right fun e => by rw [e, ← h2 i, ← hj]⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
