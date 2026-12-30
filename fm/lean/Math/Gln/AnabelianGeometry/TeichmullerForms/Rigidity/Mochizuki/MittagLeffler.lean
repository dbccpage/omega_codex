import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.GaussNorm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
namespace CousinData
open IntermediateField Metric

theorem mem_sup_of_mem_adjoin {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {X Y : Set A}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∃ a b c : R, x * y = a • 1 + b • x + c • y) {z : A} (hz : z ∈ Algebra.adjoin R (X ∪ Y)) :
    z ∈ (Algebra.adjoin R X).toSubmodule ⊔ (Algebra.adjoin R Y).toSubmodule := by
  let M (X Y : Set A) := (Algebra.adjoin R X).toSubmodule ⊔ (Algebra.adjoin R Y).toSubmodule
  have step {X Y y} (hy : y ∈ Y) (h : ∀ x ∈ X, ∃ a b c : R, x * y = a • 1 + b • x + c • y) :
      ∀ m ∈ M X Y, y * m ∈ M X Y := by
    intro m hm
    obtain ⟨u, hu : u ∈ Algebra.adjoin R X, v, hv : v ∈ Algebra.adjoin R Y, rfl⟩ := Submodule.mem_sup.1 hm
    obtain ⟨c, hc⟩ : ∃ c, (u - algebraMap R A c) * y ∈ Algebra.adjoin R X := by
      clear hm
      induction hu using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, b, c, e⟩ := h x hx
        refine ⟨c, ?_⟩
        rw [sub_mul, e, ← Algebra.smul_def, add_sub_cancel_right]
        exact add_mem (Subalgebra.smul_mem _ (one_mem _) a) (Subalgebra.smul_mem _ (Algebra.subset_adjoin hx) b)
      | algebraMap c => exact ⟨c, by simp⟩
      | add _ _ _ _ h₁ h₂ =>
        obtain ⟨⟨a, ha⟩, b, hb⟩ := h₁, h₂
        exact ⟨a + b, by convert add_mem ha hb using 1; rw [map_add]; ring⟩
      | mul _ _ hx _ h₁ h₂ =>
        obtain ⟨⟨a, ha⟩, b, hb⟩ := h₁, h₂
        exact ⟨a * b, by
          convert add_mem (mul_mem hx hb) (mul_mem (Subalgebra.algebraMap_mem _ b) ha) using 1
          rw [map_mul]; ring⟩
    exact Submodule.mem_sup.2 ⟨_, hc, _, Subalgebra.mul_mem _ (Algebra.subset_adjoin hy)
      (add_mem hv (Subalgebra.algebraMap_mem _ c)), by ring⟩
  suffices ∀ m ∈ M X Y, z * m ∈ M X Y from mul_one z ▸ this 1 (Submodule.mem_sup_left (Subalgebra.one_mem _))
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain hz | hz := hz
    · rw [show M X Y = M Y X from sup_comm ..]
      exact step hz fun y hy => let ⟨a, b, c, e⟩ := h z hz y hy; ⟨a, c, b, by linear_combination e⟩
    · exact step hz (h · · z hz)
  | algebraMap c => exact fun m hm => Algebra.smul_def c m ▸ Submodule.smul_mem _ c hm
  | add x y _ _ hx hy => exact fun m hm => add_mul x y m ▸ add_mem (hx m hm) (hy m hm)
  | mul x y _ _ hx hy => exact fun m hm => mul_assoc x y m ▸ hx _ (hy m hm)

variable {k Ω : Type} [NormedField k] [Field Ω] [Algebra k Ω] (t : Ω) [IsParameter k t]

theorem inv_sub_mul_inv_sub (b c : k) :
    (1 - b * c) • ((t⁻¹ - algebraMap k Ω b)⁻¹ * (t - algebraMap k Ω c)⁻¹) =
      1 + b • (t⁻¹ - algebraMap k Ω b)⁻¹ + c • (t - algebraMap k Ω c)⁻¹ := by
  have := IsParameter.sub_algebraMap_ne_zero t c
  have := IsParameter.sub_algebraMap_ne_zero t⁻¹ b
  have e := inv_mul_cancel₀ (IsParameter.ne_zero k t)
  generalize t⁻¹ = s at *
  simp only [Algebra.smul_def, map_sub, map_mul, map_one]
  field_simp
  linear_combination -e

theorem inv_sub_eq {b : k} (hb : b ≠ 0) :
    (t⁻¹ - algebraMap k Ω b)⁻¹ = b⁻¹ • -(1 + b⁻¹ • (t - algebraMap k Ω b⁻¹)⁻¹) := by
  have := inv_sub_mul_inv_sub t b b⁻¹
  rw [mul_inv_cancel₀ hb, sub_self, zero_smul] at this
  exact (eq_inv_smul_iff₀ hb).2 (by linear_combination -this)

theorem inv_inv_sub_mem_regular {b : k} {S : Set k} (h : ∀ c ∈ S, b * c ≠ 1) :
    (t⁻¹ - algebraMap k Ω b)⁻¹ ∈ regular k t S := by
  obtain rfl | hb := eq_or_ne b 0
  · simpa using self_mem_regular
  rw [inv_sub_eq t hb]
  exact Subalgebra.smul_mem _ (neg_mem (add_mem (one_mem _)
    (Subalgebra.smul_mem _ (inv_sub_mem_regular fun hc => h _ hc (mul_inv_cancel₀ hb)) _))) _

theorem inv_sub_notMem {v : Place k Ω} {b : k} (hb : b ≠ 0) (h : (t⁻¹ - algebraMap k Ω b)⁻¹ ∉ v.ring) :
    (t - algebraMap k Ω b⁻¹)⁻¹ ∉ v.ring := fun hv => h <| by
  rw [inv_sub_eq t hb, Algebra.smul_def, Algebra.smul_def]
  exact mul_mem (v.algebraMap_mem _) (neg_mem (add_mem (one_mem _) (mul_mem (v.algebraMap_mem _) hv)))

theorem norm_mul_lt_one {b c : k} (hb : b ∈ ball 0 1) (hc : c ∈ closedBall 0 1) : ‖b * c‖ < 1 := by
  grw [norm_mul, mem_closedBall_zero_iff.1 hc, mul_one]
  exact mem_ball_zero_iff.1 hb

theorem inv_sub_mem_outside {c : k} (hc : c ∈ closedBall 0 1) : (t - algebraMap k Ω c)⁻¹ ∈ outside k t := by
  simpa using inv_inv_sub_mem_regular t⁻¹ (b := c) fun b hb e => by simpa [mul_comm b, e] using norm_mul_lt_one hb hc

variable [IsAlgClosed k]

theorem inside_or_outside (v : Place k Ω) : (∀ x ∈ inside k t, x ∈ v.ring) ∨ ∀ x ∈ outside k t, x ∈ v.ring := by
  by_cases h : t⁻¹ ∈ v.ring
  · obtain ⟨b, hb⟩ := exists_inv_sub_notMem h
    refine (le_or_gt 1 ‖b‖).imp (fun h x hx => ?_) fun h x hx => hx b (by simpa) v hb
    exact hx b⁻¹ (by simpa using inv_le_one_of_one_le₀ h) v (inv_sub_notMem t (norm_pos_iff.1 (by linarith)) hb)
  · exact .inl fun x hx => hx 0 (by simp) v (by simpa)

variable [IsUltrametricDist k]

variable (k) in
def unitBall : Subring Ω where
  carrier := {x | gaussNorm k t x ≤ 1}
  zero_mem' := ((gaussNorm_eq_zero k t).2 rfl).trans_le zero_le_one
  one_mem' := by simpa using (gaussNorm_algebraMap k t 1).le
  add_mem' hx hy := (gaussNorm_add_le k t _ _).trans (max_le hx hy)
  mul_mem' hx hy := (gaussNorm_mul_le k t _ _).trans ((mul_le_of_le_one_right (gaussNorm_nonneg k t _) hy).trans hx)
  neg_mem' hx := (gaussNorm_neg k t _).trans_le hx

variable {t} in
theorem norm_mul_le_of_mem {r : Ω} (hr : r ∈ unitBall k t) (x : Ω) : gaussNorm k t (r * x) ≤ gaussNorm k t x :=
  (gaussNorm_mul_le k t r x).trans (mul_le_of_le_one_left (gaussNorm_nonneg k t x) hr)

theorem inv_sub_mem_unitBall (c : k) : (t - algebraMap k Ω c)⁻¹ ∈ unitBall k t :=
  GaussPoint.le_of_forall fun v hv => by
    rw [map_inv₀, hv.map_sub]
    exact inv_le_one_of_one_le₀ (le_max_left ..)

theorem exists_mittagLeffler {a : Ω} (ha : a ∈ k⟮t⟯) :
    ∃ u ∈ inside k t, a - u ∈ outside k t ∧ gaussNorm k t u ≤ gaussNorm k t a := by
  let O := (NormedField.valuation (K := k)).integer
  let X := (fun b => (t⁻¹ - algebraMap k Ω b)⁻¹) '' ball 0 1
  let Y := (fun c => (t - algebraMap k Ω c)⁻¹) '' closedBall 0 1
  let R := Algebra.adjoin O (X ∪ Y)
  have const {c : k} (hc : ‖c‖ ≤ 1) : algebraMap k Ω c ∈ R := R.algebraMap_mem ⟨c, hc⟩
  have hX {b : k} (hb : ‖b‖ < 1) : (t⁻¹ - algebraMap k Ω b)⁻¹ ∈ R := Algebra.subset_adjoin (.inl ⟨b, by simpa, rfl⟩)
  have hY {c : k} (hc : ‖c‖ ≤ 1) : (t - algebraMap k Ω c)⁻¹ ∈ R := Algebra.subset_adjoin (.inr ⟨c, by simpa, rfl⟩)
  have bounded {r} (hr : r ∈ R) : r ∈ unitBall k t := by
    refine Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 hr)
    rintro _ (⟨c, rfl⟩ | ⟨b, -, rfl⟩ | ⟨c, -, rfl⟩)
    · exact (gaussNorm_algebraMap k t c).trans_le c.2
    · exact (congrFun (gaussNorm_inv_parameter k t) _).ge.trans (inv_sub_mem_unitBall t⁻¹ b)
    · exact inv_sub_mem_unitBall t c
  let Q (x : Ω) := ∃ c : k, ∃ r ∈ R, r⁻¹ ∈ R ∧ x = algebraMap k Ω c * r
  have mul {x y} : Q x → Q y → Q (x * y) := fun ⟨c, r, h₁, h₂, e⟩ ⟨c', r', h₃, h₄, e'⟩ =>
    ⟨c * c', r * r', mul_mem h₁ h₃, by simpa using mul_mem h₄ h₂, by rw [e, e', map_mul]; ring⟩
  have inv {x} : Q x → Q x⁻¹ := fun ⟨c, r, h₁, h₂, e⟩ => ⟨c⁻¹, r⁻¹, h₂, by simpa, by simp [e, mul_comm]⟩
  have scalar (c) : Q (algebraMap k Ω c) := ⟨c, 1, one_mem _, by simp, by simp⟩
  have unit {x} (h : x ∈ R) (h' : x⁻¹ ∈ R) : Q x := ⟨1, x, h, h', by simp⟩
  have ht : t ∈ R := by simpa using hX (b := 0) (by simp)
  have ht' : t⁻¹ ∈ R := by simpa using hY (c := 0) (by simp)
  have poly {x} (hx : x ∈ Algebra.adjoin k {t}) : Q x := linearFactors_induction hx scalar fun c y => mul <| by
    obtain h | h := le_or_gt ‖c‖ 1
    · exact unit (sub_mem ht (const h)) (hY h)
    have hb : ‖c⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ h
    have : algebraMap k Ω c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 (by linarith))
    have := IsParameter.ne_zero k t
    convert mul (mul (scalar (-c)) (unit ht ht')) (unit (sub_mem ht' (const hb.le)) (hX hb)) using 1
    rw [map_neg, map_inv₀]
    field_simp
    ring
  obtain ⟨c, r, hr, hr', rfl⟩ : Q a := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_adjoin_iff_div.1 ha
    exact div_eq_mul_inv x y ▸ mul (poly hx) (inv (poly hy))
  obtain rfl | h₀ := eq_or_ne r 0
  · exact ⟨0, by simp⟩
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 <| mem_sup_of_mem_adjoin (by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    have one : NormedField.valuation (1 - b * c) = 1 := Valuation.map_one_sub_of_lt _ (norm_mul_lt_one hb hc)
    let a : O := ⟨(1 - b * c)⁻¹, (Valuation.mem_integer_iff ..).2 (by rw [map_inv₀, one, inv_one])⟩
    refine ⟨a, a * ⟨b, (mem_ball_zero_iff.1 hb).le⟩, a * ⟨c, mem_closedBall_zero_iff.1 hc⟩, ?_⟩
    simp only [mul_smul, ← smul_add]
    exact (eq_inv_smul_iff₀ fun h => by simp [h] at one).2 (inv_sub_mul_inv_sub t b c)) hr
  refine ⟨c • u, (inside k t).smul_mem (Algebra.adjoin_le (S := (inside k t).restrictScalars O) ?_ hu) c, ?_, ?_⟩
  · exact Set.image_subset_iff.2 fun b hb => inv_inv_sub_mem_regular t fun c hc e => by
      simpa [e] using norm_mul_lt_one hb hc
  · rw [← Algebra.smul_def, ← smul_sub, ← e, add_sub_cancel_left]
    exact (outside k t).smul_mem (Algebra.adjoin_le (S := (outside k t).restrictScalars O)
      (Set.image_subset_iff.2 fun _ => inv_sub_mem_outside t) hv) c
  · convert norm_mul_le_of_mem (bounded (mul_mem (Algebra.adjoin_mono Set.subset_union_left hu) hr')) _ using 2
    rw [Algebra.smul_def]
    field_simp

end CousinData

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
