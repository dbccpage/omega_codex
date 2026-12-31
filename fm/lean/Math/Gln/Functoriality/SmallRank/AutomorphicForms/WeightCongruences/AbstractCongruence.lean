import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
open AutomorphyLiftingStatement
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {X Y : Type}
theorem mem_Ol {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl
def Bd (f : X → Y → ℂ) (r : ℝ) : Prop := ∀ x y, ‖ι.symm (f x y)‖ ≤ r
def HasOperatorNormLe₂ (c : ℝ) (D : Module.End ℂ (X → Y → ℂ)) : Prop := ∀ f r, Bd ι f r → Bd ι (D f) (c * r)
variable {ι}
theorem Bd.add {f g : X → Y → ℂ} {r} (h : Bd ι f r) (h' : Bd ι g r) : Bd ι (f + g) r := fun x y => by
  simp only [Pi.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h x y) (h' x y))
theorem Bd.smul {f : X → Y → ℂ} {r} (h : Bd ι f r) (c : ℂ) : Bd ι (c • f) (‖ι.symm c‖ * r) := fun x y => by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h x y) (norm_nonneg _)
theorem Bd.mono {f : X → Y → ℂ} {r s} (h : Bd ι f r) (e : 0 ≤ r → r ≤ s) : Bd ι f s := fun x y =>
  (h x y).trans (e ((norm_nonneg _).trans (h x y)))
theorem HasOperatorNormLe₂.mono {c c'} {D : Module.End ℂ (X → Y → ℂ)} (h : HasOperatorNormLe₂ ι c D) (e : c ≤ c') : HasOperatorNormLe₂ ι c' D :=
  fun f r hf x y => (h f r hf x y).trans (mul_le_mul_of_nonneg_right e ((norm_nonneg _).trans (hf x y)))
theorem HasOperatorNormLe₂.add {c} {D D' : Module.End ℂ (X → Y → ℂ)} (h : HasOperatorNormLe₂ ι c D) (h' : HasOperatorNormLe₂ ι c D') : HasOperatorNormLe₂ ι c (D + D') :=
  fun f r hf => (h f r hf).add (h' f r hf)
theorem HasOperatorNormLe₂.mul {c c'} {D D' : Module.End ℂ (X → Y → ℂ)} (h : HasOperatorNormLe₂ ι c D) (h' : HasOperatorNormLe₂ ι c' D') :
    HasOperatorNormLe₂ ι (c * c') (D * D') := fun f r hf => by rw [mul_assoc]; exact h _ _ (h' f r hf)
theorem HasOperatorNormLe₂.scal (c : ℂ) : HasOperatorNormLe₂ ι ‖ι.symm c‖ (algebraMap ℂ (Module.End ℂ (X → Y → ℂ)) c) := fun _ _ hf => hf.smul c
theorem HasOperatorNormLe₂.zero {c} (h : 0 ≤ c) : HasOperatorNormLe₂ ι c (0 : Module.End ℂ (X → Y → ℂ)) := fun f r hf x y => by
  simpa using mul_nonneg h ((norm_nonneg _).trans (hf x y))
theorem HasOperatorNormLe₂.sum {c} (h : 0 ≤ c) {I : Type} (s : Finset I) (D : I → Module.End ℂ (X → Y → ℂ))
    (hD : ∀ i ∈ s, HasOperatorNormLe₂ ι c (D i)) : HasOperatorNormLe₂ ι c (∑ i ∈ s, D i) :=
  Finset.sum_induction _ _ (fun _ _ => HasOperatorNormLe₂.add) (HasOperatorNormLe₂.zero h) hD

theorem int_eig {T : Module.End ℂ (X → Y → ℂ)} (hT : HasOperatorNormLe₂ ι 1 T) {f : X → Y → ℂ} {r} (hf : Bd ι f r) (f0 : f ≠ 0)
    {t : ℂ} (e : T f = t • f) : ι.symm t ∈ Ol l := by
  have h : ∀ n : ℕ, Bd ι (t ^ n • f) r := fun n => by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      have := hT _ _ ih
      rwa [map_smul, e, smul_smul, ← pow_succ, one_mul] at this
  obtain ⟨x, hx⟩ := Function.ne_iff.1 f0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hx
  have p : 0 < ‖ι.symm (f x y)‖ := norm_pos_iff.2 (by simpa using hy)
  rw [mem_Ol]
  by_contra! hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ‖ι.symm (f x y)‖) hc
  have := h n x y
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ p] at hn
  linarith

theorem ex_D {I : Type} (T : I → Module.End ℂ (X → Y → ℂ)) (hT : ∀ i, HasOperatorNormLe₂ ι 1 (T i)) (Q : MvPolynomial I (Ol l)) :
    ∃ D : Module.End ℂ (X → Y → ℂ), HasOperatorNormLe₂ ι 1 D ∧ ∀ (f : X → Y → ℂ) (t : I → Ol l),
      (∀ i, T i f = ι (t i) • f) → D f = ι (MvPolynomial.eval t Q : Ol l) • f := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap ℂ _ (ι a), (HasOperatorNormLe₂.scal _).mono ?_, fun f t _ => by simp⟩
    rw [ι.symm_apply_apply]; exact mem_Ol.1 a.2
  | add p q hp hq =>
    obtain ⟨D, h1, h2⟩ := hp
    obtain ⟨D', h1', h2'⟩ := hq
    exact ⟨D + D', h1.add h1', fun f t h => by simp [h2 f t h, h2' f t h, add_smul]⟩
  | mul_X p i hp =>
    obtain ⟨D, h1, h2⟩ := hp
    refine ⟨D * T i, by simpa using h1.mul (hT i), fun f t h => ?_⟩
    simp [h i, h2 f t h, smul_smul, mul_comm]

theorem cong {I J : Type} [Fintype J] (T : I → Module.End ℂ (X → Y → ℂ)) (hT : ∀ i, HasOperatorNormLe₂ ι 1 (T i))
    {f : X → Y → ℂ} {α : I → Ol l} (hf : ∀ i, T i f = ι (α i) • f) {x y} (m : ℕ)
    (v : J → X → Y → ℂ) (b : J → I → Ol l) (hv : ∀ j i, T i (v j) = ι (b j i) • v j) (f0 : f x y ≠ 0)
    (h : Bd ι (f - ∑ j, v j) (‖(l : Ql l) ^ m‖ * ‖ι.symm (f x y)‖)) (Q : MvPolynomial I (Ol l))
    (hQ : ∀ j, MvPolynomial.eval (b j) Q = 0) : (l : Ol l) ^ m ∣ MvPolynomial.eval α Q := by
  obtain ⟨D, h1, h2⟩ := ex_D T hT Q
  have := h1 _ _ h x y
  rw [map_sub, map_sum, h2 f α hf, Finset.sum_eq_zero fun j _ => by rw [h2 _ _ (hv j), hQ]; simp] at this
  simp only [sub_zero, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, one_mul, RingEquiv.symm_apply_apply] at this
  have p : 0 < ‖ι.symm (f x y)‖ := norm_pos_iff.2 (by simpa using f0)
  have h3 := le_of_mul_le_mul_right this p
  have l0 : (l : Ql l) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  refine ⟨⟨(MvPolynomial.eval α Q : Ol l) / (l : Ql l) ^ m, mem_Ol.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h3 (norm_nonneg _)
  · push_cast; field_simp
end UnitarySimilitudeShimura.Cl
