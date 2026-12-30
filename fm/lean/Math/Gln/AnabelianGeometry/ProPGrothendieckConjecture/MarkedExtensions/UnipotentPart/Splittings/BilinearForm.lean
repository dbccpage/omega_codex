import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module
def nfM (A : Type) [CommRing A] (g : ℕ) : (Fin g ⊕ Fin g → A) →ₗ[A] (Fin g ⊕ Fin g → A) →ₗ[A] A := LinearMap.mk₂ A mu
  (fun _ _ _ => by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun _ _ _ => by simp only [mu, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun _ _ _ => by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun _ _ _ => by simp only [mu, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => by ring)
def integralDualBasis₂ {g : ℕ} : Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ := Sum.elim (fun i => Pi.single (.inr i) 1) fun i => Pi.single (.inl i) (-1)
def orthogonalKoszulVector {A : Type} [CommRing A] {g : ℕ} (x : Fin g ⊕ Fin g → A) (i k : Fin g ⊕ Fin g) : Fin g ⊕ Fin g → A := fun a => integralDualBasis₂ k a • x i - integralDualBasis₂ i a • x k
theorem nf_v {A : Type} [CommRing A] {g : ℕ} (e x : Fin g ⊕ Fin g → A) (i k) : mu e (orthogonalKoszulVector x i k) = e k * x i - e i * x k := by
  have d : ∀ j, nfM A g e (fun a => (integralDualBasis₂ j a : A)) = e j := by
    rintro (j | j) <;> simp [nfM, mu, integralDualBasis₂, Pi.single_apply]
  have : orthogonalKoszulVector x i k = x i • (fun a => (integralDualBasis₂ k a : A)) - x k • fun a => (integralDualBasis₂ i a : A) := funext fun a => by simp [orthogonalKoszulVector, mul_comm]
  rw [this]
  refine (map_sub (nfM A g e) _ _).trans ?_
  simp only [map_smul, d, smul_eq_mul, mul_comm]
variable {R F K : Type} [CommRing R] [CommRing F] [Field K] [CharZero K] {g : ℕ} {V : Submodule K (Fin g ⊕ Fin g → K)} {a : R →+* F} {ε : R →+* K} {L : R →+ Dual K V} {q : V → R →+ K}
  {x : Fin g ⊕ Fin g → R} (ko : LowOrderTerms) (hV : 4 ≤ finrank K V) (ha : Function.Injective a) (h1 : ∀ u v y, L (u * v) y = ε u * L v y + ε v * L u y)
  (h2 : ∀ u v y, ε u = 0 → ε v = 0 → q y (u * v) = L u y * L v y) (x0 : ∀ i, ε (x i) = 0) (x1 : ∀ i y, L (x i) y = y.1 i)
include ko hV ha h1 h2 x0 x1
theorem nf_w {c : Fin g ⊕ Fin g → F} {w : _ → _ → R} (h : ∀ i k, a (w i k) = c i * a (x k) - c k * a (x i)) :
    (∀ i k, ε (w i k) = 0) ∧ ∃ γ : _ → K, ∀ y i k, L (w i k) y = γ i * y.1 k - γ k * y.1 i := by
  have s : ∀ i k, w i k = -w k i := fun i k => ha (by rw [map_neg, h, h, neg_sub])
  have t : ∀ i k l, w i k * x l + w k l * x i + w l i * x k = 0 := fun i k l => ha (by simp only [map_add, map_mul, h, map_zero]; ring)
  obtain ⟨k1, k2⟩ := ko K _ V (fun i k => ε (w i k)) (.pi fun i => .pi fun k => L (w i k)) inferInstance hV inferInstance
  have z : ∀ i k, ε (w i k) = 0 := fun i k => congrFun₂ (k1 (fun i k => by rw [s i k, map_neg]) fun y i k l => by
    simpa [h1, x0, x1] using congrArg (L · y) (t i k l)) i k
  refine ⟨z, k2 (fun y i k => by rw [LinearMap.pi_apply, LinearMap.pi_apply, s i k]; simp) fun y i k l => ?_⟩
  simpa [h2, z, x0, x1] using congrArg (q y) (t i k l)
omit ko hV h1 h2 x0 x1 [Field K] [CharZero K] in
theorem nf_u {c : Fin g ⊕ Fin g → F} {w : _ → _ → R} {u} (h : ∀ i k, a (w i k) = c i * a (x k) - c k * a (x i)) (e : mu (a ∘ x) c = a u) : u = ∑ j, w (.inr j) (.inl j) :=
  ha (by rw [← e, map_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [h]; simp [mul_comm])
theorem nf_one {c : Fin g ⊕ Fin g → F} {w : _ → _ → R} {u} (h : ∀ i k, a (w i k) = c i * a (x k) - c k * a (x i)) (e : mu (a ∘ x) c = a u) : ε u = 0 := by
  simp [nf_u ha h e, (nf_w ko hV ha h1 h2 x0 x1 h).1]
theorem nf_two {n : ℕ} {c e : Fin n → Fin g ⊕ Fin g → F} {f : R} (h : ∀ s, mu (a ∘ x) (c s) = 0 ∧ ∀ i k, c s i * a (x k) - c s k * a (x i) ∈ a.range ∧ e s i * a (x k) - e s k * a (x i) ∈ a.range)
    (H : ∀ v, mu (a ∘ x) v = 0 → ∃ t : F, ∑ s, mu (e s) v • c s = a f • v + t • (a ∘ x)) : ε f = 0 := by
  by_contra f0
  choose w hw using fun s i k => ((h s).2 i k).1
  choose w' hw' using fun s i k => ((h s).2 i k).2
  choose z γ hγ using fun s => nf_w ko hV ha h1 h2 x0 x1 (hw s)
  have z' := fun s => (nf_w ko hV ha h1 h2 x0 x1 (hw' s)).1
  have o : ∀ s (y : V), nfM K g y.1 (γ s) = 0 := fun s y => by
    have := congrArg (L · y) (nf_u ha (hw s) ((h s).1.trans (map_zero a).symm))
    simp only [map_zero, map_sum, LinearMap.sum_apply, hγ, LinearMap.zero_apply] at this
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this.symm
  have v0 : ∀ i k b, ε (f * orthogonalKoszulVector x i k b) = 0 := fun i k b => by simp [orthogonalKoszulVector, x0]
  have v1 : ∀ i k b y, L (f * orthogonalKoszulVector x i k b) y = ε f * orthogonalKoszulVector y.1 i k b := fun i k b y => by
    rw [h1]
    simp only [orthogonalKoszulVector, map_sub, map_zsmul, x0, smul_zero, sub_zero, zero_mul, add_zero, LinearMap.sub_apply, LinearMap.smul_apply, x1]
  have r : ∀ i k b d, ∑ s, w' s k i * w s b d = f * orthogonalKoszulVector x i k b * x d - f * orthogonalKoszulVector x i k d * x b := fun i k b d => ha (by
    obtain ⟨t, e⟩ := H (orthogonalKoszulVector (a ∘ x) i k) (by rw [nf_v]; ring)
    have e1 := congrFun e b
    have e2 := congrFun e d
    simp only [Finset.sum_apply, nf_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at e1 e2
    have m : ∀ b, a (orthogonalKoszulVector x i k b) = orthogonalKoszulVector (a ∘ x) i k b := fun b => by simp [orthogonalKoszulVector]
    simp only [map_sum, map_mul, map_sub, hw, hw', m, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [e1, e2]; ring)
  obtain ⟨y, y0⟩ := (finrank_pos_iff_exists_ne_zero (R := K) (M := V)).1 (by omega)
  obtain ⟨d, yd⟩ : ∃ d, y.1 d ≠ 0 := by
    by_contra! n
    exact y0 (Subtype.ext (funext n))
  have := LinearMap.finrank_le_finrank_of_injective (f := (((nfM K g).flip y.1).prod (LinearMap.proj d)) ∘ₗ V.subtype) ((injective_iff_map_eq_zero _).2 fun y' e => Subtype.ext (funext fun k => ?_))
  · simp at this; omega
  have e1 : nfM K g y'.1 y.1 = 0 := congrArg Prod.fst e
  have e2 : y'.1 d = 0 := congrArg Prod.snd e
  let u := ∑ s, L (w' s k d) y • γ s - ε f • orthogonalKoszulVector y.1 d k
  have : y.1 d • u = u d • y.1 := funext fun b => by
    have := congrArg (q y) (r d k b d)
    simp only [map_sum, map_sub, h2 _ _ _ (z' ..) (z ..), h2 _ _ _ (v0 ..) (x0 _), v1, x1, hγ, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    simp only [u, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
    linear_combination this
  have := congrArg (nfM K g y'.1) this
  simp only [u, map_smul, map_sub, map_sum, o, e1, show nfM K g y'.1 (orthogonalKoszulVector y.1 d k) = _ from nf_v _ _ _ _, e2] at this
  simpa [yd, f0] using this
end ProPGrothendieck.MarkedExtensions₂.B
