import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FirstOrderTraces.Character
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceCharacterZeroPairing
open ArtinAllFields.EisensteinLadder PowerSeries

variable {n : ℕ} {Ω Γ : Type} [Field Ω] [Monoid Γ]

theorem trace_mul_comm' {R : Type} [CommRing R] {t : R} (a b : Cone n t) :
    (a * b).m.trace = (b * a).m.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Cone.mul_m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : coneStructureConst t j i j = coneStructureConst t i j i := by simp only [coneStructureConst, Same]; congr 1; exact propext (by tauto)
  rw [this]; ring

theorem coeff_one_trace_mul (a b : Cone n (X : Ω⟦X⟧)) (a₀ b₀ : Cone n (0 : Ω))
    (ha : Cone.map constantCoeff constantCoeff_X a = a₀) (hb : Cone.map constantCoeff constantCoeff_X b = b₀) :
    coeff 1 (a * b).m.trace = a₀.cross b₀ +
      ∑ i, ∑ k, (if Same i k then coeff 1 (a.m i k) * b₀.m k i + a₀.m i k * coeff 1 (b.m k i) else 0) := by
  subst ha hb
  simp only [Matrix.trace, Matrix.diag_apply, Cone.mul_m, map_sum, Cone.cross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Same i k
  · have : coneStructureConst (X : Ω⟦X⟧) i k i = 1 := by simp [coneStructureConst, h]
    simp [this, h, coeff_one_mul]; ring
  · have : coneStructureConst (X : Ω⟦X⟧) i k i = X := if_pos ⟨Iff.rfl, h⟩
    simp [this, h]

omit [Monoid Γ] in
theorem onRel_sub (c : Γ → Levi n → Ω) (b b' : Γ → Γ → Ω) (t : Ω) (g h) :
    onRel c (fun u v => b u v - t * b' u v) g h = onRel c b g h - t * onRel c b' g h := by
  simp only [onRel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_lift (x : ConeRepresentation n Γ Ω) (r : Γ →* Cone n (X : Ω⟦X⟧))
    (hr : ∀ g, Cone.map constantCoeff constantCoeff_X (r g) = x g) (g h : Option (Levi n) → Γ) :
    pairing (levi x) (fun g => coeff 1 (r g).m.trace) g h = e0 x g h := by
  have h1 : ∀ u v : Γ, coeff 1 (r (u * v)).m.trace = (x u).cross (x v) +
      ∑ a : Levi n, (coeff 1 ((r u).m a.1.1 a.1.2) * (x v).m a.1.2 a.1.1 +
        (x u).m a.1.1 a.1.2 * coeff 1 ((r v).m a.1.2 a.1.1)) := fun u v => by
    rw [map_mul, coeff_one_trace_mul _ _ _ _ (hr u) (hr v)]
    congr 1
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have hs : ∀ a : Levi n, Same a.1.2 a.1.1 := fun a => Iff.symm a.2
  simp only [pairing, e0, onRel, h1, mul_add, Finset.sum_add_distrib, add_eq_left]
  have k1 : ∑ i, ∑ j, rel (levi x) g i * rel (levi x) h j *
      (∑ a : Levi n, coeff 1 ((r (g i)).m a.1.1 a.1.2) * (x (h j)).m a.1.2 a.1.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    calc _ = rel (levi x) g i * coeff 1 ((r (g i)).m a.1.1 a.1.2) *
          ∑ j, rel (levi x) h j * levi x (h j) ⟨(a.1.2, a.1.1), hs a⟩ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [levi]; ring
      _ = 0 := by rw [sum_rel_mul, mul_zero]
  have k2 : ∑ i, ∑ j, rel (levi x) g i * rel (levi x) h j *
      (∑ a : Levi n, (x (g i)).m a.1.1 a.1.2 * coeff 1 ((r (h j)).m a.1.2 a.1.1)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    calc _ = rel (levi x) h j * coeff 1 ((r (h j)).m a.1.2 a.1.1) *
          ∑ i, rel (levi x) g i * levi x (g i) a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [levi]; ring
      _ = 0 := by rw [sum_rel_mul, mul_zero]
  rw [k1, k2, add_zero]

theorem exists_e0_ne (hn : 0 < n) (x : ConeRepresentation n Γ Ω) (hx : ∃ f, frameDet (full x) f ≠ 0) :
    ∃ g h, e0 x g h ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨f, hf⟩ := exists_levi_frame hx
  let B : MonoidAlgebra Ω Γ →ₗ[Ω] MonoidAlgebra Ω Γ →ₗ[Ω] Ω :=
    LinearMap.mk₂ Ω (fun z w => (lin x z).cross (lin x w))
      (fun a b c => by
        simp only [Cone.cross, map_add, Cone.add_m, Matrix.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
      (fun t a b => by
        simp only [Cone.cross, map_smul, Cone.smul_m, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
      (fun a b c => by
        simp only [Cone.cross, map_add, Cone.add_m, Matrix.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
      (fun t a b => by
        simp only [Cone.cross, map_smul, Cone.smul_m, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
  let i₀ : Fin (n+1) := ⟨0, by omega⟩
  have hi₀ : i₀ ≠ Fin.last n := fun h => by simp [i₀, Fin.ext_iff] at h; omega
  obtain ⟨z, hz⟩ := lin_surjective hx ⟨Matrix.single i₀ (Fin.last n) 1⟩
  obtain ⟨w, hw⟩ := lin_surjective hx ⟨Matrix.single (Fin.last n) i₀ 1⟩
  have h0 := bilin_kernel (levi x) (MonoidAlgebra.of Ω Γ) span_of (leviLin x)
    (fun g => by funext a; simp [leviLin, levi]) f hf B
    (fun g g' => by rw [← hne g g']; simp [B, e0]) z w
    (funext fun a => by
      show (lin x z).m a.1.1 a.1.2 = 0
      simp only [hz, Matrix.single_apply]; rw [if_neg]
      rintro ⟨e1, e2⟩; exact hi₀ (e1.trans (a.2.mpr e2.symm)))
    (funext fun a => by
      show (lin x w).m a.1.1 a.1.2 = 0
      simp only [hw, Matrix.single_apply]; rw [if_neg]
      rintro ⟨e1, e2⟩; exact hi₀ (e2.trans (a.2.mp e1.symm)))
  simp only [B, LinearMap.mk₂_apply, hz, hw, Cone.cross] at h0
  rw [Finset.sum_eq_single i₀] at h0
  · rw [Finset.sum_eq_single (Fin.last n)] at h0
    · simp [Same, hi₀] at h0
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

variable [CharZero Ω]

theorem law_core (hn : 0 < n) (x : ConeRepresentation n Γ Ω) (hu : ∀ g, IsUnit (x g))
    (hx : ∃ f, frameDet (full x) f ≠ 0) (T : Γ → Ω⟦X⟧) (hT : IsTrace T) (r : Γ →* Cone n (X : Ω⟦X⟧))
    (hr : ∀ g, Cone.map constantCoeff constantCoeff_X (r g) = x g)
    (hΦ : ∀ g h g' h' : Option (Levi n) → Γ,
      pairing (levi x) (fun g => coeff 1 (T g)) g h * e0 x g' h' =
        pairing (levi x) (fun g => coeff 1 (T g)) g' h' * e0 x g h) :
    ∃ (lam : Ω) (ω : Γ → Ω), (∀ g h, ω (g * h) = ω g + ω h) ∧
      (lam = 1 → ∀ g h, pairing (levi x) (fun g => coeff 1 (T g)) g h =
        pairing (levi x) (fun g => coeff 1 (r g).m.trace) g h) ∧
      ∀ {D : Type} [Monoid D] (j : D →* Γ) (δ δ' : Fin (n+1) → D →* Ω⟦X⟧),
        (∀ i g, constantCoeff (δ i g) = constantCoeff (δ' i g)) →
        Function.Injective (fun i g => constantCoeff (δ i g)) →
        (∀ g, constantCoeff (δ (Fin.last n) g) = (x (j g)).m (Fin.last n) (Fin.last n)) →
        (∀ g, X ^ 2 ∣ T (j g) - ∑ i, δ i g) → (∀ g, (r (j g)).m.trace = ∑ i, δ' i g) →
        ∀ g, coeff 1 (δ (Fin.last n) g) - lam * coeff 1 (δ' (Fin.last n) g) =
          constantCoeff (δ (Fin.last n) g) * ω (j g) := by
  obtain ⟨g₀, h₀, hne⟩ := exists_e0_ne hn x hx
  set e := fun g => coeff 1 (T g)
  set e₁ := fun g => coeff 1 (r g).m.trace with he₁
  set lam := pairing (levi x) e g₀ h₀ / e0 x g₀ h₀ with hlam
  have hp : ∀ g h, pairing (levi x) e g h = lam * e0 x g h := fun g h => by
    rw [hlam, div_mul_eq_mul_div, eq_div_iff hne]
    exact hΦ g h g₀ h₀
  have htr : IsTrace (fun g => e g - lam * e₁ g) := fun g h => by
    simp only [e, e₁, hT g h, map_mul r, trace_mul_comm' (r g) (r h)]
  have hpair : ∀ g h, pairing (levi x) (fun g => e g - lam * e₁ g) g h = 0 := fun g h => by
    have h1 : pairing (levi x) (fun g => e g - lam * e₁ g) g h =
        pairing (levi x) e g h - lam * pairing (levi x) e₁ g h := onRel_sub _ _ _ _ _ _
    rw [h1, hp, he₁, pairing_lift x r hr, sub_self]
  obtain ⟨ω, hω, hω'⟩ := exists_character x hu hx htr hpair
  refine ⟨lam, ω, hω, fun hl g h => ?_, ?_⟩
  · rw [hp, hl, one_mul, he₁, pairing_lift x r hr]
  intro D _ j δ δ' h0 hinj hN hT2 hr2 g
  have hsum : ∀ u, (x (j u)).m.trace = ∑ i, constantCoeff (δ i u) := fun u => by
    simp only [h0, ← map_sum, ← hr2, ← hr (j u)]
    simp [Matrix.trace, Cone.map_m]
  refine hω' j (fun i => constantCoeff.toMonoidHom.comp (δ i))
    (fun i u => coeff 1 (δ i u) - lam * coeff 1 (δ' i u)) ?_ ?_ hsum (fun u => (hN u).symm) ?_ g
  · intro a b hab
    exact hinj (funext fun u => DFunLike.congr_fun hab u)
  · intro i u v
    simp [coeff_one_mul, h0]
    ring
  · intro u
    have := X_pow_dvd_iff.mp (hT2 u) 1 one_lt_two
    rw [map_sub, sub_eq_zero, map_sum] at this
    simp [e, e₁, this, hr2, Finset.sum_sub_distrib, Finset.mul_sum]

end ArtinAllFieldsProofs.TraceCharacterZeroPairing
