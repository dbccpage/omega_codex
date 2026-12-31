import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakTransferDataEquality
open ArtinGalois.Pair

theorem eq_of_esymm {n : ℕ} {a b : Multiset ℂ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  have e : ((a.map fun r => X - C r).prod : ℂ[X]) = (b.map fun r => X - C r).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots e

theorem sum_eval (a : Multiset ℂ) (p : ℂ[X]) :
    (a.map p.eval).sum = ∑ i ∈ p.support, p.coeff i * ps a i := by
  induction a using Multiset.induction_on with
  | empty => simp [ps]
  | cons z a ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, eval_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib]
    simp [ps, mul_add]

theorem eq_of_ps {a b : Multiset ℂ} (ha : (0 : ℂ) ∉ a) (hb : (0 : ℂ) ∉ b)
    (h : ∀ m, 0 < m → ps a m = ps b m) : a = b := by
  ext x
  by_cases hx : x ∈ a + b
  · have hx0 : x ≠ 0 := fun e => (Multiset.mem_add.1 hx).elim (e ▸ ha) (e ▸ hb)
    let p : ℂ[X] := X * ∏ y ∈ (a + b).toFinset.erase x, (X - C y)
    have hp0 : p.eval x ≠ 0 := by
      simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
      exact mul_ne_zero hx0 (Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm)
    have hpy : ∀ y ∈ a + b, y ≠ x → p.eval y = 0 := fun y hy hne => by
      simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 hy⟩) (sub_self y))
    have key : ∀ c : Multiset ℂ, c ≤ a + b → (c.map p.eval).sum = c.count x * p.eval x := fun c hc => by
      rw [Finset.sum_multiset_map_count, Finset.sum_eq_single x]
      · simp [nsmul_eq_mul]
      · intro y hy hne
        rw [hpy y (Multiset.mem_of_le hc (Multiset.mem_toFinset.1 hy)) hne, smul_zero]
      · intro hn
        rw [Multiset.count_eq_zero.2 fun hm => hn (Multiset.mem_toFinset.2 hm), zero_smul]
    have e : (a.map p.eval).sum = (b.map p.eval).sum := by
      rw [sum_eval, sum_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [p]
      · rw [h i hi]
    rw [key a (Multiset.le_add_right _ _), key b (Multiset.le_add_left _ _)] at e
    exact_mod_cast mul_right_cancel₀ hp0 e
  · rw [Multiset.count_eq_zero.2 fun hm => hx (Multiset.mem_add.2 (.inl hm)),
      Multiset.count_eq_zero.2 fun hm => hx (Multiset.mem_add.2 (.inr hm))]

theorem ps_nthRoots {f : ℕ} (hf : 0 < f) (z : ℂ) (m : ℕ) :
    ps (nthRoots f z) m = if f ∣ m then (f : ℂ) * z ^ (m / f) else 0 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / f)
  rw [hζ.nthRoots_eq hα, ps, Multiset.map_map]
  change ∑ i ∈ Finset.range f, (ζ ^ i * α) ^ m = _
  simp only [mul_pow, ← pow_mul, ← Finset.sum_mul]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left k hf, pow_mul α, hα]
    have : ∀ i, ζ ^ (i * (f * k)) = 1 := fun i => by
      rw [mul_left_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp [this]
  · have h1 : ζ ^ m ≠ 1 := fun e => hd ((hζ.pow_eq_one_iff_dvd m).1 e)
    have : ∑ i ∈ Finset.range f, ζ ^ (i * m) = 0 := by
      rw [Finset.sum_congr rfl fun i _ => (by rw [mul_comm, pow_mul] : ζ ^ (i * m) = (ζ ^ m) ^ i), geom_sum_eq h1,
        ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
    rw [this, zero_mul]

theorem card_nthRoots {f : ℕ} (hf : 0 < f) (z : ℂ) : (nthRoots f z).card = f := by
  have := ps_nthRoots hf z 0
  simp [ps] at this
  exact this

theorem ps_bind {f : ℕ} (hf : 0 < f) (b : Multiset ℂ) (m : ℕ) :
    ps (b.bind (nthRoots f)) m = if f ∣ m then (f : ℂ) * ps b (m / f) else 0 := by
  induction b using Multiset.induction_on with
  | empty => simp [ps]
  | cons z b ih =>
    have e : ∀ s t : Multiset ℂ, ps (s + t) m = ps s m + ps t m := fun s t => by simp [ps]
    rw [Multiset.cons_bind, e, ih, ps_nthRoots hf]
    split_ifs <;> simp [ps, mul_add]

theorem card_bind {f : ℕ} (hf : 0 < f) (b : Multiset ℂ) : (b.bind (nthRoots f)).card = f * b.card := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons z b ih => rw [Multiset.cons_bind, Multiset.card_add, ih, card_nthRoots hf, Multiset.card_cons]; ring

theorem zero_bind {f : ℕ} (hf : 0 < f) {b : Multiset ℂ} (hb : (0 : ℂ) ∉ b) : (0 : ℂ) ∉ b.bind (nthRoots f) := by
  intro h
  obtain ⟨z, hz, h0⟩ := Multiset.mem_bind.1 h
  rw [mem_nthRoots hf, zero_pow hf.ne'] at h0
  exact hb (h0 ▸ hz)

variable {F : Type} [Field F] [NumberField F]

theorem exists_unif (v : RamanujanSelberg.Pl F) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h : Valued.v ((algebraMap F (v.adicCompletion F)) π) = WithZero.exp (-1 : ℤ) := by
    rw [← hπ]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π
  exact ⟨Units.mk0 _ (fun e => WithZero.exp_ne_zero (by rw [← h, e, map_zero])), h⟩

theorem q_pos (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem sat_unique {n : ℕ} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (hφ : φ ≠ 0) {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ
  refine eq_of_esymm ha.1 hb.1 fun i hi => ?_
  have hq : ((√(RamanujanSelberg.q v) : ℂ)) ^ (i * (n - i)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne')
  exact mul_left_cancel₀ hq (mul_right_cancel₀ (by simpa using hg) ((ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)))

theorem mul_scalarMatrix_comm₃ {n : ℕ} {A : Type} [CommRing A] (t : Aˣ) (k : GL (Fin n) A) : k * RamanujanSelberg.blockScalarDiagonal n t = RamanujanSelberg.blockScalarDiagonal n t * k := by
  apply Units.ext
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, mul_comm]

theorem hecke_top {n : ℕ} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (hk : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g)
    (t : (v.adicCompletion F)ˣ) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal n t) φ g = φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n t)) := by
  let T : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal n t
  have ho : MulAction.orbit (RamanujanSelberg.KO v n) (T : _ ⧸ RamanujanSelberg.KO v n) = {(T : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext x
    refine ⟨?_, fun hx => hx ▸ MulAction.mem_orbit_self _⟩
    rintro ⟨k, rfl⟩
    refine Set.mem_singleton_iff.2 (QuotientGroup.eq.2 ?_)
    show ((k : GL (Fin n) (v.adicCompletion F)) * RamanujanSelberg.blockScalarDiagonal n t)⁻¹ * RamanujanSelberg.blockScalarDiagonal n t ∈ RamanujanSelberg.KO v n
    rw [mul_inv_rev, mul_assoc, mul_scalarMatrix_comm₃, inv_mul_cancel_left]
    exact inv_mem k.2
  show (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) (T : _ ⧸ RamanujanSelberg.KO v n), φ (g * RamanujanSelberg.finitePlaceEmbedding v h.out)) = _
  rw [ho, finsum_mem_singleton]
  obtain ⟨k, hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) T
  rw [hk', map_mul, ← mul_assoc, hk k.1 k.2]

theorem sat_zero {n : ℕ} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (hφ : φ ≠ 0) {a : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) : (0 : ℂ) ∉ a := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ
  intro h0
  have h := ha.2.2 ϖ hϖ n le_rfl (g * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ))⁻¹)
  rw [hecke_top ha.2.1, inv_mul_cancel_right] at h
  have he : a.esymm n = 0 := by
    rw [← ha.1, Multiset.esymm, Multiset.powersetCard_self]
    simpa using Multiset.prod_eq_zero h0
  rw [he, mul_zero, zero_mul] at h
  exact hg (by simpa using h)

theorem sat_eq (f : RamanujanSelberg.Form F) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) : sat f.φ v = a := by
  have hx : ∃ a, RamanujanSelberg.Sat v f.φ a := ⟨a, h⟩
  rw [sat, dif_pos hx]
  exact sat_unique f.cusp.ne hx.choose_spec h

theorem sat_spec {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} (hx : ∃ a, RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v φ (sat φ v) := by
  rw [sat, dif_pos hx]
  exact hx.choose_spec

end ArtinGaloisProofs.WeakTransferDataEquality
