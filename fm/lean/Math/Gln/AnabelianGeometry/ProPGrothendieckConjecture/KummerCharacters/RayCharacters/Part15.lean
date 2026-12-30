import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius

open private smul_mem_ideal_pow smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one from AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part06
noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] {Q : Ideal B}
theorem tw_two [IsDedekindDomain B] [hQ : Q.IsMaximal] (hQ0 : Q ≠ ⊥) (g h : G) (hg : g ∈ Q.inertia G)
    (q : ℕ) (hq : 0 < q) (hh : ∀ x, h • x - x ^ q ∈ Q) : ∀ x ∈ Q, (h * g * h⁻¹ * (g ^ q)⁻¹) • x - x ∈ Q ^ 2 := by
  have h0 : ∀ x, g • x - x ∈ Q := hg
  have hk : ∀ x ∈ Q, g • x ∈ Q := fun x hx => by simpa using add_mem (h0 x) hx
  have hk' : ∀ x ∈ Q, h • x ∈ Q := fun x hx => by simpa using add_mem (hh x) (Q.pow_mem_of_mem hx q hq)
  have mm : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q ^ 2 := fun a ha b hb => by rw [sq]; exact Ideal.mul_mem_mul ha hb
  obtain ⟨π, hπ, hπ'⟩ := Q.exists_mem_pow_notMem_pow_succ hQ0 hQ.ne_top 1
  have ex : ∀ x ∈ Q, ∃ d, ∃ e ∈ Q ^ 2, π * d + e = x := fun x hx =>
    Ideal.exists_mul_add_mem_pow_succ hQ0 π x hπ hπ' (by simpa using hx)
  rw [pow_one] at hπ
  obtain ⟨c, r, hr, hcr⟩ := ex _ (hk π hπ)
  have A : ∀ x ∈ Q, g • x - c * x ∈ Q ^ 2 := by
    intro x hx
    obtain ⟨d, e, he, rfl⟩ := ex x hx
    have : g • (π * d + e) - c * (π * d + e) = (g • π) * (g • d - d) + d * r + g • e - c * e := by
      rw [smul_add, smul_mul', ← hcr]; ring
    rw [this]
    exact sub_mem (add_mem (add_mem (mm _ (hk π hπ) _ (h0 d)) (Ideal.mul_mem_left _ _ hr)) (smul_mem_ideal_pow g hk _ _ he))
      (Ideal.mul_mem_left _ _ he)
  have C : ∀ k : ℕ, ∀ y ∈ Q, g ^ k • y - c ^ k * y ∈ Q ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      have : g ^ (k + 1) • y - c ^ (k + 1) * y = (g ^ k • (g • y) - c ^ k * (g • y)) + c ^ k * (g • y - c * y) := by
        rw [pow_succ, mul_smul]; ring
      rw [this]
      exact add_mem (ih _ (hk y hy)) (Ideal.mul_mem_left _ _ (A y hy))
  intro z hz
  have hy : (g ^ q)⁻¹ • z ∈ Q := by
    have : (g ^ q)⁻¹ • z - z ∈ Q := inv_mem (pow_mem hg q) z
    simpa using add_mem this hz
  have h2 := C q _ hy
  rw [smul_inv_smul] at h2
  rw [mul_smul]
  generalize (g ^ q)⁻¹ • z = y at hy h2
  have hx : h⁻¹ • y ∈ Q := by
    refine hQ.isPrime.mem_of_pow_mem q ?_
    simpa using sub_mem hy (hh (h⁻¹ • y))
  have h1 := smul_mem_ideal_pow h hk' _ _ (A _ hx)
  rw [smul_sub, smul_mul', smul_inv_smul, ← mul_smul, ← mul_smul] at h1
  convert sub_mem (add_mem h1 (mm _ (hh c) _ hy)) h2 using 1
  ring
theorem tw_wild (w : G) (hw : w ∈ Q.inertia G) (h1 : ∀ x ∈ Q, w • x - x ∈ Q ^ 2) (n : ℕ) : ∀ x ∈ Q, w ^ n • x - x ∈ Q ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    have : w • x - x ∈ Q := hw x
    simpa [pow_succ, mul_smul] using add_mem (ih (w • x) (by simpa using add_mem this hx)) (h1 x hx)
theorem tw_pow {h : G} {q : ℕ} (hh : ∀ x, h • x - x ^ q ∈ Q) (k : ℕ) (x : B) : h ^ k • x - x ^ q ^ k ∈ Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Ideal.Quotient.eq] at ih ⊢
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hh _), map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]
theorem tw_stab [hQ : Q.IsMaximal] {h : G} {q : ℕ} (hq : 0 < q) (hh : ∀ x, h • x - x ^ q ∈ Q) : h • Q = Q := by
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have := hh (h⁻¹ • y)
  rw [smul_inv_smul] at this
  exact ⟨fun H => by simpa using add_mem this (Q.pow_mem_of_mem H q hq), fun H => hQ.isPrime.mem_of_pow_mem q (by simpa using sub_mem H this)⟩
theorem tw_conj {g h : G} (hg : g ∈ Q.inertia G) (hh : h • Q = Q) : h * g * h⁻¹ ∈ Q.inertia G := by
  rw [← hh, gal_inertia]; exact ⟨g, hg, rfl⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {q : Ideal (𝓞 Ω)}
theorem tw_fin (L : IntermediateField K Ω) [FiniteDimensional K L] [Normal K L] (hq : q.IsMaximal) (hpq : (p : 𝓞 Ω) ∉ q) {g h : Ω ≃ₐ[K] Ω}
    (hg : g ∈ q.inertia (Ω ≃ₐ[K] Ω)) {N : ℕ} (hN : 0 < N) (hh : ∀ x, h • x - x ^ N ∈ q) :
    ∃ n : ℕ, ¬ p ∣ n ∧ (h * g * h⁻¹ * (g ^ N)⁻¹) ^ n ∈ L.fixingSubgroup := by
  have : NumberField L := NumberField.of_module_finite K L
  let r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have key : ∀ (g : Ω ≃ₐ[K] Ω) (a : 𝓞 L), algebraMap (𝓞 L) (𝓞 Ω) (r g • a) = g • algebraMap (𝓞 L) (𝓞 Ω) a := by
    intro g a
    apply RingOfIntegers.ext
    exact AlgEquiv.restrictNormal_commutes g L (a : L)
  set Q := q.comap (algebraMap (𝓞 L) (𝓞 Ω)) with hQd
  have hQ : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  have hI : ∀ t ∈ q.inertia (Ω ≃ₐ[K] Ω), r t ∈ Q.inertia (L ≃ₐ[K] L) := fun t ht a => by
    change algebraMap (𝓞 L) (𝓞 Ω) (_ - a) ∈ q
    rw [map_sub, key]
    exact ht _
  have h2 := tw_two hQ0 (r g) (r h) (hI g hg) N hN (fun a => by
    change algebraMap (𝓞 L) (𝓞 Ω) (_ - _) ∈ q
    rw [map_sub, key, map_pow]
    exact hh _)
  have hw := hI _ (mul_mem (tw_conj hg (tw_stab hN hh)) (inv_mem (pow_mem hg N)))
  rw [← map_pow, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h2
  generalize h * g * h⁻¹ * (g ^ N)⁻¹ = w at h2 hw
  obtain ⟨a, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (r w)).ne' p hp.out.ne_one
  refine ⟨n, hn, ?_⟩
  have h3 := smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one _ (pow_mem hw n) (tw_wild _ hw h2 n) (p ^ a) (fun H => hpq (by
      have := hQ.isPrime.mem_of_pow_mem (r := (p : 𝓞 L)) a (by rwa [Nat.cast_pow] at H)
      simpa [hQd] using this))
    (by rw [← pow_mul, mul_comm, ← e, pow_orderOf_eq_one])
  rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (congrArg (algebraMap (𝓞 L) L) (h3 u)) (congrArg (algebraMap (𝓞 L) L) (h3 v))
theorem cyclotomic_frobenius_eq_absNorm₂ (hq : q.IsMaximal) (hpq : (p : 𝓞 Ω) ∉ q) {h : Ω ≃ₐ[K] Ω} (hh : IsFrobeniusElementAt h q) :
    (cy p K Ω h : ℤ_[p]) = (Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) : ℕ) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have a := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω h) z hz.pow_eq_one
  have b := frobenius_rootOfUnity_eq_pow_absNorm hq hh this.ne (fun H => hpq (hq.isPrime.mem_of_pow_mem n (by simpa using H))) hz.pow_eq_one
  apply ZMod.val_injective
  refine hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ hz.pow_eq_one]
  exact a.symm.trans b
end
theorem rayCharacter_TW : WeightMapOnInertiaAwayFromP := by
  intro p hp Ω _ _ _ _ U q f m hq hpq hf hm H g hg
  have := isProfiniteGroup_galoisGroup ℚ Ω
  obtain ⟨h₀, hh₀⟩ := exists_frobenius_of_isMaximal (K := ℚ) q hq
  have hc := cyclotomic_frobenius_eq_absNorm₂ hq hpq hh₀
  have hl : 2 ≤ Ideal.absNorm (q.comap (algebraMap (𝓞 ℚ) (𝓞 Ω))) := by
    have hv : (q.comap (algebraMap (𝓞 ℚ) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
    have a := Ideal.absNorm_eq_zero_iff.not.2 (Ring.ne_bot_of_isMaximal_of_not_isField hv (RingOfIntegers.not_isField ℚ))
    have b := Ideal.absNorm_eq_one_iff.not.2 hv.ne_top
    omega
  have hi : U.toSubgroup.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
    exact Subgroup.index_ne_zero_of_finite
  obtain ⟨k, hk, -, hU⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi h₀
  have hh := tw_pow hh₀ k
  generalize Ideal.absNorm (q.comap (algebraMap (𝓞 ℚ) (𝓞 Ω))) = l at hc hl hh
  have hN : 1 < l ^ k := Nat.one_lt_pow hk.ne' hl
  have hcN : (cy p ℚ Ω (h₀ ^ k) : ℤ_[p]) = (l ^ k : ℕ) := by rw [map_pow, Units.val_pow_eq_pow_val, hc]; simp
  generalize l ^ k = N at hN hcN hh
  let h : U := ⟨h₀ ^ k, hU⟩
  have hs : h.1 • q = q := tw_stab (by omega) hh
  have f1 : f 1 = 0 := by simpa using (H 1 1 (one_mem _)).1 (one_mem _)
  have fp : ∀ t : U, t.1 ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → ∀ n : ℕ, f (t ^ n) = n * f t := by
    intro t ht n
    induction n with
    | zero => simp [f1]
    | succ n ih => rw [pow_succ', (H t _ ht).1 (pow_mem ht n), ih]; push_cast; ring
  let w : U := h * g * h⁻¹ * (g ^ N)⁻¹
  have hw : w.1 ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) := mul_mem (tw_conj hg hs) (inv_mem (pow_mem hg N))
  have fw : f w = 0 := by
    by_contra hne
    have o : IsOpen (Subtype.val '' {t : U | ‖f t‖ < ‖f w‖}) :=
      U.isOpen.isOpenMap_subtype_val _ (isOpen_lt hf.norm continuous_const)
    obtain ⟨L, _, _, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Ω _).1 (o.mem_nhds ⟨1, by simpa [f1] using hne, rfl⟩)
    obtain ⟨n, hn, hn'⟩ := tw_fin L hq hpq hg (by omega : 0 < N) hh
    obtain ⟨t, ht, e⟩ := hL hn'
    obtain rfl : t = w ^ n := Subtype.ext e
    have : ‖(n : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn)
    rw [Set.mem_ofPred_eq, fp w hw, norm_mul, this, one_mul] at ht
    exact lt_irrefl _ ht
  have e := (H w (g ^ N) hw).1 (pow_mem hg N)
  rw [fw, fp g hg, zero_add, inv_mul_cancel_right, (H g h hg).2 hs, hcN] at e
  refine (mul_eq_mul_right_iff.1 e).resolve_left fun e' => ?_
  have e2 : N ^ m = N := by rw [PadicInt.coe_natCast] at e'; exact_mod_cast e'
  have := Nat.pow_lt_pow_right hN (by omega : 1 < m)
  rw [pow_one] at this
  omega
end ProPGrothendieck.KummerCharacters₂.E
