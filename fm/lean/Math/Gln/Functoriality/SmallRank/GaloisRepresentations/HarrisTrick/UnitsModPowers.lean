import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.CommutingAutomorphisms
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero WeilDeligneTheory.F WeilDeligneTheory.A
noncomputable section
namespace PolarisedDeformation.hg
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

lemma le_of_lt_one {z : ℤᵐ⁰} (h : z < 1) : z ≤ exp (-1 : ℤ) := by
  by_cases z0 : z = 0
  · simp [z0]
  · rw [← exp_log z0, exp_le_exp]
    have : log z < 0 := by
      rw [← log_one]
      exact (log_lt_log z0 one_ne_zero).2 h
    omega

lemma binom {p : ℕ} (hp : p.Prime) {y : FinitePlaceCompletion v} (hy : Valued.v y ≤ 1) :
    ∃ r : FinitePlaceCompletion v, Valued.v r ≤ 1 ∧ (y + 1) ^ p = y ^ p + 1 + p * y * r := by
  let R := (Valued.v : Valuation (FinitePlaceCompletion v) ℤᵐ⁰).integer
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (R := R) hp ⟨y, hy⟩ 1
  refine ⟨r, r.2, ?_⟩
  have := congrArg (Subtype.val) hr
  simpa using this

lemma pow_step {p : ℕ} (hp : p.Prime) (vp : Valued.v (p : FinitePlaceCompletion v) < 1) {k : ℤ} (hk : 1 ≤ k)
    {a : (FinitePlaceCompletion v)ˣ} (ha : a ∈ PrincipalUnits₅ v (-k)) : a ^ p ∈ PrincipalUnits₅ v (-(k + 1)) := by
  have hy : Valued.v ((a : FinitePlaceCompletion v) - 1) ≤ 1 := ha.2.trans (by
    rw [← exp_zero, exp_le_exp]; omega)
  obtain ⟨r, hr, e⟩ := binom hp hy
  refine ⟨by simp [ha.1], ?_⟩
  rw [Units.val_pow_eq_pow_val, show ((a : FinitePlaceCompletion v)) ^ p - 1 = ((a : FinitePlaceCompletion v) - 1) ^ p + p * ((a : FinitePlaceCompletion v) - 1) * r by
    have : (a : FinitePlaceCompletion v) = ((a : FinitePlaceCompletion v) - 1) + 1 := by ring
    conv_lhs => rw [this, e]
    ring]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_pow]
    have h2 : Valued.v ((a : FinitePlaceCompletion v) - 1) ^ p ≤ Valued.v ((a : FinitePlaceCompletion v) - 1) ^ 2 :=
      pow_le_pow_right_of_le_one' hy hp.two_le
    refine h2.trans ((pow_le_pow_left' ha.2 2).trans ?_)
    rw [← exp_nsmul, exp_le_exp]; simp; omega
  · rw [map_mul, map_mul]
    calc _ ≤ exp (-1 : ℤ) * exp (-k) * 1 := mul_le_mul' (mul_le_mul' (le_of_lt_one vp) ha.2) hr
      _ = exp (-(k + 1)) := by rw [mul_one, ← exp_add]; congr 1; ring

lemma root {p : ℕ} (hp : p.Prime) (vp : Valued.v (p : FinitePlaceCompletion v) < 1) {c : (FinitePlaceCompletion v)ˣ} (hc : c ∈ CompletionUnits v)
    (h : c ^ p ∈ PrincipalUnits₅ v (-1)) : c ∈ PrincipalUnits₅ v (-1) := by
  have c1 := mem_completionUnits_iff_valued.1 hc
  have hy : Valued.v ((c : FinitePlaceCompletion v) - 1) ≤ 1 := (Valuation.map_sub _ _ _).trans (by simp [c1])
  obtain ⟨r, hr, e⟩ := binom hp hy
  refine ⟨c1, le_of_lt_one ?_⟩
  by_contra hn
  have h1 : Valued.v ((c : FinitePlaceCompletion v) - 1) = 1 := le_antisymm hy (not_lt.1 hn)
  have e2 : ((c : FinitePlaceCompletion v) - 1) ^ p = ((c ^ p : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 - p * ((c : FinitePlaceCompletion v) - 1) * r := by
    have : (c : FinitePlaceCompletion v) = ((c : FinitePlaceCompletion v) - 1) + 1 := by ring
    rw [Units.val_pow_eq_pow_val]
    conv_rhs => rw [this, e]
    ring
  have h2 : Valued.v (((c : FinitePlaceCompletion v) - 1) ^ p) ≤ exp (-1 : ℤ) := by
    rw [e2]
    refine (Valuation.map_sub _ _ _).trans (max_le h.2 ?_)
    rw [map_mul, map_mul, h1, mul_one]
    exact (mul_le_of_le_one_right' hr).trans (le_of_lt_one vp)
  rw [map_pow, h1, one_pow] at h2
  exact absurd h2 (by rw [← exp_zero, exp_le_exp]; omega)

lemma pow_prime_pow_mem_principalUnits₂ {p : ℕ} (hp : p.Prime) (vp : Valued.v (p : FinitePlaceCompletion v) < 1) (n : ℕ) {a : (FinitePlaceCompletion v)ˣ}
    (ha : a ∈ PrincipalUnits₅ v (-1)) : a ^ p ^ n ∈ PrincipalUnits₅ v (-(n + 1 : ℤ)) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ, pow_mul]
    simpa using pow_step hp vp (k := n + 1) (by omega) ih

lemma principalUnits_mono₃ {m n : ℤ} (h : m ≤ n) : PrincipalUnits₅ v m ≤ PrincipalUnits₅ v n := fun _ ha =>
  ⟨ha.1, ha.2.trans (exp_le_exp.2 h)⟩

end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero WeilDeligneTheory.F WeilDeligneTheory.A
noncomputable section
namespace PolarisedDeformation.hg
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

def TT (π : (FinitePlaceCompletion v)ˣ) (p : ℕ) (n : ℤ) : Subgroup (FinitePlaceCompletion v)ˣ :=
  PrincipalUnits₅ v n ⊔ Subgroup.zpowers π ⊔ (powMonoidHom p : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range
variable {π : (FinitePlaceCompletion v)ˣ} {p : ℕ} {n : ℤ}
lemma TT_open : IsOpen (TT π p n : Set (FinitePlaceCompletion v)ˣ) :=
  Subgroup.isOpen_mono (le_sup_left.trans le_sup_left) (isOpen_principalUnits₃ v n)
lemma unitSubgroup_finiteIndex (h : od π = 1) : (TT π p n).FiniteIndex :=
  finiteIndex_of_isOpen_of_uniformizer_mem₂ TT_open h (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers π)))
lemma TT_pow (a : (FinitePlaceCompletion v)ˣ) : a ^ p ∈ TT π p n := Subgroup.mem_sup_right ⟨a, rfl⟩
lemma TT_u (hπ : od π = 1) {t : (FinitePlaceCompletion v)ˣ} (ht : t ∈ TT π p n) (h1 : t ∈ CompletionUnits v) :
    ∃ c ∈ CompletionUnits v, ∃ s ∈ PrincipalUnits₅ v n, t = c ^ p * s := by
  obtain ⟨b, hb, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ht
  obtain ⟨s, hs, _, ⟨i, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hb
  have o : od (s * π ^ i * (powMonoidHom p) a) = 0 := h1
  have s0 : od s = 0 := mem_completionUnits_iff_valued.2 hs.1
  simp only [powMonoidHom_apply, completion_ord_mul, ← zpow_natCast, completion_ord_zpow, hπ, s0] at o
  have hi : i = (p : ℤ) * (-od a) := by linarith
  have e : s * π ^ i * (powMonoidHom p) a = (a * π ^ (-od a)) ^ p * s := by
    rw [hi, mul_comm (p : ℤ), zpow_mul, zpow_natCast, powMonoidHom_apply, mul_pow]
    simp only [mul_comm, mul_left_comm]
  exact ⟨_, split hπ a, s, hs, e⟩
lemma TT_dec (hπ : od π = 1) (hp : p.Prime) (vp : Valued.v (p : FinitePlaceCompletion v) < 1) (hn : n ≤ -1)
    {t : (FinitePlaceCompletion v)ˣ} (ht : t ∈ TT π p n) (h1 : t ∈ PrincipalUnits₅ v (-1)) :
    ∃ c ∈ PrincipalUnits₅ v (-1), ∃ s ∈ PrincipalUnits₅ v n, t = c ^ p * s := by
  obtain ⟨c, hc, s, hs, e⟩ := TT_u hπ ht (mem_completionUnits_iff_valued.2 h1.1)
  refine ⟨c, root hp vp hc ?_, s, hs, e⟩
  have := mul_mem h1 (inv_mem (principalUnits_mono₃ hn hs))
  rwa [e, mul_inv_cancel_right] at this

section
variable (F : FinitePlaceCompletion v ≃+* FinitePlaceCompletion v) (hv : ∀ a, Valued.v (F a) = Valued.v a)
include hv
lemma stab {k : ℤ} {u : (FinitePlaceCompletion v)ˣ} (h : u ∈ PrincipalUnits₅ v k) : un F.toRingHom u ∈ PrincipalUnits₅ v k := by
  refine ⟨(hv _).trans h.1, ?_⟩
  have : ((un F.toRingHom u : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = F ((u : FinitePlaceCompletion v) - 1) := by simp [un]
  rw [this, hv]; exact h.2
variable {d : ℕ} (hd : ∀ a, F^[d] a = a) (hp : p.Prime) (hc : p.Coprime d)
  (vp : Valued.v (p : FinitePlaceCompletion v) < 1)
include hd hp hc vp
lemma key (hπ : od π = 1) (m : ℕ) (h : ∀ u ∈ PrincipalUnits₅ v (-1), un F.toRingHom u * u⁻¹ ∈ TT π p (-(m + 1 : ℤ)))
    {u : (FinitePlaceCompletion v)ˣ} (hu : u ∈ PrincipalUnits₅ v (-1)) : un F.toRingHom u * u⁻¹ ∈ PrincipalUnits₅ v (-(m + 1 : ℤ)) := by
  let U := PrincipalUnits₅ v (-1)
  let N := (PrincipalUnits₅ v (-(m + 1 : ℤ))).subgroupOf U
  let f : U →* U := ((un F.toRingHom).comp U.subtype).codRestrict U fun u => stab F hv u.2
  have hf : ∀ (u : U), ((f u : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = F ((u : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) := fun _ => rfl
  let τ : U ⧸ N →* U ⧸ N := QuotientGroup.map N N f fun u hu =>
    Subgroup.mem_comap.2 (Subgroup.mem_subgroupOf.2 (stab F hv (Subgroup.mem_subgroupOf.1 hu)))
  have it : ∀ (i : ℕ) (u : U), τ^[i] (u : U ⧸ N) = ((f^[i] u : U) : U ⧸ N) := fun i u => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  have it' : ∀ (i : ℕ) (u : U), ((f^[i] u : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = F^[i] ((u : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) := fun i u => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
  have hd' : ∀ a, τ^[d] a = a := fun a => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    rw [it]
    exact congrArg _ (Subtype.ext (Units.ext ((it' d u).trans (hd _))))
  have hN : ∀ a : U ⧸ N, a ^ p ^ m = 1 := fun a => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (pow_prime_pow_mem_principalUnits₂ hp vp m u.2))
  have hT : ∀ a : U ⧸ N, ∃ c, τ a = a * c ^ p := fun a => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨c, hc', s, hs, e⟩ := TT_dec hπ hp vp (n := -(m + 1 : ℤ)) (by omega) (h u u.2)
      (mul_mem (stab F hv u.2) (inv_mem u.2))
    refine ⟨((⟨c, hc'⟩ : U) : U ⧸ N), ?_⟩
    change ((f u : U) : U ⧸ N) = _
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.2 ?_
    have e' : ((f u : U) : (FinitePlaceCompletion v)ˣ) = c ^ p * s * u := mul_inv_eq_iff_eq_mul.1 e
    have : (((f u)⁻¹ * (u * ⟨c, hc'⟩ ^ p) : U) : (FinitePlaceCompletion v)ˣ) = s⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, e', inv_mul_eq_iff_eq_mul, mul_right_comm (c ^ p * s),
        mul_inv_cancel_right, mul_comm]
      simp
    rw [this]; exact inv_mem hs
  have hb := aut_apply_eq_self_of_trivial_mod_pow τ hc (N := m) hd' hN hT ((⟨u, hu⟩ : U) : U ⧸ N)
  have h2 := QuotientGroup.eq.1 hb
  have h3 := inv_mem (Subgroup.mem_subgroupOf.1 h2)
  convert h3 using 1
  simp [mul_comm]
  rfl
end
variable (F : FinitePlaceCompletion v ≃+* FinitePlaceCompletion v) (hv : ∀ a, Valued.v (F a) = Valued.v a) {d : ℕ} (hd : ∀ a, F^[d] a = a)
  (hp : p.Prime) (hc : p.Coprime d) (vp : Valued.v (p : FinitePlaceCompletion v) < 1)
include hv hd hp hc vp
theorem exists_open_subgroup_unit_moved (hne : ∃ a, F a ≠ a) : ∃ T : Subgroup (FinitePlaceCompletion v)ˣ, IsOpen (T : Set (FinitePlaceCompletion v)ˣ) ∧ T.FiniteIndex ∧
    (∀ a, a ^ p ∈ T) ∧ ∃ u ∈ CompletionUnits v, un F.toRingHom u * u⁻¹ ∉ T := by
  obtain ⟨π, hπ⟩ := ex_pi v
  by_contra hno
  have A : ∀ m : ℕ, ∀ u ∈ PrincipalUnits₅ v (-1), un F.toRingHom u * u⁻¹ ∈ PrincipalUnits₅ v (-(m + 1 : ℤ)) := fun m u hu =>
    key F hv hd hp hc vp hπ m (fun u hu => by
      by_contra hq
      exact hno ⟨TT π p _, TT_open, unitSubgroup_finiteIndex hπ, fun a => TT_pow a, u, mem_completionUnits_iff_valued.2 hu.1, hq⟩) hu
  have B : ∀ u ∈ PrincipalUnits₅ v (-1), F (u : FinitePlaceCompletion v) = u := fun u hu => by
    by_contra hn
    have z0 : Valued.v (F (u : FinitePlaceCompletion v) - u) ≠ 0 := (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hn)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, log (Valued.v (F (u : FinitePlaceCompletion v) - u)) > -(m + 1 : ℤ) :=
      ⟨(-log (Valued.v (F (u : FinitePlaceCompletion v) - u))).toNat, by omega⟩
    have e : F (u : FinitePlaceCompletion v) - u = u * (((un F.toRingHom u * u⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1) := by
      have u0 := u.ne_zero
      have e0 : ((un F.toRingHom u * u⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = F (u : FinitePlaceCompletion v) * (u : FinitePlaceCompletion v)⁻¹ := by simp [un]
      rw [e0]; field_simp
    have := (A m u hu).2
    have h2 : Valued.v (F (u : FinitePlaceCompletion v) - u) ≤ exp (-(m + 1 : ℤ)) := by
      rw [e, map_mul, hu.1, one_mul]; exact this
    rw [← exp_log z0, exp_le_exp] at h2
    omega
  have C : ∀ a : FinitePlaceCompletion v, Valued.v a < 1 → F a = a := fun a ha => by
    have h1 : Valued.v (a + 1) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (by simpa using ha)]; simp
    have u0 : a + 1 ≠ 0 := (Valuation.ne_zero_iff Valued.v).1 (by rw [h1]; exact one_ne_zero)
    have := B (Units.mk0 _ u0) ⟨h1, by simpa using le_of_lt_one ha⟩
    simpa using this
  have D : ∀ a : (FinitePlaceCompletion v)ˣ, F (a : FinitePlaceCompletion v) = a := fun a => by
    have v1 : Valued.v (π : FinitePlaceCompletion v) < 1 := by rw [completion_ord_eq_iff.1 hπ, ← exp_zero, exp_lt_exp]; omega
    have e1 := C _ v1
    have v2 : Valued.v ((a * π ^ ((-od a).toNat + 1) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) < 1 := by
      rw [completion_valued_eq_exp_neg_ord₂, completion_ord_mul, ← zpow_natCast, completion_ord_zpow, hπ, ← exp_zero, exp_lt_exp]; push_cast; omega
    have e2 := C _ v2
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, e1] at e2
    exact mul_right_cancel₀ (pow_ne_zero _ π.ne_zero) e2
  obtain ⟨a, ha⟩ := hne
  by_cases a0 : a = 0
  · simp [a0] at ha
  · exact ha (D (Units.mk0 a a0))
end PolarisedDeformation.hg
end
end
