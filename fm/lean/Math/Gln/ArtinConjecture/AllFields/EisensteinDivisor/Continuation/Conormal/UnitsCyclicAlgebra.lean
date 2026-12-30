import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalReciprocity
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.SU
open ArtinSoluble Function Finset BaseChange₃.UnitsAndCharacters DiscreteCohomology
variable {p : ℕ} [hp : Fact p.Prime]

theorem algebra {A B : Type} [AddCommGroup A] [AddCommGroup B] (odd : p ≠ 2) (g ν : A →+ A) (N : A →+ B) (hν : ∀ y, ν y = ∑ i ∈ range p, g^[i] y)
    (hN : ∀ y, N (g y) = N y) (hg : ∀ y, g^[p] y = y) (gν : ∀ y, g (ν y) = ν y) (ker : ∀ y, N y = 0 → ν y = 0) {u α β : A} (pu : p • N u = 0)
    (ne : ν u ≠ 0) (tA : ∀ y : A, p • y = 0 → ∃ k : ℕ, y = k • ν u) (tB : ∀ y : B, p • y = 0 → ∃ k : ℕ, y = k • N u) (hα : p • α = ν β)
    (inv : N α = N β → g α ≠ α) : ∃ j e b, g^[j] e = e + p • u ∧ N e = N β + p • b := by
  have pt : p • ν u = 0 := by rw [← map_nsmul, ker _ (by rwa [map_nsmul])]
  have ord (k : ℕ) : k • ν u = 0 ↔ p ∣ k := by rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime pt ne]
  have Ni (i y) : N (g^[i] y) = N y := by induction i with | zero => rfl | succ i ih => rw [iterate_succ_apply', hN, ih]
  have dv : p ∣ ∑ i ∈ range p, i :=
    ((Nat.coprime_primes hp.out Nat.prime_two).2 odd).dvd_of_dvd_mul_right ⟨_, sum_range_id_mul_two p⟩
  obtain ⟨k, hk⟩ := tA (g α - α) (by rw [smul_sub, ← map_nsmul, hα, gν, sub_self])
  rw [sub_eq_iff_eq_add'] at hk
  have it (i) : g^[i] α = α + (i * k) • ν u := by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', ih, map_add, map_nsmul, gν, hk]; module
  have να : ν α = ν β := by
    rw [hν α]; simp only [it, sum_add_distrib, ← sum_smul, ← sum_mul, (ord _).2 (dv.mul_right k)]; simpa using hα
  have Nα : N α = N β := by
    obtain ⟨l, e⟩ := tB (N α - N β) (by rw [smul_sub, ← map_nsmul, hα, hν]; simp [Ni])
    obtain ⟨l, rfl⟩ := (ord l).1 (by simpa [να] using ker (α - β - l • u) (by simp [e]))
    rwa [mul_nsmul, pu, smul_zero, sub_eq_zero] at e
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.out.coprime_iff_not_dvd.2 fun d => inv Nα (by rw [hk, (ord k).2 d, add_zero])).symm hp.out.one_lt
  have tel (n) : ∃ d, g^[j] d = d + (g^[n] u - u) ∧ N d = n • k • N u := by
    refine ⟨∑ i ∈ range (n * k), g^[j * i] u, ?_, by simp [Ni, mul_smul]⟩
    have : g^[n] u = g^[j * (n * k)] u := by
      rw [← IsPeriodicPt.iterate_mod_apply (hg u) (j * _), show j * (n * k) = k * j * n by ring, ← Nat.mod_mul_mod, hj, one_mul,
        IsPeriodicPt.iterate_mod_apply (hg u)]
    rw [this]
    induction n * k with
    | zero => simp
    | succ i ih => rw [sum_range_succ, iterate_map_add, ih, Nat.mul_succ, add_comm (j * i), iterate_add_apply]; abel
  have tel (n) : ∃ d, g^[j] d = d + (∑ i ∈ range n, g^[i] u - n • u) ∧ N d = (∑ i ∈ range n, i) • k • N u := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨d, a, b⟩ := ih
      obtain ⟨d', a', b'⟩ := tel n
      exact ⟨d + d', by rw [iterate_map_add, a, a', sum_range_succ]; module, by rw [map_add, b, b', sum_range_succ, add_smul]⟩
  obtain ⟨d, a, b⟩ := tel p
  obtain ⟨r, hr⟩ := dv
  refine ⟨j, α - d, -(r • k • N u), ?_, by rw [map_sub, Nα, b, hr]; module⟩
  rw [iterate_map_sub, it, a, ← hν, nsmul_eq_mod_nsmul _ pt, mul_comm j, hj]; module

theorem algebra' {A B : Type} [CommGroup A] [CommGroup B] (odd : p ≠ 2) (g ν : A →* A) (N : A →* B) (hν : ∀ y, ν y = ∏ i ∈ range p, g^[i] y)
    (hN : ∀ y, N (g y) = N y) (hg : ∀ y, g^[p] y = y) (gν : ∀ y, g (ν y) = ν y) (ker : ∀ y, N y = 1 → ν y = 1) {u α β : A} (pu : N u ^ p = 1)
    (ne : ν u ≠ 1) (tA : ∀ y : A, y ^ p = 1 → ∃ k : ℕ, y = ν u ^ k) (tB : ∀ y : B, y ^ p = 1 → ∃ k : ℕ, y = N u ^ k) (hα : α ^ p = ν β)
    (inv : N α = N β → g α ≠ α) : ∃ j e b, g^[j] e = e * u ^ p ∧ N e = N β * b ^ p :=
  algebra odd g.toAdditive ν.toAdditive N.toAdditive hν hN hg gν ker (u := .ofMul u) (α := .ofMul α) (β := .ofMul β) pu ne tA tB hα inv

theorem exists_restrict {A B : Type} [Group A] [Group B] (f : A →* B) {U : Subgroup A} {V : Subgroup B} (h : ∀ a ∈ U, f a ∈ V) :
    ∃ f' : U →* V, ∀ a, (f' a).1 = f a := ⟨(f.comp U.subtype).codRestrict V fun a => h a a.2, fun _ => rfl⟩

theorem extend {D M : Type} [Group D] [CommGroup M] {ψ : D → ZMod p} (c : ψ ∈ Ch D (ZMod p)) (X : D → M)
    (mul : ∀ x y, ψ x = 0 → ψ y = 0 → X (x * y) = X x * X y) (inv : ∀ π x, ψ x = 0 → X (π * x * π⁻¹) = X x)
    (root : ∀ π, ψ π = 1 → ∃ z, X (π ^ p) = z ^ p) : ∃ f : D →* M, ∀ x, ψ x = 0 → f x = X x := by
  by_cases! h : ∀ x, ψ x = 0
  · exact ⟨.mk' X fun x y => mul x y (h x) (h y), fun _ _ => rfl⟩
  obtain ⟨π, e⟩ : ∃ π, ψ π = 1 := h.elim fun x n => ⟨x ^ (ψ x)⁻¹.val, by simp [additiveCharacter_pow c, n]⟩
  obtain ⟨z, hz⟩ := root π e
  have van {x} {i : ℕ} (h : ψ x = i) : ψ (x * (π ^ i)⁻¹) = 0 := by simp [additiveCharacter_mul c, additiveCharacter_inv c, additiveCharacter_pow c, e, h]
  let f (x) (i : ℕ) := X (x * (π ^ i)⁻¹) * z ^ i
  have key (x) (i : ℕ) (h : ψ x = i) : f x (i + p) = f x i := by
    simp only [f]
    rw [pow_add z, ← hz, ← mul_assoc, mul_right_comm, ← mul _ _ (van (by simp [h])) (by simp [additiveCharacter_pow c])]
    congr 2; group
  refine ⟨.mk' (fun x => f x (ψ x).val) fun x y => ?_, fun x h => by simp [f, h]⟩
  trans f (x * y) ((ψ x).val + (ψ y).val)
  · rcases lt_or_ge ((ψ x).val + (ψ y).val) p with l | l
    · rw [additiveCharacter_mul c, ZMod.val_add_of_lt l]
    · rw [ZMod.val_add_val_of_le l, ← additiveCharacter_mul c, key _ _ (by simp)]
  simp only [f]
  rw [mul_mul_mul_comm, ← inv (π ^ (ψ x).val) (y * _) (van (by simp)), ← mul _ _ (van (by simp)) (by simp [additiveCharacter_mul c, additiveCharacter_inv c, additiveCharacter_pow c, e]),
    pow_add z]
  congr 2; group

variable {E : ImagQuad p} {F : Fld E} {w : Place p}

theorem exists_cochain (hw : F.IsWitness w) {χ ψ : F.G → ZMod p} (hχ : χ ∈ Z1 (tr F p) w.D) (hψ : ψ ∈ Z1 (tr F p) w.D) :
    ∃ (n : ℕ) (ι : ZMod p →+ ZMod (p ^ n)) (u : F.G → ZMod (p ^ n)), (∀ x, ι x = 0 → x = 0) ∧ SmoothOn w.D u ∧
      ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → ι (χ a * ψ b) = u b - u (a * b) + u a := by
  obtain ⟨g, mg, hg⟩ := hw
  obtain ⟨n, -, hn⟩ := F.q_spec
  have N : ((p ^ (n + 1) : ℕ) : ℤ_[p]) = F.q * p := by rw [hn]; push_cast; ring
  obtain ⟨t, ht⟩ : ∃ t, t = rd (p ^ (n + 1)) ((eps p g : ℤ_[p]) - 1) := ⟨_, rfl⟩
  have t0 : t ≠ 0 := by rwa [ht, Ne, rd_eq_zero_iff_dvd, N, ← F.σ_eq_zero_iff]
  have pt : p • t = 0 := by
    rw [ht, ← map_nsmul, rd_eq_zero_iff_dvd, N, show (eps p g : ℤ_[p]) = _ from F.ε_eq g]; exact ⟨F.dε g, by ring⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod p →+ ZMod (p ^ (n + 1)), ∀ x, ι x = x.val • t :=
    ⟨.mk' (·.val • t) fun x y => by rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ pt, add_smul], fun _ => rfl⟩
  have tr1 {N} (a : F.G) (x : ZMod N) : tr F N a x = x := rfl
  have z {N} (ι : ZMod p →+ ZMod N) : (fun a b => ι (χ a * ψ b)) ∈ Z2 (tr F N) w.D := by
    obtain ⟨U, hU⟩ := hχ.1.comp₂ hψ.1 Prod.mk
    simp only [Prod.mk.injEq] at hU
    refine ⟨⟨U, fun a b u v ha hb hu hv x y => by simp only [hU a u ha hu x, hU b v hb hv y]⟩, fun a b c ha hb hc => ?_⟩
    simp only [hχ.2 a b ha hb, hψ.2 b c hb hc, tr1, ← ι.map_add]; congr 1; ring
  obtain ⟨m, e⟩ := Submodule.mkQ_surjective _ (Dual.trace (tr F p) w fun a b => χ a * ψ b)
  obtain ⟨u, s, hu⟩ := (Dual.trace_eq_zero_iff (K := F.K) isDual.left.smooth (PP.tors _) (z ι)).1 <| by
    rw [Dual.trace_map (K := F.K) (ρ := tr F p) (ρ' := tr F (p ^ (n + 1))) (c := fun a b => χ a * ψ b) (PP.tors _) (PP.tors _) ι (fun _ _ _ => rfl)
      (z (.id _)) e.symm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hι]
    refine nsmul_mem (Submodule.mem_span_of_mem ?_) _
    exact ⟨g, -1, mg, by rw [tr1, pmul_eq_rd_mul, ht, map_sub, map_one]; ring⟩
  refine ⟨_, ι, u, fun x h => ?_, s, hu⟩
  rwa [hι, ← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime pt t0, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at h

end ArtinAllFields.EisensteinContinuation₃.SU
