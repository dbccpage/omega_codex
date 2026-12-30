import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
noncomputable section
open IsLocalRing NumberField IsDedekindDomain
namespace ArtinAllFields.Top.CompleteLocalCompactness
variable {p : ℕ} [Fact p.Prime]

section
variable {O : Type} [CommRing O] [Algebra ℤ_[p] O]
theorem smod_iff {x y : O} {j : ℕ} : x ≡ y [SMOD (maximalIdeal ℤ_[p] ^ j • ⊤ : Submodule ℤ_[p] O)] ↔ (p : O) ^ j ∣ x - y := by
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.mem_span_singleton]

theorem dvd_appr (x : ℤ_[p]) (n : ℕ) : (p : O) ^ n ∣ algebraMap _ O x - x.appr n := by
  simpa using map_dvd (algebraMap _ O) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x))

variable [Module.Finite ℤ_[p] O]
theorem sep {x : O} (h : ∀ j, (p : O) ^ j ∣ x) : x = 0 :=
  IsHausdorff.haus' (I := maximalIdeal ℤ_[p]) x fun j => smod_iff.2 (by simpa using h j)

theorem complete (f : ℕ → O) (h : ∀ i j, i ≤ j → (p : O) ^ i ∣ f i - f j) : ∃ o, ∀ j, (p : O) ^ j ∣ o - f j := by
  have : IsPrecomplete (maximalIdeal ℤ_[p]) O := AdicCompletion.of_surjective_iff.1 fun z => by
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal ℤ_[p]) O z
    show _ ∈ LinearMap.range _
    induction z with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a m =>
      obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective _ _ a
      exact ⟨a • m, by rw [AdicCompletion.ofTensorProduct_tmul]; rfl⟩
  obtain ⟨o, ho⟩ := this.prec (f := f) fun l => smod_iff.2 (h _ _ l)
  exact ⟨o, fun j => smod_iff.1 (ho j).symm⟩

variable (p O) in
include p in
theorem finite_residue [IsLocalRing O] : Finite (ResidueField O) := by
  have : IsLocalHom (algebraMap ℤ_[p] O) := ((local_hom_TFAE _).out 1 5).2
    (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal O)))
  exact ResidueField.finite_of_finite (R := ℤ_[p]) (.of_equiv _ PadicInt.residueField.symm.toEquiv)

theorem exists_ext {Y G : Type} [CommRing Y] [Algebra ℤ_[p] Y] [CommRing G] (I : Ideal Y) (a : G →+* Y) (b : G →+* O) (hp : (p : Y) ∈ I)
    (h : ∀ j : ℕ, ∃ m : ℕ, ∀ f, a f ∈ I ^ m → (p : O) ^ j ∣ b f) :
    ∃ (R : Subalgebra ℤ_[p] Y) (r : R →ₐ[ℤ_[p]] O), (∀ y, (∀ m : ℕ, ∃ x ∈ R, y - x ∈ I ^ m) → y ∈ R) ∧
      (∀ j : ℕ, ∃ m : ℕ, ∀ x : R, (x : Y) ∈ I ^ m → (p : O) ^ j ∣ r x) ∧ ∀ g, ∃ h : a g ∈ R, r ⟨_, h⟩ = b g := by
  choose m hm using h
  let Γ : Subalgebra ℤ_[p] (Y × O) :=
    { carrier := {z | ∀ n : ℕ, ∃ f, z.1 - a f ∈ I ^ n ∧ (p : O) ^ n ∣ z.2 - b f}
      mul_mem' := fun hx hy n => by
        obtain ⟨f, f1, f2⟩ := hx n
        obtain ⟨g, g1, g2⟩ := hy n
        exact ⟨f * g, by rw [map_mul]; exact Ideal.mul_sub_mul_mem _ f1 g1, by rw [map_mul]; exact dvd_mul_sub_mul f2 g2⟩
      add_mem' := fun hx hy n => by
        obtain ⟨f, f1, f2⟩ := hx n
        obtain ⟨g, g1, g2⟩ := hy n
        refine ⟨f + g, ?_⟩
        simp only [map_add, Prod.fst_add, Prod.snd_add, add_sub_add_comm]
        exact ⟨add_mem f1 g1, dvd_add f2 g2⟩
      algebraMap_mem' := fun x n => ⟨x.appr n, by
        simp only [map_natCast]
        exact ⟨Ideal.mem_of_dvd _ (dvd_appr x n) (Ideal.pow_mem_pow hp n), dvd_appr x n⟩⟩ }
  have cont (j) (z : Γ) (hz : z.1.1 ∈ I ^ m j) : (p : O) ^ j ∣ z.1.2 := by
    obtain ⟨f, f1, f2⟩ := z.2 (m j + j)
    exact (dvd_sub_left (hm j f ((Submodule.sub_mem_iff_right _ hz).1 (Ideal.pow_le_pow_right le_self_add f1)))).1
      ((pow_dvd_pow _ le_add_self).trans f2)
  let φ : Γ →ₐ[ℤ_[p]] Y := (AlgHom.fst _ _ _).comp Γ.val
  let e := AlgEquiv.ofInjective φ ((injective_iff_map_eq_zero _).2 fun z (hz : z.1.1 = 0) =>
    Subtype.ext (Prod.ext hz (sep (p := p) fun j => cont j z (hz ▸ zero_mem _))))
  refine ⟨φ.range, ((AlgHom.snd _ _ _).comp Γ.val).comp e.symm.toAlgHom, fun y hy => ?_, fun j => ⟨m j, fun x hx => cont j (e.symm x) ?_⟩,
    fun g => ?_⟩
  · have (j : ℕ) : ∃ f, y - a f ∈ I ^ (j + (Finset.Iic j).sup m) := by
      obtain ⟨_, ⟨z, rfl⟩, h⟩ := hy (j + (Finset.Iic j).sup m)
      obtain ⟨f, f1, -⟩ := z.2 (j + (Finset.Iic j).sup m)
      exact ⟨f, by rw [← sub_add_sub_cancel y z.1.1]; exact add_mem h f1⟩
    choose f hf using this
    have le {i j} (l : i ≤ j) : y - a (f j) ∈ I ^ m i := Ideal.pow_le_pow_right (le_add_left (Finset.le_sup (Finset.mem_Iic.2 l))) (hf j)
    obtain ⟨o, ho⟩ := complete (p := p) (fun j => b (f j)) fun i j l => by
      rw [← map_sub]
      exact hm _ _ (by simpa using sub_mem (le l) (le le_rfl))
    exact ⟨⟨(y, o), fun n => ⟨f n, Ideal.pow_le_pow_right le_self_add (hf n), ho n⟩⟩, rfl⟩
  · rwa [← e.apply_symm_apply x] at hx
  · let z : Γ := ⟨(a g, b g), fun n => ⟨g, by simp⟩⟩
    exact ⟨(e z).2, congrArg (fun z : Γ => z.1.2) (e.symm_apply_apply z)⟩
end

section
variable {Y : Type} [CommRing Y] [IsLocalRing Y] [IsNoetherianRing Y] [Finite (ResidueField Y)]
variable (Y) in
theorem finite_quot (l : ℕ) : Finite (Y ⧸ maximalIdeal Y ^ l) :=
  have : Finite (Y ⧸ maximalIdeal Y) := ‹Finite (ResidueField Y)›
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) l

theorem unit_pow {y : Y} (h : y ∉ maximalIdeal Y) (l : ℕ) : ∃ n ≠ 0, y ^ n - 1 ∈ maximalIdeal Y ^ l := by
  have := finite_quot Y l
  obtain ⟨u, hu⟩ := (notMem_maximalIdeal.1 h).map (Ideal.Quotient.mk (maximalIdeal Y ^ l))
  refine ⟨orderOf u, (orderOf_pos u).ne', Ideal.Quotient.eq.1 ?_⟩
  rw [map_pow, ← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl

theorem exists_quot {R : Type} [CommRing R] (i : R →+* Y) (l : ℕ) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : Finite Λ) (_ : IsLocalRing Λ) (π : R →+* Λ), Function.Surjective π ∧
      (∀ x, π x = 0 → i x ∈ maximalIdeal Y ^ l) ∧ ∀ x, i x ∈ maximalIdeal Y → IsNilpotent (π x) := by
  have := finite_quot Y (l + 1)
  obtain ⟨Λ, _, _, π, s, k⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : Finite Λ) (π : R →+* Λ), Function.Surjective π ∧
      ∀ x, π x = 0 ↔ i x ∈ maximalIdeal Y ^ (l + 1) :=
    ⟨_, _, inferInstance, _, ((Ideal.Quotient.mk (maximalIdeal Y ^ (l + 1))).comp i).rangeRestrict_surjective,
      fun x => Subtype.ext_iff.trans Ideal.Quotient.eq_zero_iff_mem⟩
  have nil (x) (h : i x ∈ maximalIdeal Y) : IsNilpotent (π x) := ⟨l + 1, by rw [← map_pow, k, map_pow]; exact Ideal.pow_mem_pow h _⟩
  have : Nontrivial Λ := ⟨π 1, 0, fun e => by simpa using Ideal.pow_le_self l.succ_ne_zero ((k 1).1 e)⟩
  refine ⟨Λ, _, ‹_›, .of_isUnit_or_isUnit_one_sub_self (s.forall.2 fun x => ?_), π, s,
    fun x h => Ideal.pow_le_pow_right l.le_succ ((k x).1 h), nil⟩
  by_cases h : i x ∈ maximalIdeal Y
  · exact .inr (nil x h).isUnit_one_sub
  · obtain ⟨n, n0, h⟩ := unit_pow h (l + 1)
    exact .inl (.of_pow_eq_one (by simpa [sub_eq_zero] using (k (x ^ n - 1)).2 (by simpa using h)) n0)

theorem exists_lim [IsAdicComplete (maximalIdeal Y) Y] {ι : Type} (𝒰 : Ultrafilter ι) (x : ι → Y) :
    ∃ y, ∀ l : ℕ, ∀ᶠ n in (𝒰 : Filter ι), y - x n ∈ maximalIdeal Y ^ l := by
  have (l : ℕ) : ∃ y, ∀ᶠ n in (𝒰 : Filter ι), y - x n ∈ maximalIdeal Y ^ l := by
    have := finite_quot Y l
    obtain ⟨y, hy⟩ := (𝒰.eventually_exists_iff (P := fun (y : Y ⧸ maximalIdeal Y ^ l) n => y = Ideal.Quotient.mk _ (x n))).1
      (.of_forall fun n => ⟨_, rfl⟩)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, hy.mono fun _ => Ideal.Quotient.eq.1⟩
  choose f hf using this
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := maximalIdeal Y) f fun {i j} l => by
    obtain ⟨n, a, b⟩ := ((hf i).and (hf j)).exists
    simpa [SModEq.sub_mem] using sub_mem a (Ideal.pow_le_pow_right l b)
  refine ⟨y, fun l => (hf l).mono fun n h => ?_⟩
  have : f l - y ∈ maximalIdeal Y ^ l := by simpa [SModEq.sub_mem] using hy l
  simpa using sub_mem h this
end

theorem pow_pow_eq_one {B : Type} [Monoid B] {p a b : ℕ} {x : B} (h : x ^ p ^ a = 1) (l : a ≤ b) : x ^ p ^ b = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one h).trans (pow_dvd_pow p l))

theorem exists_one_add_pow {B : Type} [CommRing B] (hp : IsNilpotent (p : B)) {x : B} (hx : IsNilpotent x) : ∃ a, (1 + x) ^ p ^ a = 1 := by
  have P : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := hx
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq P 1 x n
  rw [pow_eq_zero_of_le (Nat.lt_pow_self P.one_lt).le hn] at hr
  have := dvd_sub_pow_of_dvd_sub (p := p) (a := (1 + x) ^ p ^ n) (b := 1) ⟨x * r, by rw [hr]; ring⟩ m
  rw [pow_succ, hm, zero_mul, zero_dvd_iff, sub_eq_zero, one_pow, ← pow_mul, ← pow_add] at this
  exact ⟨_, this⟩

section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {τ : Loc.units (v.adicCompletion K)}

theorem exists_diamond {e : ℕ} (h : e ∣ Ideal.absNorm v.asIdeal - 1) : ∃ (Q : Type) (_ : CommGroup Q)
    (q : Loc.units (v.adicCompletion K) →* Q), Nat.card Q = e ∧ Function.Surjective q ∧ ∀ u, q u = 1 → ∃ y, y ^ e = u := by
  refine ⟨_, inferInstance, QuotientGroup.mk' ((Loc.powUnits _ e).subgroupOf (Loc.units _)), Loc.relIndex_powUnits v h,
    QuotientGroup.mk'_surjective _, fun u hu => ?_⟩
  obtain ⟨y, hy, e⟩ := (QuotientGroup.eq_one_iff u).1 hu
  exact ⟨⟨y, hy⟩, Subtype.ext e⟩

theorem gen_pow (h : p ∣ Ideal.absNorm v.asIdeal - 1) (gen : ∀ u, u ^ p ≠ τ) (a : ℕ) (u) : ∃ (n : ℕ) (y : _), u = τ ^ n * y ^ p ^ a := by
  obtain ⟨Q, _, q, card, -, ker⟩ := exists_diamond h
  induction a with
  | zero => exact ⟨0, u, by simp⟩
  | succ a ih =>
    obtain ⟨n, y, rfl⟩ := ih
    obtain ⟨m, hm⟩ := mem_powers_of_prime_card card (g := q τ) (g' := q y) fun e => (ker τ e).elim gen
    obtain ⟨z, hz⟩ := ker ((τ ^ m)⁻¹ * y) (by rw [map_mul, map_inv, map_pow]; exact inv_mul_eq_one.2 hm)
    exact ⟨n + m * p ^ a, z, by rw [← eq_inv_mul_iff_mul_eq.1 hz, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_succ', mul_assoc]⟩

theorem exists_char {a : ℕ} (h : p ^ (a + 1) ∣ Ideal.absNorm v.asIdeal - 1) (gen : ∀ u, u ^ p ≠ τ) {B : Type} [CommMonoid B] {z : B}
    (hz : z ^ p ^ a = 1) : ∃ e : Loc.units (v.adicCompletion K) →* B, ∀ (b : ℕ) u, ∃ (n : ℕ) (y : _), u = τ ^ n * y ^ p ^ b ∧ e u = z ^ n := by
  have P : p.Prime := Fact.out
  have G := gen_pow ((dvd_pow_self p a.succ_ne_zero).trans h) gen
  obtain ⟨Q, _, q, card, s, -⟩ := exists_diamond ((pow_dvd_pow p a.le_succ).trans h)
  have one (x : Q) : x ^ p ^ a = 1 := card ▸ pow_card_eq_one'
  have hg : ∀ x, x ∈ Subgroup.zpowers (q τ) := s.forall.2 fun u => by
    obtain ⟨n, y, rfl⟩ := G a u
    simp [one]
  obtain ⟨z, rfl⟩ := IsUnit.of_pow_eq_one hz (pow_ne_zero _ P.ne_zero)
  have d : orderOf z ∣ orderOf (q τ) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, card]
    exact orderOf_dvd_of_pow_eq_one (Units.ext hz)
  refine ⟨((Units.coeHom B).comp (monoidHomOfForallMemZpowers hg d)).comp q, fun b u => ?_⟩
  obtain ⟨n, y, rfl⟩ := G (a + b) u
  refine ⟨n, y ^ p ^ a, by rw [pow_add, pow_mul], ?_⟩
  rw [MonoidHom.comp_apply, q.map_mul, q.map_pow y, pow_pow_eq_one (one _) le_self_add]
  simp

theorem not_deep (v : HeightOneSpectrum (𝓞 K)) : ¬p ^ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm v.asIdeal - 1 :=
  Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    ((Nat.sub_le _ _).trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
end

variable {R Λ σ : Type} [CommRing R] [CommRing Λ] {g : ℕ}
def dist (T : MvPolynomial σ R) (a : Fin (g + 1) → R) : MvPolynomial σ R := T ^ g + ∑ i : Fin (g + 1), .C (a i) * T ^ (i : ℕ)

theorem map_dist (π : R →+* Λ) (T : MvPolynomial σ R) (a : Fin (g + 1) → R) :
    MvPolynomial.map π (dist T a) = dist (MvPolynomial.map π T) fun i => π (a i) := by simp [dist]

theorem vars_dist (T : MvPolynomial σ R) (a : Fin (g + 1) → R) : (dist T a).vars ⊆ T.vars :=
  have h := T.mem_supported_vars
  Finset.coe_subset.1 (MvPolynomial.mem_supported.1
    (add_mem (pow_mem h _) (sum_mem fun i _ => mul_mem (Subalgebra.algebraMap_mem _ (a i)) (pow_mem h _))))

theorem exists_dist {I : Ideal Λ} {f : Polynomial Λ} (h : Distinguished I g f) (T : MvPolynomial σ Λ) :
    ∃ a : Fin (g + 1) → I, Polynomial.aeval T f = dist T fun i => (a i).1 := by
  refine ⟨fun i => ⟨_, h.2 i⟩, ?_⟩
  have := Polynomial.aeval_eq_sum_range' (p := f - .X ^ g) (n := g + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h.1 (Polynomial.natDegree_X_pow_le g)))) T
  rw [map_sub, Polynomial.aeval_X_pow, sub_eq_iff_eq_add', Finset.sum_range] at this
  simpa only [dist, MvPolynomial.smul_eq_C_mul] using this
end ArtinAllFields.Top.CompleteLocalCompactness
