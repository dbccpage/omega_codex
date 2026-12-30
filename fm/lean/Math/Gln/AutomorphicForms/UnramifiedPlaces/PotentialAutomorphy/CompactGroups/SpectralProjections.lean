import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Matrix Polynomial
open scoped Classical ComplexOrder

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace CountablyManyIrreducibleParameters
variable {n d : ℕ}

abbrev Mx (d : ℕ) (S : Type) : Type := Matrix (Fin d) (Fin d) S

lemma comm_aeval {u x : Mx d ℂ} (h : Commute u x) (f : ℂ[X]) : Commute (aeval u f) x := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun k _ => (h.pow_left k).smul_left _

lemma normal_aeval {u : Mx d ℂ} (h : Commute u uᴴ) (f : ℂ[X]) : Commute (aeval u f) (aeval u f)ᴴ := by
  refine comm_aeval ?_ f
  have h1 := congrArg conjTranspose (comm_aeval h f).eq
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h1
  exact h1

lemma herm_nil {H : Mx d ℂ} (h : Hᴴ = H) (k : ℕ) (h0 : H ^ (2 ^ k) = 0) : H = 0 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    apply ih
    rw [← conjTranspose_mul_self_eq_zero, conjTranspose_pow, h, ← pow_add, ← two_mul, ← pow_succ', h0]

lemma normal_nil {A : Mx d ℂ} (h : Commute A Aᴴ) (k : ℕ) (h0 : A ^ k = 0) : A = 0 := by
  rw [← conjTranspose_mul_self_eq_zero]
  refine herm_nil (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) k ?_
  refine pow_eq_zero_of_le Nat.lt_two_pow_self.le ?_
  rw [h.symm.mul_pow, h0, mul_zero]

lemma kill {u : Mx d ℂ} (h : Commute u uᴴ) (f : ℂ[X]) (hf : ∀ z ∈ u.charpoly.roots, f.eval z = 0) : aeval u f = 0 := by
  refine normal_nil (normal_aeval h f) u.charpoly.roots.card ?_
  have h1 := Multiset.prod_dvd_prod_of_dvd (S := u.charpoly.roots) (fun z => X - C z) (fun _ => f)
    fun z hz => dvd_iff_isRoot.2 (hf z hz)
  rw [← (IsAlgClosed.splits u.charpoly).eq_prod_roots_of_monic u.charpoly_monic, Multiset.map_const', Multiset.prod_replicate] at h1
  obtain ⟨q, hq⟩ := h1
  rw [← map_pow, hq, map_mul, aeval_self_charpoly, zero_mul]

structure Proj (e : Fin n → Mx d ℂ) : Prop where
  star : ∀ i, (e i)ᴴ = e i
  idem : ∀ i, e i * e i = e i
  orth : ∀ i j, i ≠ j → e i * e j = 0
  sum : ∑ i, e i = 1
  ne : ∀ i, e i ≠ 0

lemma spectral {u : Mx d ℂ} (h : Commute u uᴴ) (α : Fin n → ℂ) (hα : Function.Injective α)
    (hr : ∀ z, z ∈ u.charpoly.roots ↔ ∃ i, α i = z) :
    ∃ e : Fin n → Mx d ℂ, Proj e ∧ (∀ k : ℕ, u ^ k = ∑ i, α i ^ k • e i) ∧ ∀ i, ∃ f : ℂ[X], e i = aeval u f := by
  let b : Fin n → ℂ[X] := fun i => Lagrange.basis Finset.univ α i
  have hb : ∀ i j, (b i).eval (α j) = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      exact Lagrange.eval_basis_self hα.injOn (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne hij (Finset.mem_univ _)
  have key : ∀ f f' : ℂ[X], (∀ j, f.eval (α j) = f'.eval (α j)) → aeval u f = aeval u f' := by
    intro f f' hf
    rw [← sub_eq_zero, ← map_sub]
    refine kill h _ fun z hz => ?_
    obtain ⟨j, rfl⟩ := (hr z).1 hz
    rw [eval_sub, hf, sub_self]
  have hid : ∀ i, aeval u (b i) * aeval u (b i) = aeval u (b i) := by
    intro i
    rw [← map_mul]
    refine key _ _ fun j => ?_
    rw [eval_mul, hb]
    split_ifs <;> simp
  have hpow : ∀ k : ℕ, u ^ k = ∑ i, α i ^ k • aeval u (b i) := by
    intro k
    have := key (X ^ k) (∑ i, α i ^ k • b i) fun j => by
      rw [← coe_evalRingHom, map_sum]
      simp [hb]
    simpa [map_sum] using this
  refine ⟨fun i => aeval u (b i), ⟨fun i => ?_, hid, fun i j hij => ?_, ?_, fun i h0 => ?_⟩, hpow, fun i => ⟨_, rfl⟩⟩
  · have hc := (normal_aeval h (b i)).eq
    have h1 := hid i
    generalize aeval u (b i) = p at hc h1 ⊢
    have h2 : pᴴ * pᴴ = pᴴ := by rw [← conjTranspose_mul, h1]
    have h3 : p - pᴴ * p = 0 := by
      rw [← conjTranspose_mul_self_eq_zero, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
      have h4 : pᴴ * p * (pᴴ * p) = pᴴ * p := by
        rw [mul_assoc, ← mul_assoc p, hc, mul_assoc, h1, ← mul_assoc, h2]
      rw [sub_mul, mul_sub, mul_sub, h4, ← mul_assoc, h2, mul_assoc, h1, sub_self]
    have h5 : p = pᴴ * p := sub_eq_zero.1 h3
    have h6 := congrArg conjTranspose h5
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h6
    rw [h6, ← h5]
  · rw [← map_mul, ← map_zero (aeval u : ℂ[X] →ₐ[ℂ] Mx d ℂ)]
    refine key _ _ fun l => ?_
    rw [eval_mul, hb, hb, eval_zero]
    by_cases h1 : i = l
    · rw [if_neg (fun h2 : j = l => hij (h1.trans h2.symm)), mul_zero]
    · rw [if_neg h1, zero_mul]
  · simpa using (hpow 0).symm
  · have h1 : α i ∈ spectrum ℂ u :=
      mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots ((hr _).2 ⟨i, rfl⟩))
    have h2 := spectrum.subset_polynomial_aeval u (b i) ⟨_, h1, rfl⟩
    have h3 : aeval u (b i) = 0 := h0
    rw [h3, spectrum.mem_iff] at h2
    simp [hb] at h2

def minor {S : Type} [CommRing S] (n : ℕ) (r : Fin (n + 1) → Fin d × Fin d) (M : Mx d S) : S :=
  (Matrix.of fun l k : Fin (n + 1) => (M ^ (k : ℕ)) (r l).1 (r l).2).det

lemma minor_map {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (r : Fin (n + 1) → Fin d × Fin d) (M : Mx d S) :
    minor n r (M.map φ) = φ (minor n r M) := by
  rw [minor, minor, RingHom.map_det]
  congr 1
  ext l k
  have := map_pow φ.mapMatrix M k
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
  rw [Matrix.of_apply, ← this]
  rfl

lemma minor_zero {M : Mx d ℂ} {f : ℂ[X]} (h0 : f ≠ 0) (hn : f.natDegree ≤ n) (hf : aeval M f = 0) (r) : minor n r M = 0 := by
  refine exists_mulVec_eq_zero_iff.1 ⟨fun k => f.coeff k, fun h => ?_, ?_⟩
  · exact leadingCoeff_ne_zero.2 h0 (congrFun h ⟨f.natDegree, Nat.lt_succ_of_le hn⟩)
  · ext l
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.sum_range] at hf
    have := congrFun (congrFun hf (r l).1) (r l).2
    rw [Matrix.sum_apply] at this
    refine Eq.trans ?_ this
    simp [mulVec, dotProduct, mul_comm]

lemma poly_of_minor {K : Type} [Field K] {M : Mx d K} (h : ∀ r, minor n r M = 0) :
    ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ n ∧ aeval M f = 0 := by
  let c : Fin d × Fin d → Fin (n + 1) → K := fun x k => (M ^ (k : ℕ)) x.1 x.2
  have h1 : Submodule.span K (Set.range c) ≠ ⊤ := by
    intro h1
    have h2 : (detRowAlternating (n := Fin (n + 1)) (R := K)).toMultilinearMap = 0 :=
      MultilinearMap.ext_of_span_eq_top (γ := fun _ => Fin d × Fin d) (g := fun {_} => c) (fun _ => h1) fun r => h r
    have h3 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det = 0 := DFunLike.congr_fun h2 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    simp at h3
  obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ h1.lt_top
  let v : Fin (n + 1) → K := fun i => φ fun j => if i = j then 1 else 0
  refine ⟨∑ k : Fin (n + 1), monomial (k : ℕ) (v k), fun h0 => hφ ?_, ?_, ?_⟩
  · have hv : ∀ i, v i = 0 := by
      intro i
      have := congrArg (fun p => Polynomial.coeff p i) h0
      simpa [coeff_monomial, Fin.val_inj] using this
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    exact Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (hv i)
  · exact natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 k.2)
  · ext x y
    have h2 : φ (c (x, y)) = 0 := hk (Submodule.subset_span ⟨_, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ φ] at h2
    rw [map_sum, Matrix.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h2
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

abbrev Rg (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

def gen (A : Fin n → Mx d ℂ) : Mx d (Rg n) := Matrix.of fun x y => ∑ i, MvPolynomial.C (A i x y) * MvPolynomial.X i

lemma gen_map {S : Type} [CommRing S] (φ : Rg n →+* S) (A : Fin n → Mx d ℂ) :
    (gen A).map φ = ∑ i, φ (MvPolynomial.X i) • (A i).map (φ.comp MvPolynomial.C) := by
  ext x y
  simp [gen, Matrix.sum_apply, mul_comm]

lemma gen_eval (t : Fin n → ℂ) (A : Fin n → Mx d ℂ) : (gen A).map (MvPolynomial.eval t) = ∑ i, t i • A i := by
  ext x y
  simp [gen, Matrix.sum_apply, mul_comm]

lemma gen_pow (A : Fin n → Mx d ℂ) (k : ℕ) (x y) : ((gen A ^ k) x y).IsHomogeneous k := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun z _ => (ih x z).mul ?_
    rw [gen, Matrix.of_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _

lemma minor_hom (A : Fin n → Mx d ℂ) (r) : (minor n r (gen A)).IsHomogeneous (∑ k : Fin (n + 1), (k : ℕ)) := by
  rw [minor, det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun k : Fin (n + 1) => (gen A ^ (k : ℕ)) (r (σ k)).1 (r (σ k)).2) (fun k => (k : ℕ)) fun k _ => gen_pow A _ _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact this
  · rw [h, Units.neg_smul, one_smul]
    exact this.neg

def Free (h : ℕ) (α : Fin n → ℂ) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ κ : Fin n → ℤ, κ ≠ 0 → ∑ i, κ i = 0 → (∀ i, |κ i| ≤ h) → ∏ i, α i ^ κ i ≠ 1

lemma Free.sep {h D : ℕ} {α : Fin n → ℂ} (hα : Free h α) (hD : D ≤ h) {m m' : Fin n → ℕ} (hm : ∑ i, m i = D) (hm' : ∑ i, m' i = D)
    (e : ∏ i, α i ^ m i = ∏ i, α i ^ m' i) : m = m' := by
  by_contra hne
  refine hα.2 (fun i => (m i : ℤ) - m' i) (fun h0 => hne (funext fun i => ?_)) ?_ (fun i => ?_) ?_
  · have : (m i : ℤ) - m' i = 0 := congrFun h0 i
    omega
  · rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hm, hm', sub_self]
  · have h1 : m i ≤ ∑ i, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : m' i ≤ ∑ i, m' i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [abs_le]
    omega
  · have : ∀ i, α i ^ ((m i : ℤ) - m' i) = α i ^ m i / α i ^ m' i := fun i => by
      rw [zpow_sub₀ (hα.1 i), zpow_natCast, zpow_natCast]
    simp only [this]
    rw [Finset.prod_div_distrib, e, div_self]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hα.1 i)

lemma vanish {h D : ℕ} {α : Fin n → ℂ} (hα : Free h α) (hD : D ≤ h) {p : Rg n} (hp : p.IsHomogeneous D)
    (h0 : ∀ k : ℕ, MvPolynomial.eval (fun i => α i ^ k) p = 0) : p = 0 := by
  let β : (Fin n →₀ ℕ) → ℂ := fun m => ∏ i, α i ^ m i
  have hdeg : ∀ m ∈ p.support, ∑ i, m i = D := by
    intro m hm
    by_contra hne
    exact MvPolynomial.mem_support_iff.1 hm (hp.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  have hinj : Set.InjOn β p.support := fun m hm m' hm' e =>
    DFunLike.coe_injective (hα.sep hD (hdeg m hm) (hdeg m' hm') e)
  have h1 : ∀ f : ℂ[X], ∑ m ∈ p.support, p.coeff m * f.eval (β m) = 0 := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f f' hf hf' => simp only [eval_add, mul_add, Finset.sum_add_distrib, hf, hf', add_zero]
    | monomial k c =>
      have := congrArg (c * ·) (h0 k)
      simp only [MvPolynomial.eval_eq', Finset.mul_sum, mul_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) this
      rw [eval_monomial, ← Finset.prod_pow, mul_left_comm]
      simp only [← pow_mul, mul_comm]
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hne
  have := h1 (Lagrange.basis p.support β m)
  rw [Finset.sum_eq_single_of_mem m hm fun m' hm' hne' => by rw [Lagrange.eval_basis_of_ne hne'.symm hm', mul_zero],
    Lagrange.eval_basis_self hinj hm, mul_one] at this
  exact MvPolynomial.mem_support_iff.1 hm this

lemma extend {h : ℕ} {α : Fin n → ℂ} (hα : Free h α) (hD : ∑ k : Fin (n + 1), (k : ℕ) ≤ h) (A : Fin n → Mx d ℂ) (r)
    (h0 : ∀ k : ℕ, minor n r (∑ i, α i ^ k • A i) = 0) : minor n r (gen A) = 0 :=
  vanish hα hD (minor_hom A r) fun k => by rw [← minor_map, gen_eval, h0]

end CountablyManyIrreducibleParameters
end UnramifiedPlaces.PotentialAutomorphy
