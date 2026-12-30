import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.CornerBlocks

open Matrix Polynomial
open scoped Classical ComplexOrder

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace CountablyManyIrreducibleParameters
variable {n d : ℕ}

lemma unit_pos (b : Mx d ℂ) : IsUnit (1 + bᴴ * b) :=
  (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self b)).isUnit

lemma scalar_block {h : ℕ} {α : Fin n → ℂ} (hα : Free h α) (hD : ∑ k : Fin (n + 1), (k : ℕ) ≤ h) {e : Fin n → Mx d ℂ} (he : Proj e)
    {y g : Mx d ℂ} (hy : ∀ k : ℕ, y ^ k = ∑ i, α i ^ k • e i) (hg : gᴴ * g = 1) (h1 : ∀ (k : ℕ) r, minor n r (g * y ^ k) = 0)
    (h2 : ∀ (l k : ℕ) r, minor n r (gᴴ * y ^ l * (g * y ^ k)) = 0) (i : Fin n) : ∃ c : ℂ, e i * g * e i = c • e i := by
  have ext1 : ∀ M : Mx d ℂ, (∀ (k : ℕ) r, minor n r (M * y ^ k) = 0) → ∀ r, minor n r (gen fun i => M * e i) = 0 := by
    intro M hM r
    refine extend hα hD _ r fun k => ?_
    have := hM k r
    rw [hy, Finset.mul_sum] at this
    simpa only [mul_smul_comm] using this
  have h3 : (e i * g)ᴴ * (e i * g) = gᴴ * e i * g := by
    rw [conjTranspose_mul, he.star, mul_assoc, ← mul_assoc (e i), he.idem, mul_assoc]
  have h4 : ∀ (k : ℕ) r, minor n r ((1 + (e i * g)ᴴ * (e i * g)) * y ^ k) = 0 := by
    intro k r
    have h5 := extend hα hD (fun j => gᴴ * e j * (g * y ^ k)) r fun l => by
      have := h2 l k r
      rw [hy l, Finset.mul_sum, Finset.sum_mul] at this
      simpa only [mul_smul_comm, smul_mul_assoc] using this
    have h6 := congrArg (MvPolynomial.eval fun j => (1 : ℂ) + if j = i then 1 else 0) h5
    rw [← minor_map, gen_eval, map_zero] at h6
    simp only [add_smul, one_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h6
    rw [← Finset.sum_mul, ← Finset.mul_sum, he.sum, mul_one, ← mul_assoc, hg, ← mul_assoc, ← add_mul, ← h3] at h6
    exact h6
  have h5 : e i * (1 + (e i * g)ᴴ * (e i * g)) * e i = e i + (e i * g * e i)ᴴ * (e i * g * e i) := by
    rw [mul_add, add_mul, mul_one, he.idem, conjTranspose_mul (e i * g), he.star]
    simp only [mul_assoc]
  obtain ⟨c, hc⟩ := corner he ((isUnit_iff_isUnit_det _).1 (unit_pos (e i * g))).ne_zero (ext1 _ h4) i (by
    rw [h5, add_right_comm, add_sub_cancel]
    exact unit_pos _)
  have h6 : (e i * g * e i)ᴴ * (e i * g * e i) = (c - 1) • e i := by
    rw [sub_smul, one_smul, ← hc, h5, add_sub_cancel_left]
  by_cases h7 : c - 1 = 0
  · rw [h7, zero_smul, conjTranspose_mul_self_eq_zero] at h6
    exact ⟨0, by rw [h6, zero_smul]⟩
  refine corner he (isUnit_det_of_left_inverse hg).ne_zero (ext1 _ h1) i ?_
  have h8 : e i * (e i * g * e i) = e i * g * e i := by rw [← mul_assoc, ← mul_assoc, he.idem]
  have h9 : (e i * g * e i)ᴴ * e i = (e i * g * e i)ᴴ := by
    have := congrArg conjTranspose h8
    rwa [conjTranspose_mul, he.star] at this
  generalize e i * g * e i = b at h6 h8 h9
  refine (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (B := (c - 1)⁻¹ • bᴴ + (1 - e i)) ?_)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_sub, sub_mul, h6, h8, h9, he.idem, smul_smul, inv_mul_cancel₀ h7, one_smul, one_mul,
    mul_one]
  abel

lemma lines {e : Fin n → Mx d ℂ} (he : Proj e) (S : Set (Mx d ℂ)) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, aᴴ ∈ S)
    (hin : ∀ i, e i ∈ S) (hsc : ∀ a ∈ S, ∀ i, ∃ c : ℂ, e i * a * e i = c • e i) :
    ∃ w : Fin n → Fin d → ℂ, (∀ j, w j ≠ 0) ∧ (∀ j, e j *ᵥ w j = w j) ∧ ∀ a ∈ S, ∀ i j, ∃ c : ℂ, (e i * a) *ᵥ w j = c • w i := by
  let B : Fin n → Fin n → Mx d ℂ → Prop := fun i j x => x ∈ S ∧ e i * x = x ∧ x * e j = x
  have Bmul : ∀ {i j j' k x z}, B i j x → B j' k z → B i k (x * z) := fun hx hz =>
    ⟨hmul _ hx.1 _ hz.1, by rw [← mul_assoc, hx.2.1], by rw [mul_assoc, hz.2.2]⟩
  have Bstar : ∀ {i j x}, B i j x → B j i xᴴ := fun {i j x} hx =>
    ⟨hstar _ hx.1, by rw [← he.star j, ← conjTranspose_mul, hx.2.2], by rw [← he.star i, ← conjTranspose_mul, hx.2.1]⟩
  have Bsc : ∀ {i x}, B i i x → ∃ c : ℂ, x = c • e i := fun {i x} hx => by
    obtain ⟨c, hc⟩ := hsc x hx.1 i
    exact ⟨c, by rw [← hc, hx.2.1, hx.2.2]⟩
  have Bsc' : ∀ {i j x}, B i j x → x ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ xᴴ * x = c • e j := fun {i j x} hx h0 => by
    obtain ⟨c, hc⟩ := Bsc (Bmul (Bstar hx) hx)
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [zero_smul, conjTranspose_mul_self_eq_zero] at hc
    exact h0 hc
  let R : Fin n → Fin n → Prop := fun i j => ∃ x, x ≠ 0 ∧ B i j x
  have hR : Equivalence R := by
    refine ⟨fun i => ⟨e i, he.ne i, hin i, he.idem i, he.idem i⟩, fun ⟨x, h0, hx⟩ => ⟨xᴴ, fun h => h0 (conjTranspose_eq_zero.1 h), Bstar hx⟩,
      fun ⟨x, h0, hx⟩ ⟨z, h0', hz⟩ => ⟨x * z, fun h => ?_, Bmul hx hz⟩⟩
    obtain ⟨c, hc, hc'⟩ := Bsc' hx h0
    have : xᴴ * x * z = 0 := by rw [mul_assoc, h, mul_zero]
    rw [hc', smul_mul_assoc, hz.2.1] at this
    exact smul_ne_zero hc h0' this
  obtain ⟨rep, hr1, hr2⟩ : ∃ rep : Fin n → Fin n, (∀ j, R j (rep j)) ∧ ∀ i j, R i j → rep i = rep j :=
    ⟨fun j => (Quotient.mk ⟨R, hR⟩ j).out, fun j => hR.symm (Quotient.exact (Quotient.out_eq (Quotient.mk ⟨R, hR⟩ j))),
      fun i j hij => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) hij)⟩
  choose x hx0 hx using hr1
  have hv : ∀ r, ∃ v : Fin d → ℂ, v ≠ 0 ∧ e r *ᵥ v = v := by
    intro r
    obtain ⟨u, hu⟩ : ∃ u, e r *ᵥ u ≠ 0 := by
      by_contra h
      push Not at h
      refine he.ne r (Matrix.ext fun p q => ?_)
      simpa using congrFun (h (Pi.single q 1)) p
    exact ⟨_, hu, by rw [mulVec_mulVec, he.idem]⟩
  choose v hv0 hv using hv
  refine ⟨fun j => x j *ᵥ v (rep j), fun j h0 => ?_, fun j => by rw [mulVec_mulVec, (hx j).2.1], fun a ha i j => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := Bsc' (hx j) (hx0 j)
    have h1 : x j *ᵥ v (rep j) = 0 := h0
    have : ((x j)ᴴ * x j) *ᵥ v (rep j) = 0 := by rw [← mulVec_mulVec, h1, mulVec_zero]
    rw [hc', smul_mulVec, hv] at this
    exact smul_ne_zero hc (hv0 _) this
  · have hb : B i j (e i * a * e j) :=
      ⟨hmul _ (hmul _ (hin i) _ ha) _ (hin j), by rw [← mul_assoc, ← mul_assoc, he.idem], by rw [mul_assoc, he.idem]⟩
    have h1 : (e i * a) *ᵥ (x j *ᵥ v (rep j)) = (e i * a * e j * x j) *ᵥ v (rep j) := by
      rw [mulVec_mulVec, mul_assoc _ (e j), (hx j).2.1]
    show ∃ c : ℂ, (e i * a) *ᵥ (x j *ᵥ v (rep j)) = c • (x i *ᵥ v (rep i))
    rw [h1]
    generalize e i * a * e j = b at hb
    by_cases h0 : b = 0
    · exact ⟨0, by rw [h0, zero_mul, zero_mulVec, zero_smul]⟩
    have h2 : rep i = rep j := hr2 i j ⟨b, h0, hb⟩
    obtain ⟨c, hc, hc'⟩ := Bsc' (Bstar (hx i)) fun h => hx0 i (conjTranspose_eq_zero.1 h)
    rw [conjTranspose_conjTranspose] at hc'
    have h3 := Bmul (Bstar (hx i)) (Bmul hb (hx j))
    rw [← h2] at h3 ⊢
    obtain ⟨c', h4⟩ := Bsc h3
    have h5 : c • (b * x j) = c' • x i := by
      rw [← hb.2.1, mul_assoc, ← smul_mul_assoc, ← hc', mul_assoc, h4, mul_smul_comm, (hx i).2.2]
    refine ⟨c⁻¹ * c', ?_⟩
    rw [← smul_mulVec, mul_smul, ← h5, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma normalise {w : Fin d → ℂ} (hw : w ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ star (c • w) ⬝ᵥ (c • w) = 1 := by
  have h1 : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.2 hw
  obtain ⟨p, hp, h2⟩ : ∃ p : ℝ, 0 < p ∧ star w ⬝ᵥ w = p := by
    rw [Complex.lt_def] at h1
    exact ⟨_, h1.1, Complex.ext rfl h1.2.symm⟩
  have h3 : √p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨((√p)⁻¹ : ℝ), Complex.ofReal_ne_zero.2 (inv_ne_zero h3), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, h2, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne',
    Complex.ofReal_one]

lemma frame {e : Fin n → Mx d ℂ} (he : Proj e) (S : Set (Mx d ℂ)) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, aᴴ ∈ S)
    (hin : ∀ i, e i ∈ S) (hsc : ∀ a ∈ S, ∀ i, ∃ c : ℂ, e i * a * e i = c • e i) :
    ∃ V : Matrix (Fin d) (Fin n) ℂ, Vᴴ * V = 1 ∧ (∀ α : Fin n → ℂ, (∑ i, α i • e i) * V = V * diagonal α) ∧
      ∀ a ∈ S, a * V = V * (Vᴴ * a * V) := by
  obtain ⟨w₀, h0, h1, h2⟩ := lines he S hmul hstar hin hsc
  choose c hc hc' using fun j => normalise (h0 j)
  obtain ⟨w, g0, g1, g2⟩ : ∃ w : Fin n → Fin d → ℂ, (∀ j, star (w j) ⬝ᵥ w j = 1) ∧ (∀ j, e j *ᵥ w j = w j) ∧
      ∀ a ∈ S, ∀ i j, ∃ c : ℂ, (e i * a) *ᵥ w j = c • w i := by
    refine ⟨fun j => c j • w₀ j, hc', fun j => by rw [mulVec_smul, h1], fun a ha i j => ?_⟩
    obtain ⟨z, hz⟩ := h2 a ha i j
    refine ⟨c j * z * (c i)⁻¹, ?_⟩
    rw [mulVec_smul, hz, smul_smul, smul_smul, inv_mul_cancel_right₀ (hc i)]
  have g3 : ∀ i j, i ≠ j → e i *ᵥ w j = 0 := fun i j hij => by rw [← g1 j, mulVec_mulVec, he.orth i j hij, zero_mulVec]
  let V : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun p j => w j p
  have hV : Vᴴ * V = 1 := by
    ext i j
    show star (w i) ⬝ᵥ w j = _
    by_cases hij : i = j
    · rw [hij, g0, one_apply_eq]
    · rw [one_apply_ne hij, ← g1 i, star_mulVec, he.star, ← dotProduct_mulVec, g3 i j hij, dotProduct_zero]
  refine ⟨V, hV, fun α => ?_, fun a ha => ?_⟩
  · ext p j
    rw [mul_diagonal]
    show ((∑ i, α i • e i) *ᵥ w j) p = w j p * α j
    rw [sum_mulVec, Finset.sum_eq_single j (fun i _ hij => by rw [smul_mulVec, g3 i j hij, smul_zero]) (by simp), smul_mulVec, g1,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  · choose z hz using g2 a ha
    have h3 : a * V = V * Matrix.of z := by
      ext p j
      show (a *ᵥ w j) p = ∑ i, w i p * z i j
      rw [← one_mul a, ← he.sum, Finset.sum_mul, sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

lemma roots_sub {V : Matrix (Fin d) (Fin n) ℂ} (hV : Vᴴ * V = 1) {a : Mx d ℂ} {b : Mx n ℂ} (h : a * V = V * b) :
    b.charpoly.roots ⊆ a.charpoly.roots := by
  intro z hz
  rw [mem_roots (charpoly_monic _).ne_zero, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff] at hz ⊢
  obtain ⟨v, h0, hv⟩ := hz
  refine ⟨V *ᵥ v, fun h1 => h0 ?_, ?_⟩
  · rw [← one_mulVec v, ← hV, ← mulVec_mulVec, h1, mulVec_zero]
  · have : (scalar (Fin d) z - a) * V = V * (scalar (Fin n) z - b) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, h, scalar_apply, scalar_apply, ← smul_eq_diagonal_mul, ← smul_eq_mul_diagonal]
    rw [mulVec_mulVec, this, ← mulVec_mulVec, hv, mulVec_zero]

lemma enum (a : Multiset ℂ) (h : a.card = n) : ∃ α : Fin n → ℂ, Finset.univ.val.map α = a := by
  induction a using Quotient.inductionOn with
  | h l =>
    obtain rfl : l.length = n := h
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

end CountablyManyIrreducibleParameters

open CountablyManyIrreducibleParameters in
theorem fewEigenvalues_holds : CompactGroupFewEigenvalues := by
  intro n
  refine ⟨∑ k : Fin (n + 1), (k : ℕ) + 1, fun G _ _ _ _ d ρ y a hfew hcard hgen hy => ?_⟩
  obtain ⟨α, rfl⟩ := enum a hcard
  let R : G → Mx d ℂ := fun g => (ρ g).val
  have hcont : Continuous R := continuous_subtype_val.comp ρ.continuous
  have hmul : ∀ g h, R (g * h) = R g * R h := fun g h => congrArg Subtype.val (map_mul ρ g h)
  have hone : R 1 = 1 := congrArg Subtype.val (map_one ρ)
  have hinv : ∀ g, R g⁻¹ = (R g)ᴴ := fun g => congrArg Subtype.val (map_inv ρ g)
  have hpow : ∀ (g) (k : ℕ), R (g ^ k) = R g ^ k := fun g k => congrArg Subtype.val (map_pow ρ g k)
  have hl : ∀ g, (R g)ᴴ * R g = 1 := fun g => by rw [← hinv, ← hmul, inv_mul_cancel, hone]
  have hnormal : ∀ g, Commute (R g) (R g)ᴴ := fun g => by
    show _ = _
    rw [hl, ← hinv, ← hmul, mul_inv_cancel, hone]
  have hr : ∀ z, z ∈ (R y).charpoly.roots ↔ ∃ i, α i = z := by
    intro z
    have : z ∈ (eig ρ y).toFinset ↔ z ∈ (Finset.univ.val.map α).toFinset := by rw [hy]
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, Multiset.mem_map] at this
    exact this.trans ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_univ_val i, h⟩⟩
  have hα : Free (∑ k : Fin (n + 1), (k : ℕ) + 1) α := by
    refine ⟨fun i h0 => ?_, hgen n α rfl⟩
    have h1 := isRoot_of_mem_roots ((hr 0).2 ⟨i, h0⟩)
    rw [IsRoot, eval_charpoly, map_zero, zero_sub, det_neg] at h1
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (isUnit_det_of_left_inverse (hl y)).ne_zero h1
  have hinj : Function.Injective α := by
    intro i j hij
    have h1 : ∀ l, ∏ m, α m ^ (Pi.single l 1 : Fin n → ℕ) m = α l := fun l => by
      rw [Finset.prod_eq_single l (fun m _ hm => by rw [Pi.single_eq_of_ne hm, pow_zero]) (by simp), Pi.single_eq_same, pow_one]
    have h2 := hα.sep (D := 1) (Nat.le_add_left _ _) (m := Pi.single i 1) (m' := Pi.single j 1) (by simp) (by simp)
      (by rw [h1, h1, hij])
    by_contra hne
    have h3 := congrFun h2 i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h3
    exact one_ne_zero h3
  obtain ⟨e, he, hyk, hpoly⟩ := spectral (hnormal y) α hinj hr
  have hdep : ∀ g r, minor n r (R g) = 0 := fun g =>
    minor_zero (f := Lagrange.nodal (eig ρ g).toFinset id) Lagrange.nodal_ne_zero (Lagrange.natDegree_nodal.trans_le (hfew g))
      (kill (hnormal g) _ fun z hz => Lagrange.eval_nodal_at_node (v := id) (Multiset.mem_toFinset.2 hz))
  have hblock : ∀ g i, ∃ c : ℂ, e i * R g * e i = c • e i := fun g =>
    scalar_block hα (Nat.le_add_right _ _) he hyk (hl g) (fun k r => by rw [← hpow, ← hmul, hdep])
      fun l k r => by rw [← hpow, ← hpow, ← hinv, ← hmul, ← hmul, ← hmul, hdep]
  let S := Submodule.span ℂ (Set.range R)
  have hS : ∀ g, R g ∈ S := fun g => Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨V, hV, hdiag, hst⟩ := frame he (S : Set (Mx d ℂ))
    (fun a ha b hb => by
      have h1 := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
      exact ⟨g * h, hmul g h⟩)
    (fun a ha => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        rw [← hinv]
        exact hS _
      | zero => rw [conjTranspose_zero]; exact S.zero_mem
      | add x z _ _ hx hz => rw [conjTranspose_add]; exact S.add_mem hx hz
      | smul c x _ hx => rw [conjTranspose_smul]; exact S.smul_mem _ hx)
    (fun i => by
      obtain ⟨f, hf⟩ := hpoly i
      rw [hf, aeval_eq_sum_range]
      exact S.sum_mem fun k _ => S.smul_mem _ (hpow y k ▸ hS _))
    (fun a ha i => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        exact hblock g i
      | zero => exact ⟨0, by simp⟩
      | add x z _ _ hx hz =>
        obtain ⟨c, hc⟩ := hx
        obtain ⟨c', hc'⟩ := hz
        exact ⟨c + c', by rw [mul_add, add_mul, hc, hc', add_smul]⟩
      | smul c x _ hx =>
        obtain ⟨c', hc'⟩ := hx
        exact ⟨c * c', by rw [mul_smul_comm, smul_mul_assoc, hc', smul_smul]⟩)
  let T : G → Mx n ℂ := fun g => Vᴴ * R g * V
  have hT : ∀ g, R g * V = V * T g := fun g => hst _ (hS g)
  have tone : T 1 = 1 := by
    show Vᴴ * R 1 * V = 1
    rw [hone, Matrix.mul_one, hV]
  have tmul : ∀ g h, T (g * h) = T g * T h := fun g h => by
    show Vᴴ * R (g * h) * V = Vᴴ * R g * V * T h
    rw [Matrix.mul_assoc _ V, ← hT, hmul]
    simp only [Matrix.mul_assoc]
  have tinv : ∀ g, star (T g) = T g⁻¹ := fun g => by
    show (Vᴴ * R g * V)ᴴ = Vᴴ * R g⁻¹ * V
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hinv, Matrix.mul_assoc]
  have tmem : ∀ g, T g ∈ unitaryGroup (Fin n) ℂ := fun g => by
    rw [mem_unitaryGroup_iff, tinv, ← tmul, mul_inv_cancel, tone]
  have tcont : Continuous T := (continuous_const.matrix_mul hcont).matrix_mul continuous_const
  refine ⟨⟨⟨⟨fun g => ⟨T g, tmem g⟩, Subtype.ext tone⟩, fun g h => Subtype.ext (tmul g h)⟩, tcont.subtype_mk _⟩, ?_,
    fun g => roots_sub hV (hT g)⟩
  show (Vᴴ * R y * V).charpoly.roots = _
  have h1 := hyk 1
  simp only [pow_one] at h1
  rw [Matrix.mul_assoc, h1, hdiag, ← Matrix.mul_assoc, hV, Matrix.one_mul, charpoly_diagonal,
    ← roots_multiset_prod_X_sub_C (Finset.univ.val.map α), Multiset.map_map]
  rfl

end UnramifiedPlaces.PotentialAutomorphy
