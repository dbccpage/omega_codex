import Gln.AnabelianGeometry.SectionConjecture.GaussValuation.IndependentResidues

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.GaussValuationExtension
open scoped Classical IntermediateField
open Module Polynomial

variable {Ω κ L : Type} [Field Ω] [Field κ] [Field L] [Algebra Ω L] {ρ : Red Ω κ} {t : L}

def Prim (O : ValuationSubring Ω) (p : Polynomial Ω) : Prop := (∀ m, p.coeff m ∈ O) ∧ ∃ m, p.coeff m = 1

lemma exists_prim (O : ValuationSubring Ω) {p : Polynomial Ω} (hp : p ≠ 0) : ∃ (a : Ω) (q : Polynomial Ω), a ≠ 0 ∧ Prim O q ∧ p = a • q := by
  obtain ⟨s, hs, hm⟩ := exists_max O p.coeff (p.support.finite_toSet.subset fun m hm => by simpa using hm)
    ⟨_, leadingCoeff_ne_zero.2 hp⟩
  exact ⟨p.coeff s, (p.coeff s)⁻¹ • p, hs, ⟨fun m => by simpa using hm m, s, by simp [hs]⟩, by simp [smul_smul, hs]⟩

lemma normal (O : ValuationSubring Ω) {x : L} (hx : x ∈ Ω⟮t⟯) :
    ∃ (a : Ω) (p q : Polynomial Ω), Prim O p ∧ Prim O q ∧ x = algebraMap Ω L a * (aeval t p * (aeval t q)⁻¹) := by
  by_cases h0 : x = 0
  · have : Prim O 1 := ⟨fun m => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _], 0, by simp⟩
    exact ⟨0, 1, 1, this, this, by simp [h0]⟩
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hx
  obtain ⟨a, p', ha, hp', rfl⟩ := exists_prim O (p := p) (by rintro rfl; simp at h0)
  obtain ⟨b, q', hb, hq', rfl⟩ := exists_prim O (p := q) (by rintro rfl; simp at h0)
  refine ⟨a / b, p', q', hp', hq', ?_⟩
  rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, map_div₀]
  ring

section one
variable {L' : Type} [Field L'] [Algebra κ L'] {R : Red L L'} {t' : L'} (h : R.Const ρ t t')
include h

lemma const_mem {a : Ω} : algebraMap Ω L a ∈ R.W ↔ a ∈ ρ.W := by rw [← h.above.1]; rfl

lemma const_nu {a : Ω} : algebraMap Ω L a ∈ R.W.nonunits ↔ a ∈ ρ.W.nonunits := by rw [← h.above.1, nu_comap]

lemma poly_sends {p : Polynomial Ω} (hp : ∀ m, p.coeff m ∈ ρ.W) :
    ∃ p' : κ[X], (∀ m, ρ.Sends (p.coeff m) (p'.coeff m)) ∧ R.Sends (aeval t p) (aeval t' p') := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := ρ.W.subtype) p).1 ((lifts_iff_coeff_lifts p).2 fun m => ⟨⟨_, hp m⟩, rfl⟩)
  have h1 : ∀ m, ρ.Sends ((q.map ρ.W.subtype).coeff m) ((q.map ρ.r).coeff m) := fun m => by
    rw [coeff_map, coeff_map]; exact ⟨(q.coeff m).2, rfl⟩
  refine ⟨q.map ρ.r, h1, ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  refine s_sum _ fun m _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  exact s_mul (h.above.2 _ _ (h1 m)) (s_pow h.sends m)

lemma prim_sends {p : Polynomial Ω} (hp : Prim ρ.W p) : ∃ y ∈ κ⟮t'⟯, y ≠ 0 ∧ R.Sends (aeval t p) y := by
  obtain ⟨p', h1, h2⟩ := poly_sends h hp.1
  refine ⟨_, (IntermediateField.mem_adjoin_simple_iff _ _).2 ⟨p', 1, by simp⟩, fun h0 => ?_, h2⟩
  obtain ⟨m, hm⟩ := hp.2
  have h3 := h1 m
  rw [hm, transcendental_iff.1 h.transcendental _ h0, coeff_zero] at h3
  exact one_ne_zero (s_unique s_one h3)

lemma frac_sends {p q : Polynomial Ω} (hp : Prim ρ.W p) (hq : Prim ρ.W q) :
    ∃ y ∈ κ⟮t'⟯, y ≠ 0 ∧ R.Sends (aeval t p * (aeval t q)⁻¹) y := by
  obtain ⟨y, h1, h2, h3⟩ := prim_sends h hp
  obtain ⟨z, h4, h5, h6⟩ := prim_sends h hq
  exact ⟨y * z⁻¹, mul_mem h1 (IntermediateField.inv_mem _ h4), mul_ne_zero h2 (inv_ne_zero h5), s_mul h3 (s_inv h6 h5)⟩

omit h in
lemma val_one {x : L} {y : L'} (hx : R.Sends x y) (hy : y ≠ 0) : R.W.valuation x = 1 :=
  le_antisymm ((R.W.valuation_le_one_iff _).2 hx.1) (not_lt.1 fun h => hy ((s_nu_iff hx).1 h))

lemma mul_mem_iff {a : Ω} {x : L} {y : L'} (hx : R.Sends x y) (hy : y ≠ 0) : algebraMap Ω L a * x ∈ R.W ↔ a ∈ ρ.W := by
  rw [← const_mem h, ← R.W.valuation_le_one_iff, ← R.W.valuation_le_one_iff, map_mul, val_one hx hy, mul_one]

lemma mul_nu_iff {a : Ω} {x : L} {y : L'} (hx : R.Sends x y) (hy : y ≠ 0) :
    algebraMap Ω L a * x ∈ R.W.nonunits ↔ a ∈ ρ.W.nonunits := by
  rw [← const_nu h, R.W.mem_nonunits_iff, R.W.mem_nonunits_iff, map_mul, val_one hx hy, mul_one]

lemma coeff_mem {p : Polynomial Ω} (hp : aeval t p ∈ R.W) (m : ℕ) : p.coeff m ∈ ρ.W := by
  by_cases h0 : p = 0
  · simp [h0]
  obtain ⟨a, q, -, hq, rfl⟩ := exists_prim ρ.W h0
  obtain ⟨y, -, h2, h3⟩ := prim_sends h hq
  rw [map_smul, Algebra.smul_def, mul_mem_iff h h3 h2] at hp
  exact mul_mem hp (hq.1 m)

lemma coeff_nu {p : Polynomial Ω} (hp : aeval t p ∈ R.W.nonunits) (m : ℕ) : p.coeff m ∈ ρ.W.nonunits := by
  by_cases h0 : p = 0
  · simp [h0]
  obtain ⟨a, q, -, hq, rfl⟩ := exists_prim ρ.W h0
  obtain ⟨y, -, h2, h3⟩ := prim_sends h hq
  rw [map_smul, Algebra.smul_def, mul_nu_iff h h3 h2] at hp
  exact nu_mul _ hp (hq.1 m)

lemma gauss {L'' : Type} [Field L''] [Algebra κ L''] {S : Red L L''} {t'' : L''} (h' : S.Const ρ t t'') :
    R.W.comap (algebraMap Ω⟮t⟯ L) = S.W.comap (algebraMap Ω⟮t⟯ L) := by
  ext x
  obtain ⟨a, p, q, hp, hq, hx⟩ := normal ρ.W x.2
  obtain ⟨y, -, h1, h2⟩ := frac_sends h hp hq
  obtain ⟨z, -, h3, h4⟩ := frac_sends h' hp hq
  change x.1 ∈ R.W ↔ x.1 ∈ S.W
  rw [hx, mul_mem_iff h h2 h1, mul_mem_iff h' h4 h3]

lemma residue (x : Ω⟮t⟯) (hx : x ∈ R.W.comap (algebraMap Ω⟮t⟯ L)) :
    ∃ x' : κ⟮t'⟯, R.Sends (algebraMap Ω⟮t⟯ L x) (algebraMap _ _ x') := by
  obtain ⟨a, p, q, hp, hq, hx'⟩ := normal ρ.W x.2
  obtain ⟨y, h0, h1, h2⟩ := frac_sends h hp hq
  change x.1 ∈ R.W at hx
  rw [hx', mul_mem_iff h h2 h1] at hx
  obtain ⟨a', ha'⟩ := s_of_mem hx
  refine ⟨⟨_, mul_mem (algebraMap_mem _ a') h0⟩, ?_⟩
  change R.Sends x.1 _
  rw [hx']
  exact s_mul (h.above.2 _ _ ha') h2

lemma pow_mem (m : ℕ) : IntermediateField.AdjoinSimple.gen Ω t ^ m ∈ R.W.comap (algebraMap Ω⟮t⟯ L) :=
  _root_.pow_mem (show IntermediateField.AdjoinSimple.gen Ω t ∈ R.W.comap (algebraMap Ω⟮t⟯ L) from h.sends.1) m

lemma pow_inj (m n : ℕ) (hmn : IntermediateField.AdjoinSimple.gen Ω t ^ m - IntermediateField.AdjoinSimple.gen Ω t ^ n ∈
    (R.W.comap (algebraMap Ω⟮t⟯ L)).nonunits) : m = n := by
  rw [nu_comap, map_sub, map_pow, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen] at hmn
  have := coeff_nu h (p := X ^ m - X ^ n) (by simpa using hmn) m
  by_contra hne
  simp [coeff_X_pow, hne, one_not_nu] at this

lemma scale [IsAlgClosed Ω] [FiniteDimensional Ω⟮t⟯ L] {y : L} (hy : y ≠ 0) :
    ∃ (a : Ω) (y' : L'), y' ≠ 0 ∧ R.Sends (algebraMap Ω L a * y) y' := by
  obtain ⟨n, c, hn, hv⟩ := torsion (K := Ω⟮t⟯) R.W (Algebra.IsAlgebraic.isAlgebraic y) hy
  obtain ⟨a, p, q, hp, hq, hc⟩ := normal ρ.W c.2
  obtain ⟨z, -, h1, h2⟩ := frac_sends h hp hq
  obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  change R.W.valuation (c.1 * _) = 1 at hv
  rw [hc, mul_right_comm, map_mul, val_one h2 h1, mul_one, map_pow, ← mul_pow, map_pow,
    pow_eq_one_iff_of_nonneg zero_le hn.ne'] at hv
  obtain ⟨y', hy'⟩ := s_of_mem ((R.W.valuation_le_one_iff _).1 hv.le)
  exact ⟨α, y', fun h0 => absurd ((s_nu_iff hy').2 h0) (by rw [R.W.mem_nonunits_iff, hv]; exact lt_irrefl _), hy'⟩

lemma finite [FiniteDimensional Ω⟮t⟯ L] : FiniteDimensional κ⟮t'⟯ L' := by
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (rank_le (n := finrank Ω⟮t⟯ L) fun s hs => ?_) Cardinal.natCast_lt_aleph0
  obtain ⟨b, hb⟩ := exists_ortho (ι := Unit) _ (fun _ => L') (fun _ => R) (fun _ => κ⟮t'⟯) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ => h.onto) (fun _ => residue h) _ (pow_mem h) (pow_inj h) (fun _ => s) _ fun _ => hs
  simpa using hb.linearIndependent.fintype_card_le_finrank

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma integral (ht : Transcendental Ω t) {y : L} (h1 : IsIntegral (Algebra.adjoin Ω {t}) y)
    (h2 : IsIntegral (R.W.comap (algebraMap Ω⟮t⟯ L)) y) :
    IsIntegral (Subring.closure (insert t (algebraMap Ω L '' ρ.W))) y := by
  have : IsIntegrallyClosed (Algebra.adjoin Ω {t}) := .of_equiv (Polynomial.algEquivOfTranscendental Ω t ht).toRingEquiv
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' Ω⟮t⟯ h1
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' Ω⟮t⟯ h2
  set S := Subring.closure (insert t (algebraMap Ω L '' ρ.W))
  have hm : ((minpoly Ω⟮t⟯ y).map (algebraMap Ω⟮t⟯ L)).Monic := (minpoly.monic h2.tower_top).map _
  obtain ⟨q, hq, -, hq'⟩ := lifts_and_degree_eq_and_monic (f := algebraMap S L) ((lifts_iff_coeff_lifts _).2 fun m => by
    rw [coeff_map]
    have m1 : algebraMap Ω⟮t⟯ L ((minpoly Ω⟮t⟯ y).coeff m) ∈ Algebra.adjoin Ω {t} := by
      rw [e1, coeff_map]; exact ((minpoly (Algebra.adjoin Ω {t}) y).coeff m).2
    have m2 : algebraMap Ω⟮t⟯ L ((minpoly Ω⟮t⟯ y).coeff m) ∈ R.W := by
      rw [e2, coeff_map]; exact ((minpoly (R.W.comap (algebraMap Ω⟮t⟯ L)) y).coeff m).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at m1
    obtain ⟨p, hp⟩ := m1
    rw [← hp] at m2 ⊢
    refine ⟨⟨aeval t p, ?_⟩, rfl⟩
    rw [aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subring.subset_closure (Or.inr ⟨_, coeff_mem h m2 n, rfl⟩))
      (_root_.pow_mem (Subring.subset_closure (Set.mem_insert _ _)) n)) hm
  exact ⟨q, hq', by rw [← eval_map, hq, eval_map, ← aeval_def, minpoly.aeval]⟩

lemma common {σ : Type} [Fintype σ] (x : σ → Ω⟮t⟯) :
    ∃ D : Ω⟮t⟯, R.W.valuation D.1 = 1 ∧ ∀ s, ∃ P : Polynomial Ω, x s = D * aeval (IntermediateField.AdjoinSimple.gen Ω t) P := by
  choose a p q hp hq hx using fun s => normal ρ.W (x s).2
  choose y _ hy hy' using fun s => prim_sends h (hq s)
  have hv := fun s => val_one (hy' s) (hy s)
  have h0 : ∀ s, aeval t (q s) ≠ 0 := fun s h0 => by simpa [h0] using hv s
  refine ⟨(aeval (IntermediateField.AdjoinSimple.gen Ω t) (∏ s, q s))⁻¹, ?_, fun s =>
    ⟨C (a s) * p s * ∏ l ∈ Finset.univ.erase s, q l, (algebraMap Ω⟮t⟯ L).injective ?_⟩⟩
  · rw [← IntermediateField.algebraMap_apply, map_inv₀, ← aeval_algebraMap_apply]
    simp [map_prod, hv]
  · rw [map_mul, map_inv₀, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    refine (hx s).trans ?_
    have : aeval t (∏ l ∈ Finset.univ.erase s, q l) ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => h0 l
    have := h0 s
    simp only [map_mul, aeval_C]
    field_simp

lemma basis [FiniteDimensional Ω⟮t⟯ L] {ι Λ : Type} [Fintype Λ] {W : ι → ValuationSubring L} {b : Λ → L}
    (hb : Ortho (R.W.comap (algebraMap Ω⟮t⟯ L)) W b) (hcard : Fintype.card Λ = finrank Ω⟮t⟯ L)
    (U : Submodule Ω L) [FiniteDimensional Ω U] : ∃ u : Fin (finrank Ω U) → U, (∀ j i, (u j).1 ∈ W i) ∧
      ∀ a : Fin (finrank Ω U) → Ω, (∀ j, a j ∈ ρ.W) → (∀ i, (∑ j, a j • u j).1 ∈ (W i).nonunits) → ∀ j, a j ∈ ρ.W.nonunits := by
  set g := IntermediateField.AdjoinSimple.gen Ω t with hg
  let e := finBasis Ω U
  choose c hc using fun j => hb.span hcard (e j).1
  obtain ⟨D, hD, hP⟩ := common h fun s : Fin (finrank Ω U) × Λ => c s.1 s.2
  choose P hP using hP
  let θ : U →ₗ[Ω] Λ → Polynomial Ω := e.constr Ω fun j l => P (j, l)
  let Ψ : (Λ → Polynomial Ω) →ₗ[Ω] L :=
    { toFun := fun Q => ∑ l, (D * aeval g (Q l)) • b l
      map_add' := fun _ _ => by simp only [Pi.add_apply, map_add, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, map_smul, mul_smul_comm, smul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hθ : ∀ x : U, ∑ l, (D * aeval g (θ x l)) • b l = x := fun x =>
    LinearMap.congr_fun (e.ext (f₁ := Ψ ∘ₗ θ) (f₂ := U.subtype) fun j => by
      rw [LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply, ← hc j]
      exact Finset.sum_congr rfl fun l _ => by rw [hP (j, l)]) x
  have hv : ∀ Q : Polynomial Ω, R.W.valuation (algebraMap Ω⟮t⟯ L (D * aeval g Q)) = R.W.valuation (aeval t Q) := fun Q => by
    rw [map_mul, map_mul, ← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
      IntermediateField.algebraMap_apply, hD, one_mul]
  obtain ⟨u, -, h1, h2⟩ := echelon ρ.W (fun s : Λ × ℕ => lcoeff Ω s.2 ∘ₗ LinearMap.proj s.1 ∘ₗ θ)
    (fun x => (Set.finite_iUnion fun l => (θ x l).support.finite_toSet.image (Prod.mk l)).subset fun s hs =>
      Set.mem_iUnion.2 ⟨s.1, s.2, mem_support_iff.2 hs, rfl⟩)
    (fun x hx => by
      by_contra hn
      push Not at hn
      have : ∀ l, θ x l = 0 := fun l => Polynomial.ext fun m => hn (l, m)
      exact hx (Subtype.ext (by simpa [this] using (hθ x).symm))) (finrank Ω U) ⊤ (by simp)
  refine ⟨u, fun j i => ?_, fun a ha hs => h2 a ha fun s => coeff_nu h ?_ s.2⟩
  · rw [← hθ]
    refine hb.sum_mem (fun l => ?_) i
    rw [ValuationSubring.mem_comap, ← R.W.valuation_le_one_iff, hv, R.W.valuation_le_one_iff]
    exact (poly_sends h (p := θ (u j) l) fun m => h1 j (l, m)).choose_spec.2.1
  · rw [← hθ] at hs
    have := hb.coeff_nu hs s.1
    rwa [nu_comap, R.W.mem_nonunits_iff, hv] at this
end one

end GaussValuationExtension

open GaussValuationExtension Module in
open scoped IntermediateField in
theorem i0 : I0 := by
  intro Ω κ L _ _ _ _ _ ρ t r L' _ _ R t' hL ht h hW
  have := finite_of_isCurve hL ht
  have := fun i => finite (h i)
  have hb : ∀ i, ∃ b : (Σ i, Fin (finrank κ⟮t' i⟯ (L' i))) → L,
      Ortho ((R i).W.comap (algebraMap Ω⟮t⟯ L)) (fun i => (R i).W) b := fun i =>
    exists_ortho _ L' R (fun j => κ⟮t' j⟯) (fun j => gauss (h j) (h i)) hW (fun j => (h j).onto)
      (fun j a ha => residue (h j) a (gauss (h i) (h j) ▸ ha)) _ (GaussValuationExtension.pow_mem (h i)) (pow_inj (h i)) _ _
      fun j => (finBasis κ⟮t' j⟯ (L' j)).linearIndependent
  choose b hb using hb
  have hc : Fintype.card (Σ i, Fin (finrank κ⟮t' i⟯ (L' i))) = ∑ i, finrank κ⟮t' i⟯ (L' i) := by simp
  have hne : ∑ i, finrank κ⟮t' i⟯ (L' i) = finrank Ω⟮t⟯ L → Nonempty (Fin r) := fun he => by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [Fintype.sum_empty] at he
    exact finrank_pos.ne he
  refine ⟨fun i => ⟨⟨⟨t' i, (h i).transcendental, this i⟩, fun a ha => ?_⟩, this i⟩, fun i y hy => scale (h i) hy, ?_,
    fun i j => gauss (h i) (h j),
    fun he i W hWi => (hb i).all (hc.trans he) hW _ (GaussValuationExtension.pow_mem (h i)) (pow_inj (h i)) W hWi,
    fun he y hy hy' => ?_, fun he U _ => ?_⟩
  · have := isAlgClosed (h i).onto₀
    exact minpoly.mem_range_of_degree_eq_one κ a
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible ha.isIntegral))
  · rcases isEmpty_or_nonempty (Fin r) with _ | ⟨⟨i⟩⟩
    · simp
    · exact hc ▸ (hb i).linearIndependent.fintype_card_le_finrank
  · obtain ⟨i⟩ := hne he
    exact integral (h i) ht hy ((hb i).isIntegral (hc.trans he) hy')
  · obtain ⟨i⟩ := hne he
    obtain ⟨u, h1, h2⟩ := basis (h i) (hb i) (hc.trans he) U
    choose u' hu' using fun j l => s_of_mem (h1 j l)
    refine ⟨u, u', Fintype.linearIndependent_iff.2 fun a' ha' j => ?_, hu'⟩
    choose a ha using fun j => s_onto (h i).onto₀ (a' j)
    refine (s_nu_iff (ha j)).1 (h2 a (fun j => (ha j).1) (fun l => ?_) j)
    have h3 : (R l).Sends (∑ j, a j • (u j).1) (∑ j, a' j • u' j l) := s_sum _ fun j _ => by
      rw [Algebra.smul_def, Algebra.smul_def]; exact s_mul ((h l).above.2 _ _ (ha j)) (hu' j l)
    have h4 := (s_nu_iff h3).2 (by simpa using congrFun ha' l)
    simpa using h4

end SectionsAndComplements.FunctionField₂
