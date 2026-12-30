import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.G.MkValues
open IsLocalRing

structure Hull (p : ℕ) {P : Type} [CommRing P] (q : Ideal P) where
  O : Type
  [commRing : CommRing O]
  [isDomain : IsDomain O]
  [valuationRing : ValuationRing O]
  f : P →+* O
  isUnit : ∀ x, IsUnit (f x) ↔ x ∉ q
  ne_zero : (p : O) ≠ 0
  dvd_pow : ∀ x : O, x ≠ 0 → ∃ k : ℕ, x ∣ (p : O) ^ k
  splits : ∀ g : Polynomial O, g.Monic → g.Splits
attribute [instance] Hull.commRing Hull.isDomain Hull.valuationRing

section
open Polynomial
variable {O B : Type} [CommRing O] [CommRing B]

theorem splits_of_closed [IsDomain O] [IsIntegrallyClosed O] (K : Type) [Field K] [IsAlgClosed K] [Algebra O K] [IsFractionRing O K]
    (g : O[X]) (h : g.Monic) : g.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective O K) (IsAlgClosed.splits _) fun _ ha =>
    IsIntegrallyClosed.isIntegral_iff.1 ⟨g, h, (eval_map _ _).symm.trans (isRoot_of_mem_roots ha)⟩

theorem splits_of_surjective (f : O →+* B) (hf : Function.Surjective f) (H : ∀ g : O[X], g.Monic → g.Splits) (g : B[X]) (h : g.Monic) :
    g.Splits := by
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((mem_lifts _).2 (map_surjective f hf g)) h
  exact (H q hq).map f

theorem isAlgClosed_frac [IsDomain O] (H : ∀ g : O[X], g.Monic → g.Splits) (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] :
    IsAlgClosed K := by
  refine ⟨fun g => .of_splits_map (algebraMap K (AlgebraicClosure K)) (IsAlgClosed.splits _) fun a _ => ?_⟩
  obtain ⟨y, hy, q, hq, e⟩ := ((IsFractionRing.isAlgebraic_iff O K _).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  have ne := (hq.map (algebraMap O (AlgebraicClosure K))).ne_zero
  have := (mem_roots ne).2 ((eval_map _ _).trans e)
  rw [(H q hq).roots_map_of_ne_zero ne] at this
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 this
  refine ⟨algebraMap O K z / algebraMap O K y, ?_⟩
  rw [map_div₀, div_eq_iff (by simpa using hy), ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hz, Algebra.smul_def, mul_comm]

theorem exists_closed (L : Type) [CommRing L] [IsDomain L] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (i : L →+* K), Function.Injective i :=
  let j := algebraMap (FractionRing L) (AlgebraicClosure (FractionRing L))
  ⟨AlgebraicClosure (FractionRing L), inferInstance, inferInstance, j.comp (algebraMap L _), j.injective.comp (IsFractionRing.injective L (FractionRing L))⟩

theorem nonempty_hull {p : ℕ} {P : Type} [CommRing P] [IsDomain P] (q : Ideal P) [q.IsPrime] (hp : (p : P) ∈ q) (h0 : (p : P) ≠ 0) :
    Nonempty (Hull p q) := by
  obtain ⟨O, _, _, _, f, hf, n0, H⟩ : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O) (f : P →+* O),
      (∀ x, IsUnit (f x) ↔ x ∉ q) ∧ (p : O) ≠ 0 ∧ ∀ g : O[X], g.Monic → g.Splits := by
    let L := Localization.AtPrime q
    obtain ⟨K, _, _, i, hi⟩ := exists_closed L
    obtain ⟨O, h, hl⟩ := exists_factor_valuationRing i
    refine ⟨O, inferInstance, inferInstance, inferInstance, (i.codRestrict O.toSubring h).comp (algebraMap P L),
      fun x => (isUnit_map_iff (i.codRestrict O.toSubring h) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff L q x),
      fun e => h0 (IsLocalization.injective L q.primeCompl_le_nonZeroDivisors (hi ?_)), splits_of_closed K⟩
    simpa using congrArg (algebraMap O K) e
  let I : Ideal O := ⨅ k : ℕ, Ideal.span {(p : O) ^ k}
  have mI : ∀ x, x ∉ I ↔ ∃ k : ℕ, x ∣ (p : O) ^ k := fun x => by
    simp only [I, Ideal.mem_iInf, Ideal.mem_span_singleton, not_forall]
    refine ⟨fun ⟨k, h⟩ => ⟨k, (ValuationRing.dvd_total _ _).resolve_left h⟩, fun ⟨k, h⟩ => ⟨k + 1, fun h' => ?_⟩⟩
    have := (pow_dvd_pow_iff n0 fun u => (hf p).1 (by simpa using u) hp).1 (h'.trans h)
    omega
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 ((mI 1).2 ⟨0, one_dvd _⟩), fun {x y} h => by
    by_contra! n
    obtain ⟨a, ha⟩ := (mI x).1 n.1
    obtain ⟨b, hb⟩ := (mI y).1 n.2
    exact (mI _).2 ⟨a + b, by rw [pow_add]; exact mul_dvd_mul ha hb⟩ h⟩
  have s := Ideal.Quotient.mk_surjective (I := I)
  have := s.valuationRing
  have := IsLocalHom.of_surjective _ s
  refine ⟨⟨O ⧸ I, (Ideal.Quotient.mk I).comp f, fun x => (isUnit_map_iff (Ideal.Quotient.mk I) _).trans (hf x),
    fun e => (mI p).2 ⟨1, by simp⟩ (Ideal.Quotient.eq_zero_iff_mem.1 e), s.forall.2 fun x hx => ?_, splits_of_surjective _ s H⟩⟩
  exact ((mI x).1 fun h => hx (Ideal.Quotient.eq_zero_iff_mem.2 h)).imp fun k h => by simpa using _root_.map_dvd (Ideal.Quotient.mk I) h
end

open MvPowerSeries

theorem exists_flatten (σ ι R : Type) [CommRing R] : ∃ F : MvPowerSeries σ (MvPowerSeries ι R) →+* MvPowerSeries (σ ⊕ ι) R,
    (∀ g, F (C g) = rename (Function.Embedding.inr : ι ↪ σ ⊕ ι) g) ∧
    (∀ i, F (X i) = X (.inl i)) ∧ ∀ (P : R → Prop) f, (∀ n, P (coeff n (F f))) ↔ ∀ a b, P (coeff b (coeff a f)) := by
  classical
  let E : (σ ⊕ ι →₀ ℕ) ≃+ (σ →₀ ℕ) × (ι →₀ ℕ) := Finsupp.sumFinsuppAddEquivProdFinsupp
  have hE : ∀ b, E (Finsupp.embDomain .inr b) = (0, b) := fun b => Prod.ext
    (Finsupp.ext fun x => Finsupp.embDomain_notin_range _ _ (Sum.inl x) (by simp))
    (Finsupp.ext fun x => Finsupp.embDomain_apply_self (Function.Embedding.inr (α := σ)) b x)
  have hX : ∀ i, E (.single (.inl i) 1) = (.single i 1, 0) := fun i => Prod.ext
    (Finsupp.ext fun x => (Finsupp.fst_sumFinsuppAddEquivProdFinsupp _ x).trans (by simp [Finsupp.single_apply]))
    (Finsupp.ext fun x => (Finsupp.snd_sumFinsuppAddEquivProdFinsupp _ x).trans (by simp))
  clear_value E
  obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries σ (MvPowerSeries ι R) → MvPowerSeries (σ ⊕ ι) R,
    ∀ f n, coeff n (F f) = coeff (E n).2 (coeff (E n).1 f) := ⟨fun f n => coeff (E n).2 (coeff (E n).1 f), fun _ _ => rfl⟩
  have hC : ∀ g, F (C g) = rename (Function.Embedding.inr : ι ↪ σ ⊕ ι) g := fun g => ext fun n => by
    rw [hF, coeff_C]
    split_ifs with h
    · rw [← coeff_embDomain_rename (Function.Embedding.inr (α := σ)), E.injective ((hE (E n).2).trans (Prod.ext h.symm rfl))]
    · rw [map_zero, coeff_rename_eq_zero]
      rintro ⟨b, rfl⟩
      exact h (by rw [← Finsupp.embDomain_eq_mapDomain, hE])
  refine ⟨RingHom.mk' ⟨⟨F, by simpa only [map_one] using hC 1⟩, fun f g => ext fun n => ?_⟩ fun f g => ext fun n => by simp [hF], hC,
    fun i => ext fun n => ?_, fun P f => ?_⟩
  · simp only [hF, coeff_mul, map_sum, ← Finset.sum_product']
    refine (Finset.sum_equiv ((E.toEquiv.prodCongr E.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)) (fun x => ?_) fun _ _ => rfl).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← E.injective.eq_iff, map_add, Prod.ext_iff]
    simp
  · have : n = .single (.inl i) 1 ↔ (E n).1 = .single i 1 ∧ (E n).2 = 0 := by rw [← E.injective.eq_iff, hX, Prod.ext_iff]
    change coeff n (F _) = _
    by_cases h : (E n).1 = .single i 1 <;> simp [hF, coeff_X, this, h, coeff_one]
  · change (∀ n, P (coeff n (F f))) ↔ _
    simp only [hF]
    exact ⟨fun h a b => by simpa using h (E.symm (a, b)), fun h n => h _ _⟩

section
variable {p : ℕ} {Λ O₀ O : Type} [CommRing Λ] [CommRing O₀] [CommRing O] [Algebra Λ O₀] [Algebra Λ O] (f : MvPowerSeries ℝ O₀ →ₐ[Λ] O)
  {ι ι' : Type}

def emb (B : Subalgebra Λ O₀) (e : ι ↪ ℝ) : MvPowerSeries ι B →ₐ[Λ] O :=
  f.comp (((rename e).restrictScalars Λ).comp (mapAlgHom B.val))

theorem emb_apply (B : Subalgebra Λ O₀) (e : ι ↪ ℝ) (g) : emb f B e g = f (rename e (map B.val.toRingHom g)) := rfl
theorem emb_C (B : Subalgebra Λ O₀) (e : ι ↪ ℝ) (b) : emb f B e (C b) = f (C (b : O₀)) := by simp [emb_apply]
theorem emb_rename (B : Subalgebra Λ O₀) (u : ι ↪ ι') (e : ι' ↪ ℝ) (g) : emb f B e (rename u g) = emb f B (u.trans e) g := by
  rw [emb_apply, ← rename_map, rename_rename]; rfl

theorem range_mono {B B' : Subalgebra Λ O₀} (h : B ≤ B') (e : ι ↪ ℝ) {s : Set ℝ} (hs : ∀ i, e i ∈ s) :
    (emb f B e).range ≤ (emb f B' (.subtype (· ∈ s))).range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨rename (e.codRestrict s hs) (map (Subalgebra.inclusion h).toRingHom g), emb_rename f B' _ _ _⟩

theorem dvd_emb [IsDomain O₀] [ValuationRing O₀] (hf : ∀ g n, IsUnit (coeff n g) → IsUnit (f g)) (B : Subalgebra Λ O₀) [IsNoetherianRing B]
    (e : ι ↪ ℝ) (x : O) (g) : x ∣ emb f B e g ↔ ∀ n, x ∣ f (C ((coeff n g : B) : O₀)) := by
  obtain ⟨a, ha⟩ := IsBezout.isPrincipal_of_FG _ (Ideal.FG.map (IsNoetherian.noetherian (Ideal.span (Set.range fun n => coeff n g))) B.val.toRingHom)
  have key : ∀ J : Ideal O₀, a ∈ J ↔ ∀ n, ((coeff n g : B) : O₀) ∈ J := fun J => by
    rw [← Submodule.span_singleton_le_iff_mem, ← ha, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]; rfl
  have k1 := fun y => key (Ideal.span {y})
  have k2 : x ∣ f (C a) ↔ ∀ n, x ∣ f (C ((coeff n g : B) : O₀)) := by
    simpa [Ideal.mem_span_singleton] using key ((Ideal.span {x}).comap (f.toRingHom.comp C))
  simp only [Ideal.mem_span_singleton] at k1
  obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries ι O₀, ∀ n, ((coeff n g : B) : O₀) = a * coeff n b := Classical.axiomOfChoice ((k1 a).1 dvd_rfl)
  rw [← k2, emb_apply, show map B.val.toRingHom g = C a * b from ext fun n => by simpa using hb n, map_mul, rename_C, map_mul]
  by_cases h : a = 0
  · simp [h]
  obtain ⟨n, hn⟩ : ∃ n, IsUnit (coeff n b) := by
    by_contra! c
    obtain ⟨z, hz, e⟩ := Ideal.mem_span_singleton_mul.1 ((key (Ideal.span {a} * maximalIdeal O₀)).2 fun n =>
      Ideal.mem_span_singleton_mul.2 ⟨_, c n, (hb n).symm⟩)
    exact hz ((mul_eq_left₀ h).1 e ▸ isUnit_one)
  exact (hf _ (n.embDomain e) (by rwa [coeff_embDomain_rename])).dvd_mul_right

def Small (R : Subalgebra Λ O) : Prop :=
  ∃ (B : Subalgebra Λ O₀) (ι : Type) (e : ι ↪ ℝ), Module.Finite Λ B ∧ Finite ι ∧ R = (emb f B e).range

variable [IsNoetherianRing Λ] [IsDomain O₀] {f} {R : Subalgebra Λ O}

theorem Small.isCompleteNoetherianLocal_of_small [Nontrivial O] [IsLocalRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [IsAlgClosed (ResidueField Λ)] (h : Small f R) :
    CA.IsCNL R ∧ IsLocalHom (algebraMap Λ R) ∧ ∀ x : R, ∃ a, ¬ IsUnit (x - algebraMap Λ R a) := by
  obtain ⟨B, ι, e, hB, _, rfl⟩ := h
  have fin := RingHom.finite_algebraMap.2 hB
  have := CA.isCNL_of_finite_of_isDomain _ fin
  obtain ⟨_, bij⟩ := CA.residue_bijective (algebraMap Λ B) ((RingHom.Finite.of_surjective _ residue_surjective).comp fin)
  have s := (emb f B e).rangeRestrict_surjective
  generalize (emb f B e).rangeRestrict = r at s
  have := IsLocalHom.of_surjective r.toRingHom s
  have u : ∀ g, IsUnit (r g) → IsUnit (constantCoeff g) := fun g h => (isUnit_of_map_unit r.toRingHom g h).map _
  refine ⟨CA.isCNL_of_surjective_of_nontrivial r.toRingHom s, ⟨fun a h => ?_⟩, s.forall.2 fun g => ?_⟩
  · simpa [MvPowerSeries.algebraMap_apply] using u (algebraMap Λ _ a) (by rwa [r.commutes])
  · obtain ⟨a, ha⟩ := (bij.2.comp residue_surjective) (residue B (constantCoeff g))
    refine ⟨a, fun h => (Ideal.Quotient.eq.1 ha.symm : constantCoeff g - algebraMap Λ B a ∈ maximalIdeal B) ?_⟩
    simpa [MvPowerSeries.algebraMap_apply] using u (g - algebraMap Λ _ a) (by rwa [map_sub, r.commutes])

theorem exists_new (σ : Type) [Finite σ] [Finite ι] (e : ι ↪ ℝ) : ∃ e' : σ ⊕ ι ↪ ℝ, Function.Embedding.inr.trans e' = e := by
  obtain ⟨u⟩ := nonempty_embedding_nat σ
  let v := u.trans (Set.finite_range e).infinite_compl.natEmbedding
  exact ⟨⟨Sum.elim (fun s => v s) e, (Subtype.val_injective.comp v.injective).sumElim e.injective fun a b h => (v a).2 ⟨b, h.symm⟩⟩, rfl⟩

theorem gauss [ValuationRing O₀] (hf : ∀ g n, IsUnit (coeff n g) → IsUnit (f g)) (inj : ∀ a, f (C a) = 0 → a = 0)
    {σ : Type} [Finite σ] [Finite ι] (B : Subalgebra Λ O₀) [hB : Module.Finite Λ B] {e : ι ↪ ℝ} {e' : σ ⊕ ι ↪ ℝ}
    (he : Function.Embedding.inr.trans e' = e) (hR : R = (emb f B e).range) :
    ∃ j : MvPowerSeries σ R →+* O, (∀ i, j (X i) = f (X (e' (.inl i)))) ∧ (∀ r, j (.C r) = r) ∧
      (∃ R', Small f R' ∧ ∀ g, j g ∈ R') ∧ ∀ x g, x ∣ j g ↔ ∀ n, x ∣ (g.coeff n : R) := by
  have := IsNoetherianRing.of_finite Λ B
  obtain ⟨i, hi⟩ : ∃ i : R →+* MvPowerSeries ι B, ∀ r, emb f B e (i r) = r := by
    subst hR
    have : Function.Injective (emb f B e) := (injective_iff_map_eq_zero _).2 fun g h => ext fun n =>
      Subtype.ext (inj _ (zero_dvd_iff.1 ((dvd_emb f hf B e 0 g).1 (zero_dvd_iff.2 h) n)))
    exact ⟨(AlgEquiv.ofInjective _ this).symm.toRingEquiv.toRingHom, fun r => congrArg Subtype.val ((AlgEquiv.ofInjective _ this).apply_symm_apply r)⟩
  subst he
  obtain ⟨F, F1, FX, F2⟩ := exists_flatten σ ι B
  refine ⟨(emb f B e').toRingHom.comp (F.comp (map i)), fun i => by simp [FX, emb_apply], fun r => ?_,
    ⟨_, ⟨B, _, e', hB, inferInstance, rfl⟩, fun g => ⟨_, rfl⟩⟩, fun x g => ?_⟩
  · change emb f B e' (F (map i _)) = _
    rw [map_C, F1, emb_rename, hi]
  · change x ∣ emb f B e' (F (map i _)) ↔ _
    rw [dvd_emb f hf, F2 fun b => x ∣ f (C (b : O₀))]
    exact forall_congr' fun n => by rw [← hi, dvd_emb f hf, coeff_map]
end

theorem ne_zero_of_dominates {p d : ℕ} [Fact p.Prime] (A : R.SliceRing p d) {a : A.Λ} (ha : a ≠ 0) {O : Type} [CommRing O] [IsDomain O] (f : A.Λ →+* O)
    (hf : ∀ x, IsUnit (f x) ↔ x ∉ A.𝔓) (hp : (p : O) ≠ 0) : f a ≠ 0 := fun e => by
  have := RingHom.ker_isPrime f
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (I := RingHom.ker f) (J := A.𝔓) (SetLike.lt_iff_le_and_exists.2
    ⟨fun x hx => by_contra fun h => ((hf x).2 h).ne_zero hx, (p : A.Λ), A.p_mem, by simpa using hp⟩)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥) (J := RingHom.ker f) (SetLike.lt_iff_le_and_exists.2 ⟨bot_le, a, e, ha⟩)
  rw [A.height_eq] at h1
  exact absurd ((add_le_add (le_add_self.trans h2) le_rfl).trans h1) (by decide)

theorem of_hom {p d : ℕ} [hp : Fact p.Prime] (A : R.SliceRing p d) {O₀ O : Type} [CommRing O₀] [IsDomain O₀] [ValuationRing O₀] [Algebra A.Λ O₀]
    [CommRing O] [IsDomain O] [ValuationRing O] [Algebra A.Λ O] (f : MvPowerSeries ℝ O₀ →ₐ[A.Λ] O)
    (hf : ∀ g n, IsUnit (coeff n g) → IsUnit (f g)) (inj : ∀ a, f (C a) = 0 → a = 0) (hu : ∀ x, IsUnit (algebraMap A.Λ O x) ↔ x ∉ A.𝔓)
    (p0 : (p : O) ≠ 0) (hd : ∀ x : O, x ≠ 0 → ∃ k : ℕ, x ∣ (p : O) ^ k) (s₀ : ∀ g : Polynomial O₀, g.Monic → g.Splits)
    (s : ∀ g : Polynomial O, g.Monic → g.Splits) : Nonempty (Values A) := by
  classical
  have hi : Function.Injective (algebraMap A.Λ O) := (injective_iff_map_eq_zero _).2 fun a h => by_contra fun n => ne_zero_of_dominates A n _ hu p0 h
  have hr : ∀ a, residue O (algebraMap A.Λ O a) = 0 ↔ a ∈ A.𝔓 := fun a => not_iff_not.1 ((residue_ne_zero_iff_isUnit _).trans (hu a))
  have : CharZero O := charZero_of_injective_algebraMap hi
  have := isAlgClosed_frac s (FractionRing O)
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using (hr p).2 A.p_mem)
  have : IsAlgClosed (ResidueField O) := .of_exists_root _ fun g h i =>
    (splits_of_surjective _ residue_surjective s g h).exists_eval_eq_zero (Polynomial.degree_pos_of_irreducible i).ne'
  have : Uncountable (ResidueField O) := Function.Injective.uncountable (f := fun t : ℝ => residue O (f (X t))) fun a b e => by
    by_contra n
    refine (residue_ne_zero_iff_isUnit _).2 (hf (X a - X b) (.single a 1) (by simp [coeff_index_single_X, n])) ?_
    rwa [map_sub, map_sub, sub_eq_zero]
  have : Uncountable O := residue_surjective.uncountable
  have := (IsFractionRing.injective O (FractionRing O)).uncountable
  have int : ∀ x : O, IsIntegral A.Λ x → ∃ z, IsIntegral A.Λ z ∧ f (C z) = x := fun x ⟨q, hq, e⟩ => by
    have m := hq.map (algebraMap A.Λ O₀)
    have ne := (m.map (f.toRingHom.comp C)).ne_zero
    have hx := (Polynomial.mem_roots (a := x) ne).2 (by
      rwa [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, show (f.toRingHom.comp C).comp (algebraMap A.Λ O₀) = algebraMap A.Λ O from
        RingHom.ext fun a => by rw [← f.commutes, MvPowerSeries.algebraMap_apply]; rfl])
    rw [(s₀ _ m).roots_map_of_ne_zero ne] at hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨z, ⟨q, hq, (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz)⟩, rfl⟩
  refine ⟨{ O, Ω := FractionRing O, κ := ResidueField O, red := residue O, red_surjective := residue_surjective
            isUnit_iff := fun x => (residue_ne_zero_iff_isUnit x).symm, injective := hi, red_algebraMap := hr, dvd_pow := hd, Small := Small f
            cnl := fun h => h.isCompleteNoetherianLocal_of_small.1, isLocalHom := fun h => h.isCompleteNoetherianLocal_of_small.2.1, residue := fun h => h.isCompleteNoetherianLocal_of_small.2.2
            directed := ?_, integral := ?_, gauss := ?_, gauss_stable := ?_ }⟩
  · rintro _ _ ⟨B, ι, e, _, _, rfl⟩ ⟨B', ι', e', _, _, rfl⟩
    exact ⟨_, ⟨B ⊔ B', _, .subtype (· ∈ Set.range e ∪ Set.range e'), Subalgebra.finite_sup B B', (Set.toFinite _).to_subtype, rfl⟩,
      range_mono f le_sup_left e fun i => .inl ⟨i, rfl⟩, range_mono f le_sup_right e' fun i => .inr ⟨i, rfl⟩⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := int x hx
    exact ⟨_, ⟨Algebra.adjoin A.Λ {z}, Empty, .ofIsEmpty, Algebra.finite_adjoin_simple_of_isIntegral hz, inferInstance, rfl⟩,
      C ⟨z, Algebra.self_mem_adjoin_singleton _ z⟩, emb_C f _ _ _⟩
  · rintro R ⟨B, ι, e, _, _, hR⟩ σ _
    obtain ⟨e', he⟩ := exists_new σ e
    exact (gauss hf inj B he hR).imp fun _ h => h.2
  · rintro _ ⟨B, ι, e, _, _, rfl⟩ σ _
    obtain ⟨e', he⟩ := exists_new σ e
    refine ⟨fun i => f (X (e' (.inl i))), fun t ht => ?_⟩
    choose z z1 z2 using fun x : t => int x (ht x x.2)
    obtain ⟨B', hB', le, hz⟩ : ∃ B' : Subalgebra A.Λ O₀, Module.Finite A.Λ B' ∧ B ≤ B' ∧ ∀ x, z x ∈ B' :=
      have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := A.Λ) (Set.finite_range z) (Set.forall_mem_range.2 z1)
      ⟨_, Subalgebra.finite_sup B (Algebra.adjoin A.Λ (Set.range z)), le_sup_left, fun x => Algebra.mem_sup_right (Algebra.subset_adjoin ⟨x, rfl⟩)⟩
    exact ⟨_, ⟨B', ι, e, hB', inferInstance, rfl⟩, fun _ ⟨g, h⟩ => ⟨map (Subalgebra.inclusion le).toRingHom g, h⟩,
      fun x hx => ⟨C ⟨_, hz ⟨x, hx⟩⟩, (emb_C f _ _ _).trans (z2 _)⟩, gauss hf inj B' he rfl⟩

theorem _root_.ArtinSoluble.G.exists_values {p : ℕ} [Fact p.Prime] {d : ℕ} (A : R.SliceRing p d) : Nonempty (Values A) := by
  obtain ⟨U⟩ := nonempty_hull A.𝔓 A.p_mem (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have : ∀ (B : Type) [CommRing B] [IsDomain B], IsDomain (MvPowerSeries ℝ B) := fun _ _ _ => NoZeroDivisors.to_isDomain _
  let r := map (σ := ℝ) (residue U.O)
  have := RingHom.ker_isPrime r
  have hr : ∀ a, C (U.f a) ∈ RingHom.ker r ↔ a ∈ A.𝔓 := fun a => by
    rw [RingHom.mem_ker, map_C, _root_.map_eq_zero]
    exact not_iff_not.1 ((residue_ne_zero_iff_isUnit _).trans (U.isUnit a))
  obtain ⟨W⟩ := nonempty_hull (p := p) (RingHom.ker r) (by simpa only [map_natCast] using (hr p).2 A.p_mem)
    fun e => U.ne_zero (by simpa using congrArg constantCoeff e)
  let _ := U.f.toAlgebra
  let _ := (W.f.comp (algebraMap A.Λ _)).toAlgebra
  refine of_hom A ⟨W.f, fun _ => rfl⟩ (fun g n h => (W.isUnit g).2 fun e => (residue_ne_zero_iff_isUnit _).2 h (congrArg (coeff n) (RingHom.mem_ker.1 e)))
    (fun a (e : W.f (C a) = 0) => by_contra fun n => ?_)
    (fun a => (W.isUnit _).trans (not_congr (by rw [← hr, MvPowerSeries.algebraMap_apply]; rfl))) W.ne_zero W.dvd_pow U.splits W.splits
  obtain ⟨k, h⟩ := U.dvd_pow a n
  simpa [e, W.ne_zero] using map_dvd (W.f.comp C) h

end ArtinSoluble.G.MkValues
