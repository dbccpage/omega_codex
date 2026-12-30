import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.BoundedDegreePolynomials
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CoordinateDegreeBound
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {T : Finset (P ka K)} {σ τ : Type} {ρ : ℕ} (t : K) (ω : Fin ρ → K) (k : ℕ) {c : ℕ}

abbrev ExtensionPolynomialCoords (X : Ce ka K) := PolynomialCoordVectorMap X.kb (algebraMap K X.L t) (fun i => algebraMap K X.L (ω i)) k
def CoefficientPolynomialMatrix {F : Type} [Field F] {r : ℕ} (ε : Fin r × Fin r × Fin c → σ) (a : σ → F) : Matrix (Fin r) (Fin r) F[X] := fun i j => ofFn c fun n => a (ε (i, j, n))
def IsFreeInAllExtensions (T : Finset (P ka K)) : Prop := ∀ X : Ce ka K, X.IsValidConstantExtension → ∀ a : X.L,
  a ∈ RegularFunctionsOff X T ↔ ∃! f : Fin ρ → X.kb[X], a = ∑ i, aeval (algebraMap K X.L t) (f i) * algebraMap K X.L (ω i)
variable {t ω k}

theorem hermiteMatrix_pg (H : DefinabilityHypotheses₂ ka C S T) (ε : Fin (k * ρ) × Fin (k * ρ) × Fin c → σ) (j l) :
    IsPolynomialFamily₂ ka σ fun (X : Ce ka K) a => ExtensionPolynomialCoords t ω k X (fun i => CoefficientPolynomialMatrix ε a i j) l :=
  polynomialFamily_sum₂ H Finset.univ fun u => polynomialFamily_mul₂ H (polynomialFamily_aeval_ofFn H (fun n => ε (finProdFinEquiv (l, u), j, n)) t) (definableSet_pk (ω u))

theorem definable_hermite_and_natDegree_diag (H : DefinabilityHypotheses₂ ka C S T) {r : ℕ} (ε : Fin r × Fin r × Fin c → σ) (d : Fin r → ℕ) :
    D1 ka C σ fun _ a => IsHermiteNormalForm₂ (CoefficientPolynomialMatrix ε a) ∧ ∀ i, (CoefficientPolynomialMatrix ε a i i).natDegree = d i :=
  d1_congr (definable_forall H fun i => definable_and₂ H (definable_coeff_ofFn_eq_one H (fun n => ε (i, i, n)) (d i)) (definable_forall H fun j => definable_degree_ofFn_lt H (fun n => ε (i, j, n)) (if j < i then 0 else if i < j then d i else d i + 1)))
    fun _ a _ => (hermiteForm_and_natDegree_iff (A := CoefficientPolynomialMatrix ε a) d).symm

theorem extensionPolynomialCoords_mulVec_condition (H : DefinabilityHypotheses₂ ka C S T) (h : E0) (af : IsFreeInAllExtensions t ω T) (ε : Fin (k * ρ) × Fin (k * ρ) × Fin c → σ) (d : Fin (k * ρ) → ℕ)
    (v : (X : Ce ka K) → (σ → X.kb) → Fin k → X.L) (hv : ∀ j, IsPolynomialFamily₂ ka σ fun X a => v X a j) :
    D1 ka C σ fun X a => (IsHermiteNormalForm₂ (CoefficientPolynomialMatrix ε a) ∧ ∀ i, (CoefficientPolynomialMatrix ε a i i).natDegree = d i) ∧ ∃ Y, ExtensionPolynomialCoords t ω k X (CoefficientPolynomialMatrix ε a *ᵥ Y) = v X a := by
  obtain ⟨e, b, p, hp⟩ := exists_common_polyFamily_coords hv
  obtain ⟨N, hN⟩ := exists_degree_bound_polynomialCoordMap h t ω (fun h1 => polynomialCoordMap_injective (af _ h1)) b
  have k1 : D1 ka C (σ ⊕ Fin (k * ρ) × Fin N) fun X a => (IsHermiteNormalForm₂ (CoefficientPolynomialMatrix (Sum.inl ∘ ε) a) ∧ ∀ i, (CoefficientPolynomialMatrix (Sum.inl ∘ ε) a i i).natDegree = d i) ∧
      ExtensionPolynomialCoords t ω k X (CoefficientPolynomialMatrix (Sum.inl ∘ ε) a *ᵥ fun j => ofFn N fun n => a (Sum.inr (j, n))) = v X (a ∘ Sum.inl) :=
    definable_and₂ H (definable_hermite_and_natDegree_diag H _ d) (d1_congr (definable_forall H fun l => definable_eq_of_polynomial H (polynomialFamily_sum₂ H Finset.univ fun j =>
      polynomialFamily_mul₂ H (polynomialFamily_aeval_ofFn H (fun n => Sum.inr (j, n)) t) (hermiteMatrix_pg (t := t) (ω := ω) H (Sum.inl ∘ ε) j l)) (polyFamily_rename (hv l) Sum.inl)) fun X a _ => by
        rw [polynomialCoordVectorMap_mulVec, funext_iff]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul])
  refine d1_congr (definable_exists_of_unique H k1 fun X a z z' hX q q' => funext fun u => ?_) fun X a hX => ⟨fun ⟨z, q⟩ => ⟨q.1, _, q.2⟩, fun ⟨q, Y, hY⟩ => ?_⟩
  · exact congrFun (injective_ofFn N (congrFun (mulVec_injective_of_hermiteForm (A := CoefficientPolynomialMatrix ε a) q.1.1 (polynomialCoordVectorMap_injective (af X hX) (q.2.trans q'.2.symm))) u.1)) u.2
  · choose z hz using fun j => exists_ofFn_eq_of_degree_lt (degree_lt_of_hermiteForm_mulVec q.1 (N := N) (Y := Y) (fun i => by
      obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective i
      exact hN X hX _ _ ((congrFun hY j).trans (hp j X a hX)) l) j)
    obtain rfl := funext hz
    exact ⟨fun u => z u.1 u.2, q, hY⟩

theorem ix_eq_card_quotient_extensionPolynomialCoords (af : IsFreeInAllExtensions t ω T) {X : Ce ka K} (hX : X.IsValidConstantExtension) (L : AffineRingSubmodule X T k) (W : Submodule X.kb[X] (Fin (k * ρ) → X.kb[X]))
    (e : ∀ y, y ∈ W ↔ ExtensionPolynomialCoords t ω k X y ∈ L) : ix X T L (M0 X T k) = Nat.card (_ ⧸ W) := by
  have h1 : (M0 X T k).toAddSubgroup = (ExtensionPolynomialCoords t ω k X).range := AddSubgroup.ext fun v => mem_standardModule_iff.trans (forall_mem_iff_exists_polynomialCoordVectorMap (af X hX))
  have h2 : L.toAddSubgroup.comap (ExtensionPolynomialCoords t ω k X) = W.toAddSubgroup := AddSubgroup.ext fun v => (e v).symm
  rw [ix, h1, ← AddSubgroup.index_comap, h2]; rfl

theorem card_quotient_range_eq_pow_sum_natDegree (hn : HermiteNormalForm) {F : Type} [Field F] {r : ℕ} {A : Matrix (Fin r) (Fin r) F[X]} (h : IsHermiteNormalForm₂ A) :
    Module.Finite F (_ ⧸ LinearMap.range (toLin' A)) ∧ Nat.card (_ ⧸ LinearMap.range (toLin' A)) = Nat.card F ^ ∑ i, (A i i).natDegree := by
  obtain ⟨h1, h2⟩ := (hn F r _).2 A (by rw [det_eq_prod_diag_of_hermiteForm h]; exact Finset.prod_ne_zero_iff.2 fun i _ => (h i).1.ne_zero) rfl
  exact ⟨h1, by rw [Module.natCard_eq_pow_finrank (K := F), h2, det_eq_prod_diag_of_hermiteForm h, natDegree_prod_of_monic _ _ fun i _ => (h i).1]⟩

theorem extensionCoordinates_of_hermiteNormalForm : HermiteNormalForm → E0 → AffineRingFree → K1 → CodimensionModuleCharts := by
  intro hn h0 haf hk ka K _ _ _ C _ S T ok hT k c
  have H : DefinabilityHypotheses₂ ka C S T := ⟨hk, ok, hT⟩
  obtain ⟨t, ρ, ω, ht, af⟩ := haf ka K C S T ok hT
  let ε := Fintype.equivFin (Fin (k * ρ) × Fin (k * ρ) × Fin (c + 1))
  let η := (Fintype.equivFin (Finset.piAntidiag (Finset.univ : Finset (Fin (k * ρ))) c)).symm
  have hη : ∀ i, ∑ j, (η i).1 j = c := fun i => (Finset.mem_piAntidiag.1 (η i).2).1
  let Q := fun {τ : Type} (e : _ → τ) i (X : Ce ka K) (a : τ → X.kb) => (IsHermiteNormalForm₂ (CoefficientPolynomialMatrix (e ∘ ε) a) ∧ ∀ j, (CoefficientPolynomialMatrix (e ∘ ε) a j j).natDegree = (η i).1 j) ∧
    ∀ l j, ∃ Y, ExtensionPolynomialCoords t ω k X (CoefficientPolynomialMatrix (e ∘ ε) a *ᵥ Y) = algebraMap K X.L (ω l) • ExtensionPolynomialCoords t ω k X fun i => CoefficientPolynomialMatrix (e ∘ ε) a i j
  have hQ : ∀ {τ : Type} (e : _ → τ) i, D1 ka C τ (Q e i) := fun e i =>
    d1_congr (definable_and₂ H (definable_hermite_and_natDegree_diag H (e ∘ ε) (η i).1) (definable_forall H fun l => definable_forall H fun j => extensionPolynomialCoords_mulVec_condition H h0 af (e ∘ ε) (η i).1
      (fun X a => algebraMap K X.L (ω l) • ExtensionPolynomialCoords t ω k X fun i => CoefficientPolynomialMatrix (e ∘ ε) a i j) fun u => polynomialFamily_mul₂ H (definableSet_pk (ω l)) (hermiteMatrix_pg H _ j u)))
      fun X a _ => and_congr_right fun q => by simp only [q, true_and, implies_true]
  have hW : ∀ i X a, X.IsValidConstantExtension → Q id i X a → ∀ y, y ∈ LinearMap.range (toLin' (CoefficientPolynomialMatrix ε a)) ↔
      ExtensionPolynomialCoords t ω k X y ∈ Submodule.span (RegularFunctionsOff X T) (Set.range fun j => ExtensionPolynomialCoords t ω k X fun i => CoefficientPolynomialMatrix ε a i j) := fun i X a hX q y =>
    (exists_congr fun Y => (polynomialCoordVectorMap_injective (af X hX)).eq_iff.symm).trans (mem_span_iff_exists_polynomialCoordVectorMap (af X hX) q.2 _).symm
  refine ⟨_, _, if t = 0 then 1 else t ^ c, Q id, fun _ X a => Submodule.span _ (Set.range fun j => ExtensionPolynomialCoords t ω k X fun i => CoefficientPolynomialMatrix ε a i j), ?_,
    fun i => ⟨hQ id i, ⟨_, fun X a j => ExtensionPolynomialCoords t ω k X fun i => CoefficientPolynomialMatrix ε a i j, fun X a => ∏ j, aeval (algebraMap K X.L t) (CoefficientPolynomialMatrix ε a j j), hermiteMatrix_pg H ε,
      polynomialFamily_prod H _ fun j => polynomialFamily_aeval_ofFn H (fun n => ε (j, j, n)) t, fun X a hX q => ⟨rfl, fun v hv => ?_, fun x hx V hV => ?_⟩⟩, fun τ e v hv => ?_⟩,
    fun X L hX => ⟨⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, fun i a i' a' q q' e => ?_⟩⟩
  · split_ifs with e
    exacts [one_ne_zero, pow_ne_zero _ e]
  · obtain ⟨y, rfl⟩ := (forall_mem_iff_exists_polynomialCoordVectorMap (af X hX)).1 (mem_standardModule_iff.1 hv)
    beta_reduce
    rw [← map_prod, ← det_eq_prod_diag_of_hermiteForm (A := CoefficientPolynomialMatrix ε a) q.1.1, ← polynomialCoordVectorMap_smul]
    exact (hW i X a hX q _).1 ⟨adjugate (CoefficientPolynomialMatrix ε a) *ᵥ y, by rw [toLin'_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩
  · have h1 : t ∉ x.1 := fun e => (ht x).1 e hx
    have hm : ∀ j ∈ Finset.univ, (CoefficientPolynomialMatrix ε a j j).Monic := fun j _ => (q.1.1 j).1
    have hd : ∀ j, (CoefficientPolynomialMatrix ε a j j).natDegree = (η i).1 j := q.1.2
    beta_reduce
    rw [← map_prod, valuation_aeval_monic_of_not_mem V.1 V.2.1 (by rwa [← ValuationSubring.mem_comap, hV]) (monic_prod_of_monic _ _ hm), natDegree_prod_of_monic _ _ hm,
      if_neg fun e : t = 0 => h1 (e ▸ zero_mem _), map_pow (algebraMap K X.L)]
    simp only [hd, hη]
  · exact d1_congr (definable_and₂ H (hQ e i) (extensionPolynomialCoords_mulVec_condition H h0 af (e ∘ ε) (η i).1 v hv)) fun X a hX => and_congr_right fun q =>
      (and_iff_right q.1).trans (mem_span_iff_exists_polynomialCoordVectorMap (af X hX) q.2 _).symm
  · have := hX.1
    let W : Submodule X.kb[X] (Fin (k * ρ) → X.kb[X]) :=
      { L.toAddSubgroup.comap (ExtensionPolynomialCoords t ω k X) with
        smul_mem' := fun p y hy => by
          change ExtensionPolynomialCoords t ω k X (p • y) ∈ L
          rw [polynomialCoordVectorMap_smul]; exact L.smul_mem ⟨_, aeval_mem_coordinateRing (af X hX) p⟩ hy }
    rw [ix_eq_card_quotient_extensionPolynomialCoords af hX L W fun _ => Iff.rfl] at h2
    have : Finite (_ ⧸ W) := Nat.finite_of_card_ne_zero (h2 ▸ pow_ne_zero _ Nat.card_pos.ne')
    obtain ⟨A, ⟨hA, hr⟩, -⟩ := (hn X.kb _ W).1 Module.Finite.of_finite
    rw [← hr, (card_quotient_range_eq_pow_sum_natDegree hn hA).2] at h2
    have h3 := Nat.pow_right_injective (Finite.one_lt_card (α := X.kb)) h2
    have h4 : ∀ i j, (A i j).degree < (c + 1 : ℕ) := fun i j => by
      have := Finset.single_le_sum (f := fun i => (A i i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      refine (((hermiteForm_and_natDegree_iff _).1 ⟨hA, fun _ => rfl⟩ i).2 j).trans_le (Nat.cast_le.2 ?_)
      split_ifs <;> omega
    choose z hz using fun i j => exists_ofFn_eq_of_degree_lt (h4 i j)
    obtain ⟨a, rfl⟩ : ∃ a, CoefficientPolynomialMatrix ε a = A := ⟨fun u => z (ε.symm u).1 (ε.symm u).2.1 (ε.symm u).2.2, by
      ext1 i j; simp only [CoefficientPolynomialMatrix, Equiv.symm_apply_apply, hz]⟩
    have h5 : ∀ v, v ∈ L ↔ ∃ Y, ExtensionPolynomialCoords t ω k X (CoefficientPolynomialMatrix ε a *ᵥ Y) = v := fun v => by
      refine ⟨fun hv => ?_, fun ⟨Y, e⟩ => e ▸ (hr.le ⟨Y, rfl⟩ : _ ∈ W)⟩
      obtain ⟨y, rfl⟩ := (forall_mem_iff_exists_polynomialCoordVectorMap (af X hX)).1 (mem_standardModule_iff.1 (h1 hv))
      obtain ⟨Y, rfl⟩ := hr.ge (show y ∈ W from hv)
      exact ⟨Y, rfl⟩
    have q : Q id (η.symm ⟨_, Finset.mem_piAntidiag.2 ⟨h3, fun _ _ => Finset.mem_univ _⟩⟩) X a := ⟨⟨hA, fun j => by rw [η.apply_symm_apply]; rfl⟩, fun l j =>
      (h5 _).1 (L.smul_mem ⟨_, omega_apply_mem (af X hX) l⟩ ((h5 _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩))⟩
    exact ⟨_, a, q, Submodule.ext fun v => (mem_span_iff_exists_polynomialCoordVectorMap (af X hX) q.2 v).trans (h5 v).symm⟩
  · rintro ⟨i, a, q, rfl⟩
    have hd : ∀ j, (CoefficientPolynomialMatrix ε a j j).natDegree = (η i).1 j := q.1.2
    refine ⟨Submodule.span_le.2 ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact mem_standardModule_iff.2 ((forall_mem_iff_exists_polynomialCoordVectorMap (af X hX)).2 ⟨_, rfl⟩)
    · rw [ix_eq_card_quotient_extensionPolynomialCoords af hX _ _ (hW i X a hX q), (card_quotient_range_eq_pow_sum_natDegree hn (A := CoefficientPolynomialMatrix ε a) q.1.1).2]
      simp only [hd, hη]
  · have h1 : CoefficientPolynomialMatrix ε a = CoefficientPolynomialMatrix ε a' := ((hn X.kb _ _).1 (card_quotient_range_eq_pow_sum_natDegree hn (A := CoefficientPolynomialMatrix ε a) q.1.1).1).unique ⟨q.1.1, rfl⟩
      ⟨q'.1.1, Submodule.ext fun y => (hW i' X a' hX q' y).trans ((SetLike.ext_iff.1 e _).symm.trans (hW i X a hX q y).symm)⟩
    obtain rfl : a = a' := funext fun u => by
      obtain ⟨u, rfl⟩ := ε.surjective u
      exact congrFun (injective_ofFn _ (congrFun (congrFun h1 u.1) u.2.1)) u.2.2
    exact ⟨η.injective (Subtype.ext (funext fun j => (q.1.2 j).symm.trans (q'.1.2 j))), rfl⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
