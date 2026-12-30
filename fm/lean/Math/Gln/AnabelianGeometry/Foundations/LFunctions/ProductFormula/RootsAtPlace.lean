import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.CongruenceComparison
import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Corestriction
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RootsAtPlace
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison RankOneTwistsMain FunctionFieldLFunctionRoots
variable {l p d d' : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {S Z : ValuationSubringSet K} {H : Subgroup (GK K)}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {f' : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d'}
theorem isEllAdicRepUnramifiedOff_mono (h : IsEllAdicRepUnramifiedOff H S f) (e : S ⊆ Z) : IsEllAdicRepUnramifiedOff H Z f := ⟨h.1, h.2.1, h.2.2.1, fun g a b => h.2.2.2 g a (inertiaOff_antitone e b)⟩
theorem rcd (h : IsEllAdicRepUnramifiedOff H S f) : IsEllAdicRepUnramifiedOff H S (du f) := ⟨hm_du h.1, Corestriction₂.dualRep_continuousOn h, h.2.2.1.imp fun _ e => ⟨e.1, fun _ a i j => e.2 _ (H.inv_mem a) j i⟩,
  fun _ => Corestriction₂.dualRep_eq_one_of_inertiaOff h⟩
theorem rcs (h : IsEllAdicRepUnramifiedOff H S f) (h' : IsEllAdicRepUnramifiedOff H S f') : IsEllAdicRepUnramifiedOff H S (sc (fun g => (f g).det) f') :=
  rc2 h h' ⟨by simp [sc, h.1.1, h'.1.1], fun a ha b hb => by simp [sc, h.1.2 a ha b hb, h'.1.2 a ha b hb, smul_smul, mul_comm]⟩ (fun x => x.1.det • x.2)
    (continuous_fst.matrix_det.smul continuous_snd) (fun _ => rfl) fun E g a b i j => E.mul_mem (by
      beta_reduce; rw [Matrix.det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => a _ _)) (b i j)
theorem rcc (h : IsEllAdicRepUnramifiedOff H S f) (P : GL (Fin d) (PadicAlgClosure₃ l)) : IsEllAdicRepUnramifiedOff H S fun g => P.val * f g * P⁻¹.val := by
  obtain ⟨E, _, e⟩ := h.2.2.1
  let T := Set.range (fun x : Fin d × Fin d => P.val x.1 x.2) ∪ Set.range fun x : Fin d × Fin d => P⁻¹.val x.1 x.2
  have : Finite T := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[l]) (S := T) fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨⟨by simp only [h.1.1, mul_one, P.mul_inv], fun a ha b hb => by simp only [h.1.2 a ha b hb, mul_assoc, Units.inv_mul_cancel_left]⟩,
    (continuousOn_const.mul h.2.1).mul continuousOn_const, ⟨E ⊔ .adjoin _ T, inferInstance, fun g a i j => ?_⟩, fun g a b => by simp only [h.2.2.2 g a b, mul_one, P.mul_inv]⟩
  have q := fun x (hx : x ∈ T) => le_sup_right (a := E) (IntermediateField.subset_adjoin ℚ_[l] T hx)
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun k' _ => mul_mem (q _ (.inl ⟨(_, _), rfl⟩)) (le_sup_left (a := E) (e g a _ _))) (q _ (.inr ⟨(_, _), rfl⟩))
def FrobeniusRootsAtPlace (ka : Type) [Field ka] [Algebra ka K] (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) : Sat ka K (PadicAlgClosure₃ l) := fun x => (f (frX x)⁻¹).charpoly.roots
def IsUnramifiedAtPlace₃ (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (x : P ka K) : Prop := ∀ s, below s = x.1 → ∀ i, InertAt i s → f i = 1
theorem ui (h : IsEllAdicRepUnramifiedOff ⊤ S f) {x : P ka K} (hx : x.1 ∉ S) : IsUnramifiedAtPlace₃ f x := fun s hs i hi => h.2.2.2 i trivial ⟨s, ⟨nt (hs ▸ x.2.2), hs ▸ hx⟩, hi⟩
theorem rt (h : IsMultiplicativeOn₄ ⊤ f) (h' : IsMultiplicativeOn₄ ⊤ f') : FrobeniusRootsAtPlace ka (tn f f') = (FrobeniusRootsAtPlace ka f).mul (FrobeniusRootsAtPlace ka f') := funext fun x => by
  rw [FrobeniusRootsAtPlace, tn, Matrix.charpoly_reindex, kr (hu h trivial) (hu h' trivial)]; rfl
theorem frobeniusRootsAtPlace_dual (h : IsMultiplicativeOn₄ ⊤ f) : FrobeniusRootsAtPlace ka (du f) = (FrobeniusRootsAtPlace ka f).inv := funext fun x => by
  rw [FrobeniusRootsAtPlace, du, Matrix.charpoly_transpose, Sat.inv, FrobeniusRootsAtPlace, ← TopologicallyUnipotent.roots_inv _ (hu h trivial), Matrix.inv_eq_right_inv (by rw [← h.2 _ trivial _ trivial, mul_inv_cancel, h.1])]
theorem rs (h : IsMultiplicativeOn₄ ⊤ f) (h' : IsMultiplicativeOn₄ ⊤ f') (e : d = 1) : FrobeniusRootsAtPlace ka (sc (fun g => (f g).det) f') = (FrobeniusRootsAtPlace ka f').mul (FrobeniusRootsAtPlace ka f) ∧
    FrobeniusRootsAtPlace ka (sc (fun g => (f g).det) f') = (FrobeniusRootsAtPlace ka f).mul (FrobeniusRootsAtPlace ka f') := by
  subst e
  constructor <;> funext x
  · rw [FrobeniusRootsAtPlace, ← Matrix.charpoly_reindex (Equiv.prodUnique _ (Fin 1)).symm]
    refine Eq.trans ?_ (kr (hu h' trivial) (hu h trivial))
    congr 2; ext ⟨i, a⟩ ⟨j, b⟩; simp [sc, mul_comm, Subsingleton.elim a 0, Subsingleton.elim b 0]
  · rw [FrobeniusRootsAtPlace, ← Matrix.charpoly_reindex (Equiv.uniqueProd _ (Fin 1)).symm]
    refine Eq.trans ?_ (kr (hu h trivial) (hu h' trivial))
    congr 2; ext ⟨a, i⟩ ⟨b, j⟩; simp [sc, Subsingleton.elim a 0, Subsingleton.elim b 0]
theorem gc1 {C : CoordinateChart K} (h : IsAdmissibleCurveCoordinates C ka S) (g : GK K) : g ∈ ConstantExtensionFixingSubgroup C 1 := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [ConstantExtensionFixingSubgroup, mem_fixingSubgroup_iff]
  intro x hx
  have hq : Fintype.card ka = C.p ^ (C.f * 1) := by rw [← Nat.card_eq_fintype_card, h.2.1, mul_one]
  have hne := FiniteField.X_pow_card_sub_X_ne_zero ka (Fintype.one_lt_card (α := ka))
  have hs : (X ^ Fintype.card ka - X : ka[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq ka Fintype.one_lt_card]; rfl
  obtain ⟨c, rfl⟩ := hs.mem_range_of_isRoot hne (i := algebraMap ka (Cl K)) (x := x) (by
    simpa [IsRoot, hq, sub_eq_zero, FunctionFieldLanglands.Fx] using hx)
  exact g.commutes (algebraMap ka K c)
theorem int (hL : RepresentationOffPlacesProperty) {C : CoordinateChart K} [Fact C.p.Prime] (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (R : Sys C l Z) : ∃ N : OpenNormalSubgroup (GK K), R.c = 1 → ∃ f : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) R.d,
    IsEllAdicRepUnramifiedOff ⊤ Z (rd (PadicAlgClosure₃ l) f) ∧ (∀ x, IsUnramifiedAtPlace₃ (rd (PadicAlgClosure₃ l) f) x → R.sat ka x = FrobeniusRootsAtPlace ka (rd (PadicAlgClosure₃ l) f) x) ∧ (∀ g : ConstantExtensionFixingSubgroup C R.c, rd (PadicAlgClosure₃ l) f g = 1 → R.ρ g = 1) ∧
    (∀ g, ∃ a, (rd (PadicAlgClosure₃ l) f g).det = (R.ρ ⟨g, a⟩).val.det) ∧ ∀ g ∈ WildInertiaOver C.p Z ∩ N, rd (PadicAlgClosure₃ l) f g = 1 := by
  by_cases c : R.c = 1
  swap
  · exact ⟨⟨⊤, by simpa using Subgroup.normal_top⟩, fun e => (c e).elim⟩
  have m : ∀ g, g ∈ ConstantExtensionFixingSubgroup C R.c := fun g => c ▸ gc1 ok g
  have hB := bs ok hl
  have h : IsEllAdicRepUnramifiedOff ⊤ Z fun g => (R.ρ ⟨g, m g⟩).val := ⟨⟨congrArg Units.val R.ρ.map_one, fun a _ b _ => congrArg Units.val (R.ρ.map_mul ⟨a, m a⟩ ⟨b, m b⟩)⟩,
    (continuous_matrix fun i j => (R.cont i j).comp (continuous_id.subtype_mk m)).continuousOn, R.fin.imp fun _ e => ⟨e.1, fun _ _ => e.2 _⟩,
    fun g _ ⟨s, a, b⟩ => congrArg Units.val (R.unr s a.1 a.2 ⟨g, m g⟩ b)⟩
  obtain ⟨⟨P, f, e⟩, N, -, hN⟩ := hL l _ ka K hB ⊤ Z _ _ isOpen_univ h
  replace e : rd (PadicAlgClosure₃ l) f = _ := funext fun g => e g trivial
  refine ⟨N, fun _ => ⟨f, ?_⟩⟩
  rw [e]
  refine ⟨rcc h P, fun x hx => ?_, fun g hg => ?_, fun g => ⟨m g, Matrix.det_units_conj _ _⟩, fun g hg => by simp only [hN g hg, mul_one, P.mul_inv]⟩
  · have e : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, below s = x.1 ∧ FrobAt (g : GK K) s := ⟨⟨_, m _⟩, fx hB x⟩
    refine (dif_pos e).trans (congrArg roots (Eq.trans ?_ (auxCountIdentity hB (rcc h P).1 hx e.choose_spec (fx hB x))))
    exact (cpc _ _ _ P.inv_mul).symm
  · have : P * R.ρ g * P⁻¹ = 1 := Units.ext hg
    simpa using this
theorem core (hT : LFunctionRationality) (h1 : P1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) {r} (hr : Nat.card ka = p ^ r) (hZ : Z.Finite) (h : IsEllAdicRepUnramifiedOff ⊤ Z f) {s : ClosureValuationSubring K} (hs : s ≠ ⊤) (hS : S ⊆ Z)
    (hs' : below s ∈ Z \ S) (e : ∃ g ∈ (⊤ : Subgroup (GK K)), ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ f g = c • 1) {A : Sat ka K (PadicAlgClosure₃ l)} (hA : ∀ x : P ka K, x.1 ∉ Z → A x = FrobeniusRootsAtPlace ka f x) :
    ∃ B B₀, TraceSumsEqPowerSumDifference p ⊤ Z f B 0 ∧ 0 ∉ B ∧ A.IsPartialLFunction₄ Z B₀ 0 ∧ pp B = expand _ r (pp B₀) ∧ ∀ Y : ClosureValuationSubring K → _, (∀ s ≠ ⊤, IsInertiaInvariantRoots p ⊤ f s (Y s)) → lc p ⊤ S Y ∣ pp B := by
  have t := ValuationActionOrbits.below_ne_top hs
  obtain ⟨g, -, c, a, b, e⟩ := e
  obtain ⟨B, B', u, v⟩ := hT l p ka K hB ⊤ Z d f isOpen_univ hZ ⟨_, hs'.1, t⟩ h
  obtain ⟨rfl, v'⟩ := v fun w hw => by
    have := hw g (Corestriction₂.mem_ge.1 (Corestriction₂.ge_in hB hs a trivial))
    rw [e, Matrix.vecMul_smul, Matrix.vecMul_one] at this
    exact by_contra fun z => b (smul_left_injective _ z (this.trans (one_smul _ _).symm))
  obtain ⟨B₀, w⟩ := h1 l p ka K hB r Z d f A B hr h u fun x hx => ⟨_, fx hB x, hA x hx⟩
  exact ⟨B, B₀, u, fun e => by simpa using u.1 0 (by simpa using e), w.1, w.2, fun Y => v' S Y hS ⟨_, hs', t⟩⟩
theorem local_factor_eq_expand {r} (b : B.HPlace ka K ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}) (hb : ∀ x, below (b x).1.out = x.1 ∧ dg p H (b x).1.out = r * x.deg) (T : Finset (P ka K))
    (Y : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)) (A : Sat ka K (PadicAlgClosure₃ l)) (h : ∀ x ∈ T, x.1 ∈ Z ∧ Y (b x).1.out = A x) (h' : ∀ x ∉ T, x.1 ∈ Z → Y (b x).1.out = 0) :
    lc p H Z Y = expand _ r (loc l ka T A) := by
  rw [lc, fpr (q := fun o : PlaceOrbitQuotient H => o.out = ⊤) b _ fun o ho => by simp [ho], loc, map_prod]
  refine (finprod_eq_prod_of_mulSupport_subset (s := T) _ fun x hx => by_contra fun e =>
    hx (finprod_eq_if.trans (ite_eq_right_iff.2 fun z => by simp [h' x e ((hb x).1 ▸ z.2), pp]))).trans (Finset.prod_congr rfl fun x hx => ?_)
  rw [finprod_eq_if, if_pos ⟨(b x).2, (hb x).1 ▸ (h x hx).1⟩, (hb x).2, (h x hx).2, expand_mul]
  simp [pp, map_multiset_prod]
theorem dvd_of_expand_dvd_expand {k : Type} [Field k] {r} (hr : 1 ≤ r) {P Q : k[X]} (h : expand k r P ∣ expand k r Q) : P ∣ Q := by
  by_cases e : P = 0
  · rw [e, map_zero, zero_dvd_iff, expand_eq_zero hr] at h; simp [h]
  rw [← EuclideanDomain.div_add_mod Q P, map_add, map_mul, dvd_add_right (dvd_mul_right _ _)] at h
  refine EuclideanDomain.mod_eq_zero.1 (by_contra fun z => ?_)
  have := natDegree_le_of_dvd h (mt (expand_eq_zero hr).1 z)
  rw [natDegree_expand, natDegree_expand] at this
  exact (natDegree_lt_natDegree z (degree_mod_lt Q e)).not_ge (Nat.le_of_mul_le_mul_right this hr)
theorem sg {r} (hr : 1 ≤ r) {A B : Multiset (PadicAlgClosure₃ l)} (hA : 0 ∉ A) (hB : 0 ∉ B) (e : pp B = expand _ r (pp A)) : (-1) ^ A.card * A.prod = (-1) ^ B.card * B.prod := by
  rw [← (tmp A hA).2.1, ← (tmp B hB).2.1, e, leadingCoeff_expand hr]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RootsAtPlace
