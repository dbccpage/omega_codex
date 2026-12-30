import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.GaloisSide
import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
noncomputable section
open Classical Polynomial Kronecker Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InertiaEigenvalueBound
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison RootsAtPlace RankOneTwistsMain
variable {l p d d' : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {f' : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d'} {s : ClosureValuationSubring K}
theorem rv (A : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (a : PadicAlgClosure₃ l) : a ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = a • v := by
  rw [mem_roots A.charpoly_monic.ne_zero, IsRoot, eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
def HasInertiaFixedEigenvector (p : ℕ) (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (s : ClosureValuationSubring K) (a : PadicAlgClosure₃ l) : Prop := ∃ v ≠ 0, (∀ g, InertAt g s → f g *ᵥ v = v) ∧ f (fr p ⊤ s)⁻¹ *ᵥ v = a • v
theorem ey {Y} (h : IsInertiaInvariantRoots p ⊤ f s Y) (a : PadicAlgClosure₃ l) : a ∈ Y ↔ HasInertiaFixedEigenvector p f s a := by
  obtain ⟨k, b, A, h1, h2, h3, rfl⟩ := h
  rw [rv]
  constructor
  · rintro ⟨v, v0, e⟩
    exact ⟨b *ᵥ v, fun z => v0 (h1 (by simpa using z)), fun g => (h2 _).1 ⟨v, rfl⟩ g trivial, by rw [mulVec_mulVec, h3, ← mulVec_mulVec, e, mulVec_smul]⟩
  · rintro ⟨w, w0, i, e⟩
    obtain ⟨v, rfl⟩ := (h2 w).2 fun g _ => i g
    exact ⟨v, fun z => w0 (by simp [z]), h1 (by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, e, mulVec_smul])⟩
theorem et {a a'} (h : HasInertiaFixedEigenvector p f s a) (h' : HasInertiaFixedEigenvector p f' s a') : HasInertiaFixedEigenvector p (tn f f') s (a * a') := by
  obtain ⟨v, v0, i, e⟩ := h
  obtain ⟨w, w0, i', e'⟩ := h'
  let t : (Fin d → PadicAlgClosure₃ l) → (Fin d' → PadicAlgClosure₃ l) → Fin (d * d') → PadicAlgClosure₃ l := fun v w x => v (finProdFinEquiv.symm x).1 * w (finProdFinEquiv.symm x).2
  have k : ∀ g, tn f f' g *ᵥ t v w = t (f g *ᵥ v) (f' g *ᵥ w) := fun g => by
    funext x
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp only [t, mulVec, dotProduct, tn, ← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, reindex_apply, submatrix_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]
  refine ⟨t v w, fun z => ?_, fun g hg => by rw [k, i g hg, i' g hg], ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 v0
    obtain ⟨b, hb⟩ := Function.ne_iff.1 w0
    have := congrFun z (finProdFinEquiv (a, b))
    simp only [t, Equiv.symm_apply_apply] at this
    exact mul_ne_zero ha hb this
  · rw [k, e, e']; funext x; simp only [t, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm]
theorem key [Finite ka] (hT : LFunctionRationality) (hG : PurityGeneralLinear.LFunctionRootPoleBounds) (hB : IsFunctionFieldCharPrimeToEll l p ka K) {r} (hr : Nat.card ka = p ^ r) {sq : PadicAlgClosure₃ l} (hsq : sq ^ 2 = Nat.card ka) (hl : (l : ka) ≠ 0)
    (b : B.HPlace ka K ≃ {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) // o.out ≠ ⊤}) (hb : ∀ x, below (b x).1.out = x.1 ∧ dg p ⊤ (b x).1.out = r * x.deg) (io : PadicAlgClosure₃ l →+* ℂ)
    {T : Finset (P ka K)} {V y : P ka K} (hV : V ∈ T) (hy : y ∈ T) (ne : y ≠ V) (h : IsEllAdicRepUnramifiedOff ⊤ (B2.sS T) f) (pu : ∀ x ∉ T, ∀ a ∈ FrobeniusRootsAtPlace ka f x, ‖io a‖ = 1)
    {g c} (g1 : InertAt g (b y).1.out) (c1 : c ≠ (1 : PadicAlgClosure₃ l)) (e : f g = c • 1) {a} (ha : HasInertiaFixedEigenvector p f (b V).1.out a) : ‖io a‖ ≤ (Nat.card ka : ℝ) ^ V.deg := by
  have O : IsOpenGaloisSubgroup₂ (⊤ : Subgroup (GK K)) := isOpen_univ
  have hT' : ∀ x : P ka K, x ∈ T ↔ x.1 ∈ B2.sS T := fun x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  let m : GK K →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) := ⟨⟨f, h.1.1⟩, fun a b => h.1.2 a trivial b trivial⟩
  let σ : PurityGeneralLinear.Gal K l d := ⟨m.toHomUnits, continuousOn_univ.1 h.2.1, h.2.2.1.imp fun _ e => ⟨e.1, fun g => e.2 g trivial⟩⟩
  obtain ⟨D, D', L, d1', d2⟩ := hG ka K l sq d hB.2.2.2.2 hl hsq σ T (FrobeniusRootsAtPlace ka f) io ⟨⟨V, hV⟩, fun x hx => ⟨⟨fun s hs g hg => Units.ext (ui h (mt (hT' x).2 hx) s hs g hg),
    fun s hs g hg => congrArg roots (auxCountIdentity hB h.1 (ui h (mt (hT' x).2 hx)) ⟨s, hs, hg⟩ (fx hB x))⟩, pu x hx⟩⟩
  obtain ⟨A, A₀, -, -, b3, b4, b5⟩ := core (S := {V.1}) hT (p1 fundamentalIdentity_holds f0_holds₂ p0) hB hr (T.finite_toSet.image _) h (b y).2 (Set.singleton_subset_iff.2 ((hT' V).1 hV))
    ((hb y).1 ▸ ⟨(hT' y).1 hy, fun z => ne (Subtype.ext z)⟩) ⟨g, trivial, c, g1, c1, e⟩ fun _ _ => rfl
  have q0 : (0 : ℝ) < Nat.card ka := Nat.cast_pos.2 Nat.card_pos
  obtain rfl : D = A₀ + D' := MultisetOfRthRoots.inj L.1 (fun z => (Multiset.mem_add.1 z).elim b3.1 fun z => q0.ne (by simpa using d2 0 z)) fun n hn => by
    have := (L.2 n hn).symm.trans (b3.2 n hn)
    rw [show psm (0 : Multiset (PadicAlgClosure₃ l)) n = 0 from rfl] at this
    rw [MultisetOfRthRoots.psm_add_eq]; linear_combination -this
  choose! U Uv u1 _ u3 using fun s (hs : s ≠ ⊤) => duality_three_holds l _ ka K hB ⊤ s _ _ O hs (isEllAdicRepUnramifiedOff_mono h (Set.subset_univ _))
  have w := b5 U u1
  rw [b4, local_factor_eq_expand b hb {V} U (fun x => U (b x).1.out) (fun x hx => ⟨by rw [Finset.mem_singleton.1 hx]; rfl, rfl⟩)
    fun x hx z => (hx (Finset.mem_singleton.2 (Subtype.ext z))).elim] at w
  replace w := dvd_of_expand_dvd_expand (r1 hB hr) w
  rw [loc, Finset.prod_singleton] at w
  have ha := (ey (u1 _ (b V).2) a).2 ha
  have a0 : a ≠ 0 := fun z => (u3 _ (b V).2).2 (Multiset.mem_add.2 (.inl (z ▸ ha)))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (d1 hB V)
  have := eval_dvd (x := z) ((Multiset.dvd_prod (Multiset.mem_map_of_mem _ ha)).trans w)
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, hz, mul_inv_cancel₀ a0, sub_self, zero_dvd_iff, pp, eval_multiset_prod, Multiset.map_map,
    Multiset.prod_eq_zero_iff, Multiset.mem_map, Function.comp_def] at this
  obtain ⟨x, x1, x2⟩ := this
  have : a = x ^ V.deg := by
    rw [eq_comm, ← mul_inv_eq_one₀ a0, ← hz, ← mul_pow, ← sub_eq_zero.1 x2, one_pow]
  rw [this, map_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (d1' x (Multiset.mem_add.2 (.inl x1))).le _
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InertiaEigenvalueBound
