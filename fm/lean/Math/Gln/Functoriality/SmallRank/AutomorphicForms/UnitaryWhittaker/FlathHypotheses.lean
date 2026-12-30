import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SymplecticMatrixDatum
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
structure Hyp (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) : Prop where
  pl : PlaceDecomposition ψ n
  sm : SmoothedVectorProperties ψ m
  lw : LocalWhittakerUniqueness₂ ψ n
  me : StMeas (unitaryDatumG E n)
  de : StDec (unitaryDatumG E n)
  n1 : 1 ≤ n
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem pC_eq_one_of_mem_finiteAdelic {h : AdelicOddUnitary E n} (hh : h ∈ FiniteAdelicSubgroup E n) (w) : archimedeanProjection w h = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hh w)
theorem pV_eq_one_of_mem_Ginf {h : AdelicOddUnitary E n} (hh : h ∈ ArchimedeanUnitarySubgroup E n) (v) : pV v h = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hh v)
theorem Hyp.ext (H : Hyp ψ m) {g g' : AdelicOddUnitary E n} (h1 : ∀ w, archimedeanProjection w g = archimedeanProjection w g') (h2 : ∀ v, pV v g = pV v g') : g = g' :=
  H.pl.2.2.1 g g' h1 h2
theorem Hyp.comm (H : Hyp ψ m) {a b : AdelicOddUnitary E n} (ha : a ∈ ArchimedeanUnitarySubgroup E n) (hb : b ∈ FiniteAdelicSubgroup E n) : a * b = b * a :=
  H.ext (fun w => by simp only [map_mul, pC_eq_one_of_mem_finiteAdelic hb, mul_one, one_mul]) fun v => by
    simp only [map_mul, pV_eq_one_of_mem_Ginf ha, mul_one, one_mul]
theorem Hyp.dec (H : Hyp ψ m) (h : AdelicOddUnitary E n) : ∃ a ∈ ArchimedeanUnitarySubgroup E n, ∃ b ∈ FiniteAdelicSubgroup E n, h = a * b := by
  obtain ⟨e, he⟩ := H.pl.2.2.2.2.1
  exact ⟨_, (e.symm h).1.2, _, (e.symm h).2.2, (e.apply_symm_apply h).symm.trans (he _)⟩
abbrev j1 : ArchimedeanUnitarySubgroup E n →* AdelicOddUnitary E n := (ArchimedeanUnitarySubgroup E n).subtype
abbrev j2 : FiniteAdelicSubgroup E n →* AdelicOddUnitary E n := (FiniteAdelicSubgroup E n).subtype
theorem Hyp.rp (H : Hyp ψ m) : ∃ R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n),
    (∀ v h, R.ev v h = pV v h.1) ∧ ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v := H.pl.2.2.2.2.2.1
theorem Hyp.fl (H : Hyp ψ m) : LocalHarmonicAnalysis.Fl (j1 (E := E) (n := n)) j2 := by
  obtain ⟨e, he⟩ := H.pl.2.2.2.2.1
  obtain ⟨R, -, -⟩ := H.rp
  exact {
    c1 := continuous_subtype_val
    c2 := continuous_subtype_val
    comm := fun a b => H.comm a.2 b.2
    surj := fun h => ⟨(e.symm h).1, (e.symm h).2, (e.apply_symm_apply h).symm.trans (he _)⟩
    lg := R.lgH
    nb := fun J Jo => by
      refine mem_of_superset ((e.toHomeomorph.isOpenMap _ (isOpen_univ.prod Jo)).mem_nhds
        ⟨(1, 1), ⟨trivial, J.one_mem⟩, by simp⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2, hx.2, he x⟩ }
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B]
def rI {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    GL ι A ≃* GL κ A := Units.mapEquiv (Matrix.reindexAlgEquiv A A e).toMulEquiv
def rG : GG n A →* GL (Fin (2 * n + 1)) A := (rI (ixE n)).toMonoidHom.comp (Subgroup.subtype _)
theorem reindexGL_apply₃ (g : GG n A) (a b) : (rG g).val a b = UnitaryLift.mat g ((ixE n).symm a) ((ixE n).symm b) := rfl
theorem reindexGL_apply_index₂ (g : GG n A) (a b) : (rG g).val (ixE n a) (ixE n b) = UnitaryLift.mat g a b := by
  rw [reindexGL_apply₃, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem borelWeight_eq_sub_index₂ (a : OddUnitaryIndex n) : UnitaryLift.wG (SymplecticTransfer.wtB n) a = (n : ℤ) - (ixE n a).1 := by
  rcases a with (i | i) | i
  · rfl
  · have := i.2
    show (i : ℤ) - n = n - ((2 * n - i : ℕ) : ℤ); omega
  · show (0 : ℤ) = (n : ℤ) - ((n : ℕ) : ℤ); simp
theorem mem_unipotent_iff_unitriangular₃ {g : GG n A} : g ∈ OddUnitaryBorelRadical n A ↔ SymplecticTransfer.UniT (rG g) := by
  rw [OddUnitaryBorelRadical, UnitaryLift.unitaryUnipotentRadical, Subgroup.mem_subgroupOf, SymplecticTransfer.mem_unipotentRadicalGL]
  simp only [SymplecticTransfer.Rad, SymplecticTransfer.UniT, (ixE n).surjective.forall, reindexGL_apply_index₂, borelWeight_eq_sub_index₂, one_apply, EmbeddingLike.apply_eq_iff_eq,
    Fin.le_def]
  exact forall₂_congr fun a b => imp_congr (by omega) Iff.rfl
theorem whittakerArg_eq_sum_superdiagonal (g : GG n A) : UnitaryLift.whittakerArgument g = ∑ i : Fin n, (rG g).val ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [UnitaryLift.whittakerArgument, SymplecticTransfer.supA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, SymplecticTransfer.eA]
  by_cases h : (i : ℕ) + 1 = n
  · rw [if_pos h, one_mul, Finset.sum_eq_zero fun j _ => if_neg (by omega), zero_add, ← reindexGL_apply_index₂]
    exact congrArg _ (Fin.ext h.symm)
  · rw [if_neg h, zero_mul, add_zero, Finset.sum_eq_single ⟨i + 1, by omega⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm))
      (by simp), if_pos rfl]
    exact (reindexGL_apply_index₂ g (.inl (.inl i)) (.inl (.inl ⟨i + 1, by omega⟩))).symm
theorem ent_mul {ι : Type} [Fintype ι] [LinearOrder ι] {u u' : GL ι A} (h : SymplecticTransfer.UniT u) (h' : SymplecticTransfer.UniT u') {i j : ι}
    (hij : i ⋖ j) : (u * u').val i j = u.val i j + u'.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i j hij.ne]
  · rw [h i i le_rfl, h' j j le_rfl]; simp [add_comm]
  · intro c _ hc
    by_cases hci : c ≤ i
    · rw [h i c hci, Matrix.one_apply_ne hc.1.symm, zero_mul]
    · have : j ≤ c := not_lt.1 (hij.2 (not_le.1 hci))
      rw [h' c j this, Matrix.one_apply_ne hc.2, mul_zero]
  · simp
  · simp
theorem whittakerArg_mul {x y : GG n A} (hx : x ∈ OddUnitaryBorelRadical n A) (hy : y ∈ OddUnitaryBorelRadical n A) : UnitaryLift.whittakerArgument (x * y) = UnitaryLift.whittakerArgument x + UnitaryLift.whittakerArgument y := by
  rw [whittakerArg_eq_sum_superdiagonal, whittakerArg_eq_sum_superdiagonal, whittakerArg_eq_sum_superdiagonal, ← Finset.sum_add_distrib, map_mul]
  exact Finset.sum_congr rfl fun i _ => ent_mul (mem_unipotent_iff_unitriangular₃.1 hx) (mem_unipotent_iff_unitriangular₃.1 hy)
    (by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq])
theorem whittakerArg_one : UnitaryLift.whittakerArgument (1 : GG n A) = 0 := by
  have := whittakerArg_mul (one_mem (OddUnitaryBorelRadical n A)) (one_mem (OddUnitaryBorelRadical n A)); rw [mul_one] at this
  have h2 : UnitaryLift.whittakerArgument (1 : GG n A) + UnitaryLift.whittakerArgument (1 : GG n A) = UnitaryLift.whittakerArgument (1 : GG n A) + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2
theorem whittakerArg_map (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (g : GG n A) :
    UnitaryLift.whittakerArgument (oddUnitaryMap f hf g) = f (UnitaryLift.whittakerArgument g) := by
  rw [whittakerArg_eq_sum_superdiagonal, whittakerArg_eq_sum_superdiagonal, map_sum]; rfl
end gen
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem mem_unipotent_iff_radical {A : Type} [CommRing A] [StarRing A] {g : GG n A} : g ∈ OddUnitaryBorelRadical n A ↔ Rad (wG (wtB n)) (UnitaryLift.mat g) :=
  Subgroup.mem_subgroupOf.trans SymplecticTransfer.mem_unipotentRadicalGL
theorem one_ap {ι A B : Type} [DecidableEq ι] [CommRing A] [CommRing B] (f : A →+* B) (a b : ι) :
    f ((1 : Matrix ι ι A) a b) = (1 : Matrix ι ι B) a b := by
  rw [one_apply, one_apply]; split_ifs <;> simp
theorem mem_adelicUnipotent_of_finite {y : AdelicOddUnitary E n} (hC : ∀ w, archimedeanProjection w y = 1) (hV : ∀ v, pV v y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : y ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  rw [mem_unipotent_iff_radical]
  intro a b hab
  refine LocalHarmonicAnalysis.FlathNumberField.adele_ext_of_components (fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))
    (fun w => ?_) (fun w => ?_)
  · have h := congrArg (fun g : RealOddUnitary n => g.1.val a b) (hC w)
    have e : eC w (UnitaryLift.mat y a b) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℂ) a b := h
    rw [e, one_ap]
  · have h := mem_unipotent_iff_radical.1 (hV (orb w)) a b hab
    have e : prA (orb w) (UnitaryLift.mat y a b) = prA (orb w) ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AdeleRingProduct E)) a b) := h.trans (one_ap _ a b).symm
    exact congrFun e (atO w)
section emb
variable (R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)) (hR : ∀ v h, R.ev v h = pV v h.1)
include hR
theorem finiteProjection_localEmb (v : V E) (x : LocalOddUnitary n v) : pV v (R.emb v x).1 = x := (hR _ _).symm.trans (R.ev_emb v x)
theorem pV_emb_eq_one_of_ne {v v' : V E} (h : v' ≠ v) (x : LocalOddUnitary n v) : pV v' (R.emb v x).1 = 1 :=
  (hR _ _).symm.trans (R.ev_ne v v' x h)
omit hR in
theorem complexProjection_localEmb (v : V E) (x : LocalOddUnitary n v) (w) : archimedeanProjection w (R.emb v x).1 = 1 := pC_eq_one_of_mem_finiteAdelic (R.emb v x).2 w
theorem localEmb_mem_unipotent {v : V E} {x : LocalOddUnitary n v} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : (R.emb v x).1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) :=
  mem_adelicUnipotent_of_finite (complexProjection_localEmb R v x) fun v' => by
    by_cases h : v' = v
    · subst h; rw [finiteProjection_localEmb R hR]; exact hx
    · rw [pV_emb_eq_one_of_ne R hR h]; exact one_mem _
end emb
theorem semilocalCharacter_zero {v : V E} (χ : Psi v) : semilocalAddChar₂ χ 0 = 1 := by simp [semilocalAddChar₂]
theorem re_one (w : AutomorphicRepresentationsGL.CP E) : ψ.re w (1 : RealOddUnitary n) = 1 := by
  have : UnitaryLift.whittakerArgument (A := ℂ) (1 : RealOddUnitary n) = 0 := whittakerArg_one
  simp only [UnramifiedTraceCharacter.re, this, Pi.single_zero, Prod.mk_zero_zero, AddChar.map_zero_eq_one]
theorem Hyp.whittakerCharacter_eq_prod (H : Hyp ψ m) {u : AdelicOddUnitary E n} (hu : u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) :
    ψ.χ (UnitaryLift.whittakerArgument u) = (∏ w, ψ.re w (archimedeanProjection w u)) * ∏ᶠ v, semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v u)) :=
  H.pl.2.2.2.2.2.2.2.2.1 u hu
theorem Hyp.chi_emb (H : Hyp ψ m) {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
    {v : V E} {x : LocalOddUnitary n v} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : ψ.χ (UnitaryLift.whittakerArgument (R.emb v x).1) = semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x) := by
  rw [H.whittakerCharacter_eq_prod (localEmb_mem_unipotent R hR hx)]
  simp only [complexProjection_localEmb, re_one, Finset.prod_const_one, one_mul]
  rw [finprod_eq_single _ v fun v' h => by rw [pV_emb_eq_one_of_ne R hR h, whittakerArg_one, semilocalCharacter_zero], finiteProjection_localEmb R hR]
instance : Countable (GG n E) := by
  have : Countable (GL (OddUnitaryIndex n) E) := AutomorphicRepresentationsGL.glCount
  infer_instance
instance : Countable (ΓG E n) := by
  have : Countable (Set.range (rationalPointsToAdelic₂ : GG n E →* AdelicOddUnitary E n)) := (Set.countable_range _).to_subtype
  exact this
instance : Countable ((ΓG E n).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E))) :=
  Function.Injective.countable (f := fun x : (ΓG E n).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E)) => (⟨x.1.1, x.2⟩ : ΓG E n))
    fun a b e => Subtype.ext (Subtype.ext (by simpa using congrArg (fun z : ΓG E n => (z : AdelicOddUnitary E n)) e))
theorem chi_rat {γ : AdelicOddUnitary E n} (h : γ ∈ ΓG E n) : ψ.χ (UnitaryLift.whittakerArgument γ) = 1 := by
  obtain ⟨q, rfl⟩ := h
  show ψ.χ (UnitaryLift.whittakerArgument (oddUnitaryMap (φK E) φK_star q)) = 1
  rw [whittakerArg_map]; exact ψ.ps.rat _
theorem chi_mul {x y : AdelicOddUnitary E n} (hx : x ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (hy : y ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) :
    ψ.χ (UnitaryLift.whittakerArgument (x * y)) = ψ.χ (UnitaryLift.whittakerArgument x) * ψ.χ (UnitaryLift.whittakerArgument y) := by
  rw [whittakerArg_mul hx hy, AddChar.map_add_eq_mul]
theorem Hyp.nuR (H : Hyp ψ m) : m.ν.IsMulRightInvariant :=
  (H.me.2.2.2.2 (wG (wtB n)) (fun i => (unitaryDatumG E n).neg i) fun i j h => h).2 m.ν m.q.1
theorem continuous_whittakerArg : Continuous fun g : AdelicOddUnitary E n => UnitaryLift.whittakerArgument g := by
  have hm : Continuous fun g : AdelicOddUnitary E n => UnitaryLift.mat g := Units.continuous_val.comp continuous_subtype_val
  simp_rw [whittakerArg_eq_sum_superdiagonal, reindexGL_apply₃]
  exact continuous_finsetSum _ fun i _ => (continuous_apply _).comp ((continuous_apply _).comp hm)
theorem chi_cont : Continuous fun g : AdelicOddUnitary E n => ψ.χ (UnitaryLift.whittakerArgument g) := ψ.ps.cont.comp continuous_whittakerArg
theorem F_fin : IsFiniteMeasure (m.ν.restrict m.F) := ⟨by simp [m.q.2.2.1]⟩
variable {φ φ' : AdelicOddUnitary E n → ℂ}
theorem W_int (hc : Continuous φ) (g : AdelicOddUnitary E n) :
    Integrable (fun u : OddUnitaryBorelRadical n (AdeleRingProduct E) => φ (u.1 * g) * ψ.χ (UnitaryLift.whittakerArgument u.1)) (m.ν.restrict m.F) := by
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  have := m.q.1
  exact (ContinuousOn.integrableOn_compact hK ((hc.comp (continuous_subtype_val.mul
    continuous_const)).mul (chi_cont.comp continuous_subtype_val)).continuousOn).mono_set hE
theorem W_add (hc : Continuous φ) (hc' : Continuous φ') (g : AdelicOddUnitary E n) :
    UnitaryLift.Wφ ψ m (φ + φ') g = UnitaryLift.Wφ ψ m φ g + UnitaryLift.Wφ ψ m φ' g := by
  simp only [UnitaryLift.Wφ, Pi.add_apply, add_mul]
  exact integral_add (W_int hc g) (W_int hc' g)
theorem W_smul (c : ℂ) (g : AdelicOddUnitary E n) : UnitaryLift.Wφ ψ m (c • φ) g = c * UnitaryLift.Wφ ψ m φ g := by
  simp only [UnitaryLift.Wφ, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem W_le {g : AdelicOddUnitary E n} {C : ℝ} (h : ∀ x, ‖φ x‖ ≤ C) : ‖UnitaryLift.Wφ ψ m φ g‖ ≤ C := by
  have := F_fin (m := m)
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp [Measure.real, m.q.2.2.1])
  exact Eventually.of_forall fun u => by rw [norm_mul, ψ.ps.nrm, mul_one]; exact h _
theorem W_left (H : Hyp ψ m) (hf : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) {a : AdelicOddUnitary E n}
    (ha : a ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : AdelicOddUnitary E n) : UnitaryLift.Wφ ψ m φ (a * g) = (ψ.χ (UnitaryLift.whittakerArgument a))⁻¹ * UnitaryLift.Wφ ψ m φ g := by
  have := m.q.1
  have := H.nuR
  have := WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right m.q.2.1 (f := fun u : OddUnitaryBorelRadical n (AdeleRingProduct E) => φ (u.1 * g) * ψ.χ (UnitaryLift.whittakerArgument u.1)) (fun γ h u => by
    have h' : γ.1 ∈ ΓG E n := h
    simp only [Subgroup.coe_mul, mul_assoc, hf _ h', chi_mul γ.2 u.2, chi_rat h', one_mul]) ⟨a, ha⟩
  rw [UnitaryLift.Wφ, UnitaryLift.Wφ, ← this, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, chi_mul u.2 ha]
  have : ψ.χ (UnitaryLift.whittakerArgument a) ≠ 0 := ψ.ps.ne _
  field_simp
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem Hyp.ΓG_eq (H : Hyp ψ m) : ΓG E n = ΓU (OddFormMatrix n (AdeleRingProduct E)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := H.pl; exact h
theorem Hyp.𝒩G_eq (H : Hyp ψ m) : 𝒩G E n = (unitaryDatumG E n).𝒩 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := H.pl; exact h
theorem Hyp.rinv (H : Hyp ψ m) : m.μ.IsMulRightInvariant := (H.me.2.2.2.1 m.μ m.haar).1
theorem Hyp.Γfin (H : Hyp ψ m) : ∀ K : Set (AdelicOddUnitary E n), IsCompact K → (K ∩ (ΓG E n : Set (AdelicOddUnitary E n))).Finite := by
  rw [H.ΓG_eq]; exact H.me.2.2.1
theorem Hyp.measure_fundamentalDomain_lt_top₂ (H : Hyp ψ m) : m.μ m.D < ⊤ :=
  (H.me.2.2.2.1 m.μ m.haar).2.2 m.D (by rw [← H.ΓG_eq]; exact m.fd)
theorem Hyp.smoother (H : Hyp ψ m) : LocalHarmonicAnalysis.Smoother (ΓG E n) (𝒩G E n) m.μ m.D := by
  have := ((H.de m.μ m.haar).2.2.2 m.D (by rw [← H.ΓG_eq]; exact m.fd)).1
  rwa [← H.ΓG_eq, ← H.𝒩G_eq] at this
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)}
def piS (H : Hyp ψ m) (hσ : IsCusp m σ) : URep (AdelicOddUnitary E n) := LocalHarmonicAnalysis.hsURep hσ m.fd H.Γfin
def iS (H : Hyp ψ m) (hσ : IsCusp m σ) : σ →ₗ[ℂ] (piS H hσ).E := jH hσ.1
variable (H : Hyp ψ m) (hσ : IsCusp m σ)
theorem iS_inj : Function.Injective (iS H hσ) := hilbertEmbedding_injective hσ.1 m.fd
theorem inclusion_rightTranslate (g φ) : (piS H hσ).ρ g (iS H hσ φ) = iS H hσ (rtL hσ.1 g φ) := π0_j hσ.1 m.fd g φ
theorem compactApproximateIdentity₂ : LocalHarmonicAnalysis.CompactApproximateIdentity (ur (piS H hσ)) m.μ := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother hσ.1 m.fd H.Γfin H.measure_fundamentalDomain_lt_top₂ H.smoother
theorem exR : (∃ E' : URep (ArchimedeanUnitarySubgroup E n), JSp E' (ur (piS H hσ)) j1 j2 ≠ ⊥) ∧
    ∀ E' : URep (ArchimedeanUnitarySubgroup E n), BoundedIntertwiners E' (ur (piS H hσ)) j1 ≠ ⊥ → ∃ ip, FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip :=
  LocalHarmonicAnalysis.unitaryFlathProperty_holds _ _ _ _ H.fl (piS H hσ) m.μ (compactApproximateIdentity₂ H hσ)
def WhittakerFunctionalAtOne : σ →ₗ[ℂ] ℂ where
  toFun φ := UnitaryLift.Wφ ψ m φ.1 1
  map_add' a b := W_add (hσ.1.1 a.2).1 (hσ.1.1 b.2).1 1
  map_smul' c a := W_smul c 1
def rep : (ur (piS H hσ)).E →ₗ[ℂ] σ :=
  ((iS H hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (iS_inj H hσ))).choose
theorem rep_j (φ) : rep H hσ (iS H hσ φ) = φ := DFunLike.congr_fun
  ((iS H hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (iS_inj H hσ))).choose_spec φ
def W0 : (ur (piS H hσ)).E →ₗ[ℂ] ℂ := WhittakerFunctionalAtOne (ψ := ψ) hσ ∘ₗ rep H hσ
theorem W0_eq (φ : σ) (g) : W0 (ψ := ψ) H hσ ((piS H hσ).ρ g (iS H hσ φ)) = UnitaryLift.Wφ ψ m φ.1 g := by
  rw [inclusion_rightTranslate, W0, LinearMap.comp_apply, rep_j]
  show UnitaryLift.Wφ ψ m (rt g φ.1) 1 = _
  simp only [UnitaryLift.Wφ, rt, mul_one]
attribute [irreducible] W0
abbrev EmbeddedFormsRange : Submodule ℂ (ur (piS H hσ)).E := LinearMap.range (iS H hσ)
theorem rtX : ∀ g, ∀ x ∈ EmbeddedFormsRange H hσ, (piS H hσ).ρ g x ∈ EmbeddedFormsRange H hσ := by
  rintro g _ ⟨φ, rfl⟩; exact ⟨_, (inclusion_rightTranslate H hσ g φ).symm⟩
theorem whittakerFunctional_unipotent {x} (hx : x ∈ EmbeddedFormsRange H hσ) {a} (ha : a ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) :
    W0 (ψ := ψ) H hσ ((piS H hσ).ρ a x) = (ψ.χ (UnitaryLift.whittakerArgument a))⁻¹ * W0 (ψ := ψ) H hσ x := by
  obtain ⟨φ, rfl⟩ := hx
  have := W_left H (hσ.1.1 φ.2).2.1 ha 1
  rw [mul_one, ← W0_eq H hσ, ← W0_eq H hσ, map_one] at this
  exact this
theorem mem_smoothedVectors_iff_isFiniteSmooth (φ : σ) : iS H hσ φ ∈ OpenFixedVectors (ur (piS H hσ)) j2 ↔ IsFiniteSmooth φ.1 := by
  let S : Subgroup (FiniteAdelicSubgroup E n) :=
    { carrier := {h | rt h.1 φ.1 = φ.1}
      one_mem' := funext fun g => congrArg φ.1 (mul_one g)
      mul_mem' := fun {a b} ha hb => funext fun g => by
        have := congrFun hb (g * a.1)
        simp only [rt, mul_assoc, Subgroup.coe_mul] at this ⊢
        exact this.trans (congrFun ha g)
      inv_mem' := fun {a} ha => funext fun g => by
        have := congrFun ha (g * a.1⁻¹)
        simp only [rt, mul_assoc, inv_mul_cancel, mul_one, Subgroup.coe_inv] at this ⊢
        exact this.symm }
  refine ⟨fun h => S.isOpen_of_mem_nhds (Eventually.mono h fun k hk => ?_), fun h => ?_⟩
  · exact congrArg Subtype.val (iS_inj H hσ ((inclusion_rightTranslate H hσ _ φ).symm.trans hk))
  · exact mem_of_superset (h.mem_nhds S.one_mem) fun k hk =>
      (inclusion_rightTranslate H hσ _ φ).trans (congrArg _ (Subtype.ext hk))
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
namespace AbstractRestrictedProduct
open SymplecticTransfer
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] {H : Type} [Group H]
  [TopologicalSpace H] {R : LocalHarmonicAnalysis.RestrictedProductData I G H}
theorem emb_comm (R : LocalHarmonicAnalysis.RestrictedProductData I G H) {v v' : I} (h : v ≠ v') (x : G v) (y : G v') :
    R.emb v x * R.emb v' y = R.emb v' y * R.emb v x :=
  R.ext _ _ fun w => by
    by_cases e : w = v
    · subst e; rw [map_mul, map_mul, R.ev_emb, R.ev_ne v' w y h, mul_one, one_mul]
    · by_cases e' : w = v'
      · subst e'; rw [map_mul, map_mul, R.ev_emb, R.ev_ne v w x e, mul_one, one_mul]
      · rw [map_mul, map_mul, R.ev_ne v w x e, R.ev_ne v' w y e']
theorem fin_supp {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)} {W : ∀ v, G v → ℂ} (hW : R.Pure 𝒰 W) (v0 : I) (h : H)
    (hh : ∀ v ≠ v0, R.ev v h = 1) : (Function.mulSupport fun v => W v (R.ev v h)).Finite :=
  ((Filter.eventually_cofinite.1 hW.2).insert v0).subset fun v hv => by
    by_contra hc
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact Function.mem_mulSupport.1 hv (by show W v (R.ev v h) = 1; rw [hh v hc.1]; exact hc.2.1)
theorem pure_emb {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)} {W : ∀ v, G v → ℂ} (hW : R.Pure 𝒰 W) (v0 : I) (x : G v0) :
    ∏ᶠ v, W v (R.ev v (R.emb v0 x)) = W v0 x * ∏ᶠ (v) (_ : v ≠ v0), W v 1 := by
  rw [← mul_finprod_cond_ne v0 (fin_supp hW v0 _ fun v hv => R.ev_ne v0 v x hv), R.ev_emb]
  congr 1
  exact finprod_congr fun v => finprod_congr fun hv => by rw [R.ev_ne v0 v x hv]
theorem span_emb {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)} (v0 : I) {P : H → ℂ} (hP : P ∈ R.Span 𝒰) :
    (fun x => P (R.emb v0 x)) ∈ 𝒰 v0 := by
  let L : (H → ℂ) →ₗ[ℂ] (G v0 → ℂ) := LinearMap.funLeft ℂ ℂ (R.emb v0)
  have : R.Span 𝒰 ≤ (𝒰 v0).comap L := Submodule.span_le.2 fun P hP => by
    obtain ⟨W, hW, rfl⟩ := hP
    show (fun x => ∏ᶠ v, W v (R.ev v (R.emb v0 x))) ∈ 𝒰 v0
    simp_rw [pure_emb hW v0]
    have e : (fun x => W v0 x * ∏ᶠ (v) (_ : v ≠ v0), W v 1) = (∏ᶠ (v) (_ : v ≠ v0), W v 1) • W v0 :=
      funext fun x => by simp [mul_comm]
    rw [e]; exact Submodule.smul_mem _ _ (hW.1 v0)
  exact this hP
theorem finprod_ne {ι : Type} {f : ι → ℂ} (h : ∀ i, f i ≠ 0) : ∏ᶠ i, f i ≠ 0 := by
  classical
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]; exact Finset.prod_ne_zero_iff.2 fun i _ => h i
  · rw [finprod_of_infinite_mulSupport hf]; exact one_ne_zero
theorem exists_pure_apply_one_ne_zero (R : LocalHarmonicAnalysis.RestrictedProductData I G H) {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)} (h1 : ∀ v, IsRightInvariantSpace (𝒰 v) ∧ 𝒰 v ≠ ⊥)
    (h2 : ∀ᶠ v in cofinite, ∃ W ∈ 𝒰 v, LocalHarmonicAnalysis.Sph (R.Kc v 0) W) :
    ∃ W0 : ∀ v, G v → ℂ, R.Pure 𝒰 W0 ∧ ∀ v, W0 v 1 ≠ 0 := by
  classical
  have nz : ∀ v, ∃ W ∈ 𝒰 v, W 1 ≠ 0 := fun v => by
    obtain ⟨W, hW, h0⟩ := (Submodule.ne_bot_iff _).1 (h1 v).2
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    exact ⟨rt g W, (h1 v).1 g W hW, by simpa [rt] using hg⟩
  choose Wn hWn hWn0 using nz
  refine ⟨fun v => if h : ∃ W ∈ 𝒰 v, LocalHarmonicAnalysis.Sph (R.Kc v 0) W then h.choose else Wn v,
    ⟨fun v => ?_, h2.mono fun v h => ?_⟩, fun v => ?_⟩
  · dsimp only; split_ifs with h
    exacts [h.choose_spec.1, hWn v]
  · dsimp only; rw [dif_pos h]; exact h.choose_spec.2
  · dsimp only; split_ifs with h
    · rw [h.choose_spec.2.1]; exact one_ne_zero
    · exact hWn0 v
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y} {Λ : Y →ₗ[ℂ] ℂ}
  {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)}
theorem upd (o : ∀ W, R.Pure 𝒰 W → ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (R.ev v h)) {W0 : ∀ v, G v → ℂ}
    (hW0 : R.Pure 𝒰 W0) (v0 : I) {W} (hW : W ∈ 𝒰 v0) :
    ∃ y, (fun x => Λ (τ (R.emb v0 x) y)) = (∏ᶠ (v) (_ : v ≠ v0), W0 v 1) • W := by
  classical
  have p : R.Pure 𝒰 (Function.update W0 v0 W) := ⟨fun v => by
      by_cases e : v = v0
      · subst e; rw [Function.update_self]; exact hW
      · rw [Function.update_of_ne e]; exact hW0.1 v,
    (hW0.2.and (Filter.eventually_cofinite_ne v0)).mono fun v h => by rw [Function.update_of_ne h.2]; exact h.1⟩
  obtain ⟨y, hy⟩ := o _ p
  refine ⟨y, funext fun x => ?_⟩
  rw [hy, pure_emb p, Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  exact finprod_congr fun v => finprod_congr fun hv => by rw [Function.update_of_ne hv]
theorem C_ne {W0 : ∀ v, G v → ℂ} (hW1 : ∀ v, W0 v 1 ≠ 0) (v0 : I) : ∏ᶠ (v) (_ : v ≠ v0), W0 v 1 ≠ 0 :=
  finprod_ne fun v => by classical rw [finprod_eq_if]; split_ifs <;> simp [hW1 v]
def LocalMatrixCoefficientMap (τ : Representation ℂ H Y) (Λ : Y →ₗ[ℂ] ℂ) (R : LocalHarmonicAnalysis.RestrictedProductData I G H) (v0 : I) : Y →ₗ[ℂ] (G v0 → ℂ) where
  toFun y x := Λ (τ (R.emb v0 x) y)
  map_add' a b := funext fun x => by simp
  map_smul' c a := funext fun x => by simp
theorem wm3 {N : ∀ v, Set (G v)} {χ : ∀ v, G v → ℂ} (hsp : ∀ y, (fun h => Λ (τ h y)) ∈ R.Span 𝒰)
    (l : ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∃ c : ℂ, Λ' = c • Λ) (hΛ : R.IsWhittakerAtEveryPlace N χ τ Λ)
    (o : ∀ W, R.Pure 𝒰 W → ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (R.ev v h)) {W0 : ∀ v, G v → ℂ}
    (hW0 : R.Pure 𝒰 W0) (hW1 : ∀ v, W0 v 1 ≠ 0) (v0 : I) (lam : (G v0 → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ x ∈ N v0, ∀ W ∈ 𝒰 v0, lam (rt x W) = χ v0 x * lam W) : ∃ c : ℂ, ∀ W ∈ 𝒰 v0, lam W = c * W 1 := by
  have hF : ∀ y, LocalMatrixCoefficientMap τ Λ R v0 y ∈ 𝒰 v0 := fun y => span_emb v0 (hsp y)
  have wh : R.IsWhittakerAtEveryPlace N χ τ (lam ∘ₗ LocalMatrixCoefficientMap τ Λ R v0) := fun v u hu y => by
    show lam (LocalMatrixCoefficientMap τ Λ R v0 (τ (R.emb v u) y)) = χ v u * lam (LocalMatrixCoefficientMap τ Λ R v0 y)
    by_cases e : v = v0
    · subst e
      have : LocalMatrixCoefficientMap τ Λ R v (τ (R.emb v u) y) = rt u (LocalMatrixCoefficientMap τ Λ R v y) := funext fun x => by
        show Λ (τ (R.emb v x) (τ (R.emb v u) y)) = Λ (τ (R.emb v (x * u)) y)
        rw [map_mul, map_mul, Module.End.mul_apply]
      rw [this]; exact hl u hu _ (hF y)
    · have : LocalMatrixCoefficientMap τ Λ R v0 (τ (R.emb v u) y) = χ v u • LocalMatrixCoefficientMap τ Λ R v0 y := funext fun x => by
        show Λ (τ (R.emb v0 x) (τ (R.emb v u) y)) = χ v u * Λ (τ (R.emb v0 x) y)
        rw [← Module.End.mul_apply, ← map_mul, ← emb_comm R e, map_mul, Module.End.mul_apply, hΛ v u hu]
      rw [this, map_smul, smul_eq_mul]
  obtain ⟨c, hc⟩ := l _ wh
  refine ⟨c, fun W hW => ?_⟩
  obtain ⟨y, hy⟩ := upd o hW0 v0 hW
  have e1 : LocalMatrixCoefficientMap τ Λ R v0 y = (∏ᶠ (v) (_ : v ≠ v0), W0 v 1) • W := hy
  have e2 : Λ y = (∏ᶠ (v) (_ : v ≠ v0), W0 v 1) * W 1 := by
    have := congrFun hy 1
    simp only [map_one, Module.End.one_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have := LinearMap.congr_fun hc y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, e1, map_smul, smul_eq_mul, e2] at this
  have h0 := C_ne hW1 v0
  have : (∏ᶠ (v) (_ : v ≠ v0), W0 v 1) * (lam W - c * W 1) = 0 := by rw [mul_sub]; rw [this]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
theorem uniq_le {𝒰' : ∀ v, Submodule ℂ (G v → ℂ)} (hsp' : ∀ y, (fun h => Λ (τ h y)) ∈ R.Span 𝒰')
    (o : ∀ W, R.Pure 𝒰 W → ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (R.ev v h)) {W0 : ∀ v, G v → ℂ}
    (hW0 : R.Pure 𝒰 W0) (hW1 : ∀ v, W0 v 1 ≠ 0) (v0 : I) : 𝒰 v0 ≤ 𝒰' v0 := fun W hW => by
  obtain ⟨y, hy⟩ := upd o hW0 v0 hW
  have h1 : LocalMatrixCoefficientMap τ Λ R v0 y ∈ 𝒰' v0 := span_emb v0 (hsp' y)
  have e1 : LocalMatrixCoefficientMap τ Λ R v0 y = (∏ᶠ (v) (_ : v ≠ v0), W0 v 1) • W := hy
  rw [e1] at h1
  have := Submodule.smul_mem _ (∏ᶠ (v) (_ : v ≠ v0), W0 v 1)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ (C_ne hW1 v0), one_smul] at this
theorem pure_span (hi : Irred τ) (h0 : Λ ≠ 0) (hsp : ∀ y, (fun h => Λ (τ h y)) ∈ R.Span 𝒰)
    (o : ∀ W, R.Pure 𝒰 W → ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (R.ev v h)) (y : Y) :
    y ∈ Submodule.span ℂ {y' | ∃ W, R.Pure 𝒰 W ∧ ∀ h, Λ (τ h y') = ∏ᶠ v, W v (R.ev v h)} := by
  let Φ : Y →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun y h => Λ (τ h y)
      map_add' := fun a b => funext fun h => by simp
      map_smul' := fun c a => funext fun h => by simp }
  have inv : ∀ g, ∀ ξ ∈ LinearMap.ker Φ, τ g ξ ∈ LinearMap.ker Φ := fun g ξ hξ => by
    have hξ : (fun h => Λ (τ h ξ)) = 0 := hξ
    show (fun h => Λ (τ h (τ g ξ))) = 0
    funext h
    rw [← Module.End.mul_apply, ← map_mul]; exact congrFun hξ (h * g)
  have inj : Function.Injective Φ := by
    rcases hi.2 _ inv with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exfalso; apply h0; ext z
      have : z ∈ LinearMap.ker Φ := e ▸ Submodule.mem_top
      have := congrFun (show (fun h => Λ (τ h z)) = 0 from this) 1
      simpa using this
  have hle : R.Span 𝒰 ≤ (Submodule.span ℂ {y' | ∃ W, R.Pure 𝒰 W ∧ ∀ h, Λ (τ h y') = ∏ᶠ v, W v (R.ev v h)}).map Φ :=
    Submodule.span_le.2 fun Q hQ => by
      obtain ⟨W, hW, rfl⟩ := hQ
      obtain ⟨y', hy'⟩ := o W hW
      exact ⟨y', Submodule.subset_span ⟨W, hW, hy'⟩, funext hy'⟩
  obtain ⟨y', hy', e⟩ := hle (hsp y)
  rwa [← inj e]
end AbstractRestrictedProduct
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open Set Filter Topology MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis.IntertwinerWhittakerLemmas LocalHarmonicAnalysis.RealWhittakerUniqueness
open UnitaryLift (OddUnitaryIndex OddFormMatrix ixE RealOddUnitary)
variable {W : Type} [Fintype W] {n : ℕ}
abbrev MM (n : ℕ) := Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℂ
abbrev MatrixTuple (W : Type) (n : ℕ) := W → MM n
abbrev UnitaryGroupTuple (W : Type) (n : ℕ) := W → RealOddUnitary n
def sw : OddUnitaryIndex n → OddUnitaryIndex n := Sum.map Sum.swap id
theorem indexSwap_involutive₂ (a : OddUnitaryIndex n) : sw (sw a) = a := by rcases a with (i | i) | i <;> rfl
theorem S_apply (a b : OddUnitaryIndex n) : OddFormMatrix n ℂ a b = if b = sw a then 1 else 0 := by
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;> simp [OddFormMatrix, UnitaryLift.EvenFormMatrix, sw, one_apply, eq_comm]
theorem S_mul (y : MM n) (a b) : (OddFormMatrix n ℂ * y) a b = y (sw a) b := by
  simp [mul_apply, S_apply]
theorem mul_S (y : MM n) (a b) : (y * OddFormMatrix n ℂ) a b = y a (sw b) := by
  simp only [mul_apply, S_apply]
  rw [Finset.sum_eq_single (sw b) (fun c _ h => by
    rw [if_neg fun e => h (by rw [e, indexSwap_involutive₂]), mul_zero]) (by simp)]
  simp [indexSwap_involutive₂]
theorem index_indexSwap_eq_rev (a : OddUnitaryIndex n) : ixE n (sw a) = (ixE n a).rev := by
  rcases a with (i | i) | i
  · apply Fin.ext; have := i.2; simp [ixE, sw, Fin.val_rev] <;> omega
  · apply Fin.ext; have := i.2; simp [ixE, sw, Fin.val_rev] <;> omega
  · apply Fin.ext; simp [ixE, sw, Fin.val_rev] <;> omega
def th (x : MM n) : MM n := OddFormMatrix n ℂ * xᴴ * OddFormMatrix n ℂ
theorem th_apply (x : MM n) (a b) : th x a b = conj (x (sw b) (sw a)) := by
  rw [th, mul_S, S_mul, conjTranspose_apply]; rfl
theorem th_th (x : MM n) : th (th x) = x := Matrix.ext fun a b => by
  simp [th_apply, indexSwap_involutive₂]
theorem th_mul (x y : MM n) : th (x * y) = th y * th x := by
  simp only [th, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (OddFormMatrix n ℂ) (OddFormMatrix n ℂ), UnitaryLift.oddFormMatrix_mul_self, Matrix.one_mul]
theorem th_one : th (1 : MM n) = 1 := by simp [th, UnitaryLift.oddFormMatrix_mul_self]
theorem th_add (x y : MM n) : th (x + y) = th x + th y := by simp [th, Matrix.mul_add, Matrix.add_mul]
theorem th_neg (x : MM n) : th (-x) = -th x := by simp [th]
theorem th_smul (c : ℝ) (x : MM n) : th (c • x) = c • th x := Matrix.ext fun a b => by simp [th_apply]
def thL : MM n →ₗ[ℝ] MM n where
  toFun := th
  map_add' := th_add
  map_smul' := th_smul
theorem th_cont : Continuous (th : MM n → MM n) :=
  (continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const
theorem S_inv : (OddFormMatrix n ℂ)⁻¹ = OddFormMatrix n ℂ := Matrix.inv_eq_right_inv UnitaryLift.oddFormMatrix_mul_self
theorem S_unit : IsUnit (OddFormMatrix n ℂ) := IsUnit.of_mul_eq_one _ UnitaryLift.oddFormMatrix_mul_self
theorem th_exp (X : MM n) : th (exp X) = exp (th X) := by
  have := Matrix.exp_conj (OddFormMatrix n ℂ) Xᴴ S_unit
  rw [S_inv] at this
  rw [th, th, this, Matrix.exp_conjTranspose]
theorem exp_th {X : MM n} (h : th X = -X) (t : ℝ) : exp (t • X) * th (exp (t • X)) = 1 := by
  rw [th_exp, th_smul, h, ← Matrix.exp_add_of_commute _ _ (by
    rw [smul_neg]; exact (Commute.refl _).neg_right)]
  simp
theorem mem_of {x : MM n} (h : x * th x = 1) : x * OddFormMatrix n ℂ * xᴴ = OddFormMatrix n ℂ := by
  have := congrArg (· * OddFormMatrix n ℂ) h
  simpa only [th, Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_one] using this
def uOf (x : MM n) (h : x * th x = 1) : RealOddUnitary n := ⟨⟨x, th x, h, mul_eq_one_comm.1 h⟩, mem_of h⟩
theorem uOf_val (x : MM n) (h) : (uOf x h).1.val = x := rfl
theorem g_th (g : RealOddUnitary n) : g.1.val * th g.1.val = 1 := by
  have h : g.1.val * OddFormMatrix n ℂ * g.1.valᴴ = OddFormMatrix n ℂ := g.2
  have := congrArg (· * OddFormMatrix n ℂ) h
  simpa only [th, Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self] using this
theorem th_g (g : RealOddUnitary n) : th g.1.val = (g⁻¹).1.val := by
  have e : (g⁻¹).1.val * g.1.val = 1 := congrArg (fun z : RealOddUnitary n => z.1.val) (inv_mul_cancel g)
  calc th g.1.val = ((g⁻¹).1.val * g.1.val) * th g.1.val := by rw [e, Matrix.one_mul]
    _ = (g⁻¹).1.val := by rw [Matrix.mul_assoc, g_th, Matrix.mul_one]
theorem val_emb : IsEmbedding (fun g : RealOddUnitary n => g.1.val) := by
  have c : Continuous fun g : RealOddUnitary n => g.1.val := Units.continuous_val.comp continuous_subtype_val
  have ψc : Continuous fun x : MM n => (x, MulOpposite.op (th x)) :=
    continuous_id.prodMk (MulOpposite.continuous_op.comp th_cont)
  refine ⟨IsInducing.of_comp c ψc ?_, fun a b e => Subtype.ext (Units.ext e)⟩
  have e : ((fun x : MM n => (x, MulOpposite.op (th x))) ∘ fun g : RealOddUnitary n => g.1.val) = Units.embedProduct (MM n) ∘ Subtype.val :=
    funext fun g => Prod.ext rfl (congrArg MulOpposite.op (th_g g))
  rw [e]
  exact (Units.isEmbedding_embedProduct (M := MM n)).isInducing.comp IsInducing.subtypeVal
theorem isClosedEmbedding_matrix_val : IsClosedEmbedding (fun g : RealOddUnitary n => g.1.val) := by
  refine ⟨val_emb, ?_⟩
  have : Set.range (fun g : RealOddUnitary n => g.1.val) = {x | x * th x = 1} := Set.ext fun x =>
    ⟨by rintro ⟨g, rfl⟩; exact g_th g, fun h => ⟨uOf x h, rfl⟩⟩
  rw [this]
  exact isClosed_eq (continuous_id.matrix_mul th_cont) continuous_const
instance : CompleteSpace (MM n) := FiniteDimensional.complete ℝ _
theorem ex_ap (x : MatrixTuple W n) (w : W) : exp x w = exp (x w) := by
  exact @Pi.coe_exp W (fun _ => MM n) _ _ _ (fun _ => inferInstance) x w
variable (W n) in
def uL : LG (UnitaryGroupTuple W n) (MatrixTuple W n) where
  r := MonoidHom.pi fun w => (Units.coeHom _).comp ((UnitaryWhittaker.UC (OddFormMatrix n ℂ)).subtype.comp (Pi.evalMonoidHom _ w))
  emb := IsEmbedding.piMap fun _ => val_emb
  g := { carrier := {X | ∀ w, th (X w) = -X w}
         zero_mem' := fun w => by simp [th]
         add_mem' := fun {a b} ha hb w => by
           show th (a w + b w) = -(a w + b w)
           rw [th_add, ha w, hb w, neg_add]
         smul_mem' := fun c a ha w => by
           show th (c • a w) = -(c • a w)
           rw [th_smul, ha w, smul_neg] }
  ex X t w := uOf (exp (t • X.1 w)) (exp_th (X.2 w) t)
  r_ex X t := funext fun w => (ex_ap (t • X.1) w).symm
  ad x X hX w := by
    show th (((x w)⁻¹).1.val * X w * (x w).1.val) = -(((x w)⁻¹).1.val * X w * (x w).1.val)
    rw [th_mul, th_mul, hX w, th_g (x w), th_g (x w)⁻¹, inv_inv]
    simp [Matrix.mul_assoc]
theorem mem_g {X : MatrixTuple W n} : X ∈ (uL W n).g ↔ ∀ w, th (X w) = -X w := Iff.rfl
theorem r_ap (g : UnitaryGroupTuple W n) (w) : (uL W n).r g w = (g w).1.val := rfl
theorem graph : Graph (uL W n) := by
  let κ : MatrixTuple W n →ₗ[ℝ] (uL W n).g := (LinearMap.id - thL.compLeft W).codRestrict _ fun a => mem_g.2 fun w => by
    show th (a w - th (a w)) = -(a w - th (a w))
    have : th (a w - th (a w)) = th (a w) - a w := by
      rw [sub_eq_add_neg, th_add, th_neg, th_th]; abel
    rw [this]; abel
  let r := (uL W n).r
  have rc : Continuous r := (uL W n).emb.continuous
  have c : Continuous fun p : UnitaryGroupTuple W n × UnitaryGroupTuple W n => ‖r p.1⁻¹ - 1‖ * ‖r p.2⁻¹‖ + ‖r p.2⁻¹ - 1‖ := by fun_prop
  refine ⟨κ.toContinuousLinearMap, 1, (c.continuousAt.eventually_lt continuousAt_const (g := fun _ => 1) (by simp)).mono
    fun p hp => ?_⟩
  have e : (κ (r p.1 - r p.2)).1 = r p.1 - r p.2 - (r p.1⁻¹ - r p.2⁻¹) := funext fun w => by
    show (r p.1 w - r p.2 w) - th (r p.1 w - r p.2 w) = _
    have : th (r p.1 w - r p.2 w) = th (r p.1 w) - th (r p.2 w) := by
      rw [sub_eq_add_neg, th_add, th_neg, sub_eq_add_neg]
    rw [this, show th (r p.1 w) = _ from th_g (p.1 w), show th (r p.2 w) = _ from th_g (p.2 w)]
    rfl
  rw [NNReal.coe_one, one_mul]
  show ‖r p.1 - r p.2‖ ≤ ‖(κ (r p.1 - r p.2)).1‖
  have e2 : r p.1⁻¹ - r p.2⁻¹ = -(r p.1⁻¹ * (r p.1 - r p.2) * r p.2⁻¹) := by
    rw [mul_sub, sub_mul, mul_assoc _ (r p.2)]; simp [← map_mul]
  rw [e, e2]
  generalize r p.1 - r p.2 = D
  generalize r p.1⁻¹ = a at hp
  generalize r p.2⁻¹ = b at hp
  have h1 : ‖(a - 1) * D * b + D * (b - 1)‖ ≤ ‖D‖ := (norm_add_le _ _).trans (by
    have := (norm_mul_le ((a - 1) * D) b).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have := norm_mul_le D (b - 1)
    nlinarith [norm_nonneg D])
  have h2 := norm_sub_le (D - -(a * D * b)) ((a - 1) * D * b + D * (b - 1))
  rw [show D - -(a * D * b) - ((a - 1) * D * b + D * (b - 1)) = (2 : ℝ) • D by rw [two_smul]; noncomm_ring,
    norm_smul, Real.norm_two] at h2
  linarith
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open Set Filter Topology MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis.IntertwinerWhittakerLemmas LocalHarmonicAnalysis.RealWhittakerUniqueness
open UnitaryLift (OddUnitaryIndex OddFormMatrix ixE RealOddUnitary)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂.X (uni_mul)
variable {W : Type} [Fintype W] {n : ℕ}
abbrev PP (n : ℕ) := Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ
def rh : MM n ≃ₐ[ℝ] PP n := reindexAlgEquiv ℝ ℂ (ixE n)
theorem rh_apply_eq_reindex (x : MM n) (i j) : rh x i j = x ((ixE n).symm i) ((ixE n).symm j) := rfl
theorem rh_apply_ixE (x : MM n) (a b) : rh x (ixE n a) (ixE n b) = x a b := by simp [rh_apply_eq_reindex]
theorem sw_ixE_symm_eq_rev (i : Fin (2 * n + 1)) : sw ((ixE n).symm i) = (ixE n).symm i.rev := (ixE n).injective (by simp [index_indexSwap_eq_rev])
def Th (x : PP n) : PP n := of fun i j => conj (x j.rev i.rev)
theorem rh_th_eq_Th_rh (x : MM n) : rh (th x) = Th (rh x) := Matrix.ext fun i j => by
  simp [rh_apply_eq_reindex, th_apply, Th, sw_ixE_symm_eq_rev]
theorem Th_Th (x : PP n) : Th (Th x) = x := Matrix.ext fun i j => by simp [Th]
theorem Th_sub (x y : PP n) : Th (x - y) = Th x - Th y := Matrix.ext fun i j => by simp [Th]
theorem Th_mul (x y : PP n) : Th (x * y) = Th y * Th x := Matrix.ext fun i j => by
  simp only [Th, of_apply, mul_apply, map_sum, map_mul]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_).symm
  simp [mul_comm]
theorem Th_tr (x : PP n) : (Th x).trace = conj x.trace := by
  simp only [trace, diag_apply, Th, of_apply, map_sum]
  exact (Fintype.sum_equiv Fin.revPerm _ _ fun k => by simp)
theorem Th_uni {x : PP n} (h : Uni x) : Uni (Th x) := fun i j l => by
  rw [Th, of_apply, h _ _ (Fin.rev_le_rev.2 l)]
  by_cases e : i = j
  · subst e; simp
  · rw [one_apply_ne e, one_apply_ne (Fin.rev_injective.ne (Ne.symm e)), map_zero]
theorem sympl {u s u' : PP n} (h : Uni u) (hs : Anti s) (h' : Uni u')
    (e : Th (u * s * u') * (u * s * u') = 1) : Th u * u = 1 ∧ Th u' * u' = 1 := by
  have t : Anti (Th s) := fun i j l => by
    rw [Th, of_apply, hs _ _ fun c => l (by rw [c, Fin.rev_rev]), map_zero]
  have e1 : Th u * u * s * (u' * Th u') * Th s = 1 := by
    rw [Th_mul, Th_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc, mul_eq_one_comm] at e
    simpa only [Matrix.mul_assoc] using e
  have d : (Th s).det ≠ 0 := right_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det e1).trans det_one))
  have a : Anti (Th u * u * s * (u' * Th u')) := fun i j l => by
    have := congrFun (congrFun e1 i) j.rev
    rw [mul_apply, Finset.sum_eq_single j (fun k _ c => by
      rw [t k _ fun z => c (Fin.rev_injective z).symm, mul_zero]) (by simp),
      one_apply_ne fun z => l (by rw [z, Fin.rev_rev])] at this
    exact (mul_eq_zero.1 this).resolve_right (LocalHarmonicAnalysis.StrongMultiplicityOne₂.anti_ne t d j)
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.bigCell_unipotent_unique₂ (uni_mul (Th_uni h) h) (uni_mul h' (Th_uni h')) (v := 1) (v' := 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs a
    (by simp) (left_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det e1).trans det_one)))
  exact ⟨this.1, mul_eq_one_comm.1 this.2⟩
theorem lift {u : W → PP n} (h : ∀ w, Th (u w) * u w = 1) : ∃ a : UnitaryGroupTuple W n, ∀ w, rh ((uL W n).r a w) = u w := by
  have k : ∀ w, rh.symm (u w) * th (rh.symm (u w)) = 1 := fun w => by
    refine mul_eq_one_comm.1 (rh.injective ?_)
    rw [map_mul, map_one, rh_th_eq_Th_rh, rh.apply_symm_apply, h]
  exact ⟨fun w => uOf _ (k w), fun w => rh.apply_symm_apply _⟩
def ee (a : OddUnitaryIndex n) : ℂ := (-1) ^ (ixE n a : ℕ)
def eP (i : Fin (2 * n + 1)) : ℂ := (-1) ^ (i : ℕ)
theorem indexSign_mul_self (i : Fin (2 * n + 1)) : eP i * eP i = 1 := by simp [eP, ← mul_pow]
theorem eP_rev_eq_self (i : Fin (2 * n + 1)) : eP i.rev = eP i := by
  rw [eP, eP, Fin.val_rev]
  have : 2 * n + 1 - (i + 1) + i = 2 * n := by have := i.2; omega
  have h : (-1 : ℂ) ^ (2 * n + 1 - (i + 1) + i) = 1 := by rw [this, pow_mul]; simp
  rw [pow_add] at h
  have s : ((-1 : ℂ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by simp [← mul_pow]
  calc _ = (-1 : ℂ) ^ (2 * n + 1 - (i + 1)) * (-1) ^ (i : ℕ) * (-1) ^ (i : ℕ) := by rw [mul_assoc, s, mul_one]
    _ = _ := by rw [h, one_mul]
theorem sign_eq_indexSign (a : OddUnitaryIndex n) : ee a = eP (ixE n a) := rfl
theorem ee_sw_eq_self (a : OddUnitaryIndex n) : ee (sw a) = ee a := by rw [sign_eq_indexSign, index_indexSwap_eq_rev, eP_rev_eq_self]; rfl
def DD (n : ℕ) : MM n := diagonal ee
def cj (x : MM n) : MM n := x.map (starRingEnd ℂ)
theorem D_sq : DD n * DD n = 1 := by
  rw [DD, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; exact indexSign_mul_self _
theorem matrixConj_mul₄ (x y : MM n) : cj (x * y) = cj x * cj y := Matrix.map_mul
theorem matrixConj_one₃ : cj (1 : MM n) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem matrixConj_adjoint_comm (x : MM n) : cj (th x) = th (cj x) := Matrix.ext fun a b => by simp [cj, th_apply]
theorem matrixConj_involutive (x : MM n) : cj (cj x) = x := Matrix.ext fun a b => by simp [cj]
theorem conj_sign₂ (a : OddUnitaryIndex n) : conj (ee a) = ee a := by simp [ee]
theorem th_D : th (DD n) = DD n := Matrix.ext fun a b => by
  rw [th_apply, DD]
  by_cases e : a = b
  · subst e; simp [ee_sw_eq_self, conj_sign₂]
  · rw [diagonal_apply_ne _ e, diagonal_apply_ne _ fun c => e (by rw [← indexSwap_involutive₂ a, ← c, indexSwap_involutive₂]) ]; simp
def ta (x : MM n) : MM n := DD n * cj (th x) * DD n
theorem signedAntitranspose_apply₂ (x : MM n) (a b) : ta x a b = ee a * x (sw b) (sw a) * ee b := by
  simp [ta, DD, cj, th_apply, diagonal_mul, mul_diagonal]
theorem adjoint_signedAntitranspose (x : MM n) : th (ta x) = DD n * cj x * DD n := by
  rw [ta, th_mul, th_mul, th_D, matrixConj_adjoint_comm, th_th, Matrix.mul_assoc]
theorem signedAntitranspose_skew {X : MM n} (h : th X = -X) : th (ta X) = -ta X := by
  rw [adjoint_signedAntitranspose, ta, h, show cj (-X) = -cj X from Matrix.ext fun a b => by simp [cj]]
  simp
theorem signedAntitranspose_unitary (g : MM n) (h : th g * g = 1) : ta g * th (ta g) = 1 := by
  rw [adjoint_signedAntitranspose, ta]
  calc _ = DD n * cj (th g) * (DD n * DD n) * cj g * DD n := by simp only [Matrix.mul_assoc]
    _ = DD n * cj (th g * g) * DD n := by rw [D_sq, matrixConj_mul₄]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [h, matrixConj_one₃, Matrix.mul_one, D_sq]
def Y1 (n : ℕ) : PP n := of fun i j => if (i : ℕ) = j + 1 ∧ (j : ℕ) < n then 1 else 0
def Y0 (n : ℕ) : MM n := rh.symm (Y1 n - Th (Y1 n))
theorem rh_Y0_eq_Y1_sub_Th : rh (Y0 n) = Y1 n - Th (Y1 n) := rh.apply_symm_apply _
theorem th_Y0 : th (Y0 n) = -Y0 n := rh.injective (by
  rw [rh_th_eq_Th_rh, rh_Y0_eq_Y1_sub_Th, map_neg, rh_Y0_eq_Y1_sub_Th, Th_sub, Th_Th]; abel)
theorem Y_ap (i j : Fin (2 * n + 1)) : (Y1 n - Th (Y1 n)) i j =
    if (i : ℕ) = j + 1 then (if (j : ℕ) < n then 1 else -1) else 0 := by
  have a := i.2
  have b := j.2
  simp only [Matrix.sub_apply, Th, of_apply, Y1, Fin.val_rev]
  split_ifs <;> first | omega | simp
theorem Y_ne (i j : Fin (2 * n + 1)) : (Y1 n - Th (Y1 n)) i j ≠ 0 ↔ (i : ℕ) = j + 1 := by
  rw [Y_ap]; split_ifs <;> simp_all
theorem ta_Y0_eq_self : ta (Y0 n) = Y0 n := rh.injective (Matrix.ext fun i j => by
  rw [rh_apply_eq_reindex, signedAntitranspose_apply₂, rh_Y0_eq_Y1_sub_Th, sw_ixE_symm_eq_rev, sw_ixE_symm_eq_rev, ee, ee]
  have := rh_apply_eq_reindex (Y0 n) j.rev i.rev
  rw [← this, rh_Y0_eq_Y1_sub_Th, Y_ap, Y_ap]
  simp only [Equiv.apply_symm_apply]
  have a := i.2
  have b := j.2
  by_cases e : (i : ℕ) = j + 1
  · have s : (-1 : ℂ) ^ (i : ℕ) * (-1) ^ (j : ℕ) = -1 := by rw [e, pow_succ]; simp [← mul_pow, mul_comm]
    rw [if_pos (by simp [Fin.val_rev]; omega), if_pos e]
    by_cases l : (j : ℕ) < n
    · rw [if_neg (by simp [Fin.val_rev]; omega), if_pos l]
      linear_combination (-1 : ℂ) * s
    · rw [if_pos (by simp [Fin.val_rev]; omega), if_neg l]
      linear_combination s
  · rw [if_neg (by simp [Fin.val_rev]; omega), if_neg e]; simp)
variable (n) in
def uM (α : W → ℝ) (hα : ∀ w, α w ≠ 0) : QuasiSplitMatrixData (uL W n) W (2 * n + 1) where
  ρ w := (rh (n := n)).toAlgHom.comp (Pi.evalAlgHom ℝ _ w)
  inj a h := funext fun w => rh.injective ((h w).trans (map_zero _).symm)
  graph := graph
  cl := by
    refine (IsClosedEmbedding.piMap fun _ => isClosedEmbedding_matrix_val).isClosedMap _ ?_
    simp only [Uni, ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((((continuous_apply w).comp (uL W n).emb.continuous).matrix_elem _ _)) continuous_const
  star X h := ⟨fun w => (X w)ᴴ, mem_g.2 fun w => Matrix.ext fun a b => by
    have := congrArg conj (congrFun (congrFun (mem_g.1 h w) b) a)
    rw [th_apply] at this
    rw [th_apply, conjTranspose_apply, Matrix.neg_apply, conjTranspose_apply]
    simpa using this, fun w => by ext i j; simp [rh_apply_eq_reindex]⟩
  up X h := ⟨fun w => of fun a b => if ixE n a < ixE n b then X w a b else 0, mem_g.2 fun w => Matrix.ext fun a b => by
    have := congrFun (congrFun (mem_g.1 h w) a) b
    rw [th_apply] at this
    simp only [th_apply, of_apply, Matrix.neg_apply, index_indexSwap_eq_rev, Fin.rev_lt_rev] at this ⊢
    split_ifs <;> simp [this], fun w i j => by simp [rh_apply_eq_reindex]⟩
  H := ⟨fun _ => diagonal fun a => ((n : ℂ) - (ixE n a : ℕ)), mem_g.2 fun w => Matrix.ext fun a b => by
    rw [th_apply]
    by_cases e : a = b
    · subst e
      have := (ixE n a).2
      have c : (((ixE n a).rev : ℕ) : ℂ) + (ixE n a : ℕ) = 2 * n := by
        rw [Fin.val_rev]; exact_mod_cast (by omega : 2 * n + 1 - ((ixE n a : ℕ) + 1) + (ixE n a : ℕ) = 2 * n)
      simp only [diagonal_apply_eq, index_indexSwap_eq_rev, Matrix.neg_apply, map_sub, Complex.conj_natCast]
      linear_combination (-1 : ℂ) * c
    · rw [diagonal_apply_ne _ fun c => e (by rw [← indexSwap_involutive₂ a, ← c, indexSwap_involutive₂]), Matrix.neg_apply, diagonal_apply_ne _ e]; simp⟩
  d _ i := (n : ℝ) - (i : ℕ)
  anti _ i j h := by
    have : (i : ℝ) < j := by exact_mod_cast h
    simp only [sub_lt_sub_iff_left]; exact_mod_cast this
  ρH w := by
    ext i j
    by_cases h : i = j
    · subst h; simp [rh_apply_eq_reindex]
    · simp [rh_apply_eq_reindex, h]
  Y := ⟨fun w => α w • Y0 n, mem_g.2 fun w => by rw [th_smul, th_Y0, smul_neg]⟩
  ρY w i j := by
    show α w • rh (Y0 n) i j ≠ 0 ↔ _
    simp only [Complex.real_smul, rh_Y0_eq_Y1_sub_Th, mul_ne_zero_iff, ne_eq, Complex.ofReal_eq_zero, hα w, not_false_eq_true, true_and]
    exact Y_ne i j
  τ := { toFun := fun a w => ta (a w)
         map_add' := fun a b => funext fun w => Matrix.ext fun i j => by simp [signedAntitranspose_apply₂]; ring
         map_smul' := fun c a => funext fun w => Matrix.ext fun i j => by simp [signedAntitranspose_apply₂]; ring }
  e _ i := eP i
  e0 _ i := left_ne_zero_of_mul_eq_one (indexSign_mul_self i)
  sign_rev _ i := eP_rev_eq_self i
  ρτ w a i j := by
    have h := indexSign_mul_self j
    have h0 : eP j ≠ 0 := left_ne_zero_of_mul_eq_one h
    show rh (ta (a w)) i j = _ * rh (a w) _ _ / _
    rw [rh_apply_eq_reindex, signedAntitranspose_apply₂, rh_apply_eq_reindex, sw_ixE_symm_eq_rev, sw_ixE_symm_eq_rev, sign_eq_indexSign, sign_eq_indexSign]
    simp only [Equiv.apply_symm_apply]
    field_simp
    linear_combination (eP i * a w ((ixE n).symm j.rev) ((ixE n).symm i.rev)) * h
  τg X h := mem_g.2 fun w => signedAntitranspose_skew (h w)
  τG g := ⟨fun w => uOf (ta (g w).1.val) (signedAntitranspose_unitary _ (mul_eq_one_comm.1 (g_th (g w)))), rfl⟩
  τY := by
    apply funext; intro w
    show ta (α w • Y0 n) = α w • Y0 n
    have : ta (α w • Y0 n) = α w • ta (Y0 n) := Matrix.ext fun i j => by simp [signedAntitranspose_apply₂]; ring
    rw [this, ta_Y0_eq_self]
  big g u s u' h := by
    have o : ∀ w, Th (u w * s w * u' w) * (u w * s w * u' w) = 1 := fun w => by
      have e : rh ((uL W n).r g w) = u w * s w * u' w := (h w).2.2.2
      rw [← e, ← rh_th_eq_Th_rh, ← map_mul, show th ((uL W n).r g w) * (uL W n).r g w = 1 from mul_eq_one_comm.1 (g_th (g w)), map_one]
    have y := fun w => sympl (h w).1 (h w).2.1 (h w).2.2.1 (o w)
    exact ⟨lift fun w => (y w).1, lift fun w => (y w).2⟩
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open Set Filter Topology MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis.IntertwinerWhittakerLemmas LocalHarmonicAnalysis.RealWhittakerUniqueness
open UnitaryLift (OddUnitaryIndex OddFormMatrix ixE RealOddUnitary OddUnitaryBorelRadical)
open UnitaryWhittaker.FlathDecomposition (rG whittakerArg_eq_sum_superdiagonal whittakerArg_mul whittakerArg_one mem_unipotent_iff_unitriangular₃)
variable {W : Type} [Fintype W] {n : ℕ}
theorem trace_mul_eq_sum_superdiagonal (x : PP n) : (Y1 n * x).trace = ∑ k : Fin n, x ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  let F : ℕ → ℂ := fun j => if h : j < n then x ⟨j, by omega⟩ ⟨j + 1, by omega⟩ else 0
  have e1 : (Y1 n * x).trace = ∑ j : Fin (2 * n + 1), F j := by
    simp only [trace, diag_apply, mul_apply, Y1, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (j : ℕ) < n
    · rw [Finset.sum_eq_single ⟨j + 1, by omega⟩ (fun i _ hi => by
        rw [if_neg fun c => hi (Fin.ext c.1), zero_mul]) (by simp)]
      simp [F, h]
    · rw [Finset.sum_eq_zero fun i _ => by rw [if_neg fun c => h c.2, zero_mul]]
      simp [F, h]
  have e2 : ∑ j : Fin (2 * n + 1), F j = ∑ j ∈ Finset.range n, F j := by
    rw [Fin.sum_univ_eq_sum_range F (2 * n + 1)]
    refine (Finset.sum_subset (fun j h => by simp at h ⊢; omega) fun j _ h => ?_).symm
    simp [F, Finset.mem_range.not.1 h]
  rw [e1, e2, ← Fin.sum_univ_eq_sum_range F n]
  exact Finset.sum_congr rfl fun k _ => by simp [F]
def aN (g : RealOddUnitary n) : ℂ := UnitaryLift.whittakerArgument (A := ℂ) g
theorem aN_inv_eq_neg {g : RealOddUnitary n} (h : g ∈ OddUnitaryBorelRadical n ℂ) : aN g⁻¹ = -aN g := by
  have h1 : aN (g⁻¹ * g) = aN g⁻¹ + aN g := whittakerArg_mul (inv_mem h) h
  have h2 : aN (1 : RealOddUnitary n) = 0 := whittakerArg_one
  rw [inv_mul_cancel, h2] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm
theorem tr_g (g : RealOddUnitary n) : (Y1 n * rh g.1.val).trace = aN g := by
  rw [trace_mul_eq_sum_superdiagonal]; exact (whittakerArg_eq_sum_superdiagonal g).symm
theorem tr_Y {g : RealOddUnitary n} (h : g ∈ OddUnitaryBorelRadical n ℂ) : ((Y1 n - Th (Y1 n)) * rh g.1.val).trace.re = 2 * (aN g).re := by
  have e : Th (Y1 n) * rh g.1.val = Th (Th (rh g.1.val) * Y1 n) := by rw [Th_mul, Th_Th]
  rw [Matrix.sub_mul, trace_sub, tr_g, e, Th_tr, trace_mul_comm, ← rh_th_eq_Th_rh, th_g, tr_g, aN_inv_eq_neg h]
  simp; ring
theorem inUnipotent_iff_forall {α : W → ℝ} {hα : ∀ w, α w ≠ 0} {u : UnitaryGroupTuple W n} : (uM n α hα).InUnipotentRadical u ↔ ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ :=
  forall_congr' fun w => (mem_unipotent_iff_unitriangular₃ (g := u w)).symm
theorem chi_eq {α : W → ℝ} {hα : ∀ w, α w ≠ 0} {u : UnitaryGroupTuple W n} (h : ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) :
    (uM n α hα).χ u = Complex.exp (Complex.I * ((∑ w, 2 * α w * (aN (u w)).re : ℝ) : ℂ)) := by
  rw [QuasiSplitMatrixData.χ, QuasiSplitMatrixData.B]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  show (rh (α w • Y0 n) * rh (u w).1.val).trace.re = _
  rw [map_smul, rh_Y0_eq_Y1_sub_Th, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, tr_Y (h w)]
  ring
theorem uq : LocalHarmonicAnalysis.StrongMultiplicityOne₂.MatrixDatumUniqueness := fun G A _ _ _ _ _ _ _ _ _ _ _ L W _ n M μ _ _ E P P' h1 h2 h3 h4 h5 => M.uniq μ h1 h2 h3 h4 h5
theorem du {α : W → ℝ} (hα : ∀ w, α w ≠ 0) [MeasurableSpace (UnitaryGroupTuple W n)] [BorelSpace (UnitaryGroupTuple W n)]
    [LocallyCompactSpace (UnitaryGroupTuple W n)] (ν : Measure (UnitaryGroupTuple W n)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {χ : UnitaryGroupTuple W n → ℂ}
    (h : ∀ u : UnitaryGroupTuple W n, (∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) → conj (χ u⁻¹) = Complex.exp (Complex.I * ((∑ w, 2 * α w * (aN (u w)).re : ℝ) : ℂ)))
    (E : URep (UnitaryGroupTuple W n)) (Λ Λ') (w : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsWhittakerFunctionalForm (fun u : UnitaryGroupTuple W n => ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) χ E Λ)
    (w' : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsWhittakerFunctionalForm (fun u : UnitaryGroupTuple W n => ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) χ E Λ') (a0 x0) (t0 : (uL W n).Test a0)
    (n0 : Λ (fun g => a0 ((uL W n).r g)) x0 ≠ 0) :
    ∃ c : ℂ, ∀ a, (uL W n).Test a → ∀ x, Λ' (fun g => a ((uL W n).r g)) x = c * Λ (fun g => a ((uL W n).r g)) x :=
  LocalHarmonicAnalysis.StrongMultiplicityOne₂.bridge uq (uM n α hα) ν (fun u hu => by
    have hu' := inUnipotent_iff_forall.1 hu
    exact ⟨fun w => inv_mem (hu' w), (h u hu').trans (chi_eq hu').symm⟩) E Λ Λ' w w' a0 x0 t0 n0
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open Set Filter Topology MeasureTheory Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer WhittakerL2Bounds EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
def IsApproximableBy (Γ : Subgroup H) (μ : Measure H) (D : Set H) (σ : Submodule ℂ (H → ℂ)) (v : H → ℂ) : Prop :=
  Measurable v ∧ (∀ γ ∈ Γ, ∀ g, v (γ * g) = v g) ∧
  ∀ ε : ENNReal, 0 < ε → ∃ φ' ∈ σ, eLpNorm (v - φ') 2 (μ.restrict D) < ε
variable (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
  (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
def Hat (v : H → ℂ) (w : HS hσ) : Prop := ∃ φ : ℕ → σ,
  Tendsto (fun k => eLpNorm (v - (φ k).1) 2 (μ.restrict D)) atTop (𝓝 0) ∧ Tendsto (fun k => jH hσ (φ k)) atTop (𝓝 w)
include hD hΓ in
theorem lintegral_convolution_le_eLpNorm {α : H → ℂ} (hα : Continuous α) (hs : HasCompactSupport α) {K : Set H} (hK : IsCompact K) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ f : H → ℂ, Measurable f → (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) → ∀ g ∈ K,
      ∫⁻ x, ‖α x * f (g * x)‖ₑ ∂μ ≤ C * eLpNorm f 2 (μ.restrict D) := by
  obtain ⟨N, N0, hN⟩ := count hΓ (hK.mul hs)
  have aL : MemLp α 2 μ := hα.memLp_of_hasCompactSupport hs
  refine ⟨eLpNorm α 2 μ * ENNReal.ofReal (Real.sqrt N), ENNReal.mul_ne_top aL.eLpNorm_ne_top ENNReal.ofReal_ne_top,
    fun f hf fi g hg => ?_⟩
  set S := K * tsupport α
  have Sm : MeasurableSet S := (hK.mul hs).measurableSet
  have m1 : Measurable fun x => S.indicator f (g * x) := (hf.indicator Sm).comp (measurable_const_mul g)
  have h1 : ∫⁻ x, ‖α x * f (g * x)‖ₑ ∂μ ≤ eLpNorm α 2 μ * eLpNorm (fun x => S.indicator f (g * x)) 2 μ := by
    refine le_trans (lintegral_mono fun x => ?_) (holder hα.aestronglyMeasurable m1.aestronglyMeasurable)
    by_cases e : α x = 0
    · simp [e]
    · rw [enorm_mul, Set.indicator_of_mem (Set.mul_mem_mul hg (subset_tsupport _ e))]
  have h2 : eLpNorm (fun x => S.indicator f (g * x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt N) * eLpNorm f 2 (μ.restrict D) := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq₂ _ m1.aestronglyMeasurable,
      eLpNorm_two_sq₂ _ hf.aestronglyMeasurable,
      lintegral_mul_left_eq_self (fun x => ‖S.indicator f x‖ₑ ^ 2) g, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt N0]
    refine le_trans (le_of_eq ?_) (lint_count hD Sm hN (f := fun x => ‖f x‖ₑ ^ 2)
      (hf.enorm.pow_const 2) fun γ hγ g => by rw [fi γ hγ])
    rw [← lintegral_indicator Sm]
    exact lintegral_congr fun x => by by_cases e : x ∈ S <;> simp [e]
  exact h1.trans ((mul_le_mul_right h2 _).trans_eq (mul_assoc _ _ _).symm)
include hD in
theorem exists_hat_of_apx {v : H → ℂ} (h : IsApproximableBy Γ μ D σ v) : ∃ w, Hat hσ v w := by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have r0 : ∀ k, 0 < r k := fun k => by positivity
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ m e using fun k => h.2.2 (ENNReal.ofReal (r k)) (ENNReal.ofReal_pos.2 (r0 k))
  let Φ : ℕ → σ := fun k => ⟨φ k, m k⟩
  have ta : Tendsto (fun k => eLpNorm (v - (Φ k).1) 2 (μ.restrict D)) atTop (𝓝 0) := by
    have : Tendsto (fun k => ENNReal.ofReal (r k)) atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal rt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) fun k => (e k).le
  have mv : AEStronglyMeasurable v (μ.restrict D) := h.1.aestronglyMeasurable
  have mφ : ∀ k, AEStronglyMeasurable (Φ k).1 (μ.restrict D) := fun k => (hσ.1 (m k)).1.aestronglyMeasurable
  have cs : CauchySeq fun k => jH hσ (Φ k) := cauchySeq_of_le_tendsto_0 (fun N => 2 * r N) (fun a b N ha hb => by
    rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding]
    have l : eLpNorm (Φ a - Φ b : σ).1 2 (μ.restrict D) ≤ ENNReal.ofReal (2 * r N) := by
      have e1 : ((Φ a - Φ b : σ).1 : H → ℂ) = (v - (Φ b).1) - (v - (Φ a).1) := by
        funext x; simp
      rw [e1]
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      have q : ∀ c, N ≤ c → ENNReal.ofReal (r c) ≤ ENNReal.ofReal (r N) := fun c hc =>
        ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by
          have : (N : ℝ) ≤ c := by exact_mod_cast hc
          linarith))
      rw [two_mul, ENNReal.ofReal_add (r0 N).le (r0 N).le]
      exact add_le_add ((e b).le.trans (q b hb)) ((e a).le.trans (q a ha))
    exact ENNReal.toReal_le_of_le_ofReal (by have := r0 N; positivity) l) (by simpa using rt.const_mul 2)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete cs
  exact ⟨w, Φ, ta, hw⟩
include hD in
theorem exists_isApproximableBy (w : HS hσ) : ∃ v, IsApproximableBy Γ μ D σ v ∧ Hat hσ v w := by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have r0 : ∀ k, 0 < r k := fun k => by positivity
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ using fun k => exists_norm_sub_jH_lt hσ w (r k) (r0 k)
  have t0 : Tendsto (fun k => jH hσ (φ k)) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) rt
    rw [norm_sub_rev]; exact (hφ k).le
  have t1 : Tendsto (fun k => ((jH hσ (φ k)).1 : Lp ℂ 2 (μ.restrict D))) atTop (𝓝 w.1) :=
    (continuous_subtype_val.tendsto w).comp t0
  obtain ⟨ns, sm, hns⟩ := (tendstoInMeasure_of_tendsto_Lp t1).exists_seq_tendsto_ae
  have ev0 : ∀ᵐ x ∂μ.restrict D, ∀ k, ((jH hσ (φ k)).1 : H → ℂ) x = (φ k).1 x := ae_all_iff.2 fun k => jH_ae_eq_restrict hσ (φ k)
  let v : H → ℂ := fun x => limUnder atTop fun k => (φ (ns k)).1 x
  have vm : Measurable v := (StronglyMeasurable.limUnder fun k =>
    (hσ.1 (φ (ns k)).2).1.stronglyMeasurable).measurable
  have ve : v =ᵐ[μ.restrict D] (w.1 : H → ℂ) := by
    filter_upwards [hns, ev0] with x a b
    simp only [b] at a
    exact a.limUnder_eq
  have e2 : ∀ k, eLpNorm (v - (φ (ns k)).1) 2 (μ.restrict D) = ENNReal.ofReal ‖w - jH hσ (φ (ns k))‖ := fun k => by
    have : v - (φ (ns k)).1 =ᵐ[μ.restrict D] ⇑(w.1 - (jH hσ (φ (ns k))).1 : Lp ℂ 2 (μ.restrict D)) := by
      filter_upwards [ve, jH_ae_eq_restrict hσ (φ (ns k)), Lp.coeFn_sub w.1 (jH hσ (φ (ns k))).1] with x a b c
      rw [c, Pi.sub_apply, Pi.sub_apply, a, b]
    rw [eLpNorm_congr_ae this, ← Lp.enorm_def, ← ofReal_norm]
    rfl
  have t2 : Tendsto (fun k => jH hσ (φ (ns k))) atTop (𝓝 w) := t0.comp sm.tendsto_atTop
  have t3 : Tendsto (fun k => eLpNorm (v - (φ (ns k)).1) 2 (μ.restrict D)) atTop (𝓝 0) := by
    simp only [e2]
    have := ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero.1 t2).congr fun k => norm_sub_rev _ _)
    simpa using this
  refine ⟨v, ⟨vm, fun γ hγ g => ?_, fun ε hε => ?_⟩, fun k => φ (ns k), t3, t2⟩
  · show limUnder atTop (fun k => (φ (ns k)).1 (γ * g)) = limUnder atTop fun k => (φ (ns k)).1 g
    simp only [(hσ.1 (φ (ns _)).2).2.1 γ hγ g]
  · obtain ⟨k, hk⟩ := ((tendsto_order.1 t3).2 ε hε).exists
    exact ⟨_, (φ (ns k)).2, hk⟩
include hD hΓ in
theorem convolution_eq_ev {v : H → ℂ} (h : IsApproximableBy Γ μ D σ v) {w : HS hσ} (hw : Hat hσ v w) {α : H → ℂ} (hα : Continuous α)
    (hs : HasCompactSupport α) (g : H) :
    Integrable (fun x => α x * v (g * x)) μ ∧ ev hσ hα hs g w = LocalHarmonicAnalysis.CuspFormDecay.cv μ α v g := by
  obtain ⟨φ, h1, h2⟩ := hw
  obtain ⟨C, Ct, hC⟩ := lintegral_convolution_le_eLpNorm hD hΓ hα hs (isCompact_singleton (x := g))
  have md : ∀ k, Measurable (v - (φ k).1) := fun k => h.1.sub (hσ.1 (φ k).2).1.measurable
  have id' : ∀ k, ∀ γ ∈ Γ, ∀ x, (v - (φ k).1) (γ * x) = (v - (φ k).1) x := fun k γ hγ x => by
    simp [h.2.1 γ hγ, (hσ.1 (φ k).2).2.1 γ hγ]
  have bk := fun k => hC _ (md k) (id' k) g rfl
  have ik : ∀ k, eLpNorm (v - (φ k).1) 2 (μ.restrict D) ≠ ⊤ → Integrable (fun x => α x * (v - (φ k).1) (g * x)) μ := fun k hk =>
    ⟨hα.aestronglyMeasurable.mul ((md k).comp (measurable_const_mul g)).aestronglyMeasurable,
      (bk k).trans_lt (ENNReal.mul_lt_top Ct.lt_top hk.lt_top)⟩
  have fin : ∀ᶠ k in atTop, eLpNorm (v - (φ k).1) 2 (μ.restrict D) ≠ ⊤ :=
    ((tendsto_order.1 h1).2 1 one_pos).mono fun k hk => (hk.trans ENNReal.one_lt_top).ne
  have iv : Integrable (fun x => α x * v (g * x)) μ := by
    obtain ⟨k, hk⟩ := fin.exists
    refine ((ik k hk).add (integrable_testFunction_mul_translate hα hs (hσ.1 (φ k).2).1 g)).congr (.of_forall fun x => ?_)
    simp [mul_sub]
  refine ⟨iv, ?_⟩
  have t1 : Tendsto (fun k => ev hσ hα hs g (jH hσ (φ k))) atTop (𝓝 (ev hσ hα hs g w)) :=
    ((ev hσ hα hs g).continuous.tendsto w).comp h2
  have t2 : Tendsto (fun k => ev hσ hα hs g (jH hσ (φ k))) atTop (𝓝 (LocalHarmonicAnalysis.CuspFormDecay.cv μ α v g)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul h1 (Or.inr Ct)) (.of_forall fun _ => zero_le) ?_
    filter_upwards [fin] with k hk
    rw [ev_j hσ hD hΓ, edist_comm, edist_eq_enorm_sub]
    have : LocalHarmonicAnalysis.CuspFormDecay.cv μ α v g - WhittakerL2Bounds.conv μ id α (φ k).1 g = ∫ x, α x * (v - (φ k).1) (g * x) ∂μ := by
      rw [LocalHarmonicAnalysis.CuspFormDecay.cv, WhittakerL2Bounds.conv, ← integral_sub iv (integrable_testFunction_mul_translate hα hs (hσ.1 (φ k).2).1 g)]
      exact integral_congr_ae (.of_forall fun x => by simp [mul_sub])
    rw [this]
    exact (enorm_integral_le_lintegral_enorm _).trans (bk k)
  exact tendsto_nhds_unique t1 t2
include hD hΓ in
theorem convolution_mem {v : H → ℂ} (h : IsApproximableBy Γ μ D σ v) {w : HS hσ} (hw : Hat hσ v w) {α : H → ℂ} (hα : Continuous α)
    (hs : HasCompactSupport α) : ∃ hm : LocalHarmonicAnalysis.CuspFormDecay.cv μ α v ∈ σ, jH hσ ⟨_, hm⟩ = IntegratedRepresentationOperator hσ hD μ continuous_id hα hs w := by
  obtain ⟨m, e⟩ := ev_mem hσ hD hΓ hα hs w
  have f : (fun g => ev hσ hα hs g w) = LocalHarmonicAnalysis.CuspFormDecay.cv μ α v := funext fun g => (convolution_eq_ev hσ hD hΓ h hw hα hs g).2
  exact ⟨f ▸ m, (congrArg (jH hσ) (Subtype.ext f.symm)).trans e⟩
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer EisensteinContinuation.N LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.IntertwinerWhittakerLemmas (LG)
variable {G G2 X T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group G2] [TopologicalSpace G2]
  [IsTopologicalGroup G2] [LocallyCompactSpace G2] [T2Space G2] [SecondCountableTopology G2] [MeasurableSpace G2] [BorelSpace G2]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure] (ν2 : Measure G2) [ν2.IsHaarMeasure]
  (eX : X ≃ₜ* G × G2) {p : G × G2 →* X} (hp : ∀ x, p (eX x) = x)
def R2 (p : G × G2 →* X) (π : UnitaryContinuousRep X) (b : G2 → ℂ) (v : π.E) : π.E := ∫ h, b h • π.ρ (p (1, h)) v ∂ν2
include hp in
theorem p_cont : Continuous p := eX.symm.continuous.congr fun z => by
  have := hp (eX.symm z)
  rw [eX.apply_symm_apply] at this
  exact this.symm
include hp in
theorem R2_int (π : UnitaryContinuousRep X) {b : G2 → ℂ} (hb : Cc b) (v : π.E) : Integrable (fun h => b h • π.ρ (p (1, h)) v) ν2 :=
  (hb.1.smul ((π.cont v).comp ((p_cont eX hp).comp (Continuous.prodMk_right 1)))).integrable_of_hasCompactSupport hb.2.smul_right
include hp in
theorem fubini_smoothing_operator : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ (π : UnitaryContinuousRep X) (a : G → ℂ) (b : G2 → ℂ), Cc a → Cc b → ∀ α : X → ℂ,
    (∀ x, α x = a (eX x).1 * b (eX x).2) → ∀ v : π.E,
    ((c : ℝ) : ℂ) • ∫ x, α x • π.ρ x v ∂μ = opG ν p π a (R2 ν2 p π b v) := by
  have := eX.isHaarMeasure_map μ
  obtain ⟨c, c0, h⟩ := haar_eq_smul (ν.prod ν2) (μ.map eX)
  refine ⟨c, c0, fun π a b ha hb α hα v => ?_⟩
  have pc := p_cont eX hp
  let f : G × G2 → π.E := fun z => (a z.1 * b z.2) • π.ρ (p z) v
  have ac : Cc fun z : G × G2 => a z.1 * b z.2 := ⟨(ha.1.comp continuous_fst).mul (hb.1.comp continuous_snd),
    HasCompactSupport.intro (ha.2.isCompact.prod hb.2.isCompact) fun z hz => by
      by_contra c
      exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul c), subset_tsupport _ (right_ne_zero_of_mul c)⟩⟩
  have fi : Integrable f (ν.prod ν2) := (ac.1.smul ((π.cont v).comp pc)).integrable_of_hasCompactSupport ac.2.smul_right
  have e1 : ∫ z, f z ∂ν.prod ν2 = ((c : ℝ) : ℂ) • ∫ x, α x • π.ρ x v ∂μ := by
    rw [h, integral_smul_nnreal_measure, show ∫ z, f z ∂μ.map eX = _ from
      eX.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map _, NNReal.smul_def, Complex.coe_smul]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    show (a (eX x).1 * b (eX x).2) • π.ρ (p (eX x)) v = α x • π.ρ x v
    rw [hp, hα]
  rw [← e1, integral_prod _ fi, opG]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have := (π.ρ (p (g, 1))).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (R2_int ν2 eX hp π hb v)
  show ∫ h, (a g * b h) • π.ρ (p (g, h)) v ∂ν2 = a g • π.ρ (p (g, 1)) (∫ h, b h • π.ρ (p (1, h)) v ∂ν2)
  refine Eq.trans ?_ (congrArg (a g • ·) this)
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [mul_smul]
  congr 1
  show _ = π.ρ (p (g, 1)) (b h • π.ρ (p (1, h)) v)
  rw [map_smul, ← UnitaryContinuousRep.mul, ← map_mul]
  simp
include hp in
theorem R2_fix (π : UnitaryContinuousRep X) {b : G2 → ℂ} (hb : Cc b) (v : π.E) {J : Subgroup G2} (hJ : ∀ k ∈ J, ∀ h, b (k * h) = b h) :
    ∀ k ∈ J, π.ρ (p (1, k)) (R2 ν2 p π b v) = R2 ν2 p π b v := fun k hk => by
  have e := integral_mul_left_eq_self (μ := ν2) (fun h => b h • π.ρ (p (1, h)) v) k
  refine Eq.trans ((π.ρ (p (1, k))).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (R2_int ν2 eX hp π hb v)).symm (Eq.trans (integral_congr_ae (.of_forall fun h => ?_)) e)
  show π.ρ (p (1, k)) (b h • π.ρ (p (1, h)) v) = b (k * h) • π.ρ (p (1, k * h)) v
  rw [map_smul, hJ k hk, ← UnitaryContinuousRep.mul, ← map_mul]
  simp
theorem R2_ind (π : UnitaryContinuousRep X) (v : π.E) {J : Subgroup G2} (Jo : IsOpen (J : Set G2)) (h : ∀ k ∈ J, π.ρ (p (1, k)) v = v) :
    R2 ν2 p π ((J : Set G2).indicator 1) v = (ν2.real J : ℂ) • v := by
  have : ∀ k, (J : Set G2).indicator (1 : G2 → ℂ) k • π.ρ (p (1, k)) v = (J : Set G2).indicator (fun _ => v) k := fun k => by
    by_cases e : k ∈ J
    · simp [e, h k e]
    · simp [e]
  simp only [R2, this]
  rw [integral_indicator_const _ Jo.measurableSet, Complex.coe_smul]
variable {μ} {Γ : Subgroup X} [Countable Γ] [μ.IsMulRightInvariant] {D : Set X} {hD : IsFundamentalDomain Γ D μ}
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T]
  {e : T × X ≃ₜ* G × G2} {W : AmbientHilbertSpace hD →ₗ[ℂ] ℂ} {N : X → Prop} {χ : X → ℂ} {𝒩 : Set (Subgroup X)} {σ : Submodule ℂ (X → ℂ)}
abbrev j1 (p : G × G2 →* X) : G →* X := p.comp (MonoidHom.inl G G2)
abbrev j2 (p : G × G2 →* X) : G2 →* X := p.comp (MonoidHom.inr G G2)
variable (hσ : ClosedInv Γ 𝒩 μ D σ) (hD) {E1 : URep G}
abbrev PI (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) : UnitaryContinuousRep X := lTwoClosureRep hσ hD
abbrev IntertwinerSpace (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (E1 : URep G) (p : G × G2 →* X) :=
  JSp E1 (PI hσ hD) (j1 p) (j2 p)
def lam (W : AmbientHilbertSpace hD →ₗ[ℂ] ℂ) (T' : HS hσ →L[ℂ] AmbientHilbertSpace hD) (p : G × G2 →* X) (κ : IntertwinerSpace hσ hD E1 p) (a : G → ℂ) (x : E1.E) : ℂ :=
  W (opG ν p (πB hD) a (T' (κ.1 x)))
variable {hσ} {hD} {T' : HS hσ →L[ℂ] AmbientHilbertSpace hD} (t2 : ∀ g x, T' ((PI hσ hD).ρ g x) = (πB hD).ρ g (T' x))
include t2 in
theorem integratedOperator_intertwine (S : WhittakerFunctionalData₂ hD e p W N χ) {a : G → ℂ} (ha : Cc a) (x) :
    T' (opG ν p (PI hσ hD) a x) = opG ν p (πB hD) a (T' x) :=
  (T'.integral_comp_comm (S.int ν (PI hσ hD) ha x)).symm.trans
    (integral_congr_ae (.of_forall fun g => (map_smul _ _ _).trans (congrArg _ (t2 _ _))))
theorem integratedOperator_sum (S : WhittakerFunctionalData₂ hD e p W N χ) (π : UnitaryContinuousRep X) {a : G → ℂ} (ha : Cc a) {I : Type} (s : Finset I) (u : I → π.E) :
    opG ν p π a (∑ i ∈ s, u i) = ∑ i ∈ s, opG ν p π a (u i) := by
  simp only [opG, map_sum, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => S.int ν π ha _
include t2 in
theorem expand (S : WhittakerFunctionalData₂ hD e p W N χ) {f : Gen2 (j1 p) (j2 p)} {ip} (P : FlathSmoothTensorDecomposition f (PI hσ hD) E1 ip) {a : G → ℂ} (ha : Cc a)
    {w : (PI hσ hD).E} (hw : w ∈ OpenFixedVectors (PI hσ hD) (j2 p)) (h : G2) : ∃ (M : ℕ) (κ : Fin M → IntertwinerSpace hσ hD E1 p) (y : Fin M → E1.E),
    ∀ g, W ((πB hD).ρ (p (g, h)) (T' (opG ν p (PI hσ hD) a w))) = ∑ i, lam ν hD hσ W T' p (κ i) (fun z => a (g⁻¹ * z)) (y i) := by
  classical
  obtain ⟨J, Jo, -, hJ⟩ := S.lg _ hw
  obtain ⟨M, b, -, -, -, hb⟩ := P.basis J Jo
  have hb' := hb w fun k hk => hJ hk
  refine ⟨M, fun i => UnitaryMultiplicityRepresentation f E1 (PI hσ hD) h (b i), fun i => ContinuousLinearMap.adjoint (b i).1 w, fun g => ?_⟩
  have cg : Cc fun z => a (g⁻¹ * z) := ⟨ha.1.comp (continuous_const_mul _), ha.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩
  let π := PI hσ hD
  have e1 : π.ρ (p (g, h)) (opG ν p π a w) = opG ν p π (fun z => a (g⁻¹ * z)) (π.ρ (p (1, h)) w) := by
    rw [show ((g, h) : G × G2) = (g, 1) * (1, h) by simp, map_mul, UnitaryContinuousRep.mul, ← op_f ν π a h w (S.int ν π ha w),
      ← op_l ν π a g _ (S.int ν π ha _)]
  have e2 : π.ρ (p (1, h)) w = ∑ i, (UnitaryMultiplicityRepresentation f E1 π h (b i)).1 (ContinuousLinearMap.adjoint (b i).1 w) := by
    conv_lhs => rw [← hb']
    rw [map_sum]
    rfl
  rw [← t2, e1, e2, integratedOperator_sum ν S π cg, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integratedOperator_intertwine ν t2 S cg]
  rfl
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (WhittakerFunctionalData₂ Cc opG op_l op_f AmbientHilbertSpace ambientHilbertEmbedding πB)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
open UnitaryWhittaker.FlathDecomposition (Hyp pC_eq_one_of_mem_finiteAdelic pV_eq_one_of_mem_Ginf semilocalCharacter_zero W_add W_smul W_left mem_unipotent_iff_radical)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
instance : LocallyCompactSpace (RealOddUnitary n) := by
  have : LocallyCompactSpace (MM n) := inferInstanceAs (LocallyCompactSpace (OddUnitaryIndex n → OddUnitaryIndex n → ℂ))
  exact isClosedEmbedding_matrix_val.locallyCompactSpace
abbrev ArchimedeanUnitaryGroup (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := UnitaryGroupTuple (AutomorphicRepresentationsGL.CP E) n
abbrev TT := Fin 0 → Multiplicative ℝ
structure Dat (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) where
  eG : ArchimedeanUnitaryGroup E n ≃ₜ* ArchimedeanUnitarySubgroup E n
  hG : ∀ x w, archimedeanProjection w (eG x).1 = x w
  e2 : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n ≃ₜ* AdelicOddUnitary E n
  h2 : ∀ x, e2 x = x.1.1 * x.2.1
theorem Hyp.dat (H : Hyp ψ m) : Nonempty (Dat E n) := by
  obtain ⟨e, he⟩ := H.pl.2.2.2.1
  obtain ⟨e2, h2⟩ := H.pl.2.2.2.2.1
  exact ⟨⟨e, he, e2, h2⟩⟩
namespace Dat
variable (d : Dat E n)
def eX : AdelicOddUnitary E n ≃ₜ* ArchimedeanUnitaryGroup E n × FiniteAdelicSubgroup E n where
  toFun x := (d.eG.symm (d.e2.symm x).1, (d.e2.symm x).2)
  invFun z := d.e2 (d.eG z.1, z.2)
  left_inv x := by simp
  right_inv z := by simp
  map_mul' a b := by simp
  continuous_toFun := (d.eG.symm.continuous.comp (continuous_fst.comp d.e2.symm.continuous)).prodMk
    (continuous_snd.comp d.e2.symm.continuous)
  continuous_invFun := d.e2.continuous.comp ((d.eG.continuous.comp continuous_fst).prodMk continuous_snd)
def pp : ArchimedeanUnitaryGroup E n × FiniteAdelicSubgroup E n →* AdelicOddUnitary E n where
  toFun := d.eX.symm
  map_one' := map_one _
  map_mul' := map_mul _
theorem hp (x) : d.pp (d.eX x) = x := d.eX.symm_apply_apply x
theorem pp_eq_eG_mul (z) : d.pp z = (d.eG z.1).1 * z.2.1 := d.h2 _
theorem pp_eq_mul_components (z) : d.pp z = d.pp (z.1, 1) * d.pp (1, z.2) := by
  rw [← map_mul]; congr 1; exact Prod.ext (mul_one _).symm (one_mul _).symm
def eS : TT × AdelicOddUnitary E n ≃ₜ* ArchimedeanUnitaryGroup E n × FiniteAdelicSubgroup E n where
  toFun z := d.eX z.2
  invFun y := (1, d.eX.symm y)
  left_inv z := Prod.ext (Subsingleton.elim _ _) (by simp)
  right_inv y := by simp
  map_mul' a b := by simp
  continuous_toFun := d.eX.continuous.comp continuous_snd
  continuous_invFun := continuous_const.prodMk d.eX.symm.continuous
theorem hpS (z) : d.pp (d.eS z) = z.2 := d.hp _
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] [MeasurableSpace (ArchimedeanUnitaryGroup E n)] [BorelSpace (ArchimedeanUnitaryGroup E n)]
  [LocallyCompactSpace (FiniteAdelicSubgroup E n)]
theorem fl (H : Hyp ψ m) : Fl (j1 d.pp) (j2 d.pp) := by
  have pc := p_cont d.eX d.hp
  exact {
    c1 := pc.comp (Continuous.prodMk_left 1)
    c2 := pc.comp (Continuous.prodMk_right 1)
    comm := fun a b => by
      show d.pp (a, 1) * d.pp (1, b) = d.pp (1, b) * d.pp (a, 1)
      rw [← map_mul, ← map_mul]; simp
    surj := fun h => ⟨(d.eX h).1, (d.eX h).2, (d.hp h).symm.trans (d.pp_eq_mul_components _)⟩
    lg := H.fl.lg
    nb := fun J Jo => by
      refine mem_of_superset ((d.eX.symm.toHomeomorph.isOpenMap _ (isOpen_univ.prod Jo)).mem_nhds
        ⟨(1, 1), ⟨trivial, J.one_mem⟩, by simp⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2, hx.2, d.pp_eq_mul_components x⟩ }
theorem mem_N (H : Hyp ψ m) {u : ArchimedeanUnitaryGroup E n} (hu : ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) : (d.eG u).1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  rw [mem_unipotent_iff_radical]
  intro a b hab
  refine LocalHarmonicAnalysis.FlathNumberField.adele_ext_of_components (fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))
    (fun w => ?_) (fun w => ?_)
  · have h := mem_unipotent_iff_radical.1 (hu w) a b hab
    have e : eC w (UnitaryLift.mat (d.eG u).1 a b) = (u w).1.val a b := congrArg (fun g : RealOddUnitary n => g.1.val a b) (d.hG u w)
    exact e.trans (h.trans (UnitaryWhittaker.FlathDecomposition.one_ap (eC w) a b).symm)
  · have h := congrArg (fun g : LocalOddUnitary n (orb w) => UnitaryLift.mat g a b) (pV_eq_one_of_mem_Ginf (d.eG u).2 (orb w))
    have e : prA (orb w) (UnitaryLift.mat (d.eG u).1 a b) = prA (orb w) ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AdeleRingProduct E)) a b) :=
      h.trans (UnitaryWhittaker.FlathDecomposition.one_ap _ a b).symm
    exact congrFun e (atO w)
theorem chi_N (H : Hyp ψ m) {u : ArchimedeanUnitaryGroup E n} (hu : ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) :
    ψ.χ (UnitaryLift.whittakerArgument (d.eG u).1) = ∏ w, ψ.re w (u w) := by
  rw [H.whittakerCharacter_eq_prod (d.mem_N H hu)]
  simp only [d.hG, pV_eq_one_of_mem_Ginf (d.eG u).2, UnitaryWhittaker.FlathDecomposition.whittakerArg_one, semilocalCharacter_zero, finprod_one, mul_one]
def c1 (ψ : UnramifiedTraceCharacter E) (u : ArchimedeanUnitaryGroup E n) : ℂ := (∏ w, ψ.re w (u w))⁻¹
theorem exS (H : Hyp ψ m) : ∃ W, WhittakerFunctionalData₂ m.fd d.eS d.pp W (· ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (fun u => (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹) ∧
    ∀ g φ, W ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = UnitaryLift.Wφ ψ m φ.1 g := by
  let w : LocalHarmonicAnalysis.C2S (ΓG E n) m.μ m.D ∅ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => UnitaryLift.Wφ ψ m φ.1 1
      map_add' := fun a b => W_add a.2.1 b.2.1 1
      map_smul' := fun c a => W_smul c 1 }
  obtain ⟨l, hl⟩ := (ambientHilbertEmbedding m.fd).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (EisensteinContinuation.N.hilbertEmbedding_injective _ m.fd))
  have e : ∀ φ, (w ∘ₗ l) (ambientHilbertEmbedding m.fd φ) = UnitaryLift.Wφ ψ m φ.1 1 := fun φ => congrArg w (LinearMap.congr_fun hl φ)
  have e' : ∀ g φ, (w ∘ₗ l) ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = UnitaryLift.Wφ ψ m φ.1 g := fun g φ =>
    (congrArg _ (π0_j _ m.fd g φ)).trans ((e _).trans (by simp only [UnitaryLift.Wφ, mul_one]; rfl))
  refine ⟨w ∘ₗ l, ⟨H.Γfin, d.hpS, H.fl.lg, ?_, fun u hu φ => ?_⟩, e'⟩
  · obtain ⟨Ω, o, hΩ⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae m.q
    refine ⟨_, o.image continuous_subtype_val, fun φ C h => ?_⟩
    rw [e]
    exact ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le m.q (hΩ.mono fun u hu => by
      rw [norm_mul, ψ.ps.nrm, mul_one, mul_one]; exact h _ ⟨u, hu, rfl⟩)
  · rw [e', e]
    have := W_left H φ.2.2.1 hu 1
    rwa [mul_one] at this
end Dat
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (WhittakerFunctionalData₂ Cc opG op_l op_f AmbientHilbertSpace ambientHilbertEmbedding πB)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR matL pF)
open UnitaryWhittaker.FlathDecomposition (Hyp pC_eq_one_of_mem_finiteAdelic pV_eq_one_of_mem_Ginf semilocalCharacter_zero W_add W_smul W_left mem_unipotent_iff_radical)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem uni_inv {G2 : Type} [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2] (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G2) {b : G2 → ℂ}
    (hb : IsLocallyConstant b) (hc : HasCompactSupport b) :
    ∃ J : Subgroup G2, IsOpen (J : Set G2) ∧ ∀ k ∈ J, ∀ h, b (k * h) = b h := by
  have no : IsOpen {q : G2 × G2 | b (q.1 * q.2) = b q.2} := by
    have f := (hb.comp_continuous (continuous_fst.mul continuous_snd : Continuous fun q : G2 × G2 => q.1 * q.2)).sub
      (hb.comp_continuous (continuous_snd : Continuous fun q : G2 × G2 => q.2))
    have := f.isOpen_fiber 0
    convert this using 1
    ext q; simp [sub_eq_zero]
  obtain ⟨u, v, uo, vo, su, sv, sn⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : G2))) hc.isCompact no
    (by rintro ⟨k, h⟩ ⟨a, -⟩; simp only [Set.mem_singleton_iff] at a; subst a; simp)
  have u1 : u ∈ 𝓝 (1 : G2) := uo.mem_nhds (su rfl)
  obtain ⟨J, Jo, -, hJ⟩ := lg _ (inter_mem u1 (((continuous_inv.tendsto' (1 : G2) 1 (by simp)).eventually u1) : ∀ᶠ k in 𝓝 (1 : G2), k⁻¹ ∈ u))
  refine ⟨J, Jo, fun k hk h => ?_⟩
  by_cases a : h ∈ tsupport b
  · exact sn (Set.mk_mem_prod (hJ hk).1 (sv a))
  by_cases c : k * h ∈ tsupport b
  · have := sn (Set.mk_mem_prod (hJ hk).2 (sv c))
    simpa using this.symm
  · rw [image_eq_zero_of_notMem_tsupport a, image_eq_zero_of_notMem_tsupport c]
theorem one_ent (h : AdelicOddUnitary E n) (hh : h ∈ FiniteAdelicSubgroup E n) (i j) : (h.1.val i j).1 = ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AdeleRingProduct E)) i j).1 :=
  Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))
    (funext fun w => by
      have h1 := congrArg (fun g : RealOddUnitary n => g.1.val i j) (pC_eq_one_of_mem_finiteAdelic hh w)
      exact h1.trans (UnitaryWhittaker.FlathDecomposition.one_ap (eC w) i j).symm)
theorem finiteComponent_archimedean {g : AdelicOddUnitary E n} (hg : g ∈ ArchimedeanUnitarySubgroup E n) : pF g.1 = 1 := Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => by
  have h := congrArg (fun x : LocalOddUnitary n (orb w) => UnitaryLift.mat x i j) (pV_eq_one_of_mem_Ginf hg (orb w))
  have e : prA (orb w) (UnitaryLift.mat g i j) = prA (orb w) ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AdeleRingProduct E)) i j) := h.trans (UnitaryWhittaker.FlathDecomposition.one_ap _ i j).symm
  have e2 := congrFun e (atO w)
  refine e2.trans ?_
  show AutomorphicRepresentationsGL.ev w ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AdeleRingProduct E)) i j).2 = AutomorphicRepresentationsGL.ev w ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j)
  rw [one_apply, one_apply]; split_ifs <;> simp)
theorem archimedeanMatrix_mul_finite (g h : AdelicOddUnitary E n) (hh : h ∈ FiniteAdelicSubgroup E n) : matL (g * h).1 = matL g.1 := by
  funext i j
  show ((g.1 * h.1).val i j).1 = _
  rw [Units.val_mul, Matrix.mul_apply, Prod.fst_sum]
  simp only [Prod.fst_mul, one_ent h hh]
  rw [Finset.sum_eq_single j (fun k _ e => by simp [one_apply_ne e]) (by simp)]
  simp [matL]
theorem pF_mul_left_of_mem_Ginf (g h : AdelicOddUnitary E n) (hg : g ∈ ArchimedeanUnitarySubgroup E n) : pF (g * h).1 = pF h.1 := by
  show pF (g.1 * h.1) = _
  rw [map_mul, finiteComponent_archimedean hg, one_mul]
def toR (X : MatrixTuple (AutomorphicRepresentationsGL.CP E) n) : OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E := fun i j => (0, fun c => X c i j)
def toArchimedeanMatrixLinear : MatrixTuple (AutomorphicRepresentationsGL.CP E) n →ₗ[ℝ] (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) where
  toFun := toR
  map_add' a b := funext fun i => funext fun j => Prod.ext (by simp [toR]) (funext fun c => rfl)
  map_smul' r a := funext fun i => funext fun j => Prod.ext (by simp [toR]) (funext fun c => rfl)
theorem contDiff_toMixedMatrix : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (toR : MatrixTuple (AutomorphicRepresentationsGL.CP E) n → OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) :=
  (LinearMap.toContinuousLinearMap (toArchimedeanMatrixLinear (E := E) (n := n))).contDiff
namespace Dat
variable (d : Dat E n)
theorem toR_r (g : ArchimedeanUnitaryGroup E n) : toR ((uL _ n).r g) = matL (d.eG g).1.1 := by
  funext i j
  exact Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))
    (funext fun c => (congrArg (fun x : RealOddUnitary n => x.1.val i j) (d.hG g c)).symm)
theorem projection_section_eq (z) : d.eX (d.pp z) = z := d.eX.apply_symm_apply z
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] [MeasurableSpace (ArchimedeanUnitaryGroup E n)] [BorelSpace (ArchimedeanUnitaryGroup E n)]
  [LocallyCompactSpace (FiniteAdelicSubgroup E n)] (ν : Measure (ArchimedeanUnitaryGroup E n)) [ν.IsHaarMeasure]
def ArchimedeanSmoothedSpan (d : Dat E n) (π : UnitaryContinuousRep (AdelicOddUnitary E n)) : Submodule ℂ π.E := Submodule.span ℂ {x | ∃ a, (uL (AutomorphicRepresentationsGL.CP E) n).Test a ∧
  ∃ w ∈ OpenFixedVectors π (j2 d.pp), x = opG ν d.pp π (fun g => a ((uL _ n).r g)) w}
theorem gen_S (H : Hyp ψ m) (π : UnitaryContinuousRep (AdelicOddUnitary E n)) {aa : (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) → ℂ} {bb : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ}
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) aa) (hB : IsLocallyConstant bb) {α : AdelicOddUnitary E n → ℂ} (hs : HasCompactSupport α)
    (he : ∀ g, α g = aa (matL g.1) * bb (pF g.1)) : Continuous α ∧ ∀ x, ∫ y, α y • π.ρ y x ∂m.μ ∈ ArchimedeanSmoothedSpan ν d π := by
  have mc : Continuous fun g : AdelicOddUnitary E n => matL g.1 := continuous_pi fun i => continuous_pi fun j =>
    ((Units.continuous_val.matrix_elem i j).fst).comp continuous_subtype_val
  have fc : Continuous fun g : AdelicOddUnitary E n => pF g.1 := (SymplecticTransfer.glMap_cont continuous_snd).comp continuous_subtype_val
  have ac : Continuous α := (continuous_congr he).2 ((hA.continuous.comp mc).mul (hB.continuous.comp fc))
  refine ⟨ac, fun x => ?_⟩
  let a : ArchimedeanUnitaryGroup E n → ℂ := fun g => aa (matL (d.eG g).1.1)
  let b : FiniteAdelicSubgroup E n → ℂ := fun h => bb (pF h.1.1)
  have hα : ∀ y, α y = a (d.eX y).1 * b (d.eX y).2 := fun y => by
    have e : y = (d.eG (d.eX y).1).1 * (d.eX y).2.1 := (d.hp y).symm.trans (d.pp_eq_eG_mul _)
    rw [he y]
    congr 2
    · conv_lhs => rw [e]
      exact archimedeanMatrix_mul_finite _ _ (d.eX y).2.2
    · conv_lhs => rw [e]
      exact pF_mul_left_of_mem_Ginf _ _ (d.eG _).2
  have pc := p_cont d.eX d.hp
  have cA : Continuous a := hA.continuous.comp (mc.comp (continuous_subtype_val.comp d.eG.continuous))
  have cB : Continuous b := hB.continuous.comp (fc.comp continuous_subtype_val)
  by_cases z : ∃ y, α y ≠ 0
  · obtain ⟨y0, y1⟩ := z
    have e0 := hα y0
    rw [e0] at y1
    have a0 := left_ne_zero_of_mul y1
    have b0 := right_ne_zero_of_mul y1
    have ca : Cc a := ⟨cA, HasCompactSupport.intro (hs.isCompact.image (continuous_fst.comp d.eX.continuous)) fun g hg =>
      by_contra fun c => hg ⟨d.pp (g, (d.eX y0).2), subset_tsupport _ (by
        show α _ ≠ 0
        rw [hα, projection_section_eq]; exact mul_ne_zero c b0), by
        show (d.eX (d.pp _)).1 = g
        rw [projection_section_eq]⟩⟩
    have cb : Cc b := ⟨cB, HasCompactSupport.intro (hs.isCompact.image (continuous_snd.comp d.eX.continuous)) fun g hg =>
      by_contra fun c => hg ⟨d.pp ((d.eX y0).1, g), subset_tsupport _ (by
        show α _ ≠ 0
        rw [hα, projection_section_eq]; exact mul_ne_zero a0 c), by
        show (d.eX (d.pp _)).2 = g
        rw [projection_section_eq]⟩⟩
    obtain ⟨c, c0, hf⟩ := fubini_smoothing_operator m.μ ν (Measure.haar : Measure (FiniteAdelicSubgroup E n)) d.eX d.hp
    have key := hf π a b ca cb α hα x
    obtain ⟨J, Jo, hJ⟩ := uni_inv H.fl.lg (hB.comp_continuous (fc.comp continuous_subtype_val)) cb.2
    have wm : R2 Measure.haar d.pp π b x ∈ OpenFixedVectors π (j2 d.pp) := mem_of_superset (Jo.mem_nhds J.one_mem) fun k hk =>
      R2_fix Measure.haar d.eX d.hp π cb x hJ k hk
    have c1 : (((c : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast c0
    have t : (uL (AutomorphicRepresentationsGL.CP E) n).Test fun M => aa (toR M) := ⟨hA.comp contDiff_toMixedMatrix, by
      simpa only [d.toR_r] using ca.2⟩
    have : ∫ y, α y • π.ρ y x ∂m.μ = (((c : ℝ) : ℂ))⁻¹ • opG ν d.pp π (fun g => aa (toR ((uL _ n).r g))) (R2 Measure.haar d.pp π b x) := by
      simp only [d.toR_r]
      rw [eq_inv_smul_iff₀ c1]; exact key
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, t, _, wm, rfl⟩)
  · push Not at z
    simp [z]
theorem test_S (H : Hyp ψ m) (π : UnitaryContinuousRep (AdelicOddUnitary E n)) {α : AdelicOddUnitary E n → ℂ} (h : α ∈ UnitaryTestFunctions (OddFormMatrix n (AdeleRingProduct E))) :
    Continuous α ∧ HasCompactSupport α ∧ ∀ x, ∫ y, α y • π.ρ y x ∂m.μ ∈ ArchimedeanSmoothedSpan ν d π := by
  refine Submodule.span_induction (p := fun α _ => Continuous α ∧ HasCompactSupport α ∧ ∀ x, ∫ y, α y • π.ρ y x ∂m.μ ∈ ArchimedeanSmoothedSpan ν d π)
    ?_ ?_ ?_ ?_ h
  · rintro α ⟨hs, aa, bb, hA, hB, he⟩
    have := d.gen_S (m := m) ν H π hA hB hs he
    exact ⟨this.1, hs, this.2⟩
  · exact ⟨continuous_const, HasCompactSupport.zero, fun x => by simp⟩
  · rintro a b _ _ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨a1.add b1, a2.add b2, fun x => ?_⟩
    have ia : Integrable (fun y => a y • π.ρ y x) m.μ := (a1.smul (π.cont x)).integrable_of_hasCompactSupport a2.smul_right
    have ib : Integrable (fun y => b y • π.ρ y x) m.μ := (b1.smul (π.cont x)).integrable_of_hasCompactSupport b2.smul_right
    simp only [Pi.add_apply, add_smul]
    rw [integral_add ia ib]
    exact add_mem (a3 x) (b3 x)
  · rintro c a _ ⟨a1, a2, a3⟩
    refine ⟨a1.const_smul c, a2.smul_left, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [integral_smul]
    exact Submodule.smul_mem _ c (a3 x)
variable {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} {𝒩 : Set (Subgroup (AdelicOddUnitary E n))}
theorem exists_smoothed_of_smoothVector (H : Hyp ψ m) (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) {φ} (h : SmV m σ φ) :
    ∃ t : σ, t.1 = φ ∧ jH hC t ∈ ArchimedeanSmoothedSpan ν d (PI hC m.fd) := by
  have le : ∀ f ∈ {φ | ∃ α ∈ UnitaryTestFunctions (OddFormMatrix n (AdeleRingProduct E)), ∃ v : AdelicOddUnitary E n → ℂ, Measurable v ∧ (∀ γ ∈ ΓG E n, ∀ g, v (γ * g) = v g) ∧
      (∀ ε : ENNReal, 0 < ε → ∃ φ' ∈ σ, eLpNorm (v - φ') 2 (m.μ.restrict m.D) < ε) ∧ φ = LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α v},
      f ∈ LocalHarmonicAnalysis.back hC (ArchimedeanSmoothedSpan ν d (PI hC m.fd)) := by
    rintro _ ⟨α, hα, v, v1, v2, v3, rfl⟩
    have a : IsApproximableBy (ΓG E n) m.μ m.D σ v := ⟨v1, v2, v3⟩
    obtain ⟨w, hw⟩ := exists_hat_of_apx hC m.fd a
    obtain ⟨hc, hs, hv⟩ := d.test_S (m := m) ν H (PI hC m.fd) hα
    obtain ⟨hm, e⟩ := convolution_mem hC m.fd H.Γfin a hw hc hs
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    show jH hC _ ∈ ArchimedeanSmoothedSpan ν d (PI hC m.fd)
    rw [e]
    exact hv w
  obtain ⟨t, ht, e⟩ := (Submodule.span_le (p := LocalHarmonicAnalysis.back hC (ArchimedeanSmoothedSpan ν d (PI hC m.fd))).2 le) h.2
  exact ⟨t, e, ht⟩
end Dat
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (WhittakerFunctionalData₂ Cc opG op_l op_f AmbientHilbertSpace ambientHilbertEmbedding πB test_c)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR matL pF jG)
open UnitaryWhittaker.FlathDecomposition (Hyp pC_eq_one_of_mem_finiteAdelic pV_eq_one_of_mem_Ginf semilocalCharacter_zero W_add W_smul W_left mem_unipotent_iff_radical)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem ind_lc {X : Type} [TopologicalSpace X] {U : Set X} (h : IsClopen U) : IsLocallyConstant (U.indicator (1 : X → ℂ)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases a : x ∈ U
  · filter_upwards [h.isOpen.mem_nhds a] with y hy
    simp [a, hy]
  · filter_upwards [h.compl.isOpen.mem_nhds a] with y hy
    simp [a, Set.indicator_of_notMem hy]
def complexMatrixTuple : (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) →ₗ[ℝ] MatrixTuple (AutomorphicRepresentationsGL.CP E) n where
  toFun M := fun c => Matrix.of fun i j => (M i j).2 c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem complexMatrixTuple_toMixedMatrix (X : MatrixTuple (AutomorphicRepresentationsGL.CP E) n) : complexMatrixTuple (toR X) = X := rfl
theorem pFh_cont : Continuous fun h : FiniteAdelicSubgroup E n => pF h.1.1 :=
  (SymplecticTransfer.glMap_cont continuous_snd).comp (continuous_subtype_val.comp continuous_subtype_val)
theorem jG_pF_eq_self (h : FiniteAdelicSubgroup E n) : jG (((1, 1), pF h.1.1) : AutomorphicRepresentationsGL.GA E (OddUnitaryIndex n)) = h.1.1 := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self h.1.1]
  congr 1
  refine Prod.ext (Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))
    (funext fun w => ?_)) rfl
  exact (congrArg Subtype.val (pC_eq_one_of_mem_finiteAdelic h.2 w)).symm
theorem pFh_ind : IsInducing fun h : FiniteAdelicSubgroup E n => pF h.1.1 := by
  have c : Continuous fun b : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => jG (((1, 1), b) : AutomorphicRepresentationsGL.GA E (OddUnitaryIndex n)) :=
    LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous.comp (continuous_const.prodMk continuous_id)
  refine IsInducing.of_comp pFh_cont c ?_
  have e : ((fun b : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => jG (((1, 1), b) : AutomorphicRepresentationsGL.GA E (OddUnitaryIndex n))) ∘ fun h : FiniteAdelicSubgroup E n => pF h.1.1) =
      fun h : FiniteAdelicSubgroup E n => h.1.1 := funext jG_pF_eq_self
  rw [e]
  exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
theorem exists_open_subgroup_finiteComponent {J : Subgroup (FiniteAdelicSubgroup E n)} (Jo : IsOpen (J : Set (FiniteAdelicSubgroup E n))) :
    ∃ J0 : Subgroup (GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), IsOpen (J0 : Set (GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) ∧ ∀ h : FiniteAdelicSubgroup E n, pF h.1.1 ∈ J0 → h ∈ J := by
  have m1 : (J : Set (FiniteAdelicSubgroup E n)) ∈ 𝓝 (1 : FiniteAdelicSubgroup E n) := Jo.mem_nhds J.one_mem
  rw [pFh_ind.nhds_eq_comap, Filter.mem_comap] at m1
  obtain ⟨U, hU, s⟩ := m1
  have u1 : U ∈ 𝓝 (1 : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by simpa using hU
  letI : LinearOrder (OddUnitaryIndex n) := LinearOrder.lift' (ixE n) (ixE n).injective
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := OddUnitaryIndex n)
  obtain ⟨J0, a, b⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_J (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) u1
  exact ⟨J0, a, fun h hh => s (b hh)⟩
theorem mem_squareIntegrable_of_closedInv {𝒩 : Set (Subgroup (AdelicOddUnitary E n))} {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) (t : σ) :
    t.1 ∈ LocalHarmonicAnalysis.C2S (ΓG E n) m.μ m.D ∅ :=
  let c := hC.1 t.2; ⟨c.1, c.2.1, c.2.2.1, fun _ h => h.elim⟩
namespace Dat
variable (d : Dat E n)
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] [MeasurableSpace (ArchimedeanUnitaryGroup E n)] [BorelSpace (ArchimedeanUnitaryGroup E n)]
  [LocallyCompactSpace (FiniteAdelicSubgroup E n)] (ν : Measure (ArchimedeanUnitaryGroup E n)) [ν.IsHaarMeasure]
  {W : AmbientHilbertSpace m.fd →ₗ[ℂ] ℂ} (S : WhittakerFunctionalData₂ m.fd d.eS d.pp W (· ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (fun u => (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹))
  (hW : ∀ g φ, W ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = UnitaryLift.Wφ ψ m φ.1 g)
  {𝒩 : Set (Subgroup (AdelicOddUnitary E n))} {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ)
  {T' : HS hC →L[ℂ] AmbientHilbertSpace m.fd} (t1 : ∀ (φ : σ) h, T' (jH hC φ) = ambientHilbertEmbedding m.fd ⟨φ.1, h⟩)
  (t2 : ∀ g x, T' ((PI hC m.fd).ρ g x) = (πB m.fd).ρ g (T' x)) {E1 : URep (ArchimedeanUnitaryGroup E n)}
def SmoothedFunctionalSpan (d : Dat E n) (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) (T' : HS hC →L[ℂ] AmbientHilbertSpace m.fd) (W : AmbientHilbertSpace m.fd →ₗ[ℂ] ℂ)
    (E1 : URep (ArchimedeanUnitaryGroup E n)) : Submodule ℂ (ArchimedeanUnitaryGroup E n → ℂ) :=
  Submodule.span ℂ {f | ∃ κ : IntertwinerSpace hC m.fd E1 d.pp, ∃ a, (uL (AutomorphicRepresentationsGL.CP E) n).Test a ∧ ∃ y,
    f = fun g => lam ν m.fd hC W T' d.pp κ (fun z => a ((uL _ n).r (g⁻¹ * z))) y}
include S hW t1 t2 in
theorem whittaker_mem_smoothedFunctionalSpan (H : Hyp ψ m) {f : Gen2 (j1 d.pp) (j2 d.pp)} {ip} (P : FlathSmoothTensorDecomposition f (PI hC m.fd) E1 ip) {φ} (h : SmV m σ φ)
    (h0 : FiniteAdelicSubgroup E n) : (fun g => UnitaryLift.Wφ ψ m φ (d.pp (g, h0))) ∈ SmoothedFunctionalSpan ν d hC T' W E1 := by
  obtain ⟨t, rfl, ht⟩ := d.exists_smoothed_of_smoothVector ν H hC h
  let L : HS hC →ₗ[ℂ] (ArchimedeanUnitaryGroup E n → ℂ) := LinearMap.pi fun g =>
    W ∘ₗ ((πB m.fd).ρ (d.pp (g, h0))).toLinearEquiv.toLinearMap ∘ₗ T'.toLinearMap
  have le : ArchimedeanSmoothedSpan ν d (PI hC m.fd) ≤ (SmoothedFunctionalSpan ν d hC T' W E1).comap L := Submodule.span_le.2 (by
    rintro _ ⟨a, ta, w, hw, rfl⟩
    obtain ⟨M, κ, y, hx⟩ := expand ν t2 S P (test_c ta) hw h0
    have e : L (opG ν d.pp (PI hC m.fd) (fun g => a ((uL _ n).r g)) w) = ∑ i, fun g =>
        lam ν m.fd hC W T' d.pp (κ i) (fun z => a ((uL _ n).r (g⁻¹ * z))) (y i) := funext fun g => by
      rw [Finset.sum_apply]; exact hx g
    show L _ ∈ SmoothedFunctionalSpan ν d hC T' W E1
    rw [e]
    exact sum_mem fun i _ => Submodule.subset_span ⟨κ i, a, ta, y i, rfl⟩)
  have e : (fun g => UnitaryLift.Wφ ψ m t.1 (d.pp (g, h0))) = L (jH hC t) := funext fun g => by
    show _ = W ((πB m.fd).ρ _ (T' (jH hC t)))
    rw [t1 t (mem_squareIntegrable_of_closedInv hC t)]
    exact (hW _ ⟨t.1, mem_squareIntegrable_of_closedInv hC t⟩).symm
  rw [e]
  exact le ht
include S t2 in
theorem lam_wf (κ : IntertwinerSpace hC m.fd E1 d.pp) (H : Hyp ψ m) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsWhittakerFunctionalForm (fun u : ArchimedeanUnitaryGroup E n => ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) (c1 ψ) E1
    fun a x => lam ν m.fd hC W T' d.pp κ a x := by
  refine S.wf ν (T'.comp κ.1) (fun g x => ?_) (κ.2.2.mono fun k h x => ?_) fun u hu => ?_
  · exact (congrArg T' (κ.2.1 g x)).trans (t2 _ _)
  · exact (t2 _ _).symm.trans (congrArg T' (h x))
  · have e : (d.pp (u, 1)) = (d.eG u).1 := by rw [d.pp_eq_eG_mul]; simp
    rw [e]
    exact ⟨d.mem_N H hu, by rw [d.chi_N H hu]; rfl⟩
theorem c1_eq (H : Hyp ψ m) {c : AutomorphicRepresentationsGL.CP E → ℝ} (hc : ∀ w, ∀ g : RealOddUnitary n, ψ.re w g =
      Complex.exp (2 * Real.pi * Complex.I * (c w * (aN g).re : ℝ))) (u : ArchimedeanUnitaryGroup E n) (hu : ∀ w, u w ∈ OddUnitaryBorelRadical n ℂ) :
    conj (c1 ψ u⁻¹) = Complex.exp (Complex.I * ((∑ w, 2 * (-Real.pi * c w) * (aN (u w)).re : ℝ) : ℂ)) := by
  have e1 : ∏ w, ψ.re w (u⁻¹ w) = Complex.exp (Complex.I * ((∑ w, 2 * (-Real.pi * c w) * (aN (u w)).re : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hc, Pi.inv_apply, aN_inv_eq_neg (hu w)]
    congr 1
    push_cast
    simp only [Complex.neg_re, Complex.ofReal_neg]
    ring
  rw [c1, e1, ← Complex.exp_neg, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
end Dat
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (WhittakerFunctionalData₂ Cc opG op_l op_f AmbientHilbertSpace ambientHilbertEmbedding πB test_c)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR matL pF jG)
open UnitaryWhittaker.FlathDecomposition (Hyp pC_eq_one_of_mem_finiteAdelic pV_eq_one_of_mem_Ginf semilocalCharacter_zero W_add W_smul W_left mem_unipotent_iff_radical)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
namespace Dat
variable (d : Dat E n)
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] [MeasurableSpace (ArchimedeanUnitaryGroup E n)] [BorelSpace (ArchimedeanUnitaryGroup E n)]
  [LocallyCompactSpace (FiniteAdelicSubgroup E n)] (ν : Measure (ArchimedeanUnitaryGroup E n)) [ν.IsHaarMeasure]
  {W : AmbientHilbertSpace m.fd →ₗ[ℂ] ℂ} (S : WhittakerFunctionalData₂ m.fd d.eS d.pp W (· ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (fun u => (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹))
  (hW : ∀ g φ, W ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = UnitaryLift.Wφ ψ m φ.1 g)
  {𝒩 : Set (Subgroup (AdelicOddUnitary E n))} {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ)
  {T' : HS hC →L[ℂ] AmbientHilbertSpace m.fd} (t1 : ∀ (φ : σ) h, T' (jH hC φ) = ambientHilbertEmbedding m.fd ⟨φ.1, h⟩)
  (t2 : ∀ g x, T' ((PI hC m.fd).ρ g x) = (πB m.fd).ρ g (T' x)) {E1 : URep (ArchimedeanUnitaryGroup E n)}
theorem exα (H : Hyp ψ m) {a : MatrixTuple (AutomorphicRepresentationsGL.CP E) n → ℂ} (ta : (uL (AutomorphicRepresentationsGL.CP E) n).Test a) {J : Subgroup (FiniteAdelicSubgroup E n)}
    (Jo : IsOpen (J : Set (FiniteAdelicSubgroup E n))) (Jk : IsCompact (J : Set (FiniteAdelicSubgroup E n))) :
    ∃ (α : AdelicOddUnitary E n → ℂ) (J1 : Subgroup (FiniteAdelicSubgroup E n)), α ∈ UnitaryTestFunctions (OddFormMatrix n (AdeleRingProduct E)) ∧ Continuous α ∧ HasCompactSupport α ∧ J1 ≤ J ∧
      IsOpen (J1 : Set (FiniteAdelicSubgroup E n)) ∧ IsCompact (J1 : Set (FiniteAdelicSubgroup E n)) ∧
      ∀ y, α y = a ((uL _ n).r (d.eX y).1) * (J1 : Set (FiniteAdelicSubgroup E n)).indicator 1 (d.eX y).2 := by
  obtain ⟨J0, J0o, h0⟩ := exists_open_subgroup_finiteComponent Jo
  let pf : FiniteAdelicSubgroup E n →* GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (pF (ι := OddUnitaryIndex n) (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp ((UG (OddFormMatrix n (AdeleRingProduct E))).subtype.comp (FiniteAdelicSubgroup E n).subtype)
  have pfc : Continuous pf := pFh_cont
  let J1 : Subgroup (FiniteAdelicSubgroup E n) := J0.comap pf
  have J1o : IsOpen (J1 : Set (FiniteAdelicSubgroup E n)) := J0o.preimage pfc
  have J1k : IsCompact (J1 : Set (FiniteAdelicSubgroup E n)) := Jk.of_isClosed_subset (J1.isClosed_of_isOpen J1o) fun h hh => h0 h hh
  let aa : (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) → ℂ := fun M => a (complexMatrixTuple M)
  have aac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) aa :=
    ta.1.comp (LinearMap.toContinuousLinearMap (complexMatrixTuple (E := E) (n := n))).contDiff
  let bb : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ := (J0 : Set (GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).indicator 1
  have bbl : IsLocallyConstant bb := ind_lc ⟨J0.isClosed_of_isOpen J0o, J0o⟩
  let α : AdelicOddUnitary E n → ℂ := fun g => aa (matL g.1) * bb (pF g.1)
  have hα : ∀ y, α y = a ((uL _ n).r (d.eX y).1) * (J1 : Set (FiniteAdelicSubgroup E n)).indicator 1 (d.eX y).2 := fun y => by
    have e : y = (d.eG (d.eX y).1).1 * (d.eX y).2.1 := (d.hp y).symm.trans (d.pp_eq_eG_mul _)
    show aa (matL y.1) * bb (pF y.1) = _
    congr 1
    · conv_lhs => rw [e]
      rw [show matL ((d.eG (d.eX y).1).1 * (d.eX y).2.1).1 = matL (d.eG (d.eX y).1).1.1 from archimedeanMatrix_mul_finite _ _ (d.eX y).2.2,
        ← d.toR_r]
      rfl
    · conv_lhs => rw [e]
      rw [show pF ((d.eG (d.eX y).1).1 * (d.eX y).2.1).1 = pF (d.eX y).2.1.1 from pF_mul_left_of_mem_Ginf _ _ (d.eG _).2]
      by_cases c : (d.eX y).2 ∈ J1
      · rw [Set.indicator_of_mem (show (d.eX y).2 ∈ (J1 : Set (FiniteAdelicSubgroup E n)) from c)]
        exact Set.indicator_of_mem (show pF (d.eX y).2.1.1 ∈ (J0 : Set (GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) from c) _
      · rw [Set.indicator_of_notMem (show (d.eX y).2 ∉ (J1 : Set (FiniteAdelicSubgroup E n)) from c)]
        exact Set.indicator_of_notMem (show pF (d.eX y).2.1.1 ∉ (J0 : Set (GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) from c) _
  have hs : HasCompactSupport α := HasCompactSupport.intro
    (d.eX.toHomeomorph.isCompact_preimage.2 (ta.2.isCompact.prod J1k)) fun y hy => by
    rw [hα]
    by_contra c
    exact hy ⟨subset_tsupport _ (left_ne_zero_of_mul c), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul c)⟩
  have mc : Continuous fun g : AdelicOddUnitary E n => matL g.1 := continuous_pi fun i => continuous_pi fun j =>
    ((Units.continuous_val.matrix_elem i j).fst).comp continuous_subtype_val
  have fc : Continuous fun g : AdelicOddUnitary E n => pF g.1 := (SymplecticTransfer.glMap_cont continuous_snd).comp continuous_subtype_val
  have this : Continuous α := (aac.continuous.comp mc).mul (bbl.continuous.comp fc)
  exact ⟨α, J1, Submodule.subset_span ⟨hs, aa, bb, aac, bbl, fun g => rfl⟩, this, hs, fun h hh => h0 h hh, J1o, J1k, hα⟩
theorem co_vec (H : Hyp ψ m) {a : MatrixTuple (AutomorphicRepresentationsGL.CP E) n → ℂ} (ta : (uL (AutomorphicRepresentationsGL.CP E) n).Test a) {x : HS hC}
    (hx : ∀ᶠ k in 𝓝 (1 : FiniteAdelicSubgroup E n), (PI hC m.fd).ρ (j2 d.pp k) x = x) :
    ∃ t : σ, SmV m σ t.1 ∧ jH hC t = opG ν d.pp (PI hC m.fd) (fun g => a ((uL _ n).r g)) x := by
  obtain ⟨Jc, Jo, Jk, hJ⟩ := H.fl.lg _ hx
  obtain ⟨α, J1, hT, ac, hs, le, J1o, J1k, hα⟩ := d.exα H ta Jo Jk
  obtain ⟨v, va, vh⟩ := exists_isApproximableBy hC m.fd x
  obtain ⟨hm, e⟩ := convolution_mem hC m.fd H.Γfin va vh ac hs
  obtain ⟨c, c0, hf⟩ := fubini_smoothing_operator m.μ ν (Measure.haar : Measure (FiniteAdelicSubgroup E n)) d.eX d.hp
  have cI : Cc ((J1 : Set (FiniteAdelicSubgroup E n)).indicator (1 : FiniteAdelicSubgroup E n → ℂ)) :=
    ⟨(ind_lc ⟨J1.isClosed_of_isOpen J1o, J1o⟩).continuous, HasCompactSupport.intro J1k fun h hh => Set.indicator_of_notMem hh _⟩
  have k1 := hf (PI hC m.fd) (fun g => a ((uL _ n).r g)) _ (test_c ta) cI α hα x
  have fx : ∀ k ∈ J1, (PI hC m.fd).ρ (d.pp (1, k)) x = x := fun k hk => hJ (le hk)
  have r2 := R2_ind (p := d.pp) (Measure.haar : Measure (FiniteAdelicSubgroup E n)) (PI hC m.fd) x J1o fx
  rw [r2] at k1
  have v0 : ((Measure.haar : Measure (FiniteAdelicSubgroup E n)).real J1 : ℂ) ≠ 0 := by
    have : 0 < (Measure.haar : Measure (FiniteAdelicSubgroup E n)).real J1 :=
      ENNReal.toReal_pos (J1o.measure_pos _ ⟨1, J1.one_mem⟩).ne' J1k.measure_lt_top.ne
    exact_mod_cast this.ne'
  generalize ((Measure.haar : Measure (FiniteAdelicSubgroup E n)).real J1 : ℂ) = vol at k1 v0
  have e2 : opG ν d.pp (PI hC m.fd) (fun g => a ((uL _ n).r g)) (vol • x) =
      vol • opG ν d.pp (PI hC m.fd) (fun g => a ((uL _ n).r g)) x := by
    simp only [opG, map_smul, smul_comm (a _) vol, integral_smul]
  rw [e2] at k1
  have e' : jH hC ⟨_, hm⟩ = ∫ y, α y • (PI hC m.fd).ρ y x ∂m.μ := e
  rw [← e'] at k1
  refine ⟨(vol⁻¹ * ((c : ℝ) : ℂ)) • ⟨_, hm⟩, ⟨Submodule.smul_mem _ _ hm, Submodule.smul_mem _ _
    (Submodule.subset_span ⟨α, hT, v, va.1, va.2.1, va.2.2, rfl⟩)⟩, ?_⟩
  rw [map_smul, mul_smul, k1, smul_smul, inv_mul_cancel₀ v0, one_smul]
include S hW t1 t2 in
theorem co (H : Hyp ψ m) (κ : IntertwinerSpace hC m.fd E1 d.pp) {a : MatrixTuple (AutomorphicRepresentationsGL.CP E) n → ℂ} (ta : (uL (AutomorphicRepresentationsGL.CP E) n).Test a) (y : E1.E) :
    ∃ φ, SmV m σ φ ∧ ∀ g, lam ν m.fd hC W T' d.pp κ (fun z => a ((uL _ n).r (g⁻¹ * z))) y = UnitaryLift.Wφ ψ m φ (d.pp (g, 1)) := by
  obtain ⟨t, ts, jt⟩ := d.co_vec ν hC H ta (x := κ.1 y) (κ.2.2.mono fun k h => h y)
  refine ⟨t.1, ts, fun g => ?_⟩
  have e : UnitaryLift.Wφ ψ m t.1 (d.pp (g, 1)) = W ((πB m.fd).ρ (d.pp (g, 1)) (T' (jH hC t))) := by
    rw [t1 t (mem_squareIntegrable_of_closedInv hC t)]
    exact (hW _ ⟨t.1, mem_squareIntegrable_of_closedInv hC t⟩).symm
  rw [e, jt, integratedOperator_intertwine ν t2 S (test_c ta), ← op_l ν (πB m.fd) (fun g => a ((uL _ n).r g)) g _ (S.int ν _ (test_c ta) _)]
  rfl
end Dat
end RealWhittakerModels
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace IsLocalFunctionFamily
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (WhittakerFunctionalData₂ Cc opG op_l op_f AmbientHilbertSpace ambientHilbertEmbedding πB test_c)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
open UnitaryWhittaker.FlathDecomposition (Hyp piS iS)
open UnitaryWhittaker.RealWhittakerModels (ArchimedeanUnitaryGroup Dat PI)
open ContinuousLinearMap (adjoint)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
def SmoothedFunctionSubspace (m : BorelRadicalQuotientMeasure E n) (σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)) : Submodule ℂ (AdelicOddUnitary E n → ℂ) where
  carrier := {φ | SmV m σ φ}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
  smul_mem' := fun c _ a => ⟨Submodule.smul_mem _ c a.1, Submodule.smul_mem _ c a.2⟩
variable {𝒩 : Set (Subgroup (AdelicOddUnitary E n))} {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)}
def SmoothedVectorSubspace (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) : Submodule ℂ (HS hC) :=
  ((SmoothedFunctionSubspace m σ).comap σ.subtype).map (jH hC)
theorem mem_smoothedVectorSubspace (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) {x} : x ∈ SmoothedVectorSubspace hC ↔ ∃ t : σ, SmV m σ t.1 ∧ jH hC t = x := Iff.rfl
theorem lcF (H : Hyp ψ m) : LocallyCompactSpace (FiniteAdelicSubgroup E n) := by
  obtain ⟨J, Jo, Jk, -⟩ := H.fl.lg _ Filter.univ_mem
  exact Jk.locallyCompactSpace_of_mem_nhds_of_group (Jo.mem_nhds J.one_mem)
section dat
variable (d : Dat E n) [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] [MeasurableSpace (ArchimedeanUnitaryGroup E n)] [BorelSpace (ArchimedeanUnitaryGroup E n)]
  [LocallyCompactSpace (FiniteAdelicSubgroup E n)] (ν : Measure (ArchimedeanUnitaryGroup E n)) [ν.IsHaarMeasure] (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ)
include ν in
theorem map_mem_smoothedVectorSubspace (H : Hyp ψ m) (T : HS hC →L[ℂ] HS hC)
    (hc : ∀ g x, T ((PI hC m.fd).ρ (d.pp (g, 1)) x) = (PI hC m.fd).ρ (d.pp (g, 1)) (T x))
    (hs : ∀ x, ∀ᶠ k in 𝓝 (1 : FiniteAdelicSubgroup E n), (PI hC m.fd).ρ (RealWhittakerModels.j2 d.pp k) (T x) = T x) {t : σ} (ht : SmV m σ t.1) :
    T (jH hC t) ∈ SmoothedVectorSubspace hC := by
  obtain ⟨W, S, -⟩ := d.exS H
  obtain ⟨t', e, h⟩ := d.exists_smoothed_of_smoothVector ν H hC ht
  obtain rfl : t' = t := Subtype.ext e
  have le : Dat.ArchimedeanSmoothedSpan ν d (PI hC m.fd) ≤ (SmoothedVectorSubspace hC).comap T.toLinearMap := Submodule.span_le.2 (by
    rintro _ ⟨a, ta, w, hw, rfl⟩
    obtain ⟨t2, s2, e2⟩ := d.co_vec ν hC H ta (x := T w) (hs w)
    have : T (opG ν d.pp (PI hC m.fd) (fun g => a ((RealWhittakerModels.uL _ n).r g)) w) =
        opG ν d.pp (PI hC m.fd) (fun g => a ((RealWhittakerModels.uL _ n).r g)) (T w) :=
      (T.integral_comp_comm (S.int ν (PI hC m.fd) (test_c ta) w)).symm.trans
        (integral_congr_ae (.of_forall fun g => (map_smul _ _ _).trans (congrArg _ (hc _ _))))
    show T _ ∈ SmoothedVectorSubspace hC
    rw [this, ← e2]
    exact ⟨t2, s2, rfl⟩)
  exact le h
end dat
section gen
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {E' : URep G1} {π : UnitaryContinuousRep H}
def jeT (j e : JSp E' π j1 j2) : π.E →L[ℂ] π.E := j.1 ∘L adjoint e.1
theorem compAdjoint_apply (j e : JSp E' π j1 j2) (x) : jeT j e x = j.1 (adjoint e.1 x) := rfl
theorem compAdjoint_comm (j e : JSp E' π j1 j2) (g x) : jeT j e (π.ρ (j1 g) x) = π.ρ (j1 g) (jeT j e x) := by
  rw [compAdjoint_apply, compAdjoint_apply, LocalHarmonicAnalysis.adj_tw e.1 _ _ (e.2.1 g), j.2.1]
theorem compAdjoint_smooth (j e : JSp E' π j1 j2) (x) : ∀ᶠ k in 𝓝 (1 : G2), π.ρ (j2 k) (jeT j e x) = jeT j e x :=
  j.2.2.mono fun k hk => hk _
end gen
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant]
theorem jT' (H : Hyp ψ m) (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) {E' : URep (ArchimedeanUnitarySubgroup E n)}
    (j e : JSp E' (PI hC m.fd) FlathDecomposition.j1 FlathDecomposition.j2) {t : σ} (ht : SmV m σ t.1) : jeT j e (jH hC t) ∈ SmoothedVectorSubspace hC := by
  refine (RealWhittakerModels.Hyp.dat H).elim fun d => ?_
  let _ : MeasurableSpace (ArchimedeanUnitaryGroup E n) := borel _
  have : BorelSpace (ArchimedeanUnitaryGroup E n) := ⟨rfl⟩
  have := lcF H
  have p1 : ∀ g, d.pp (g, 1) = FlathDecomposition.j1 (d.eG g) := fun g => by rw [d.pp_eq_eG_mul]; simp
  have p2 : ∀ k, RealWhittakerModels.j2 d.pp k = FlathDecomposition.j2 k := fun k => by
    show d.pp (1, k) = _
    rw [d.pp_eq_eG_mul]; simp
  refine map_mem_smoothedVectorSubspace d (Measure.haar : Measure (ArchimedeanUnitaryGroup E n)) hC H (jeT j e) (fun g x => ?_) (fun x => ?_) ht
  · rw [p1]
    exact compAdjoint_comm j e _ x
  · simp only [p2]
    exact compAdjoint_smooth j e x
theorem intertwiner_adjoint_mem_smoothedVectorSubspace (H : Hyp ψ m) (hσ : IsCusp m σ) {E' : URep (ArchimedeanUnitarySubgroup E n)} (j e : JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2)
    {t : σ} (ht : SmV m σ t.1) : j.1 (adjoint e.1 (iS H hσ t)) ∈ SmoothedVectorSubspace hσ.1 :=
  jT' H hσ.1 j e ht
end IsLocalFunctionFamily
end UnitaryWhittaker
end
end
