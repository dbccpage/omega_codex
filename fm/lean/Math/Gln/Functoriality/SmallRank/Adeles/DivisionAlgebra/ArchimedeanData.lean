import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.OrdersInSplitAlgebra
section
open scoped NumberField TensorProduct
open NumberField
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
theorem arch_one {E : Type} [Field E] (B : Type) [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
    [Algebra.IsCentral E B] {n : ℕ} (hd : Module.finrank E B = n ^ 2) (φ : E →+* ℂ) :
    ∃ ψ : B →+* Matrix (Fin n) (Fin n) ℂ, ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a) := by
  let _ := φ.toAlgebra
  have := DefiniteUnitaryGroup.isSimpleRing_baseChange (E := E) (B := B) ℂ
  obtain ⟨m, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ (ℂ ⊗[E] B)
  have h1 : Module.finrank ℂ (ℂ ⊗[E] B) = m ^ 2 := by
    rw [e.toLinearEquiv.finrank_eq]; simp [Module.finrank_matrix, sq]
  have h2 : Module.finrank ℂ (ℂ ⊗[E] B) = n ^ 2 := by rw [Module.finrank_baseChange, hd]
  have hm : m = n := by
    have := h1.symm.trans h2
    exact (Nat.pow_left_injective two_ne_zero) this
  subst hm
  refine ⟨e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, fun a => ?_⟩
  change e (1 ⊗ₜ algebraMap E B a) = _
  have h : (1 : ℂ) ⊗ₜ[E] algebraMap E B a = algebraMap ℂ (ℂ ⊗[E] B) (φ a) := by
    rw [Algebra.algebraMap_eq_smul_one (A := B), TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one]; rfl
  rw [h, e.commutes]; rfl
end SimpleTraceFormula.DivisionAlgebraAdeles
namespace SimpleTraceFormula
open DivisionAlgebraAdeles in
theorem arb : ArchimedeanDataExist₂ := by
  intro n E _ _ B _ _ _ _ hd
  choose ψ hψ using fun v : InfinitePlace E => arch_one B hd v.embedding
  have hb : Function.Bijective fun v : InfinitePlace E => InfinitePlace.mk v.embedding := by
    simp only [InfinitePlace.mk_embedding]; exact Function.bijective_id
  exact ⟨{ I := InfinitePlace E, dec := Classical.decEq _, φ := fun v => v.embedding, bij := hb, ψ := ψ, scal := hψ }⟩
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Filter DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
namespace SimpleTraceFormula.DivisionAlgebraAdeles
section
variable {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
section
variable {A : Type} [CommRing A] [Algebra E A] {A' : Type} [CommRing A'] [Algebra E A']

theorem repr_map {ι : Type} (e : Module.Basis ι E B) (f : A →ₗ[E] A') (x : A ⊗[E] B) (i : ι) :
    (e.baseChange A').repr (TensorProduct.map f LinearMap.id x) i = f ((e.baseChange A).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp


variable [TopologicalSpace A] [IsTopologicalRing A]

instance modTop : IsModuleTopology A (A ⊗[E] B) := ⟨rfl⟩
instance topRing : IsTopologicalRing (A ⊗[E] B) := IsModuleTopology.isTopologicalRing A _

noncomputable def linHomeo {M : Type} [AddCommGroup M] [Module A M] [TopologicalSpace M]
    [IsModuleTopology A M] (φ : A ⊗[E] B ≃ₗ[A] M) : A ⊗[E] B ≃ₜ M :=
  haveI := IsModuleTopology.toContinuousAdd A M
  { toEquiv := φ.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap }

theorem cont_repr {ι : Type} (e : Module.Basis ι E B) (i : ι) :
    Continuous fun x : A ⊗[E] B => (e.baseChange A).repr x i :=
  IsModuleTopology.continuous_of_linearMap ((e.baseChange A).coord i)

instance tensT2 [T2Space A] : T2Space (A ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange A).equivFun).symm.t2Space

theorem cont_tmul (b : B) : Continuous fun a : A => a ⊗ₜ[E] b := by
  have : (fun a : A => a ⊗ₜ[E] b) = fun a => a • ((1 : A) ⊗ₜ[E] b) := by
    ext a; simp [TensorProduct.smul_tmul']
  rw [this]; fun_prop

theorem cont_tensor {M F : Type} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    [FunLike F (A ⊗[E] B) M] [AddMonoidHomClass F (A ⊗[E] B) M] (Φ : F)
    (h : ∀ b : B, Continuous fun a : A => Φ (a ⊗ₜ b)) : Continuous Φ := by
  let e := Module.finBasis E B
  have : (Φ : _ → M) = fun x => ∑ i, Φ ((e.baseChange A).repr x i ⊗ₜ e i) := by
    ext x
    conv_lhs => rw [← (e.baseChange A).sum_repr x]
    simp [map_sum, TensorProduct.smul_tmul']
  rw [this]
  exact continuous_finsetSum _ fun i _ => (h _).comp (cont_repr e i)


theorem box_cpt {ι : Type} [Finite ι] (φ : A ⊗[E] B ≃ₗ[A] (ι → A)) {s : Set A} (hs : IsCompact s) :
    IsCompact {x | ∀ i, φ x i ∈ s} := by
  have := (linHomeo φ).isCompact_preimage.2 (isCompact_univ_pi fun _ : ι => hs)
  convert this using 1
  ext x; simp [linHomeo]

theorem box_open {ι : Type} [Finite ι] (φ : A ⊗[E] B ≃ₗ[A] (ι → A)) {s : Set A} (hs : IsOpen s) :
    IsOpen {x | ∀ i, φ x i ∈ s} := by
  have := (isOpen_set_pi Set.finite_univ fun (_ : ι) _ => hs).preimage (linHomeo φ).continuous
  convert this using 1
  ext x; simp [linHomeo]
end

theorem localProj_tmul (w : Pl E) (a : Ad E) (b : B) : pr B w (a ⊗ₜ b) = a w ⊗ₜ b := rfl

theorem repr_localProj {ι : Type} (e : Module.Basis ι E B) (w : Pl E) (x : Ad E ⊗[E] B) (i : ι) :
    (e.baseChange (Ew E w)).repr (pr B w x) i = (e.baseChange (Ad E)).repr x i w :=
  repr_map e (ev w).toLinearMap x i

theorem continuous_auxiliary (w : Pl E) : Continuous (pr B w) :=
  cont_tensor _ fun b => (cont_tmul b).comp (cont_eval w)

theorem ext_localProj {x y : Ad E ⊗[E] B} (h : ∀ w, pr B w x = pr B w y) : x = y :=
  ((Module.finBasis E B).baseChange (Ad E)).ext_elem fun i => FiniteAdeleRing.ext _ fun w => by
    rw [← repr_localProj, ← repr_localProj, h]

theorem glue_repr {ι : Type} [Finite ι] (e : Module.Basis ι E B) (y : ∀ w, LocalAlgebraAt B w)
    (h : {w | ¬ ∀ i, Valued.v ((e.baseChange (Ew E w)).repr (y w) i) ≤ 1}.Finite) :
    ∃ x : Ad E ⊗[E] B, ∀ w, pr B w x = y w := by
  refine ⟨(e.baseChange (Ad E)).equivFun.symm fun i => mkAd
    (fun w => (e.baseChange (Ew E w)).repr (y w) i) (h.subset fun w hw h' => hw (h' i)), fun w => ?_⟩
  refine (e.baseChange (Ew E w)).ext_elem fun i => ?_
  rw [repr_localProj, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, mkAd_apply]

theorem ae_repr {ι : Type} [Finite ι] (e : Module.Basis ι E B) (x : Ad E ⊗[E] B) :
    {w | ¬ ∀ i, Valued.v ((e.baseChange (Ew E w)).repr (pr B w x) i) ≤ 1}.Finite := by
  refine (Set.finite_iUnion fun i => ad_ae ((e.baseChange (Ad E)).repr x i)).subset fun w hw => ?_
  simpa [repr_localProj] using hw

noncomputable def singleAdelicAlgebra (w : Pl E) : LocalAlgebraAt B w →ₗ[E] Ad E ⊗[E] B := TensorProduct.map (singleTerm₂ w) LinearMap.id

@[simp] theorem pr_singleAdelicAlgebra (w : Pl E) (x : LocalAlgebraAt B w) : pr B w (singleAdelicAlgebra w x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp [singleAdelicAlgebra, localProj_tmul]

theorem pr_singleAdelicAlgebra_ne {w u : Pl E} (hu : u ≠ w) (x : LocalAlgebraAt B w) : pr B u (singleAdelicAlgebra w x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp [singleAdelicAlgebra, localProj_tmul, singleAdele_apply_of_ne hu]

theorem cont_singleAdelicAlgebra (w : Pl E) : Continuous (singleAdelicAlgebra (B := B) w) :=
  cont_tensor _ fun b => (cont_tmul b).comp (continuous_singleAdele w)

end
section
variable {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  {ι : Type} [Fintype ι] (e : Module.Basis ι E B)

def IntegralAdelicSpan : AddSubgroup (Ad E ⊗[E] B) where
  carrier := {x | ∀ i, (e.baseChange (Ad E)).repr x i ∈ finiteIntegralAdeles E}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by simpa using add_mem (hx i) (hy i)
  neg_mem' {x} hx i := by simpa using hx i

theorem isOpen_integralAdelicSpan : IsOpen (IntegralAdelicSpan e : Set (Ad E ⊗[E] B)) := box_open (e.baseChange (Ad E)).equivFun hat_open
theorem isCompact_integralAdelicSpan : IsCompact (IntegralAdelicSpan e : Set (Ad E ⊗[E] B)) := box_cpt (e.baseChange (Ad E)).equivFun hat_cpt

theorem smul_mem_integralAdelicSpan {a : Ad E} (ha : a ∈ finiteIntegralAdeles E) {x} (hx : x ∈ IntegralAdelicSpan e) : a • x ∈ IntegralAdelicSpan e := fun i => by
  simpa using mul_mem ha (hx i)

theorem exists_nsmul_mem_integralAdelicSpan (x : Ad E ⊗[E] B) : ∃ M : ℕ, 0 < M ∧ M • x ∈ IntegralAdelicSpan e := by
  classical
  choose M h h' using fun i => den_ad ((e.baseChange (Ad E)).repr x i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_nsmul, Finsupp.smul_apply, mul_smul]
  exact nsmul_mem (h' i) _

theorem exists_nsmul_mem_integralAdelicSpan_of_isCompact {s : Set (Ad E ⊗[E] B)} (hs : IsCompact s) : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ s, M • x ∈ IntegralAdelicSpan e :=
  den_cpt _ (isOpen_integralAdelicSpan e) (exists_nsmul_mem_integralAdelicSpan e) hs

theorem one_tmul_mem_integralAdelicSpan_iff (b : B) : (1 : Ad E) ⊗ₜ[E] b ∈ IntegralAdelicSpan e ↔ ∀ i, IsIntegral ℤ (e.repr b i) :=
  forall_congr' fun i => by rw [← algebraMap_mem_finiteIntegralAdeles_iff]; simp [Algebra.smul_def]

theorem dense_B : DenseRange fun b : B => (1 : Ad E) ⊗ₜ[E] b := by
  let e := Module.finBasis E B
  let φ := linHomeo (e.baseChange (Ad E)).equivFun
  refine (φ.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := E))
    φ.symm.continuous).mono ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨e.equivFun.symm c, φ.injective ?_⟩
  rw [Function.comp, φ.apply_symm_apply]
  ext i : 1
  change (e.baseChange (Ad E)).repr _ i = _
  rw [Module.Basis.baseChange_repr_tmul, ← e.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp [Algebra.smul_def]

theorem fin_bd (M : ℕ) (hM : 0 < M) (c : (E →+* ℂ) → ι → ℝ) :
    {b : B | M • (1 : Ad E) ⊗ₜ[E] b ∈ IntegralAdelicSpan e ∧ ∀ φ : E →+* ℂ, ∀ i, ‖φ (e.repr b i)‖ ≤ c φ i}.Finite := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  refine Set.Finite.of_finite_image (f := fun b => e.equivFun (M • b))
    ((Set.Finite.pi' fun i => Embeddings.finite_of_norm_le E ℂ (M * ∑ φ, |c φ i|)).subset ?_)
    (e.equivFun.injective.comp (nsmul_right_injective hM.ne')).injOn
  rintro _ ⟨b, ⟨h, h'⟩, rfl⟩ i
  rw [← TensorProduct.tmul_smul, one_tmul_mem_integralAdelicSpan_iff] at h
  refine ⟨h i, fun φ => ?_⟩
  beta_reduce
  rw [map_nsmul, Pi.smul_apply, map_nsmul]
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  gcongr
  exact ((h' φ i).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun φ => |c φ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ))

theorem fg_of_nsmul_mem_integralAdelicSpan (M : ℕ) (hM : 0 < M) (L : Submodule ℤ B) (h : ∀ b ∈ L, M • (1 : Ad E) ⊗ₜ[E] b ∈ IntegralAdelicSpan e) :
    L.FG := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  let f : L →ₗ[ℤ] (ι → 𝓞 E) := AddMonoidHom.toIntLinearMap
    { toFun := fun b i => ⟨e.repr (M • b.1) i, by
        have := h b b.2
        rw [← TensorProduct.tmul_smul, one_tmul_mem_integralAdelicSpan_iff] at this
        exact this i⟩
      map_zero' := funext fun i => Subtype.ext (by change e.repr (M • 0) i = 0; simp)
      map_add' := fun a b => funext fun i => Subtype.ext (by
        change e.repr (M • (a.1 + b.1)) i = e.repr (M • a.1) i + e.repr (M • b.1) i
        simp [mul_add]) }
  refine Module.Finite.iff_fg.1 (Module.Finite.of_injective f fun a b hab => Subtype.ext ?_)
  exact nsmul_right_injective hM.ne' (e.ext_elem fun i => congrArg Subtype.val (congrFun hab i))

end
end SimpleTraceFormula.DivisionAlgebraAdeles
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
section
variable {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  {ι : Type} [Fintype ι] (e : Module.Basis ι E B) (i₀ : ι)
theorem ex_dual : ∃ f : ι → B, ∀ (p : Ad E ⊗[E] B) i,
    (e.baseChange (Ad E)).repr (p * 1 ⊗ₜ f i) i₀ = (e.baseChange (Ad E)).repr p i := by
  let φ : B →ₗ[E] Module.Dual E B := (LinearMap.mul E B).flip.compr₂ (e.coord i₀)
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y hy => by
    by_contra h0
    have : e.coord i₀ (e i₀ * y⁻¹ * y) = 0 := congr($hy (e i₀ * y⁻¹))
    simp [inv_mul_cancel_right₀ h0] at this
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi
  choose f hf using fun i => hs (e.coord i)
  refine ⟨f, fun p i => ?_⟩
  have : ∀ x, e.repr (x * f i) i₀ = e.repr x i := fun x => congr($(hf i) x)
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [add_mul, h, h']
  | tmul a b => simp [this]
theorem dual_s2 {D₀ : ℕ} (p q : Ad E ⊗[E] B) (s1 : ∀ x : B, q * 1 ⊗ₜ x ∈ IntegralAdelicSpan e →
    D₀ • (e.baseChange (Ad E)).repr (p * 1 ⊗ₜ x) i₀ ∈ finiteIntegralAdeles E) (z) (hz : q * z ∈ IntegralAdelicSpan e) :
    D₀ • (e.baseChange (Ad E)).repr (p * z) i₀ ∈ finiteIntegralAdeles E := by
  have c : Continuous fun z => D₀ • (e.baseChange (Ad E)).repr (p * z) i₀ :=
    (continuous_nsmul D₀).comp ((cont_repr e i₀).comp (continuous_const_mul _))
  have := Dense.open_subset_closure_inter (dense_B (B := B))
    ((isOpen_integralAdelicSpan e).preimage (continuous_const_mul q)) hz
  refine closure_minimal ?_ (((finiteIntegralAdeles E).toAddSubgroup.isClosed_of_isOpen isOpen_finiteIntegralAdeles).preimage c) this
  rintro _ ⟨hx, x, rfl⟩
  exact s1 x hx
end
variable {n : ℕ} {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] (A : Arch n (E := E) B)
abbrev RR : Type := (A.I → Matrix (Fin n) (Fin n) ℂ) × (Ad E ⊗[E] B)
def val : DivisionAlgebraAdelicUnits A →* RR A where
  toFun h := (fun i => (h.1 i).val, h.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl
def jR : B →+* RR A :=
  (RingHom.pi A.ψ).prod (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom
theorem val_rat (b : Bˣ) : val A (rationalUnits A b) = jR A b := rfl
theorem val_cont : Continuous (val A) := by
  have a : Continuous fun h : DivisionAlgebraAdelicUnits A => fun i => (h.1 i).val :=
    continuous_pi fun i => Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)
  have b : Continuous fun h : DivisionAlgebraAdelicUnits A => h.2.val := Units.continuous_val.comp continuous_snd
  exact a.prodMk b
theorem val_two (k : ℤ) (h : DivisionAlgebraAdelicUnits A) :
    val A (two A ^ k * h) = (((2 : ℝ) ^ k) • (val A h).1, (val A h).2) := by
  refine Prod.ext (funext fun i => ?_) (by simp [val, two])
  change ((Matrix.GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k : GL (Fin n) ℂ)).val *
    (h.1 i).val = ((2 : ℝ) ^ k) • (h.1 i).val
  rw [← map_zpow]
  change Matrix.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero ^ k).val * _ = _
  ext p q
  simp
theorem two_comm (h : DivisionAlgebraAdelicUnits A) : Commute (two A) h :=
  Prod.ext (funext fun i => Units.ext (Matrix.scalar_commute (2 : ℂ) (fun _ => Commute.all _ _) (h.1 i).val))
    (by simp [two])
theorem mem_Gam {g : DivisionAlgebraAdelicUnits A} : g ∈ RationalUnitsLattice A ↔ ∃ (k : ℤ) (b : Bˣ), g = two A ^ k * rationalUnits A b := by
  let T : Subgroup (DivisionAlgebraAdelicUnits A) :=
    { carrier := {g | ∃ (k : ℤ) (b : Bˣ), g = two A ^ k * rationalUnits A b}
      one_mem' := ⟨0, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k, b, rfl⟩ ⟨l, c, rfl⟩
        refine ⟨k + l, b * c, ?_⟩
        rw [map_mul, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (rationalUnits A b),
          ← ((two_comm A _).zpow_left l).eq, mul_assoc]
      inv_mem' := by
        rintro _ ⟨k, b, rfl⟩
        exact ⟨-k, b⁻¹, by rw [((two_comm A _).zpow_left _).eq, mul_inv_rev, map_inv, zpow_neg]⟩ }
  refine ⟨fun h => (sup_le ?_ ?_ : RationalUnitsLattice A ≤ T) h, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨0, b, by simp⟩
  · rintro _ ⟨k, rfl⟩; exact ⟨k, 1, by simp⟩
  · rintro ⟨k, b, rfl⟩
    exact mul_mem (Subgroup.mem_sup_right ⟨k, rfl⟩) (Subgroup.mem_sup_left ⟨b, rfl⟩)
theorem cnt : Countable (RationalUnitsLattice A) := by
  have : Countable B := (Module.finBasis E B).equivFun.injective.countable
  have : Countable Bˣ := Units.val_injective.countable
  refine ((Set.countable_range fun p : ℤ × Bˣ => two A ^ p.1 * rationalUnits A p.2).mono fun g h => ?_).to_subtype
  obtain ⟨k, b, e⟩ := (mem_Gam A).1 h
  exact ⟨(k, b), e.symm⟩
theorem val_cpt {Q Q' : Set (RR A)} (h : IsCompact Q) (h' : IsCompact Q') :
    ∃ K : Set (DivisionAlgebraAdelicUnits A), IsCompact K ∧ ∀ g, val A g ∈ Q → val A g⁻¹ ∈ Q' → g ∈ K :=
  ⟨_, (isCompact_univ_pi fun i => AutomorphicRepresentationsGL.unit_cpt (h.image ((continuous_apply i).comp continuous_fst))
    (h'.image ((continuous_apply i).comp continuous_fst))).prod
    (AutomorphicRepresentationsGL.unit_cpt (h.image continuous_snd) (h'.image continuous_snd)),
    fun _ a b => ⟨fun _ _ => ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩, ⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩⟩
variable [Algebra.IsCentral E B]
theorem ex_l (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {ι : Type} (e : Module.Basis ι E B) (i : A.I) (k : ι) :
    ∃ l : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ, ∀ b, l (A.ψ i b) = A.φ i (e.repr b k) := by
  let := (A.φ i).toAlgebra
  obtain ⟨Ψ, h⟩ := SimpleTraceFormula.BrauerLocalSplitting.iso hn hd (A.ψ i) (A.scal i)
  refine ⟨(e.baseChange ℂ).coord k ∘ₗ Ψ.symm.toLinearMap, fun b => ?_⟩
  rw [← h b]
  simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
theorem finite_rationalPoints_mem_isCompact (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {Q : Set (RR A)} (h : IsCompact Q) : {b : B | jR A b ∈ Q}.Finite := by
  let e := Module.finBasis E B
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_integralAdelicSpan_of_isCompact e (h.image continuous_snd)
  choose l hl using ex_l A hn hd e
  choose σ hσ using fun φ : E →+* ℂ => A.bij.2 (InfinitePlace.mk φ)
  choose c hc using fun i k => h.exists_bound_of_continuousOn (f := fun x => l i k (x.1 i))
    ((l i k).continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_fst)).continuousOn
  refine (fin_bd e M hM fun φ k => c (σ φ) k).subset fun b hb => ⟨hM' _ ⟨_, hb, rfl⟩, fun φ k => ?_⟩
  rw [← InfinitePlace.apply, ← hσ φ, InfinitePlace.apply, ← hl]
  exact hc _ _ _ hb
theorem disc (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (Q : Set (DivisionAlgebraAdelicUnits A)) (h : IsCompact Q) : (Q ∩ RationalUnitsLattice A).Finite := by
  have c : ∀ {Q : Set (DivisionAlgebraAdelicUnits A)}, IsCompact Q → {b : Bˣ | ∃ k : ℤ, 0 ≤ k ∧ two A ^ k * rationalUnits A b ∈ Q}.Finite := by
    intro Q h
    have := finite_rationalPoints_mem_isCompact A hn hd (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h.image (val_cont A))).image
      (f := fun p => (p.1 • p.2.1, p.2.2)) (by fun_prop))
    refine (this.preimage Units.val_injective.injOn).subset fun b ⟨k, a, a'⟩ =>
      ⟨((2 : ℝ) ^ (-k), _), ⟨⟨by positivity, zpow_le_one_of_nonpos₀ one_le_two (by omega)⟩, _, a', rfl⟩, ?_⟩
    beta_reduce
    rw [← val_two, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, val_rat]
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  have c1 : ∀ {Q : Set (DivisionAlgebraAdelicUnits A)}, IsCompact Q → ∃ M : ℤ, ∀ k : ℤ, two A ^ k ∈ Q → k ≤ M := by
    intro Q h
    obtain ⟨M, hM⟩ := h.exists_bound_of_continuousOn (f := fun x => (val A x).1 i ⟨0, hn⟩ ⟨0, hn⟩)
      (Continuous.continuousOn (by have := val_cont A; fun_prop))
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
    refine ⟨m, fun k hk => ?_⟩
    have := hM _ hk
    rw [← mul_one (two A ^ k), val_two, map_one] at this
    have : (2 : ℝ) ^ k ≤ M := by simpa [norm_zpow] using this
    exact ((zpow_lt_zpow_iff_right₀ one_lt_two).1 (this.trans_lt (by exact_mod_cast hm))).le
  have c2 : ∀ b : Bˣ, {k : ℤ | two A ^ k * rationalUnits A b ∈ Q}.Finite := fun b => by
    have q := h.image (continuous_mul_const (rationalUnits A b)⁻¹)
    obtain ⟨M, a⟩ := c1 q
    obtain ⟨M', a'⟩ := c1 q.inv
    refine (Set.finite_Icc (-M') M).subset fun k hk => ⟨?_, a k ⟨_, hk, by simp⟩⟩
    exact neg_le.1 (a' (-k) (Set.mem_inv.2 ⟨_, hk, by simp⟩))
  refine (((c h).union (c h.inv).inv).biUnion fun b _ =>
    (c2 b).image fun k => two A ^ k * rationalUnits A b).subset fun g ⟨a, a'⟩ => ?_
  obtain ⟨k, b, rfl⟩ := (mem_Gam A).1 a'
  refine Set.mem_biUnion (x := b) ?_ ⟨k, a, rfl⟩
  rcases le_total 0 k with p | p
  · exact .inl ⟨k, p, a⟩
  · refine .inr (Set.mem_inv.2 ⟨-k, by omega, Set.mem_inv.2 ?_⟩)
    rwa [((two_comm A _).zpow_left _).eq, mul_inv_rev, map_inv, zpow_neg, inv_inv, inv_inv]
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory Filter
open DefiniteUnitaryGroup (finiteIntegralAdeles algebraMap_mem_finiteIntegralAdeles_iff tr_dual)
open scoped DefiniteUnitaryGroup
open UnitaryTraceComparison.AdelicTopologyLemmas (minkowski_lattice_and_dual dualB)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] [Algebra.IsCentral E B] (A : Arch n (E := E) B)
  {ι : Type} [Fintype ι] (e : Module.Basis ι E B) (i₀ : ι)
def RationalLatticeOfIdele (g : FiniteAdelicUnits₂ E B) : Submodule ℤ B := AddSubgroup.toIntSubmodule
  { carrier := {x | (g⁻¹).val * 1 ⊗ₜ x ∈ IntegralAdelicSpan e}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by simpa [TensorProduct.tmul_add, mul_add] using add_mem hx hy
    neg_mem' := fun {x} hx => by simpa [TensorProduct.tmul_neg] using hx }
theorem mem_completionExtension_iff {g : FiniteAdelicUnits₂ E B} {x} : x ∈ RationalLatticeOfIdele e g ↔ (g⁻¹).val * 1 ⊗ₜ x ∈ IntegralAdelicSpan e := Iff.rfl

theorem dual_completionExtension_smul_mem_span : ∃ D : ℕ, 0 < D ∧ ∀ (g : FiniteAdelicUnits₂ E B) (y : B),
    (∀ x ∈ RationalLatticeOfIdele e g, ∃ k : ℤ, Algebra.trace ℚ E (e.repr (y * x) i₀) = k) → D • (1 ⊗ₜ y * g.val) ∈ IntegralAdelicSpan e := by
  obtain ⟨D₀, p₀, h₀⟩ := tr_dual E
  obtain ⟨f, hf⟩ := ex_dual e i₀
  obtain ⟨D₁, p₁, h₁⟩ := exists_nsmul_mem_integralAdelicSpan_of_isCompact e (Set.finite_range fun i => (1 : Ad E) ⊗ₜ[E] f i).isCompact
  refine ⟨D₀ * D₁, by positivity, fun g y h i => ?_⟩
  have s2 := dual_s2 (D₀ := D₀) e i₀ (1 ⊗ₜ y) (g⁻¹).val fun x hx => by
    have := (algebraMap_mem_finiteIntegralAdeles_iff _).2 (h₀ (e.repr (y * x) i₀) fun a ha => by
      have := h (a • x) (by
        rw [mem_completionExtension_iff, TensorProduct.tmul_smul, mul_smul_comm, ← algebraMap_smul (Ad E)]
        exact smul_mem_integralAdelicSpan e ((algebraMap_mem_finiteIntegralAdeles_iff a).2 ha) hx)
      simpa using this)
    simpa [Algebra.smul_def] using this
  have := s2 (g.val * D₁ • 1 ⊗ₜ f i) (by
    have := h₁ _ ⟨i, rfl⟩
    simpa [-nsmul_eq_mul] using this)
  rwa [← mul_assoc, mul_smul_comm, map_nsmul, Finsupp.smul_apply, hf, ← mul_smul,
    ← Finsupp.smul_apply, ← map_nsmul] at this

theorem emb_bij : Function.Bijective fun p : A.I × Bool =>
    if p.2 then A.φ p.1 else ComplexEmbedding.conjugate (A.φ p.1) := by
  have nr : ∀ φ : E →+* ℂ, ComplexEmbedding.conjugate φ ≠ φ := fun φ h =>
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 h)
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have : i = j := A.bij.1 (by
      have := congrArg InfinitePlace.mk h
      cases a <;> cases b <;> simpa using this)
    subst this
    cases a <;> cases b
    exacts [rfl, absurd h (nr _), absurd h.symm (nr _), rfl]
  · intro φ
    obtain ⟨i, h⟩ := A.bij.2 (InfinitePlace.mk φ)
    rcases InfinitePlace.mk_eq_iff.1 h with h | h
    exacts [⟨(i, true), h⟩, ⟨(i, false), h⟩]
theorem tr_eq (a : E) : ((Algebra.trace ℚ E a : ℚ) : ℝ) = ∑ i, 2 * (A.φ i a).re := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [← (RingHom.equivRatAlgHom E ℂ).sum_comp, ← (emb_bij A).sum_comp, Fintype.sum_prod_type] at h
  have := congrArg Complex.re h
  simpa [two_mul] using this
theorem rk (hd : Module.finrank E B = n ^ 2) : Module.finrank ℝ (A.I → Matrix (Fin n) (Fin n) ℂ) =
    haveI : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
    Module.finrank ℚ B := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  rw [← Module.finrank_mul_finrank ℚ E B, hd, ← Embeddings.card E ℂ, ← Fintype.card_of_bijective (emb_bij A),
    Module.finrank_pi_fintype]
  simp [Module.finrank_matrix]; ring

theorem cocpt (hn : 0 < n) (hdim : Module.finrank E B = n ^ 2) : ∃ K : Set (DivisionAlgebraAdelicUnits A), IsCompact K ∧ ∀ g, ∃ γ ∈ RationalUnitsLattice A, γ * g ∈ K := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  have : Module.Finite ℚ B := Module.Finite.trans E B
  let e := Module.finBasis E B
  obtain ⟨i₀⟩ := e.index_nonempty
  let b := Module.finBasis ℚ B
  have : Nonempty (Fin (Module.finrank ℚ B)) := b.index_nonempty
  let β : LinearMap.BilinForm ℚ B := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
    (fun y => AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
      (fun x => Algebra.trace ℚ E (e.repr (y * x) i₀)) fun _ _ => by simp [mul_add]))
    fun _ _ => LinearMap.ext fun _ => by simp [add_mul])
  have β1 : ∀ y x, β y x = Algebra.trace ℚ E (e.repr (y * x) i₀) := fun _ _ => rfl
  have hβ : β.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun y hy => by
    by_contra h0
    have : Algebra.trace ℚ E (e.repr (y * (y⁻¹ * e i₀)) i₀) = 0 := hy _
    rw [mul_inv_cancel_left₀ h0, e.repr_self, Finsupp.single_eq_same,
      ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne'] at this
  obtain ⟨D, hD, hd⟩ := dual_completionExtension_smul_mem_span e i₀
  choose l hl using fun i => ex_l A hn hdim e i i₀
  let Λ : (A.I → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ] ℝ :=
    ∑ i, (2 : ℝ) • (Complex.reLm ∘ₗ (l i).restrictScalars ℝ ∘ₗ LinearMap.proj i)
  have hΛ : ∀ y x, Λ ((jR A y).1 * (jR A x).1) = β y x := fun y x => by
    rw [β1, tr_eq A, ← Prod.fst_mul, ← map_mul]
    simp only [Λ, LinearMap.sum_apply, ← hl]
    rfl
  obtain ⟨K, cK, hK⟩ := minkowski_lattice_and_dual (Module.finBasisOfFinrankEq ℝ _ (rk A hdim)) ((LinearMap.mul ℝ _).compr₂ Λ)
  have c1 : IsCompact (K ×ˢ ((fun x => algebraMap E _ (D : E)⁻¹ * x) '' IntegralAdelicSpan e) : Set (RR A)) :=
    cK.prod ((isCompact_integralAdelicSpan e).image (continuous_const_mul _))
  have c2 : IsCompact (K ×ˢ IntegralAdelicSpan e : Set (RR A)) := cK.prod (isCompact_integralAdelicSpan e)
  obtain ⟨Q, cQ, hQ⟩ := val_cpt A c1 ((finite_rationalPoints_mem_isCompact A hn hdim (c1.mul c2)).isCompact_biUnion
    fun t _ => c2.image (continuous_mul_const (jR A t⁻¹)))
  refine ⟨Q, cQ, fun g => ?_⟩
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_integralAdelicSpan_of_isCompact e ((isCompact_integralAdelicSpan e).image (continuous_const_mul g.2.val))
  obtain ⟨u', u, h1, h2, h3⟩ := dualB b β hβ (RationalLatticeOfIdele e g.2)
    (fg_of_nsmul_mem_integralAdelicSpan e M hM _ fun x hx => hM' _ ⟨_, hx, by simp⟩) fun y => by
      obtain ⟨N, a, a'⟩ := exists_nsmul_mem_integralAdelicSpan e ((g.2⁻¹).val * 1 ⊗ₜ y)
      exact ⟨N, a, by rwa [mem_completionExtension_iff, TensorProduct.tmul_smul, mul_smul_comm]⟩
  obtain ⟨m, z, z', z0, z0', k1, k2⟩ := hK (fun k => (jR A (u' k) * val A g).1)
    (fun k => (val A g⁻¹ * jR A (u k)).1) fun k l => by
      change Λ (jR A (u' k) * val A g * (val A g⁻¹ * jR A (u l))).1 = _
      rw [mul_assoc, ← mul_assoc (val A g), ← map_mul, mul_inv_cancel, map_one, one_mul, Prod.fst_mul, hΛ, h2]
      split_ifs <;> simp
  set y := ∑ k, z k • u' k with hy
  set x := ∑ k, z' k • u k with hx
  have y0 : y ≠ 0 := fun h => z0 (funext fun k => by
    have : β y (u k) = 0 := by simp [h]
    simpa [hy, h2, -zsmul_eq_mul, map_zsmul] using this)
  have x0 : x ≠ 0 := fun h => z0' (funext fun k => by
    have : β (u' k) x = 0 := by simp [h]
    simpa [hx, h2, -zsmul_eq_mul, map_zsmul] using this)
  have xL : x ∈ RationalLatticeOfIdele e g.2 := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h1 k)
  have yL := hd g.2 y fun w hw => by
    choose a ha using fun k => h3 k w hw
    exact ⟨∑ k, z k * a k, by simp [← β1, hy, ha, -zsmul_eq_mul, map_zsmul]; simp⟩
  have p1 : val A (two A ^ m * rationalUnits A (Units.mk0 y y0) * g) ∈
      (K ×ˢ ((fun x => algebraMap E _ (D : E)⁻¹ * x) '' IntegralAdelicSpan e) : Set (RR A)) := by
    rw [mul_assoc, val_two, map_mul, val_rat]
    refine ⟨?_, _, yL, ?_⟩
    · convert k1 using 2
      simp only [Units.val_mk0, hy, map_sum, map_zsmul, Finset.sum_mul, smul_mul_assoc, Prod.fst_sum, Prod.smul_fst]
    · beta_reduce
      rw [← Nat.cast_smul_eq_nsmul E, ← Algebra.smul_def, inv_smul_smul₀ (Nat.cast_ne_zero.2 hD.ne')]
      rfl
  have p2 : val A (two A ^ (-m) * (g⁻¹ * rationalUnits A (Units.mk0 x x0))) ∈ (K ×ˢ IntegralAdelicSpan e : Set (RR A)) := by
    rw [val_two, map_mul, val_rat]
    refine ⟨?_, xL⟩
    convert k2 using 2
    simp only [Units.val_mk0, hx, map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm, Prod.fst_sum, Prod.smul_fst]
  have q : two A ^ m * rationalUnits A (Units.mk0 y y0) * g * (two A ^ (-m) * (g⁻¹ * rationalUnits A (Units.mk0 x x0))) =
      rationalUnits A (Units.mk0 y y0 * Units.mk0 x x0) := by
    rw [mul_assoc (two A ^ m), ((two_comm A _).zpow_left m).eq, map_mul]; group
  refine ⟨_, (mem_Gam A).2 ⟨m, Units.mk0 y y0, rfl⟩, hQ _ p1
    (Set.mem_biUnion (x := (Units.mk0 y y0 * Units.mk0 x x0 : Bˣ).val) ⟨_, p1, _, p2, ?_⟩ ⟨_, p2, ?_⟩)⟩
  · beta_reduce
    rw [← map_mul, q, val_rat]
  · beta_reduce
    rw [← Units.val_inv_eq_inv_val, ← val_rat, ← map_mul, map_inv, ← q]
    congr 1; group
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter
open DefiniteUnitaryGroup (LocalAlgebraAt Ew ordOf localBasisLattice lat IsIntegralMatrix₆ int_open int_cpt lat_le lat_ge exists_dual dual_loc)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {w : Pl E} {n : ℕ} {κ : Type} [Fintype κ]
theorem ord_top (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) :
    IsOpen (ordOf B ψ) ∧ IsCompact (ordOf B ψ) := by
  let φ := (ψ.toLinearEquiv.trans (ofLinearEquiv (Ew E w)).symm).trans
    (LinearEquiv.curry (Ew E w) (Ew E w) (Fin n) (Fin n)).symm
  have : ordOf B ψ = {x | ∀ i, φ x i ∈ {a : Ew E w | Valued.v a ≤ 1}} :=
    Set.ext fun x => ⟨fun h i => h i.1 i.2, fun h i j => h (i, j)⟩
  rw [this]
  exact ⟨box_open φ (int_open w), box_cpt φ (int_cpt w)⟩
theorem lat_top (e : Module.Basis κ E B) (w : Pl E) :
    IsOpen (localBasisLattice e w : Set (LocalAlgebraAt B w)) ∧ IsCompact (localBasisLattice e w : Set (LocalAlgebraAt B w)) :=
  ⟨box_open (e.baseChange _).equivFun (int_open w), box_cpt (e.baseChange _).equivFun (int_cpt w)⟩
theorem lat_ae (e : Module.Basis κ E B) (b : B) : {w | (1 : Ew E w) ⊗ₜ[E] b ∉ localBasisLattice e w}.Finite :=
  ae_repr e (1 ⊗ₜ b)
theorem good_ae (hn : 0 < n) (e : Module.Basis κ E B) : ∃ T : Set (Pl E), T.Finite ∧ ∀ w ∉ T,
    ∀ _ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), ordOf B ψ = localBasisLattice e w := by
  obtain ⟨e', he'⟩ := exists_dual e
  refine ⟨_, (Set.finite_iUnion fun i => lat_ae e (e' i)).union
    (Set.finite_iUnion fun q : κ × κ => lat_ae e (e q.1 * e q.2)), fun w hw => ?_⟩
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
  intro ψ₀
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsPrincipalIdealRing (Valued.v : Valuation (Ew E w) _).valuationSubring :=
    inferInstanceAs (IsPrincipalIdealRing (w.adicCompletionIntegers E))
  obtain ⟨ψ, hψ⟩ := lat_le (v := Valued.v) (e.baseChange (Ew E w)) (fun i j => by
    simpa using hw.2 (i, j)) ψ₀
  exact ⟨ψ, Set.ext fun x => ⟨lat_ge _ ψ _ (dual_loc he') fun i => hψ _ (hw.1 i), hψ x⟩⟩
end SimpleTraceFormula.DivisionAlgebraAdeles
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter
open DefiniteUnitaryGroup (LocalAlgebraAt Ew ordOf localBasisLattice pr ev mkAd singleTerm₂ singleAdele_apply_of_ne continuous_singleAdele cont_eval)
open scoped DefiniteUnitaryGroup Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {n : ℕ} {κ : Type} [Fintype κ]
structure Good (S : Finset (Pl E)) (e : Module.Basis κ E B) where
  ψ : ∀ w, w ∉ S → (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
  T : Set (Pl E)
  fin : T.Finite
  good : ∀ w (h : w ∉ S), w ∉ T → ordOf B (ψ w h) = localBasisLattice e w
variable {S : Finset (Pl E)} {e : Module.Basis κ E B} (G : Good (n := n) S e)
theorem Good.int_of {w} (h : w ∉ S) (hT : w ∉ G.T) {x} (hx : x ∈ localBasisLattice e w) (i j : Fin n) :
    Valued.v (G.ψ w h x i j) ≤ 1 := by
  have hx' : x ∈ ordOf B (G.ψ w h) := by rw [G.good w h hT]; exact hx
  exact hx' i j
def Good.c (i j : Fin n) (k : κ) : Ad E :=
  mkAd (fun w => if h : w ∈ S then 0 else G.ψ w h (1 ⊗ₜ e k) i j) (G.fin.subset fun w hw => by
    by_contra hT
    refine hw ?_
    split_ifs with h
    · simp
    · exact G.int_of h hT (fun l => by simp [Finsupp.single_apply]; split_ifs <;> simp) i j)
def Good.d (k : κ) (i j : Fin n) : Ad E :=
  mkAd (fun w => if h : w ∈ S then 0 else (e.baseChange (Ew E w)).repr ((G.ψ w h).symm (single i j 1)) k)
    (G.fin.subset fun w hw => by
      by_contra hT
      refine hw ?_
      split_ifs with h
      · simp
      · have : (G.ψ w h).symm (single i j 1) ∈ ordOf B (G.ψ w h) := fun a b => by
          simp only [AlgEquiv.apply_symm_apply, single_apply]; split_ifs <;> simp
        rw [G.good w h hT] at this
        exact this k)
def Good.toMatrixAwayFromS (x : Ad E ⊗[E] B) : Matrix (Fin n) (Fin n) (Ad E) :=
  of fun i j => ∑ k, G.c i j k * (e.baseChange (Ad E)).repr x k
theorem singleAdele_self (w : Pl E) (a : Ew E w) : singleTerm₂ w a w = a := by simp [singleTerm₂]
theorem sgl_apply_of_ne {w u : Pl E} (h : u ≠ w) (a : Ew E w) : singleTerm₂ w a u = 0 := by
  simp [singleTerm₂, h]
theorem ev_ap (w : Pl E) (x : Ad E) : ev w x = x w := rfl
theorem mkAd_ap (x : ∀ w : Pl E, Ew E w) (h w) : mkAd x h w = x w := rfl
theorem Good.toMatrixAwayFromS_map_eval (x : Ad E ⊗[E] B) (w : Pl E) :
    (G.toMatrixAwayFromS x).map (ev w) = if h : w ∈ S then 0 else G.ψ w h (pr B w x) := by
  ext i j
  simp only [map_apply, toMatrixAwayFromS, of_apply, map_sum, map_mul, ev_ap, Good.c, mkAd_ap, ← repr_localProj]
  split_ifs with h
  · simp
  · conv_rhs => rw [← (e.baseChange (Ew E w)).sum_repr (pr B w x)]
    simp [map_sum, Matrix.sum_apply, mul_comm]
def Good.ofMatrixAndComponents (M : Matrix (Fin n) (Fin n) (Ad E)) (b : ∀ w : S, LocalAlgebraAt B w.1) : Ad E ⊗[E] B :=
  (e.baseChange (Ad E)).equivFun.symm fun k =>
    ∑ i, ∑ j, G.d k i j * M i j + ∑ w : S, singleTerm₂ w.1 ((e.baseChange (Ew E w.1)).repr (b w) k)
theorem Good.pr_psiM_eq_dite (M : Matrix (Fin n) (Fin n) (Ad E)) (b : ∀ w : S, LocalAlgebraAt B w.1) (w : Pl E) :
    pr B w (G.ofMatrixAndComponents M b) = if h : w ∈ S then b ⟨w, h⟩ else (G.ψ w h).symm (M.map (ev w)) := by
  refine (e.baseChange (Ew E w)).ext_elem fun k => ?_
  rw [repr_localProj, ofMatrixAndComponents, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [← ev_ap, map_add, map_sum, map_sum]
  simp only [map_sum, map_mul, ev_ap, Good.d, mkAd_ap]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨w, h⟩ (fun u _ hu => sgl_apply_of_ne (fun e => hu (Subtype.ext e.symm)) _) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun u _ => sgl_apply_of_ne (fun e => h (by rw [e]; exact u.2)) _), add_zero]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (M.map (ev w))]
    simp [map_sum, mul_comm, ev_ap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j ((M i j) w) = (M i j w) • single i j (1 : Ew E w) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
    rfl
theorem Good.continuous_toMatrixAwayFromS : Continuous G.toMatrixAwayFromS :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (cont_repr e k)
theorem Good.continuous_ofMatrixAndComponents :
    Continuous fun p : Matrix (Fin n) (Fin n) (Ad E) × (∀ w : S, LocalAlgebraAt B w.1) => G.ofMatrixAndComponents p.1 p.2 := by
  refine (linHomeo (e.baseChange (Ad E)).equivFun).symm.continuous.comp (continuous_pi fun k => ?_)
  refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (show Continuous fun p : Matrix (Fin n) (Fin n) (Ad E) × (∀ w : S, LocalAlgebraAt B w.1) => p.1 i j by fun_prop)).add
    (continuous_finsetSum _ fun w _ => (continuous_singleAdele w.1).comp ((cont_repr e k).comp
      ((continuous_apply w).comp continuous_snd)))
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter
open DefiniteUnitaryGroup (LocalAlgebraAt Ew ordOf localBasisLattice pr ev mkAd)
open scoped DefiniteUnitaryGroup Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {E : Type} [Field E] [NumberField E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {n : ℕ} {κ : Type} [Fintype κ]
  {S : Finset (Pl E)} {e : Module.Basis κ E B} (G : Good (n := n) S e)
def chi (S : Finset (Pl E)) : Ad E := mkAd (fun w => if w ∈ S then 1 else 0)
  (S.finite_toSet.subset fun w hw => by by_contra h; exact hw (by simp [show w ∉ S from h]))
theorem mat_ext {M N : Matrix (Fin n) (Fin n) (Ad E)} (h : ∀ w, M.map (ev w) = N.map (ev w)) : M = N := by
  exact Matrix.ext fun i j => FiniteAdeleRing.ext _ fun w => congrFun (congrFun (h w) i) j
theorem map_ev_mul (w : Pl E) (P Q : Matrix (Fin n) (Fin n) (Ad E)) :
    (P * Q).map (ev w) = P.map (ev w) * Q.map (ev w) := by
  exact Matrix.ext fun i j => by simp [Matrix.mul_apply, map_sum]
theorem map_ev_one (w : Pl E) : (1 : Matrix (Fin n) (Fin n) (Ad E)).map (ev w) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
def Good.M (x : Ad E ⊗[E] B) : Matrix (Fin n) (Fin n) (Ad E) := G.toMatrixAwayFromS x + diagonal fun _ => chi S
theorem Good.M_ev (x : Ad E ⊗[E] B) (w : Pl E) :
    (G.M x).map (ev w) = if h : w ∈ S then 1 else G.ψ w h (pr B w x) := by
  have : (diagonal fun _ : Fin n => chi S).map (ev w) = if w ∈ S then 1 else 0 := by
    rw [Matrix.diagonal_map (map_zero _)]
    split_ifs with h
    · rw [← Matrix.diagonal_one]; congr 1; funext i; simp [chi, ev_ap, mkAd_ap, h]
    · rw [← Matrix.diagonal_zero]; congr 1; funext i; simp [chi, ev_ap, mkAd_ap, h]
  rw [Good.M, Matrix.map_add _ (map_add _), G.toMatrixAwayFromS_map_eval, this]
  split_ifs <;> simp
theorem Good.M_mul (x y : Ad E ⊗[E] B) : G.M (x * y) = G.M x * G.M y :=
  mat_ext fun w => by
    rw [map_ev_mul, G.M_ev, G.M_ev, G.M_ev, map_mul]; split_ifs <;> simp
theorem Good.M_one : G.M 1 = 1 :=
  mat_ext fun w => by rw [G.M_ev, map_one, map_ev_one]; split_ifs <;> simp
theorem Good.cont_M : Continuous G.M := G.continuous_toMatrixAwayFromS.add continuous_const
theorem mem_glAwayFromS_iff_map_eval {g : GF E n} : g ∈ FiniteAdelicGLAwayFrom₂ n S ↔ ∀ v ∈ S, g.val.map (ev v) = 1 := by
  simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf, MonoidHom.mem_ker]
  refine forall_congr' fun v => forall_congr' fun _ => ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
def Good.e1 : FiniteAdelicUnits₂ E B →* FiniteAdelicGLAwayFrom₂ n S where
  toFun x := ⟨⟨G.M x.val, G.M (x⁻¹).val, by rw [← G.M_mul, x.mul_inv, G.M_one],
    by rw [← G.M_mul, x.inv_mul, G.M_one]⟩, mem_glAwayFromS_iff_map_eval.2 fun v hv => by
      have := G.M_ev x.val v; rw [dif_pos hv] at this; exact this⟩
  map_one' := Subtype.ext (Units.ext G.M_one)
  map_mul' x y := Subtype.ext (Units.ext (G.M_mul _ _))
theorem Good.cp_e1_of_not_mem (x : FiniteAdelicUnits₂ E B) {w : Pl E} (h : w ∉ S) :
    cp w (G.e1 x).1 = spl (G.ψ w h) (prB w x) := Units.ext (by
  have := G.M_ev x.val w; rw [dif_neg h] at this; exact this)
theorem Good.ofMatrixAndComponents_mul (g g' : Matrix (Fin n) (Fin n) (Ad E)) (b b' : ∀ w : S, LocalAlgebraAt B w.1) :
    G.ofMatrixAndComponents g b * G.ofMatrixAndComponents g' b' = G.ofMatrixAndComponents (g * g') (b * b') :=
  ext_localProj fun w => by
    rw [map_mul, G.pr_psiM_eq_dite, G.pr_psiM_eq_dite, G.pr_psiM_eq_dite, map_ev_mul]
    split_ifs with h
    · rfl
    · rw [map_mul]
theorem Good.ofMatrixAndComponents_one : G.ofMatrixAndComponents 1 1 = 1 :=
  ext_localProj fun w => by
    rw [G.pr_psiM_eq_dite, map_ev_one, map_one]
    split_ifs <;> simp
def toMat (p : FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, (LocalAlgebraAt B w.1)ˣ) : Matrix (Fin n) (Fin n) (Ad E) × (∀ w : S, LocalAlgebraAt B w.1) :=
  ((p.1 : GF E n).val, fun w => (p.2 w).val)
theorem cont_toMat : Continuous (toMat (n := n) (S := S) (B := B)) :=
  (show Continuous fun p : FiniteAdelicGLAwayFrom₂ n S × (∀ w : S, (LocalAlgebraAt B w.1)ˣ) => ((p.1 : GF E n).val : Matrix (Fin n) (Fin n) (Ad E)) from
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
  (show Continuous fun p : FiniteAdelicGLAwayFrom₂ n S × (∀ w : S, (LocalAlgebraAt B w.1)ˣ) => fun w : S => (p.2 w).val from
    continuous_pi fun w => Units.continuous_val.comp ((continuous_apply w).comp continuous_snd))
def Good.adelicOfComponents (p : FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, (LocalAlgebraAt B w.1)ˣ) : Ad E ⊗[E] B := G.ofMatrixAndComponents (toMat p).1 (toMat p).2
theorem Good.adelicOfComponents_mul (p q : FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, (LocalAlgebraAt B w.1)ˣ) : G.adelicOfComponents p * G.adelicOfComponents q = G.adelicOfComponents (p * q) := by
  rw [Good.adelicOfComponents, Good.adelicOfComponents, Good.adelicOfComponents, G.ofMatrixAndComponents_mul]; rfl
theorem Good.adelicOfComponents_one : G.adelicOfComponents 1 = 1 := G.ofMatrixAndComponents_one
def Good.inv (p : FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, (LocalAlgebraAt B w.1)ˣ) : FiniteAdelicUnits₂ E B :=
  ⟨G.adelicOfComponents p, G.adelicOfComponents p⁻¹, by rw [G.adelicOfComponents_mul, mul_inv_cancel, G.adelicOfComponents_one],
    by rw [G.adelicOfComponents_mul, inv_mul_cancel, G.adelicOfComponents_one]⟩
theorem Good.cont_adelicOfComponents : Continuous G.adelicOfComponents := G.continuous_ofMatrixAndComponents.comp cont_toMat
theorem Good.left (x : FiniteAdelicUnits₂ E B) : G.inv (G.e1 x, fun w => prB w.1 x) = x := Units.ext (ext_localProj fun w => by
  change pr B w (G.ofMatrixAndComponents (G.M x.val) fun u => pr B u.1 x.val) = _
  rw [G.pr_psiM_eq_dite]
  split_ifs with h
  · rfl
  · rw [G.M_ev, dif_neg h, AlgEquiv.symm_apply_apply])
theorem Good.right (p : FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, (LocalAlgebraAt B w.1)ˣ) : (G.e1 (G.inv p), fun w : S => prB w.1 (G.inv p)) = p := by
  refine Prod.ext (Subtype.ext (Units.ext (mat_ext fun w => ?_))) (funext fun w => Units.ext ?_)
  · change (G.M (G.adelicOfComponents p)).map (ev w) = _
    rw [Good.adelicOfComponents, G.M_ev, G.pr_psiM_eq_dite]
    split_ifs with h
    · exact ((mem_glAwayFromS_iff_map_eval.1 p.1.2) w h).symm
    · exact AlgEquiv.apply_symm_apply _ _
  · change pr B w.1 (G.adelicOfComponents p) = _
    rw [Good.adelicOfComponents, G.pr_psiM_eq_dite, dif_pos w.2]
    rfl
theorem Good.cont_e1 : Continuous G.e1 := by
  have h : Continuous fun x : FiniteAdelicUnits₂ E B => ((G.e1 x : FiniteAdelicGLAwayFrom₂ n S) : GF E n) :=
    Units.continuous_iff.2 ⟨show Continuous fun x : FiniteAdelicUnits₂ E B => G.M x.val from G.cont_M.comp Units.continuous_val,
      show Continuous fun x : FiniteAdelicUnits₂ E B => G.M (x⁻¹).val from G.cont_M.comp Units.continuous_coe_inv⟩
  exact h.subtype_mk _
theorem Good.cont_inv : Continuous G.inv :=
  Units.continuous_iff.2 ⟨G.cont_adelicOfComponents, G.cont_adelicOfComponents.comp continuous_inv⟩
def Good.ef : FiniteAdelicUnits₂ E B ≃ₜ* FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, (LocalAlgebraAt B w.1)ˣ where
  toFun x := (G.e1 x, fun w => prB w.1 x)
  invFun := G.inv
  left_inv := G.left
  right_inv := G.right
  map_mul' x y := Prod.ext (map_mul G.e1 x y) (funext fun w => map_mul (prB w.1) x y)
  continuous_toFun := G.cont_e1.prodMk (continuous_pi fun w => Units.continuous_iff.2
    ⟨(continuous_auxiliary w.1).comp Units.continuous_val, (continuous_auxiliary w.1).comp Units.continuous_coe_inv⟩)
  continuous_invFun := G.cont_inv
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter
open DefiniteUnitaryGroup (LocalAlgebraAt Ew ordOf localBasisLattice)
open AutomorphicRepresentationsGL (RP CP)
open scoped DefiniteUnitaryGroup Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraAdeles
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] (A : Arch n (E := E) B)
def wI (i : A.I) : CP E := ⟨InfinitePlace.mk (A.φ i), IsTotallyComplex.isComplex _⟩
theorem index_placeOfIndex (i : A.I) : A.ix (wI A i) = i :=
  A.bij.1 ((A.bij.2 (wI A i).1).choose_spec)
theorem placeOfIndex_index (w : CP E) : wI A (A.ix w) = w := Subtype.ext (A.bij.2 w.1).choose_spec
def cj : GL (Fin n) ℂ →* GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)
theorem glConj_glConj (g : GL (Fin n) ℂ) : cj (cj g) = g := Units.ext (by ext i j; simp [cj])
theorem continuous_glConj : Continuous (cj (n := n)) := Units.continuous_iff.2
  ⟨Units.continuous_val.matrix_map Complex.continuous_conj, Units.continuous_coe_inv.matrix_map Complex.continuous_conj⟩
def sw (i : A.I) (g : GL (Fin n) ℂ) : GL (Fin n) ℂ := if A.φ i = AutomorphicRepresentationsGL.coE (wI A i) then g else cj g
theorem archimedeanInclusion_eq (g : A.I → GL (Fin n) ℂ) : iI A g = (1, fun w => sw A (A.ix w) (g (A.ix w))) := by
  refine Prod.ext rfl (funext fun w => ?_)
  simp only [iI, sw, placeOfIndex_index]; rfl
theorem sw_involutive (i : A.I) (g : GL (Fin n) ℂ) : sw A i (sw A i g) = g := by
  unfold sw; split_ifs <;> simp [glConj_glConj]
theorem conjOrSelf_mul (i : A.I) (g h : GL (Fin n) ℂ) : sw A i (g * h) = sw A i g * sw A i h := by
  unfold sw; split_ifs <;> simp
theorem continuous_sw₄ (i : A.I) : Continuous (sw A i (n := n)) := by
  unfold sw; split_ifs; exacts [continuous_id, continuous_glConj]
def archimedeanGLEquiv : (A.I → GL (Fin n) ℂ) ≃ₜ* ArchimedeanGL₄ E n where
  toFun := iI A
  invFun a i := sw A i (a.2 (wI A i))
  left_inv g := funext fun i => by rw [archimedeanInclusion_eq]; simp only [index_placeOfIndex, sw_involutive]
  right_inv a := by
    rw [archimedeanInclusion_eq]
    refine Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2))
      (funext fun w => ?_)
    simp only [sw_involutive, placeOfIndex_index]
  map_mul' g h := by
    rw [archimedeanInclusion_eq, archimedeanInclusion_eq, archimedeanInclusion_eq]
    exact Prod.ext (mul_one 1).symm (funext fun w => conjOrSelf_mul A _ _ _)
  continuous_toFun := by
    refine Continuous.prodMk continuous_const (continuous_pi fun w => ?_)
    change Continuous fun g : A.I → GL (Fin n) ℂ => (iI A g).2 w
    simp only [archimedeanInclusion_eq]
    exact (continuous_sw₄ A _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun i => (continuous_sw₄ A i).comp ((continuous_apply _).comp continuous_snd)
theorem exists_good {κ : Type} [Fintype κ] (hn : 0 < n) (S : Finset (Pl E)) (e : Module.Basis κ E B)
    (hs : ∀ w ∉ S, Nonempty (DefiniteUnitaryGroup.Spl B n w)) : Nonempty (Good (n := n) S e) := by
  obtain ⟨T, hT, h⟩ := good_ae (n := n) hn e
  exact ⟨{ ψ := fun w hw => if hw' : w ∈ T then (hs w hw).some else (h w hw' (hs w hw).some).choose,
           T := T, fin := hT, good := fun w hw hw' => by
             simp only [dif_neg hw']; exact (h w hw' (hs w hw).some).choose_spec }⟩
variable {A} in
def mkFr {κ : Type} [Fintype κ] {S : Finset (Pl E)} {e : Module.Basis κ E B} (G : Good (n := n) S e) : Fr A S where
  ψ := fun w h => G.ψ w h
  e := { toFun := fun x => ((archimedeanGLEquiv A x.1, (G.ef x.2).1), (G.ef x.2).2)
         invFun := fun y => ((archimedeanGLEquiv A).symm y.1.1, G.ef.symm (y.1.2, y.2))
         left_inv := fun x => by simp
         right_inv := fun y => by simp
         map_mul' := fun x y => by simp
         continuous_toFun := by
           have h : Continuous fun x : DivisionAlgebraAdelicUnits A => G.ef x.2 := G.ef.continuous.comp continuous_snd
           exact (((archimedeanGLEquiv A).continuous.comp continuous_fst).prodMk (continuous_fst.comp h)).prodMk
             (continuous_snd.comp h)
         continuous_invFun := ((archimedeanGLEquiv A).symm.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
           (G.ef.symm.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) }
  inf := fun x => rfl
  fin := fun x w h => G.cp_e1_of_not_mem x.2 h
  ram := fun x w => rfl
theorem exists_fr (hn : 0 < n) (S : Finset (Pl E)) (hs : ∀ w ∉ S, Nonempty (DefiniteUnitaryGroup.Spl B n w)) : Nonempty (Fr A S) :=
  let ⟨G⟩ := exists_good hn S (Module.finBasis E B) hs
  ⟨mkFr G⟩
end SimpleTraceFormula.DivisionAlgebraAdeles
end
end
