import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
noncomputable section
namespace ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral
open Matrix Filter Topology NumberField MeasureTheory
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {h h' : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ} {I : (SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) → ℂ} {Λ : AddSubgroup (SquareMatrix₂ N (FiniteAdeles₈ K))}

variable (K N) in
def lat : AddSubgroup (SquareMatrix₂ N (FiniteAdeles₈ K)) := (Z.K.Ad.integralFiniteAdeles₈ K).toAddSubgroup.matrix

theorem coe_lat : (lat K N : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) = integralMatricesOff ∅ := Set.ext fun _ =>
  ⟨fun h w _ i j => Valued.toNormedField.norm_le_one_iff.2 (h i j w), fun h i j w => Valued.toNormedField.norm_le_one_iff.1 (h w id i j)⟩

theorem lat_open : IsOpen (lat K N : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) := Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix
theorem lat_cpt : IsCompact (lat K N : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) := Z.K.Ad.isCompact_integral_finiteAdeles.matrix

variable (K N) in
def schwartzBruhatMatrix : Submodule ℂ (SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) where
  carrier := {h | IsSchwartzBruhat₂ h}
  zero_mem' := ⟨.const _, .zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ a := ⟨a.1.comp (c * ·), a.2.comp_left (g := (c * ·)) (mul_zero c)⟩

theorem isSchwartzBruhat_comp (s : IsSchwartzBruhat₂ h) (e : SquareMatrix₂ N (FiniteAdeles₈ K) ≃ₜ SquareMatrix₂ N (FiniteAdeles₈ K)) : IsSchwartzBruhat₂ (h ∘ e) := ⟨s.1.comp_continuous e.continuous, s.2.comp_homeomorph e⟩

theorem isSchwartzBruhat_indicator (o : IsOpen (Λ : Set (SquareMatrix₂ N (FiniteAdeles₈ K)))) (le : Λ ≤ lat K N) : IsSchwartzBruhat₂ ((Λ : Set (SquareMatrix₂ N (FiniteAdeles₈ K))).indicator (1 : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ)) :=
  ⟨(LocallyConstant.charFn ℂ ⟨Λ.isClosed_of_isOpen o, o⟩).2, .intro lat_cpt fun _ n => Set.indicator_of_notMem (fun m => n (le m)) _⟩

theorem unif {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → ℂ} (h : IsLocallyConstant f) {C} (c : IsCompact C) (a) :
    ∀ᶠ x in 𝓝 a, ∀ y ∈ C, f (x, y) = f (a, y) := c.eventually_forall_of_forall_eventually fun y _ => by
  filter_upwards [h.eventually_eq (a, y), (h.comp_continuous (f := fun z : X × Y => (a, z.2)) (by fun_prop)).eventually_eq (a, y)] with z p q using p.trans q.symm

theorem exists_period (s : IsSchwartzBruhat₂ h) : ∃ Λ ≤ lat K N, IsOpen (Λ : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) ∧ ∀ x, ∀ y ∈ Λ, h (x + y) = h x := by
  let P : AddSubgroup _ := ⟨⟨⟨{y | h.Periodic y}, Function.Periodic.add_period⟩, Function.periodic_with_period_zero h⟩, Function.Periodic.neg⟩
  refine ⟨lat K N ⊓ P, inf_le_left, lat_open.inter (P.isOpen_of_mem_nhds (g := 0) ?_), fun x y m => m.2 x⟩
  have u : ∀ᶠ y in 𝓝 0, ∀ x ∈ tsupport h, h (x + y) = h (x + 0) := unif (s.1.comp_continuous (continuous_snd.add continuous_fst)) s.2 0
  filter_upwards [u, (continuous_neg.tendsto' 0 0 neg_zero).eventually u] with y a b x
  by_cases p : x ∈ tsupport h
  · simpa using a x p
  by_cases q : x + y ∈ tsupport h
  · simpa using (b _ q).symm
  rw [image_eq_zero_of_notMem_tsupport p, image_eq_zero_of_notMem_tsupport q]

variable (I) in
structure IsInt : Prop where
  add : ∀ h h', IsSchwartzBruhat₂ h → IsSchwartzBruhat₂ h' → I (h + h') = I h + I h'
  smul : ∀ (c : ℂ) h, IsSchwartzBruhat₂ h → I (c • h) = c * I h
  inv : ∀ y h, IsSchwartzBruhat₂ h → (I fun x => h (x + y)) = I h

section
variable (H : IsInt I) (s : IsSchwartzBruhat₂ h) (o : IsOpen (Λ : Set (SquareMatrix₂ N (FiniteAdeles₈ K)))) (le : Λ ≤ lat K N) (inv : ∀ x, ∀ y ∈ Λ, h (x + y) = h x)
include H o le

include s inv in
theorem IsInt.riemann : I h = (∑ᶠ x : _ ⧸ Λ, h x.out) * I (Set.indicator Λ 1) := by
  have := QuotientAddGroup.discreteTopology o
  have out (x : SquareMatrix₂ N (FiniteAdeles₈ K)) : h (x : _ ⧸ Λ).out = h x := by
    obtain ⟨y, e⟩ := QuotientAddGroup.mk_out_eq_add Λ x
    rw [e, inv _ _ y.2]
  have fin : (Function.support fun x : _ ⧸ Λ => h x.out).Finite :=
    (IsCompact.image s.2 (QuotientAddGroup.continuous_mk (N := Λ))).finite_of_discrete.subset fun x n => ⟨x.out, subset_closure n, x.out_eq'⟩
  let L : schwartzBruhatMatrix K N →ₗ[ℂ] ℂ := ⟨⟨fun f => I f, fun a b => H.add _ _ a.2 b.2⟩, fun c a => H.smul c _ a.2⟩
  let b (q : _ ⧸ Λ) : schwartzBruhatMatrix K N := ⟨_, isSchwartzBruhat_comp (isSchwartzBruhat_indicator o le) (.addRight (-q.out))⟩
  have hb q x : (b q).1 x = if (x : _ ⧸ Λ) = q then 1 else 0 := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' q]
    simp only [QuotientAddGroup.eq_iff_sub_mem, sub_eq_add_neg]; rfl
  have e : (⟨h, s⟩ : schwartzBruhatMatrix K N) = ∑ q ∈ fin.toFinset, h q.out • b q := by ext x; simp [hb, out]
  refine (congrArg L e).trans ?_
  rw [map_sum, finsum_eq_sum _ fin, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => (L.map_smul _ _).trans (congrArg _ (H.inv (-q.out) _ (isSchwartzBruhat_indicator o le)))

theorem IsInt.index : I (Set.indicator (lat K N) 1) = Λ.relIndex (lat K N) * I (Set.indicator Λ 1) := by
  rw [H.riemann (isSchwartzBruhat_indicator lat_open le_rfl) o le fun x y m => by simp [Set.indicator_apply, add_mem_cancel_right (le m)]]
  let Q := (lat K N).map (QuotientAddGroup.mk' Λ)
  have e (q : _ ⧸ Λ) : Set.indicator (lat K N) (1 : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) q.out = Set.indicator Q (fun _ => 1) q := by
    rw [← AddSubgroup.comap_map_eq_self (f := QuotientAddGroup.mk' Λ) (H := lat K N) (by simpa using le)]
    exact congrArg (Set.indicator (Q : Set _) fun _ => (1 : ℂ)) q.out_eq'
  have r : Λ.relIndex (lat K N) = Nat.card Q := by rw [← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk']
  have c (α : Type) : ∑ᶠ _ : α, (1 : ℂ) = Nat.card α := by
    cases fintypeOrInfinite α
    · simp [finsum_eq_sum_of_fintype]
    · rw [finsum_of_infinite_support (by simpa [Function.support] using Set.infinite_univ)]; simp
  rw [finsum_congr e, ← finsum_mem_def, ← finsum_set_coe_eq_finsum_mem, c, r]; rfl
end

def J (h : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) : ℂ := ∫ x, h (of x) ∂Measure.pi fun _ : Fin N => RankinSelbergTheory.μf K (Fin N)

set_option synthInstance.maxHeartbeats 400000

theorem isInt_J : IsInt (J (K := K) (N := N)) := by
  have : SecondCountableTopology (Fin N → FiniteAdeles₈ K) := inferInstance
  have : BorelSpace (Fin N → FiniteAdeles₈ K) := Pi.borelSpace
  have : BorelSpace (Fin N → Fin N → FiniteAdeles₈ K) := Pi.borelSpace
  have := Measure.pi.isAddHaarMeasure fun _ : Fin N => RankinSelbergTheory.μf K (Fin N)
  have i {h : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ} (s : IsSchwartzBruhat₂ h) : Integrable (fun x => h (of x)) (Measure.pi fun _ : Fin N => RankinSelbergTheory.μf K (Fin N)) :=
    (show Continuous fun x : Fin N → Fin N → FiniteAdeles₈ K => h (of x) from s.1.continuous).integrable_of_hasCompactSupport (by exact s.2)
  exact ⟨fun _ _ a b => integral_add (i a) (i b), fun c _ _ => integral_const_mul c _, fun y h _ => integral_add_right_eq_self (fun x => h (of x)) (of.symm y)⟩

theorem int_vec (b : (Fin N → FiniteAdeles₈ K) → ℂ) (g : FiniteAdelicGeneralLinear₂ K N) : ∫ x, b (x ᵥ* g.val) ∂ RankinSelbergTheory.μf K _ = (L.Op.adet g : ℂ)⁻¹ * ∫ x, b x ∂ RankinSelbergTheory.μf K _ := by
  obtain ⟨a, ne⟩ : ∃ a : RankinSelbergTheory.ArchimedeanRowVector K (Fin N) → ℂ, ∫ x, a x ∂ RankinSelbergTheory.μI K _ ≠ 0 := by
    obtain ⟨f, c, p, n⟩ := exists_continuous_nonneg_pos (0 : RankinSelbergTheory.ArchimedeanRowVector K (Fin N))
    exact ⟨fun x => f x, by rw [integral_complex_ofReal]; exact Complex.ofReal_ne_zero.2 (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c p n).ne'⟩
  have t b : ∫ x, RankinSelbergTheory.pureTensor₃ a b x ∂ RankinSelbergTheory.μV K _ = (∫ x, a x ∂ RankinSelbergTheory.μI K _) * ∫ x, b x ∂ RankinSelbergTheory.μf K _ := by
    rw [← integral_prod_mul, ← RankinSelbergTheory.mp_split.integral_comp']; rfl
  have e x : RankinSelbergTheory.pureTensor₃ a b (RankinSelbergTheory.act x (1, g)) = RankinSelbergTheory.pureTensor₃ a (fun x => b (x ᵥ* g.val)) x := by
    refine congrArg₂ (a · * b ·) (funext fun j => ?_) (funext fun j => Prod.snd_sum)
    have : RankinSelbergTheory.inf (RankinSelbergTheory.act x (1, g)) j = RankinSelbergTheory.inf (RankinSelbergTheory.act x 1) j := Prod.fst_sum.trans (Eq.symm Prod.fst_sum)
    rwa [RankinSelbergTheory.act.eq_1 x 1, map_one, vecMul_one] at this
  have k := RankinSelbergTheory.int_act (RankinSelbergTheory.pureTensor₃ a b) (1, g)
  rw [funext e, t, t, mul_left_comm, show RankinSelbergTheory.ad (1, g) = L.Op.adet g by rw [RankinSelbergTheory.LocalIntegrandEulerProduct.ad_split]; exact (congrArg (· * _) (by exact (mul_eq_left₀ (RankinSelbergTheory.ad_pos (K := K) (ι := Fin N) 1).ne').1 ((RankinSelbergTheory.ad_mul 1 1).symm.trans (by rw [mul_one])))).trans (one_mul _)] at k
  exact mul_left_cancel₀ ne k

theorem J_mul (g : FiniteAdelicGeneralLinear₂ K N) : J (fun x => Set.indicator (lat K N) 1 (x * g.val)) = (L.Op.adet g : ℂ)⁻¹ ^ N := by
  let S := Set.univ.pi fun _ : Fin N => (Z.K.Ad.integralFiniteAdeles₈ K : Set (FiniteAdeles₈ K))
  have e (x : Fin N → Fin N → FiniteAdeles₈ K) : Set.indicator (lat K N) 1 (of x * g.val) = ∏ i, S.indicator (fun _ => (1 : ℂ)) (x i ᵥ* g.val) := by
    simp only [Set.indicator_apply, Fintype.prod_boole, S, Set.mem_univ_pi]; congr 1
  have o : (Z.K.Ad.integralFiniteAdeles₈ K : Set (FiniteAdeles₈ K)) = AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K := by
    exact Set.ext fun x => forall_congr' fun w => (Valued.toNormedField.norm_le_one_iff (x := AutomorphicRepresentationsGL.ev w x)).symm
  rw [J, funext e, integral_fintype_prod_eq_pow fun x => S.indicator (fun _ => (1 : ℂ)) (x ᵥ* g.val), int_vec,
    integral_indicator_const _ (.univ_pi fun _ => Z.K.Ad.isOpen_integral_finiteAdeles₂.measurableSet), Measure.real, RankinSelbergTheory.μf, Measure.pi_pi, o, RankinSelbergTheory.μF_one]
  simp

theorem J_lat : J (Set.indicator (lat K N : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) 1) = 1 := by simpa [L.Op.adet] using J_mul (1 : FiniteAdelicGeneralLinear₂ K N)

theorem J_spec (s : IsSchwartzBruhat₂ h) (Λ Λ₀ : AddSubgroup (SquareMatrix₂ N (FiniteAdeles₈ K))) (e : (Λ₀ : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) = integralMatricesOff ∅) (o : IsOpen (Λ : Set (SquareMatrix₂ N (FiniteAdeles₈ K)))) (le : Λ ≤ Λ₀)
    (inv : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) : Λ.relIndex Λ₀ * J h = ∑ᶠ x : _ ⧸ Λ, h x.out := by
  obtain rfl := SetLike.coe_injective (e.trans coe_lat.symm)
  rw [isInt_J.riemann s o le inv, mul_left_comm, ← isInt_J.index o le, J_lat, mul_one]

theorem mean_eq (s : IsSchwartzBruhat₂ h) : mean h = J h := by
  obtain ⟨Λ, le, o, inv⟩ := exists_period s
  have u {P : ℂ → Prop} (a : P (J h)) (b : ∀ c, P c → c = J h) : Classical.epsilon P = J h := b _ (Classical.epsilon_spec ⟨_, a⟩)
  exact u (J_spec s) fun c k => mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ((isInt_J.index o le).symm.trans J_lat))
    ((k _ _ coe_lat o le inv).trans (J_spec s _ _ coe_lat o le inv).symm)

theorem IsInt.eq (H : IsInt I) (s : IsSchwartzBruhat₂ h) : I h = I (Set.indicator (lat K N) 1) * J h := by
  obtain ⟨Λ, le, o, inv⟩ := exists_period s
  rw [H.riemann s o le inv, H.index o le, ← J_spec s _ _ coe_lat o le inv]; ring

theorem J_comp (s : IsSchwartzBruhat₂ h) (e : SquareMatrix₂ N (FiniteAdeles₈ K) ≃ₜ SquareMatrix₂ N (FiniteAdeles₈ K)) (add : ∀ x y, e (x + y) = e x + e y) :
    J (h ∘ e) = J (Set.indicator (lat K N : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) 1 ∘ e) * J h :=
  IsInt.eq (I := fun h => J (h ∘ e)) ⟨fun _ _ a b => isInt_J.add _ _ (isSchwartzBruhat_comp a e) (isSchwartzBruhat_comp b e), fun c _ a => isInt_J.smul c _ (isSchwartzBruhat_comp a e),
    fun y h a => by simpa [add, Function.comp_def] using isInt_J.inv (e.symm y) _ (isSchwartzBruhat_comp a e)⟩ s

theorem J_right (s : IsSchwartzBruhat₂ h) (g : FiniteAdelicGeneralLinear₂ K N) : IsSchwartzBruhat₂ (fun x => h (x * g.val)) ∧ J (fun x => h (x * g.val)) = (L.Op.adet g : ℂ)⁻¹ ^ N * J h := by
  let e : SquareMatrix₂ N (FiniteAdeles₈ K) ≃ₜ SquareMatrix₂ N (FiniteAdeles₈ K) := ⟨g.mulRight, continuous_mul_const _, continuous_mul_const _⟩
  rw [← J_mul]; exact ⟨isSchwartzBruhat_comp s e, J_comp s e fun _ _ => add_mul ..⟩

theorem J_tr (s : IsSchwartzBruhat₂ h) : IsSchwartzBruhat₂ (fun x => h xᵀ) ∧ J (fun x => h xᵀ) = J h := by
  let e : SquareMatrix₂ N (FiniteAdeles₈ K) ≃ₜ SquareMatrix₂ N (FiniteAdeles₈ K) := ⟨⟨transpose, transpose, fun _ => rfl, fun _ => rfl⟩, continuous_id.matrix_transpose, continuous_id.matrix_transpose⟩
  refine ⟨isSchwartzBruhat_comp s e, (J_comp s e fun _ _ => rfl).trans ?_⟩
  rw [show Set.indicator (lat K N : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) 1 ∘ e = Set.indicator (lat K N) (1 : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) from funext fun x => by
    simp [Set.indicator_apply, show e x ∈ lat K N ↔ x ∈ lat K N from forall_comm], J_lat, one_mul]

theorem adelicAbsDet_eq_finprod (g : FiniteAdelicGeneralLinear₂ K N) : L.Op.adet g = ∏ᶠ w, ‖Z.K.Ad.ev w g.val.det‖ := finprod_congr fun w => by rw [RingHom.map_det]; rfl

theorem J_two (s : IsSchwartzBruhat₂ h) (a b : FiniteAdelicGeneralLinear₂ K N) : J (fun x => h (a.val * x * b.val)) = (L.Op.adet (b * a) : ℂ)⁻¹ ^ N * J h := by
  obtain ⟨t, e⟩ := (isUnit_transpose _).2 a.isUnit
  have p := J_right (J_tr s).1 t
  have q := J_tr p.1
  have r := (J_right q.1 b).2
  rw [q.2, p.2, (J_tr s).2, adelicAbsDet_eq_finprod t, e, det_transpose, ← adelicAbsDet_eq_finprod, ← (J_right s a).2, ← (J_right (J_right s a).1 b).2] at r
  rw [← (J_right s _).2]
  simpa only [transpose_mul, transpose_transpose, mul_assoc, Units.val_mul] using r

end ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral
