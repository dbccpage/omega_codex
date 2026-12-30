import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.Functoriality.SmallRank.RealGroups.PrincipalSeries.FiniteVectors

noncomputable section
open MeasureTheory Matrix

namespace ArtinSoluble.X.Fr.InfP
open AutomorphicRepresentationsGL (matrixExpGL SmoothG)
open AutomorphicRepresentationsGL.Loc
open RamanujanSelberg.CapelliOperatorCalculus (RightLieDerivative rightLieDerivative_add Rt_real_smul Rt_map_zero)

variable {n : ℕ} {T : Type} [MeasurableSpace T] (μ : Measure T)

def basisMatrix₂ (a : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) ℂ := single a.1 a.2.1 (if a.2.2 then .I else 1)
def word (l : List (Fin n × Fin n × Bool)) := (l.map fun a => RightLieDerivative (basisMatrix₂ a)).prod

def dom : Submodule ℂ (T → SmS ℂ (Fin n)) where
  carrier := {F | (∀ g, AEStronglyMeasurable (fun t => (F t).1 g) μ) ∧ ∀ C, IsCompact C → ∃ u, Integrable u μ ∧ ∀ t, ∀ g ∈ C, ‖(F t).1 g‖ ≤ u t}
  zero_mem' := ⟨fun _ => aestronglyMeasurable_const (b := 0), fun _ _ => ⟨0, by simp⟩⟩
  add_mem' a b := ⟨fun g => (a.1 g).add (b.1 g), fun C c =>
    let ⟨u, i, h⟩ := a.2 C c; let ⟨v, j, k⟩ := b.2 C c; ⟨_, i.add j, fun t g m => norm_add_le_of_le (h t g m) (k t g m)⟩⟩
  smul_mem' z _ a := ⟨fun g => (a.1 g).const_mul z, fun C c => let ⟨u, i, h⟩ := a.2 C c; ⟨_, i.const_mul ‖z‖, fun t g m => norm_mul_le_of_le le_rfl (h t g m)⟩⟩

def nice : Submodule ℂ (T → SmS ℂ (Fin n)) := ⨅ l, (dom μ).comap (LinearMap.compLeft (word l) T)

variable {μ}

theorem mem_nice {F : T → SmS ℂ (Fin n)} : F ∈ nice μ ↔ ∀ l, (fun t => word l (F t)) ∈ dom μ := Submodule.mem_iInf _

variable (F G : nice (n := n) μ)

def dN (X : Matrix (Fin n) (Fin n) ℂ) : nice (n := n) μ := ⟨fun t => RightLieDerivative X (F.1 t), by
  have : ∀ a, (fun t => RightLieDerivative (basisMatrix₂ a) (F.1 t)) ∈ nice μ := fun a => mem_nice.2 fun l => by simpa [word] using mem_nice.1 F.2 (l ++ [a])
  induction X using Matrix.induction_on' with
  | h_zero => rw [Rt_map_zero]; exact zero_mem _
  | h_add _ _ a b => rw [rightLieDerivative_add]; exact add_mem a b
  | h_std_basis a b z =>
    rw [show single a b z = z.re • basisMatrix₂ (a, b, false) + z.im • basisMatrix₂ (a, b, true) by simp [basisMatrix₂, ← single_add], rightLieDerivative_add, Rt_real_smul, Rt_real_smul]
    exact (nice μ).add_mem ((nice μ).smul_mem z.re (this _)) ((nice μ).smul_mem z.im (this _))⟩

def av (g : GL (Fin n) ℂ) : ℂ := ∫ t, (F.1 t).1 g ∂μ

theorem mem_dom : F.1 ∈ dom μ := mem_nice.1 F.2 []

theorem integ (g) : Integrable (fun t => (F.1 t).1 g) μ :=
  let ⟨_, i, h⟩ := (mem_dom F).2 {g} isCompact_singleton; i.mono' ((mem_dom F).1 g) (.of_forall (h · g rfl))

theorem familyIntegral_add : av (F + G) = av F + av G := funext fun g => integral_add (integ F g) (integ G g)
theorem familyIntegral_smul (z : ℂ) : av (z • F) = z • av F := funext fun _ => integral_const_mul z _

theorem hasDerivAt_av (X g) : HasDerivAt (fun s => av F (g * matrixExpGL X s)) (av (dN F X) g) 0 := by
  obtain ⟨u, i, h⟩ := (mem_dom (dN F X)).2 _ ((isCompact_closedBall 0 1).image ((continuous_expG X).const_mul g))
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s t => (F.1 t).1 (g * matrixExpGL X s)) (F' := fun s t => ((dN F X).1 t).1 (g * matrixExpGL X s))
    (Metric.closedBall_mem_nhds 0 one_pos) (.of_forall fun _ => (integ F _).1) (integ F _) (integ _ _).1 (.of_forall fun t s m => h t _ ⟨s, m, rfl⟩) i
    (.of_forall fun t s _ => by
      have := hasDerivAt_lD_of_smoothG (F.1 t).2 X (g * matrixExpGL X s)
      rw [← sub_self s] at this
      have := this.comp_sub_const
      simp only [mul_assoc, ← expG_add, add_sub_cancel] at this; exact this)).2
  simp only [expG_zero, mul_one] at this; exact this

theorem smoothG_av : SmoothG (av F) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  refine TwistedTraceFormula.S.BlockUnipotentRadical.LF.smooth (u := av) (d := fun F Y => dN F (of Y)) ⟨fun F => continuous_iff_continuousAt.2 fun g => ?_, fun F _ => hasDerivAt_av F _,
    fun F X Y => congrFun (.trans (congrArg av ?_) (familyIntegral_add _ _)), fun F c X => congrFun (.trans (congrArg av ?_) (familyIntegral_smul _ _))⟩ F
  · obtain ⟨C, c, m⟩ := exists_compact_mem_nhds g
    obtain ⟨u, i, h⟩ := (mem_dom F).2 C c
    exact continuousAt_of_dominated (.of_forall (mem_dom F).1) (Filter.eventually_of_mem m fun x k => .of_forall (h · x k)) i
      (.of_forall fun t => (smoothG_continuous_comp (F.1 t).2 Units.continuous_val.matrix_elem).continuousAt)
  · exact Subtype.ext (funext fun t => LinearMap.congr_fun (rightLieDerivative_add (of X) (of Y)) _)
  · exact Subtype.ext (funext fun t => LinearMap.congr_fun (Rt_real_smul c (of X)) _)

def Eig (c : GL (Fin n) ℂ →* GL (Fin n) ℂ) (l : Multiset ℂ) (f : GL (Fin n) ℂ → ℂ) : Prop :=
  SmoothG f ∧ ∀ u g, RamanujanSelberg.capelli c u f g = (l.map (u + ·)).prod * f g

variable {c : GL (Fin n) ℂ →* GL (Fin n) ℂ} {l : Multiset ℂ} {f : GL (Fin n) ℂ → ℂ}

open RamanujanSelberg.CapelliAlongHomomorphism in
theorem capelliEigenfunction_familyIntegral (hc : c = .id _ ∨ c = RamanujanSelberg.cj n) (h : ∀ t, Eig c l (F.1 t).1) : Eig c l (av F) := by
  refine ⟨smoothG_av F, fun u g => ?_⟩
  have : ∀ X, ∃ Y, RamanujanSelberg.lie c X = lD Y := fun X => by
    obtain rfl | rfl := hc
    · exact ⟨X, rfl⟩
    refine ⟨Xᴴᵀ, funext₂ fun f g => congrArg (deriv · 0) (funext fun t : ℝ => congrArg (f <| g * ·) (Units.ext ?_))⟩
    change (NormedSpace.exp ((t : ℂ) • X))ᴴᵀ = NormedSpace.exp ((t : ℂ) • Xᴴᵀ)
    rw [← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]; simp
  choose Y hY using this
  have : ∀ σ (L : List (Fin n)), ∃ G : nice μ, L.foldr (op c σ u) (av F) = av G ∧ ∀ t, L.foldr (op c σ u) (F.1 t).1 = (G.1 t).1 := fun σ L => by
    induction L with
    | nil => exact ⟨F, rfl, fun _ => rfl⟩
    | cons b L ih =>
      obtain ⟨G, a, b⟩ := ih
      have d : ∀ X, lD X (av G) = av (dN G X) := fun X => funext fun g => lD_eq_of_hasDerivAt (hasDerivAt_av G X g)
      simp only [List.foldr_cons, a, b]
      simp only [op_eq, elementaryLieDerivative_eq_lie_single, hY, d, ← familyIntegral_smul, ← familyIntegral_add]; exact ⟨_, rfl, fun _ => rfl⟩
  choose G a b using this
  simp only [av, ← integral_const_mul, ← (h _).2, cap_eq, a, b]
  exact (integral_finset_sum _ fun σ _ => (integ _ g).const_mul _).symm

theorem Eig.left (h : Eig c l f) (a) : Eig c l fun g => f (a * g) :=
  ⟨smoothG_comp h.1 (θ := (a * ·)) fun i j => ⟨fun x => ∑ k, a.val i k * x k j, ContDiff.contDiffOn (by fun_prop), fun _ => rfl⟩,
    fun u g => by simp only [← h.2, RamanujanSelberg.CapelliAlongHomomorphism.cap_one c, mul_assoc]⟩

theorem Eig.compact [TopologicalSpace T] [BorelSpace T] [CompactSpace T] [IsFiniteMeasure μ] (h : Eig c l f) (hc : c = .id _ ∨ c = RamanujanSelberg.cj n)
    {o : T → GL (Fin n) ℂ} (co : Continuous fun t => (o t).val) : Eig c l fun g => ∫ t, f (o t * g) ∂μ := by
  refine capelliEigenfunction_familyIntegral ⟨fun t => ⟨_, (h.left (o t)).1⟩, mem_nice.2 fun L => ?_⟩ hc fun t => h.left _
  have e : ∀ a, (word L ⟨_, (h.left a).1⟩).1 = fun g => (word L ⟨f, h.1⟩).1 (a * g) := fun a => by
    induction L with
    | nil => rfl
    | cons b L ih => exact (congrArg (lD (basisMatrix₂ b)) ih).trans (funext fun g => lD_eq_of_hasDerivAt (by simp only [← mul_assoc]; exact hasDerivAt_lD_of_smoothG (word L _).2 _ _))
  have ct := smoothG_continuous_comp (word L ⟨f, h.1⟩).2 (γ := fun x : T × _ => o x.1 * x.2) (co.fst'.mul Units.continuous_val.snd').matrix_elem
  refine ⟨fun g => ?_, fun C k => ?_⟩ <;> simp only [e]
  · exact (ct.comp (.prodMk_left g)).aestronglyMeasurable
  obtain ⟨M, b⟩ := (isCompact_univ.prod k).exists_bound_of_continuousOn ct.continuousOn
  exact ⟨_, integrable_const M, fun t g m => b (t, g) ⟨trivial, m⟩⟩

open RamanujanSelberg.CapelliConjugation in
theorem eig_id_and_eig_conj (m : Fin n → ℤ) (s : SmoothG f) (h : ∀ b g : GL (Fin n) ℂ, b.val.BlockTriangular id →
      f (b * g) = (∏ j, (b.val j j / starRingEnd ℂ (b.val j j)) ^ m j * (‖b.val j j‖ : ℂ) ^ ((n : ℂ) - 1 - 2 * j.val)) * f g) :
    Eig (.id _) ((Finset.univ.val.map m).map Int.cast) f ∧ Eig (RamanujanSelberg.cj n) (((Finset.univ.val.map m).map Neg.neg).map Int.cast) f := by
  have e : Eqv (muC (2 * m ·) 0) f := fun b g t => (h b g t).trans (congrArg (· * _) (Finset.prod_congr rfl fun j _ => by
    generalize b.val j j = z
    have : (z / ‖z‖) ^ (2 : ℤ) = z / starRingEnd ℂ z := by rw [zpow_ofNat, div_pow, ← Complex.mul_conj', sq, ← div_div, mul_self_div_self]
    rw [muC, AutomorphicRepresentationsGL.chC, _root_.zpow_mul, this]; simp [AutomorphicRepresentationsGL.rhoB]; left; congr 1; ring))
  refine ⟨⟨s, fun u g => ?_⟩, s, fun u g => ?_⟩
  · rw [key RamanujanSelberg.capAlg RamanujanSelberg.capCalc ℂ n _ _ (complexShiftedChar_one _ _) (hlC _ _) f s e]; simp [List.prod_ofFn]
  · rw [capelli_conjGL, key RamanujanSelberg.capAlg RamanujanSelberg.capCalc ℂ n _ _ (complexShiftedChar_one _ _) (hlC _ _) _ (smooth_comp_conjGL s) (equivariant_comp_conjGL e)]; simp [List.prod_ofFn, conjGL_conjGL₄, neg_div]

theorem hilbert90 {s : Matrix (Fin n) (Fin n) ℂ} (h : s * s.map star = 1) : ∃ a : GL (Fin n) ℂ, a.val * s = a.val.map star := by
  have ne : ∀ t : ℝ, (t - .I : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  obtain ⟨_, ⟨t, rfl⟩, k⟩ := (Set.infinite_range_of_injective (f := fun t : ℝ => ((t + .I) / (t - .I) : ℂ)) fun a b e => by
    have := congrArg Complex.im ((div_eq_div_iff (ne a) (ne b)).1 e); simp at this; linarith).exists_notMem_finite (-s.map star).finite_spectrum
  obtain ⟨a, e⟩ := ((ne t).isUnit.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))).mul (spectrum.notMem_iff.1 k)
  rw [sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ (ne t)] at e
  refine ⟨a, ?_⟩
  rw [e, add_mul, mul_assoc, mul_eq_one_comm.1 h]
  simp only [Algebra.algebraMap_eq_smul_one]
  ext i j; by_cases i = j <;> simp [*] <;> ring

end ArtinSoluble.X.Fr.InfP
