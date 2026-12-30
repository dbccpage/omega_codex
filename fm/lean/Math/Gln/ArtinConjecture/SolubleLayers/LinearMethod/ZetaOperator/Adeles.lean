import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.AdelicRules
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Classical
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S T : Set (RamanujanSelberg.Pl K)} {v w : RamanujanSelberg.Pl K} {A : Type} [Ring A] [Algebra (FiniteAdeles₈ K) A]

def ev (w : RamanujanSelberg.Pl K) : FiniteAdeles₈ K →+* w.adicCompletion K := Z.K.Ad.ev w
theorem ev_apply (x : FiniteAdeles₈ K) : ev w x = x w := rfl
theorem continuous_ev (w : RamanujanSelberg.Pl K) : Continuous (ev w) := Z.K.Ad.continuous_ev w
theorem ev_ext {x y : FiniteAdeles₈ K} (h : ∀ w, ev w x = ev w y) : x = y := Z.K.Ad.ev_ext h
theorem mat_ext {x y : AdelicMatrix K N} (h : ∀ w, x.map (ev w) = y.map (ev w)) : x = y := Matrix.ext fun i j => ev_ext fun w => congrFun₂ (h w) i j
theorem val_cpt (a : FiniteAdelicGeneralLinear₂ K N) : (cpt w a).val = a.val.map (ev w) := rfl
theorem cpt_ext {a b : FiniteAdelicGeneralLinear₂ K N} (h : ∀ w, cpt w a = cpt w b) : a = b := Units.ext (mat_ext fun w => congrArg Units.val (h w))
theorem ev_det (a : FiniteAdelicGeneralLinear₂ K N) : ev w a.det.val = (cpt w a).val.det := (ev w).map_det _

@[simp] theorem ev_ind : ev w (ind S) = if w ∈ S then 1 else 0 := rfl
theorem ind_mul : ind S * ind T = ind (S ∩ T) := ev_ext fun w => by by_cases a : w ∈ S <;> simp [a]
theorem ind_compl : ind Sᶜ = 1 - ind S := ev_ext fun w => by by_cases a : w ∈ S <;> simp [a]
@[simp] theorem ind_empty : ind (∅ : Set (RamanujanSelberg.Pl K)) = 0 := ev_ext (by simp)
@[simp] theorem ind_univ : ind (.univ : Set (RamanujanSelberg.Pl K)) = 1 := ev_ext (by simp)
theorem ind_union (h : Disjoint S T) : ind (S ∪ T) = ind S + ind T := ev_ext fun w => by
  by_cases a : w ∈ S
  exacts [by simp [a, Set.disjoint_left.1 h a], by simp [a]]

theorem adelicProj_apply (x : A) : pr S x = ind S • (x - 1) + 1 := rfl
theorem adelicProj_adelicProj (x : A) : pr S (pr T x) = pr (S ∩ T) x := by simp only [adelicProj_apply, add_sub_cancel_right, smul_smul, ind_mul]
@[simp] theorem adelicProj_empty (x : A) : pr (∅ : Set (RamanujanSelberg.Pl K)) x = 1 := by simp [adelicProj_apply]
@[simp] theorem adelicProj_univ (x : A) : pr (.univ : Set (RamanujanSelberg.Pl K)) x = x := by simp [adelicProj_apply]
theorem adelicProj_add (x y : A) : pr S (x + y) = pr S x + ind S • y := by simp only [adelicProj_apply, smul_sub, smul_add]; abel
theorem pr_mul_pr_of_disjoint (h : Disjoint S T) (x y : A) : pr S x * pr T y = ind S • (x - 1) + ind T • (y - 1) + 1 := by
  rw [adelicProj_apply, adelicProj_apply, add_mul, mul_add, smul_mul_smul_comm, ind_mul, h.inter_eq, ind_empty, zero_smul, zero_add, mul_one, one_mul, add_assoc]
theorem pr_mul_comm_of_disjoint (h : Disjoint S T) (x y : A) : pr S x * pr T y = pr T y * pr S x := by rw [pr_mul_pr_of_disjoint h, pr_mul_pr_of_disjoint h.symm, add_comm (ind S • _)]
theorem pr_union_of_disjoint (h : Disjoint S T) (x : A) : pr (S ∪ T) x = pr S x * pr T x := by rw [pr_mul_pr_of_disjoint h, adelicProj_apply, ind_union h, add_smul]
theorem pr_mul_pr_compl (S : Set (RamanujanSelberg.Pl K)) (x : A) : pr S x * pr Sᶜ x = x := by rw [← pr_union_of_disjoint disjoint_compl_right, Set.union_compl_self, adelicProj_univ]

theorem part_part (x : Aˣ) : part S (part T x) = part (S ∩ T) x := Units.ext (adelicProj_adelicProj _)
@[simp] theorem part_empty (x : Aˣ) : part (∅ : Set (RamanujanSelberg.Pl K)) x = 1 := Units.ext (adelicProj_empty _)
@[simp] theorem part_univ (x : Aˣ) : part (.univ : Set (RamanujanSelberg.Pl K)) x = x := Units.ext (adelicProj_univ _)
theorem part_comm (h : Disjoint S T) (x y : Aˣ) : part S x * part T y = part T y * part S x := Units.ext (pr_mul_comm_of_disjoint h _ _)
theorem part_union (h : Disjoint S T) (x : Aˣ) : part (S ∪ T) x = part S x * part T x := Units.ext (pr_union_of_disjoint h _)
theorem part_mul_compl (S : Set (RamanujanSelberg.Pl K)) (x : Aˣ) : part S x * part Sᶜ x = x := Units.ext (pr_mul_pr_compl S _)

theorem continuous_adelicProj₂ [TopologicalSpace A] [IsTopologicalRing A] [ContinuousConstSMul (FiniteAdeles₈ K) A] (S : Set (RamanujanSelberg.Pl K)) : Continuous (pr (A := A) S) :=
  ((continuous_sub_right 1).const_smul (ind S)).add continuous_const
theorem continuous_part [TopologicalSpace A] [IsTopologicalRing A] [ContinuousConstSMul (FiniteAdeles₈ K) A] (S : Set (RamanujanSelberg.Pl K)) : Continuous (part (A := A) S) :=
  (continuous_adelicProj₂ S).units_map _

@[simp] theorem ev_adelicProj (x : FiniteAdeles₈ K) : ev w (pr S x) = if w ∈ S then ev w x else 1 := by
  change ev w (ind S * (x - 1) + 1) = _
  split_ifs with h <;> simp [h]
@[simp] theorem map_pr (x : AdelicMatrix K N) : (pr S x).map (ev w) = if w ∈ S then x.map (ev w) else 1 := Matrix.ext fun i j => by
  change ev w (ind S * (x i j - (1 : AdelicMatrix K N) i j) + (1 : AdelicMatrix K N) i j) = _
  split_ifs with h <;> simp [h, Matrix.one_apply]
@[simp] theorem cpt_part (a : FiniteAdelicGeneralLinear₂ K N) : cpt w (part S a) = if w ∈ S then cpt w a else 1 := Units.ext ((map_pr _).trans (by split_ifs <;> rfl))
theorem det_proj (x : AdelicMatrix K N) : (pr S x).det = pr S x.det := ev_ext fun w => by by_cases h : w ∈ S <;> simp [RingHom.map_det, h]
theorem det_part (a : FiniteAdelicGeneralLinear₂ K N) : GeneralLinearGroup.det (part S a) = part S a.det := Units.ext (det_proj _)
theorem part_eq_iff {a b : FiniteAdelicGeneralLinear₂ K N} : part S a = part S b ↔ ∀ w ∈ S, cpt w a = cpt w b :=
  ⟨fun e w h => by simpa only [cpt_part, if_pos h] using congrArg (cpt w) e, fun h => cpt_ext fun w => by simp +contextual only [cpt_part, h]⟩

def sg (w : RamanujanSelberg.Pl K) : w.adicCompletion K →+ FiniteAdeles₈ K :=
  .mk' (RestrictedProduct.single (fun v : RamanujanSelberg.Pl K => v.adicCompletionIntegers K) w) fun _ _ => RestrictedProduct.single_add ..
@[simp] theorem ev_adeleSingle_self (x) : ev w (sg w x) = x := Pi.single_eq_same (M := fun v : RamanujanSelberg.Pl K => v.adicCompletion K) w x
theorem ev_adeleSingle_of_ne (h : v ≠ w) (x) : ev v (sg w x) = 0 := Pi.single_eq_of_ne (M := fun v : RamanujanSelberg.Pl K => v.adicCompletion K) h x
theorem continuous_rsingle {I : Type} [DecidableEq I] {G C : I → Type} [∀ i, SetLike (C i) (G i)] [∀ i, Zero (G i)] [∀ i, ZeroMemClass (C i) (G i)]
    [∀ i, TopologicalSpace (G i)] (B : ∀ i, C i) (w : I) : Continuous (RestrictedProduct.single B w) := by
  let f (x : G w) : RestrictedProduct G (fun i => B i) (𝓟 {v | v ≠ w}) :=
    ⟨Pi.single w x, eventually_principal.2 fun v (h : v ≠ w) => by simp [h]⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single w)
  exact ((RestrictedProduct.continuous_inclusion (le_principal_iff.2 (eventually_cofinite_ne w))).comp c).congr fun _ => rfl
theorem continuous_adeleSingle₃ (w : RamanujanSelberg.Pl K) : Continuous (sg w) := continuous_rsingle (fun v : RamanujanSelberg.Pl K => v.adicCompletionIntegers K) w

theorem localEmbedding_apply (g : GL (Fin N) (w.adicCompletion K)) (i j) : (finitePlaceInclusion₂ w g).val i j = (1 : AdelicMatrix K N) i j + sg w ((g.val - 1) i j) :=
  congrArg (· + sg w ((g.val - 1) i j)) (apply_ite Prod.snd (i = j) (1 : AdeleRing (𝓞 K) K) 0)
@[simp] theorem component_localEmbedding₃ (g : GL (Fin N) _) : cpt w (finitePlaceInclusion₂ w g) = g := Units.ext (Matrix.ext fun i j => by simp [val_cpt, localEmbedding_apply, Matrix.one_apply])
theorem cpt_jF_of_ne (h : v ≠ w) (g : GL (Fin N) _) : cpt v (finitePlaceInclusion₂ w g) = 1 :=
  Units.ext (Matrix.ext fun i j => by simp [val_cpt, localEmbedding_apply, Matrix.one_apply, ev_adeleSingle_of_ne h])
theorem localEmbedding_cpt_eq_part (a : FiniteAdelicGeneralLinear₂ K N) : finitePlaceInclusion₂ w (cpt w a) = part {w} a := cpt_ext fun v => by
  obtain rfl | h := eq_or_ne v w
  exacts [by simp, by simp [cpt_jF_of_ne h, h]]
theorem localEmbedding_mul₅ (g h : GL (Fin N) _) : finitePlaceInclusion₂ w (g * h) = finitePlaceInclusion₂ w g * finitePlaceInclusion₂ w h := by rw [finitePlaceInclusion₂, MonoidHom.map_mul]; exact MonoidHom.map_mul _ _ _
theorem continuous_localEmbedding₅ (w : RamanujanSelberg.Pl K) : Continuous (finitePlaceInclusion₂ (N := N) w) := Continuous.of_coeHom_comp (f := .mk' (finitePlaceInclusion₂ (N := N) w) localEmbedding_mul₅) <|
  continuous_matrix fun i j => (continuous_const.add ((continuous_adeleSingle₃ w).comp ((Units.continuous_val.sub continuous_const).matrix_elem i j))).congr
    fun g => (localEmbedding_apply g i j).symm

theorem val_idele (x) : (idele w x).val = 1 + sg w (x.val - 1) := (det_fin_one _).trans (localEmbedding_apply _ _ _)
@[simp] theorem ev_idele (x) : ev w (idele w x).val = x.val := by simp [val_idele]
theorem ev_idele_ne (h : v ≠ w) (x) : ev v (idele w x).val = 1 := by simp [val_idele, ev_adeleSingle_of_ne h]
theorem idele_mul (x y) : idele w (x * y) = idele w x * idele w y := Units.ext <| ev_ext fun v => by
  obtain rfl | h := eq_or_ne v w
  exacts [by simp, by simp [ev_idele_ne h]]
theorem continuous_idele (w : RamanujanSelberg.Pl K) : Continuous (idele w) := Continuous.of_coeHom_comp (f := .mk' (idele w) idele_mul) <|
  (continuous_const.add ((continuous_adeleSingle₃ w).comp (Units.continuous_val.sub continuous_const))).congr fun g => (val_idele g).symm

end ArtinSoluble.L.Op.AdelicRules
