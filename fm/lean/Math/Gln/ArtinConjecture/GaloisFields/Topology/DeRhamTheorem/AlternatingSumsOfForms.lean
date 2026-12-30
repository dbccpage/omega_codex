import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.GeneralForms
import Gln.ArtinConjecture.GaloisFields.Topology.ConeHomotopy.RadialHomotopy
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.DeRhamInjectivity

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

def sg (j : ℕ) : ℝ := (-1 : ℝ) ^ j

theorem succ_relation (j : ℕ) : sg (j + 1) = - sg j := by simp [sg, pow_succ]

theorem alternatingSign_mul_self (j : ℕ) : sg j * sg j = 1 := by simp [sg, ← mul_pow]

abbrev c0 (f : F) : E [⋀^Fin 0]→L[ℝ] F := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) f

theorem d_const (f : E [⋀^Fin n]→L[ℝ] F) (x : E) : extDeriv (fun _ : E => f) x = 0 := by
  ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem d_sub {o₁ o₂ : E → E [⋀^Fin n]→L[ℝ] F} {x : E} (h₁ : DifferentiableAt ℝ o₁ x)
    (h₂ : DifferentiableAt ℝ o₂ x) :
    extDeriv (fun y => o₁ y - o₂ y) x = extDeriv o₁ x - extDeriv o₂ x := by
  have h := extDeriv_fun_add h₁ (show DifferentiableAt ℝ (fun y => (-1 : ℝ) • o₂ y) x from h₂.const_smul (-1 : ℝ))
  have e := extDeriv_smul (x := x) (-1 : ℝ) o₂
  simp only [neg_one_smul, ← sub_eq_add_neg] at h e
  rw [h, show (fun y => -o₂ y) = -o₂ from rfl, e, sub_eq_add_neg]

theorem d_sum {ι : Type} (S : Finset ι) (c : ι → ℝ) (o : ι → E → E [⋀^Fin n]→L[ℝ] F) {x : E}
    (h : ∀ i ∈ S, DifferentiableAt ℝ (o i) x) :
    extDeriv (fun y => ∑ i ∈ S, c i • o i y) x = ∑ i ∈ S, c i • extDeriv (o i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [d_const]
  | @insert i T hi ih =>
    have hT : ∀ k ∈ T, DifferentiableAt ℝ (o k) x := fun k hk => h k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hi]
    have g1 : DifferentiableAt ℝ (fun y => c i • o i y) x := (h i (Finset.mem_insert_self i T)).const_smul (c i)
    have g2 : DifferentiableAt ℝ (fun y => ∑ k ∈ T, c k • o k y) x :=
      DifferentiableAt.fun_sum fun k hk => (hT k hk).const_smul (c k)
    rw [extDeriv_fun_add g1 g2, ih hT]
    congr 1
    exact extDeriv_smul (c i) (o i)

theorem d_post [FiniteDimensional ℝ E] (L : F →L[ℝ] F) {o : E → E [⋀^Fin n]→L[ℝ] F} {x : E}
    (h : DifferentiableAt ℝ o x) (v : Fin (n + 1) → E) :
    extDeriv (fun y => L.compContinuousAlternatingMap (o y)) x v = L (extDeriv o x v) := by
  let T : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F (Fin n) L
  have e : (fun y => L.compContinuousAlternatingMap (o y)) = fun y => T (o y) := rfl
  have hf : fderiv ℝ (fun y => T (o y)) x = T.comp (fderiv ℝ o x) := (T.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  rw [e, extDeriv, hf, extDeriv]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, T]

theorem d_smooth [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s) {o : E → E [⋀^Fin n]→L[ℝ] F}
    (h : ContDiffOn ℝ ∞ o s) : ContDiffOn ℝ ∞ (fun x => extDeriv o x) s := by
  simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F (n := n)).contDiff.comp_contDiffOn
    (h.fderiv_of_isOpen hs (m := ∞) (by simp))

theorem smul_sum_smooth [FiniteDimensional ℝ E] {ι : Type} (T : Finset ι) (f : ι → E → ℝ)
    (o : ι → E → E [⋀^Fin n]→L[ℝ] F) {x : E} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (ho : ∀ i, ContDiffAt ℝ ∞ (o i) x) : ContDiffAt ℝ ∞ (fun y => ∑ i ∈ T, f i y • o i y) x :=
  ContDiffAt.sum fun i _ => (hf i).smul (ho i)

theorem d_eqv [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s) (A : E →L[ℝ] E) (L : F →L[ℝ] F) (hA : ∀ x ∈ s, A x ∈ s)
    {o o' : E → E [⋀^Fin n]→L[ℝ] F} (ho : ContDiffOn ℝ ∞ o s) (ho' : ContDiffOn ℝ ∞ o' s)
    (he : ∀ x ∈ s, ∀ v, o' (A x) (fun i => A (v i)) = L (o x v)) {x : E} (hx : x ∈ s) (v : Fin (n + 1) → E) :
    extDeriv o' (A x) (fun i => A (v i)) = L (extDeriv o x v) := by
  have h1 := (ho'.differentiableOn (by simp)).differentiableAt (hs.mem_nhds (hA x hx))
  have hp := extDeriv_pullback (f := fun y => A y) (x := x) h1 (A.contDiff (n := 2)).contDiffAt (by simp)
  simp only [A.fderiv] at hp
  have e : (fun y => (o' (A y)).compContinuousLinearMap A) =ᶠ[𝓝 x]
      fun y => L.compContinuousAlternatingMap (o y) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    ext1 w
    exact he y hy w
  rw [e.extDeriv_eq] at hp
  rw [← d_post L ((ho.differentiableOn (by simp)).differentiableAt (hs.mem_nhds hx)) v, hp]
  rfl

theorem simplexFormIntegral_degree_zero (om : E → E [⋀^Fin 0]→L[ℝ] F) [CompleteSpace F] (y : Fin 1 → E) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gI om y = om (y 0) Fin.elim0 := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  have h0 : ∀ τ : Fin 0 → ℝ, (om (ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y τ) fun i => y i.succ - y 0) = om (y 0) Fin.elim0 := fun τ => by
    rw [show ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y τ = y 0 by simp [ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint]]
    exact congrArg _ (funext fun i => i.elim0)
  simp only [h0]
  rw [setIntegral_const]
  have hu : ArtinGalois.Z.Setup.simp 0 = Set.univ := by ext τ; simp [ArtinGalois.Z.Setup.simp]
  simp [hu, Measure.real, MeasureTheory.volume_pi]

theorem const_of_closed [FiniteDimensional ℝ E] [CompleteSpace F] {s : Set E} (hs : IsOpen s) (hc : Convex ℝ s)
    {om : E → E [⋀^Fin 0]→L[ℝ] F} (ho : ContDiffOn ℝ ∞ om s) (hd : ∀ x ∈ s, extDeriv om x = 0) {x p : E}
    (hx : x ∈ s) (hp : p ∈ s) : om x Fin.elim0 = om p Fin.elim0 := by
  have hy : convexHull ℝ (Set.range ![x, p]) ⊆ s :=
    convexHull_min (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hc
  have h := ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds E F s 0 om hs (ho.of_le (by simp)) ![x, p] hy
  have hz : ArtinGalois.StokesWedgeAlexanderWhitney.gI (extDeriv om) ![x, p] = 0 := by
    unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
    rw [hd _ (hy (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ))]; rfl
  rw [hz] at h
  simp [Fin.sum_univ_two, simplexFormIntegral_degree_zero] at h
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

theorem integrableOn_form_simplex [FiniteDimensional ℝ E] {s : Set E} {om : E → E [⋀^Fin n]→L[ℝ] F} (ho : ContinuousOn om s)
    {y : Fin (n + 1) → E} (hy : convexHull ℝ (Set.range y) ⊆ s) :
    IntegrableOn (fun t => om (ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y t) (fun i => y i.succ - y 0)) (ArtinGalois.Z.Setup.simp n) :=
  ((continuous_eval_const _).comp_continuousOn (ho.comp (ArtinGaloisProofs.StokesNonClosed.continuous_simplexPoint y).continuousOn
    fun _ ht => hy (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull ht))).integrableOn_compact (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)

theorem simplexFormIntegral_sum_smul [FiniteDimensional ℝ E] {s : Set E} {ι : Type} (S : Finset ι) (c : ι → ℝ)
    (om : ι → E → E [⋀^Fin n]→L[ℝ] F) (ho : ∀ i ∈ S, ContinuousOn (om i) s) {y : Fin (n + 1) → E}
    (hy : convexHull ℝ (Set.range y) ⊆ s) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gI (fun x => ∑ i ∈ S, c i • om i x) y = ∑ i ∈ S, c i • ArtinGalois.StokesWedgeAlexanderWhitney.gI (om i) y := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, ← integral_smul]
  exact integral_finsetSum S fun i hi => (integrableOn_form_simplex (ho i hi) hy).smul (c i)

theorem simplexFormIntegral_congr {y : Fin (n + 1) → E} {om om' : E → E [⋀^Fin n]→L[ℝ] F}
    (h : ∀ t ∈ ArtinGalois.Z.Setup.simp n, om (ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y t) = om' (ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y t)) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gI om y = ArtinGalois.StokesWedgeAlexanderWhitney.gI om' y := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  exact setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => by simp only [h t ht]

theorem simplexFormIntegral_equivariant [FiniteDimensional ℝ E] [CompleteSpace F] {s : Set E} (A : E →L[ℝ] E) (L : F →L[ℝ] F)
    {o o' : E → E [⋀^Fin n]→L[ℝ] F} (ho : ContinuousOn o s)
    (he : ∀ x ∈ s, ∀ v, o' (A x) (fun i => A (v i)) = L (o x v)) {y : Fin (n + 1) → E}
    (hy : convexHull ℝ (Set.range y) ⊆ s) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gI o' (fun i => A (y i)) = L (ArtinGalois.StokesWedgeAlexanderWhitney.gI o y) := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  rw [← L.integral_comp_comm (integrableOn_form_simplex ho hy)]
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
  have e : ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint (fun i => A (y i)) t = A (ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y t) := by simp [ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint, map_add, map_sum]
  have e2 : (fun i : Fin n => A (y i.succ) - A (y 0)) = fun i => A (y i.succ - y 0) := by simp
  simp only [e, e2]
  exact he _ (hy (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull ht)) _

theorem rad_eqv [CompleteSpace F] {s : Set E} (hs : Convex ℝ s) (A : E →L[ℝ] E) (L : F →L[ℝ] F)
    {o o' : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (ho : ContinuousOn o s)
    (he : ∀ y ∈ s, ∀ w, o' (A y) (fun i => A (w i)) = L (o y w)) {c x : E} (hc : c ∈ s) (hx : x ∈ s) (v : Fin n → E) :
    (∫ r in (0 : ℝ)..1, r ^ n • o' (A c + r • (A x - A c)) (Fin.cons (A x - A c) fun j => A (v j))) =
      L (∫ r in (0 : ℝ)..1, r ^ n • o (c + r • (x - c)) (Fin.cons (x - c) v)) := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, c + r • (x - c) ∈ s := fun r hr => hs.add_smul_sub_mem hc hx hr
  have hi : IntervalIntegrable (fun r : ℝ => r ^ n • o (c + r • (x - c)) (Fin.cons (x - c) v)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have h1 : ContinuousOn (fun r : ℝ => o (c + r • (x - c))) (Set.Icc 0 1) :=
      ho.comp (ContinuousOn.add continuousOn_const (continuousOn_id.smul continuousOn_const)) hseg
    have h2 : Continuous (fun f : E [⋀^Fin (n + 1)]→L[ℝ] F => f (Fin.cons (x - c) v)) := continuous_eval_const _
    exact (continuousOn_pow n).smul (h2.comp_continuousOn h1)
  refine Eq.trans (intervalIntegral.integral_congr fun r hr => ?_) (L.intervalIntegral_comp_comm hi)
  rw [Set.uIcc_of_le zero_le_one] at hr
  have e1 : A c + r • (A x - A c) = A (c + r • (x - c)) := by simp
  have e2 : (Fin.cons (A x - A c) fun j => A (v j)) = fun j => A ((Fin.cons (x - c) v : Fin (n + 1) → E) j) := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  simp only [e1, e2, he _ (hseg r hr), map_smul]

theorem alt_shift (f : E [⋀^Fin n]→L[ℝ] F) (z : E) (hf : ∀ v i, v i = z → f v = 0) (u : Fin n → E) (c : Fin n → ℝ) :
    f (fun i => u i + c i • z) = f u := by
  have key : ∀ S : Finset (Fin n), f (fun i => if i ∈ S then u i + c i • z else u i) = f u := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      let g : Fin n → E := fun i => if i ∈ T then u i + c i • z else u i
      have e : (fun i => if i ∈ insert j T then u i + c i • z else u i) = Function.update g j (u j + c j • z) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, g]
      rw [e, ContinuousAlternatingMap.map_update_add, ContinuousAlternatingMap.map_update_smul,
        hf (Function.update g j z) j (by simp), smul_zero, add_zero,
        show u j = g j by simp [g, hj], Function.update_eq_self]
      exact ih
  simpa using key Finset.univ

end ArtinGaloisProofs.DeRhamInjectivity
