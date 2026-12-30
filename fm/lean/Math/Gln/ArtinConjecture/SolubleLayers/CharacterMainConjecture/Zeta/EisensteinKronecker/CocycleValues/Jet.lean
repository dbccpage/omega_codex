import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Poles
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Gaga
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder BigOperators
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {G G' : (J → ℂ) → ℂ} {x z : J → ℂ}

def der (l : List (J → ℂ)) (G : (J → ℂ) → ℂ) : (J → ℂ) → ℂ := l.foldr (fun w F z => fderiv ℂ F z w) G

variable (l : List (J → ℂ))

theorem der_cons (w) : der (w :: l) G = fun z => fderiv ℂ (der l G) z w := rfl

theorem analyticAt_iteratedDer (h : AnalyticAt ℂ G x) : AnalyticAt ℂ (der l G) x := by
  induction l with
  | nil => exact h
  | cons w l ih => exact ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp ih.fderiv

theorem der_congr (h : G =ᶠ[𝓝 x] G') : der l G x = der l G' x := by
  induction l generalizing x with
  | nil => exact h.self_of_nhds
  | cons w l ih => exact congr($(EventuallyEq.fderiv_eq (𝕜 := ℂ) (h.eventually_nhds.mono fun _ => ih)) w)

theorem der_add (h : AnalyticAt ℂ G x) (h' : AnalyticAt ℂ G' x) : der l (G + G') x = der l G x + der l G' x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih =>
    have : der l (G + G') =ᶠ[𝓝 x] der l G + der l G' := by filter_upwards [h.eventually_analyticAt, h'.eventually_analyticAt] with _ using ih
    simp only [der_cons, this.fderiv_eq, fderiv_add (analyticAt_iteratedDer l h).differentiableAt (analyticAt_iteratedDer l h').differentiableAt]; rfl

theorem der_smul (c : ℂ) : der l (c • G) = c • der l G := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [der_cons, ih, fderiv_const_smul_field]; rfl

theorem der_zero : der l 0 = 0 := by simpa using der_smul l (G := 0) 0

theorem der_cob {I : Type} {c : List I → (J → ℂ) → ℂ} {s} (h : ∀ t ⊆ s, AnalyticAt ℂ (c t) x) :
    AnalyticAt ℂ (cob c s) x ∧ der l (cob c s) x = cob (fun t => der l (c t)) s x := by
  induction s generalizing c with
  | nil => exact ⟨analyticAt_const, congrFun (der_zero l) x⟩
  | cons i s ih =>
    obtain ⟨a, e⟩ := ih (c := fun t => c (i :: t)) fun t k => h _ (List.cons_subset_cons _ k)
    have b := (h s (by simp)).sub a
    exact ⟨b, by rw [cob_cons, cob_cons, Pi.sub_apply, ← e, eq_sub_iff_add_eq, ← der_add l b a, sub_add_cancel]⟩

theorem der_shift (a) : der l (fun z => G (z + a)) = fun z => der l G (z + a) := by
  induction l with
  | nil => rfl
  | cons w l ih => simp only [der_cons, ih, fderiv_comp_add_right]

variable (v : Module.Basis (Fin d) ℂ (J → ℂ)) (m : ℕ) {g : GL J ℂ}

def dirs : List (J → ℂ) := (List.replicate m (List.finRange d)).flatten.map v

theorem jet_eq : jet v m G = der (dirs v m) G 0 := by
  refine congrFun ?_ 0
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; simp only [dirs, der, List.replicate_succ, List.flatten_cons, List.map_append, List.foldr_append, List.ofFn_eq_map]

theorem prod_map_flatten_replicate_finRange (f : Fin d → ℂ) : ((List.replicate m (List.finRange d)).flatten.map f).prod = (∏ σ, f σ) ^ m := by
  simp [Fin.prod_univ_def]

variable {v m} in
theorem der_pull (h : IsDiag v g) (e : g.val.det ^ (m + 1) = 1) :
    der (dirs v m) (g.val.det • fun z => G (g.val *ᵥ z)) = fun z => der (dirs v m) G (g.val *ᵥ z) := by
  have k (l : List (Fin d)) : der (l.map v) (fun z => G (g.val *ᵥ z)) = (l.map (eig v g)).prod • fun z => der (l.map v) G (g.val *ᵥ z) := by
    induction l with
    | nil => simp [der]
    | cons σ l ih =>
      ext z
      have : fderiv ℂ (fun z => der (l.map v) G (g.val *ᵥ z)) z (v σ) = fderiv ℂ (der (l.map v) G) (g.val *ᵥ z) (g.val *ᵥ v σ) :=
        congr($((GeneralLinearGroup.toLin g).toLinearEquiv.toContinuousLinearEquiv.comp_right_fderiv (f := der (l.map v) G) (x := z)) (v σ))
      simp [der_cons, ih, fderiv_const_smul_field, this, h σ]; ring
  have q : LinearMap.toMatrix v v (toLin' g.val) = diagonal (eig v g) := by
    ext i j; by_cases k : i = j <;> simp [LinearMap.toMatrix_apply, h j, k]
  rw [der_smul, dirs, k, prod_map_flatten_replicate_finRange, ← det_diagonal, ← q, LinearMap.det_toMatrix, LinearMap.det_toLin', smul_smul, ← pow_succ', e, one_smul]

theorem exists_jet : ∃ ε : Fn J →+ ℂ, ∀ G, AnalyticAt ℂ G 0 → ε (G : Fn J) = der l G 0 := by
  let A : Submodule ℂ ((J → ℂ) → ℂ) := ⟨⟨⟨{G | AnalyticAt ℂ G 0}, AnalyticAt.add⟩, analyticAt_const⟩, fun _ _ h => analyticAt_const.mul h⟩
  let i : A →ₗ[ℂ] Fn J := ⟨⟨fun G => G.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let j : A →ₗ[ℂ] ℂ := ⟨⟨fun G => der l G.1 0, fun a b => der_add l a.2 b.2⟩, fun c _ => congrFun (der_smul l c) 0⟩
  obtain ⟨ε, e⟩ := i.range_dualMap_eq_dualAnnihilator_ker.ge ((Submodule.mem_dualAnnihilator j).2 fun G h =>
    (der_congr l (CechLocalCohomology.near_of_ae G.2 analyticAt_const ((Germ.coe_eq.1 h).filter_mono inf_le_right))).trans (congrFun (der_zero l) 0))
  exact ⟨ε, fun G h => LinearMap.congr_fun e ⟨G, h⟩⟩

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
