import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.OneUnramifiedPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1 uni_jFin sup_jFin dif_iff)
open GeneralLinearForms.Proofs₂.EisensteinShintaniFormula (diagonal_const_one base_one)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (ev_add)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (uni_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

open GeneralLinearForms.GammaMultiplicativity (off WhittakerFactorsAtPlace₂ FactorsOverPlaces)

def offPlaceList (L : List (Pl k)) (h : G k n) : G k n := L.foldr (fun u g => off u g) h

theorem localComponent_off_eq_of_ne (hc : St_cmp) {u w : Pl k} (hw : w ≠ u) (h : G k n) : gv w (off u h) = gv w h := by
  rw [off, map_mul, map_inv, ((hc k n).jF u _).2.2 w hw, inv_one, mul_one]

theorem infiniteComponent_off₂ (hc : St_cmp) (u : Pl k) (h : G k n) : glInfiniteComponent (off u h) = glInfiniteComponent h := by
  rw [off, map_mul, map_inv, ((hc k n).jF u _).1, inv_one, mul_one]

theorem archComponent_oL (hc : St_cmp) (L : List (Pl k)) (h : G k n) : glInfiniteComponent (offPlaceList L h) = glInfiniteComponent h := by
  induction L with
  | nil => rfl
  | cons u L ih => exact (infiniteComponent_off₂ hc u _).trans ih

theorem localComponent_oL_of_not_mem (hc : St_cmp) (L : List (Pl k)) (h : G k n) {w : Pl k} (hw : w ∉ L) : gv w (offPlaceList L h) = gv w h := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.mem_cons, not_or] at hw
    exact (localComponent_off_eq_of_ne hc hw.1 _).trans (ih hw.2)

theorem localComponent_oL_eq_one_of_mem (hc : St_cmp) (L : List (Pl k)) (h : G k n) {w : Pl k} (hw : w ∈ L) : gv w (offPlaceList L h) = 1 := by
  induction L with
  | nil => simp at hw
  | cons u L ih =>
    by_cases e : w = u
    · subst e; exact localComponent_off_eq_one hc _ _
    · exact (localComponent_off_eq_of_ne hc e _).trans (ih ((List.mem_cons.1 hw).resolve_left e))

theorem oL_mul_jFin_of_mem (hc : St_cmp) (L : List (Pl k)) {u : Pl k} (hu : u ∈ L) (x) (h : G k n) : offPlaceList L (h * finitePlaceEmbedding u x) = offPlaceList L h := by
  refine (hc k n).ext _ _ ?_ fun w => ?_
  · rw [archComponent_oL hc, archComponent_oL hc, map_mul, ((hc k n).jF u x).1, mul_one]
  · by_cases hw : w ∈ L
    · rw [localComponent_oL_eq_one_of_mem hc L _ hw, localComponent_oL_eq_one_of_mem hc L _ hw]
    · have : w ≠ u := fun e => hw (e ▸ hu)
      rw [localComponent_oL_of_not_mem hc L _ hw, localComponent_oL_of_not_mem hc L _ hw, map_mul, ((hc k n).jF u x).2.2 w this, mul_one]

theorem oL_mul_jFin_of_not_mem (hc : St_cmp) (L : List (Pl k)) {v : Pl k} (hv : v ∉ L) (x) (h : G k n) : offPlaceList L (h * finitePlaceEmbedding v x) = offPlaceList L h * finitePlaceEmbedding v x := by
  refine (hc k n).ext _ _ ?_ fun w => ?_
  · rw [archComponent_oL hc, map_mul, map_mul, archComponent_oL hc]
  · by_cases hw : w ∈ L
    · have : w ≠ v := fun e => hv (e ▸ hw)
      rw [localComponent_oL_eq_one_of_mem hc L _ hw, map_mul, localComponent_oL_eq_one_of_mem hc L _ hw, ((hc k n).jF v x).2.2 w this, mul_one]
    · rw [localComponent_oL_of_not_mem hc L _ hw, map_mul, map_mul, localComponent_oL_of_not_mem hc L _ hw]

theorem oL_eq_self_of_localComponent_eq_one (hc : St_cmp) (L : List (Pl k)) (h : G k n) (h1 : ∀ u ∈ L, gv u h = 1) : offPlaceList L h = h := by
  refine (hc k n).ext _ _ (archComponent_oL hc L h) fun w => ?_
  by_cases hw : w ∈ L
  · rw [localComponent_oL_eq_one_of_mem hc L _ hw, h1 w hw]
  · exact localComponent_oL_of_not_mem hc L _ hw

theorem prodL (hc : St_cmp) (A : G k n → ℂ) (W : ∀ u : Pl k, GL (Fin n) (u.adicCompletion k) → ℂ) (L : List (Pl k)) (nd : L.Nodup)
    (H : ∀ u ∈ L, ∀ h, A h = W u (gv u h) * A (off u h)) (h : G k n) : A h = (L.map fun u => W u (gv u h)).prod * A (offPlaceList L h) := by
  induction L with
  | nil => simp [offPlaceList]
  | cons u L ih =>
    rw [List.nodup_cons] at nd
    rw [ih nd.2 fun w hw => H w (List.mem_cons_of_mem _ hw), H u List.mem_cons_self (offPlaceList L h), localComponent_oL_of_not_mem hc L h nd.1, List.map_cons, List.prod_cons]
    show _ = _ * A (off u (offPlaceList L h))
    ring

theorem main : AdelicAnalysis.St_cmp → EisensteinSums.FourierCoefficientKeepsSatake → SymmetricFunctions.PieriFunctionUniqueness → AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.WhittakerFactorisationAtPlace → GeneralLinearForms.GammaMultiplicativity.WhittakerFactorisationExtends := by
  intro hc h5 _ hb hp hd hm hi hC hf k _ _ _ n c v S T Φ w κ hv dj hU cΦ iΦ sat fk
  have vT : v ∉ T := Finset.disjoint_left.1 dj hv
  have ex : ∀ u : Pl k, ∃ W, u ∈ T → GeneralLinearForms.GammaMultiplicativity.IsLocalWhittakerType u c W ∧ GeneralLinearForms.GammaMultiplicativity.Sph u W ∧ W 1 = 1 ∧ ∀ h, co c 0 Φ h = W (gv u h) * co c 0 Φ (off u h) := fun u => by
    by_cases hu : u ∈ T
    · obtain ⟨a, sa, ne⟩ := sat u hu
      obtain ⟨W, hW⟩ := one hb hc hp hd hm hi hC h5 hf hU cΦ iΦ (Finset.disjoint_right.1 dj hu) sa ne
      exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose W' hW' using ex
  have up : ∀ u ∈ T, Function.update W' v w u = W' u := fun u hu => Function.update_of_ne (fun e : u = v => vT (e ▸ hu)) _ _
  have vL : v ∉ T.toList := by simpa using vT
  refine ⟨Function.update W' v w, fun h => κ (offPlaceList T.toList h), Function.update_self .., fun u hu => ?_, ⟨fun h => ?_, fun u hu x h => ?_⟩, fun h => ⟨?_, fun h1 => ?_⟩⟩
  · rw [up u hu]; exact ⟨(hW' u hu).1, (hW' u hu).2.1, (hW' u hu).2.2.1⟩
  · rw [Finset.prod_insert vT, Function.update_self, Finset.prod_congr rfl fun u hu => by rw [up u hu],
      prodL hc (co c 0 Φ) W' T.toList T.nodup_toList (fun u hu => (hW' u (by simpa using hu)).2.2.2) h, fk.1 (offPlaceList T.toList h), localComponent_oL_of_not_mem hc _ _ vL,
      Finset.prod_map_toList]
    ring
  · show κ (offPlaceList T.toList (h * finitePlaceEmbedding u x)) = κ (offPlaceList T.toList h)
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [oL_mul_jFin_of_not_mem hc _ vL, fk.2]
    · rw [oL_mul_jFin_of_mem hc _ (by simpa using hu)]
  · show κ (offPlaceList T.toList h) = κ (offPlaceList T.toList (offPlaceList T.toList h))
    rw [oL_eq_self_of_localComponent_eq_one hc _ (offPlaceList T.toList h) fun u hu => localComponent_oL_eq_one_of_mem hc _ _ hu]
  · show κ (offPlaceList T.toList h) = κ h
    rw [oL_eq_self_of_localComponent_eq_one hc _ h fun u hu => h1 u (by simpa using hu)]

end GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation
