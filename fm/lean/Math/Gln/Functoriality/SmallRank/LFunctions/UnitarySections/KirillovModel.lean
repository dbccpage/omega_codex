import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.VectorValuedKirillov
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
noncomputable instance decidableEq_placesOver : DecidableEq (Ov v) := Classical.decEq _
def placeEmbeddingHom (w : Ov v) : GL (Fin n) (Fv E w.1) →* LocalSiegelLevi n v :=
  (glE (Fin n) v).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun w : Ov v => GL (Fin n) (Fv E w.1)) w)
theorem gw_placeEmbeddingHom (w u : Ov v) (g) : gw u (placeEmbeddingHom w g) = (Pi.mulSingle w g : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) u := by
  have : glE (Fin n) v (placeEmbeddingHom w g) = Pi.mulSingle w g := (glE (Fin n) v).apply_symm_apply _
  rw [← semilocalGLEquivPi_apply, this]
theorem continuous_placeEmbeddingHom (w : Ov v) : Continuous (placeEmbeddingHom (n := n) w) := by
  show Continuous fun g => (glE (Fin n) v).symm (Pi.mulSingle w g)
  exact (glE (Fin n) v).symm.continuous.comp (continuous_mulSingle (A := fun w : Ov v => GL (Fin n) (Fv E w.1)) w)
def upd (w : Ov v) (a : LocalSiegelLevi n v) (g : GL (Fin n) (Fv E w.1)) : LocalSiegelLevi n v :=
  (glE (Fin n) v).symm (Function.update (glE (Fin n) v a) w g)
theorem gw_upd_eq_update (w u : Ov v) (a : LocalSiegelLevi n v) (g) :
    gw u (upd w a g) = Function.update (glE (Fin n) v a) w g u := by
  simp [upd, ← semilocalGLEquivPi_apply]
theorem levi_ext_placeComponent {a b : LocalSiegelLevi n v} (h : ∀ u, gw u a = gw u b) : a = b :=
  (glE (Fin n) v).injective (funext fun u => by simpa using h u)
theorem updatePlace_mul (w : Ov v) (a : LocalSiegelLevi n v) (x y) : upd w a (x * y) = upd w a x * placeEmbeddingHom w y := levi_ext_placeComponent fun u => by
  rw [map_mul, gw_upd_eq_update, gw_upd_eq_update, gw_placeEmbeddingHom]
  by_cases h : u = w
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]
theorem upd_mul_eq_placeEmbeddingHom_mul (w : Ov v) (a : LocalSiegelLevi n v) (x y) : upd w a (x * y) = placeEmbeddingHom w x * upd w a y := levi_ext_placeComponent fun u => by
  rw [map_mul, gw_upd_eq_update, gw_upd_eq_update, gw_placeEmbeddingHom]
  by_cases h : u = w
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]
theorem updatePlace_self (w : Ov v) (a : LocalSiegelLevi n v) : upd w a (gw w a) = a := levi_ext_placeComponent fun u => by
  rw [gw_upd_eq_update]; by_cases h : u = w
  · subst h; simp
  · simp [Function.update_of_ne h]
theorem updatePlace_mul_placeEmbeddingHom {w w' : Ov v} (h : w' ≠ w) (a : LocalSiegelLevi n v) (p g) :
    upd w (a * placeEmbeddingHom w' g) p = upd w a p * placeEmbeddingHom w' g := levi_ext_placeComponent fun u => by
  rw [map_mul, gw_upd_eq_update, gw_upd_eq_update, map_mul, gw_placeEmbeddingHom]
  by_cases h1 : u = w
  · subst h1; simp [Pi.mulSingle_eq_of_ne' h]
  · simp [Function.update_of_ne h1, gw_placeEmbeddingHom]
theorem addChar_superdiagonal_placeEmbeddingHom (ψ : Psi v) (w : Ov v) (u : GL (Fin n) (Fv E w.1)) :
    semilocalAddChar₂ ψ (supA (placeEmbeddingHom w u).val) = (ψ w (supA u.val) : ℂ) := by
  rw [semilocalAddChar₂, Finset.prod_eq_single w]
  · congr 2; rw [← superdiagonalSum_map₂, ← placeComponent_val, gw_placeEmbeddingHom, Pi.mulSingle_eq_same]
  · intro u' _ hu
    rw [← superdiagonalSum_map₂, ← placeComponent_val, gw_placeEmbeddingHom, Pi.mulSingle_eq_of_ne hu, Units.val_one, superdiagonalSum_one]; simp
  · simp
theorem unitriangular_placeEmbeddingHom (w : Ov v) {u : GL (Fin n) (Fv E w.1)} (h : UniT u) : UniT (placeEmbeddingHom w u) := unitriangular_iff_components.2 fun u' => by
  rw [gw_placeEmbeddingHom]; by_cases h' : u' = w
  · subst h'; simpa using h
  · rw [Pi.mulSingle_eq_of_ne h']; exact UniT.one

open Classical in
def slc (w : Ov v) (S : Set (LocalSiegelLevi n v)) : FnL n v →ₗ[ℂ] (GL (Fin n) (Fv E w.1) → (LocalSiegelLevi n v → ℂ)) where
  toFun F := fun g a => if a ∈ S then F (upd w a g) else 0
  map_add' F G := funext fun g => funext fun a => by by_cases h : a ∈ S <;> simp [h]
  map_smul' c F := funext fun g => funext fun a => by by_cases h : a ∈ S <;> simp [h]
theorem slc_apply_of_mem (w : Ov v) (S : Set (LocalSiegelLevi n v)) (F : FnL n v) (g a) (h : a ∈ S) : slc w S F g a = F (upd w a g) := by
  simp [slc, h]
theorem stage {ψ : Psi v} (hok : IsUnramifiedAdditiveDatum ψ) (w : Ov v) (S : Set (LocalSiegelLevi n v)) (P : Submodule ℂ (FnL n v))
    (hP : ∃ F ∈ P, ∃ a ∈ S, ∃ g, F (upd w a g) ≠ 0) (hR : ∀ g, ∀ F ∈ P, rt (placeEmbeddingHom w g) F ∈ P)
    (hs : ∀ F ∈ P, FSmooth F) (hW : ∀ F ∈ P, WhL ψ F) (J : Subgroup (GL (Fin n) (Fv E w.1)))
    (ho : IsOpen (J : Set (GL (Fin n) (Fv E w.1)))) (hK : J ≤ IntegralGLSubgroup w.1 _)
    (hJ : ∀ u ∈ J, UniT u → ψ w (supA u.val) = 1) :
    ∃ F ∈ P, (∃ a ∈ S, F (upd w a 1) ≠ 0) ∧ ∀ a ∈ S, ∀ p : GL (Fin n) (Fv E w.1), eA n _ ᵥ* p.val = eA n _ →
      (p ∈ J → F (upd w a p) = F (upd w a 1)) ∧ (F (upd w a p) ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J) := by
  set PY := P.map (slc w S)
  have h0 : PY ≠ ⊥ := by
    obtain ⟨F, hF, a, ha, g, hg⟩ := hP
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨F, hF, rfl⟩, fun z => hg ?_⟩
    have := congrFun (congrFun z g) a
    rwa [slc_apply_of_mem w S F g a ha] at this
  have hrt : ∀ F h, rt h (slc w S F) = slc w S (rt (placeEmbeddingHom w h) F) := fun F h => funext fun g => funext fun a => by
    by_cases ha : a ∈ S
    · simp only [rightTranslate_apply₂, slc_apply_of_mem w S _ _ a ha, updatePlace_mul]
    · simp [slc, ha]
  have hR' : IsRightInvariantSpace PY := by
    rintro h _ ⟨F, hF, rfl⟩; exact ⟨_, hR h F hF, (hrt F h).symm⟩
  have hs' : ∀ W ∈ PY, FSmooth W := by
    rintro _ ⟨F, hF, rfl⟩
    refine smooth_iff_exists_open_subgroup.2 ⟨(stab F).comap (placeEmbeddingHom w), (hs F hF).preimage (continuous_placeEmbeddingHom w), fun j hj => ?_⟩
    rw [hrt, show rt (placeEmbeddingHom w j) F = F from hj]
  have hW' : WhY (ψ w) PY := by
    rintro _ ⟨F, hF, rfl⟩ u hu g
    funext a
    by_cases ha : a ∈ S
    · simp only [Pi.smul_apply, slc_apply_of_mem w S _ _ a ha, upd_mul_eq_placeEmbeddingHom_mul, hW F hF _ (unitriangular_placeEmbeddingHom w hu), addChar_superdiagonal_placeEmbeddingHom, smul_eq_mul]
    · simp [slc, ha]
  obtain ⟨W, ⟨F, hF, rfl⟩, h1, h2⟩ := exists_kirillov_vector_valued (hok.cont w) (hok.ne w) PY h0 hR' hs' hW' J ho hK hJ
  refine ⟨F, hF, ?_, fun a ha p hp => ⟨fun hpJ => ?_, fun z => ?_⟩⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
    by_cases hS : a ∈ S
    · exact ⟨a, hS, by rwa [slc_apply_of_mem w S F 1 a hS] at ha⟩
    · exact absurd (by simp [slc, hS]) ha
  · have := congrFun ((h2 p hp).1 hpJ) a
    rwa [slc_apply_of_mem w S F p a ha, slc_apply_of_mem w S F 1 a ha] at this
  · refine (h2 p hp).2 fun e => z ?_
    have := congrFun e a
    rwa [slc_apply_of_mem w S F p a ha] at this
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem evalAtPlace_lastBasisVector (w : Ov v) (i : Fin n) : evO w (eA n (SemilocalCompletion v) i) = eA n (Fv E w.1) i := by
  simp only [eA]; split_ifs <;> simp
theorem mirabolic_iff_forall_placeComponent {x : LocalSiegelLevi n v} : eA n _ ᵥ* x.val = eA n _ ↔ ∀ w, eA n _ ᵥ* (gw w x).val = eA n _ := by
  constructor
  · intro h w; funext i
    have := congrArg (evO w) (congrFun h i)
    simpa [vecMul, dotProduct, map_sum, evalAtPlace_lastBasisVector, placeComponent_val_apply] using this
  · intro h; funext i; refine localAlgebra_ext fun w => ?_
    have := congrFun (h w) i
    simpa [vecMul, dotProduct, map_sum, evalAtPlace_lastBasisVector, placeComponent_val_apply] using this
theorem update_mem_mirabolic {w : Ov v} {a : LocalSiegelLevi n v} (ha : eA n _ ᵥ* a.val = eA n _) {p : GL (Fin n) (Fv E w.1)}
    (hp : eA n _ ᵥ* p.val = eA n _) : eA n _ ᵥ* (upd w a p).val = eA n _ := mirabolic_iff_forall_placeComponent.2 fun u => by
  rw [gw_upd_eq_update]; by_cases h : u = w
  · subst h; simpa using hp
  · rw [Function.update_of_ne h, semilocalGLEquivPi_apply]; exact mirabolic_iff_forall_placeComponent.1 ha u
def SPw (w : Ov v) (S : Set (LocalSiegelLevi n v)) (J : Subgroup (GL (Fin n) (Fv E w.1))) (F : FnL n v) : Prop :=
  ∀ a ∈ S, ∀ p : GL (Fin n) (Fv E w.1), eA n _ ᵥ* p.val = eA n _ →
    (p ∈ J → F (upd w a p) = F (upd w a 1)) ∧ (F (upd w a p) ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J)
def SliceConditionSubmodule (P : Submodule ℂ (FnL n v)) (w : Ov v) (J : Subgroup (GL (Fin n) (Fv E w.1))) : Submodule ℂ (FnL n v) where
  carrier := {F | F ∈ P ∧ SPw w Set.univ J F}
  add_mem' := fun {F G} hF hG => ⟨P.add_mem hF.1 hG.1, fun a _ p hp => ⟨fun hj => by
    simp only [Pi.add_apply, (hF.2 a trivial p hp).1 hj, (hG.2 a trivial p hp).1 hj], fun z => by
    by_cases h : F (upd w a p) = 0
    · exact (hG.2 a trivial p hp).2 (by simpa [h] using z)
    · exact (hF.2 a trivial p hp).2 h⟩⟩
  zero_mem' := ⟨P.zero_mem, fun a _ p hp => ⟨fun _ => rfl, fun z => absurd rfl z⟩⟩
  smul_mem' := fun c F hF => ⟨P.smul_mem c hF.1, fun a _ p hp => ⟨fun hj => by
    simp only [Pi.smul_apply, (hF.2 a trivial p hp).1 hj], fun z =>
    (hF.2 a trivial p hp).2 fun e => z (by simp [e])⟩⟩

variable {ψ : Psi v} {J : ∀ w : Ov v, Subgroup (GL (Fin n) (Fv E w.1))}
theorem exists_kirillov_supported_mirabolic {ξ : FnL n v} (hWξ : WhL ψ ξ) (hξ : ∀ w, SPw w {p | eA n _ ᵥ* p.val = eA n _} (J w) ξ)
    (hx : ∃ x : LocalSiegelLevi n v, eA n _ ᵥ* x.val = eA n _ ∧ ξ x ≠ 0) :
    ξ 1 ≠ 0 ∧ ∀ p : LocalSiegelLevi n v, eA n _ ᵥ* p.val = eA n _ →
      ((∀ w, gw w p ∈ J w) → ξ p = ξ 1) ∧ (ξ p ≠ 0 → ∃ u, UniT u ∧ ∀ w, gw w (u⁻¹ * p) ∈ J w) := by
  have sup : ∀ p : LocalSiegelLevi n v, eA n _ ᵥ* p.val = eA n _ → ξ p ≠ 0 → ∃ u, UniT u ∧ ∀ w, gw w (u⁻¹ * p) ∈ J w := by
    intro p hp z
    have : ∀ w, ∃ u, UniT u ∧ u⁻¹ * gw w p ∈ J w := fun w =>
      (hξ w p hp (gw w p) (mirabolic_iff_forall_placeComponent.1 hp w)).2 (by rwa [updatePlace_self])
    choose u hu hJ using this
    refine ⟨semilocalGLOfComponents u, unitriangular_iff_components.2 fun w => by rw [placeComponent_mkGL]; exact hu w, fun w => ?_⟩
    rw [map_mul, map_inv, placeComponent_mkGL]; exact hJ w
  have eq1 : ∀ p : LocalSiegelLevi n v, eA n _ ᵥ* p.val = eA n _ → (∀ w, gw w p ∈ J w) → ξ p = ξ 1 := by
    intro p hp hJp
    obtain ⟨w0⟩ : Nonempty (Ov v) := inferInstance
    have e1 := (hξ w0 p hp (gw w0 p) (mirabolic_iff_forall_placeComponent.1 hp w0)).1 (hJp w0)
    rw [updatePlace_self] at e1
    have hp' : eA n _ ᵥ* (upd w0 p 1).val = eA n _ := update_mem_mirabolic (w := w0) hp (p := 1) (vecMul_one _)
    have hJ' : ∀ u, gw u (upd w0 p 1) ∈ J u := fun u => by
      rw [gw_upd_eq_update]; by_cases h : u = w0
      · subst h; rw [Function.update_self]; exact one_mem _
      · rw [Function.update_of_ne h, semilocalGLEquivPi_apply]; exact hJp _
    have e2 := (hξ (cO w0) (upd w0 p 1) hp' (gw (cO w0) (upd w0 p 1)) (mirabolic_iff_forall_placeComponent.1 hp' _)).1 (hJ' _)
    rw [updatePlace_self] at e2
    have e3 : upd (cO w0) (upd w0 p 1) 1 = 1 := levi_ext_placeComponent fun u => by
      rw [gw_upd_eq_update, map_one]
      by_cases h : u = cO w0
      · subst h; rw [Function.update_self]
      · rw [Function.update_of_ne h, semilocalGLEquivPi_apply, gw_upd_eq_update]
        rcases placeOver_eq_or_eq_conj w0 u with h' | h'
        · subst h'; rw [Function.update_self]
        · exact absurd h' h
    rw [e1, e2, e3]
  obtain ⟨x, hxM, hx0⟩ := hx
  obtain ⟨u, hu, huJ⟩ := sup x hxM hx0
  have hcM : eA n _ ᵥ* (u⁻¹ * x).val = eA n _ := by
    rw [Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul hu.inv, hxM]
  have e := hWξ u hu (u⁻¹ * x)
  rw [mul_inv_cancel_left, eq1 _ hcM huJ] at e
  refine ⟨fun z => hx0 (by rw [e, z, mul_zero]), fun p hp => ⟨eq1 p hp, sup p hp⟩⟩
theorem exists_kirillov_vector_over_places (hok : IsUnramifiedAdditiveDatum ψ) (P : Submodule ℂ (FnL n v)) (h0 : P ≠ ⊥) (hR : IsRightInvariantSpace P) (hs : ∀ F ∈ P, FSmooth F)
    (hW : ∀ F ∈ P, WhL ψ F) (ho : ∀ w, IsOpen (J w : Set (GL (Fin n) (Fv E w.1)))) (hK : ∀ w, J w ≤ IntegralGLSubgroup w.1 _)
    (hJ : ∀ w, ∀ u ∈ J w, UniT u → ψ w (supA u.val) = 1) :
    ∃ ξ ∈ P, ξ 1 ≠ 0 ∧ ∀ p : LocalSiegelLevi n v, eA n _ ᵥ* p.val = eA n _ →
      ((∀ w, gw w p ∈ J w) → ξ p = ξ 1) ∧ (ξ p ≠ 0 → ∃ u, UniT u ∧ ∀ w, gw w (u⁻¹ * p) ∈ J w) := by
  obtain ⟨w0⟩ : Nonempty (Ov v) := inferInstance
  obtain ⟨F0, hF0, hyp155⟩ := (Submodule.ne_bot_iff P).1 h0
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 hyp155
  have hM1 : eA n _ ᵥ* (1 : LocalSiegelLevi n v).val = eA n _ := vecMul_one _
  by_cases hsp : Split v
  · have hne : cO w0 ≠ w0 := (split_iff' w0).1 hsp
    obtain ⟨F1, hF1, ⟨a1, -, h1⟩, hSP1⟩ := stage hok (cO w0) Set.univ P
      ⟨F0, hF0, x0, trivial, gw _ x0, by rwa [updatePlace_self]⟩ (fun g F hF => hR _ F hF) hs hW (J _) (ho _) (hK _) (hJ _)
    have hP2 : ∃ F ∈ SliceConditionSubmodule P (cO w0) (J _), ∃ a ∈ {p : LocalSiegelLevi n v | eA n _ ᵥ* p.val = eA n _}, ∃ g, F (upd w0 a g) ≠ 0 := by
      refine ⟨F1, ⟨hF1, hSP1⟩, 1, hM1, gw w0 a1, ?_⟩
      have : upd w0 1 (gw w0 a1) = upd (cO w0) a1 1 := levi_ext_placeComponent fun u => by
        rw [gw_upd_eq_update, gw_upd_eq_update]
        rcases placeOver_eq_or_eq_conj w0 u with h | h
        · subst h; rw [Function.update_self, Function.update_of_ne hne.symm, semilocalGLEquivPi_apply]
        · subst h; rw [Function.update_of_ne hne, Function.update_self, semilocalGLEquivPi_apply, map_one]
      rw [this]; exact h1
    obtain ⟨F2, ⟨hF2P, hF2S⟩, ⟨x, hx, h2⟩, hSP2⟩ := stage hok w0 {p : LocalSiegelLevi n v | eA n _ ᵥ* p.val = eA n _}
      (SliceConditionSubmodule P (cO w0) (J _)) hP2 (fun g F hF => ⟨hR _ _ hF.1, fun a _ p hp => by
        have := hF.2 (a * placeEmbeddingHom w0 g) trivial p hp
        simp only [rightTranslate_apply₂, ← updatePlace_mul_placeEmbeddingHom hne.symm]; exact this⟩)
      (fun F hF => hs F hF.1) (fun F hF => hW F hF.1) (J w0) (ho _) (hK _) (hJ _)
    refine ⟨F2, hF2P, exists_kirillov_supported_mirabolic (hW F2 hF2P) (fun w => ?_) ⟨_, update_mem_mirabolic (w := w0) hx (p := 1) (vecMul_one _), h2⟩⟩
    rcases placeOver_eq_or_eq_conj w0 w with h | h
    · subst h; exact hSP2
    · subst h; exact fun a _ p hp => hF2S a trivial p hp
  · obtain ⟨F, hF, ⟨x, hx, h2⟩, hSP⟩ := stage hok w0 {p : LocalSiegelLevi n v | eA n _ ᵥ* p.val = eA n _} P
      ⟨F0, hF0, 1, hM1, gw w0 x0, by
        have : upd w0 1 (gw w0 x0) = x0 := levi_ext_placeComponent fun u => by
          rw [gw_upd_eq_update, placeOver_eq_of_not_split hsp w0 u, Function.update_self]
        rwa [this]⟩ (fun g F hF => hR _ F hF) hs hW (J w0) (ho _) (hK _) (hJ _)
    refine ⟨F, hF, exists_kirillov_supported_mirabolic (hW F hF) (fun w => ?_) ⟨_, update_mem_mirabolic (w := w0) hx (p := 1) (vecMul_one _), h2⟩⟩
    rw [placeOver_eq_of_not_split hsp w0 w]; exact hSP
end UnitaryLift.Sec
end
end
