import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ResolutionStatements
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.FunctionModel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosQ ArtinAllFieldsLemmas.CoefficientFunctionModel
namespace ArtinAllFieldsLemmas.KoszulResolutionInvariants

section alg
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]

theorem kos_entry_zero (U : (κ → ℝ) → Matrix δ δ ℂ) (S T : Finset κ) (r c : δ) (h : T.card + 1 ≠ S.card) :
    koszulDifferentialMatrix U (S, r) (T, c) = 0 := by
  simp only [koszulDifferentialMatrix, Matrix.of_apply]
  refine Finset.sum_eq_zero fun j hj => if_neg ?_
  rintro rfl
  exact h (Finset.card_erase_add_one hj)

theorem kos_deg (U : (κ → ℝ) → Matrix δ δ ℂ) {i : ℕ} {v : Finset κ × δ → ℂ} (hv : Deg i v) :
    Deg (i + 1) ((koszulDifferentialMatrix U).mulVec v) := by
  intro S r hS
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun Tc _ => ?_
  obtain ⟨T, c⟩ := Tc
  by_cases h : T.card = i
  · rw [kos_entry_zero U S T r c (by omega), zero_mul]
  · rw [hv T c h, mul_zero]

theorem kos_into_zero (U : (κ → ℝ) → Matrix δ δ ℂ) {u w : Finset κ × δ → ℂ} (hw : Deg 0 w)
    (h : (koszulDifferentialMatrix U).mulVec u = w) : w = 0 := by
  funext Sr
  obtain ⟨S, r⟩ := Sr
  by_cases hS : S.card = 0
  · rw [← h]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun Tc _ => ?_
    obtain ⟨T, c⟩ := Tc
    rw [kos_entry_zero U S T r c (by omega), zero_mul]
  · exact hw S r hS

def degreePartProj (j : ℕ) : (Finset κ × δ → ℂ) →ₗ[ℂ] (Finset κ × δ → ℂ) where
  toFun v := fun p => if p.1.card = j then v p else 0
  map_add' v w := funext fun p => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun p => by dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem deg_degreePartProj (j : ℕ) (v : Finset κ × δ → ℂ) : Deg j (degreePartProj j v) := fun _ _ h => if_neg h

theorem koszul_mulVec_degreePartProj (U : (κ → ℝ) → Matrix δ δ ℂ) (j : ℕ) {u w : Finset κ × δ → ℂ} (hw : Deg (j + 1) w)
    (h : (koszulDifferentialMatrix U).mulVec u = w) : (koszulDifferentialMatrix U).mulVec (degreePartProj j u) = w := by
  funext Sr
  obtain ⟨S, r⟩ := Sr
  by_cases hS : S.card = j + 1
  · rw [← h]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun Tc _ => ?_
    obtain ⟨T, c⟩ := Tc
    by_cases hT : T.card = j
    · simp [degreePartProj, hT]
    · rw [kos_entry_zero U S T r c (by omega), zero_mul, zero_mul]
  · rw [hw S r hS, kos_deg U (deg_degreePartProj j u) S r hS]

def Z (U : (κ → ℝ) → Matrix δ δ ℂ) (i : ℕ) : Submodule ℂ (Finset κ × δ → ℂ) where
  carrier := {v | Deg i v ∧ (koszulDifferentialMatrix U).mulVec v = 0}
  add_mem' {v w} hv hw := ⟨fun S r h => by simp [hv.1 S r h, hw.1 S r h], by
    rw [Matrix.mulVec_add, hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, Matrix.mulVec_zero _⟩
  smul_mem' c v hv := ⟨fun S r h => by simp [hv.1 S r h], by rw [Matrix.mulVec_smul, hv.2, smul_zero]⟩

theorem exists_proj (U : (κ → ℝ) → Matrix δ δ ℂ) (i : ℕ) :
    ∃ u : (Finset κ × δ → ℂ) →ₗ[ℂ] (Finset κ × δ → ℂ),
      (∀ v, Deg i (u v) ∧ (koszulDifferentialMatrix U).mulVec (u v) = 0) ∧
      ∀ v, Deg i v → (koszulDifferentialMatrix U).mulVec v = 0 → u v = v := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Z U i).subtype (Submodule.ker_subtype _)
  refine ⟨(Z U i).subtype.comp g, fun v => (g v).2, fun v h1 h2 => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, h1, h2⟩)

end alg

theorem alg_smul_val {T 𝒢 : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T)
    {N : Type} [AddCommGroup N] [Module ℂ N] (c : ℂ) (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) :
    (algebraMap ℂ T c • F).val x = c • F.val x := by
  rw [algebraMap_smul]; rfl

theorem core {T Γ ℳ κ δ : Type} [CommRing T] [Algebra ℂ T] [Group Γ] [Group ℳ] [Fintype κ] [LinearOrder κ]
    [Fintype δ] [DecidableEq δ] {K₀ : Subgroup ℳ} (a' : (ArithmeticGroupCohomology.Level.triv ℂ K₀).Act T)
    (U : (κ → ℝ) → Matrix δ δ ℂ) (N : Subgroup Γ) (R : ℕ → Rep T Γ)
    (d : ∀ j, ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) (R j) (R (j + 1)))
    (θ : ∀ j, ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) →ₗ[T] (R j).V) (c : ℂ) (hc : c ≠ 0)
    (hinj : ∀ j (G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), (∀ x, Deg j (G.val x)) → θ j G = 0 → G = 0)
    (himg : ∀ j (w : (R j).V), (∀ n : N, (R j).ρ n w = w) ↔
      ∃ G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg j (G.val x)) ∧ θ j G = w)
    (hd : ∀ j (G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)),
      (d j).l (θ j G) = algebraMap ℂ T c • θ (j + 1) (mapL (a := a') (koszulDifferentialMatrix U).mulVecLin G))
    (i : ℕ) {Y : Type} [AddCommGroup Y] [Module T Y]
    (ψ : ↥(Representation.invariants ((R i).ρ.comp N.subtype) ⊓ LinearMap.ker (d i).l) →ₗ[T] Y)
    (hs : Function.Surjective ψ) (hk : ∀ w, ψ w = 0 ↔ ResBd N R d i w.1) :
    ∃ φ : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) →ₗ[T] Y,
      (∀ y, ∃ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ),
        (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) ∧ φ F = y) ∧
      (∀ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) →
        (φ F = 0 ↔ ∃ H : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), ∀ x, (koszulDifferentialMatrix U).mulVec (H.val x) = F.val x)) ∧
      ∀ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) →
        ∃ w : ↥(Representation.invariants ((R i).ρ.comp N.subtype) ⊓ LinearMap.ker (d i).l),
          w.1 = θ i F ∧ φ F = ψ w := by
  obtain ⟨u, hu, hu'⟩ := exists_proj U i
  have hmem : ∀ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) →
      θ i F ∈ Representation.invariants ((R i).ρ.comp N.subtype) ⊓ LinearMap.ker (d i).l := by
    intro F hF
    refine ⟨fun n => (himg i (θ i F)).2 ⟨F, fun x => (hF x).1, rfl⟩ n, ?_⟩
    have h0 : mapL (a := a') (koszulDifferentialMatrix U).mulVecLin F = 0 := ArithmeticGroupCohomology.Fn.ext fun x => (hF x).2
    show (d i).l (θ i F) = 0
    rw [hd, h0, map_zero, smul_zero]
  have hP : ∀ (F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) x,
      Deg i ((mapL (a := a') u F).val x) ∧ (koszulDifferentialMatrix U).mulVec ((mapL (a := a') u F).val x) = 0 := fun F x => hu _
  let Φ := LinearMap.codRestrict (Representation.invariants ((R i).ρ.comp N.subtype) ⊓ LinearMap.ker (d i).l)
    ((θ i).comp (mapL (a := a') u)) fun F => hmem _ (hP F)
  have hΦ : ∀ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) →
      (Φ F).1 = θ i F := fun F hF =>
    congrArg (θ i) (ArithmeticGroupCohomology.Fn.ext fun x => hu' _ (hF x).1 (hF x).2)
  refine ⟨ψ.comp Φ, fun y => ?_, fun F hF => ?_, fun F hF => ⟨Φ F, hΦ F hF, rfl⟩⟩
  · obtain ⟨w, rfl⟩ := hs y
    obtain ⟨G, hG, hGw⟩ := (himg i w.1).1 fun n => w.2.1 n
    have hw0 : (d i).l w.1 = 0 := w.2.2
    rw [← hGw, hd, ← map_smul] at hw0
    have h1 := hinj (i + 1) _ (fun x S r h => by
      rw [alg_smul_val, mapL_val]
      show c • (koszulDifferentialMatrix U).mulVec (G.val x) (S, r) = 0
      rw [kos_deg U (hG x) S r h, smul_zero]) hw0
    have hF : ∀ x, Deg i (G.val x) ∧ (koszulDifferentialMatrix U).mulVec (G.val x) = 0 := by
      refine fun x => ⟨hG x, ?_⟩
      have h2 := congrArg (fun F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) => F.val x) h1
      simp only [alg_smul_val, mapL_val] at h2
      exact (smul_eq_zero.1 h2).resolve_left hc
    exact ⟨G, hF, congrArg ψ (Subtype.ext ((hΦ G hF).trans hGw))⟩
  · rw [LinearMap.comp_apply, hk, hΦ F hF]
    cases i with
    | zero =>
      show θ 0 F = 0 ↔ _
      constructor
      · intro h
        have := hinj 0 F (fun x => (hF x).1) h
        subst this
        exact ⟨0, fun x => Matrix.mulVec_zero _⟩
      · rintro ⟨H, hH⟩
        rw [show F = 0 from ArithmeticGroupCohomology.Fn.ext fun x => kos_into_zero U (hF x).1 (hH x), map_zero]
    | succ j =>
      show (∃ w : (R j).V, (∀ n : N, (R j).ρ n w = w) ∧ (d j).l w = θ (j + 1) F) ↔ _
      constructor
      · rintro ⟨w, hw, hwd⟩
        obtain ⟨G, hG, rfl⟩ := (himg j w).1 hw
        rw [hd, ← map_smul, ← sub_eq_zero, ← map_sub] at hwd
        have h1 := hinj (j + 1) _ (fun x S r h => by
          show ((algebraMap ℂ T c • mapL (a := a') (koszulDifferentialMatrix U).mulVecLin G).val x - F.val x) (S, r) = 0
          rw [alg_smul_val, mapL_val]
          show c • (koszulDifferentialMatrix U).mulVec (G.val x) (S, r) - F.val x (S, r) = 0
          rw [kos_deg U (hG x) S r h, (hF x).1 S r h, smul_zero, sub_zero]) hwd
        refine ⟨algebraMap ℂ T c • G, fun x => ?_⟩
        rw [alg_smul_val, Matrix.mulVec_smul, ← sub_eq_zero.1 h1, alg_smul_val, mapL_val]
        rfl
      · rintro ⟨H, hH⟩
        have hK : mapL (a := a') (koszulDifferentialMatrix U).mulVecLin (mapL (a := a') (degreePartProj j) H) = F :=
          ArithmeticGroupCohomology.Fn.ext fun x => koszul_mulVec_degreePartProj U j (hF x).1 (hH x)
        refine ⟨algebraMap ℂ T c⁻¹ • θ j (mapL (a := a') (degreePartProj j) H), fun n => ?_, ?_⟩
        · rw [map_smul, (himg j _).2 ⟨mapL (a := a') (degreePartProj j) H, fun x => deg_degreePartProj j (H.val x), rfl⟩ n]
        · rw [map_smul, hd, hK, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]

end ArtinAllFieldsLemmas.KoszulResolutionInvariants
