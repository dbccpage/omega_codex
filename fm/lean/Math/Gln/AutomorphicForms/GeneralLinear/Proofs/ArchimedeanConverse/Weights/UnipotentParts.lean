import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.ConverseData.PartsOnAndOff
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.LevelDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.CongruenceConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseWeightClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec)
open GeneralLinearForms.Proofs₂.FiniteWhittakerFunction (cS_mul cS_on)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem superdiagonalSum_one₈ {R : Type} [CommRing R] (p : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, one_apply_ne (by intro e; rw [e] at h; omega)]
  · rfl

theorem uni_cS (B : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {y : G k n} (hy : Uni y) : Uni (cS S y) := by
  intro a b hab
  have e0 : ∀ (R : Type) [CommRing R], ((1 : GL (Fin n) R).val a b) = if a = b then 1 else 0 := fun R _ => by rw [Units.val_one, one_apply]
  refine B.ext _ _ ?_ fun w => ?_
  · have : pinf ((cS S y).val a b) = (glInfiniteComponent (cS S y)).val a b := rfl
    rw [this, (cS_spec hc S y).1, e0]; split_ifs <;> simp
  · have : pv w ((cS S y).val a b) = (gv w (cS S y)).val a b := rfl
    rw [this, (cS_spec hc S y).2]
    by_cases hw : w ∈ S
    · rw [if_pos hw]
      show pv w (y.val a b) = _
      rw [hy a b hab]
    · rw [if_neg hw, e0]; split_ifs <;> simp

theorem pv_sup_zero_eq_sup_gv (hm : St_mat) (w : Pl k) (g : G k n) : pv w (sup 0 g) = sup 0 (gv w g) := ((((hm (Ad k) n).map _ (pv w)).2.2.2 g).2.1 0).symm
theorem pinf_sup_zero_eq_sup_ginf (hm : St_mat) (g : G k n) : pinf (sup 0 g) = sup 0 (glInfiniteComponent g) := ((((hm (Ad k) n).map _ pinf).2.2.2 g).2.1 0).symm

theorem localComponent_blockEmbed₂ (hm : St_mat) (u : Pl k) (h : G k m) : gv u (uh h) = up m.le_succ (gv u h) := ((hm (Ad k) (m + 1)).map _ (pv u)).2.1 m m.le_succ h

theorem sup_split (B : AdeleComponentProperties k) (hC : St_cmp) (hm : St_mat) {S : Finset (Pl k)} {u u' : Pl k} (hu : u ∉ S) (hu' : u' ∉ S) {y : G k m}
    (hy : IsTrivialOffPlaces (insert u (insert u' S)) y) : sup 0 (cS S y) + sup 0 (cS {u, u'} (uh y)) = sup 0 y := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_add, pinf_sup_zero_eq_sup_ginf hm, pinf_sup_zero_eq_sup_ginf hm, pinf_sup_zero_eq_sup_ginf hm, (cS_spec (hC k m) S y).1, (cS_spec (hC k (m + 1)) _ _).1, hy.1, superdiagonalSum_one₈, superdiagonalSum_one₈, add_zero]
  · rw [map_add, pv_sup_zero_eq_sup_gv hm, pv_sup_zero_eq_sup_gv hm, pv_sup_zero_eq_sup_gv hm, (cS_spec (hC k m) S y).2, (cS_spec (hC k (m + 1)) _ _).2]
    by_cases hw : w ∈ S
    · have : w ∉ ({u, u'} : Finset (Pl k)) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> subst h <;> contradiction
      rw [if_pos hw, if_neg this, superdiagonalSum_one₈, add_zero]
    · rw [if_neg hw, superdiagonalSum_one₈, zero_add]
      by_cases hp : w ∈ ({u, u'} : Finset (Pl k))
      · rw [if_pos hp, localComponent_blockEmbed₂ hm, ((hm _ (m + 1)).up m m.le_succ _).2.2.2.1 0]
      · rw [if_neg hp, superdiagonalSum_one₈, hy.2 w, superdiagonalSum_one₈]
        intro h
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        tauto

theorem om (hc : AdelicGLComponentProperties k (m + 1)) {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (H : Spl S u u' a sh shT ω) (g : G k (m + 1)) :
    ω g = sh (cS {u, u'} g) := by
  have s := (cS_spec hc {u, u'} g).2
  rw [H.mul, H.hT.dep (cS {u, u'} g) 1 (fun v hv => by
    rw [s, if_neg (fun h => hv (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)), map_one]), H.hT.one, one_mul]
  exact H.dep _ _ (by rw [s, if_pos (by simp)]) (by rw [s, if_pos (by simp)])

theorem cS_two (hc : AdelicGLComponentProperties k n) {u u' : Pl k} (hne : u ≠ u') (g : G k n) : cS {u, u'} g = finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g) := by
  refine hc.ext _ _ ?_ fun w => ?_
  · rw [(cS_spec hc _ g).1, map_mul, (hc.jF _ _).1, (hc.jF _ _).1, one_mul]
  · rw [(cS_spec hc _ g).2, map_mul]
    by_cases h1 : w = u
    · subst h1; rw [if_pos (by simp), (hc.jF _ _).2.1, (hc.jF _ _).2.2 w hne, mul_one]
    · by_cases h2 : w = u'
      · subst h2; rw [if_pos (by simp), (hc.jF _ _).2.1, (hc.jF _ _).2.2 w h1, one_mul]
      · rw [if_neg (by simp [h1, h2]), (hc.jF _ _).2.2 w h1, (hc.jF _ _).2.2 w h2, one_mul]

theorem shK (hC : St_cmp) (hm : St_mat) {S : Finset (Pl k)} {u u' : Pl k} (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') {a : Sys k} {sh : G k (m + 1) → ℂ} (H : IsSphericalWhittakerOff 1 S a sh)
    (X : G k (m + 1)) (w : G k m) (h1 : gv u w ∈ KO u m) (h2 : gv u' w ∈ KO u' m) : sh (X * cS {u, u'} (uh w)) = sh X := by
  rw [cS_two (hC k (m + 1)) hne, ← mul_assoc, (H.sat u' hu').1.2.1 _ (by rw [localComponent_blockEmbed₂ hm]; exact GeneralLinearForms.Proofs₂.TorusLaurentExpansion.upperLeftEmbedding_mem_maximalCompact hC hm u' h2),
    (H.sat u hu).1.2.1 _ (by rw [localComponent_blockEmbed₂ hm]; exact GeneralLinearForms.Proofs₂.TorusLaurentExpansion.upperLeftEmbedding_mem_maximalCompact hC hm u h1)]

end GeneralLinearForms.Proofs₂.ConverseWeightClass
