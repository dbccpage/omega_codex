import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.EpsilonScaling
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ TrivSqZeroExt

theorem exists_dualNumber_group_lift {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {K : Type} [CommRing K] [IsDomain K]
    (t : Fin n → K) (ht : ∀ j, t j ≠ 0) (x : G → El n K) (hx : IsHom t x)
    (ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K))
    (hρ : ∀ g, (ρ g).map fst = toMat t (x g).y)
    (cont : ∀ i k, IsCont K fun g => ρ g i k) :
    ∃ c : K, c ≠ 0 ∧ ∃ X : G → El n (DualNumber K), IsHom (fun j => inl (t j)) X ∧
      (∀ g, (X g).map fst = x g) ∧
      (∀ g i k, toMat (fun j => inl (t j)) (X g).y i k = inl (ρ g i k).fst + inr (c * (ρ g i k).snd)) ∧
      (∀ g j, (X g).a (fun j => inl (t j)) j = inl ((x g).a t j)) ∧
      (∀ g, ρ g = 1 → x g = 1 → X g = 1) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : K, P = ∏ j, t j := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := hP ▸ Finset.prod_ne_zero_iff.2 fun j _ => ht j
  let cof : Fin (n + 1) → Fin (n + 1) → K := fun i k => ∏ j : Fin n, if k.1 ≤ j.1 ∧ j.1 < i.1 then 1 else t j
  have hcof : ∀ i k, wt t i k * cof i k = P := by
    intro i k
    simp only [wt, cof, hP, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hwt : ∀ i k, wt t i k ≠ 0 := fun i k h => hP0 (by rw [← hcof i k, h, zero_mul])
  let cj : Fin n → K := fun j => P * ∏ l ∈ Finset.univ.erase j, t l
  have hcj : ∀ j, t j * cj j = P * P := by
    intro j
    simp only [cj]
    rw [mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ j), hP]
  let T : Fin n → DualNumber K := fun j => inl (t j)
  have hwtT : ∀ i k, wt T i k = inl (wt t i k) := fun i k => by
    rw [show T = (TrivSqZeroExt.inlHom K K) ∘ t from rfl, ← map_wt]
    rfl
  have hfst : ∀ g i k, (ρ g i k).fst = wt t i k * (x g).y i k := fun g i k => by
    have := congrFun (congrFun (hρ g) i) k
    simpa [toMat_apply] using this
  let Y : G → Mat n (DualNumber K) := fun g =>
    Matrix.of fun i k => inl ((x g).y i k) + inr (P * cof i k * (ρ g i k).snd)
  have hY : ∀ g, toMat T (Y g) = (ρ g).map (ArtinAllFieldsProofs.DualNumberGroupLift.scale₃ (P * P)) := by
    intro g
    refine Matrix.ext fun i k => ?_
    rw [toMat_apply, hwtT, Matrix.map_apply, ArtinAllFieldsProofs.DualNumberGroupLift.epsilonScaling_apply, hfst]
    simp only [Y, Matrix.of_apply]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_inl, fst_add, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      linear_combination (P * (ρ g i k).snd) * hcof i k
  let Dmat : G → (j : Fin n) → Matrix {i : Fin (n + 1) // j.1 < i.1} {i : Fin (n + 1) // j.1 < i.1} (DualNumber K) :=
    fun g j => Matrix.of fun i k => ρ g i k
  have hmin : ∀ g j, minor T j (Y g) = ArtinAllFieldsProofs.DualNumberGroupLift.scale₃ (P * P) (Dmat g j).det := by
    intro g j
    rw [minor, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i k => ?_
    simp only [blk, Matrix.of_apply, hY, Matrix.map_apply, RingHom.mapMatrix_apply, Dmat]
  have hDfst : ∀ g j, (Dmat g j).det.fst = minor t j (x g).y := by
    intro g j
    have := RingHom.map_det (TrivSqZeroExt.fstHom K K K).toRingHom (Dmat g j)
    rw [minor, show (Dmat g j).det.fst = (TrivSqZeroExt.fstHom K K K).toRingHom (Dmat g j).det from rfl, this]
    congr 1
    refine Matrix.ext fun i k => ?_
    simp [blk, toMat_apply, hfst, Dmat]
  let X : G → El n (DualNumber K) := fun g =>
    ⟨Y g, fun j => inl ((x g).e j) + inr (cj j * (Dmat g j).det.snd)⟩
  have ha : ∀ g j, (X g).a T j = inl ((x g).a t j) := by
    intro g j
    simp only [El.a, X, hmin, ArtinAllFieldsProofs.DualNumberGroupLift.epsilonScaling_apply, hDfst, T]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_sub, snd_inl, snd_inr, fst_inl, fst_add, fst_inr, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      linear_combination (-(Dmat g j).det.snd) * hcj j
  have hext : ∀ {u v : El n (DualNumber K)}, u.y = v.y → (∀ j, u.a T j = v.a T j) → u = v := by
    intro u v hy hav
    refine El.ext hy (funext fun j => ArtinAllFieldsProofs.DualNumberGroupLift.inl_mul_cancel (ht j) ?_)
    have := hav j
    simp only [El.a, hy] at this
    exact sub_right_inj.1 this
  have hinj : ∀ {A B : Mat n (DualNumber K)}, toMat T A = toMat T B → A = B := by
    intro A B h
    refine Matrix.ext fun i k => ?_
    have := congrFun (congrFun h i) k
    rw [toMat_apply, toMat_apply, hwtT] at this
    exact ArtinAllFieldsProofs.DualNumberGroupLift.inl_mul_cancel (hwt i k) this
  have hone_of : ∀ g, ρ g = 1 → x g = 1 → X g = 1 := by
    intro g h1 h2
    apply hext
    · apply hinj
      show toMat T (Y g) = toMat T 1
      rw [hY, h1, ← RingHom.mapMatrix_apply, map_one, toMat_one]
    · intro j
      rw [ha, h2]
      simp
  have hmul : ∀ g h, X (g * h) = groupLaw₂ T (X g) (X h) := by
    intro g h
    apply hext
    · apply hinj
      show toMat T (Y (g * h)) = toMat T (triangularAlgebraMul T (Y g) (Y h))
      rw [toMat_orderMul, hY, hY, hY, map_mul, Matrix.map_mul]
    · intro j
      rw [a_groupMul, ha, ha, ha, hx.mul, a_groupMul, inl_mul]
  have hcont : ∀ a : ElementCoordinate n, IsCont (DualNumber K) fun g => a.val (X g) := by
    intro a
    refine IsCont.extend ?_ ArtinAllFieldsProofs.DualNumberGroupLift.jacobson_le_dual
    cases a with
    | y i k =>
      refine (((hx.cont (.y i k)).algebraMap (DualNumber K)).add
        ((cont i k).map (ArtinAllFieldsProofs.DualNumberGroupLift.epsLin (P * cof i k)))).congr fun g => ?_
      simp only [ElementCoordinate.val, X, Y, ArtinAllFieldsProofs.DualNumberGroupLift.epsLin_apply, TrivSqZeroExt.algebraMap_eq_inl, Matrix.sub_apply,
        Matrix.of_apply, Matrix.one_apply]
      split_ifs <;> ext <;> simp
    | e j =>
      refine (((hx.cont (.e j)).algebraMap (DualNumber K)).add
        ((IsCont.det (f := fun g => Dmat g j) fun i k => cont i k).map (ArtinAllFieldsProofs.DualNumberGroupLift.epsLin (cj j)))).congr fun g => ?_
      simp only [ElementCoordinate.val, X, ArtinAllFieldsProofs.DualNumberGroupLift.epsLin_apply, TrivSqZeroExt.algebraMap_eq_inl]
  refine ⟨P * P, mul_ne_zero hP0 hP0, X, ⟨hone_of 1 (map_one ρ) hx.one, hmul, hcont⟩, ?_, ?_, ha, hone_of⟩
  · intro g
    refine El.ext ?_ ?_
    · refine Matrix.ext fun i k => ?_
      simp [X, Y]
    · funext j
      simp [X]
  · intro g i k
    have := congrFun (congrFun (hY g) i) k
    rw [Matrix.map_apply, ArtinAllFieldsProofs.DualNumberGroupLift.epsilonScaling_apply] at this
    exact this

end ArtinAllFieldsProofs.GaloisDeformationChart
