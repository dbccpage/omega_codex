import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.StableSubspaces
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.Statements.Statements.LocalLanglands.GenericAndRegular
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.Statements.Assembly.LocalGlobal.WeilDeligneOperations
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Satake
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
section
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.P
noncomputable section
namespace WeilDeligneDictionary.RegularParameters
variable {x : Pt} {n : ℕ}

theorem regular_of_fss_of_unlinked (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.IsFrobeniusSemisimple) (hu : SymmetricPowerDeduction.Loc.Unlinked (l := locOf x) V.par) :
    IsRegularWeilDeligne V := by
  intro Z hZ hN
  by_contra hZ0
  obtain ⟨P, J, hP⟩ := exists_equivariantJordanDecomposition (fun w => L (V.ρ w)) _ _ (fun w => nu_ne ℂ x _) (rel V) (complemented_of_frobeniusSemisimple h)
  have cN : Commute (L Z) (L V.N) := by
    show L Z * L V.N = L V.N * L Z
    rw [← WeilDeligneTheory.P.L_mul, ← WeilDeligneTheory.P.L_mul, hN]
  have hzN : ∀ (m : ℕ) v, L Z ((L V.N ^ m) v) = (L V.N ^ m) (L Z v) := fun m v => by
    show (L Z * L V.N ^ m) v = (L V.N ^ m * L Z) v
    rw [(cN.pow_right m).eq]
  have hzA : ∀ (w : x.W) v, L Z (L (V.ρ w) v) = nrm x.k x.P 1 w • L (V.ρ w) (L Z v) := fun w v => by
    have e : L (V.ρ w) (L Z v) = nrm x.k x.P (-1) w • L Z (L (V.ρ w) v) := by
      have := congrArg (fun M => M *ᵥ v) (hZ w)
      simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at this
      exact this
    rw [e, smul_smul, nrm_mul, show (1 : ℂ) + -1 = 0 by ring, nrm_z, one_smul]
  have s1 : ∃ l, ∃ p ∈ P l, L Z p ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    apply hZ0
    refine L_inj ?_
    have : L Z = 0 := J.ext (N_pow V) fun j i _ _ p hp => by
      rw [hzN, hc j p hp, map_zero, LinearMap.zero_apply]
    rw [this]
    ext v i
    simp
  obtain ⟨l, p0, hp0, hz0⟩ := s1
  have hl : l < n := by
    by_contra hc
    exact hz0 (by rw [J.P_bot (N_pow V) (by omega) hp0, map_zero])
  have hl1 : ∀ p ∈ P l, (L V.N ^ (l + 1)) (L Z p) = 0 := fun p hp => by
    rw [← hzN, LinearMap.mem_ker.1 (J.le l hp), map_zero]
  have hex : ∃ r, ∀ p ∈ P l, (L V.N ^ (r + 1)) (L Z p) = 0 := ⟨l, hl1⟩
  obtain ⟨r, hr1, hrm⟩ : ∃ r, (∀ p ∈ P l, (L V.N ^ (r + 1)) (L Z p) = 0) ∧
      ∀ r' < r, ¬ ∀ p ∈ P l, (L V.N ^ (r' + 1)) (L Z p) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r' h => Nat.find_min hex h⟩
  have hrl : r ≤ l := by
    by_contra hc
    exact hrm l (by omega) hl1
  have hr2 : ∃ p ∈ P l, (L V.N ^ r) (L Z p) ≠ 0 := by
    rcases r with _ | r'
    · exact ⟨p0, hp0, by simpa using hz0⟩
    · have := hrm r' (by omega)
      simp only [not_forall] at this
      obtain ⟨p, hp, hne⟩ := this
      exact ⟨p, hp, hne⟩
  let Y : Module.End ℂ (Fin n → ℂ) := L V.N ^ r * L Z
  have hY : ∀ (w : x.W) v, Y (L (V.ρ w) v) =
      (nrm x.k x.P 1 w * (nrm x.k x.P r w)⁻¹) • L (V.ρ w) (Y v) := by
    intro w v
    show (L V.N ^ r) (L Z (L (V.ρ w) v)) = _ • L (V.ρ w) ((L V.N ^ r) (L Z v))
    rw [hzA, map_smul, rel_ap (rel V w) r, smul_smul, nu_pow, mul_assoc,
      inv_mul_cancel₀ (nrm_ne weil x _ _), mul_one]
  obtain ⟨S, hSl, hS, hSY⟩ := exists_min_ne (complemented_of_frobeniusSemisimple h) Y _ (P l) rfl (fun g => hP g l) hr2
  obtain ⟨hT, htr⟩ := min_map hS Y _
    (fun g => mul_ne_zero (nrm_ne weil x _ _) (inv_ne_zero (nrm_ne weil x _ _))) (fun g v _ => hY g v) hSY
  have hTK : S.map Y ≤ KerInfRangePow₂ (L V.N) r := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, L Z v, rfl⟩
    show L V.N ((L V.N ^ r) (L Z v)) = 0
    rw [← End.mul_apply, ← pow_succ']
    exact hr1 v (hSl hv)
  obtain ⟨j, hj, c1, hc1, e1⟩ := chr V h (fun g => stable_kerInfRangePow (rel V g) (nu_ne ℂ x _) r) hT hTK 0
    (Finset.Ico r n) (trace_eq_sum_primitive_traces V r)
  obtain ⟨l', hl', c2, hc2, e2⟩ := chr V h (fun g => hP g l) hS hSl (l : ℂ) {l}
    (fun w => by rw [Finset.sum_singleton]; exact prim_P V J hP l w)
  rw [Finset.mem_singleton] at hl'
  rw [hl'] at hc2
  have key : c1 = (c2.1, c2.2 + r - 1 - l) := uniq fun w => by
    show c1.1.1 w * nrm x.k x.P c1.2 w = c2.1.1 w * nrm x.k x.P ((c2.2 + r - 1 - l : ℝ) : ℂ) w
    have : ((c2.2 + r - 1 - l : ℝ) : ℂ) = (c2.2 : ℂ) + ((r : ℂ) - 1 - l) := by push_cast; ring
    have h1 : nrm x.k x.P l w * nrm x.k x.P 1 w * nrm x.k x.P ((r : ℂ) - 1 - l) w = nrm x.k x.P r w := by
      rw [nrm_mul, nrm_mul]; congr 1; ring
    rw [this, ← nrm_mul, ← mul_assoc, ← e2 w, ← e1 w, ← htr w, nrm_z, one_mul,
      show ∀ a b c d e : ℂ, a * (b * c * e) * d = (a * b * d) * c * e from fun _ _ _ _ _ => by ring, h1,
      mul_inv_cancel₀ (nrm_ne weil x _ _), one_mul]
  have hj' := Finset.mem_Ico.1 hj
  refine hu _ (mem_par V hj'.2 hc1) _ (mem_par V hl hc2) ⟨?_, j + 1 - r, ?_, ?_, ?_, ?_⟩
  · show (c1.1, (0 : ℕ)) = (c2.1, 0)
    rw [key]
  · omega
  · show j + 1 - r ≤ j + 1
    omega
  · show c2.2 - (l : ℝ) / 2 - (((l + 1 : ℕ) : ℝ) - 1) / 2 =
      c1.2 - (j : ℝ) / 2 - (((j + 1 : ℕ) : ℝ) - 1) / 2 + ((j + 1 - r : ℕ) : ℝ)
    rw [key, Nat.cast_sub (by omega)]
    push_cast
    ring
  · show j + 1 < j + 1 - r + (l + 1)
    omega

end WeilDeligneDictionary.RegularParameters
end
end
section
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.P
noncomputable section
namespace WeilDeligneDictionary.RegularParameters
variable {x : Pt} {n : ℕ}

theorem n_inj {E W : Type} [Field E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {N : Module.End E W} {P : ℕ → Submodule E W} (J : EquivariantJordanDecomposition N P) {j i : ℕ} (hij : i ≤ j) {p : W}
    (hp : p ∈ P j) (h0 : (N ^ i) p = 0) : p = 0 :=
  J.inj hp (by
    rw [show j = (j - i) + i by omega, pow_add, Module.End.mul_apply, h0, map_zero]
    exact Submodule.zero_mem _)

theorem exists_f (V : WeilDeligneRep₂ x.k x.P ℂ n) {S S' : Submodule ℂ (Fin n → ℂ)} (hS : Min V.ρ S)
    (hS' : Min V.ρ S') (z : ℂ) (e : ∀ w : x.W, tO (L (V.ρ w)) S' = nrm x.k x.P z w * tO (L (V.ρ w)) S) :
    ∃ f : Mat n ℂ, (∀ v, f *ᵥ v ∈ S) ∧ (∃ v ∈ S', f *ᵥ v ≠ 0) ∧
      ∀ (w : x.W), ∀ v ∈ S', f *ᵥ (V.ρ w *ᵥ v) = nrm x.k x.P z w • (V.ρ w *ᵥ (f *ᵥ v)) := by
  obtain ⟨a, σ, R, I, hσ, hRI, hIS, hσI, htr⟩ := hS.irr
  obtain ⟨a', σ', R', I', hσ', hRI', hIS', hσI', htr'⟩ := hS'.irr
  obtain ⟨A, B, hAB, -, hA⟩ := bn' (hσ.tw (weilNormHom weil x z)) hσ' (funext fun g => by
    have := e g
    rw [← congrFun htr g, ← congrFun htr' g] at this
    simp only [trc, twistRep_apply₅, Matrix.trace_smul, smul_eq_mul]
    exact this.symm)
  refine ⟨I * A * R', fun v => ?_, ?_, fun w v hv => ?_⟩
  · rw [← hIS]
    exact ⟨A *ᵥ (R' *ᵥ v), by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  · let e0 : Fin a → ℂ := Pi.single ⟨0, hσ.1⟩ 1
    have he0 : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h ⟨0, hσ.1⟩
    refine ⟨I' *ᵥ (B *ᵥ e0), hIS' ▸ ⟨_, rfl⟩, fun h => he0 ?_⟩
    have h2 : I *ᵥ e0 = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
      simpa [Matrix.mul_assoc, ← Matrix.mul_assoc R' I', hRI', ← Matrix.mul_assoc A B, hAB] using h
    have := congrArg (R *ᵥ ·) h2
    simpa [Matrix.mulVec_mulVec, hRI] using this
  · rw [← hIS'] at hv
    obtain ⟨u, rfl⟩ := hv
    have t := hA w
    rw [twistRep_apply₅] at t
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have e1 : I * A * R' * (V.ρ w * I') = I * (A * σ' w) := by
      rw [hσI', ← Matrix.mul_assoc, Matrix.mul_assoc (I * A), hRI', Matrix.mul_one, Matrix.mul_assoc]
    have e2 : V.ρ w * (I * A * R' * I') = V.ρ w * I * A := by
      rw [Matrix.mul_assoc (I * A), hRI', Matrix.mul_one, Matrix.mul_assoc]
    rw [e1, e2, ← t, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← hσI, Matrix.smul_mulVec]
    rfl

theorem of_isRegularWeilDeligne (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.IsFrobeniusSemisimple) (hr : IsRegularWeilDeligne V) :
    SymmetricPowerDeduction.Loc.Unlinked (l := locOf x) V.par := by
  intro a ha b hb hpr
  obtain ⟨j, hj, c1, hc1, rfl⟩ := mem_par' V ha
  obtain ⟨l, hl, c2, hc2, rfl⟩ := mem_par' V hb
  obtain ⟨hcu, k, hk1, hk2, hk3, hk4⟩ := hpr
  have hcu' : (c1.1, (0 : ℕ)) = (c2.1, 0) := hcu
  have hcc : c1.1 = c2.1 := (Prod.mk.inj hcu').1
  have hk2' : k ≤ j + 1 := hk2
  have hk4' : j + 1 < k + (l + 1) := hk4
  have hk3' : c2.2 - (l : ℝ) / 2 - (((l + 1 : ℕ) : ℝ) - 1) / 2 =
      c1.2 - (j : ℝ) / 2 - (((j + 1 : ℕ) : ℝ) - 1) / 2 + (k : ℝ) := hk3
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  push_cast at hk3'
  obtain ⟨P, J, hP⟩ := exists_equivariantJordanDecomposition (fun w => L (V.ρ w)) _ _ (fun w => nu_ne ℂ x _) (rel V) (complemented_of_frobeniusSemisimple h)
  obtain ⟨S, hSj, hS, e1⟩ := exists_constituent_of_mem_primitive_trace V h (fun g => hP g j) (j : ℂ) j (prim_P V J hP j) hc1
  obtain ⟨S', hSl, hS', e2⟩ := exists_constituent_of_mem_primitive_trace V h (fun g => hP g l) (l : ℂ) l (prim_P V J hP l) hc2
  have hrel : ∀ w : x.W, tO (L (V.ρ w)) S' = nrm x.k x.P ((i : ℂ) + 1) w * tO (L (V.ρ w)) S := by
    intro w
    have a2 := e2 w
    have hc2' : ((c2.2 : ℝ) : ℂ) = (c1.2 : ℂ) + ((l : ℂ) - j + ((i : ℂ) + 1)) := by
      rw [show c2.2 = c1.2 + ((l : ℝ) - j + ((i : ℝ) + 1)) by linarith]
      push_cast; ring
    rw [hc2', ← nrm_mul, ← hcc, ← mul_assoc, ← e1 w] at a2
    have n1 : nrm x.k x.P (-(l : ℂ)) w * nrm x.k x.P l w = 1 := by rw [nrm_mul, neg_add_cancel, nrm_z]
    have n2 : nrm x.k x.P (-(l : ℂ)) w * nrm x.k x.P j w * nrm x.k x.P ((l : ℂ) - j + ((i : ℂ) + 1)) w =
        nrm x.k x.P ((i : ℂ) + 1) w := by
      rw [nrm_mul, nrm_mul]; congr 1; ring
    calc tO (L (V.ρ w)) S' = nrm x.k x.P (-(l : ℂ)) w * (nrm x.k x.P l w * tO (L (V.ρ w)) S') := by
          rw [← mul_assoc, n1, one_mul]
      _ = nrm x.k x.P (-(l : ℂ)) w * (nrm x.k x.P j w * tO (L (V.ρ w)) S *
          nrm x.k x.P ((l : ℂ) - j + ((i : ℂ) + 1)) w) := by rw [a2]
      _ = (nrm x.k x.P (-(l : ℂ)) w * nrm x.k x.P j w * nrm x.k x.P ((l : ℂ) - j + ((i : ℂ) + 1)) w) *
          tO (L (V.ρ w)) S := by ring
      _ = _ := by rw [n2]
  obtain ⟨f, hfS, ⟨v0, hv0, hfv0⟩, hf⟩ := exists_f V hS hS' ((i : ℂ) + 1) hrel
  have hfρ : ∀ (w : x.W), ∀ v ∈ S', L (V.ρ w) (L f v) =
      nrm x.k x.P (-((i : ℂ) + 1)) w • L f (L (V.ρ w) v) := by
    intro w v hv
    show V.ρ w *ᵥ (f *ᵥ v) = _ • (f *ᵥ (V.ρ w *ᵥ v))
    rw [hf w v hv, smul_smul, nrm_mul, neg_add_cancel, nrm_z, one_smul]
  obtain ⟨D', hD', hc'⟩ := complemented_of_frobeniusSemisimple h S' hS'.1
  let π := S'.projection D' hc'
  have pl : ∀ v ∈ S', π v = v := fun v hv => Submodule.projection_apply_left hc' ⟨v, hv⟩
  have pr0 : ∀ v ∈ D', π v = 0 := fun v hv => Submodule.projection_apply_right hc' ⟨v, hv⟩
  have pm : ∀ v, π v ∈ S' := fun v => Submodule.projection_apply_mem hc' v
  have hπρ : ∀ (w : x.W) v, π (L (V.ρ w) v) = L (V.ρ w) (π v) := by
    intro w v
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc'.sup_eq_top.ge (Submodule.mem_top (x := v)))
    rw [map_add, map_add, map_add, pl _ (hS'.1 w a ha), pr0 _ (hD' w b hb), pl a ha, pr0 b hb, add_zero, add_zero]
  let g : ∀ j', ℕ → P j' →ₗ[ℂ] (Fin n → ℂ) := fun j' m =>
    if j' = l then (L V.N ^ (m + i) * L f * π) ∘ₗ (P j').subtype else 0
  have hg : ∀ j' m, j' < m → g j' m = 0 := by
    intro j' m hjm
    by_cases hj' : j' = l
    · simp only [g, if_pos hj']
      refine LinearMap.ext fun p => ?_
      show (L V.N ^ (m + i)) (L f (π p)) = 0
      exact J.zero (by omega) (hSj (hfS (π p)))
    · simp only [g, if_neg hj']
  obtain ⟨X, hX⟩ := J.define (N_pow V) g hg
  have hX' : ∀ m, ∀ p ∈ P l, X ((L V.N ^ m) p) = (L V.N ^ (m + i)) (L f (π p)) := fun m p hp => by
    have := hX l m ⟨p, hp⟩
    simp only [g, if_pos rfl] at this
    exact this
  have hX0 : ∀ j' m, j' ≠ l → ∀ p ∈ P j', X ((L V.N ^ m) p) = 0 := fun j' m hj' p hp => by
    have := hX j' m ⟨p, hp⟩
    simp only [g, if_neg hj'] at this
    exact this
  have XN : X * L V.N = L V.N * X := J.ext (N_pow V) fun j' m _ _ p hp => by
    show X (L V.N ((L V.N ^ m) p)) = L V.N (X ((L V.N ^ m) p))
    rw [← Module.End.mul_apply (L V.N), ← pow_succ']
    by_cases hj' : j' = l
    · rw [hj'] at hp
      rw [hX' _ p hp, hX' _ p hp, show m + 1 + i = (m + i) + 1 by ring, pow_succ', Module.End.mul_apply]
    · rw [hX0 _ _ hj' p hp, hX0 _ _ hj' p hp, map_zero]
  have XA : ∀ w : x.W, L (V.ρ w) * X = nrm x.k x.P (-1) w • (X * L (V.ρ w)) := fun w =>
    J.ext (N_pow V) fun j' m _ _ p hp => by
      show L (V.ρ w) (X ((L V.N ^ m) p)) = nrm x.k x.P (-1) w • X (L (V.ρ w) ((L V.N ^ m) p))
      rw [rel_ap (rel V w) m, map_smul]
      have hp2 : L (V.ρ w) p ∈ P j' := hP w j' p hp
      by_cases hj' : j' = l
      · rw [hj'] at hp hp2
        rw [hX' _ p hp, hX' _ _ hp2, rel_ap (rel V w) (m + i), hfρ w _ (pm p), ← hπρ, map_smul,
          smul_smul, smul_smul, nu_pow, nu_pow, nrm_mul, nrm_mul]
        congr 2
        push_cast
        ring
      · rw [hX0 _ _ hj' p hp, hX0 _ _ hj' _ hp2, map_zero, smul_zero, smul_zero]
  have Xne : X ≠ 0 := by
    intro h0
    have := hX' 0 v0 (hSl hv0)
    rw [pow_zero, Module.End.one_apply, zero_add, pl v0 hv0, h0, LinearMap.zero_apply] at this
    exact hfv0 (n_inj J (by omega) (hSj (hfS v0)) this.symm)
  obtain ⟨Zm, rfl⟩ := L_surj X
  have := hr Zm (fun w => L_inj (by rw [WeilDeligneTheory.P.L_mul, WeilDeligneTheory.P.L_smul, WeilDeligneTheory.P.L_mul]; exact XA w))
    (L_inj (by rw [WeilDeligneTheory.P.L_mul, WeilDeligneTheory.P.L_mul]; exact XN))
  exact Xne (by rw [this]; ext v i; simp)

end WeilDeligneDictionary.RegularParameters
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace WeilDeligneDictionary

theorem pReg : Flat → ParameterRegularIffUnlinked := by
  intro hF x M n V
  obtain ⟨hn, hV⟩ := hF x M
  have hss := ((hV n).1 V).1
  have hρ : ∀ w, (M.fl V).ρ (M.θ w) = V.ρ w := fun w => by simp [LocalFieldModel.fl]
  have key : Regular V ↔ RegularParameters.IsRegularWeilDeligne (M.fl V) := by
    constructor
    · intro h Z hZ hN
      refine h Z (fun w => ?_) hN
      have := hZ (M.θ w)
      rwa [hρ, hn] at this
    · intro h Z hZ hN
      refine h Z (fun w' => ?_) hN
      obtain ⟨w, rfl⟩ := M.θ.surjective w'
      rw [hρ, hn]
      exact hZ w
  rw [key]
  exact ⟨RegularParameters.of_isRegularWeilDeligne _ hss, RegularParameters.regular_of_fss_of_unlinked _ hss⟩

end WeilDeligneDictionary
end
end
section
open scoped Classical
open SymmetricPowerDeduction.Loc WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.UnlinkedAdjointLValue
variable {x : WeilDeligneTheory.Pt}

theorem weilF : T.Weil := WeilDeligneTheory.weil

theorem laws_locOf (x : WeilDeligneTheory.Pt) : (locOf x).Laws := LocalCoefficients.wlf.laws x

theorem eq_trivial_of_unramified_of_frobenius_eq_one {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible a) (e : a.1 (Phi x.k x.P) = 1) : a = trivialIrreducibleWeilCharacter x.k x.P := by
  obtain ⟨χ, -, h2⟩ := h.isB.hom
  apply Subtype.ext
  show a.1 = triv _
  rw [h2, triv]
  congr 1
  funext g
  have hv := IsUnramifiedIrreducible.val weilF x h g.2
  rw [e, one_zpow, h2, subgroupExtendByZero_of_mem₂ _ g.2] at hv
  exact hv

theorem unramified_trivial : IsUnramifiedIrreducible (trivialIrreducibleWeilCharacter x.k x.P) := fun _ hg => trivialIrreducibleWeilCharacter_apply ((weilF.le x).1 hg)

theorem mem_tensor_iff {a b e : IrrF x} : e ∈ (locOf x).ten a b ↔
    ∃ c ∈ boundedConstituents x.k x.P (a.1.1 * b.1.1), ∃ i ≤ min a.2 b.2, e = (c, a.2 + b.2 - 2 * i) := by
  show e ∈ (boundedConstituents x.k x.P (a.1.1 * b.1.1)).bind (fun c =>
    (Multiset.range (min a.2 b.2 + 1)).map fun i => (c, a.2 + b.2 - 2 * i)) ↔ _
  simp only [Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨c, hc, i, hi, rfl⟩; exact ⟨c, hc, i, hi, rfl⟩
  · rintro ⟨c, hc, i, hi, rfl⟩; exact ⟨c, hc, i, hi, rfl⟩

theorem tensor_comm_locOf (a b : IrrF x) : (locOf x).ten a b = (locOf x).ten b a := by
  show (boundedConstituents x.k x.P (a.1.1 * b.1.1)).bind (fun c =>
    (Multiset.range (min a.2 b.2 + 1)).map fun i => (c, a.2 + b.2 - 2 * i)) =
    (boundedConstituents x.k x.P (b.1.1 * a.1.1)).bind (fun c =>
    (Multiset.range (min b.2 a.2 + 1)).map fun i => (c, b.2 + a.2 - 2 * i))
  rw [mul_comm a.1.1, min_comm, add_comm a.2]

theorem locOf_ten_comm (a b : (locOf x).Irr) : (locOf x).ten a b = (locOf x).ten b a := tensor_comm_locOf a b

theorem one_dec (s s' : BoundedIrreducibleWeilCharacter x.k x.P) :
    trivialIrreducibleWeilCharacter x.k x.P ∈ boundedConstituents x.k x.P (s.1 * (mk0 x.k x.P fun g => s'.1 g⁻¹).1) ↔ s = s' := by
  have L := laws_locOf x
  have key : ∀ u : BoundedIrreducibleWeilCharacter x.k x.P, ∀ v : IrrF x,
      (trivialIrreducibleWeilCharacter x.k x.P, 0) ∈ (locOf x).ten ((u, 0) : IrrF x) v → v.2 = 0 →
      trivialIrreducibleWeilCharacter x.k x.P ∈ boundedConstituents x.k x.P (u.1 * v.1.1) := fun u v h _ => by
    obtain ⟨c, hc, i, -, e⟩ := mem_tensor_iff.1 h
    rw [show trivialIrreducibleWeilCharacter x.k x.P = c from congrArg Prod.fst e]; exact hc
  constructor
  · intro h
    have m : ((locOf x).one : IrrF x) ∈ (locOf x).ten ((s, 0) : IrrF x) ((locOf x).dual ((s', 0) : IrrF x)) :=
      mem_tensor_iff.2 ⟨_, h, 0, Nat.zero_le _, rfl⟩
    have m2 := L.frob _ _ _ m
    rw [locOf_ten_comm, L.oneTensor, Multiset.mem_singleton] at m2
    have m3 : ((s', 0) : IrrF x) = (s, 0) :=
      (L.dual_dual _).symm.trans ((congrArg (locOf x).dual m2).trans (L.dual_dual _))
    exact (congrArg Prod.fst m3).symm
  · rintro rfl
    have m := L.one_mem ((s, 0) : IrrF x)
    have e := tensor_comm_locOf ((locOf x).dual ((s, 0) : IrrF x)) ((s, 0) : IrrF x)
    exact key s _ (Eq.mp (congrArg (fun M => (locOf x).one ∈ M) e) m) rfl

theorem locOf_Linv_eq_zero_iff (a : IrrF x) (s : ℂ) (t : ℝ) (hs : s = t) :
    (locOf x).Linv a s = 0 ↔ a.1 = trivialIrreducibleWeilCharacter x.k x.P ∧ t + (a.2 : ℝ) / 2 = 0 := by
  have q1 : 1 < x.q := (weilF.phi x).2.2.1
  have e0 : s + (a.2 : ℂ) / 2 = ((t + (a.2 : ℝ) / 2 : ℝ) : ℂ) := by subst hs; push_cast; rfl
  show (if IsUnramifiedIrreducible a.1 then 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1) = 0 ↔ _
  rw [e0]
  generalize t + (a.2 : ℝ) / 2 = u
  constructor
  · intro h
    by_cases hu : IsUnramifiedIrreducible a.1
    · rw [if_pos hu, sub_eq_zero] at h
      have n1 := congrArg norm h
      rw [norm_mul, IsUnramifiedIrreducible.norm weilF x hu, one_mul, norm_one,
        Complex.norm_natCast_cpow_of_pos (by omega)] at n1
      have hu0 : u = 0 := by
        have l := congrArg Real.log n1
        rw [Real.log_one, Real.log_rpow (by exact_mod_cast (by omega : 0 < x.q))] at l
        have lq : 0 < Real.log (x.q : ℝ) := Real.log_pos (by exact_mod_cast q1)
        simp only [Complex.neg_re, Complex.ofReal_re] at l
        have := (mul_eq_zero.1 l.symm).resolve_right lq.ne'
        linarith
      subst hu0
      simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one] at h
      exact ⟨eq_trivial_of_unramified_of_frobenius_eq_one hu h.symm, rfl⟩
    · rw [if_neg hu] at h; exact absurd h one_ne_zero
  · rintro ⟨h, rfl⟩
    rw [h, if_pos unramified_trivial, trivialIrreducibleWeilCharacter_apply (weilF.phi x).1]
    simp

theorem prec_iff (a b : IrrF x × ℝ) : ZelevinskySegmentPrecedes (l := locOf x) a b ↔ a.1.1 = b.1.1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ a.1.2 + 1 ∧
    b.2 - (b.1.2 : ℝ) / 2 = a.2 - (a.1.2 : ℝ) / 2 + k ∧ a.1.2 + 1 < k + (b.1.2 + 1) := by
  show ((a.1.1, 0) : IrrF x) = (b.1.1, 0) ∧ (∃ k : ℕ, 1 ≤ k ∧ k ≤ a.1.2 + 1 ∧
    b.2 - (((b.1.2 + 1 : ℕ) : ℝ) - 1) / 2 = a.2 - (((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 + k ∧ a.1.2 + 1 < k + (b.1.2 + 1)) ↔ _
  simp only [Prod.mk.injEq, and_true, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem pair_zero (a b : IrrF x × ℝ) :
    (∃ e : IrrF x × ℝ, e.1 ∈ (locOf x).ten a.1 ((locOf x).dual b.1) ∧ e.2 = a.2 + -b.2 ∧
      (locOf x).Linv e.1 (1 + (e.2 : ℂ)) = 0) ↔ ZelevinskySegmentPrecedes (l := locOf x) a b := by
  rw [prec_iff]
  obtain ⟨⟨s, j⟩, y⟩ := a
  obtain ⟨⟨s', l⟩, z⟩ := b
  dsimp only
  constructor
  · rintro ⟨⟨e1, r⟩, he, rfl, h0⟩
    dsimp only at he h0 
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_tensor_iff.1 he
    have hi' : i ≤ min j l := hi
    rw [locOf_Linv_eq_zero_iff _ _ (1 + (y + -z)) (by push_cast; rfl)] at h0
    obtain ⟨rfl, ht⟩ := h0
    have hss := (one_dec s s').1 hc
    have hij : i ≤ j := hi'.trans (min_le_left _ _)
    have hil : i ≤ l := hi'.trans (min_le_right _ _)
    have cst : ((j + l - 2 * i : ℕ) : ℝ) = j + l - 2 * i := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    replace ht : 1 + (y + -z) + ((j + l - 2 * i : ℕ) : ℝ) / 2 = 0 := ht
    rw [cst] at ht
    refine ⟨hss, 1 + j - i, by omega, by omega, ?_, by omega⟩
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  · rintro ⟨rfl, k, k1, k2, hk, k3⟩
    have hi : 1 + j - k ≤ min j l := by
      show 1 + j - k ≤ min j l
      omega
    refine ⟨((trivialIrreducibleWeilCharacter x.k x.P, j + l - 2 * (1 + j - k)), y + -z),
      mem_tensor_iff.2 ⟨_, (one_dec s s).2 rfl, 1 + j - k, hi, rfl⟩, rfl, ?_⟩
    rw [locOf_Linv_eq_zero_iff _ _ (1 + (y + -z)) (by push_cast; rfl)]
    refine ⟨rfl, ?_⟩
    have cst : ((j + l - 2 * (1 + j - k) : ℕ) : ℝ) = j + l - 2 * (1 + j - k) := by
      have h1 : 2 * (1 + j - k) ≤ j + l := by omega
      have h2 : k ≤ 1 + j := by omega
      rw [Nat.cast_sub h1]; push_cast [Nat.cast_sub h2]; ring
    show 1 + (y + -z) + ((j + l - 2 * (1 + j - k) : ℕ) : ℝ) / 2 = 0
    rw [cst]; linarith

theorem lin_zero (ψ : (locOf x).Par) (s : ℂ) :
    ParameterLFactorInv ψ s = 0 ↔ ∃ e ∈ ψ, (locOf x).Linv e.1 (s + e.2) = 0 := by
  rw [ParameterLFactorInv, Multiset.prod_eq_zero_iff, Multiset.mem_map]

end WeilDeligneDictionary.UnlinkedAdjointLValue
namespace WeilDeligneDictionary
open UnlinkedAdjointLValue
theorem adjoint_lInverse_ne_zero_iff_unlinked : ∀ (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x),
    SymmetricPowerDeduction.Loc.ParameterLFactorInv (SymmetricPowerDeduction.Loc.tenP φ (SymmetricPowerDeduction.Loc.dualP φ)) 1 ≠ 0 ↔ SymmetricPowerDeduction.Loc.Unlinked φ := by
  intro x φ
  rw [ne_eq, lin_zero, not_iff_comm]
  simp only [Unlinked, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨a, ha, b, hb, p⟩
    obtain ⟨e, h1, h2, h3⟩ := (pair_zero a b).2 p
    refine ⟨e, mem_tensorParameter.2 ⟨a, ha, ((locOf x).dual b.1, -b.2), Multiset.mem_map.2 ⟨b, hb, rfl⟩, h1, h2⟩, h3⟩
  · rintro ⟨e, he, h3⟩
    obtain ⟨a, ha, b', hb', h1, h2⟩ := mem_tensorParameter.1 he
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hb'
    exact ⟨a, ha, b, hb, (pair_zero a b).1 ⟨e, h1, h2, h3⟩⟩
open LocalCorrespondence LocalCorrespondence.LF
theorem adjointLRegularAtOne_iff_regular : LocalCorrespondence.ModelNonempty → Flat → LocalCorrespondence.WeilDeligneParameterBijection → LocalCorrespondence.ParameterTensorCompat → LocalCorrespondence.WeilDeligneParameterDual → LocalCorrespondence.ParameterLFactorCompat → ParameterRegularIffUnlinked →
    ∀ (x : LocalCorrespondence.LF) n (V : LocalCorrespondence.WD x n), AdjointLRegularAtOne V ↔ Regular V := by
  intro dw fl pi pt pd pl pr x n V
  obtain ⟨M⟩ := dw x
  have L := UnlinkedAdjointLValue.laws_locOf M.pt
  have dV : parameterDim (M.par V) = n := ((fl x M).2 n).1 V |>.2.1
  obtain ⟨V', hV'⟩ := ((pi x M n).2 (dualP (M.par V))) (by rw [L.parameterDim_dualParameter, dV])
  obtain ⟨U, hU⟩ := ((pi x M (n * n)).2 (tenP (M.par V) (dualP (M.par V)))) (by rw [L.dim_tensorParameter, L.parameterDim_dualParameter, dV])
  have hΦ := (UnlinkedAdjointLValue.weilF.phi M.pt).1
  let Φ : x.W := M.θ.symm ⟨_, hΦ⟩
  have dΦ : deg Φ = -1 := by
    have := M.deg Φ
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this]; exact (UnlinkedAdjointLValue.weilF.phi M.pt).2.1
  rw [pr x M n V, ← adjoint_lInverse_ne_zero_iff_unlinked M.pt (M.par V)]
  constructor
  · intro h
    have h1 := h V' U Φ ((pd x M n V V').2 hV') ((pt x M n n (n * n) V V' U).2 (by rw [hU, hV']))
      dΦ
    rwa [pl x M _ U Φ 1 dΦ, hU] at h1
  · intro h V₁ U₁ Φ₁ a b c
    rw [pl x M _ U₁ Φ₁ 1 c, (pt x M n n (n * n) V V₁ U₁).1 b, (pd x M n V V₁).1 a]
    exact h
end WeilDeligneDictionary
end
end
section
namespace WeilDeligneDictionary
theorem mainOf (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (m : LocalCorrespondence.MOD) : Main := ⟨ops, fun a ε r h =>
  have d := LocalCorrespondence.Fin0.modelNonempty_holds
  have g := genIff S d m (pReg flat) a ε r h
  ⟨satake S d m Fin1.pUnr a ε r h, g, fun x n σ =>
    (g x n σ).trans (adjointLRegularAtOne_iff_regular d flat pIso Fin1.parameterTensorCompat_holds Fin1.pDual Fin1.pLE (pReg flat) x n _).symm⟩⟩
end WeilDeligneDictionary
end
section
namespace WeilDeligneDictionary
theorem main_of_supercuspidalCorrespondence (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Main := mainOf S (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists S)
theorem checksS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Checks := fun a ε r h => ⟨((main_of_supercuspidalCorrespondence S).2 a ε r h).1, ((main_of_supercuspidalCorrespondence S).2 a ε r h).2.1⟩
end WeilDeligneDictionary
end
