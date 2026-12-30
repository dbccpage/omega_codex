import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.RotationCommutant
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CommutantCriterion
open Matrix Function
open LanglandsGroupTheory.Forms (tensorPower)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted Ten
namespace OrthStep
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {ρ : Param Γ n} {χ : Γ → ℂ}

theorem tr_eq (o : Orth ρ χ) (g) : (ρ g).valᵀ = χ g • (ρ g).valᴴ := by
  have u : (ρ g).valᴴ * (ρ g).val = 1 := (ρ g).2.1
  rw [← one_mul (ρ g).valᵀ, ← u, mul_assoc, o g]; simp

def mat : ((Fin 2 → Fin n) → ℂ) →ₗ[ℂ] ComplexSquareMatrix₅ n where
  toFun v := of fun i j => v ![i, j]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mat_apply (v : (Fin 2 → Fin n) → ℂ) (i j) : mat v i j = v ![i, j] := rfl
theorem mat_tensorPower_two_mulVec (U : ComplexSquareMatrix₅ n) (v) : mat (tensorPower 2 U *ᵥ v) = U * mat v * Uᵀ := by
  ext i j
  show ∑ s, _ = _
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [tensorPower_apply, mat_apply]; ring
theorem mat_skew {Y : ComplexSquareMatrix₅ n} (h : Yᵀ = -Y) : mat (proj false 2 n *ᵥ fun s => Y (s 0) (s 1)) = Y := by
  have : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  ext i j
  have e : Y j i = -Y i j := congrFun₂ h i j
  rw [proj_eq, this, Finset.sum_pair (by decide)]
  simp [mat_apply, smul_mulVec, add_mulVec, neg_mulVec, slot_mulVec, sg, e]; ring

theorem skew (c : St_char) (o : Orth ρ χ) (i2 : Irred (pw false 2 ρ)) {𝔤 : Submodule ℂ (ComplexSquareMatrix₅ n)} (st : Stable ρ 𝔤) (h : ∃ X ∈ 𝔤, X ≠ 0 ∧ Xᵀ = -X) (Y : ComplexSquareMatrix₅ n) (hY : Yᵀ = -Y) : Y ∈ 𝔤 := by
  obtain ⟨e, σ, V, -, v, t, w⟩ := exists_param_range_proj false 2 ρ
  have k := (c Γ).schur e σ
  have f : ∀ {Y : ComplexSquareMatrix₅ n}, Yᵀ = -Y → mat (V *ᵥ Vᴴ *ᵥ fun s => Y (s 0) (s 1)) = Y := fun h => by rw [mulVec_mulVec, v, mat_skew h]
  rcases (k.2 (k.1.1 (t ▸ i2))).2 (𝔤.comap (mat.comp V.mulVecLin)) fun g x hx => by
    show mat (V *ᵥ _) ∈ 𝔤
    rw [mulVec_mulVec, ← (w g).1, ← mulVec_mulVec, mat_tensorPower_two_mulVec, tr_eq o, Matrix.mul_smul]
    exact 𝔤.smul_mem _ (st g _ hx) with a | a
  · obtain ⟨X, m, z, s⟩ := h
    have := (Submodule.eq_bot_iff _).1 a _ (show mat (V *ᵥ _) ∈ 𝔤 from (f s).symm ▸ m)
    exact absurd (by rw [← f s, this]; simp) z
  · exact f hY ▸ (Submodule.eq_top_iff'.1 a _ : mat (V *ᵥ _) ∈ 𝔤)
end OrthStep
open OrthStep

theorem s_orth (c : St_char) (t : St_tensor) (l : St_lie) (f : St_form) : St_orth := fun Γ _ _ n ρ hn χ k o mv i2 k0 kn ne => by
  obtain ⟨𝔤, -, st, cm, sk⟩ := l Γ n ρ hn mv k
  have cr : ∀ A, CommSign ρ A → ∀ i j, Commute A (rot k i j) := fun A h i j => cm _ (skew c o i2 st (sk χ o) _ (by simp [transpose_single])) A h
  refine ((t.2 Γ n ρ hn false k).2).2 ⟨fun _ => kn.le, fun A hA => ?_⟩
  have hB : Comm ρ (proj false k n * A * proj false k n) := fun g => ((commute_proj_tensorPower _).mul_left (hA g)).mul_left (commute_proj_tensorPower _)
  have bl : proj false k n * (proj false k n * A * proj false k n) = proj false k n * A * proj false k n := by rw [← mul_assoc, ← mul_assoc, proj_proj]
  have br : proj false k n * A * proj false k n * proj false k n = proj false k n * A * proj false k n := by rw [mul_assoc, proj_proj]
  generalize proj false k n * A * proj false k n = B at hB bl br
  have cB := cr B fun g => ⟨1, one_pow 2, by rw [one_smul, (hB g).eq]⟩
  have key : ∀ (D : TensorPowerOperator k n) u, Injective u → proj false k n * D = D → D * proj false k n = D → (∀ i j, Commute D (rot k i j)) →
      (∀ s, Injective s → Set.range s = (Set.range u)ᶜ → D s u = 0) → ∃ x : ℂ, D = x • proj false k n := fun D u hu a b d e => by
    refine ⟨D u u * k.factorial, sub_eq_zero.1 (core (by rw [mul_sub, a, Matrix.mul_smul, proj_proj]) (by rw [sub_mul, b, Matrix.smul_mul, proj_proj])
      (fun i j => (d i j).sub_left ((proj_der _).smul_left _)) k0 kn hu (by simp [proj_inj hu, k.factorial_ne_zero]) fun s hs h => ?_)⟩
    have : proj false k n s u = 0 := by
      rw [proj_apply, Finset.sum_eq_zero, mul_zero]
      exact fun σ _ => ite_eq_right fun q => h.subset ⟨⟨0, k0⟩, rfl⟩ ⟨σ _, (congrFun q _).symm⟩
    simp [this, e s hs h]
  by_cases h : k + k = n
  swap
  · refine key B _ (Fin.castLE_injective kn.le) bl br cB fun s hs e => absurd ?_ h
    have := Set.ncard_add_ncard_compl (Set.range (Fin.castLE kn.le))
    rw [← e, Set.ncard_range_of_injective hs, Set.ncard_range_of_injective (Fin.castLE_injective _)] at this
    simpa using this
  subst h
  obtain ⟨g, hg⟩ := not_forall.1 fun d => ne ⟨two_mul k, d⟩
  obtain ⟨hp, ht⟩ := f.1 k
  have H : ∀ g, χ g ^ k • (tensorPower k (ρ g).val * hodge k) = (ρ g).val.det • (hodge k * tensorPower k (ρ g).val) := fun g => by
    have u : (ρ g).valᴴ * (ρ g).val = 1 := (ρ g).2.1
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← ht, mul_assoc, tensorPower_transpose, ← map_mul, tr_eq o, Matrix.smul_mul (χ g), u, tensorPower_smul₂, map_one]; simp
  have cH := cr (hodge k) fun g => by
    have d := congrArg det (o g)
    rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin, pow_add] at d
    have z : χ g ^ k ≠ 0 := fun z => by
      rw [z, zero_mul, mul_self_eq_zero] at d
      simpa [d] using congrArg det (show (ρ g).valᴴ * (ρ g).val = 1 from (ρ g).2.1)
    exact ⟨(χ g ^ k)⁻¹ * (ρ g).val.det, by rw [mul_pow, pow_two (det _), d]; field_simp, by rw [mul_smul, ← H, inv_smul_smul₀ z]⟩
  have hl : proj false k _ * hodge k = hodge k := by rw [← hp, ← mul_assoc, ← mul_assoc, proj_proj]
  have hr : hodge k * proj false k _ = hodge k := by rw [← hp, mul_assoc, proj_proj]
  have h1 : hodge k (Fin.castAdd k) (Fin.natAdd k) = 1 := by
    rw [hodge, of_apply, show Fin.append (Fin.castAdd k) (Fin.natAdd k) = id from Fin.append_castAdd_natAdd (f := id)]; simp
  generalize hy : B (Fin.castAdd k) (Fin.natAdd k) = y
  have dl : proj false k _ * (B - y • hodge k) = B - y • hodge k := by rw [mul_sub, bl, Matrix.mul_smul, hl]
  obtain ⟨x, hx⟩ := key (B - y • hodge k) _ (Fin.natAdd_injective k k) dl (by rw [sub_mul, br, Matrix.smul_mul, hr]) (fun i j => (cB i j).sub_left ((cH i j).smul_left _)) fun s hs e => by
    obtain ⟨σ, rfl⟩ := reorder (t := Fin.castAdd k) hs fun z hz => by
      induction z using Fin.addCases with
      | left a => exact ⟨a, rfl⟩
      | right a => exact absurd ⟨a, rfl⟩ (e.subset hz)
    rw [← dl, proj_mul_comp, dl]; simp [hy, h1]
  refine ⟨x, ?_⟩
  by_cases y0 : y = 0
  · simpa [y0] using hx
  have cm : Commute (y • hodge k) (tensorPower k (ρ g).val) := by
    rw [← sub_sub_cancel B (y • hodge k), hx]; exact (hB g).sub_left ((commute_proj_tensorPower _).smul_left _)
  have H := H g
  rw [← ((Commute.smul_left_iff₀ y0).1 cm).eq, ← Matrix.smul_mul, ← Matrix.smul_mul, (Unitary.isUnit_coe (U := ⟨_, tensorPower_mem_unitaryGroup (ρ g).2⟩)).mul_left_inj] at H
  exact absurd (by simpa [h1] using (congrFun₂ H (Fin.castAdd k) (Fin.natAdd k)).symm) hg
end GeneralLinearForms.Cuspidal
