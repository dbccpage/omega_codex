import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer Matrix
open scoped BigOperators
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineContract
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {w : Pl E}

def ap (G : ℕ) : Fin N → ℤ := fun l => (G : ℤ) * (l : ℕ)

def ps (f : Fin N → ℤ) (i : ℕ) (h : i ≤ N) : ℤ := ∑ r : Fin i, f (Fin.castLE h r)

theorem mem_principalCongruence_of_norm_le {g : GL (Fin N) (Fv E w)} {m : ℕ} (h : g ∈ IntegralGLSubgroup w (Fin N))
    (h' : ∀ i j, ‖(g.val - 1) i j‖ ≤ (qv w)⁻¹ ^ m) : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m :=
  Subgroup.subset_closure ⟨h, h'⟩

theorem principalCongruence_le_integralGL₅ (m : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ IntegralGLSubgroup w (Fin N) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem conj_mem_principalCongruence₄ {k g : GL (Fin N) (Fv E w)} {m : ℕ} (hk : k ∈ IntegralGLSubgroup w (Fin N)) (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) :
    k * g * k⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine mem_principalCongruence_of_norm_le (mul_mem (mul_mem hk hx.1) (inv_mem hk)) fun i j => ?_
    have e : (k * x * k⁻¹).val - 1 = k.val * (x.val - 1) * (k⁻¹).val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul, ← Units.val_mul, Units.mul_inv]
    have hq : 0 ≤ (qv w)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (residueCard_pos₃ w).le) m
    rw [e, Matrix.mul_apply]
    refine norm_sum_le_of_le_local _ _ hq fun l _ => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 hk).2 l j)).trans ?_
    rw [Matrix.mul_apply]
    refine norm_sum_le_of_le_local _ _ hq fun o _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGLSubgroup.1 hk).1 i o)).trans (hx.2 o l)
  | one => simp
  | mul x y _ _ hx hy => simpa [mul_assoc] using mul_mem hx hy
  | inv x _ hx => simpa [mul_assoc] using inv_mem hx

theorem qv_inv_pow (m : ℕ) : (qv w)⁻¹ ^ m = qv w ^ (-(m : ℤ)) := by simp

theorem mem_principalCongruence_of_det_eq_one {u : GL (Fin N) (Fv E w)} {m : ℕ} (hd : u.val.det = 1)
    (h : ∀ i j, ‖(u.val - 1) i j‖ ≤ (qv w)⁻¹ ^ m) : u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := by
  have h1 : (qv w)⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.2 (residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (one_lt_residueCard₇ w).le)
  have hI : IsIntegralMatrix₃ w u.val := fun i j => by
    have := (IsIntegralMatrix₃.one (v := w)).add (fun a b => (h a b).trans h1) i j
    simpa using this
  exact mem_principalCongruence_of_norm_le (mem_integralGL_iff_norm_det.2 ⟨hI, by simp [hd]⟩) h

theorem prod_zpow_q {ι : Type} (s : Finset ι) (g : ι → ℤ) :
    ∏ i ∈ s, qv w ^ g i = qv w ^ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (residueCard_ne_zero₄ w)]

theorem sum_inj {i : ℕ} {ψ : Fin i → Fin N} (hψ : Function.Injective ψ) :
    (∑ r : Fin i, (r : ℕ)) ≤ ∑ r, (ψ r : ℕ) ∧
      ((∀ r, (ψ r : ℕ) < i) ∨ (∑ r : Fin i, (r : ℕ)) < ∑ r, (ψ r : ℕ)) := by
  let S := Finset.univ.image fun r => (ψ r : ℕ)
  have hi : Function.Injective fun r => (ψ r : ℕ) := fun a b h => hψ (Fin.ext h)
  have hS : S.card = i := by simp [S, Finset.card_image_of_injective _ hi]
  have e1 : ∑ r, (ψ r : ℕ) = ∑ l ∈ S, l := by
    rw [Finset.sum_image fun a _ b _ h => hi h]
  have e2 : ∑ r : Fin i, (r : ℕ) = ∑ l ∈ Finset.range i, l := (Finset.sum_range fun l => l).symm
  have a1 := Finset.sum_inter_add_sum_sdiff S (Finset.range i) (fun l => l)
  have a2 := Finset.sum_inter_add_sum_sdiff (Finset.range i) S (fun l => l)
  rw [Finset.inter_comm] at a2
  have hc := Finset.card_sdiff_comm (s := S) (t := Finset.range i) (by simp [hS])
  have b1 := (S \ Finset.range i).card_nsmul_le_sum (fun l => l) i fun l hl => by
    simp at hl; exact hl.2
  have b2 := (Finset.range i \ S).sum_le_card_nsmul (fun l => l + 1) i fun l hl => by
    simp at hl; exact hl.1
  simp only [Finset.sum_add_distrib, smul_eq_mul, Finset.sum_const, mul_one] at b1 b2
  rw [hc] at b1
  refine ⟨by omega, ?_⟩
  by_cases h0 : (Finset.range i \ S).card = 0
  · left; intro r
    have : S \ Finset.range i = ∅ := Finset.card_eq_zero.1 (hc.trans h0)
    have := (Finset.sdiff_eq_empty_iff_subset.1 this) (Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩)
    simpa using this
  · right; omega

theorem det_mul_expand {i : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin i) (Fin N) R) (B : Matrix (Fin N) (Fin i) R) :
    (A * B).det = ∑ ψ : Fin i → Fin N, (∏ r, A r (ψ r)) * (B.submatrix ψ id).det := by
  have e : (A * B) = fun r => ∑ l, A r l • (B l) := by
    funext r; funext c; simp [Matrix.mul_apply]
  show (detRowAlternating (R := R) (n := Fin i)).toMultilinearMap (A * B) = _
  rw [e, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem minor_bound {G : ℕ} (hG : 1 ≤ G) {i : ℕ} (hi : i ≤ N) {Q K : Matrix (Fin N) (Fin N) (Fv E w)}
    (hQ : IsIntegralMatrix₃ w Q) (hK : IsIntegralMatrix₃ w K) {c : ℤ}
    (h : ‖((Q * (tμ N w (ap G)).val * K).submatrix (Fin.castLE hi) (Fin.castLE hi)).det‖ = qv w ^ (-c)) :
    ps (ap G) i hi ≤ c ∧ (c = ps (ap G) i hi → ‖(K.submatrix (Fin.castLE hi) (Fin.castLE hi)).det‖ = 1) := by
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, det_mul_expand] at h
  obtain ⟨ψ, -, hψ⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
    (Finset.univ_nonempty_iff.2 ⟨Fin.castLE hi⟩)
    (fun ψ : Fin i → Fin N => (∏ r, (Q * (tμ N w (ap G)).val).submatrix (Fin.castLE hi) id r (ψ r)) *
      ((K.submatrix id (Fin.castLE hi)).submatrix ψ id).det)
  rw [h, Matrix.submatrix_submatrix] at hψ
  simp only [Function.id_comp, Function.comp_id] at hψ
  have hB : IsIntegralMatrix₃ w (K.submatrix ψ (Fin.castLE hi)) := fun a b => hK _ _
  have hinj : Function.Injective ψ := by
    by_contra hn
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨a, b, hab, hne⟩ := hn
    have : (K.submatrix ψ (Fin.castLE hi)).det = 0 := Matrix.det_zero_of_row_eq hne (by funext c; simp [hab])
    rw [this, mul_zero, norm_zero] at hψ
    exact absurd hψ (not_le.2 (zpow_pos (residueCard_pos₃ w) _))
  have hp : ‖∏ r, (Q * (tμ N w (ap G)).val).submatrix (Fin.castLE hi) id r (ψ r)‖ ≤
      qv w ^ (-∑ r, ap G (ψ r)) := by
    rw [norm_prod, ← Finset.sum_neg_distrib, ← prod_zpow_q]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
    rw [Matrix.submatrix_apply, id_eq, tμ, diagonalGL_val, Matrix.mul_diagonal, norm_mul, norm_unif_zpow]
    exact mul_le_of_le_one_left (zpow_pos (residueCard_pos₃ w) _).le (hQ _ _)
  rw [norm_mul] at hψ
  have h3 := hψ.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have h4 := (zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ w)).1
    (h3.trans (mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ w) _).le hB.det))
  have e1 : ∑ r, ap G (ψ r) = (G : ℤ) * ((∑ r, (ψ r : ℕ) : ℕ) : ℤ) := by
    simp [ap, Finset.mul_sum]
  have e2 : ps (ap G) i hi = (G : ℤ) * ((∑ r : Fin i, (r : ℕ) : ℕ) : ℤ) := by
    simp [ps, ap, Finset.mul_sum]
  obtain ⟨s1, s2⟩ := sum_inj hinj
  have s1' := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 s1) (Int.natCast_nonneg G)
  refine ⟨by omega, fun hc => ?_⟩
  rcases s2 with s2 | s2
  · have e3 : ∑ r, ap G (ψ r) = c := le_antisymm (by omega) (by omega)
    have h5 : 1 ≤ ‖(K.submatrix ψ (Fin.castLE hi)).det‖ := by
      rw [e3] at h3
      exact (le_mul_iff_one_le_right (zpow_pos (residueCard_pos₃ w) _)).1 h3
    let σ : Fin i → Fin i := fun r => ⟨ψ r, s2 r⟩
    have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 fun a b hab => hinj (Fin.ext (congrArg Fin.val hab :))
    have e4 : K.submatrix ψ (Fin.castLE hi) =
        (K.submatrix (Fin.castLE hi) (Fin.castLE hi)).submatrix (Equiv.ofBijective σ hσ) id := by
      ext a b; rfl
    rw [e4, Matrix.det_permute, norm_mul] at h5
    refine le_antisymm (IsIntegralMatrix₃.det fun a b => hK _ _) ?_
    refine h5.trans (le_of_eq ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective σ hσ)) with e | e <;> simp [e]
  · have := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.2 s2) (show (0 : ℤ) < G by omega)
    omega

theorem iwasawa_decomposition_bounds {G r H : ℕ} (hG : 1 ≤ G) (hH : G * N + r ≤ H) {k : GL (Fin N) (Fv E w)} (hk : k ∈ IntegralGLSubgroup w (Fin N)) :
    ∃ f : Fin N → ℤ, Monotone (f + ap H) ∧
      (∃ k1 ∈ IntegralGLSubgroup w (Fin N), ∃ j ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r, tμ N w (ap G) * k * tμ N w (ap H) = k1 * tμ N w (f + ap H) * j) ∧
      (∀ i hi, ps (ap G) i hi ≤ ps f i hi) ∧ ∑ l, f l = ∑ l : Fin N, ap G l ∧
      (f = ap G → ∀ i hi, ‖(k.val.submatrix (Fin.castLE (n := i) hi) (Fin.castLE hi)).det‖ = 1) := by
  obtain ⟨u0, μ, k0, hk0, hu0, e0⟩ := iwasawa_GL (tμ N w (ap G) * k)⁻¹
  let u := u0⁻¹
  have hu : UniT u := hu0.inv
  let f : Fin N → ℤ := -μ
  have e : k0 * (tμ N w (ap G) * k) = tμ N w f * u := by
    rw [← inv_inv (tμ N w (ap G) * k), e0, tμ_neg]; simp only [u]; group
  have hA : IsIntegralMatrix₃ w (tμ N w f * u).val := by
    rw [← e, Units.val_mul, Units.val_mul]
    refine (mem_integralGLSubgroup.1 hk0).1.mul (IsIntegralMatrix₃.mul (fun a b => ?_) (mem_integralGLSubgroup.1 hk).1)
    rw [tμ, diagonalGL_val, diagonal_apply]
    split_ifs
    · rw [norm_unif_zpow]; exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ w).le (by simp only [ap]; exact neg_nonpos.2 (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    · simp
  have hAe : ∀ a b, ‖(tμ N w f * u).val a b‖ = qv w ^ (-f a) * ‖u.val a b‖ := fun a b => by
    rw [Units.val_mul, tμ, diagonalGL_val, diagonal_mul, norm_mul, norm_unif_zpow]
  have hud : ∀ a, u.val a a = 1 := fun a => by rw [hu a a le_rfl, one_apply_eq]
  have hf0 : ∀ a, 0 ≤ f a := fun a => by
    have := hA a a
    rw [hAe, hud, norm_one, mul_one, zpow_le_one_iff_right₀ (one_lt_residueCard₇ w)] at this
    omega
  have hfN : ∀ a, f a ≤ ((G * N : ℕ) : ℤ) := fun a => by
    have h1 : ∀ x y, ‖((tμ N w (ap G) * k)⁻¹).val x y‖ ≤ qv w ^ ((G * N : ℕ) : ℤ) := fun x y => by
      rw [_root_.mul_inv_rev, ← tμ_neg, Units.val_mul, tμ, diagonalGL_val, mul_diagonal, norm_mul, norm_unif_zpow]
      refine (mul_le_of_le_one_left (zpow_pos (residueCard_pos₃ w) _).le ((mem_integralGLSubgroup.1 hk).2 x y)).trans
        (zpow_le_zpow_right₀ (one_lt_residueCard₇ w).le ?_)
      have : G * (y : ℕ) ≤ G * N := Nat.mul_le_mul_left _ y.2.le
      simp only [ap, Pi.neg_apply, neg_neg]; exact_mod_cast this
    have h2 : (tμ N w f * u)⁻¹ = (tμ N w (ap G) * k)⁻¹ * k0⁻¹ := by rw [← e, _root_.mul_inv_rev]
    have h3 : ‖((tμ N w f * u)⁻¹).val a a‖ ≤ qv w ^ ((G * N : ℕ) : ℤ) := by
      rw [h2, Units.val_mul, Matrix.mul_apply]
      refine norm_sum_le_of_le_local _ _ (zpow_pos (residueCard_pos₃ w) _).le fun l _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 hk0).2 l a)).trans (h1 a l)
    rw [_root_.mul_inv_rev, ← tμ_neg, Units.val_mul, tμ, diagonalGL_val, mul_diagonal, norm_mul, norm_unif_zpow,
      hu.inv a a le_rfl, one_apply_eq, norm_one, one_mul, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ w)] at h3
    simp only [Pi.neg_apply] at h3; omega
  have hmono : Monotone (f + ap H) := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hab
    · rfl
    have h1 : H * (a : ℕ) + H ≤ H * (b : ℕ) :=
      (Nat.mul_succ H a).symm.le.trans (Nat.mul_le_mul_left H hab)
    have h2 := hf0 b
    have h3 := hfN a
    simp only [Pi.add_apply, ap]
    have : ((H * (a : ℕ) + H : ℕ) : ℤ) ≤ ((H * (b : ℕ) : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at this h3
    have : ((G * N + r : ℕ) : ℤ) ≤ H := by exact_mod_cast hH
    push_cast at this
    omega
  have hj : (tμ N w (ap H))⁻¹ * u * tμ N w (ap H) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r := by
    have h' := norm_tμ_conj (v := w) (-ap H) u
    rw [tμ_neg, inv_inv] at h'
    refine mem_principalCongruence_of_det_eq_one ?_ fun a b => ?_
    · rw [Units.val_mul, Units.val_mul, det_mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mul, hu.det]
    · rcases le_or_gt b a with hba | hab
      · have : ((tμ N w (ap H))⁻¹ * u * tμ N w (ap H)).val a b = (1 : Matrix (Fin N) (Fin N) _) a b := by
          have := (hu.conj_diagonalGL (fun l => unif w ^ (-ap H : Fin N → ℤ) l)) a b hba
          rw [← tμ, tμ_neg, inv_inv] at this; exact this
        rw [Matrix.sub_apply, this, sub_self, norm_zero]
        exact pow_nonneg (inv_nonneg.2 (residueCard_pos₃ w).le) _
      · rw [Matrix.sub_apply, one_apply_ne hab.ne, sub_zero, h', qv_inv_pow]
        have h1 := hA a b
        rw [hAe] at h1
        have h2 : ‖u.val a b‖ ≤ qv w ^ f a := by
          rwa [_root_.zpow_neg, inv_mul_le_iff₀ (zpow_pos (residueCard_pos₃ w) _), mul_one] at h1
        refine (mul_le_mul_of_nonneg_left h2 (zpow_pos (residueCard_pos₃ w) _).le).trans ?_
        rw [← zpow_add₀ (residueCard_ne_zero₄ w)]
        refine zpow_le_zpow_right₀ (one_lt_residueCard₇ w).le ?_
        have h3 : H * (a : ℕ) + H ≤ H * (b : ℕ) :=
          (Nat.mul_succ H a).symm.le.trans (Nat.mul_le_mul_left H hab)
        have : ((H * (a : ℕ) + H : ℕ) : ℤ) ≤ ((H * (b : ℕ) : ℕ) : ℤ) := by exact_mod_cast h3
        have h5 := hfN a
        have h6 : ((G * N + r : ℕ) : ℤ) ≤ H := by exact_mod_cast hH
        simp only [Pi.neg_apply, ap]
        push_cast at this h5 h6
        omega
  have hmin : ∀ i (hi : i ≤ N),
      ‖((k0.val * (tμ N w (ap G)).val * k.val).submatrix (Fin.castLE hi) (Fin.castLE hi)).det‖ =
        qv w ^ (-ps f i hi) := fun i hi => by
    rw [Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, e, det_of_upperTriangular, norm_prod, ps,
      ← Finset.sum_neg_distrib, ← prod_zpow_q]
    · exact Finset.prod_congr rfl fun a _ => by rw [submatrix_apply, hAe, hud, norm_one, mul_one]
    · intro a b hab
      rw [submatrix_apply, Units.val_mul, tμ, diagonalGL_val, diagonal_mul,
        hu (Fin.castLE hi a) (Fin.castLE hi b) ((Fin.castLE_le_castLE_iff hi).2 hab.le), one_apply_ne, mul_zero]
      exact fun h => hab.ne' (Fin.castLE_injective _ h)
  have key := fun i hi => minor_bound hG hi (mem_integralGLSubgroup.1 hk0).1 (mem_integralGLSubgroup.1 hk).1 (hmin i hi)
  refine ⟨f, hmono, ⟨k0⁻¹, inv_mem hk0, _, hj, ?_⟩, fun i hi => (key i hi).1, ?_,
    fun hf i hi => (key i hi).2 (by rw [hf])⟩
  · have e' : tμ N w (ap G) * k = k0⁻¹ * (tμ N w f * u) := by rw [← e, inv_mul_cancel_left]
    rw [e', tμ_add]; group
  · have := congrArg (fun g : GL (Fin N) (Fv E w) => ‖g.val.det‖) e
    simp only [Units.val_mul, det_mul, norm_mul, norm_det_K hk0, norm_det_K hk, norm_det_tμ, hu.det, norm_one,
      one_mul, mul_one] at this
    have h2 := zpow_right_injective₀ (residueCard_pos₃ w) (one_lt_residueCard₇ w).ne' this
    simp only [neg_inj] at h2
    exact h2.symm

end ArtinAllFieldsLemmas.JO3_d11_LineContract
