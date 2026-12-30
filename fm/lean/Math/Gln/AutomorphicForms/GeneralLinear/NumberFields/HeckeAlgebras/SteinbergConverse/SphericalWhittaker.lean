import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.ShintaniRecursionProof
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def ps (v : Pl k) : AddChar (v.adicCompletion k) ℂ where
  toFun x := psi (ev v x)
  map_zero_eq_one' := by simpa [Proofs₂.RankinSelbergLevelCutoff.pc] using Proofs₂.RankinSelbergLevelCutoff.localChar_zero (u := v) adelic_analysis_basis_statement adelic_analysis_additive_character 1
  map_add_eq_mul' x y := by rw [Proofs₂.RankinSelbergLevelCutoff.ev_add adelic_analysis_basis_statement, (adelic_analysis_additive_character k).1]

lemma ps_dual (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (x : v.adicCompletion k) : (∀ u, ‖u‖ ≤ 1 → ps v (u * x) = 1) ↔ ‖x‖ ≤ 1 := by
  have := Proofs₂.LocalHeckeEigenvalue₂.dif_iff adelic_analysis_basis_statement adelic_analysis_aux_one hU x
  simp only [map_one, one_mul, mul_comm x] at this
  exact this

lemma one_lt_q (v : Pl k) : 1 < q v := lt_of_lt_of_le (by norm_num) ((numberFieldPlaces_residueCard_holds k).1 v)

variable {ϖ : (v.adicCompletion k)ˣ}
lemma norm_unif (h : Unif v ϖ) (l : ℤ) : ‖(ϖ ^ l).val‖ = q v ^ (-l) := (((adelic_analysis_basis_statement k).nrm v _).2.1 l).1 (v_zpow h l)

lemma ps_int (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) : ∀ x ∈ v.adicCompletionIntegers k, ps v x = 1 := fun x m => by
  simpa using (ps_dual hU 1).2 (by simp) x (((adelic_analysis_basis_statement k).nrm v _).1.2 m)

lemma ps_ne (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (h : Unif v ϖ) : ∃ x ∈ v.adicCompletionIntegers k, ps v (x / ϖ) ≠ 1 := by
  by_contra! e
  have := (ps_dual hU (ϖ ^ (-1 : ℤ)).val).1 fun u hu => by
    simpa [div_eq_mul_inv] using e u (((adelic_analysis_basis_statement k).nrm v _).1.1 hu)
  rw [norm_unif h, neg_neg, zpow_one] at this
  exact this.not_gt (one_lt_q v)

variable {W : AdicGeneralLinear v n → ℂ}
lemma isLocalWhittakerFunction_hecke (w : IsLocalWhittakerFunction v W) (t : AdicGeneralLinear v n) : IsLocalWhittakerFunction v (hk v (.id _) t W) := fun y g hy => by
  simp only [hk, MonoidHom.id_apply, mul_assoc, w y _ hy, mul_finsum_mem]

lemma hecke_mul_maximalCompact (f : ∀ x ∈ KO v n, ∀ g, W (g * x) = W g) (t : AdicGeneralLinear v n) : ∀ x ∈ KO v n, ∀ g, hk v (.id _) t W (g * x) = hk v (.id _) t W g := fun x m g => by
  refine finsum_mem_eq_of_bijOn ((⟨x, m⟩ : KO v n) • ·) ⟨fun c hc => MulAction.mem_orbit_of_mem_orbit _ hc, (MulAction.injective _).injOn, fun c hc =>
    ⟨_, MulAction.mem_orbit_of_mem_orbit (⟨x, m⟩ : KO v n)⁻¹ hc, smul_inv_smul _ _⟩⟩ fun c _ => ?_
  obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (x * c.out)
  have : (⟨x, m⟩ : KO v n) • c = ((x * c.out : AdicGeneralLinear v n) : _ ⧸ KO v n) := (MulAction.Quotient.mk_smul_out (KO v n) x c).symm
  simp only [MonoidHom.id_apply]
  rw [this, e, ← mul_assoc, f _ κ.2, mul_assoc]

lemma hecke_whittaker_torus_sum (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (hϖ : Unif v ϖ) (hW : IsLocalWhittakerFunction v W) (hK : ∀ x ∈ KO v n, ∀ g, W (g * x) = W g) {i : ℕ} (hi : i ≤ n)
    {l : Fin n → ℤ} (hl : Antitone l) : hk v (.id _) (blockScalarDiagonal i ϖ) W (dg fun j => ϖ ^ l j) = √(q v) ^ (i * (n - i)) *
      ∑ I ∈ Finset.powersetCard i Finset.univ, (√(q v) : ℂ) ^ twoRhoPairing (fun j => if j ∈ I then 1 else 0) *
        W (dg fun j => ϖ ^ (l j + if j ∈ I then 1 else 0)) := by
  obtain ⟨U, hU', hbij⟩ := symmetric_functions_aux_one k v n i ϖ hϖ hi
  set Q : ℂ := ((√(q v) : ℝ) : ℂ) with hQ
  have hq0 : (0 : ℝ) < q v := one_pos.trans (one_lt_q v)
  have hQ0 : Q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
  have hQ2 : Q ^ 2 = ((q v : ℝ) : ℂ) := by rw [hQ, ← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
  let D : Finset (Fin n) → AdicGeneralLinear v n := fun I => dg fun j => if j ∈ I then ϖ else 1
  have hTD : ∀ I, (dg fun j => ϖ ^ l j) * D I = dg fun j => ϖ ^ (l j + if j ∈ I then 1 else 0) := fun I => by
    simp only [D]
    rw [← diagonalUnits_mul₆]
    congr 1
    funext j
    simp only [Pi.mul_apply]
    split_ifs
    · rw [_root_.zpow_add_one]
    · rw [add_zero, mul_one]
  let r : Finset (Finset (Fin n) × AdicGeneralLinear v n) := ((Finset.powersetCard i Finset.univ) ×ˢ (Finset.univ.biUnion U)).filter fun x => x.2 ∈ U x.1
  have hr : ∀ p : Finset (Fin n) × AdicGeneralLinear v n, p ∈ r ↔ p.1 ∈ Finset.powersetCard i Finset.univ ∧ p.2 ∈ U p.1 := fun p => by
    simp only [r, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p.1, h.2⟩, h.2⟩⟩
  have hS : {x : Finset (Fin n) × AdicGeneralLinear v n | x.1.card = i ∧ x.2 ∈ U x.1} = ↑r := by
    ext p
    simp [hr, Finset.mem_powersetCard]
  rw [hk, ← finsum_mem_eq_of_bijOn _ hbij (f := fun x => W ((dg fun j => ϖ ^ l j) * (x.2 * D x.1))), hS, finsum_mem_coe_finset,
    Finset.sum_finset_product r _ _ hr, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.sum_congr rfl fun u hu => (W_int (ps v) W hϖ (ps_int hU) hW l hl ((hU' I).2 u hu).2 ((hU' I).2 u hu).1 (D I)),
      Finset.sum_const, nsmul_eq_mul, hTD, ← mul_assoc]
    congr 1
    have e := comb I
    rw [(Finset.mem_powersetCard.1 hI).2] at e
    rw [← Complex.ofReal_natCast, (hU' I).1, Complex.ofReal_pow, ← hQ2, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_add₀ hQ0]
    congr 1
    push_cast [Nat.cast_sub hi]
    exact e
  · intro x _
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (x.2 * D x.1)
    show W (_ * (x.2 * D x.1)) = W (_ * (((x.2 * D x.1 : AdicGeneralLinear v n) : _ ⧸ KO v n)).out)
    rw [hκ, ← mul_assoc _ (x.2 * D x.1) (κ : AdicGeneralLinear v n), hK _ κ.2]

lemma lastRow_eq_row_last {R : Type} [CommRing R] (g : GL (Fin (n + 1)) R) : lastRow₄ g = g.val (Fin.last n) := by
  rw [lastRow₄, lastEntry, Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro b _ e
    exact if_neg fun h => e (Fin.ext (by simpa using h))
  · simp

lemma norm_row {x : AdicGeneralLinear v n} (m : x ∈ KO v n) (a : Fin n) : ‖x.val a‖ = 1 := by
  have := ((adelicAnalysis_aux_three_holds k n).ko v x).1 m
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => (this a b).1) ?_
  have e : ∑ b, x.val a b * x.inv b a = 1 := by rw [← mul_apply, x.val_inv, one_apply_eq]
  rw [← norm_one (α := v.adicCompletion k), ← e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (this b a).2).trans (norm_le_pi_norm _ b)

lemma norm_lastRow_iwasawa {y x : AdicGeneralLinear v (n + 1)} (hy : Uni y) (m : x ∈ KO v (n + 1)) (t) : ‖lastRow₄ (y * dg t * x)‖ = ‖(t (Fin.last n)).val‖ := by
  have : lastRow₄ (y * dg t * x) = (t (Fin.last n)).val • x.val (Fin.last n) := by
    ext b
    rw [lastRow_eq_row_last, Units.val_mul, Units.val_mul, mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [dg, hy _ _ le_rfl]
    · intro c _ e
      simp [dg, hy _ c (Fin.le_last c), e.symm]
    · simp
  rw [this, norm_smul, norm_row m, mul_one]

lemma eq1 (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) {W : AdicGeneralLinear v (n + 1) → ℂ} (hW : IsLocalWhittakerFunction v W) (hK : ∀ x ∈ KO v (n + 1), ∀ g, W (g * x) = W g) {a : Multiset ℂ}
    (P : ∀ ϖ, Unif v ϖ → ∀ i, ∀ l : Fin (n + 1) → ℤ, 0 ≤ l → Antitone l → ∑ I ∈ Finset.powersetCard i Finset.univ,
      (√(q v) : ℂ) ^ twoRhoPairing (fun j => if j ∈ I then 1 else 0) * W (dg fun j => ϖ ^ (l j + if j ∈ I then 1 else 0)) = a.esymm i * W (dg fun j => ϖ ^ l j))
    (g : AdicGeneralLinear v (n + 1)) (hg : ‖lastRow₄ g‖ ≤ 1) : ∀ ϖ, Unif v ϖ → ∀ i ≤ n + 1, hk v (.id _) (blockScalarDiagonal i ϖ) W g = √(q v) ^ (i * (n + 1 - i)) * a.esymm i * W g := by
  intro ϖ hϖ i hi
  obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, -⟩ := everyPlace_iwa_holds k v (n + 1) ϖ hϖ g
  rw [norm_lastRow_iwasawa hy hx, norm_unif hϖ, zpow_le_one_iff_right₀ (one_lt_q v)] at hg
  rw [hecke_mul_maximalCompact hK _ x hx, hK x hx, isLocalWhittakerFunction_hecke hW _ y _ hy, hW y _ hy, mul_left_comm]
  congr 1
  by_cases hl : Antitone l
  · rw [hecke_whittaker_torus_sum hU hϖ hW hK hi hl, P ϖ hϖ i l (fun j => le_trans (by simpa using hg) (hl (Fin.le_last j))) hl, mul_assoc]
  · rw [zero_part (ps v) _ hϖ (ps_ne hU hϖ) (isLocalWhittakerFunction_hecke hW _) (hecke_mul_maximalCompact hK _) l hl, zero_part (ps v) _ hϖ (ps_ne hU hϖ) hW hK l hl, mul_zero]

end GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
