import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Contraction
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Sylvester
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HermitianCommutant
open LocalDoubleCosetMatching
section mat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] {ν : ι → ℤ}
theorem threeBlockMatrix_congr {A A' B B' C C' : Matrix ι ι R} (hA : A = A') (hC : C = C')
    (hB : ∀ a, ν a = 0 → ∀ b, B a b = B' a b) : pp3 ν A B C = pp3 ν A' B' C' :=
  eq_pp3_of_rows (fun a h b => by rw [pp3_apply_of_pos h, hA]) (fun a h b => by rw [pp3_apply_of_eq_zero h, hB a h])
    fun a h b => by rw [pp3_apply_of_neg h, hC]
theorem comm_part {T Ts Sg M : Matrix ι ι R} {Z : Matrix (I0 ν) (I0 ν) R}
    (hcT : ∀ X, Blk ν X → T * X = X * T) (hcS : ∀ X, Blk ν X → Sg * X = X * Sg)
    (hcTs : ∀ X, Blk ν X → Ts * X = X * Ts) (hT : Blk ν T) (hS : Blk ν Sg) (hM : Blk ν M)
    (hZ : Z * res ν M = res ν M * Z) :
    pp3 ν (Ts * (Sg * M)) (T * ext ν Z) T * (Sg * M) = (Sg * M) * pp3 ν (Ts * (Sg * M)) (T * ext ν Z) T := by
  have hG : Blk ν (Sg * M) := hS.mul hM
  have hE : Blk ν (ext ν Z) := Blk.ext _
  rw [pp3_mul_right, mul_pp3 hG]
  refine threeBlockMatrix_congr ?_ (hcT _ hG) fun a ha b => ?_
  · exact (congrArg (· * (Sg * M)) (hcTs _ hG)).trans (Matrix.mul_assoc _ _ _)
  · have e1 : T * ext ν Z * (Sg * M) = (T * Sg) * (ext ν Z * M) := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc T, ← hcS _ hE, ← Matrix.mul_assoc T, Matrix.mul_assoc]
    have e2 : Sg * M * (T * ext ν Z) = (T * Sg) * (M * ext ν Z) := by
      rw [hcT _ hS, Matrix.mul_assoc Sg, ← Matrix.mul_assoc M, ← hcT _ hM]; simp only [Matrix.mul_assoc]
    refine mid_eq (hT.mul hE |>.mul hG) (hG.mul (hT.mul hE)) ?_ a b ha
    rw [e1, e2, res_mul (hT.mul hS), res_mul (hT.mul hS), res_mul hE, res_mul hM, res_ext, hZ]
end mat
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {ν : ι → ℤ}
theorem star_part {s : IndexInvolution ι} (hν : ∀ a, ν (s.σ a) = -ν a) {T Ts Sg M H : Matrix ι ι (Fv F v)}
    {Z : Matrix (I0 ν) (I0 ν) (Fv F v)}
    (hcT : ∀ X, Blk ν X → T * X = X * T) (hcTs : ∀ X, Blk ν X → Ts * X = X * Ts)
    (hT : Blk ν T) (hTs : Blk ν Ts) (hS : Blk ν Sg) (hM : Blk ν M) (hH : Blk ν H)
    (hTS : Ts * Sg = T) (hst : stM s T = Ts) (hHs : stM s H = H)
    (hHG : stM s (Sg * M) * H * (Sg * M) = H)
    (hZ : stM (zeroWeightInvolution s hν) Z * res ν H * res ν M = res ν H * Z) :
    stM s (H * pp3 ν (Ts * (Sg * M)) (T * ext ν Z) T) * (Sg * M) = H * pp3 ν (Ts * (Sg * M)) (T * ext ν Z) T := by
  have hG : Blk ν (Sg * M) := hS.mul hM
  have hE : Blk ν (ext ν Z) := Blk.ext _
  have hE' : Blk ν (ext ν (stM (zeroWeightInvolution s hν) Z)) := Blk.ext _
  have hstT : stM s Ts = T := by rw [← hst, stM_stM]
  rw [stM_mul, hHs, stM_pp3 hν (hTs.mul hG) (hT.mul hE) hT, mul_pp3 hH, pp3_mul_right, pp3_mul_right]
  refine threeBlockMatrix_congr ?_ ?_ fun a ha b => ?_
  · rw [hst, hcTs _ hH, Matrix.mul_assoc]
  · rw [stM_mul, hstT, ← hcT _ (hG.stM hν), Matrix.mul_assoc T, Matrix.mul_assoc T, hHG, hcT _ hH]
  · have e1 : stM s (T * ext ν Z) * H * (Sg * M) = T * (ext ν (stM (zeroWeightInvolution s hν) Z) * (H * M)) := by
      rw [stM_mul, hst, stM_ext (hν := hν)]
      calc ext ν (stM (zeroWeightInvolution s hν) Z) * Ts * H * (Sg * M)
          = ext ν (stM (zeroWeightInvolution s hν) Z) * (Ts * H) * (Sg * M) := by rw [Matrix.mul_assoc (ext ν _)]
        _ = ext ν (stM (zeroWeightInvolution s hν) Z) * H * ((Ts * Sg) * M) := by rw [hcTs _ hH]; simp only [Matrix.mul_assoc]
        _ = (ext ν (stM (zeroWeightInvolution s hν) Z) * (H * T)) * M := by rw [hTS]; simp only [Matrix.mul_assoc]
        _ = (T * ext ν (stM (zeroWeightInvolution s hν) Z)) * H * M := by rw [← hcT _ hH, hcT _ hE']; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have e2 : H * (T * ext ν Z) = T * (H * ext ν Z) := by
      rw [← Matrix.mul_assoc, ← hcT _ hH, Matrix.mul_assoc]
    refine mid_eq (((hT.mul hE).stM hν |>.mul hH).mul hG) (hH.mul (hT.mul hE)) ?_ a b ha
    rw [e1, e2, res_mul hT, res_mul hT, res_mul hE', res_mul hH, res_mul hH, res_ext, res_ext, ← Matrix.mul_assoc (stM (zeroWeightInvolution s hν) Z), hZ]
end UnitaryBaseChange.HermitianCommutant
namespace UnitaryBaseChange
open LocalDoubleCosetMatching HermitianCommutant SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
theorem partOne : LocalDoubleCosetMatching.PartOneP := by
  intro F _ _ v _ ι _ _ s J ν hν τ τs t j₀ S m₁ hm₁ γ₀ d₀ hγ hc hd₀ d₁ hd₁
  have hM : Blk ν m₁.val.m := blk_of_lev (Subgroup.mem_inf.1 hm₁).2
  have hG : (twistedNorm₂ t * m₁).val.m = (twistedNorm₂ t).val.m * m₁.val.m := rfl
  have hcT : ∀ X, Blk ν X → t.val.m * X = X * t.val.m := fun X h => S.t_comm h
  have hcS : ∀ X, Blk ν X → (twistedNorm₂ t).val.m * X = X * (twistedNorm₂ t).val.m := fun X h => S.s_comm h
  have hcTs : ∀ X, Blk ν X → (star t).val.m * X = X * (star t).val.m := fun X h => S.st_comm h
  rw [hG] at hd₁
  refine ⟨Units.ext ?_, fun h hs hB hu => Units.ext ?_⟩
  · have hZ : d₀.val.m * res ν m₁.val.m = res ν m₁.val.m * d₀.val.m := by
      rw [← hγ]; exact congrArg (fun u => (Units.val u).m) hc.eq
    show d₁.val.m * (twistedNorm₂ t * m₁).val.m = (twistedNorm₂ t * m₁).val.m * d₁.val.m
    rw [hG, hd₁]
    exact comm_part hcT hcS hcTs S.blk_t S.blk_s hM hZ
  · have hHs : stM s h.val.m = h.val.m := by rw [← stM_val, hs]
    have hHG : stM s ((twistedNorm₂ t).val.m * m₁.val.m) * h.val.m * ((twistedNorm₂ t).val.m * m₁.val.m) = h.val.m :=
      congrArg (fun u => (Units.val u).m) hu
    have hsu : stM s (twistedNorm₂ t).val.m * (twistedNorm₂ t).val.m = 1 := congrArg (fun u => (Units.val u).m) S.s_unit
    have e : stM s (twistedNorm₂ t).val.m * h.val.m * (twistedNorm₂ t).val.m = h.val.m := by
      rw [Matrix.mul_assoc, ← hcS _ hB, ← Matrix.mul_assoc, hsu, Matrix.one_mul]
    have hum : stM s m₁.val.m * h.val.m * m₁.val.m = h.val.m := by
      calc stM s m₁.val.m * h.val.m * m₁.val.m
          = stM s m₁.val.m * (stM s (twistedNorm₂ t).val.m * h.val.m * (twistedNorm₂ t).val.m) * m₁.val.m := by rw [e]
        _ = stM s ((twistedNorm₂ t).val.m * m₁.val.m) * h.val.m * ((twistedNorm₂ t).val.m * m₁.val.m) := by
          rw [stM_mul]; simp only [Matrix.mul_assoc]
        _ = _ := hHG
    have e0 : res ν h.val.m * res ν (h⁻¹).val.m = 1 := by
      have e1 : h.val.m * (h⁻¹).val.m = 1 := congrArg (fun u => (Units.val u).m) (mul_inv_cancel h)
      rw [← res_mul hB, e1, res_one]
    have hr : stM (zeroWeightInvolution s hν) (res ν h.val.m) = res ν h.val.m := by rw [← res_stM, hHs]
    have e0' : res ν (h⁻¹).val.m * res ν h.val.m = 1 := mul_eq_one_comm.1 e0
    let h₀ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ := ⟨res ν h.val.m, res ν (h⁻¹).val.m, e0, e0'⟩
    have hs₀ : star h₀ = h₀ := Units.ext hr
    have hu₀ : star γ₀ * h₀ * γ₀ = h₀ := by
      refine Units.ext ?_
      show stM (zeroWeightInvolution s hν) γ₀.val.m * res ν h.val.m * γ₀.val.m = res ν h.val.m
      rw [hγ, ← res_stM, ← res_mul (hM.stM hν), ← res_mul ((hM.stM hν).mul hB), hum]
    have k : stM (zeroWeightInvolution s hν) (res ν h.val.m * d₀.val.m) * γ₀.val.m = res ν h.val.m * d₀.val.m :=
      congrArg (fun u => (Units.val u).m) (hd₀ h₀ hs₀ hu₀)
    rw [stM_mul, hr, hγ] at k
    show stM s (h.val.m * d₁.val.m) * (twistedNorm₂ t * m₁).val.m = h.val.m * d₁.val.m
    rw [hG, hd₁]
    exact star_part hν hcT hcTs S.blk_t S.blk_st S.blk_s hM hB
      (congrArg (fun u => (Units.val u).m) (star_mul_nrmT S t)) rfl hHs hHG k
end UnitaryBaseChange
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryToriInequalities
open UnitaryBaseChange.LocalDoubleCosetMatching SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem norm_le_of_contraction {ν : ι → ℤ} {τ : ι → (Fv F v)ˣ}
    (h : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv v)⁻¹) (a b : ι) (e : ν b < ν a) :
    ‖(τ a).val‖ ≤ ‖(τ b).val‖ := by
  have e2 : ‖(τ b).val‖ * ‖((τ b)⁻¹).val‖ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
  have h1 := (h a b e).trans (qv_inv_le_one₂ (v := v))
  have hp : 0 ≤ ‖(τ b).val‖ := norm_nonneg _
  calc ‖(τ a).val‖ = ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ * ‖(τ b).val‖ := by
        rw [mul_assoc, mul_comm ‖((τ b)⁻¹).val‖, e2, mul_one]
    _ ≤ 1 * ‖(τ b).val‖ := mul_le_mul_of_nonneg_right h1 hp
    _ = _ := one_mul _
theorem norm_inv_le_of_contraction {ν : ι → ℤ} {τ : ι → (Fv F v)ˣ}
    (h : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv v)⁻¹) (a b : ι) (e : (-ν) b < (-ν) a) :
    ‖((τ a)⁻¹).val‖ ≤ ‖((τ b)⁻¹).val‖ := by
  refine norm_le_of_contraction (ν := -ν) (τ := fun x => (τ x)⁻¹) (fun x y e' => ?_) a b e
  have := h y x (by simp only [Pi.neg_apply] at e'; omega)
  rw [inv_inv, mul_comm]; exact this
theorem conj_inv_eq (τ : ι → (Fv F v)ˣ) (n : GL ι (Fv F v)) :
    (dgI τ)⁻¹ * n * dgI τ = dgI (fun a => (τ a)⁻¹) * n * (dgI fun a => (τ a)⁻¹)⁻¹ := by
  rw [← dgI_inv, inv_inv]
theorem le_one_pow {j : ℕ} (hj : 1 ≤ j) : (qv v)⁻¹ ^ j ≤ (qv v)⁻¹ :=
  pow_le_of_le_one (inv_residueCard_pos₂ v).le qv_inv_le_one₂ (by omega) |>.trans_eq rfl
theorem off_K {j : ℕ} {g : GL ι (Fv F v)} (hg : g ∈ PrincipalCongruenceSubgroupGL v ι j) {a b : ι} (e : a ≠ b) :
    ‖g.val a b‖ ≤ (qv v)⁻¹ ^ j := by
  simpa [Matrix.sub_apply, one_apply_ne e] using hg.1 a b
theorem contraction_congruenceSubgroup_aux {j : ℕ} (hj : 1 ≤ j) {ν : ι → ℤ} {τ : ι → (Fv F v)ˣ}
    (hc : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv v)⁻¹) (hb : ∀ a b, ν a = ν b → τ a = τ b) :
    Ctx (PrincipalCongruenceSubgroupGL v ι j) ν τ where
  le := principalCongruenceSubgroupGL_le₄ j
  cpt := principalCongruenceSubgroupGL_compact j
  facS ℓ g hg hl := by
    have hmax : (qv v)⁻¹ ^ max ℓ j ≤ (qv v)⁻¹ ^ j :=
      pow_le_pow_of_le_one (inv_residueCard_pos₂ v).le qv_inv_le_one₂ (le_max_right _ _)
    obtain ⟨n, hn, m, hm, n', hn', hK, e⟩ := iwahori_factorisation_congruence₂ (J := PrincipalCongruenceSubgroupGL v ι j) (principalCongruenceSubgroupGL_le₄ j) (μ := ν)
      (fun g hg a b e => (off_K hg (by rintro rfl; omega)).trans (le_one_pow hj))
      (r := (qv v)⁻¹ ^ j) (fun u _ hu => (mem_principalCongruenceSubgroupGL_pos (by omega)).2 hu)
      (fun p hp l el _ => (mem_principalCongruenceSubgroupGL_pos (by omega)).2 (el ▸ leviPartMatrix_congruence hp.1)) hg (ℓ := max ℓ j) hmax
      (fun a c e => by
        rcases le_total ℓ j with h | h
        · rw [max_eq_right h]; exact off_K hg (by rintro rfl; omega)
        · rw [max_eq_left h]; exact hl a c e)
    exact ⟨n, hn, m, hm, n', hn', principalCongruenceSubgroupGL_anti (le_max_left _ _) hK, e⟩
  conN n hn := (Subgroup.mem_inf.1 (conj_K (by omega) τ (norm_le_of_contraction hc) hn)).1
  conN' n hn := by
    rw [conj_inv_eq]
    exact (Subgroup.mem_inf.1 (conj_K (by omega) _ (norm_inv_le_of_contraction hc) hn)).1
  ctr := hc
  blk := hb
theorem isCompact_iwahoriSubgroup₃ (o : ι → ℤ) : IsCompact (OrderedIwahoriSubgroup v o : Set (GL ι (Fv F v))) := by
  have hle : PrincipalCongruenceSubgroupGL v ι 1 ≤ OrderedIwahoriSubgroup v o := fun g hg => ⟨principalCongruenceSubgroupGL_le₄ 1 hg, fun a b e => by
    simpa using off_K hg (a := a) (b := b) (by rintro rfl; omega)⟩
  have ho : IsOpen (OrderedIwahoriSubgroup v o : Set (GL ι (Fv F v))) := Subgroup.isOpen_mono hle (principalCongruenceSubgroupGL_open 1)
  exact integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) fun g hg => hg.1
theorem contraction_iwahori_aux {o ν : ι → ℤ} {τ : ι → (Fv F v)ˣ} (hμ : ∀ a b, o a ≤ o b → ν b ≤ ν a)
    (hc : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv v)⁻¹) (hb : ∀ a b, ν a = ν b → τ a = τ b) :
    Ctx (OrderedIwahoriSubgroup v o) ν τ where
  le := fun g hg => hg.1
  cpt := isCompact_iwahoriSubgroup₃ o
  facS ℓ g hg hl := by
    refine iwahori_factorisation_congruence₂ (J := OrderedIwahoriSubgroup v o) (fun g hg => hg.1) (μ := ν)
      (fun g hg a b e => hg.2 a b (by by_contra h; have := hμ a b (by omega); omega)) (r := 1)
      (fun u hu hur => ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, fun a b e => ?_⟩)
      (fun p hp l el el' => ⟨mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩, fun a b e => ?_⟩) hg
      (pow_le_one₀ (inv_residueCard_pos₂ v).le qv_inv_le_one₂) hl
    · have : u.val a b = (u.val - 1) a b + (1 : Matrix ι ι (Fv F v)) a b := by simp
      rw [this]; exact norm_add_le_of_le_local (hur a b) (IsIntegralMatrix₃.one a b)
    · rw [(mem_unipotentRadicalGL.1 hu).det, norm_one]
    · rw [(mem_unipotentRadicalGL.1 hu) a b (hμ b a e.le), one_apply_ne (by rintro rfl; omega), norm_zero]
      exact (inv_residueCard_pos₂ v).le
    · rw [el]; exact (norm_levM_le ν _ a b).trans ((mem_integralGLSubgroup.1 hp.1).1 a b)
    · rw [el']; exact (norm_levM_le ν _ a b).trans ((mem_integralGLSubgroup.1 hp.1).2 a b)
    · rw [el]; exact (norm_levM_le ν _ a b).trans (hp.2 a b e)
  conN n hn := (Subgroup.mem_inf.1 (dgI_conj_mem_orderedIwahori_inf_radGL τ (norm_le_of_contraction hc) hn)).1
  conN' n hn := by
    rw [conj_inv_eq]
    exact (Subgroup.mem_inf.1 (dgI_conj_mem_orderedIwahori_inf_radGL _ (norm_inv_le_of_contraction hc) hn)).1
  ctr := hc
  blk := hb
section U
variable [StarRing (Fv F v)] {s : IndexInvolution ι} {ν : ι → ℤ}
theorem mem_unitaryImage_iff {g : GL ι (Fv F v)} : g ∈ UUg s ↔ star ((tg s).symm g) * (tg s).symm g = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : star x * x = 1 := hx
    simpa using h
  · intro h
    exact ⟨(tg s).symm g, h, by simp⟩
theorem fac_unit (hν : ∀ a, ν (s.σ a) = -ν a) {n m n' : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL ν (Fv F v))
    (hm : m ∈ weightLeviGL v ν) (hn' : n' ∈ unipotentRadicalGL (-ν) (Fv F v)) (hu : n * m * n' ∈ UUg s) :
    n ∈ UUg s ∧ m ∈ UUg s ∧ n' ∈ UUg s := by
  let N := (tg s).symm n; let M := (tg s).symm m; let N' := (tg s).symm n'
  have hν' : ∀ a, (-ν) (s.σ a) = -(-ν) a := fun a => by simp [hν]
  have hu' : star (N * M * N') * (N * M * N') = 1 := by
    have := mem_unitaryImage_iff.1 hu
    simpa only [map_mul] using this
  have e2 : N * M * N' = (star N)⁻¹ * (star M)⁻¹ * (star N')⁻¹ := by
    rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, ← star_mul, ← star_mul]
    exact eq_inv_of_mul_eq_one_right hu'
  obtain ⟨u1, u2, u3⟩ := fac_uniq hn (inv_mem (star_rad (g := N) hν hn)) hm (inv_mem (star_lev (g := M) hν hm)) hn'
    (inv_mem (star_rad (g := N') hν' hn')) (congrArg (tg s) e2)
  have v1 : N = (star N)⁻¹ := u1
  have v2 : M = (star M)⁻¹ := u2
  have v3 : N' = (star N')⁻¹ := u3
  refine ⟨mem_unitaryImage_iff.2 ?_, mem_unitaryImage_iff.2 ?_, mem_unitaryImage_iff.2 ?_⟩
  · show star N * N = 1
    nth_rewrite 2 [v1]; exact mul_inv_cancel _
  · show star M * M = 1
    nth_rewrite 2 [v2]; exact mul_inv_cancel _
  · show star N' * N' = 1
    nth_rewrite 2 [v3]; exact mul_inv_cancel _
theorem isClosed_unitaryImage_of_star_stable (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) (hν : ∀ a, ν (s.σ a) = -ν a) {J : Subgroup (GL ι (Fv F v))}
    (hJ : ∀ g : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s g ∈ J → tg s (star g) ∈ J) :
    IsClosed ((UUg (F := F) (v := v) s : Subgroup (GL ι (Fv F v))) : Set (GL ι (Fv F v))) := by
  have hc : Continuous fun g : GL ι (Fv F v) => TransportedInvolutionGL s g * g := (act_star hst hν hJ).cont.mul continuous_id
  have e : ((UUg (F := F) (v := v) s : Subgroup (GL ι (Fv F v))) : Set (GL ι (Fv F v))) = (fun g : GL ι (Fv F v) => TransportedInvolutionGL s g * g) ⁻¹' {1} := by
    ext g
    simp only [SetLike.mem_coe, mem_unitaryImage_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have := congrArg (tg s) h
      simpa [TransportedInvolutionGL] using this
    · intro h
      have := congrArg (tg s).symm h
      simpa [TransportedInvolutionGL] using this
  rw [e]; exact isClosed_singleton.preimage hc
theorem contraction_inf_unitary_aux (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) (hν : ∀ a, ν (s.σ a) = -ν a) {J : Subgroup (GL ι (Fv F v))}
    {τ : ι → (Fv F v)ˣ} (hJ : ∀ g : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s g ∈ J → tg s (star g) ∈ J)
    (ht : star ((tg s).symm (dgI τ)) * (tg s).symm (dgI τ) = 1) (C : Ctx J ν τ) : Ctx (J ⊓ UUg s) ν τ := by
  have htU : dgI τ ∈ UUg s := mem_unitaryImage_iff.2 ht
  refine ⟨inf_le_left.trans C.le, ?_, ?_, ?_, ?_, C.ctr, C.blk⟩
  · have := C.cpt.inter_right (isClosed_unitaryImage_of_star_stable hst hν hJ)
    simpa [Subgroup.coe_inf] using this
  · intro ℓ g hg hl
    obtain ⟨hgJ, hgU⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨n, hn, m, hm, n', hn', hK, e⟩ := C.facS ℓ g hgJ hl
    obtain ⟨hnJ, hnr⟩ := Subgroup.mem_inf.1 hn
    obtain ⟨hmJ, hml⟩ := Subgroup.mem_inf.1 hm
    obtain ⟨hn'J, hn'r⟩ := Subgroup.mem_inf.1 hn'
    obtain ⟨u1, u2, u3⟩ := fac_unit hν hnr hml hn'r (e ▸ hgU)
    exact ⟨n, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hnJ, u1⟩, hnr⟩, m,
      Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hmJ, u2⟩, hml⟩, n',
      Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hn'J, u3⟩, hn'r⟩, hK, e⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hn
    obtain ⟨h3, h4⟩ := Subgroup.mem_inf.1 h1
    exact Subgroup.mem_inf.2 ⟨C.conN n (Subgroup.mem_inf.2 ⟨h3, h2⟩),
      mul_mem (mul_mem htU h4) (inv_mem htU)⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hn
    obtain ⟨h3, h4⟩ := Subgroup.mem_inf.1 h1
    exact Subgroup.mem_inf.2 ⟨C.conN' n (Subgroup.mem_inf.2 ⟨h3, h2⟩),
      mul_mem (mul_mem (inv_mem htU) h4) htU⟩
end U
end UnitaryBaseChange.UnitaryToriInequalities
namespace UnitaryBaseChange
theorem contraction_congruenceSubgroup : UnitaryBaseChange.LocalDoubleCosetMatching.ContractionCongruenceSubgroup := fun _ _ _ _ _ _ _ _ hj _ _ hc hb => UnitaryBaseChange.UnitaryToriInequalities.contraction_congruenceSubgroup_aux hj hc hb
theorem contraction_iwahori : UnitaryBaseChange.LocalDoubleCosetMatching.ContractionIwahori := fun _ _ _ _ _ _ _ _ _ _ hμ hc hb => UnitaryBaseChange.UnitaryToriInequalities.contraction_iwahori_aux hμ hc hb
theorem contraction_unitary : UnitaryBaseChange.LocalDoubleCosetMatching.ContractionUnitary := fun _ _ _ _ _ _ _ _ _ _ _ _ hst hν hJ ht C => UnitaryBaseChange.UnitaryToriInequalities.contraction_inf_unitary_aux hst hν hJ ht C
end UnitaryBaseChange
end
end
