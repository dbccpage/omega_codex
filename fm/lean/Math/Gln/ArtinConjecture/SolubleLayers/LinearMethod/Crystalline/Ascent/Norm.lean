import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Shapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Defs
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} {R : Type} [NormedCommRing R] [NormedAlgebra C R]
  {W : MatRep X.K.toSubgroup ν R} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

theorem tr_tr (a b k) : tr E W a (tr E W b k) = tr E W (b * a) k := funext fun g => by
  simp [tr_apply, show cj E b (cj E a g) = cj E (b * a) g from inc_inj E (by simp [inc_cj_eq_mul_mul_inv, mul_assoc])]

theorem cj_inc_eq_conj (a g) : cj E (inc E a) g = a * g * a⁻¹ := rfl

theorem tr_one (k) : tr E W 1 k = k := funext fun g => by rw [tr_apply, ← (inc E).map_one, cj_inc_eq_conj]; simp

theorem tr_mem_cocycles {k} (c : k ∈ Coc (W.pull (inc E))) (a) : tr E W a k ∈ Coc (W.pull (inc E)) := fun x y => by
  simp [tr_apply, c _ _, mulVec_add, inc_cj_eq_mul_mul_inv, ← mul_assoc]

theorem tr_cob {k} (c : k ∈ Cob (W.pull (inc E))) (a) : tr E W a k ∈ Cob (W.pull (inc E)) :=
  let ⟨t, e⟩ := c; ⟨W a⁻¹ *ᵥ t, fun g => by simp [tr_apply, e, mulVec_sub, inc_cj_eq_mul_mul_inv, ← mul_assoc]⟩

theorem tr_res {h k} (c : h ∈ Coc W) (e : k ≡ h ∘ inc E [SMOD Cob (W.pull (inc E))]) (a) : tr E W a k ≡ h ∘ inc E [SMOD Cob (W.pull (inc E))] :=
  (SModEq.sub_mem.2 (map_sub (tr E W a) _ _ ▸ tr_cob E (SModEq.sub_mem.1 e) a)).trans (SModEq.sub_mem.2 ⟨-(W a⁻¹ *ᵥ h a), fun g => by
    simp [tr_apply, inc_cj_eq_mul_mul_inv, cocycle_apply_conj₃ c, mulVec_sub, mulVec_neg, ← mul_assoc]; abel⟩)

variable (W) in
def nm : Module.End R (X'.K.toSubgroup → ν → R) := ∑ j : Fin p, tr E W (sg E ^ j.1)⁻¹

theorem nm_smodEq_nm_tr {k} (c : k ∈ Coc (W.pull (inc E))) (n : ℕ) : nm E W k ≡ nm E W (tr E W (sg E ^ n) k) [SMOD Cob (W.pull (inc E))] := by
  have {k} (c : k ∈ Coc (W.pull (inc E))) : nm E W (tr E W (sg E)⁻¹ k) ≡ nm E W k [SMOD Cob (W.pull (inc E))] := by
    obtain ⟨a, e⟩ := exists_inc E (g := (sg E ^ p)⁻¹) (by simp [E.pow])
    simp only [SModEq.sub_mem, nm, LinearMap.sum_apply, tr_tr, ← _root_.mul_inv_rev, ← pow_succ, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun j => tr E W (sg E ^ j)⁻¹ k) p
    rw [Finset.sum_range] at this
    rw [this, ← e, pow_zero, inv_one, tr_one]
    exact ⟨-(W (inc E a)⁻¹ *ᵥ k a), fun g => by simp [tr_apply, cj_inc_eq_conj, cocycle_apply_conj₃ c, mulVec_sub, mulVec_neg, ← mul_assoc]; abel⟩
  induction n with
  | zero => rw [pow_zero, tr_one]
  | succ n ih => exact ih.trans (by simpa only [tr_tr, pow_succ, mul_inv_cancel_right] using this (tr_mem_cocycles E c (sg E ^ (n + 1))))

theorem tw_eq (f : X.Λ →+* R) (g) : X.tw f χ g = twr X f χ g := rfl

theorem res_of {h k z z'} (c : h ∈ Coc (twr X X.ι₀ χ)) (e : k ≡ h ∘ inc E [SMOD Cob ((twr X X.ι₀ χ).pull (inc E))]) (m : (h, z) ∈ Cls X (twr X X.ι₀ χ))
    (m' : (k, z') ∈ Cls X' ((twr X X.ι₀ χ).pull (inc E))) : E.Res X.ι₀ χ 0 z z' := fun u u' a _ => by
  obtain ⟨t, e⟩ := SModEq.sub_mem.1 e
  obtain ⟨s, m⟩ := m u
  obtain ⟨s', m'⟩ := m' u'
  refine ⟨t - h a + twr X X.ι₀ χ a *ᵥ s - s', fun g g' eq => ?_⟩
  have eq : inc E (X'.dec u' g') = _ := Subtype.ext eq
  have e := e (X'.dec u' g')
  dsimp only [cpt, LinearMap.coe_mk, AddHom.coe_mk] at m m'
  simp only [Pi.sub_apply, Function.comp, m', MatRep.pull_apply, eq, cocycle_apply_conj₃ c, m] at e
  simp only [tw_eq, pow_zero, one_smul, map_mul, mulVec_add, mulVec_sub, mulVec_mulVec, mul_assoc, inv_mul, mul_one] at e ⊢
  linear_combination e

theorem pr_of_smodEq {h k z z'} (e : nm E (twr X X.ι χ) k ≡ p • h ∘ inc E [SMOD Cob ((twr X X.ι χ).pull (inc E))]) (m : (h, z) ∈ Cls X (twr X X.ι χ))
    (m' : (k, z') ∈ Cls X' ((twr X X.ι χ).pull (inc E))) : E.IsConjugateSumMultiple χ z' z := by
  obtain ⟨t, e⟩ := SModEq.sub_mem.1 e
  obtain ⟨s, m⟩ := m S.v
  obtain ⟨s', m'⟩ := m' S'.v
  refine ⟨t + p • s - ∑ j : Fin p, twr X X.ι χ (sg E ^ j.1) *ᵥ s', fun g g' eq => ?_⟩
  have σ (j : ℕ) : X.dec S.v (E.σ ^ j) = sg E ^ j := map_pow ..
  have eq (j : Fin p) : inc E (X'.dec _ (g' j)) = (sg E ^ j.1)⁻¹ * X.dec _ g * sg E ^ j.1 := by
    rw [← σ, ← map_inv, ← map_mul, ← map_mul]; exact Subtype.ext (E.dec_v _ _ (eq j).symm).symm
  obtain ⟨x, hx⟩ : ∃ x, inc E x = X.dec _ g := ⟨_, (eq 0).trans (by simp)⟩
  have (j : Fin p) : cj E (sg E ^ j.1)⁻¹ x = X'.dec _ (g' j) := inc_inj E (by rw [eq, inc_cj_eq_mul_mul_inv, hx, inv_inv])
  have e := e x
  dsimp only [cpt, LinearMap.coe_mk, AddHom.coe_mk] at m m'
  simp only [nm, LinearMap.sum_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Function.comp, tr_apply, this, inv_inv, m', MatRep.pull_apply, eq, hx, m] at e
  simp only [tw_eq, σ, map_mul, mulVec_add, mulVec_sub, mulVec_sum, mulVec_smul, mulVec_mulVec, ← mul_assoc, mul_inv, one_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at e ⊢
  linear_combination e

variable (χ) (M : S.Comp ρ) (M' : S'.Comp ρ) (x : S.Pos A) (x' : S'.Pos A)

def good : Submodule C (S.V C) where
  carrier := {m | ∃ w ∈ Submodule.span A (.range (S.vec x)), ∃ w' ∈ Submodule.span A (.range (S'.vec x')),
    rdV w = m ∧ E.Res X.ι₀ χ 0 m (rdV w') ∧ E.IsConjugateSumMultiple χ (M'.m (χ.comp E.φ) w') (M.m χ w)}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, map_zero _, fun _ _ _ _ => ⟨0, by simp [← Pi.zero_def]⟩, 0, fun _ _ _ => by simp [← Pi.zero_def]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, a', ha', rfl, r, s, e⟩ ⟨b, hb, b', hb', rfl, r', t, e'⟩
    have d {R : Type} [NormedCommRing R] (a b : ν → R) : (fun j => a j + b j) = a + b := rfl
    refine ⟨_, add_mem ha hb, _, add_mem ha' hb', map_add .., fun u u' c h => ?_, s + t, fun g g' h => ?_⟩
    · obtain ⟨s, e⟩ := r u u' c h
      obtain ⟨t, e'⟩ := r' u u' c h
      exact ⟨s + t, fun g g' h => by simp only [map_add, Pi.add_apply, d, e g g' h, e' g g' h, mulVec_add, smul_add]; abel⟩
    · simp only [map_add, Pi.add_apply, d, mulVec_add, Finset.sum_add_distrib, e g g' h, e' g g' h, smul_add]; abel
  smul_mem' := by
    rintro z _ ⟨a, ha, a', ha', rfl, r, s, e⟩
    have d {R : Type} [SMul C R] (a : ν → R) : (fun j => z • a j) = z • a := rfl
    refine ⟨_, Submodule.smul_of_tower_mem _ z ha, _, Submodule.smul_of_tower_mem _ z ha', map_smul .., fun u u' c h => ?_, z • s, fun g g' h => ?_⟩
    · obtain ⟨s, e⟩ := r u u' c h
      exact ⟨z • s, fun g g' h => by simp only [map_smul, Pi.smul_apply, d, e g g' h, mulVec_smul]; module⟩
    · simp only [LinearMap.map_smul_of_tower, Pi.smul_apply, d, mulVec_smul, ← Finset.smul_sum, e g g' h]; module

theorem good_le : good E χ M M' x x' ≤ .span C (.range (S.vec₀ x)) := by
  rintro _ ⟨w, m, _, -, rfl, -⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 m
  exact (Submodule.mem_span_range_iff_exists_fun C).2 ⟨red C a, by simp [rdV_vec]⟩

variable {E χ M M' x x'}

theorem good_of (F : E.Fine χ) (hx : ∀ k, x k ∈ S.Z k.1 χ) (hx' : ∀ k, x' k ∈ S'.Z k.1 (χ.comp E.φ)) {T T' h} {k : Fin p → _}
    (m : h ∈ sel X (twr X X.ι χ) T (M.m χ ∘ S.vec x)) (m' : ∀ j, k j ∈ sel X' (twr X' X'.ι (χ.comp E.φ)) T' (M'.m (χ.comp E.φ) ∘ S'.vec x'))
    (inv : ∀ j, ∃ h ∈ Coc (twr X X.ι₀ χ), rd C (k j) ≡ h ∘ inc E [SMOD Cob ((twr X X.ι₀ χ).pull (inc E))])
    (e : ∑ j, tr E (twr X X.ι χ) (sg E ^ j.1) (k j) - h ∘ inc E ∈ Cob ((twr X X.ι χ).pull (inc E))) :
    ∃ z ∈ good E χ M M' x x', (rd C h, z) ∈ Cls X (twr X X.ι₀ χ) := by
  obtain ⟨w, hw, c, -, c₀⟩ := exists_cls F.gen hx m
  obtain ⟨w', hw', c', -, c₀'⟩ := exists_cls F.gen' hx' (sum_mem (t := .univ) fun j _ => m' j)
  have e₀ := reduction_mem_coboundaries (twr_comp_eq_pull E ▸ e)
  rw [twr_comp_eq_pull] at c' m'
  rw [twistedRep_comp_eq_pull] at c₀' e₀
  refine ⟨_, ⟨w, hw, w', hw', rfl, res_of E (reduction_mem_sel F.gen hx m).1.1.2 ?_ c₀ c₀', pr_of_smodEq E ?_ c c'⟩, c₀⟩ <;> rw [map_sum]
  · rw [map_sub, map_sum] at e₀
    refine (SModEq.sum fun j _ => ?_).trans (SModEq.sub_mem.2 e₀)
    obtain ⟨h, c, e⟩ := inv j
    rw [show rd C (tr E (twr X X.ι χ) (sg E ^ j.1) (k j)) = tr E (twr X X.ι₀ χ) (sg E ^ j.1) (rd C (k j)) from funext fun g => red_mulVec _ _]
    exact e.trans (tr_res E c e _).symm
  · refine (SModEq.sum fun j _ => nm_smodEq_nm_tr E (m' j).1.1.2 j).trans ?_
    rw [← map_sum, nm, LinearMap.sum_apply, ← Fin.sum_const]
    exact .sum fun j _ => tr_res E m.1.1.2 (SModEq.sub_mem.2 e) _

end ArtinSoluble.L.Crys.CrystallineAscent
