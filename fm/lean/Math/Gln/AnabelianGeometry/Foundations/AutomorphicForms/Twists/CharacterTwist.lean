import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem val_mem_sS_iff_mem {S : Finset (P ka K)} {V : P ka K} : V.1 ∈ sS S ↔ V ∈ S :=
  ⟨fun ⟨_, hz, e⟩ => (Subtype.ext e : _ = V) ▸ hz, fun h => ⟨V, h, rfl⟩⟩

theorem au_top_of_isFiniteOrderCuspForm {N : B.HDiv ka K} {φ : Fam ka K k → Om} (h : IsFiniteOrderCuspForm N φ) : IsLeftRightInvariantOfLevel ⊤ N φ := by
  refine ⟨h.1, fun g hg γ _ x hx => ?_⟩
  rw [mul_assoc]
  exact (h.2.1 _ (adelic_mul hg (ad_of_forall_mem_Kx fun V => (hx V).1)) γ).trans (h.2.2.1 g x hg hx)

theorem exists_rootOfUnity_tc_eq_tw {S : Finset (P ka K)} {A : Sat ka K Om} {χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ} {pi : P ka K → Kˣ} (ho : IsOfFinOrder χ)
    (hA : ∀ V, V ∉ S → (A V).card = k + 1 ∧ (A V).prod ≠ 0) (h : A.IsUnramifiedTwist₂ (sS S) (tc pi χ A)) :
    ∃ c : Om, (∃ M : ℕ, 1 ≤ M ∧ c ^ M = 1) ∧ ∀ V, V ∉ S → tc pi χ A V = A.tw c V := by
  obtain ⟨c, hc⟩ := h
  simp only [val_mem_sS_iff_mem] at hc
  by_cases H : ∃ V, V ∉ S ∧ V.deg ≠ 0
  · obtain ⟨V, hV, hd⟩ := H
    obtain ⟨M, hM, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ho
    refine ⟨c, ⟨V.deg * (k + 1) * M, Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hd) k.succ_pos) hM, ?_⟩, hc⟩
    have := congrArg Multiset.prod (hc V hV)
    have pm : ∀ a : Om, ((A V).map (a * ·)).prod = a ^ (k + 1) * (A V).prod := fun a => by
      rw [Multiset.prod_map_mul (f := fun _ => a) (g := fun x => x)]; simp [(hA V hV).1, pow_succ']
    simp only [tc, Sat.tw, pm] at this
    rw [pow_mul, pow_mul, ← mul_right_cancel₀ (hA V hV).2 this, pow_right_comm, ← Units.val_pow_eq_pow_val _ M, ← MonoidHom.pow_apply, e]
    simp
  · push Not at H
    refine ⟨1, ⟨1, le_rfl, one_pow _⟩, fun V hV => ?_⟩
    rw [hc V hV]
    simp [Sat.tw, H V hV]

open Pointwise in
theorem characterTwist_of_irreducibility_of_iwasawa : Irr → Lo.IwasawaCartanDecomposition → DoubleCosetMass.M0 → G0 → G1 → CuspFormTwistsAndAdjoints → R0 → RayCharacterTwistNoSelfTwist := by
  intro hI hW hM g0 g1 tw r0 ka K Om _ _ _ _ gen K0 om ψ k fr sq S A hsq hS hC pi N χ hpi hN hR ho
  obtain ⟨⟨-, φ', N', c1, ⟨x', ax', nx'⟩, e1⟩, r1⟩ := r0 ka K Om gen K0 om ψ k fr sq S A hsq hS hC
  obtain ⟨hk, φ, N₀, c0, ⟨x, ax, nx⟩, e0⟩ := hC
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ga, gb, gc⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  have := fr.2.2.1
  simp only [val_mem_sS_iff_mem] at e0 e1
  have off : ∀ V, V ∉ S ∪ N.support → V ∉ S ∧ N V = 0 := fun V hV => by simpa using hV
  have E1 : Eig sq (sS (S ∪ N.support)) (fun g => CharacterOfDet χ g * φ g) (tc pi χ A) := by
    refine ⟨_, isCuspForm_twist_character c0 hN.1 (fun γ => (gb γ).1) hR ho, ⟨x, ax, mul_ne_zero ?_ nx⟩, fun V hV => ?_⟩
    · unfold CharacterOfDet
      rw [dif_pos (detFamily_mem_ideles ax)]
      exact Units.ne_zero _
    · obtain ⟨a, b⟩ := off V (mt val_mem_sS_iff_mem.2 hV)
      exact ⟨by rw [Finsupp.add_apply, (e0 V a).1, b, add_zero], eigAt_characterOfDet_mul hR (hpi V) b (e0 V a).2⟩
  refine ⟨⟨hk, _, E1⟩, fun hT => ⟨hR.1, fun u hu _ => ?_⟩⟩
  obtain ⟨E, -, r2⟩ := r1
  obtain ⟨c, ⟨M, hM1, hcM⟩, hc⟩ := exists_rootOfUnity_tc_eq_tw (k := k) ho (fun V hV => ⟨(e0 V (off V hV).1).2.1, (r2 V (off V hV).1).1.isUnit.ne_zero⟩) hT
  have cz : c⁻¹ ≠ 0 := inv_ne_zero (by rintro rfl; rw [zero_pow (by omega)] at hcM; exact zero_ne_one hcM)
  have c2 := isCuspForm_twist_degree (c := c⁻¹) c1 ⟨M, hM1, by rw [inv_pow, hcM, inv_one]⟩ ga gb
  have E2 : Eig sq (sS (S ∪ N.support)) (fun g => c⁻¹ ^ dg g * φ' g) (tc pi χ A).inv := by
    refine ⟨_, c2, ⟨x', ax', mul_ne_zero (zpow_ne_zero _ cz) nx'⟩, fun V hV => ?_⟩
    have hV' := mt val_mem_sS_iff_mem.2 hV
    obtain ⟨a, b⟩ := e1 V (off V hV').1
    refine ⟨a, ?_⟩
    convert (tw ka K Om gen K0 om ψ (k + 1) fr sq N' φ' φ' V _ hsq (au_top_of_isFiniteOrderCuspForm c1) a b).1 _ cz using 1
    simp [Sat.inv, hc V hV', Sat.tw, mul_comm]
  obtain ⟨h, N₁, e, hh, ⟨-, au, -⟩, ne⟩ := hI ka K Om gen K0 om ψ k fr sq _ _ _ _ hsq E1 E2
  obtain ⟨d, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨j1, -, j2, j3⟩ := gc N₁ au.1
  obtain ⟨iv, it⟩ := j3 d _ au
  have ah : IsAdelicFamily h := (S ∪ N.support).finite_toSet.subset fun V hV => by
    by_contra H
    exact hV (by rw [hh V H]; exact one_mem _)
  have ex : ∀ V : P ka K, ∃ τ ∈ Kx (k + 1) V, ∃ τ' ∈ Kx (k + 1) V, τ * h V = h V * τ' ∧
      (N V = 0 → τ = 1 ∧ τ' = 1) ∧ (N V ≠ 0 → Matrix.GeneralLinearGroup.det τ = u.1 V) := fun V => by
    by_cases H : N V = 0
    · exact ⟨1, one_mem _, 1, one_mem _, by simp, fun _ => ⟨rfl, rfl⟩, fun h => absurd H h⟩
    · obtain ⟨-, ψ', lf, -⟩ := (g1 ka K Om gen K0 om ψ (k + 1) fr).1 V (pi V) (hpi V)
      obtain ⟨-, a, y, hy, y', hy', -, e⟩ := hW K V.1 (pi V) Om ψ' (k + 1) lf (h V)
      obtain ⟨τ, h1, τ', h2, h3, h4⟩ := exists_mem_Kx_det_eq_mul_eq_mul hy hy' e (u.1 V) (hu V)
      exact ⟨τ, h1, τ', h2, h4, fun h => absurd h H, fun _ => h3⟩
  choose τ t1 τ' t2 t3 t4 t5 using ex
  have kn : ∀ (D : B.HDiv ka K) (s : Fam ka K (k + 1)), (∀ V, V ∉ S → D V = 0) → (∀ V, s V ∈ Kx _ V) → (∀ V, N V = 0 → s V = 1) → IsInPrincipalCongruenceLevel D s :=
    fun D s hD h1 h2 V => by
      by_cases H : V ∈ S
      · rw [h2 V (hN.2 V H)]; exact cong_one₂ _ _
      · rw [hD V H]; exact cong_zero_of_mem_Kx (h1 V)
  have aτ : IsAdelicFamily τ := ad_of_forall_mem_Kx t1
  have hχ : χ u = χ ⟨_, detFamily_mem_ideles aτ⟩ := by
    rw [← div_eq_one, ← map_div]
    refine character_eq_one_of_ry hR _ (fun v => ?_) fun v hv => ?_
    · simp [DetFamily, hu v, valuation_det_eq_one_of_mem_Kx (t1 v)]
    · simp [DetFamily, t5 v hv]
  rw [hχ]
  ext
  rw [it] at ne
  refine eigenvalue_eq_one_of_ms_ne_zero hM _ _ _ τ _ iv (fun g hg => (j2 g ?_).1) ?_ (fun g => ?_) ne
  · by_contra H
    exact hg (if_neg fun h => H h.1)
  · ext y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, j1, j1]
    refine forall_congr' fun V => ⟨fun H => ?_, fun H => ?_⟩
    · have := cong_conj_of_mem_Kx (t1 V) H
      simpa [mul_assoc] using this
    · have := cong_conj_of_mem_Kx (inv_mem (t1 V)) H
      simpa [mul_assoc] using this
  · unfold cut
    rw [isDeg_mul_of_mem_Kx g t1]
    by_cases hg : IsAdelicFamily g
    · simp only [hg, adelic_mul hg aτ, true_and]
      split_ifs
      · have q1 := c2.2.2.1 g τ hg (kn _ _ (fun V hV => (e1 V hV).1) t1 fun V hV => (t4 V hV).1)
        have q2 := c0.2.2.1 _ τ' (adelic_mul hg ah) (kn _ _ (fun V hV => (e0 V hV).1) t2 fun V hV => (t4 V hV).2)
        have q3 : g * τ * h = g * h * τ' := by
          rw [mul_assoc, mul_assoc]; congr 1; exact funext t3
        have q4 := characterOfDet_eq_mul_of_detFamily_eq χ (h := g * τ * h) (adelic_mul hg ah) ⟨_, detFamily_mem_ideles aτ⟩ (by simp only [map_mul]; ac_rfl)
        simp only at q1
        rw [q1, q4, q3, q2]; ring
      · simp
    · have : ¬ IsAdelicFamily (g * τ) := fun H => hg (by simpa using (ga _ _ H aτ).1)
      simp [hg, this]
end PadicSections.G.FunctionFieldLanglands.B2
