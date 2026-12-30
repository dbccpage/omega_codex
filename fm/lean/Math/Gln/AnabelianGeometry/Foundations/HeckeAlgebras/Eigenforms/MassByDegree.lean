import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.ConjugateEigenvalues
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass

theorem mass_eq_sum_by_degree {G R : Type} [Group G] [Field R] [CharZero R] (m0 : M0) (uf : MassUnfolding) (Γ Γ' J A : Subgroup G) (δ : G → ℤ) (e : ℕ) (he : 1 ≤ e)
    (ad : ∀ g ∈ A, ∀ h ∈ A, δ (g * h⁻¹) = δ g - δ h) (l1 : Γ ≤ Γ') (l2 : Γ' ≤ A) (hJ : ∀ h ∈ J, δ h = 0) (h1 : ∀ x ∈ Γ', (e : ℤ) ∣ δ x ∧ (δ x = 0 → x ∈ Γ))
    (h2 : ∀ m : ℤ, ∃ x ∈ Γ', δ x = e * m) (h3 : ∀ x ∈ Γ, δ x = 0) (hs : ∀ g ∈ A, Finite (DoubleCosetStabilizer Γ J g)) (F : G → R) (hF : IsBiInvariant₂ Γ' J F) (hA : ∀ g, F g ≠ 0 → g ∈ A)
    (c : ℤ → G → R) (hc : ∀ d g, c d g = if δ g = d then F g else 0) (fc : ∀ d, HasFiniteDoubleCosetSupport Γ J (c d)) :
    HasFiniteDoubleCosetSupport Γ' J F ∧ ms Γ' J F = ∑ d ∈ Finset.range e, ms Γ J (c d) := by
  have ad' : ∀ g ∈ A, ∀ h ∈ A, δ (g⁻¹ * h) = δ h - δ g := fun g hg h hh => by
    have a := ad _ (mul_mem (inv_mem hg) hh) h hh
    have b := ad 1 (one_mem _) g hg
    rw [mul_inv_cancel_right] at a
    rw [one_mul, h3 1 (one_mem _)] at b
    omega
  have sm : ∀ n : ℕ, HasFiniteDoubleCosetSupport Γ J (∑ d ∈ Finset.range n, c d) ∧ ms Γ J (∑ d ∈ Finset.range n, c d) = ∑ d ∈ Finset.range n, ms Γ J (c d) := fun n => by
    induction n with
    | zero => exact ⟨⟨fun _ _ _ _ _ => rfl, by simp, by simp⟩, by simp [ms]⟩
    | succ n ih => simpa only [Finset.sum_range_succ, ← ih.2] using (m0 G R Γ J _ _ ih.1).1 (fc n)
  have ev : ∀ g, (∑ d ∈ Finset.range e, c d) g = if 0 ≤ δ g ∧ δ g < e then F g else 0 := fun g => by
    simp only [Finset.sum_apply, hc]
    split_ifs with h
    · rw [Finset.sum_eq_single (δ g).toNat, if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hb; rw [Finset.mem_range] at hb; omega
    · exact Finset.sum_eq_zero fun b hb => by rw [Finset.mem_range] at hb; rw [if_neg (by omega)]
  have pe : po Γ' Γ (∑ d ∈ Finset.range e, c d) = F := by
    funext g
    have iv : ∀ x : Γ', F ((x⁻¹ : Γ') * g) = F g := fun x => by simpa using hF g _ (x⁻¹).2 1 (one_mem _)
    simp only [po, ev, iv]
    by_cases h0 : F g = 0
    · simp [h0]
    have hg := hA g h0
    obtain ⟨x, hx, ex⟩ := h2 (δ g / e)
    have e0 : (0 : ℤ) < e := by omega
    have r1 := Int.emod_nonneg (δ g) e0.ne'
    have r2 := Int.emod_lt_of_pos (δ g) e0
    have r3 := Int.emod_add_mul_ediv (δ g) e
    rw [finsum_eq_single _ ((⟨x, hx⟩ : Γ') : Γ' ⧸ Γ.subgroupOf Γ'), if_pos]
    · have := h3 _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨x, hx⟩ : Γ') : Γ' ⧸ Γ.subgroupOf Γ'))))
      erw [ad' _ (l2 (Subtype.prop _)) _ (l2 hx)] at this
      erw [ad' _ (l2 (Subtype.prop _)) _ hg]
      omega
    · refine fun y hy => if_neg fun H => hy ?_
      erw [ad' _ (l2 (Subtype.prop _)) _ hg] at H
      rw [← y.out_eq]
      obtain ⟨a, b⟩ := h1 _ (mul_mem (inv_mem y.out.2) hx)
      refine QuotientGroup.eq.2 (b (Int.eq_zero_of_abs_lt_dvd a ?_))
      rw [ad' _ (l2 (Subtype.prop _)) _ (l2 hx), abs_lt]
      omega
  have := (uf G R Γ' J Γ l1 _ (sm e).1.1 fun g h => ?_).2.1 (sm e).1
  · rwa [pe, (sm e).2] at this
  · rw [ev] at h
    have hg := hA g (ite_ne_right_iff.1 h).2
    have := hs g hg
    refine Finite.of_surjective (fun x : DoubleCosetStabilizer Γ J g => (⟨⟨x.1.1, l1 x.1.2⟩, x.2⟩ : DoubleCosetStabilizer Γ' J g)) fun y => ⟨⟨⟨y.1.1, (h1 _ y.1.2).2 ?_⟩, y.2⟩, rfl⟩
    have a := hJ _ y.2
    have b := ad _ (mul_mem (l2 y.1.2) hg) g hg
    rw [mul_assoc, ad' _ hg _ (mul_mem (l2 y.1.2) hg)] at a
    rwa [mul_inv_cancel_right, a] at b

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable (ka K k) in
def AdelicSubgroup : Subgroup (Fam ka K k) := ⟨⟨⟨{g | IsAdelicFamily g}, adelic_mul⟩, ad_of_forall_mem_Kx fun _ => one_mem _⟩, fun h => Set.Finite.subset h fun _ hV H => hV (inv_mem H)⟩

def RationalTimesCentralPowers (z : Subgroup.center (Fam ka K k)) : Subgroup (Fam ka K k) where
  carrier := {x | ∃ γ, ∃ m : ℤ, x = cst γ * z.1 ^ m}
  one_mem' := ⟨1, 0, by rw [zpow_zero, mul_one]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨γ', m', rfl⟩
    refine ⟨γ * γ', m + m', ?_⟩
    rw [mul_assoc, ← Subgroup.mem_center_iff.1 (zpow_mem z.2 m), add_comm, zpow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]; rfl
  inv_mem' := by
    rintro _ ⟨γ, m, rfl⟩
    refine ⟨γ⁻¹, -m, ?_⟩
    rw [mul_inv_rev, ← zpow_neg, ← Subgroup.mem_center_iff.1 (zpow_mem z.2 _)]; rfl

theorem const_mem_rationalTimesCentralPowers (z : Subgroup.center (Fam ka K k)) (γ) : cst γ ∈ RationalTimesCentralPowers z := ⟨γ, 0, by simp⟩

theorem fs_and_ms_eq_sum_itg (m0 : M0) (uf : MassUnfolding) (g0 : G0) (fs : CuspFormsFiniteSupport) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    {N : B.HDiv ka K} (hN : 0 ≤ N) {e : ℕ} (he : 1 ≤ e) (z : Subgroup.center (Fam ka K k)) (az : IsAdelicFamily z.1) (dz : IsDeg z.1 e) (F : Fam ka K k → Om)
    (hF : IsBiInvariant₂ (RationalTimesCentralPowers z) (AdelicCongruenceSubgroup k N) F) (hA : ∀ g, F g ≠ 0 → IsAdelicFamily g ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0) :
    HasFiniteDoubleCosetSupport (RationalTimesCentralPowers z) (AdelicCongruenceSubgroup k N) F ∧ ms (RationalTimesCentralPowers z) (AdelicCongruenceSubgroup k N) F = ∑ d ∈ Finset.range e, DegreeClassIntegral N d F := by
  have := fr.2.2.1
  obtain ⟨g1, g2, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, gS, gI⟩ := gN N hN
  have sp : ∀ g : Fam ka K k, IsAdelicFamily g → IsDeg g (dg g) := fun g hg => epsilon_spec (g1 g g hg hg).2.1.exists
  have un : ∀ g : Fam ka K k, IsAdelicFamily g → ∀ d, IsDeg g d → dg g = d := fun g hg d hd => (g1 g g hg hg).2.1.unique (sp g hg) hd
  have ad : ∀ g ∈ AdelicSubgroup ka K k, ∀ h ∈ AdelicSubgroup ka K k, dg (g * h⁻¹) = dg g - dg h := fun g hg h hh =>
    un _ (g1 g h hg hh).1 _ ((g1 g h hg hh).2.2 _ _ (sp g hg) (sp h hh))
  have l2 : RationalTimesCentralPowers z ≤ AdelicSubgroup ka K k := by
    rintro _ ⟨γ, m, rfl⟩; exact mul_mem (g2 γ).1 (zpow_mem (show z.1 ∈ AdelicSubgroup ka K k from az) m)
  have dm : ∀ γ (m : ℤ), dg (cst γ * z.1 ^ m) = e * m := fun γ m => by
    have st : ∀ m : ℤ, dg (cst γ * z.1 ^ (m - 1)) = dg (cst γ * z.1 ^ m) - e := fun m => by
      rw [zpow_sub_one, ← mul_assoc, ad _ (l2 ⟨γ, m, rfl⟩) _ az, un _ az _ dz]
    induction m using Int.induction_on with
    | zero => simpa using un _ (g2 γ).1 _ (g2 γ).2
    | succ i ih => have := st (i + 1); rw [add_sub_cancel_right, ih] at this; linear_combination -this
    | pred i ih => rw [st, ih]; ring
  have au : IsLeftRightInvariantOfLevel ⊤ N F := ⟨hN, fun g _ γ _ h hh => hF g _ (const_mem_rationalTimesCentralPowers z γ) h ((gJ h).2 hh)⟩
  simp only [fun d => (gI d F au).2]
  refine mass_eq_sum_by_degree m0 uf (cG ka ⊤) _ _ (AdelicSubgroup ka K k) dg e he ad (fun x hx => ?_) l2 (fun h hh => ?_) ?_ (fun m => ⟨_, ⟨1, m, rfl⟩, dm 1 m⟩) (fun x hx => ?_)
    (fun g hg => (gS g hg).1) F hF (fun g h => (hA g h).1) (fun d => cut d F) (fun d g => ?_) fun d => ⟨(gI d F au).1, ?_, fun g hg => (gS g (ite_ne_right_iff.1 hg).1.1).1⟩
  · obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
    exact const_mem_rationalTimesCentralPowers z γ
  · have := isDeg_mul_of_mem_Kx (cst 1) fun V => ((gJ h).1 hh V).1
    rw [← un _ (g2 1).1 _ (g2 1).2, dg, dg, ← this]; congr 2; exact (one_mul _).symm
  · rintro _ ⟨γ, m, rfl⟩
    rw [dm]
    refine ⟨dvd_mul_right _ _, fun h => ?_⟩
    obtain rfl : m = 0 := (mul_eq_zero.1 h).resolve_left (by omega)
    exact (mem_constSubgroup_iff _ _).2 ⟨γ, trivial, by simp⟩
  · obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
    exact un _ (g2 γ).1 _ (g2 γ).2
  · by_cases h : F g = 0
    · simp [cut, h]
    · have hg := (hA g h).1
      exact if_congr ⟨fun a => un _ hg _ a.2, fun a => ⟨hg, a ▸ sp g hg⟩⟩ rfl rfl
  · refine (finite_quot_out_congr ?_ (fun g => IsAdelicFamily g ∧ IsDeg g d ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0) (fs ka K Om gen K0 om ψ k fr N d)).subset fun x hx => ?_
    · funext g g'
      refine propext ⟨fun ⟨γ, h, hh, q⟩ => ⟨_, (mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩, h, (gJ h).2 hh, q⟩, fun ⟨x, hx, h, hh, q⟩ => ?_⟩
      obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
      exact ⟨γ, h, (gJ h).1 hh, q⟩
    · obtain ⟨a, b⟩ := ite_ne_right_iff.1 hx
      exact ⟨a.1, a.2, (hA _ b).2⟩
end PadicSections.G.FunctionFieldLanglands.B2
