import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.RepresentationOrder.Entries
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderSplitting
open IsLocalRing

theorem exists_functional {R A : Type} [CommRing R] [IsLocalRing R] [AddCommGroup A] [Module R A]
    (P : Submodule R A) (hP : maximalIdeal R • (⊤ : Submodule R A) ≤ P) {x : A} (hx : x ∉ P) :
    ∃ φ : A →ₗ[R] ResidueField R, P ≤ LinearMap.ker φ ∧ φ x ≠ 0 := by
  have ht : Module.IsTorsionBySet R (A ⧸ P) (maximalIdeal R : Set R) := fun y a => by
    obtain ⟨y, rfl⟩ := P.mkQ_surjective y
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hP (Submodule.smul_mem_smul a.2 trivial)
  let inst : Module (ResidueField R) (A ⧸ P) := ht.module
  have tower : IsScalarTower R (ResidueField R) (A ⧸ P) := ht.isScalarTower
  have hne : P.mkQ x ≠ 0 := by simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ResidueField R) (A ⧸ P), f (P.mkQ x) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ((Module.forall_dual_apply_eq_zero_iff _ _).1 hc)
  exact ⟨(f.restrictScalars R).comp P.mkQ, fun y hy => by
    simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).2 hy], hf⟩

variable {n : ℕ} {R Ω Γ : Type} [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω] [Group Γ]
  {ρ : Γ →* SquareMatrixEntries n Ω} {T : Γ → R} {χ : Fin (n + 1) → Γ →* ResidueField R}

def Coc (ρ : Γ →* SquareMatrixEntries n Ω) (χ : Fin (n + 1) → Γ →* ResidueField R) (i k : Fin (n + 1)) (b : Γ → ResidueField R) : Prop :=
  (∀ z : Γ →₀ R, (z.sum fun g c => c • ρ g) = 0 → (z.sum fun g c => c • b g) = 0) ∧
    ∀ g g', b (g * g') = χ i g * b g' + b g * χ k g'

variable (R) in
noncomputable def dec (ρ : Γ →* SquareMatrixEntries n Ω) (i k : Fin (n + 1)) : Submodule R Ω :=
  maximalIdeal R • ent R ρ i k ⊔ ⨆ (j) (_ : j ≠ i ∧ j ≠ k), ent R ρ i j * ent R ρ j k

variable (R) in
noncomputable def rad (ρ : Γ →* SquareMatrixEntries n Ω) : Submodule R (SquareMatrixEntries n Ω) :=
  (ord R ρ).toSubmodule ⊓
    ⨅ i, Submodule.comap (Matrix.entryLinearMap R Ω i i) (Submodule.map (Algebra.linearMap R Ω) (maximalIdeal R))

theorem mem_rad {y : SquareMatrixEntries n Ω} : y ∈ rad R ρ ↔ y ∈ ord R ρ ∧ ∀ i, ∃ r ∈ maximalIdeal R, algebraMap R Ω r = y i i := by
  simp [rad, Submodule.mem_iInf]

theorem smul_ord_mul {x y : SquareMatrixEntries n Ω} (hx : x ∈ maximalIdeal R • (ord R ρ).toSubmodule) (hy : y ∈ ord R ρ) :
    x * y ∈ maximalIdeal R • (ord R ρ).toSubmodule ∧ y * x ∈ maximalIdeal R • (ord R ρ).toSubmodule := by
  refine Submodule.smul_induction_on hx (fun a ha z hz => ?_) fun a b ha hb => ?_
  · rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem_smul ha (show _ ∈ ord R ρ from mul_mem hz hy),
      Submodule.smul_mem_smul ha (show _ ∈ ord R ρ from mul_mem hy hz)⟩
  · rw [add_mul, mul_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩

theorem pow_rad_le {r : ℕ} (hr : 1 ≤ r) : rad R ρ ^ r ≤ (ord R ρ).toSubmodule := by
  induction r, hr using Nat.le_induction with
  | base => rw [pow_one]; exact inf_le_left
  | succ r _ ih =>
    rw [pow_succ]
    exact Submodule.mul_le.2 fun a ha b hb => show _ ∈ ord R ρ from mul_mem (ih ha) (mem_rad.1 hb).1

theorem ord_mul_le : (ord R ρ).toSubmodule * (maximalIdeal R • (ord R ρ).toSubmodule) ≤ maximalIdeal R • (ord R ρ).toSubmodule :=
  Submodule.mul_le.2 fun _ hx _ hy => (smul_ord_mul hy hx).2

theorem mul_ord_le : (maximalIdeal R • (ord R ρ).toSubmodule) * (ord R ρ).toSubmodule ≤ maximalIdeal R • (ord R ρ).toSubmodule :=
  Submodule.mul_le.2 fun _ hx _ hy => (smul_ord_mul hx hy).1

namespace Diag
variable (h : Diag ρ T χ)
include h

theorem of_functional {i k : Fin (n + 1)} (hik : i ≠ k) (φ : ent R ρ i k →ₗ[R] ResidueField R)
    (hφ : ∀ x : ent R ρ i k, (x : Ω) ∈ dec R ρ i k → φ x = 0) :
    Coc ρ χ i k fun g => φ ⟨ρ g i k, entry_mem ρ (rho_mem_ord ρ g) i k⟩ := by
  refine ⟨fun z hz => ?_, fun g g' => ?_⟩
  · simp only [Finsupp.sum, ← map_smul, ← map_sum] at hz ⊢
    refine (congrArg φ (Subtype.ext ?_)).trans φ.map_zero
    simpa [Matrix.sum_apply] using congrFun (congrFun hz i) k
  · classical
    obtain ⟨r, hr, hr'⟩ := h.diag_rho g i
    obtain ⟨s, hs, hs'⟩ := h.diag_rho g' k
    let rest := ∑ j ∈ (Finset.univ.erase i).erase k, ρ g i j * ρ g' j k
    have hrest : rest ∈ dec R ρ i k := Submodule.sum_mem _ fun j hj => by
      simp only [Finset.mem_erase] at hj
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem ⟨hj.2.1, hj.1⟩
        (Submodule.mul_mem_mul (entry_mem ρ (rho_mem_ord ρ g) i j) (entry_mem ρ (rho_mem_ord ρ g') j k))))
    have hrest' : rest ∈ ent R ρ i k := Submodule.sum_mem _ fun j _ =>
      h.ent_mul (entry_mem ρ (rho_mem_ord ρ g) i j) (entry_mem ρ (rho_mem_ord ρ g') j k)
    have e : (⟨ρ (g * g') i k, entry_mem ρ (rho_mem_ord ρ _) i k⟩ : ent R ρ i k) =
        r • ⟨ρ g' i k, entry_mem ρ (rho_mem_ord ρ g') i k⟩ + s • ⟨ρ g i k, entry_mem ρ (rho_mem_ord ρ g) i k⟩ +
          ⟨rest, hrest'⟩ := by
      ext
      simp only [map_mul, Matrix.mul_apply, Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def, rest]
      rw [← hr, ← hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩)]
      ring
    change φ ⟨ρ (g * g') i k, _⟩ = _
    rw [e, map_add, map_add, hφ ⟨rest, hrest'⟩ hrest, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
      ResidueField.algebraMap_eq, hr', hs', add_zero]
    ring

theorem exists_gen {i k : Fin (n + 1)} (hik : i ≠ k)
    (far : i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → ∀ b, Coc ρ χ i k b → ∃ c, ∀ g, b g = c * (χ i g - χ k g))
    (adj : i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 → ∃ b₀ : Γ → ResidueField R, ∀ b, Coc ρ χ i k b →
      ∃ a c, ∀ g, b g = a * b₀ g + c * (χ i g - χ k g)) :
    ∃ a ∈ ent R ρ i k, (i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → a = 0) ∧
      ent R ρ i k ≤ Submodule.span R {a} ⊔ dec R ρ i k := by
  obtain ⟨g₀, δ, hχ, -, hg₀⟩ := h.split
  have hd : χ i g₀ - χ k g₀ ≠ 0 := sub_ne_zero.2 (hχ.ne hik)
  let el : Γ → ent R ρ i k := fun g => ⟨ρ g i k, entry_mem ρ (rho_mem_ord ρ g) i k⟩
  have z₀ (φ : ent R ρ i k →ₗ[R] ResidueField R) : φ (el g₀) = 0 := by
    rw [show el g₀ = 0 from Subtype.ext (by simp [el, hg₀, hik]), map_zero]
  have hext (φ ψ : ent R ρ i k →ₗ[R] ResidueField R) (H : ∀ g, φ (el g) = ψ (el g)) (x) : φ x = ψ x := by
    obtain ⟨x, hx⟩ := x
    have hx' := hx
    rw [ent_eq_span] at hx'
    induction hx' using Submodule.span_induction with
    | mem y hy => obtain ⟨g, rfl⟩ := hy; exact H g
    | zero => exact φ.map_zero.trans ψ.map_zero.symm
    | add y z hy hz iy iz =>
      rw [← ent_eq_span] at hy hz
      rw [show (⟨y + z, hx⟩ : ent R ρ i k) = ⟨y, hy⟩ + ⟨z, hz⟩ from rfl, map_add, map_add, iy hy, iz hz]
    | smul r y hy iy =>
      rw [← ent_eq_span] at hy
      rw [show (⟨r • y, hx⟩ : ent R ρ i k) = r • ⟨y, hy⟩ from rfl, map_smul, map_smul, iy hy]
  let P := (dec R ρ i k).comap (ent R ρ i k).subtype
  have hP : maximalIdeal R • (⊤ : Submodule R (ent R ρ i k)) ≤ P := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    exact le_sup_left
  by_cases htop : ∀ x, x ∈ P
  · exact ⟨0, zero_mem _, fun _ => rfl, fun x hx => Submodule.mem_sup_right (htop ⟨x, hx⟩)⟩
  push Not at htop
  obtain ⟨a, ha⟩ := htop
  obtain ⟨φ, hφP, hφa⟩ := exists_functional P hP ha
  have hcφ := h.of_functional hik φ fun x hx => hφP hx
  by_cases hfar : i.1 + 1 < k.1 ∨ k.1 + 1 < i.1
  · obtain ⟨c, hc⟩ := far hfar _ hcφ
    have : c = 0 := by simpa [hd] using (hc g₀).symm.trans (z₀ φ)
    exact absurd (hext φ 0 (fun g => (hc g).trans (by simp [this])) a) hφa
  have hadj : i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 := by
    have := Fin.val_ne_of_ne hik; omega
  refine ⟨a, a.2, fun hf => absurd hf hfar, fun x hx => ?_⟩
  by_contra hxn
  obtain ⟨b₀, hb₀⟩ := adj hadj
  have hxQ : (⟨x, hx⟩ : ent R ρ i k) ∉ Submodule.span R {a} ⊔ P := fun hm => hxn <| by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hm
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact Submodule.mem_sup.2 ⟨r • (a : Ω), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), v, hv,
      congrArg Subtype.val huv⟩
  obtain ⟨ψ, hψP, hψx⟩ := exists_functional _ (hP.trans le_sup_right) hxQ
  have hψa : ψ a = 0 := hψP (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a))
  obtain ⟨a₁, c₁, h₁⟩ := hb₀ _ hcφ
  obtain ⟨a₂, c₂, h₂⟩ := hb₀ _ (h.of_functional hik ψ fun x hx => hψP (Submodule.mem_sup_right hx))
  have e₁ : a₁ * b₀ g₀ + c₁ * (χ i g₀ - χ k g₀) = 0 := (h₁ g₀).symm.trans (z₀ φ)
  have e₂ : a₂ * b₀ g₀ + c₂ * (χ i g₀ - χ k g₀) = 0 := (h₂ g₀).symm.trans (z₀ ψ)
  have ec : a₁ * c₂ = a₂ * c₁ := by
    refine mul_right_cancel₀ hd ?_
    linear_combination a₁ * e₂ - a₂ * e₁
  obtain ⟨r₁, hr₁⟩ := residue_surjective (R := R) a₁
  obtain ⟨r₂, hr₂⟩ := residue_surjective (R := R) a₂
  have key : ∀ y, a₁ * ψ y = a₂ * φ y := by
    intro y
    have := hext (r₁ • ψ) (r₂ • φ) (fun g => ?_) y
    · simpa [Algebra.smul_def, ResidueField.algebraMap_eq, hr₁, hr₂] using this
    simp only [LinearMap.smul_apply, Algebra.smul_def, ResidueField.algebraMap_eq, hr₁, hr₂]
    rw [show φ (el g) = _ from h₁ g, show ψ (el g) = _ from h₂ g]
    linear_combination (χ i g - χ k g) * ec
  have ha₂ : a₂ = 0 := by simpa [hψa, hφa] using (key a).symm
  have hψ0 : ψ ⟨x, hx⟩ = 0 := by
    have hc₂ : c₂ = 0 := by simpa [ha₂, hd] using e₂
    exact hext ψ 0 (fun g => (h₂ g).trans (by simp [ha₂, hc₂])) _
  exact hψx hψ0

theorem mul_rad {x y : SquareMatrixEntries n Ω} (hx : x ∈ ord R ρ) (hy : y ∈ rad R ρ) : x * y ∈ rad R ρ := by
  rw [mem_rad] at hy ⊢
  refine ⟨mul_mem hx hy.1, fun i => ?_⟩
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨⟨w, rfl⟩, hy⟩ := hy
  obtain ⟨r, hr, hr'⟩ := h.diag_eq (z * w) i
  obtain ⟨s, hs, hs'⟩ := h.diag_eq w i
  obtain ⟨s', hs'm, hs''⟩ := hy i
  obtain rfl : s' = s := h.inj (hs''.trans hs)
  rw [map_mul, ← hs', (residue_eq_zero_iff s').2 hs'm, mul_zero, residue_eq_zero_iff] at hr'
  exact ⟨r, hr', by rw [← hr, map_mul]; rfl⟩

theorem rad_col {y : SquareMatrixEntries n Ω} (hy : y ∈ rad R ρ) (j) : Matrix.single j j 1 * y * Matrix.single j j 1 ∈
    maximalIdeal R • (ord R ρ).toSubmodule := by
  obtain ⟨r, hr, hr'⟩ := (mem_rad.1 hy).2 j
  rw [show Matrix.single j j 1 * y * Matrix.single j j 1 = r • Matrix.single j j (1 : Ω) by
    simp [← hr', Matrix.smul_single, Algebra.algebraMap_eq_smul_one]]
  exact Submodule.smul_mem_smul hr (h.idem_mem j)

theorem rad_pow_le : rad R ρ ^ (n + 1) ≤ maximalIdeal R • (ord R ρ).toSubmodule := by
  classical
  set Mf := maximalIdeal R • (ord R ρ).toSubmodule
  have sum1 : (1 : SquareMatrixEntries n Ω) = ∑ j, Matrix.single j j 1 := (Matrix.sum_single_one).symm
  have claim : ∀ r : ℕ, 1 ≤ r → ∀ (S : Finset (Fin (n + 1))) (z : SquareMatrixEntries n Ω), n + 2 ≤ S.card + r → z ∈ ord R ρ →
      (∀ j ∈ S, ∀ y ∈ rad R ρ, z * y * Matrix.single j j 1 ∈ Mf) → ∀ y ∈ rad R ρ ^ r, z * y ∈ Mf := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro S z hc hz hS y hy
      rw [pow_one] at hy
      have : S = Finset.univ := Finset.eq_univ_of_card _ (by
        have := S.card_le_univ; simp at this ⊢; omega)
      rw [← mul_one (z * y), sum1, Finset.mul_sum]
      exact Submodule.sum_mem _ fun j _ => hS j (this ▸ Finset.mem_univ j) y hy
    | succ r hr ih =>
      intro S z hc hz hS y hy
      rw [pow_succ'] at hy
      refine Submodule.mul_induction_on hy (fun x hx v hv => ?_) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
      have hv' : v ∈ ord R ρ := pow_rad_le hr hv
      rw [show z * (x * v) = ∑ j, z * x * Matrix.single j j 1 * v by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← sum1, mul_one, mul_assoc]]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ∈ S
      · exact (smul_ord_mul (hS j hj x hx) hv').1
      have hzx : z * x * Matrix.single j j 1 ∈ ord R ρ := mul_mem (mul_mem hz (mem_rad.1 hx).1) (h.idem_mem j)
      refine ih (insert j S) _ (by rw [Finset.card_insert_of_notMem hj]; omega) hzx (fun l hl w hw => ?_) v hv
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simpa only [mul_assoc] using (smul_ord_mul (h.rad_col hw l) (mul_mem hz (mem_rad.1 hx).1)).2
      · have : x * Matrix.single j j 1 * w ∈ rad R ρ := h.mul_rad (mul_mem (mem_rad.1 hx).1 (h.idem_mem j)) hw
        simpa only [mul_assoc] using hS l hl _ this
  intro y hy
  rw [← one_mul y, sum1, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine claim (n + 1) (by omega) {i} _ (by simp; omega) (h.idem_mem i) (fun j hj w hw => ?_) y hy
  obtain rfl := Finset.mem_singleton.1 hj
  exact h.rad_col hw j

theorem le_of_arrows [IsNoetherianRing R] (S : Subalgebra R (SquareMatrixEntries n Ω)) (hS : ∀ i, Matrix.single i i (1 : Ω) ∈ S)
    (a : Fin (n + 1) → Fin (n + 1) → Ω) (ha : ∀ i k, i ≠ k → Matrix.single i k (a i k) ∈ S)
    (ha' : ∀ i k, i ≠ k → a i k ∈ ent R ρ i k ∧ ent R ρ i k ≤ Submodule.span R {a i k} ⊔ dec R ρ i k) :
    ord R ρ ≤ S := by
  classical
  set O := (ord R ρ).toSubmodule with hO
  set J := rad R ρ with hJ
  set Mf := maximalIdeal R • O with hMf
  set L := S.toSubmodule ⊓ J with hL
  have mem_single {i k} (hik : i ≠ k) {x : Ω} (hx : x ∈ ent R ρ i k) : Matrix.single i k x ∈ J :=
    mem_rad.2 ⟨h.single_mem hx, fun l => ⟨0, zero_mem _, by
      rw [map_zero]; simp only [Matrix.single, Matrix.of_apply]; rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hik rfl⟩⟩
  have base : J ≤ L ⊔ J * J ⊔ Mf := by
    intro y hy
    rw [Matrix.matrix_eq_sum_single y]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      obtain ⟨r, hr, hr'⟩ := (mem_rad.1 hy).2 i
      refine Submodule.mem_sup_right ?_
      rw [show Matrix.single i i (y i i) = r • Matrix.single i i (1 : Ω) by
        simp [← hr', Matrix.smul_single, Algebra.algebraMap_eq_smul_one]]
      exact Submodule.smul_mem_smul hr (h.idem_mem i)
    · have key : (Submodule.span R {a i k} ⊔ dec R ρ i k).map (Matrix.singleLinearMap R i k) ≤ L ⊔ J * J ⊔ Mf := by
        rw [Submodule.map_sup, dec, Submodule.map_sup, Submodule.map_iSup]
        refine sup_le ?_ (sup_le ?_ (iSup_le fun j => ?_))
        · rw [Submodule.map_span_le]
          rintro _ rfl
          exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨ha i k hik, mem_single hik (ha' i k hik).1⟩)
        · rw [Submodule.map_smul'']
          exact le_sup_of_le_right (Submodule.smul_mono le_rfl (by rintro _ ⟨x, hx, rfl⟩; exact h.single_mem hx))
        · rw [Submodule.map_iSup]
          refine iSup_le fun hj => le_sup_of_le_left (le_sup_of_le_right ?_)
          rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
          intro x hx w hw
          have := Submodule.mul_mem_mul (mem_single hj.1.symm hx) (mem_single hj.2 hw)
          simpa using this
      exact key ⟨_, (ha' i k hik).2 (entry_mem ρ (mem_rad.1 hy).1 i k), rfl⟩
  have powO : ∀ r, 1 ≤ r → J ^ r ≤ O := fun r hr => pow_rad_le hr
  have LO : L ≤ O := fun x hx => (mem_rad.1 hx.2).1
  have step : ∀ r, 1 ≤ r → J ^ r ≤ S.toSubmodule ⊔ J ^ (r + 1) ⊔ Mf := fun r hr => by
    induction r, hr using Nat.le_induction with
    | base =>
      rw [pow_one, show J ^ (1 + 1) = J * J from pow_two J]
      exact base.trans (sup_le_sup (sup_le_sup inf_le_left le_rfl) le_rfl)
    | succ r hr ih =>
      rw [pow_succ' J r]
      refine (mul_le_mul_left base (J ^ r)).trans ?_
      rw [Submodule.sup_mul, Submodule.sup_mul, show J * J * J ^ r = J ^ (r + 1 + 1) by
        rw [pow_succ', pow_succ', mul_assoc]]
      refine sup_le (sup_le ?_ (le_sup_of_le_left le_sup_right)) (le_sup_of_le_right ?_)
      · refine (mul_le_mul_right ih L).trans ?_
        rw [Submodule.mul_sup, Submodule.mul_sup]
        refine sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_left (le_sup_of_le_right ?_)))
          (le_sup_of_le_right ?_)
        · exact Submodule.mul_le.2 fun x hx w hw => mul_mem (s := S) hx.1 hw
        · rw [pow_succ' J (r + 1)]; exact mul_le_mul_left inf_le_right _
        · exact (mul_le_mul_left LO _).trans ord_mul_le
      · exact (mul_le_mul_right (powO r hr) Mf).trans mul_ord_le
  have sweep : ∀ r, 1 ≤ r → J ≤ S.toSubmodule ⊔ J ^ r ⊔ Mf := fun r hr => by
    induction r, hr using Nat.le_induction with
    | base => rw [pow_one]; exact le_sup_of_le_left le_sup_right
    | succ r hr ih => exact ih.trans (sup_le (sup_le (le_sup_of_le_left le_sup_left) (step r hr)) le_sup_right)
  have hJS : J ≤ S.toSubmodule ⊔ Mf :=
    (sweep (n + 1) (by omega)).trans (sup_le (sup_le le_sup_left (le_sup_of_le_right h.rad_pow_le)) le_sup_right)
  change (ord R ρ).toSubmodule ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot h.fg_ord (maximalIdeal_le_jacobson _) ?_
  intro y hy
  rw [Matrix.matrix_eq_sum_single y]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  by_cases hik : i = k
  · subst hik
    obtain ⟨z, rfl⟩ := (hy : y ∈ ord R ρ)
    obtain ⟨r, hr, -⟩ := h.diag_eq z i
    refine Submodule.mem_sup_left ?_
    change Matrix.single i i (MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ z i i) ∈ S
    rw [hr, show Matrix.single i i (algebraMap R Ω r) = r • Matrix.single i i (1 : Ω) by
      simp [Matrix.smul_single, Algebra.algebraMap_eq_smul_one]]
    exact S.smul_mem (hS i) r
  · exact hJS (mem_single hik (entry_mem ρ hy i k))

end Diag
end ArtinAllFieldsProofs.MatrixOrderSplitting
