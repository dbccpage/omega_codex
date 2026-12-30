import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualCrystallinePeriods.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualCrystallinePeriods.DualRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open PadicHodge ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped Matrix
namespace ArtinAllFieldsProofs.DualCrystallineWeights
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

def expo (C : Const p) (w : ℕ) (l : Fin C.N) : ℤ :=
  if l.val = 0 then C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ) else C.h ⟨l.val - 1, by omega⟩

theorem h_inj (C : Const p) : Function.Injective C.h := fun a b e => by
  simp only [Const.h] at e
  have := mul_left_cancel₀ (by exact_mod_cast C.κ_pos.ne') e
  ext; omega

theorem h_le (C : Const p) (j : Fin C.N) : C.h (Fin.last _) ≤ C.h j ∧ C.h j ≤ C.h 0 := by
  simp only [Const.h]
  have := C.κ_pos
  have := j.isLt
  simp only [Const.N] at this
  constructor <;> apply mul_le_mul_of_nonneg_left <;> simp <;> omega

theorem exponent_injective₃ (C : Const p) {w : ℕ} (hd : (p ^ 2 - 1) ∣ w)
    (hw : w = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < w) : Function.Injective (expo C w) := by
  have key : ∀ j : Fin C.N, j ≠ Fin.last _ → C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ) ≠ C.h j := by
    intro j hj e
    rcases hw with rfl | hw
    · simp at e; exact hj (h_inj C e).symm
    · have k0 : C.h 0 - C.h (Fin.last _) = ((C.κ * (2 * C.b) : ℕ) : ℤ) := by
        simp [Const.h]; ring
      have d1 : (p ^ 2 - 1) ∣ 2 * (C.κ * (2 * C.b)) :=
        (Dvd.dvd.mul_right ((Nat.dvd_mul_left _ 2).trans C.dvd_κ) _).mul_left 2
      have three : 3 ≤ p ^ 2 - 1 := by
        have := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
        omega
      rw [k0] at hw
      have lt : 2 * (C.κ * (2 * C.b)) < w := by exact_mod_cast hw
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub hd d1)
      have := (h_le C j).2
      omega
  intro a b e
  unfold expo at e
  rcases Nat.eq_zero_or_pos a.val with ha | ha <;> rcases Nat.eq_zero_or_pos b.val with hb | hb
  · ext; omega
  · rw [if_pos ha, if_neg hb.ne'] at e
    exact absurd e (key _ (fun h => by have := congrArg Fin.val h; simp at this; have := b.isLt; simp only [Const.N] at *; omega))
  · rw [if_pos hb, if_neg ha.ne'] at e
    exact absurd e.symm (key _ (fun h => by have := congrArg Fin.val h; simp at this; have := a.isLt; simp only [Const.N] at *; omega))
  · rw [if_neg ha.ne', if_neg hb.ne'] at e
    have := congrArg Fin.val (h_inj C e)
    simp at this; ext; omega

theorem psi_norm (C : Const p) (𝒦 : PField p) (w : ℕ) {c : Fin C.N → PadicAlgCl p} (hc : ∀ i, ‖c i‖ = 1) (l : Fin C.N) :
    ‖psiRoots C 𝒦 w c l‖ = ‖(p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * expo C w l))‖ := by
  unfold psiRoots expo
  split_ifs <;> rw [norm_mul, hc, mul_one]

theorem psi_inj (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {w : ℕ} (hd : (p ^ 2 - 1) ∣ w)
    (hw : w = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < w) {c : Fin C.N → PadicAlgCl p} (hc : ∀ i, ‖c i‖ = 1) :
    Function.Injective (psiRoots C 𝒦 w c) ∧ ∀ l, psiRoots C 𝒦 w c l ≠ 0 := by
  refine ⟨fun a b e => exponent_injective₃ C hd hw ?_, fun l h => ?_⟩
  · have := congrArg (‖·‖) e
    simp only [psi_norm C 𝒦 w hc] at this
    have f0 : (resDeg 𝒦 : ℤ) ≠ 0 := by exact_mod_cast (exactResidueDegree_fixingSubgroup 𝒦).1.1.ne'
    exact mul_left_cancel₀ f0 (neg_injective (zpow_norm_inj this))
  · have := psi_norm C 𝒦 w hc l
    rw [h, norm_zero, eq_comm, norm_eq_zero] at this
    exact zpow_ne_zero _ G.natCast_p_ne_zero_algClosure this

theorem weights (C : Const p) {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {E : PadicCoeffField p} {w : ℕ}
    {V : 𝒦.fixingSubgroup → Mat (2 * C.b) (OE E)} (hV : IsLiftQ fun s => (V s).map (OE E).val)
    (hcr : IsCrys 𝒦 (hodge C w) (ArtinAllFieldsProofs.CrystallinePath.toL fun s => (V s).map (OE E).val)) (δ : Γ p) :
    ∃ u : Fin (2 * C.b + 1) → ℤ, Monotone u ∧ PhiModuleTheory.T.DBs (PadicHodge.toL (du hV)) δ u ∧ u 0 = C.h (Fin.last _) := by
  obtain ⟨v, hv⟩ := PhiModuleTheory.T.DeRhamEigenbasisOfInvariant.exists_dBs_of_deR ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hcr.1) δ
  have hm := PadicHodge.W.hasHodgeTateWeights_unique ((PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis hv).has hcr.1.1) (hcr.2 δ)
  have hd := (PhiModuleTheory.T.deRhamBasis_laws p).dual _ _ _ (PadicHodge.toL (du hV)) δ v 𝒦.fixingSubgroup_isOpen
    (fun g hg => by rw [dualRep_toLocal_val_eq_inv_transpose hV hg, Matrix.coe_units_inv]) hv
  obtain ⟨mono, hs⟩ := dbs_comp_sort_monotone hd
  refine ⟨_, mono, hs, le_antisymm ?_ ?_⟩
  · have mem : -C.h (Fin.last _) ∈ Multiset.map v Finset.univ.val := by
      rw [hm]
      refine Multiset.mem_map.2 ⟨Fin.last _, Finset.mem_univ_val _, ?_⟩
      have := C.two_le
      simp [hodge, Fin.ext_iff]; omega
    obtain ⟨l, -, hl⟩ := Multiset.mem_map.1 mem
    have := mono (Fin.zero_le ((Tuple.sort fun l => -v l).symm l))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this ⊢
    omega
  · simp only [Function.comp_apply]
    set l := (Tuple.sort fun l => -v l) 0
    have mem : v l ∈ Multiset.map v Finset.univ.val := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hm] at mem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 mem
    have := (h_le C j).1
    simp only [hodge] at hj
    split_ifs at hj <;> omega

def singleTerm₂ (n : ℕ) : Fin n ≃ PeriodModule.Sub n 1 :=
  Equiv.ofBijective (fun l => ⟨{l}, Finset.card_singleton l⟩)
    ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun s => by
      obtain ⟨l, hl⟩ := Finset.card_eq_one.1 s.2
      exact ⟨l, Subtype.ext hl.symm⟩⟩

theorem singleton_orderEmbOfFin_eq (n : ℕ) (l : Fin n) (h : (singleTerm₂ n l).1.card = 1) (x : Fin 1) : (singleTerm₂ n l).1.orderEmbOfFin h x = l :=
  Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem (singleTerm₂ n l).1 h x)

theorem main : ST.atCrystallinePoint (p := p) := by
  intro C 𝒦 _ h𝒦 E' _ norms_le_uniformBound w' hdvd hw V c hc hV hcr hR i hi δ hδ
  obtain ⟨A, hA, hchar⟩ := hR
  obtain ⟨pinj, pne⟩ := psi_inj C 𝒦 hdvd hw hc
  obtain ⟨hu, hchar'⟩ := charpoly_inv_transpose hchar pne pinj
  have hilt : i.val + 1 < C.N := by
    have := Fin.val_lt_last hi; simp only [Const.N]; omega
  set σ : Equiv.Perm (Fin C.N) := Equiv.swap 0 ⟨i.val + 1, hilt⟩ with hσ
  have hi1 : psiRoots C 𝒦 w' c (σ 0) = (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * C.h i)) * c i := by
    simp [hσ, psiRoots]
  choose u hu1 hu2 hu3 using weights C hV hcr
  obtain ⟨-, chc, chf, chd⟩ := crys_chi C i hδ
  have hsm : ∀ δ', PeriodModule.partialWeightSum (u δ') 1 = C.h (Fin.last _) := fun δ' => (partialWeightSum_one (u δ')).trans (hu3 δ')
  have k0 : (((C.h 0 - C.h (Fin.last _)).toNat : ℕ) : ℤ) = C.h 0 - C.h (Fin.last _) :=
    Int.toNat_of_nonneg (by linarith [(h_le C 0).1])
  refine hasPer_reindex (singleTerm₂ _) (fun s hs a b => ?_)
    (PeriodModule.wCrisK1_holds p E' 𝒦.fixingSubgroup (2 * C.b + 1) _ (resDeg 𝒦) 1 (du hV) (chi δ) _
      (fun l => (psiRoots C 𝒦 w' c (σ l))⁻¹) u (fun _ => C.h i) (fun _ => 0) norms_le_uniformBound (rp_dual₂ hV)
      (((PadicHodge.local_admissibility_laws p).dual _ _ _ _ fun g hg => by rw [dualRep_toLocal_val_eq_inv_transpose hV hg, Matrix.coe_units_inv]).1 hcr.1)
      (exactResidueDegree_fixingSubgroup 𝒦) (frobeniusMatrix_dual (fun g hg => dualRep_toLocal_val_eq_inv_transpose hV hg) hu hA)
      (hchar'.trans (Equiv.prod_comp σ fun l => Polynomial.X - Polynomial.C (psiRoots C 𝒦 w' c l)⁻¹).symm)
      (inv_injective.comp (pinj.comp σ.injective)) le_rfl (by omega) chc ?_
      (fun δ' => ⟨hu1 δ', hu2 δ'⟩) chd (fun δ' => ?_) (fun δ' _ _ => ?_))
  · simp only [PeriodModule.twistedExteriorPower₂, PeriodModule.cmp, Matrix.smul_apply, smul_eq_mul, trTw, dif_pos hs, chi_inv δ hs, dualRep_val₃ hV hs,
      Matrix.det_fin_one, Matrix.submatrix_apply, singleton_orderEmbOfFin_eq]
  · rw [Finset.prod_eq_single 0 (fun l _ hl => if_neg fun h => hl (Fin.ext (by simp only [Fin.val_zero]; omega)))
      (by simp), if_pos (by simp), hi1]
    exact chf
  · rw [hsm, k0]; linarith [(h_le C i).2]
  · rw [hsm, k0]; push_cast; linarith [(h_le C i).2]

end ArtinAllFieldsProofs.DualCrystallineWeights
