import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ElementaryDivisors.Main
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineRealisation.HodgeTate
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalLemmas
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open scoped TensorProduct Matrix Classical
open ArtinAllFieldsProofs.PotentialDiagonalisability (SgK IsSplittingCoefficientField DistinguishedElementData liftLam lamOfK epsPow GalOnK)
variable {p : ℕ} [Fact p.Prime]

namespace Steps
variable {𝒦 E : PadicHodge.PadicCoeffField p}

theorem exists_ext (τ : SgK 𝒦 E) : ∃ γ : PadicHodge.Γ p, ∀ b : 𝒦, γ (b : PadicHodge.Qp p) = (τ b : PadicHodge.Qp p) := by
  have : Algebra.IsAlgebraic 𝒦 (PadicHodge.Qp p) := .tower_top (K := ℚ_[p]) 𝒦
  let f := (E.val.comp τ).liftNormal (PadicHodge.Qp p)
  exact ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), (E.val.comp τ).liftNormal_commutes _⟩

theorem lam_anti [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ} (st : Fin N → SgK 𝒦 E × ℕ) (τ : SgK 𝒦 E) :
    Antitone (lamOfK n st τ) := fun a b hab => by
  unfold lamOfK
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt hab hj.2⟩

theorem hodge_mono (C : ArtinAllFields.EF.Const p) (w : ℕ) (γ : PadicHodge.Γ p) : Monotone (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w γ) := fun a b hab => by
  have h1 : C.h b ≤ C.h a := by
    have : (a.val : ℤ) ≤ b.val := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : b = 0 → a = 0 := fun e => Fin.le_zero_iff.1 (e ▸ hab)
  unfold ArtinAllFields.EF.EveryFieldAutomorphy.hodge
  split_ifs with x y y
  · omega
  · omega
  · exact absurd ⟨h2 y.1, y.2⟩ x
  · omega

theorem eq_of_mono {n : ℕ} {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b)
    (e : Finset.univ.val.map a = Finset.univ.val.map b) : a = b := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at e
  exact List.ofFn_injective (e.eq_of_sortedLE ha.sortedLE_ofFn hb.sortedLE_ofFn)

theorem half [FiniteDimensional ℚ_[p] 𝒦] (C : ArtinAllFields.EF.Const p) (hs : ArtinAllFieldsProofs.PotentialDiagonalisability.Splits 𝒦 E) (hroot : C.B.j C.B.root ∈ 𝒦) (w : ℤ) :
    2 * ∑ τ : SgK 𝒦 E, (if (τ ⟨_, hroot⟩ : PadicHodge.Qp p) = C.B.j C.B.root then w else 0) = Fintype.card (SgK 𝒦 E) * w := by
  have sq : (C.B.j C.B.root) ^ 2 = -(C.B.d₀ : PadicAlgCl p) := by rw [← map_pow, C.B.root_sq, map_neg, map_natCast]
  obtain ⟨σ, hσ⟩ := ArtinSoluble.L.BaseAux.exists_moves (c := -C.B.d₀) (r := C.B.j C.B.root) (by simp [← map_pow, C.B.root_sq])
    (by simpa using C.B.inert)
  generalize C.B.j C.B.root = r at *
  have cl : ∀ γ : PadicHodge.Γ p, γ r = r ∨ γ r = -r := fun γ =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sq, map_neg, map_natCast])
  have fl : σ r = -r := (cl σ).resolve_left hσ
  have ne : -r ≠ r := fl ▸ hσ
  let a : SgK 𝒦 E → ℤ := fun τ => if (τ ⟨r, hroot⟩ : PadicHodge.Qp p) = r then w else 0
  have ex : ∀ τ : SgK 𝒦 E, ∃ τ' : SgK 𝒦 E, ∀ b, (τ' b : PadicHodge.Qp p) = σ (τ b) := fun τ =>
    ⟨((σ : PadicHodge.Qp p →ₐ[ℚ_[p]] PadicHodge.Qp p).comp (E.val.comp τ)).codRestrict E.toSubalgebra (hs _), fun _ => rfl⟩
  choose e he using ex
  have bij : Function.Bijective e := Finite.injective_iff_bijective.1 fun x y hxy =>
    AlgHom.ext fun b => Subtype.ext (σ.injective (by rw [← he, ← he, hxy]))
  have h1 : ∀ τ, a τ + a (e τ) = w := fun τ => by
    obtain ⟨γ, hγ⟩ := exists_ext τ
    have e0 : (τ ⟨r, hroot⟩ : PadicHodge.Qp p) = γ r := (hγ ⟨r, hroot⟩).symm
    rcases cl γ with h | h <;> simp [a, he, e0, h, fl, ne]
  change 2 * ∑ τ, a τ = _
  have h2 : ∑ τ, (a τ + a (e τ)) = 2 * ∑ τ, a τ := by rw [Finset.sum_add_distrib, bij.sum_comp a]; ring
  rw [← h2]
  simp [h1]

theorem hom_of {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.OE E)} (hr : PadicHodge.IsRepL H (PadicHodge.toL ρ))
    {a b : PadicHodge.Γ p} (ha : a ∈ H) (hb : b ∈ H) : ρ (a * b) = ρ a * ρ b := by
  have e := hr.2.1 a ha b hb
  simp only [PadicHodge.toL] at e
  rw [← map_mul] at e
  exact Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun x : GL (Fin n) (PadicHodge.Qp p) => x.val i j) e))

theorem cont_of {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.OE E)} (hr : PadicHodge.IsRepL H (PadicHodge.toL ρ)) (k : ℕ) :
    ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ i j, (p : PadicHodge.OE E) ^ k ∣ ((ρ g).val - 1) i j := by
  have one : ρ 1 = 1 := by simpa using hom_of hr H.one_mem H.one_mem
  have a0 : (((p : PadicHodge.OE E) ^ k : PadicHodge.OE E) : PadicHodge.Qp p) ≠ 0 := by simp [(Fact.out : p.Prime).ne_zero]
  generalize (p : PadicHodge.OE E) ^ k = a at *
  have c := hr.2.2.continuousAt (hr.1.mem_nhds H.one_mem)
  have ev : ∀ᶠ g in nhds (1 : PadicHodge.Γ p), ∀ i j, dist ((PadicHodge.toL ρ g).val i j) ((PadicHodge.toL ρ 1).val i j) < ‖(a : PadicHodge.Qp p)‖ :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Metric.tendsto_nhds.1 ((continuous_id.matrix_elem i j).continuousAt.comp c) _ (norm_pos_iff.2 a0)
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 ev
  refine ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen, fun g hg _ i j => ?_⟩
  have lt : ‖((((ρ g).val - (ρ 1).val) i j : PadicHodge.OE E) : PadicHodge.Qp p)‖ < ‖(a : PadicHodge.Qp p)‖ := (dist_eq_norm _ _).symm.trans_lt (hL hg i j)
  rw [one, Units.val_one] at lt
  generalize ((ρ g).val - 1) i j = b at *
  exact ⟨⟨b / a, div_mem b.2.1 a.2.1, by rw [norm_div]; exact div_le_one_of_le₀ lt.le (norm_nonneg _)⟩,
    Subtype.ext (mul_div_cancel₀ _ a0).symm⟩

theorem has_hodgeTate_numbers_of_datum {n N : ℕ} (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) [FiniteDimensional ℚ_[p] E] (ϖ : PadicHodge.OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (st : Fin N → SgK B.𝒦 E × ℕ) (𝒜 : Matrix (Fin n) (Fin n) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)))
    (δ : PadicHodge.Dat (liftLam (lamOfK n st)) (PadicHodge.inc (le_refl E))) (hD : PadicHodge.IsDatOf 𝒜 δ) (ρV : PadicHodge.Γ p → GL (Fin n) (PadicHodge.OE E))
    (hr : PadicHodge.IsRepL B.𝒦.fixingSubgroup (PadicHodge.toL ρV))
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((PadicHodge.rB p _).comp (PadicHodge.aR p _)) * δ.P.map (PadicHodge.mσ _ g).B = δ.P)
    (γ : PadicHodge.Γ p) (τ : SgK B.𝒦 E) (hγ : ∀ b : B.𝒦, γ (b : PadicHodge.Qp p) = (τ b : PadicHodge.Qp p)) :
    PadicHodge.HasHT B.𝒦.fixingSubgroup (PadicHodge.toL ρV) γ (Finset.univ.val.map fun l => ((lamOfK n st τ l : ℕ) : ℤ)) := by
  obtain ⟨δ', hP, -, -, hfix⟩ := ArtinAllFieldsProofs.GaloisActionBdRComponents.l8core' B ϖ hE st 𝒜 δ ρV hD hinv
  have hG : GalOnK B.𝒦 1 δ' B.𝒦.fixingSubgroup ρV :=
    { op := hr.1
      le := le_rfl
      hom := fun a ha b hb => hom_of hr ha hb
      one := fun g _ i j => by rw [map_one]; exact one_dvd _
      cont := cont_of hr
      inv := fun g hg => by rw [hP]; exact hinv g hg
      fixγ := hfix }
  let σ : PadicHodge.Sg E := ((γ⁻¹ : PadicHodge.Γ p) : PadicHodge.Qp p →ₐ[ℚ_[p]] PadicHodge.Qp p).comp E.val
  have hσ : ∀ a : E, γ (σ a) = a := fun a => γ.apply_symm_apply (a : PadicHodge.Qp p)
  have hL : ArtinAllFieldsProofs.PotentialDiagonalisability.Lies σ τ := fun b => γ.symm_apply_eq.2 (hγ b).symm
  have hex : ∃ τ' : SgK B.𝒦 E, ArtinAllFieldsProofs.PotentialDiagonalisability.Lies σ τ' := ⟨τ, hL⟩
  have hch : hex.choose = τ :=
    AlgHom.ext fun b => (σ : E →+* PadicHodge.Qp p).injective ((hex.choose_spec b).trans (hL b).symm)
  have hl : liftLam (lamOfK n st) σ = lamOfK n st τ := by
    funext l
    simp only [liftLam, dif_pos hex, hch]
  have hHT := ArtinAllFieldsProofs.HodgeTateCrystallineRealisation.hasHT_of_datum (PadicHodge.bdRPlusProperties_holds p) B.𝒦 E E (le_refl E) 1 _ δ' _ ρV hG γ σ hσ
  rwa [hl] at hHT

theorem count [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ} (st : Fin N → SgK 𝒦 E × ℕ) (i : ℕ) :
    ∑ j, (Finset.univ.filter fun l : Fin n => l.val < (st j).2 ∧ n - i ≤ l.val).card =
      ∑ τ, ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < i), lamOfK n st τ l.rev := by
  have h1 : ∀ l : Fin n, ∑ τ, lamOfK n st τ l = ∑ j, if l.val < (st j).2 then 1 else 0 := fun l => by
    simp only [lamOfK, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [ite_and]
  symm
  rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter, Finset.sum_filter]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
  have := l.2
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega
end Steps

theorem steps_lam (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : PadicHodge.OE E)
    (hE : IsSplittingCoefficientField B E ϖ) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (V : PadicHodge.LRep p C.N)
    (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ) {𝒜 : Matrix (Fin C.N) (Fin C.N) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))}
    (δ : PadicHodge.Dat (liftLam (lamOfK C.N st)) (PadicHodge.inc (le_refl E))) (hD : PadicHodge.IsDatOf 𝒜 δ) (ρV : PadicHodge.Γ p → GL (Fin C.N) (PadicHodge.OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      PadicHodge.toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((PadicHodge.rB p _).comp (PadicHodge.aR p _)) * δ.P.map (PadicHodge.mσ _ g).B = δ.P)
    (γ : PadicHodge.Γ p) (τ : SgK B.𝒦 E) (hγ : ∀ b : B.𝒦, γ (b : PadicHodge.Qp p) = (τ b : PadicHodge.Qp p)) (l : Fin C.N) :
    (lamOfK C.N st τ l.rev : ℤ) = ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w γ l + k := by
  have e : ∀ g ∈ B.𝒦.fixingSubgroup, (PadicHodge.toL ρV g).val = ((PadicHodge.epsL g ^ (-(k : ℤ)) : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) • (V g).val := fun g hg => by
    have : (epsPow k g)⁻¹ = PadicHodge.epsL g ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast]; rfl
    rw [hρV g hg, this, Units.val_mul, Matrix.smul_eq_diagonal_mul]; rfl
  have T := (PadicHodge.local_admissibility_laws p).twist _ _ V (PadicHodge.toL ρV) _ e
  have h1 := Steps.has_hodgeTate_numbers_of_datum B ϖ hE st 𝒜 δ hD ρV (T.1 hcrys.1).1 hinv γ τ hγ
  have h2 : (Finset.univ.val.map fun l => ((lamOfK C.N st τ l : ℕ) : ℤ)) =
      (Finset.univ.val.map (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w γ)).map (· + (k : ℤ)) := Multiset.ext.2 fun i => by
    have := Multiset.count_map_eq_count' (· + (k : ℤ)) (Finset.univ.val.map (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w γ)) (add_left_injective _) (i + -k)
    rw [neg_add_cancel_right] at this
    rw [this, h1 i, T.2.2.2, hcrys.2 γ]
  refine congrFun (Steps.eq_of_mono (a := fun l => (lamOfK C.N st τ l.rev : ℤ)) (b := fun l => ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w γ l + k)
    (fun a b hab => Int.ofNat_le.2 (Steps.lam_anti st τ (Fin.rev_le_rev.2 hab))) ((Steps.hodge_mono C w γ).add_const _) ?_) l
  rw [Multiset.map_map] at h2
  refine Eq.trans ?_ h2
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  rfl

set_option linter.unusedVariables false in
theorem steps_sum (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : PadicHodge.OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (PadicHodge.IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : PadicHodge.LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : PadicHodge.Dat (liftLam (lamOfK C.N st)) (PadicHodge.inc (le_refl E)))
    (hD : PadicHodge.IsDatOf ((X.mat st h).map (PadicHodge.toR (PadicHodge.inc (le_refl E)))) δ) (ρV : PadicHodge.Γ p → GL (Fin C.N) (PadicHodge.OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      PadicHodge.toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((PadicHodge.rB p _).comp (PadicHodge.aR p _)) * δ.P.map (PadicHodge.mσ _ g).B = δ.P)
    (i : ℕ) (i0 : 0 < i) (iN : i < C.N) :
    2 * ((∑ j, (Finset.univ.filter fun l : Fin C.N => l.val < (st j).2 ∧ C.N - i ≤ l.val).card : ℕ) : ℤ) =
      -(Fintype.card (SgK B.𝒦 E) : ℤ) * (w + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i), (C.h l - k)) := by
  have h1 : ∀ τ : SgK B.𝒦 E, ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i), (lamOfK C.N st τ l.rev : ℤ) =
      -∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i), (C.h l - k) -
        if (τ ⟨_, hroot⟩ : PadicHodge.Qp p) = C.B.j C.B.root then (w : ℤ) else 0 := fun τ => by
    obtain ⟨γ, hγ⟩ := Steps.exists_ext τ
    have e0 : (τ ⟨_, hroot⟩ : PadicHodge.Qp p) = γ (C.B.j C.B.root) := (hγ ⟨_, hroot⟩).symm
    have e1 : ∀ l : Fin C.N, (lamOfK C.N st τ l.rev : ℤ) =
        -(C.h l - k) - if l = 0 then (if (τ ⟨_, hroot⟩ : PadicHodge.Qp p) = C.B.j C.B.root then (w : ℤ) else 0) else 0 := fun l => by
      rw [steps_lam C w B ϖ hE st V hcrys k δ hD ρV hρV hinv γ τ hγ, ArtinAllFields.EF.EveryFieldAutomorphy.hodge, e0, ite_and]; ring
    rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq', if_pos]
    simpa using i0
  have h2 := Steps.half C hE.split hroot w
  rw [Steps.count, Nat.cast_sum]
  simp only [Nat.cast_sum, h1]
  generalize ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i), (C.h l - k) = S
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination -h2

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
