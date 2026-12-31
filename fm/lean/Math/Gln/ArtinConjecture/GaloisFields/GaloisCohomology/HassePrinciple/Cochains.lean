import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.OddPrime
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.B3has2
open Matrix ArtinGalois.Data DworkFamily.St

abbrev A1 : Type := Fin 1 → ZMod 2

open Classical in
def cz (G : Subgroup AbsGaloisRat) (z : AbsGaloisRat → AbsGaloisRat → A1) : AbsGaloisRat → AbsGaloisRat → A1 := fun a b => if a ∈ G ∧ b ∈ G then z a b else 0

theorem cyclotomicCharModL_two (g : AbsGaloisRat) : ArtinGaloisProofs.RestrictionInjectiveH2.cyclotomicCharModL 2 g = 1 := by
  have hu : IsUnit (ArtinGaloisProofs.RestrictionInjectiveH2.cyclotomicCharModL 2 g) := by
    unfold ArtinGaloisProofs.RestrictionInjectiveH2.cyclotomicCharModL
    exact (Units.isUnit _).map _
  have key : ∀ x y : ZMod (2 ^ 1), x * y = 1 → x = 1 := by decide
  obtain ⟨u, hu⟩ := hu
  rw [← hu]
  exact key _ _ u.mul_inv

theorem tw_two (g : AbsGaloisRat) (a : A1) : ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1 g a = a := ArtinGaloisProofs.RestrictionInjectiveH2.tw_id (cyclotomicCharModL_two g) a

theorem isTwoCocycle_transferCochain (F : Fld) [FiniteDimensional ℚ F] (z : AbsGaloisRat → AbsGaloisRat → A1) (hz : IsContinuousTwoCocycle (d := 1) (fun _ => 1) F z)
    (H : Subgroup AbsGaloisRat) (hH : H ≤ Gal F) : ArtinSoluble.PoitouTate₃.Z2 (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1) H (cz (Gal F) z) := by
  classical
  obtain ⟨F2, hF2, hzF2⟩ := hz.2
  have := hF2
  obtain ⟨N, hN, hNo, hNle⟩ := ArtinGaloisProofs.RestrictionInjectiveH2.exists_normal (V := Gal F ⊓ Gal F2)
    ((ArtinGaloisProofs.RestrictionInjectiveH2.isOpen_gal F).inter (ArtinGaloisProofs.RestrictionInjectiveH2.isOpen_gal F2))
  refine ⟨⟨{ toSubgroup := N, isOpen' := hNo, isNormal' := hN }, ?_, ?_⟩, ?_⟩
  · intro a j hj
    have hjU : j ∈ Gal F := (hNle hj).1
    funext b
    simp only [cz, (Gal F).mul_mem_cancel_right hjU]
    split_ifs with h
    · have := hzF2 a h.1 b h.2 j (hNle hj).2 1 (Gal F2).one_mem
      rwa [mul_one] at this
    · rfl
  · intro a b j hj
    have hjU : j ∈ Gal F := (hNle hj).1
    simp only [cz, (Gal F).mul_mem_cancel_right hjU]
    split_ifs with h
    · have := hzF2 a h.1 b h.2 1 (Gal F2).one_mem j (hNle hj).2
      rwa [mul_one] at this
    · rfl
  · intro a ha b hb e he
    have := hz.1 a (hH ha) b (hH hb) e (hH he)
    simp only [one_mulVec] at this
    simp only [ArtinSoluble.PoitouTate₃.d2, tw_two, cz, if_pos (And.intro (hH hb) (hH he)),
      if_pos (And.intro ((Gal F).mul_mem (hH ha) (hH hb)) (hH he)),
      if_pos (And.intro (hH ha) ((Gal F).mul_mem (hH hb) (hH he))), if_pos (And.intro (hH ha) (hH hb))]
    exact this

theorem isCoboundary_transferCochain (F : Fld) (z : AbsGaloisRat → AbsGaloisRat → A1) (D D' : Subgroup AbsGaloisRat) (hD : D ≤ D') (hDF : D ≤ Gal F)
    (h : IsContinuousTwoCoboundary (d := 1) (fun _ => 1) D' z) : ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1) D (cz (Gal F) z) := by
  classical
  obtain ⟨y, ⟨K, hK, hyK⟩, hy⟩ := h
  have := hK
  obtain ⟨N', hN', hN'o, hN'le⟩ := ArtinGaloisProofs.RestrictionInjectiveH2.exists_normal (ArtinGaloisProofs.RestrictionInjectiveH2.isOpen_gal K)
  have key : ∀ e ∈ D, ∀ e' ∈ D, e⁻¹ * e' ∈ N' → y e' = y e := fun e he e' he' hh => by
    have := hyK e (hD he) (e⁻¹ * e') ⟨hD (D.mul_mem (D.inv_mem he) he'), hN'le hh⟩
    rwa [mul_inv_cancel_left] at this
  set u : AbsGaloisRat → A1 := fun g => if h : ∃ e ∈ D, e⁻¹ * g ∈ N' then y h.choose else 0 with hud
  have hu : ∀ a ∈ D, u a = y a := fun a ha => by
    have h : ∃ e ∈ D, e⁻¹ * a ∈ N' := ⟨a, ha, by rw [inv_mul_cancel]; exact N'.one_mem⟩
    simp only [hud, dif_pos h]
    exact (key _ h.choose_spec.1 a ha h.choose_spec.2).symm
  have huN : ∀ g, ∀ j ∈ N', u (g * j) = u g := fun g j hj => by
    have iff : (∃ e ∈ D, e⁻¹ * (g * j) ∈ N') ↔ (∃ e ∈ D, e⁻¹ * g ∈ N') := by
      simp only [← mul_assoc, N'.mul_mem_cancel_right hj]
    by_cases h : ∃ e ∈ D, e⁻¹ * g ∈ N'
    · have h' := iff.2 h
      simp only [hud, dif_pos h, dif_pos h']
      refine key _ h.choose_spec.1 _ h'.choose_spec.1 ?_
      have e1 : h.choose⁻¹ * h'.choose = (h.choose⁻¹ * g) * j * (h'.choose⁻¹ * (g * j))⁻¹ := by group
      rw [e1]
      exact N'.mul_mem (N'.mul_mem h.choose_spec.2 hj) (N'.inv_mem h'.choose_spec.2)
    · simp only [hud, dif_neg h, dif_neg (mt iff.1 h)]
  refine ⟨u, ⟨{ toSubgroup := N', isOpen' := hN'o, isNormal' := hN' }, huN⟩, fun a ha b hb => ?_⟩
  have := hy a (hD ha) b (hD hb)
  simp only [one_mulVec] at this
  simp only [ArtinSoluble.PoitouTate₃.d1, tw_two, cz, if_pos (And.intro (hDF ha) (hDF hb)), hu a ha, hu b hb, hu _ (D.mul_mem ha hb)]
  exact this

def m1 : ArtinSoluble.Brauer.Gm := ArtinSoluble.Brauer.Gm.mk (-1) (by norm_num)

theorem two_m1 : (2 : ℤ) • m1 = 0 := by
  rw [two_zsmul]; ext; simp [m1]

def io : A1 →+ ArtinSoluble.Brauer.Gm :=
  (ZMod.lift 2 ⟨zmultiplesHom _ m1, by simpa using two_m1⟩).comp (Pi.evalAddMonoidHom (fun _ => ZMod 2) 0)

theorem signEmbedding_val (x : A1) : (io x).val = if x 0 = 0 then 1 else -1 := by
  have e : ∀ t : ZMod 2, t = 0 ∨ t = ((1 : ℤ) : ZMod 2) := by decide
  simp only [io, AddMonoidHom.coe_comp, Function.comp_apply, Pi.evalAddMonoidHom_apply]
  rcases e (x 0) with h | h <;> rw [h]
  · simp
  · rw [ZMod.lift_coe]; simp [m1]

theorem signEmbedding_injective : Function.Injective io := by
  refine (injective_iff_map_eq_zero io).2 fun x hx => ?_
  have h := signEmbedding_val x
  rw [hx, ArtinSoluble.Brauer.Gm.val_zero] at h
  split_ifs at h with h0
  · funext i; rw [Subsingleton.elim i 0]; exact h0
  · norm_num at h

theorem signEmbedding_equivariant (g : AbsGaloisRat) (m : A1) : io (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1 g m) = ArtinSoluble.Brauer.act g (io m) := by
  rw [tw_two, ArtinSoluble.Brauer.act_apply]
  ext
  rw [ArtinSoluble.Brauer.Gm.val_smul, signEmbedding_val]
  split_ifs <;> simp

def ii : Qb := Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : Qb) two_pos)

theorem sqrtNegOne_sq₂ : ii ^ 2 = -1 := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-1 : Qb) two_pos)

theorem neg_sqrtNegOne_ne : -ii ≠ ii := by
  intro h
  have h2 : (2 : Qb) * ii = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · have := sqrtNegOne_sq₂; rw [h3] at this; norm_num at this

theorem galois_sqrtNegOne_eq_or_eq_neg (g : AbsGaloisRat) : g ii = ii ∨ g ii = -ii := by
  have h : (g ii - ii) * (g ii + ii) = 0 := by
    have : g ii ^ 2 = -1 := by rw [← map_pow, sqrtNegOne_sq₂, map_neg, map_one]
    linear_combination this - sqrtNegOne_sq₂
  rcases mul_eq_zero.1 h with h | h
  · left; linear_combination h
  · right; linear_combination h

open Classical in
def chi (g : AbsGaloisRat) : ArtinSoluble.Brauer.T := if g ii = ii then 0 else ArtinSoluble.Brauer.unit 2

theorem unit_two_add : ArtinSoluble.Brauer.unit 2 + ArtinSoluble.Brauer.unit 2 = 0 := by
  rw [← two_nsmul, ArtinSoluble.Brauer.nsmul_unit]
  norm_num

theorem chi_mul (g h : AbsGaloisRat) : chi (g * h) = chi g + chi h := by
  classical
  have hn := neg_sqrtNegOne_ne
  unfold chi
  rw [AlgEquiv.mul_apply]
  rcases galois_sqrtNegOne_eq_or_eq_neg h with eh | eh <;> rcases galois_sqrtNegOne_eq_or_eq_neg g with eg | eg
  · simp [eh, eg]
  · simp [eh, eg, hn]
  · simp [eh, eg, map_neg, hn]
  · simp [eh, eg, map_neg, hn, unit_two_add]

theorem isChar (H : Subgroup AbsGaloisRat) : ArtinSoluble.Brauer.IsChar H chi := by
  classical
  refine ⟨?_, fun g _ h _ => chi_mul g h⟩
  exact (ArtinSoluble.PoitouTate₃.isContinuousCochain1_of_isLocallyConstant (ArtinSoluble.GQ.isLocallyConstant_apply ii)).comp
    (fun t => if t = ii then (0 : ArtinSoluble.Brauer.T) else ArtinSoluble.Brauer.unit 2)

theorem two_chi (g : AbsGaloisRat) : 2 • chi g = 0 := by
  unfold chi; split_ifs
  · simp
  · rw [two_nsmul, unit_two_add]

theorem chi_ne (g : AbsGaloisRat) (h : chi g ≠ 0) : chi g = ArtinSoluble.Brauer.unit 2 := by
  unfold chi at *; split_ifs at * <;> simp_all

theorem conj_sqrtNegOne : ArtinSoluble.Qb.conj ii = -ii := by
  rcases galois_sqrtNegOne_eq_or_eq_neg ArtinSoluble.Qb.conj with h | h
  · exfalso
    have e := ArtinSoluble.Qb.toComplex_conj ii
    rw [h] at e
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 e.symm
    have h2 : (ArtinSoluble.Qb.toC ii) ^ 2 = -1 := by rw [← map_pow, sqrtNegOne_sq₂, map_neg, map_one]
    rw [hr, ← Complex.ofReal_pow] at h2
    have h3 : r ^ 2 = -1 := by exact_mod_cast h2
    nlinarith [sq_nonneg r]
  · exact h

theorem openSubgroup_ker (H : Subgroup AbsGaloisRat) : ArtinSoluble.Brauer.Cx (isChar H).ker := by
  intro g hg
  have h0 : chi (g * ArtinSoluble.Qb.conj * g⁻¹) = 0 := hg.2
  have hgi : g (g⁻¹ ii) = ii := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have key : (g * ArtinSoluble.Qb.conj * g⁻¹) ii = -ii := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    rcases galois_sqrtNegOne_eq_or_eq_neg g⁻¹ with e | e <;> rw [e] at hgi ⊢
    · rw [conj_sqrtNegOne, map_neg, hgi]
    · rw [map_neg, conj_sqrtNegOne, neg_neg]
      rw [map_neg] at hgi
      exact neg_eq_iff_eq_neg.1 hgi
  have : chi (g * ArtinSoluble.Qb.conj * g⁻¹) = ArtinSoluble.Brauer.unit 2 := by
    unfold chi; rw [key, if_neg neg_sqrtNegOne_ne]
  rw [this] at h0
  have := ArtinSoluble.Brauer.order_unit (n := 2) two_pos
  rw [h0, addOrderOf_zero] at this
  norm_num at this

theorem isOpen_ker (F : Fld) [FiniteDimensional ℚ F] : IsOpen (((isChar (Gal F)).ker : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
  obtain ⟨W, hW⟩ := (isChar (Gal F)).le_ker
  exact Subgroup.isOpen_mono hW (by rw [Subgroup.coe_inf]; exact (ArtinGaloisProofs.RestrictionInjectiveH2.isOpen_gal F).inter W.isOpen)

theorem step1 (F : Fld) [FiniteDimensional ℚ F] (z : AbsGaloisRat → AbsGaloisRat → A1) (hz : IsContinuousTwoCocycle (d := 1) (fun _ => 1) F z)
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → IsContinuousTwoCoboundary (d := 1) (fun _ => 1) (DecompositionGroupAt P ⊓ Gal F) z) :
    ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1) (isChar (Gal F)).ker (cz (Gal F) z) := by
  obtain ⟨inv, hB⟩ := ArtinSoluble.ClassicalResults.brauer_proof 2
  have hUo := isOpen_ker F
  have hUF : (isChar (Gal F)).ker ≤ Gal F := (isChar (Gal F)).ker_le
  have hZ : ∀ H' : Subgroup AbsGaloisRat, H' ≤ (isChar (Gal F)).ker →
      ArtinSoluble.PoitouTate₃.Z2 (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1) H' (cz (Gal F) z) := fun H' h => isTwoCocycle_transferCochain F z hz H' (h.trans hUF)
  have hlocal : ∀ v : ArtinSoluble.QPlace, inv (isChar (Gal F)).ker v A1 (cz (Gal F) z) = 0 := by
    intro v
    rw [(hB.loc _ hUo v).eq_zero ArtinGaloisProofs.RestrictionInjectiveH2.pTorsion_pi_zmod (hZ _ inf_le_right)]
    exact isCoboundary_transferCochain F z _ _ (fun g hg => Subgroup.mem_inf.2 ⟨ArtinGaloisProofs.RestrictionInjectiveH2.mem_dec hg.1, hUF hg.2⟩) (fun g hg => hUF hg.2)
      (hloc v.ideal v.isMaximal)
  exact hB.hasse hUo (openSubgroup_ker (Gal F)) ArtinGaloisProofs.RestrictionInjectiveH2.pTorsion_pi_zmod (hZ _ le_rfl) hlocal

end ArtinGaloisProofs.B3has2
