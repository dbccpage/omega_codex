import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusElementsDegree
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

open PadicHodge Filter Topology Polynomial
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def K2 : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

theorem root_fix {g : Γ p} (hg : g ∈ (K2 p).fixingSubgroup) {ζ : Qp p} (h : ζ ^ p ^ 2 = ζ) : g ζ = ζ := by
  by_cases h0 : ζ = 0
  · rw [h0, map_zero]
  · refine (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg ζ (IntermediateField.subset_adjoin _ _ ?_)
    show ζ ^ (p ^ 2 - 1) = 1
    refine mul_right_cancel₀ h0 ?_
    rw [← pow_succ, one_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), h]

theorem pow_sub_le {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b by ring]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)
    · exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ih

theorem deg_one : ∃ g : Γ p, Deg g 0 1 := by
  obtain ⟨f, hf⟩ := SemistableCompatibility.AdmissibleOrderTwist.exists_residueDegree_of_isOpen₂ (p := p) (H := ⊤) isOpen_univ
  obtain ⟨g, -, hg⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex isOpen_univ hf
  have h1 : EichlerShimuraIwahori.ResidueFieldDegreeDivides (⊤ : Subgroup (Γ p)) 1 := by
    refine ⟨one_pos, fun x hx hn => ?_⟩
    have hb : x ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
      InfiniteGalois.fixedField_bot (k := ℚ_[p]) (K := PadicAlgCl p) ▸ fun g => hx g.1 g.2
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
    have hq : ‖q‖ ≤ 1 := le_of_eq_of_le (norm_algebraMap' _ q).symm hn
    let z : ℤ_[p] := ⟨q, hq⟩
    have hz : z ^ p - z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
    rw [IsLocalRing.mem_maximalIdeal] at hz
    have hlt : ‖q ^ p - q‖ < 1 := by
      have h2 : ‖((z ^ p - z : ℤ_[p]) : ℚ_[p])‖ < 1 := PadicInt.mem_nonunits.1 hz
      rw [PadicInt.coe_sub, PadicInt.coe_pow] at h2
      exact h2
    rw [pow_one, ← map_pow, ← map_sub, norm_algebraMap']
    exact hlt
  have : f = 1 := Nat.dvd_one.1 (hf.2 1 h1)
  exact ⟨g, this ▸ hg⟩

theorem exists_frobenius_degree_two : ∃ g ∈ (K2 p).fixingSubgroup, Deg g 0 2 := by
  obtain ⟨g, hg⟩ := deg_one (p := p)
  have q1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
  have qn := SemistableCompatibility.FrobeniusElementResidueDegree.norm_q (p := p) two_pos
  have hd : Deg (g * g) 0 2 := fun x hx => by
    have hy : ‖g x‖ ≤ 1 := by rw [norm_gal]; exact hx
    have a := hg x hx
    have b := hg (g x) hy
    simp only [pow_zero, pow_one] at a b ⊢
    have hz : ‖g (g x) ^ p‖ ≤ 1 := by rw [norm_pow, norm_gal]; exact pow_le_one₀ (norm_nonneg _) hy
    show ‖(g (g x)) ^ p ^ 2 - x‖ < 1
    rw [show (g (g x)) ^ p ^ 2 - x = ((g (g x) ^ p) ^ p - g x ^ p) + (g x ^ p - x) by rw [← pow_mul, ← pow_two]; ring]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ((pow_sub_le hz hy p).trans_lt b) a)
  refine ⟨g * g, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_, hd⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    have hz' : z ^ (p ^ 2 - 1) = 1 := hz
    have e : z ^ p ^ 2 = z := by
      rw [← Nat.sub_add_cancel q1.le, pow_succ, hz', one_mul]
    have e' : (g z) ^ p ^ 2 = g z := by rw [← map_pow, e]
    by_contra hne
    have hn := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.norm_root q1 e
    have := hd z hn
    rw [pow_zero, pow_one] at this
    rw [← map_pow, e] at this
    exact NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far q1 qn (by rw [← map_pow, e]) e hne this
  | algebraMap q => exact AlgEquiv.commutes _ q
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]

variable {H : Subgroup (Γ p)}

theorem rd2 : EichlerShimuraIwahori.ResidueFieldDegreeDivides (K2 p).fixingSubgroup 2 := by
  obtain ⟨g, hg, hd⟩ := exists_frobenius_degree_two (p := p)
  exact ⟨two_pos, fun x hx hn => by simpa [hx g hg] using hd x hn⟩

theorem residueDegree_unramified_quadratic (ho : IsOpen ((K2 p).fixingSubgroup : Set (Γ p))) : PeriodModule.RDx (K2 p).fixingSubgroup 2 := by
  obtain ⟨f, hf⟩ := SemistableCompatibility.AdmissibleOrderTwist.exists_residueDegree_of_isOpen₂ ho
  have h1 := Nat.le_of_dvd two_pos (hf.2 2 rd2)
  have h2 := SemistableCompatibility.FrobeniusElementResidueDegree.sub_root hf.1 two_pos fun ζ hζ g hg => root_fix hg hζ
  rwa [le_antisymm h1 h2] at hf

def IsCrystallineCharacterWithRoot (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (c : Qp p) : Prop :=
  Crys H (SemistableCompatibility.ch1 ψ) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ) 2 (Matrix.scalar (Fin 1) c)

namespace IsCrystallineCharacterWithRoot

variable {ψ ψ' : Γ p → (Qp p)ˣ} {c c' : Qp p}

theorem ho (h : IsCrystallineCharacterWithRoot H ψ c) : IsOpen (H : Set (Γ p)) := h.1.1.1

theorem congr (h : IsCrystallineCharacterWithRoot H ψ c) (e : ∀ g ∈ H, ψ' g = ψ g) : IsCrystallineCharacterWithRoot H ψ' c :=
  ⟨PeriodModule.PeriodDataCongruence.crys_congr H h.ho _ _ (fun g hg => by simp [SemistableCompatibility.ch1, dgL, e g hg]) h.1,
    PeriodModule.PeriodDataCongruence.frobeniusMatrix_of_eqOn H _ _ _ _ (fun g hg => by simp [SemistableCompatibility.ch1, dgL, e g hg]) h.2⟩

theorem mul (h : IsCrystallineCharacterWithRoot H ψ c) (h' : IsCrystallineCharacterWithRoot H ψ' c') : IsCrystallineCharacterWithRoot H (ψ * ψ') (c * c') :=
  ⟨PeriodModule.PeriodDataCongruence.crys_mul H ψ ψ' h.1 h'.1, PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_mul (EichlerShimuraIwahori.laws_holds p) H 2 ψ ψ' c c' h.2 h'.2⟩

theorem inv (hd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H 2) (h : IsCrystallineCharacterWithRoot H ψ c) : IsCrystallineCharacterWithRoot H ψ⁻¹ c⁻¹ :=
  ⟨PeriodModule.PeriodDataCongruence.crys_inv H ψ h.1, PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_inv (EichlerShimuraIwahori.laws_holds p) H 2 h.ho hd ψ c h.1 h.2⟩

theorem one (ho : IsOpen (H : Set (Γ p))) : IsCrystallineCharacterWithRoot H (1 : Γ p → (Qp p)ˣ) 1 := by
  refine ⟨?_, PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_one H 2⟩
  exact PeriodModule.PeriodDataCongruence.crys_congr H ho 1 _ (fun g _ => Units.ext (PeriodModule.PeriodDataCongruence.one_ext _ _ (by simp [SemistableCompatibility.ch1, dgL])))
    ((PadicHodge.local_admissibility_laws p).triv 1 H ho).1

theorem zpow (hd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H 2) (h : IsCrystallineCharacterWithRoot H ψ c) (n : ℤ) : ∃ r, IsCrystallineCharacterWithRoot H (ψ ^ n) r := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, by simpa using one h.ho⟩
  | succ i hi => obtain ⟨r, hr⟩ := hi; exact ⟨r * c, by rw [zpow_add_one]; exact hr.mul h⟩
  | pred i hi => obtain ⟨r, hr⟩ := hi; exact ⟨r * c⁻¹, by rw [zpow_sub_one]; exact hr.mul (h.inv hd)⟩

theorem conj (h : IsCrystallineCharacterWithRoot H ψ c) (s : Γ p) (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) :
    IsCrystallineCharacterWithRoot H (fun g => ψ (s⁻¹ * g * s)) c := by
  refine ⟨((PadicHodge.local_admissibility_laws p).res 1 H H _ _ 1 s h.ho hs fun g _ => by simp [SemistableCompatibility.ch1, dgL]).1 h.1, ?_⟩
  obtain ⟨W, hW, hf⟩ := h.2
  let T : Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p) →+* Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p) := (algClosureTensorMap (p := p) (σB s)).toRingHom.mapMatrix
  refine ⟨Units.map T.toMonoidHom W, fun g hg => ?_, ?_⟩
  · have e := congrFun (congrFun (hW _ (hs g hg)) 0) 0
    apply PeriodModule.PeriodDataCongruence.one_ext
    simp only [act, PeriodModule.PeriodDataCongruence.matrix_fin_one_mul_apply₃, Matrix.map_apply, PeriodModule.PeriodDataCongruence.ch1_val] at e ⊢
    show _ * algClosureTensorMap (σB g) (algClosureTensorMap (σB s) (W.val 0 0)) = algClosureTensorMap (σB s) (W.val 0 0)
    conv_rhs => rw [← e]
    rw [map_mul, AlgHom.commutes, ArtinSoluble.P.Cris.σ_mul, ArtinSoluble.P.Cris.σ_mul, show s * (s⁻¹ * g * s) = g * s by group]
  · have e := congrFun (congrFun hf 0) 0
    apply PeriodModule.PeriodDataCongruence.one_ext
    simp only [PeriodModule.PeriodDataCongruence.matrix_fin_one_mul_apply₃, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at e ⊢
    show (coeffTensorMap (Qp p) φB)^[2] (algClosureTensorMap (σB s) (W.val 0 0)) = algClosureTensorMap (σB s) (W.val 0 0) * algebraMap _ _ c
    conv_rhs => rw [← AlgHom.commutes (algClosureTensorMap (σB s)) c, ← map_mul, ← e]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact (congrArg _ (ArtinSoluble.P.Cris.σ_φ s _).symm).trans (ArtinSoluble.P.Cris.σ_φ s _).symm

theorem unr {u : Γ p → (Qp p)ˣ} {z : Qp p}
    (hr : IsRepL (K2 p).fixingSubgroup (SemistableCompatibility.ch1 u)) (hi : ∀ g ∈ (K2 p).fixingSubgroup, Deg g 0 0 → u g = 1)
    (hf : ∀ g ∈ (K2 p).fixingSubgroup, Deg g 0 2 → (u g : Qp p) = z) : IsCrystallineCharacterWithRoot (K2 p).fixingSubgroup u z := by
  have hi' : ∀ g ∈ (K2 p).fixingSubgroup, Deg g 0 0 → SemistableCompatibility.ch1 u g = 1 := fun g hg hd =>
    Units.ext (PeriodModule.PeriodDataCongruence.one_ext _ _ (by simp [SemistableCompatibility.ch1, dgL, hi g hg hd]))
  obtain ⟨g, hg, hd⟩ := exists_frobenius_degree_two (p := p)
  refine ⟨((PadicHodge.local_admissibility_laws p).unr 1 _ _ hr hi').1, ?_⟩
  have := (EichlerShimuraIwahori.laws_holds p).unr 1 _ _ 2 g rd2 hr hi' hg hd
  rwa [show (SemistableCompatibility.ch1 u g).val = Matrix.scalar (Fin 1) z from PeriodModule.PeriodDataCongruence.one_ext _ _ (by simp [PeriodModule.PeriodDataCongruence.ch1_val, hf g hg hd])] at this

theorem eps (ho : IsOpen (((K2 p).fixingSubgroup) : Set (Γ p))) :
    IsCrystallineCharacterWithRoot (K2 p).fixingSubgroup epsL ((p : Qp p) ^ 2)⁻¹ := PeriodModule.cyclotomicCrystallineFrobenius_holds p _ 2 ho (residueDegree_unramified_quadratic ho)

end IsCrystallineCharacterWithRoot

theorem isChar_of {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (SemistableCompatibility.ch1 ψ)) : ArtinSoluble.P.IsChar H ψ := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have e := congrArg (fun A : GL (Fin 1) (Qp p) => A.val 0 0) (h.2.1 a ha b hb)
    simpa [PeriodModule.PeriodDataCongruence.matrix_fin_one_mul_apply₃, PeriodModule.PeriodDataCongruence.ch1_val] using e
  · exact (((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn h.2.2).congr
      fun g _ => (PeriodModule.PeriodDataCongruence.ch1_val ψ g).symm

end ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline
