import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.FunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {S : Set QPlace} {c : GQ}
open Complex Polynomial Pointwise

theorem gamInf_eq (hπ : IsBasic B W π) (h : HasWt B π.G χ k) (cr : Crit B W t k) (hk : ∀ g, ∀ a ∈ grp B.F₀, k (g * a) = k g)
    (hc : ∀ g, k (Qb.conj * g) = 1 - k g) (four : 4 ∣ π.G.relIndex (grp B.F₀)) : ArtinGalois.Z.gamInf (twist B π χ) (type B t) 0 = 1 := by
  classical
  have : Finite (GQ ⧸ π.G) := Subgroup.quotient_finite_of_isOpen _ π.K.fixingSubgroup_isOpen
  have := π.G.finiteIndex_of_finite_quotient
  have key {F : ℤ → ℂ} (e : ∀ m : ℤ, W.top < m → F m ^ 4 = 1) := prod_cosets hπ.le_E₀ (f := fun g => if g ∈ type B t then F (k g) else 1)
    (fun g a m => by simp only [hk g a m, type, Set.mem_setOf_eq, Base.side, mem_F₀, (grp B.F₀).mul_mem_cancel_right m])
    (fun g => by split_ifs with m; exacts [e _ (cr.1 g m), one_pow _]) four
  rw [ArtinGalois.Z.gamInf, (Aut.isTwist h).field]
  simp only [twist_wt hπ.le_E h, hc, finprod_eq_if, hπ.wt]
  exact (key (@gam_pow W) :)

theorem bracket_zero {F} (h : π.IsBracket ∅ ∅ F) (z : F 0 = 0) (le : π.G ≤ B.E) (hS : Z.IsFinitePlaceSet π.G S) : π.bracket S ∅ 0 = 0 := by
  suffices ∀ A : Set (RamanujanSelberg.Pl π.K), A.Finite → A ⊆ π.pl '' S → ∃ F, π.IsBracket (π.pl ⁻¹' A) ∅ F ∧ F 0 = 0 by
    obtain ⟨F, h, z⟩ := this _ (finite_image_pl hS) le_rfl
    rwa [← Z.PartialLFunctionIdentity.bracket_eq h, show π.pl ⁻¹' (π.pl '' S) = S from Set.ext fun _ => C.Zeta.FunctionalEquation₂.mem_image (F := π.K) hS] at z
  intro A fin sub
  induction A, fin using Set.Finite.induction_on with
  | empty => exact ⟨F, h, z⟩
  | @insert w A n _ ih =>
    obtain ⟨F, h, z⟩ := ih fun _ h => sub (.inr h)
    obtain ⟨v, rfl⟩ : ∃ v, π.pl v = w := C.Zeta.place_surjective_of_field π.K w
    obtain ⟨_, _, _, -, -, -, o, -⟩ := Partner.locWell.1 _ (π.pl v) (Aut.tc le)
    rw [show π.pl ⁻¹' insert (π.pl v) A = π.pl ⁻¹' A ∪ Z.primeOf π.G v from Set.ext fun _ => or_comm.trans (or_congr_right (eq_comm.trans Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃))]
    exact ⟨_, Z.PartialLFunctionIdentity.isBracket_insert h ⟨fun g m u => (congrArg (· ∈ A) (place_smul_of_mem (K := π.K) m u)).mpr,
      hS.finite.subset (Set.image_mono fun _ h => (C.Zeta.FunctionalEquation₂.mem_image (F := π.K) hS).1 (sub (.inr h)))⟩ n o, mul_eq_zero_of_right _ z⟩

theorem zero_of_root {K : IntermediateField ℚ Qb} [NumberField K] (eG : π.G = grp K) (le : π.G ≤ B.E) {Φ} (ty : ArtinGalois.Z.IsType π.G Φ) (cr : π.Critical Φ)
    (d : ArtinGalois.Z.IsDual π (shift π₁)) (cj : π₁.IsConj c π) (g : ArtinGalois.Z.gamInf π Φ 0 = 1) (hS : Z.IsFinitePlaceSet π.G S)
    (h : ∀ f : C.Zeta.Pl K → ℂ, (mulSupport f).Finite → (∀ v, f (pl K v) = epsF π (π.pl v) 0) → ∏ᶠ w, f w ≠ 1) : π.bracket S ∅ 0 = 0 := by
  obtain rfl := K_eq eG
  obtain ⟨a, b, fin, Z, cnt, fe⟩ := Partner.functionalEquationInput_holds π _ Φ ∅ ty cr d ⟨by simp, by simp⟩
  have fin := eventually_cofinite.1 fin
  have E : (fun s => ∏ᶠ w, epsF π w s) ∈ hol := by
    simp only [fun s => finprod_eq_prod_of_mulSupport_subset (epsF π · s) fun w h => fin.mem_toFinset.2 fun e => h (congrFun e s)]
    refine prod_hol fun w _ => ?_
    obtain ⟨_, _, _, -, -, -, -, -, -, -, c, m, -, e⟩ := Partner.locWell.1 _ w (Aut.tc le)
    rw [_root_.funext e]
    exact mem_hol (((diff_q _).comp (differentiable_id.const_mul _)).const_mul c)
  refine bracket_zero a (eq_zero_of_mul_eq_self_left (h (epsF π · 0) (fin.subset fun w h e => h (congrFun e 0)) fun _ => rfl) ?_) le hS
  refine .symm ((hol_eq (mem_hol a.1) (mul_mem (mul_mem (gamInf_hol ty cr) E) (mem_hol (b.1.comp (differentiable_id.const_sub 1)))) cnt
    (.of_forall fun s n => by simpa using fe s n)).trans ?_)
  have := ArtinSoluble.Z.PartialLFunctionIdentity.bracket_conj (S := ∅) cj.field fun v => ((Partner.locWell.2.2.2 _ _ c (Aut.tc (π := π₁) (d.1.trans_le le)) cj).2.2 v).1
  rw [Set.smul_set_empty] at this
  simp [this, g, ArtinSoluble.Z.PartialLFunctionIdentity.bracket_eq (shift_bracket b)]

end ArtinSoluble.L.Fam.RootNumber₂
