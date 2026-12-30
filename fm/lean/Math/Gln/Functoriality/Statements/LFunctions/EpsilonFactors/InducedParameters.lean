import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
open scoped Classical Matrix
open Finset hiding sup
open CharactersWithLocalConditions AutomorphyLiftingStatement MeasureTheory SymmetricPowerDeduction.Loc
set_option linter.unusedSectionVars false
noncomputable section
namespace CompletedLFunctionTheory.La
open WeilDeligneTheory WeilDeligneTheory.E
variable {x y : Pt} {s : G}
def eS (x : Pt) (ψ : AddChar x.K Circle) (θ : G → ℂ) : ℂ := deligneEpsilon x ψ (sd x ψ) θ
def lam (x y : Pt) (s : G) (ψ : AddChar x.K Circle) (ψ' : AddChar y.K Circle) : ℂ :=
  eS x ψ (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (triv y.W))) / eS y ψ' (triv y.W)
variable (hD : DeligneEpsilonExistsUnique₂) (hP : T.Psi)
include hD hP
theorem e_ind (h : Ov x y s) {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (g1 : GoodPsi x ψ) (k1 : GoodPsi y ψ')
    (ht : ∀ b, ψ' b = ψ (h.mid.tr y b)) {n θ} (hθ : IsCh y.k y.P n θ) :
    eS x ψ (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ)) = lam x y s ψ ψ' ^ n * eS y ψ' θ := by
  have g2 := (hP.sd x _ g1).1
  have k2 := (hP.sd y _ k1).1
  have iso : ∀ {m η}, IsCh y.k y.P m η → eS x ψ (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W η)) =
      deligneEpsilon h.mid ψ (sd x ψ) (induceCharacter (WW x.k y.P) y.W η) := fun hη =>
    (isEps hD).iso h.mid x.P x.max x.ov _ _ _ _ s⁻¹ (inv_mem h.mem) (by simp [Ov.mid, h.eq]) g1 g2
      ((isWeilCharacter_iff.1 hη).ind weil h.mid_le).isWeilCharacter₂
  have t1 := isCh_one_triv y
  have tn : IsCh y.k y.P n (∑ _i ∈ range n, triv y.W) := by
    obtain ⟨m, hm⟩ := Ch.sum (range n) fun _ _ => (⟨1, t1⟩ : Ch y _)
    have := (isWeilCharacter_iff.1 hm).one
    simp only [sum_const, card_range, Pi.smul_apply, (isWeilCharacter_iff.1 t1).one, nsmul_eq_mul, Nat.cast_one, mul_one,
      Nat.cast_inj] at this
    exact this ▸ hm
  have e := (isEps hD).ind h.mid y ψ ψ' _ _ n _ _ h.mid_le g1 ht g2 k2 hθ tn
  have : induceCharacter h.mid.W y.W (∑ _i ∈ range n, triv y.W) = ∑ _i ∈ range n, induceCharacter h.mid.W y.W (triv y.W) := by
    funext g
    have := (weil.sub _ y h.mid_le).2.choose_spec.2.2.2.1
    have : Fintype (h.mid.W ⧸ y.W.subgroupOf h.mid.W) := Fintype.ofFinite _
    by_cases hg : g ∈ h.mid.W
    · simp [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, finsum_eq_sum_of_fintype, mul_sum]
    · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
  rw [this, e_sum hD k1 k2 _ fun _ _ => ⟨1, t1⟩, e_sum hD (x := h.mid) g1 g2 _ fun _ _ =>
    ⟨_, ((isWeilCharacter_iff.1 t1).ind weil h.mid_le).isWeilCharacter₂⟩, prod_const, prod_const, card_range] at e
  rw [iso hθ, lam, iso t1, div_pow, div_mul_eq_mul_div]
  exact (eq_div_iff (pow_ne_zero _ (e_ne hD k1 k2 ⟨1, t1⟩))).2 e
theorem epsilon_induced_eq_lambda_pow_mul (h : Ov x y s) {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (g1 : GoodPsi x ψ) (k1 : GoodPsi y ψ')
    (ht : ∀ b, ψ' b = ψ (h.mid.tr y b)) (φ : Par y) (z : ℂ) :
    epsPsi x ψ (induceParameter₂ x y s φ) z = lam x y s ψ ψ' ^ parameterDim φ * epsPsi y ψ' φ z := by
  have g2 := (hP.sd x _ g1).1
  induction φ using Multiset.induction_on with
  | empty => simp [induceParameter₂, epsPsi]
  | cons a φ ih =>
    have e0 : induceParameter₂ x y s (a ::ₘ φ) = (show Par x from (induceIndecomposable x y s a.1).map fun c => (c, a.2)) + induceParameter₂ x y s φ :=
      Multiset.cons_bind ..
    have e1 : ∀ (u v : Par x) z, epsPsi x ψ (u + v) z = epsPsi x ψ u z * epsPsi x ψ v z := fun u v z => by simp [epsPsi]
    have e2 : ∀ (u v : Par y) z, epsPsi y ψ' (u + v) z = epsPsi y ψ' u z * epsPsi y ψ' v z := fun u v z => by simp [epsPsi]
    rw [e0, ← Multiset.singleton_add, e1, e2, ih, SymmetricPowerDeduction.Loc.parameterDim_add, pow_add, mul_mul_mul_comm]
    congr 1
    obtain ⟨⟨χ, j⟩, r⟩ := a
    obtain ⟨n, -, hn⟩ := χ.isB (b := True)
    have hd : parameterDim (l := locOf y) {((χ, j), r)} = n * (j + 1) := by
      change ({⌊(χ.1 1).re⌋₊ * (j + 1)} : Multiset ℕ).sum = _
      simp [hn.one]
    refine Eq.trans ?_ (congrArg (fun n => _ ^ n * _) hd.symm)
    change (((induceIndecomposable x y s (χ, j)).map fun c => (c, r)).map fun a : IrrF x × ℝ =>
      indecomposableEpsilon x ψ a.1 (z + a.2)).prod = _ * ({indecomposableEpsilon y ψ' (χ, j) (z + r)} : Multiset ℂ).prod
    simp only [induceIndecomposable, Multiset.map_map, Function.comp_def, indecomposableEpsilon_eq, Multiset.prod_map_mul, Multiset.prod_singleton,
      Multiset.prod_map_prod, prod_xf_induced h, e_seg hD hP g1 (ch_of_irreducible _), e_seg hD hP k1 (ch_of_irreducible _)]
    rw [← mul_assoc, pow_mul, ← card_range (j + 1), ← prod_const, card_range, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← (eps0_multiset_sum hD g1 g2 _ fun c => (ch_of_irreducible c).tw _).2, Multiset.sum_map_mul_right, (h.ind weil hn).sum_boundedConstituents]
    refine Eq.trans ?_ (e_ind hD hP h g1 k1 ht ((isWeilCharacter_iff.1 hn.isWeilCharacter₂).tw weil False.elim).isWeilCharacter₂)
    rw [show induceCharacter (WW x.k y.P) y.W _ = _ from induceCharacter_mul_norm (x := h.mid) h.mid_le hn.isWeilCharacter₂ _]
    unfold eS
    congr 1
    funext g
    by_cases hg : g ∈ x.W
    · simp only [restrictConjCharacter_of_mem hg, Pi.mul_apply, nrm, Ov.mid, h.deg weil]
      simp [mul_assoc, ← h.q]
    · simp [restrictConjCharacter_of_not_mem hg]
theorem eps_ne {ψ : AddChar x.K Circle} (g1 : GoodPsi x ψ) (φ : Par x) (z : ℂ) : epsPsi x ψ φ z ≠ 0 := by
  have g2 := (hP.sd x _ g1).1
  refine Multiset.prod_ne_zero fun e => ?_
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 e
  exact mul_ne_zero (e_ne hD g1 g2 (isLocalWeilCharacter_mul_segment (ch_of_irreducible a.1.1) _ _)) (prod_ne_zero_iff.2 fun i _ => xf_ne_zero _ _)
    ((indecomposableEpsilon_eq ψ a.1 _).symm.trans ha)
theorem ind_pair (h : Ov x y s) {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (g1 : GoodPsi x ψ) (k1 : GoodPsi y ψ')
    (ht : ∀ b, ψ' b = ψ (h.mid.tr y b)) (φ o : Par y) (ho : parameterDim o = 1) (z : ℂ) :
    epsPsi x ψ (induceParameter₂ x y s φ) z * epsPsi y ψ' o z ^ parameterDim φ = epsPsi x ψ (induceParameter₂ x y s o) z ^ parameterDim φ * epsPsi y ψ' φ z := by
  rw [epsilon_induced_eq_lambda_pow_mul hD hP h g1 k1 ht, epsilon_induced_eq_lambda_pow_mul hD hP h g1 k1 ht, ho, pow_one, mul_pow]; ring
end CompletedLFunctionTheory.La
