import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneRelations
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {a b : SymplecticIndex₂ n} {μ ν : Fin n → ℤ}
abbrev LA (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)
def xx (μ : Fin n → ℤ) : LA n := AddMonoidAlgebra.single μ 1
theorem monomial_xx_map_add (μ ν : Fin n → ℤ) : xx (μ + ν) = xx μ * xx ν := by simp [xx, AddMonoidAlgebra.single_mul_single]
theorem laurentMonomial_zero₃ : xx (0 : Fin n → ℤ) = 1 := rfl
theorem lift_laurentMonomial {B : Type} [Semiring B] [Algebra ℂ B] (f : Multiplicative (Fin n → ℤ) →* B) (μ) :
    AddMonoidAlgebra.lift ℂ B _ f (xx μ) = f (.ofAdd μ) := by simp [xx]
theorem laurentRing_induction_on_monomial {p : LA n → Prop} (h : ∀ μ, p (xx μ)) (add : ∀ x y, p x → p y → p (x + y))
    (sm : ∀ (c : ℂ) x, p x → p (c • x)) (x) : p x := AddMonoidAlgebra.induction_on x h add sm
def χ (t : Fin n → ℂˣ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun μ := ∏ i, t i ^ μ.toAdd i
  map_one' := by simp
  map_mul' _ _ := by simp [_root_.zpow_add, Finset.prod_mul_distrib]
theorem ev_l (i : Fin n) : ev (.inl i) = Pi.single i 1 := funext fun j => by simp [ev, Pi.single_apply]
theorem ev_r (i : Fin n) : ev (.inr i) = -Pi.single i 1 := funext fun j => by
  simp only [ev, Pi.single_apply, Pi.neg_apply]; split_ifs <;> simp_all
theorem hom_χ (g : Multiplicative (Fin n → ℤ) →* ℂˣ) : g = χ fun i => g (.ofAdd (ev (.inl i))) :=
  MonoidHom.ext fun μ => by
    have : μ = ∏ i, Multiplicative.ofAdd (ev (.inl i)) ^ μ.toAdd i := Multiplicative.toAdd.injective (funext fun j => by
      simp [toAdd_prod, ev_l, Pi.single_apply])
    conv_lhs => rw [this, map_prod]
    simp [χ]
def so (t : Fin n → ℂˣ) : SymplecticIndex₂ n → ℂˣ := Sum.elim t fun i => (t i)⁻¹
theorem χ_single (t : Fin n → ℂˣ) (i k) : χ t (.ofAdd (Pi.single i k)) = t i ^ k := by
  simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same]
theorem χ_ev (t : Fin n → ℂˣ) (c) : χ t (.ofAdd (ev c)) = so t c := by
  cases c <;> simp [ev_l, ev_r, so, χ_single]
def laurentEval (t : Fin n → ℂˣ) : LA n →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ _ ((Units.coeHom ℂ).comp (χ t))
theorem eva_monomial_eq_character (t : Fin n → ℂˣ) (μ) : laurentEval t (xx μ) = χ t (.ofAdd μ) := lift_laurentMonomial _ _
theorem laurent_eq_zero_of_eval_eq_zero {x : LA n} (h : ∀ t, laurentEval t x = 0) : x = 0 := by
  let f : (Fin n → ℤ) → ((Fin n → ℂˣ) →* ℂ) := fun μ => ⟨⟨fun t => χ t (.ofAdd μ), by simp [χ]⟩, fun _ _ => by
    simp [χ, mul_zpow, Finset.prod_mul_distrib]⟩
  have i : Function.Injective f := fun μ ν e => funext fun j => by
    have k : ∀ μ, f μ (Pi.mulSingle j (Units.mk0 2 two_ne_zero)) = 2 ^ μ j := fun μ => by
      simp only [f, χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Finset.prod_eq_single j (fun j _ e => by simp [e]) (by simp)]; simp
    have := congrArg norm ((k μ).symm.trans (e ▸ k ν))
    exact zpow_right_injective₀ two_pos (by norm_num) (by simpa using this : (2 : ℝ) ^ μ j = 2 ^ ν j)
  have := linearIndependent_iff.1 ((linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).comp f i) x.coeff (funext fun t => by
    simpa [laurentEval, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, Finsupp.sum, f] using h t)
  cases x; cases this; rfl
theorem laurent_ext_eval {x y : LA n} (h : ∀ t, laurentEval t x = laurentEval t y) : x = y :=
  sub_eq_zero.1 (laurent_eq_zero_of_eval_eq_zero fun t => by rw [map_sub, h, sub_self])
def standardWeightMonomial : Option (SymplecticIndex₂ n) → LA n := fun c => c.elim 1 fun c => xx (ev c)
theorem eva_zz_eq_soEig (t : Fin n → ℂˣ) (c) : laurentEval t (standardWeightMonomial c) = soEig t c := by
  rcases c with _ | c | c <;> simp [standardWeightMonomial, soEig, eva_monomial_eq_character, χ_ev, so]
def hA (k : ℤ) : LA n := if 0 ≤ k then MvPolynomial.aeval standardWeightMonomial (MvPolynomial.hsymm (Option (SymplecticIndex₂ n)) ℂ k.toNat) else 0
theorem laurentEval_completeHomogeneous (t : Fin n → ℂˣ) (k) : laurentEval t (hA k) = hc (soEig t) k := by
  unfold hA hc; split_ifs
  · rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← MvPolynomial.coe_aeval_eq_eval]; simp only [eva_zz_eq_soEig]; rfl
  · simp
def OrthogonalCharacterLaurent (μ : Fin n → ℤ) : LA n := (Matrix.of fun i j : Fin n => hA (μ i - i + j) - hA (μ i - i - j - 2)).det
theorem laurentEval_orthogonalCharacter (t : Fin n → ℂˣ) (μ) : laurentEval t (OrthogonalCharacterLaurent μ) = oddOrthogonalCharacter μ (soEig t) := by
  rw [OrthogonalCharacterLaurent, AlgHom.map_det, oddOrthogonalCharacter]; congr 1; ext i j; simp [laurentEval_completeHomogeneous]
def WeylDeterminantLaurent (r : Fin n → ℤ) : LA n := (Matrix.of fun i k : Fin n => xx (Pi.single k (r i)) - xx (Pi.single k (-r i - 1))).det
theorem laurentEval_weylDeterminant (t : Fin n → ℂˣ) (r) : laurentEval t (WeylDeterminantLaurent r) =
    (Matrix.of fun i k : Fin n => (t k : ℂ) ^ r i - (t k : ℂ) ^ (-r i - 1)).det := by
  rw [WeylDeterminantLaurent, AlgHom.map_det]; congr 1; ext i j; simp [eva_monomial_eq_character, χ_single]
theorem oddOrthogonalCharacter_perm (e : Equiv.Perm (Option (SymplecticIndex₂ n))) (y : Option (SymplecticIndex₂ n) → ℂ) : oddOrthogonalCharacter μ (y ∘ e) = oddOrthogonalCharacter μ y := by
  simp only [oddOrthogonalCharacter, hc_eq, completeHomogeneous_comp_equiv]
theorem hc_part {ι : Type} [Fintype ι] [DecidableEq ι] {y : ι → ℂ} (h : Function.Injective y) (k m : ℤ) (hm : 0 ≤ m)
    (e : m + 1 = Fintype.card ι + k) : hc y k = ∑ c, y c ^ m / ∏ l ∈ Finset.univ.erase c, (y c - y l) := by
  let f := (Fintype.equivFin ι).symm
  rw [hc_eq, ← completeHomogeneous_comp_equiv f, ← hc_eq, completeHomogeneous_eq_of_injective (h.comp f.injective) k m.toNat (by omega), GG]
  refine Fintype.sum_equiv f _ _ fun c => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg hm, WhittakerFunctionals.PP]
  congr 1
  exact Finset.prod_equiv f (by simp) fun _ _ => rfl
def ρ' (n : ℕ) : Fin n → ℤ := fun i => n - 1 - i
theorem oddOrthogonalCharacter_eq_eval_weylDeterminantLaurent {t : Fin n → ℂˣ} (h : Function.Injective (soEig t)) : ∃ c, ∀ μ : Fin n → ℤ, (∀ i, 0 ≤ μ i) →
    oddOrthogonalCharacter μ (soEig t) = laurentEval t (WeylDeterminantLaurent (μ + ρ' n)) * c := by
  let Q := fun c => ∏ l ∈ Finset.univ.erase c, (soEig t c - soEig t l)
  have z0 : ∀ c, soEig t c ≠ 0 := by rintro (_ | c | c) <;> simp [soEig]
  have hQ : ∀ k, Q (some (.inr k)) = Q (some (.inl k)) * (t k : ℂ) ^ (1 - 2 * n : ℤ) := fun k => by
    have s : ∀ c, soEig t ((Equiv.sumComm _ _).optionCongr c) = (soEig t c)⁻¹ := by
      rintro (_ | c | c) <;> simp [soEig]
    have p : ∏ l ∈ Finset.univ.erase (some (Sum.inl k)), soEig t l = (t k : ℂ)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ((Finset.mul_prod_erase _ (soEig t) (Finset.mem_univ (some (Sum.inl k)))).trans ?_)
      simp [Fintype.prod_option, soEig, ← Finset.prod_mul_distrib, -Finset.prod_inv_distrib]
    have t0 := (t k).ne_zero
    have : Q (some (.inr k)) = ∏ l ∈ Finset.univ.erase (some (Sum.inl k)),
        ((soEig t (some (.inl k)) - soEig t l) * (-(t k : ℂ)⁻¹) * (soEig t l)⁻¹) :=
      (Finset.prod_equiv (Equiv.sumComm _ _).optionCongr (by rintro (_ | c | c) <;> simp) fun l _ => by
        have := z0 l
        rw [s, show soEig t (some (.inl k)) = t k from rfl, show soEig t (some (.inr k)) = (t k : ℂ)⁻¹ by simp [soEig]]
        field_simp; ring).symm
    rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, p, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), mul_assoc]
    congr 1
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel, inv_inv]
    rw [← two_mul, Even.neg_pow (even_two_mul n), zpow_sub₀ t0, zpow_one, inv_pow, div_eq_inv_mul,
      show (2 * n : ℤ) = (2 * n : ℕ) by simp, zpow_natCast]
  refine ⟨(Matrix.of fun k j : Fin n => (t k : ℂ) ^ (n : ℤ) * ((t k : ℂ) ^ (j + 1 : ℤ) - (t k : ℂ) ^ (-j - 1 : ℤ)) /
    Q (some (.inl k))).det, fun μ hμ => ?_⟩
  rw [laurentEval_weylDeterminant, ← det_mul, oddOrthogonalCharacter]
  congr 1
  ext i j
  have := hμ i; have := i.2; have := j.2
  rw [of_apply, hc_part h _ (μ i - i + j + 2 * n) (by omega) (by simp; ring),
    hc_part h _ (μ i - i - j - 2 + 2 * n) (by omega) (by simp; ring), ← Finset.sum_sub_distrib, Fintype.sum_option,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib, mul_apply]
  simp only [← sub_div]
  rw [show soEig t none = 1 from rfl, _root_.one_zpow, _root_.one_zpow, sub_self, zero_div, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ / Q _ + _ / Q _ = _
  have t0 := (t k).ne_zero
  simp only [hQ, soEig, Option.elim, Sum.elim_inl, Sum.elim_inr, Units.val_inv_eq_inv_val, of_apply, Pi.add_apply, ρ',
    _root_.inv_zpow', zpow_add₀ t0, zpow_sub₀ t0, _root_.zpow_neg, zpow_one, two_mul, zpow_ofNat]
  have := zpow_ne_zero (μ i) t0; have := zpow_ne_zero i t0; have := zpow_ne_zero j t0; have := zpow_ne_zero n t0
  field_simp; ring
theorem oddOrthogonalCharacter_zero (y : Option (SymplecticIndex₂ n) → ℂ) : oddOrthogonalCharacter (0 : Fin n → ℤ) y = 1 := by
  rw [oddOrthogonalCharacter, det_of_isUpperTriangular fun i j hij => by
    have : (j : ℕ) < i := hij
    rw [of_apply, hc_eq, hc_eq, if_neg (by simp; omega), if_neg (by simp; omega), sub_self]]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [of_apply, hc_eq, hc_eq, if_pos (by simp), if_neg (by simp; omega)]; simp [completeHomogeneous_zero₂]
theorem weyl (h : ∀ i, 0 ≤ μ i) : OrthogonalCharacterLaurent μ * WeylDeterminantLaurent (ρ' n) = WeylDeterminantLaurent (μ + ρ' n) := by
  let Δ : LA n := ∏ c, ∏ l ∈ Finset.univ.erase c, (standardWeightMonomial c - standardWeightMonomial l)
  have e : ∀ t, laurentEval t Δ ≠ 0 ↔ Function.Injective (soEig t) := fun t => by
    simp only [Δ, map_prod, map_sub, eva_zz_eq_soEig, Finset.prod_ne_zero_iff, sub_ne_zero, Finset.mem_univ, Finset.mem_erase]
    exact ⟨fun H c l e => by_contra fun z => H c trivial l ⟨Ne.symm z, trivial⟩ e, fun H c _ l z e => z.1 (H e).symm⟩
  have h0 : Δ ≠ 0 := fun z => (e fun i => Units.mk0 2 two_ne_zero ^ (i + 1 : ℤ)).2 (fun c l y => by
    have k : ∀ c, ‖soEig (fun i : Fin n => Units.mk0 (2 : ℂ) two_ne_zero ^ (i + 1 : ℤ)) c‖ =
        2 ^ (c.elim 0 (wtL fun i : Fin n => (i + 1 : ℤ))) := by
      rintro (_ | c | c) <;> simp [soEig, wtL, -neg_add_rev]
    have := zpow_right_injective₀ two_pos (by norm_num) ((k c).symm.trans ((congrArg norm y).trans (k l)))
    rcases c with _ | c | c <;> rcases l with _ | l | l <;> simp [wtL, Fin.ext_iff] at this ⊢ <;> omega) (by simp [z])
  refine mul_right_cancel₀ h0 (laurent_ext_eval fun t => ?_)
  by_cases z : laurentEval t Δ = 0
  · simp [z]
  obtain ⟨c, hc⟩ := oddOrthogonalCharacter_eq_eval_weylDeterminantLaurent ((e t).1 z)
  have := hc 0 fun _ => le_rfl
  rw [oddOrthogonalCharacter_zero, zero_add] at this
  rw [map_mul, map_mul, map_mul, laurentEval_orthogonalCharacter, hc μ h, mul_assoc _ c, mul_comm c, ← this, mul_one]
theorem map_weylDeterminant_of_antisymm {m : ℕ} (φ : LA (m + 1) →ₗ[ℂ] ℂ)
    (h1 : ∀ (i : Fin m) ν, φ (xx (ν ∘ Equiv.swap i.castSucc i.succ)) = -φ (xx ν))
    (h2 : ∀ ν, φ (xx (Function.update ν (Fin.last m) (-ν (Fin.last m) - 1))) = -φ (xx ν)) (r : Fin (m + 1) → ℤ) :
    φ (WeylDeterminantLaurent r) = ((m + 1).factorial * 2 ^ (m + 1) : ℕ) * φ (xx r) := by
  have p : ∀ (σ : Equiv.Perm (Fin (m + 1))) ν, φ (xx (ν ∘ σ)) = (Equiv.Perm.sign σ : ℤ) * φ (xx ν) := fun σ => by
    have : σ ∈ Submonoid.closure _ := Equiv.Perm.mclosure_swap_castSucc_succ m ▸ Submonoid.mem_top σ
    induction this using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; intro ν; rw [h1, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]; simp
    | one => simp
    | mul x y _ _ a b => intro ν; rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, b, a]; simp; ring
  have ss : ∀ σ : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := fun σ => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have f : ∀ j ν, φ (xx (Function.update ν j (-ν j - 1))) = -φ (xx ν) := fun j ν => by
    have := h2 (ν ∘ Equiv.swap j (Fin.last m))
    rw [show Function.update (ν ∘ Equiv.swap j (Fin.last m)) (Fin.last m) _ =
      Function.update ν j (-ν j - 1) ∘ Equiv.swap j (Fin.last m) by
        rw [Function.update_comp_equiv]; simp, p, p] at this
    rw [← one_mul (φ _), ← ss (Equiv.swap j (Fin.last m)), mul_assoc, this, mul_neg, ← mul_assoc, ss, one_mul]
  have g : ∀ (a : Fin (m + 1) → ℤ) (S : Finset (Fin (m + 1))) ν, (∀ k ∈ S, ν k = 0) →
      φ (xx ν * ∏ k ∈ S, (xx (Pi.single k (a k)) - xx (Pi.single k (-a k - 1)))) =
        2 ^ S.card * φ (xx (ν + ∑ k ∈ S, Pi.single k (a k))) := fun a S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      intro ν h
      have z : ∀ c, ∀ l ∈ S, (ν + Pi.single k c : Fin (m + 1) → ℤ) l = 0 := fun c l hl => by
        simp [h l (Finset.mem_insert_of_mem hl), Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hk)]
      rw [Finset.prod_insert hk, ← mul_assoc, mul_sub, sub_mul, map_sub, ← monomial_xx_map_add, ← monomial_xx_map_add, ih _ (z _), ih _ (z _),
        Finset.sum_insert hk, Finset.card_insert_of_notMem hk, ← add_assoc]
      rw [show (ν + Pi.single k (-a k - 1) + ∑ k ∈ S, Pi.single k (a k) : Fin (m + 1) → ℤ) = Function.update
        (ν + Pi.single k (a k) + ∑ k ∈ S, Pi.single k (a k)) k
        (-(ν + Pi.single k (a k) + ∑ k ∈ S, Pi.single k (a k) : Fin (m + 1) → ℤ) k - 1) from funext fun l => by
          by_cases e : l = k
          · subst e; simp [h l (Finset.mem_insert_self _ _), Pi.single_apply, hk]
          · simp [e], f]
      ring
  rw [WeylDeterminantLaurent, det_apply', map_sum]
  simp only [of_apply]
  rw [Finset.sum_congr rfl fun σ _ => show _ = 2 ^ (m + 1) * φ (xx r) by
    have := g (r ∘ σ) Finset.univ 0 (by simp)
    rw [laurentMonomial_zero₃, one_mul, Finset.univ_sum_single, zero_add, p] at this
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    simp only [Function.comp, Finset.card_univ, Fintype.card_fin] at this
    rw [this, mul_left_comm, ← mul_assoc _ _ (φ _), ss, one_mul]]
  simp [Fintype.card_perm, mul_assoc]
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
