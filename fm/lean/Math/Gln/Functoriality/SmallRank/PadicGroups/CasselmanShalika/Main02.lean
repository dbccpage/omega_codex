import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.VanishingStatement
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.JacquetModuleFunctional
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.MaximalCompactGenerators
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneRelations
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriStatements
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.CharacterFormula
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.SymplecticWeylFormula
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.HeckeRelationStatements
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AdjacentPairDatum
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.WeylCharacterFormula
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneData
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AffineRootMatrices
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AffineRootBounds
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Transfer
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneIndex
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AlcoveWalkInjectivity
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {μ ν : Fin n → ℤ}
theorem D_of (h : Antitone μ) (h0 : 0 ≤ lastZ μ) : Fr.D μ := fun i j l => by
  have p : ∀ k, 0 ≤ μ k := fun k => h0.trans (lastEntry_le_of_antitone h k)
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp only [Fr.W, pp, wG, wtL, wtB, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at l ⊢
  · exact h (show j ≤ i by rw [Fin.le_def]; omega)
  · omega
  · have := p i; omega
  · have := p i; have := p j; omega
  · exact neg_le_neg (h (show i ≤ j by rw [Fin.le_def]; omega))
  · have := p i; omega
  · have := p j; omega
  · omega
  · omega
theorem D.add (h : Fr.D μ) (h' : Fr.D ν) : Fr.D (μ + ν) := fun i j l => by
  rw [Fr.W_add, Fr.W_add]; exact add_le_add (h i j l) (h' i j l)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
theorem functional_iwahori_projection_dominant (hν : Fr.D ν) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) {X : Type} [AddCommGroup X] [Module ℂ X]
    (L : V →ₗ[ℂ] X) (hL : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, L (π u z) = L z) :
    L (ej hs I_cpt (π (tU ν) y)) = L (π (tU ν) y) :=
  master hs I_cpt L _ fun j hj => by
    obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := fact j hj
    have N : (0 : ℤ) ≤ 2 * n + 1 := by positivity
    have hb : Bd (Pg 1 (Fr.W ν)) l := bd_of fun i k => by
      rcases lt_trichotomy (pp i) (pp k) with x | x | x
      · refine .inr ⟨-1, by simpa using (mem_I.1 l1).2 i k x, ?_⟩
        have h1 := hν i k x; have := neg_le_position_and_le i; have := neg_le_position_and_le k
        simp only [Pg, Equiv.Perm.one_apply]; nlinarith [mul_nonneg N (sub_nonneg.2 h1)]
      · obtain rfl := eq_iff_position_eq.2 x
        exact .inr ⟨0, by simpa using (mem_I.1 l1).1 i i, by simp⟩
      · exact .inl (l2 i k x)
    have := (Fr.mon_t (v := v) ν).bd hb
    rw [pi_mul, hL u u1 u2, ← pi_mul, show l * tU ν = tU ν * ((tU ν)⁻¹ * l * tU ν) by group, pi_mul, hy _ this]
theorem iwahoriTranslationOperator_val (μ) (y : fx π (UnitaryIwahori n v)) : (IwahoriTranslationOperator hs μ y : V) = (qv v : ℂ) ^ hρU μ • ej hs I_cpt (π (tU μ) y) := rfl
theorem hρU_add : hρU (μ + ν) = hρU μ + hρU ν := by simp [hρU, mul_add, Finset.sum_add_distrib]
theorem qc0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
theorem iwahoriTranslationOperator_comp (hμ : Fr.D μ) (hν : Fr.D ν) (y : fx π (UnitaryIwahori n v)) : IwahoriTranslationOperator hs μ (IwahoriTranslationOperator hs ν y) = IwahoriTranslationOperator hs (μ + ν) y :=
  Subtype.ext (by
    have := functional_iwahori_projection_dominant hs hν y.2 (ej hs I_cpt ∘ₗ π (tU μ)) fun u hu hI z => Fr.kn hs hμ hu hI z
    simp only [LinearMap.comp_apply] at this
    rw [iwahoriTranslationOperator_val, iwahoriTranslationOperator_val, iwahoriTranslationOperator_val, map_smul, map_smul, this, ← pi_mul, ← Fr.unitaryTorus_add, hρU_add, zpow_add₀ qc0, mul_smul])
theorem exθ [FiniteDimensional ℂ (fx π (UnitaryIwahori n v))] (inj : ∀ μ, ∀ y ∈ fx π (UnitaryIwahori n v), ej hs I_cpt (π (tU μ) y) = 0 → y = 0) :
    ∃ θ : Multiplicative (Fin n → ℤ) →* Module.End ℂ (fx π (UnitaryIwahori n v)), ∀ μ, Fr.D μ → θ (.ofAdd μ) = IwahoriTranslationOperator hs μ := by
  have un : ∀ μ, IsUnit (IwahoriTranslationOperator hs μ) := fun μ => (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun y e =>
    Subtype.ext (inj μ _ y.2 ((smul_eq_zero.1 (congrArg Subtype.val e)).resolve_left (zpow_ne_zero _ qc0))))
  obtain ⟨u, hu⟩ := extend Fr.D (fun μ => (un μ).unit) (fun _ _ => D.add) (fun μ ν x y => Units.ext (LinearMap.ext fun z => by
      simp only [Units.val_mul, IsUnit.unit_spec, Module.End.mul_apply]; exact (iwahoriTranslationOperator_comp hs x y z).symm)) fun μ => by
    obtain ⟨k, x, y⟩ := ((Fr.eventually_cocharacterWeight_add_le μ 0).and (Fr.eventually_cocharacterWeight_add_le (n := n) 0 0)).exists
    exact ⟨k • lB n, fun i j l => by simpa using y i j l, by rw [add_comm]; exact fun i j l => by simpa using x i j l⟩
  exact ⟨(Units.coeHom _).comp u, fun μ h => congrArg Units.val (hu μ h)⟩
theorem zs {ι : Type} (s : Finset ι) {q : ℂ} (hq : q ≠ 0) (f : ι → ℤ) : q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ hq, ih]
theorem δU_eq (μ : Fin n → ℤ) : (δU v μ : ℂ) = (qv v : ℂ) ^ (-hρU μ) := by
  rw [δU, hρU, ← Finset.sum_neg_distrib, zs _ qc0, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_zpow]; congr 1; ring
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.SymplecticAlternant₂
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic UnitaryLift.SymplecticWeylCharacter
variable {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν : Fin n → ℤ} {M : Type} [AddCommGroup M] [Module ℂ M]
theorem symplecticCharacter_perm (e : Equiv.Perm (SymplecticIndex₂ n)) (y : SymplecticIndex₂ n → ℂ) : symplecticCharacter μ (y ∘ e) = symplecticCharacter μ y := by
  have : ∀ k, hc (y ∘ e) k = hc y k := fun k => by
    unfold hc; split_ifs
    · rw [← MvPolynomial.eval_rename, MvPolynomial.rename_hsymm]
    · rfl
  simp only [symplecticCharacter, this]
theorem rA_SA_eq_self (h : a ≠ b) (μ) : rA h (SymplecticDeterminantCharacter μ) = SymplecticDeterminantCharacter μ := laurent_ext_eval fun t => by
  have k : ∀ x, laurentEval t (rA h x) = laurentEval (fun i => so t (τ h (.inl i))) x := laurentRing_induction_on_monomial (fun ν => by
    let g : Multiplicative (Fin n → ℤ) →* ℂˣ := ⟨⟨fun μ => χ t (.ofAdd (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.rf h μ.toAdd)), by
      simp [rf_eq_self_of_wtL_eq h (μ := 0) (by cases a <;> cases b <;> simp [SymplecticTransfer.wtL])]⟩, fun _ _ => by simp [rootReflection_add]⟩
    have := DFunLike.congr_fun (hom_χ g) (.ofAdd ν)
    simp only [g, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, rootReflection_basisVector, χ_ev] at this
    rw [rA_monomial_eq_monomial_rf, eva_monomial_eq_character, eva_monomial_eq_character, this]) (fun x y p q => by simp [p, q]) fun c x p => by simp [p]
  have s : ∀ c, symplecticEigenvalues t c = so t c := by rintro (c | c) <;> rfl
  have s' : ∀ c, so t c.swap = (so t c)⁻¹ := by rintro (c | c) <;> simp [so]
  rw [k, evalTorus_symplecticCharacter, evalTorus_symplecticCharacter, ← symplecticCharacter_perm (τ h) (symplecticEigenvalues t)]
  congr 1; funext c
  rcases c with c | c
  · exact (s _).symm
  · rw [Function.comp, s, show Sum.inr c = Sum.swap (.inl c) from rfl, τ_swap, s']
    rfl
theorem rank1C (h : a ≠ b) (act : LA n →ₐ[ℂ] Module.End ℂ M) (Λ : M →ₗ[ℂ] ℂ) (S : Submodule ℂ M)
    (h1 : ∀ z, SymplecticTransfer.wtL z a = SymplecticTransfer.wtL z b → ∀ y ∈ S, act (xx z) y ∈ S) (h2 : ∀ y ∈ S,
      act (xx (ev a)) y + act (xx (ev b)) y ∈ S ∧ Λ (act (xx (ev b)) y) = 0) :
    (∀ x, rA h x = x → ∀ y ∈ S, act x y ∈ S) ∧ ∀ μ, ∀ y ∈ S,
      Λ (act (xx (μ + ev b)) y) + Λ (act (xx (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.rf h μ + ev b)) y) = 0 := by
  let B : Subalgebra ℂ (LA n) :=
    { carrier := {x | ∀ y ∈ S, act x y ∈ S}
      mul_mem' := fun p q y hy => by rw [map_mul]; exact p _ (q y hy)
      add_mem' := fun p q y hy => by rw [map_add]; exact add_mem (p y hy) (q y hy)
      algebraMap_mem' := fun c y hy => by rw [AlgHom.commutes]; exact S.smul_mem c hy }
  have s : xx (ev a) + xx (ev b) ∈ B := fun y hy => by rw [map_add]; exact (h2 y hy).1
  have iv : ∀ k : ℤ, xx (k • (ev a + ev b)) ∈ B := fun k => h1 _ (by
    have := LocalHarmonicAnalysis.CasselmanShalikaSymplectic.weight_rootReflection (μ := k • (ev a + ev b)) h a
    rwa [rf_map_zsmul, rootReflection_add, rootReflection_basisVector, rootReflection_basisVector, τ_a, τ_b, add_comm] at this)
  have P0 : ∀ k : ℕ, xx ((k : ℤ) • ev a) + xx ((k : ℤ) • ev b) ∈ B := fun k => by
    induction k using Nat.twoStepInduction with
    | zero => simpa [laurentMonomial_zero₃] using add_mem B.one_mem B.one_mem
    | one => simpa using s
    | more k p q =>
      convert sub_mem (mul_mem s q) (mul_mem (iv 1) p) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_smul, one_smul, two_smul, monomial_xx_map_add]; ring
  have P : ∀ k : ℤ, xx (k • ev a) + xx (k • ev b) ∈ B := fun k => by
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact P0 k
    · convert mul_mem (iv (-k)) (P0 k) using 1
      rw [mul_add, ← monomial_xx_map_add, ← monomial_xx_map_add, add_comm]; congr 2 <;> module
  have pw : ∀ μ, xx μ + xx (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.rf h μ) ∈ B := fun μ => by
    obtain ⟨k, z, e, rfl⟩ := LocalHarmonicAnalysis.CasselmanShalikaSymplectic.split h μ
    rw [rootReflection_add, rf_eq_self_of_wtL_eq h e, rf_map_zsmul, rootReflection_basisVector, τ_a, monomial_xx_map_add, monomial_xx_map_add, ← mul_add]
    exact mul_mem (h1 z e) (P k)
  refine ⟨fun x e => ?_, fun μ y hy => ?_⟩
  · have : x + rA h x ∈ B := laurentRing_induction_on_monomial (p := fun x => x + rA h x ∈ B) (fun μ => rA_monomial_eq_monomial_rf h μ ▸ pw μ)
      (fun x y p q => by rw [map_add, add_add_add_comm]; exact add_mem p q)
      (fun c x p => by rw [map_smul, ← smul_add]; exact B.smul_mem p c) x
    have := B.smul_mem this 2⁻¹
    rwa [e, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  rw [← map_add, ← LinearMap.add_apply, ← map_add]
  rw [monomial_xx_map_add, monomial_xx_map_add, ← add_mul, mul_comm, map_mul]
  simpa using (h2 _ (pw μ y hy)).2
def SymplecticAlternantDet (r : Fin n → ℤ) : LA n := (Matrix.of fun i k : Fin n => xx (Pi.single k (r i)) - xx (Pi.single k (-r i))).det
def ρC (n : ℕ) : Fin n → ℤ := fun i => n - i
theorem alternant_eq_symplecticAlternantDet (μ : Fin n → ℤ) : SymplecticWeylCharacter.AA μ = SymplecticAlternantDet (μ + ρC n) := by
  rw [SymplecticWeylCharacter.AA, SymplecticAlternantDet]; congr 1; ext i j : 2; simp only [of_apply, Pi.add_apply, ρC, add_sub_assoc]
theorem apply_symplecticAlternant_of_antisymm {m : ℕ} (φ : LA (m + 1) →ₗ[ℂ] ℂ)
    (h1 : ∀ (i : Fin m) ν, φ (xx (ν ∘ Equiv.swap i.castSucc i.succ)) = -φ (xx ν))
    (h2 : ∀ ν, φ (xx (Function.update ν (Fin.last m) (-ν (Fin.last m)))) = -φ (xx ν)) (r : Fin (m + 1) → ℤ) :
    φ (SymplecticAlternantDet r) = ((m + 1).factorial * 2 ^ (m + 1) : ℕ) * φ (xx r) := by
  have p : ∀ (σ : Equiv.Perm (Fin (m + 1))) ν, φ (xx (ν ∘ σ)) = (Equiv.Perm.sign σ : ℤ) * φ (xx ν) := fun σ => by
    have : σ ∈ Submonoid.closure _ := Equiv.Perm.mclosure_swap_castSucc_succ m ▸ Submonoid.mem_top σ
    induction this using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; intro ν; rw [h1, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]; simp
    | one => simp
    | mul x y _ _ a b => intro ν; rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, b, a]; simp; ring
  have ss : ∀ σ : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := fun σ => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have f : ∀ j ν, φ (xx (Function.update ν j (-ν j))) = -φ (xx ν) := fun j ν => by
    have := h2 (ν ∘ Equiv.swap j (Fin.last m))
    rw [show Function.update (ν ∘ Equiv.swap j (Fin.last m)) (Fin.last m) _ =
      Function.update ν j (-ν j) ∘ Equiv.swap j (Fin.last m) by
        rw [Function.update_comp_equiv]; simp, p, p] at this
    rw [← one_mul (φ _), ← ss (Equiv.swap j (Fin.last m)), mul_assoc, this, mul_neg, ← mul_assoc, ss, one_mul]
  have g : ∀ (a : Fin (m + 1) → ℤ) (S : Finset (Fin (m + 1))) ν, (∀ k ∈ S, ν k = 0) →
      φ (xx ν * ∏ k ∈ S, (xx (Pi.single k (a k)) - xx (Pi.single k (-a k)))) =
        2 ^ S.card * φ (xx (ν + ∑ k ∈ S, Pi.single k (a k))) := fun a S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      intro ν h
      have z : ∀ c, ∀ l ∈ S, (ν + Pi.single k c : Fin (m + 1) → ℤ) l = 0 := fun c l hl => by
        simp [h l (Finset.mem_insert_of_mem hl), Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hk)]
      rw [Finset.prod_insert hk, ← mul_assoc, mul_sub, sub_mul, map_sub, ← monomial_xx_map_add, ← monomial_xx_map_add, ih _ (z _), ih _ (z _),
        Finset.sum_insert hk, Finset.card_insert_of_notMem hk, ← add_assoc]
      rw [show (ν + Pi.single k (-a k) + ∑ k ∈ S, Pi.single k (a k) : Fin (m + 1) → ℤ) = Function.update
        (ν + Pi.single k (a k) + ∑ k ∈ S, Pi.single k (a k)) k
        (-(ν + Pi.single k (a k) + ∑ k ∈ S, Pi.single k (a k) : Fin (m + 1) → ℤ) k) from funext fun l => by
          by_cases e : l = k
          · subst e; simp [h l (Finset.mem_insert_self _ _), Pi.single_apply, hk]
          · simp [e], f]
      ring
  rw [SymplecticAlternantDet, det_apply', map_sum]
  simp only [of_apply]
  rw [Finset.sum_congr rfl fun σ _ => show _ = 2 ^ (m + 1) * φ (xx r) by
    have := g (r ∘ σ) Finset.univ 0 (by simp)
    rw [laurentMonomial_zero₃, one_mul, Finset.univ_sum_single, zero_add, p] at this
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    simp only [Function.comp, Finset.card_univ, Fintype.card_fin] at this
    rw [this, mul_left_comm, ← mul_assoc _ _ (φ _), ss, one_mul]]
  simp [Fintype.card_perm, mul_assoc]
theorem vec1 {m : ℕ} (i : Fin m) (h) (ν : Fin (m + 1) → ℤ) : LocalHarmonicAnalysis.CasselmanShalikaSymplectic.rf (a := .inl i.castSucc) (b := .inl i.succ) h
    (-ρC _ + ν - ev (.inl i.succ)) + ev (.inl i.succ) = -ρC _ + ν ∘ Equiv.swap i.castSucc i.succ := funext fun j => by
  have ne := (Fin.castSucc_lt_succ (i := i)).ne
  simp only [Pi.add_apply, rf_apply_eq_sub_weight_mul, SymplecticTransfer.wtL, ε, ev_l, ρC, Function.comp, Sum.elim_inl, Pi.sub_apply, Pi.neg_apply,
    Pi.single_apply, Equiv.swap_apply_def, Sum.inl.injEq, Sum.swap_inl, reduceCtorEq, or_false]
  split_ifs <;> simp_all <;> ring
theorem vec2 {m : ℕ} (h) (ν : Fin (m + 1) → ℤ) : LocalHarmonicAnalysis.CasselmanShalikaSymplectic.rf (a := .inl (Fin.last m)) (b := .inr (Fin.last m)) h
    (-ρC _ + ν - ev (.inr (Fin.last m))) + ev (.inr (Fin.last m)) =
      -ρC _ + Function.update ν (Fin.last m) (-ν (Fin.last m)) :=
  funext fun j => by
    simp only [Pi.add_apply, Pi.sub_apply, rf_apply_eq_sub_weight_mul, SymplecticTransfer.wtL, ε, ev_r, ρC, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.single_apply, Function.update_apply, Sum.inl.injEq, Sum.swap_inl, Sum.swap_inr, reduceCtorEq, or_self]
    split_ifs <;> simp_all <;> ring
end UnitaryLift.UnitaryCasselmanShalika₂.SymplecticAlternant₂
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic UnitaryLift.SymplecticWeylCharacter UnitaryLift.UnitaryCasselmanShalika₂.SymplecticAlternant₂
theorem algC : StAlgC := by
  intro m M _ _ _ act Λ S H1 H2 W hW h1 one
  obtain ⟨t, l, l0, l1, l2⟩ := exists_t act (W := W) fun z => by simp [z] at h1
  refine ⟨t, l, l0, l1, fun μ ha hl => ?_⟩
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    have : lastZ μ = μ (Fin.last m) := by
      simp [lastZ, eA, dotProduct, Fin.sum_univ_castSucc, fun i : Fin m => i.2.ne]
    exact (this ▸ hl).trans (ha (Fin.le_last i))
  have n1 : ∀ i : Fin m, (Sum.inl i.castSucc : SymplecticIndex₂ (m + 1)) ≠ .inl i.succ := fun i => by
    simpa using (Fin.castSucc_lt_succ (i := i)).ne
  have n2 : (Sum.inl (Fin.last m) : SymplecticIndex₂ (m + 1)) ≠ .inr (Fin.last m) := by simp
  have R1 := fun i => rank1C (n1 i) act Λ _ (fun z e => (H1 i).1 z (by simpa [SymplecticTransfer.wtL] using e))
    (by simpa only [ev_l, eI] using (H1 i).2)
  have R2 := rank1C n2 act Λ _ (fun z e => H2.1 z (by simp [SymplecticTransfer.wtL] at e; omega)) (by simpa only [ev_l, ev_r, eI] using H2.2)
  have c : act (SymplecticDeterminantCharacter μ) W = Λ (act (SymplecticDeterminantCharacter μ) W) • W := sub_eq_zero.1 (one _ (fun i => sub_mem (by
    induction i using Fin.lastCases with
    | last => exact R2.1 _ (rA_SA_eq_self _ _) _ (hW _)
    | cast i => exact (R1 i).1 _ (rA_SA_eq_self _ _) _ (hW _)) (Submodule.smul_mem _ _ (hW i))) (by simp [h1]))
  obtain ⟨φ, hφ⟩ : ∃ φ : LA (m + 1) →ₗ[ℂ] ℂ, ∀ x, φ x = Λ (act (xx (-ρC _) * x) W) :=
    ⟨Λ ∘ₗ LinearMap.applyₗ W ∘ₗ act.toLinearMap ∘ₗ LinearMap.mulLeft ℂ (xx (-ρC _)), fun _ => rfl⟩
  have A := apply_symplecticAlternant_of_antisymm φ (fun i ν => by
    have := (R1 i).2 (-ρC _ + ν - ev (.inl i.succ)) W (hW _)
    rw [sub_add_cancel, SymplecticAlternant₂.vec1] at this
    rw [hφ, hφ, ← monomial_xx_map_add, ← monomial_xx_map_add, eq_neg_of_add_eq_zero_right this]) fun ν => by
    have := R2.2 (-ρC _ + ν - ev (.inr (Fin.last m))) W (hW _)
    rw [sub_add_cancel, SymplecticAlternant₂.vec2] at this
    rw [hφ, hφ, ← monomial_xx_map_add, ← monomial_xx_map_add, eq_neg_of_add_eq_zero_right this]
  have a1 := A (μ + ρC _)
  have a2 := A (ρC _)
  have w := weyl_character_mul_alternant_zero hμ
  rw [alternant_eq_symplecticAlternantDet, alternant_eq_symplecticAlternantDet, zero_add] at w
  rw [hφ, hφ, ← monomial_xx_map_add, neg_add_cancel, laurentMonomial_zero₃, map_one, Module.End.one_apply, h1] at a2
  rw [← w, hφ, hφ, ← monomial_xx_map_add, neg_add_cancel_comm_assoc, mul_comm (SymplecticDeterminantCharacter μ), ← mul_assoc, map_mul,
    Module.End.mul_apply, c, map_smul, map_smul, a2, ← l2 _ _ c, evalTorus_symplecticCharacter, smul_eq_mul, mul_one, mul_comm] at a1
  exact (mul_left_cancel₀ (by exact_mod_cast by positivity) a1).symm
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] {m : ℕ}
theorem cs_ne (i : Fin m) : (Sum.inl i.castSucc : SymplecticIndex₂ (m + 1)) ≠ Sum.inl i.succ := by
  simp [Fin.ext_iff]
theorem cs_ne' (i : Fin m) : (Sum.inl i.succ : SymplecticIndex₂ (m + 1)) ≠ (Sum.inl i.castSucc : SymplecticIndex₂ (m + 1)).swap := by simp
def simpleReflection (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] (i : Fin m) : OddUnitaryAtPlace (m + 1) v := sA (cs_ne i) (cs_ne' i)
def lastIndexMonomial (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] (m : ℕ) : OddUnitaryAtPlace (m + 1) v :=
  mA (Sum.inl (Fin.last m)) 1 one_ne_zero
theorem K_of_mon {n : ℕ} {g : OddUnitaryAtPlace n v} {σ} (h : Mon g σ fun _ => 0) : g ∈ OddUnitaryIntegralSubgroup n v :=
  mem_oddUnitaryIntegralSubgroup_iff.2 fun i j => by rw [h.1]; split_ifs <;> simp
theorem mAl_K : lastIndexMonomial v m ∈ OddUnitaryIntegralSubgroup (m + 1) v := by
  unfold lastIndexMonomial
  have := monomial_monomialElement (v := v) (Sum.inl (Fin.last m)) one_ne_zero (k := 0) (by simp)
  exact K_of_mon (by simpa using this)
theorem sAi_K (i : Fin m) : simpleReflection v i ∈ OddUnitaryIntegralSubgroup (m + 1) v := K_of_mon (mon_sA _ _)
theorem τ_eq (b : ℕ) (hb : b + 1 < m + 1) (h : (Sum.inr ⟨b + 1, hb⟩ : SymplecticIndex₂ (m + 1)) ≠ Sum.inr ⟨b, by omega⟩)
    (h' : (Sum.inl ⟨b, by omega⟩ : SymplecticIndex₂ (m + 1)) ≠ Sum.inl ⟨b + 1, hb⟩) : τ h = τ h' := Equiv.ext fun c => by
  simp only [τ_apply, τf]
  rcases c with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [Fin.ext_iff]
theorem mem_fixedSubspace_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} {g : OddUnitaryAtPlace n v}
    {y : fx π (UnitaryIwahori n v)} : y ∈ IwahoriFixedVectorsFixedBy π g ↔ π g y.1 = y.1 := by simp [IwahoriFixedVectorsFixedBy, sub_eq_zero]
theorem stab_K {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace (m + 1) v) V} {y : V}
    (hI : y ∈ fx π (UnitaryIwahori (m + 1) v)) (hA : ∀ i, π (simpleReflection v i) y = y) (hB : π (lastIndexMonomial v m) y = y) :
    y ∈ fx π (OddUnitaryIntegralSubgroup (m + 1) v) := by
  let Γ : Subgroup (OddUnitaryAtPlace (m + 1) v) := ⟨⟨⟨{g | π g y = y}, fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, pi_mul] at *; rw [hb, ha]⟩, by simp⟩, fun {a} ha => by
      have := pi_inv (π := π) a y; rwa [show π a y = y from ha] at this⟩
  have sI : ∀ i : Fin m, simpleReflection v i ∈ Γ := hA
  refine fun k hk => maximalCompact_generated_iwahori_reflections Γ hI (fun a b h e hw => ?_) (fun a hw => ?_) hk
  · rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩ <;> simp [wtB] at hw
    · obtain rfl : b = a + 1 := by omega
      exact sI ⟨a, by omega⟩
    · omega
    · omega
    · obtain rfl : a = b + 1 := by omega
      have h' := cs_ne (m := m) ⟨b, by omega⟩; have e' := cs_ne' (m := m) ⟨b, by omega⟩
      have T : τG h = τG h' := by
        unfold τG; rw [τ_eq b ha h h']
      have M := (mon_sA (v := v) h' e').mul (mon_sA h e)
      rw [← T, show τG h * τG h = 1 from Equiv.ext fun i => τG_τG h i] at M
      have kI : sA h' e' * sA h e ∈ UnitaryIwahori (m + 1) v := by
        have := (M.bd0 (by simp) pp); exact this
      have e1 : (sA h e : OddUnitaryAtPlace (m + 1) v) = sA h' e' * (sA h' e' * sA h e) := by
        rw [← mul_assoc, show sA h' e' * sA h' e' = (1 : OddUnitaryAtPlace (m + 1) v) by
          have := mul_inv_cancel (sA h' e' : OddUnitaryAtPlace (m + 1) v); rwa [sA_inv] at this, one_mul]
      rw [e1]; exact mul_mem (sI ⟨b, by omega⟩) (hI _ kI)
  · rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp [wtB] at hw
    · obtain rfl : a = m := by omega
      exact hB
    · omega
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] {m : ℕ}
theorem eval_laurentMonomial_eq_prod_zpow (z : Fin m → ℂˣ) (μ : Fin m → ℤ) : laurentEval z (xx μ) = ∏ i, (z i : ℂ) ^ μ i := by
  rw [eva_monomial_eq_character]; simp [χ]
theorem functional_iwahoriAverage_torus_translate {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
    (θ : Multiplicative (Fin n → ℤ) →* Module.End ℂ (fx π (UnitaryIwahori n v))) (hθ : ∀ μ, Fr.D μ → θ (.ofAdd μ) = IwahoriTranslationOperator hs μ)
    (l : fx π (UnitaryIwahori n v) →ₗ[ℂ] ℂ) (e : (Fin n → ℤ) → ℂ) (lθ : ∀ μ y, l (θ (.ofAdd μ) y) = e μ * l y) (μ : Fin n → ℤ)
    (hμ : Fr.D μ) (y : fx π (UnitaryIwahori n v)) :
    l ⟨_, ej_mem_fx hs I_cpt (π (tU μ) y)⟩ = e μ * (qv v : ℂ) ^ (-hρU μ) * l y := by
  have h := lθ μ y
  have E : IwahoriTranslationOperator hs μ y = ((qv v : ℂ) ^ hρU μ) • (⟨_, ej_mem_fx hs I_cpt (π (tU μ) y)⟩ : fx π (UnitaryIwahori n v)) :=
    Subtype.ext (by rw [iwahoriTranslationOperator_val, Submodule.coe_smul])
  rw [hθ μ hμ, E, map_smul, smul_eq_mul] at h
  have q0 := zpow_ne_zero (hρU μ) (qc0 (v := v))
  apply mul_left_cancel₀ q0
  rw [h, _root_.zpow_neg]; field_simp
theorem formula {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
    (θ : Multiplicative (Fin n → ℤ) →* Module.End ℂ (fx π (UnitaryIwahori n v))) (hθ : ∀ μ, Fr.D μ → θ (.ofAdd μ) = IwahoriTranslationOperator hs μ)
    (Λ : V →ₗ[ℂ] ℂ) (kn : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, Λ (π u z) = Λ z) {Wv : V} (WI : Wv ∈ fx π (UnitaryIwahori n v))
    (μ : Fin n → ℤ) (hd : Fr.D μ) {s : ℂ} (h2 : Λ ((θ (.ofAdd μ) ⟨Wv, WI⟩ : fx π (UnitaryIwahori n v)) : V) = s) :
    Λ (π (tU μ) Wv) = (δU v μ : ℂ) * s := by
  rw [← functional_iwahori_projection_dominant hs hd WI Λ kn]
  rw [hθ μ hd, iwahoriTranslationOperator_val, map_smul, smul_eq_mul] at h2
  rw [δU_eq, ← h2, ← mul_assoc, ← zpow_add₀ (qc0 (v := v)), neg_add_cancel, zpow_zero, one_mul]
set_option maxHeartbeats 1000000 in
theorem core0 (hA : StHeckeA) (hB : StHeckeB) (hR : RankOneDatumShortAndAffineRoot) (hI : StInj) (hV : StVan) : StCore v (m + 1) := by
  intro hU ψ hc hur hst 𝒲 hIrr hwh huniq hsph W hW h1 hK
  have hs := rep_smooth hIrr.1 hIrr.2.2.1
  have hi := rep_irr hIrr.1 hIrr.2.1 hIrr.2.2.2.1
  have pv : ∀ g (y : 𝒲), (hIrr.1.rep g y).1 = rt g y.1 := fun _ _ => rfl
  generalize hIrr.1.rep = π at hs hi pv
  have : FiniteDimensional ℂ (fx π (UnitaryIwahori (m + 1) v)) := by
    obtain ⟨U, a, b⟩ := hIrr.2.2.2.2 _ I_open
    exact FiniteDimensional.of_injective (LinearMap.codRestrict U (𝒲.subtype ∘ₗ (fx π _).subtype)
      fun y => b _ y.1.2 fun j hj => (pv _ _).symm.trans (congrArg Subtype.val (y.2 j hj)))
      fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.1) e))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : 𝒲 →ₗ[ℂ] ℂ, ∀ y, Λ y = y.1 1 := ⟨LinearMap.proj 1 ∘ₗ 𝒲.subtype, fun _ => rfl⟩
  have wh : ∀ u ∈ OddUnitaryBorelRadical (m + 1) (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z := fun u hu z => by
    rw [hΛ, hΛ, pv, rt, one_mul, ← mul_one u, hwh _ z.2 u hu, mul_one]
  obtain ⟨kn, van⟩ := hV F v (m + 1) 𝒲 π ψ Λ hU hur wh
  obtain ⟨θ, hθ⟩ := exθ hs (fun μ y hy e => hI hR F v (m + 1) 𝒲 π hs hU μ y hy e)
  have H : HeckeRelationHypotheses π hs ψ Λ (fun μ => θ (.ofAdd μ)) := by
    refine ⟨hU, hur, hst, wh, fun μ ν y => ?_, fun y => ?_, fun μ a b => hθ μ (D_of a b)⟩
    · simp only [ofAdd_add, map_mul, Module.End.mul_apply]
    · simp only [ofAdd_zero, map_one, Module.End.one_apply]
  have WK : (⟨W, hW⟩ : 𝒲) ∈ fx π (OddUnitaryIntegralSubgroup (m + 1) v) := fun k hk => Subtype.ext ((pv _ _).trans (hK k hk))
  have WI : (⟨W, hW⟩ : 𝒲) ∈ fx π (UnitaryIwahori (m + 1) v) := fun k hk => WK k (I_le hk)
  let S : Fin (m + 1) → Submodule ℂ (fx π (UnitaryIwahori (m + 1) v)) := Fin.lastCases (IwahoriFixedVectorsFixedBy π (lastIndexMonomial v m)) fun i => IwahoriFixedVectorsFixedBy π (simpleReflection v i)
  have lx : ∀ μ, AddMonoidAlgebra.lift ℂ _ _ θ (xx μ) = θ (.ofAdd μ) := lift_laurentMonomial θ
  obtain ⟨z, l, l0, l1, l2⟩ := algC m (fx π (UnitaryIwahori (m + 1) v)) (AddMonoidAlgebra.lift ℂ _ _ θ) (Λ ∘ₗ (fx π _).subtype) S
    (fun i => by
      simp only [S, Fin.lastCases_castSucc, lx, eI, LinearMap.comp_apply, Submodule.subtype_apply]
      exact hA F v (m + 1) 𝒲 π hs ψ Λ _ inferInstance H i.castSucc i.succ (cs_ne i) (cs_ne' i) (by simp))
    (by
      simp only [S, Fin.lastCases_last, lx, eI, LinearMap.comp_apply, Submodule.subtype_apply]
      exact hB hR F v (m + 1) 𝒲 π hs ψ Λ _ inferInstance H (Fin.last m) (by simp))
    ⟨⟨W, hW⟩, WI⟩ (fun i => by
      induction i using Fin.lastCases with
      | last => simp only [S, Fin.lastCases_last]; exact mem_fixedSubspace_iff.2 (WK _ mAl_K)
      | cast i => simp only [S, Fin.lastCases_castSucc]; exact mem_fixedSubspace_iff.2 (WK _ (sAi_K i)))
    (by simp [hΛ, h1]) (fun y hy e => by
      have yK := stab_K y.2 (fun i => mem_fixedSubspace_iff.1 (by simpa [S] using hy i.castSucc))
        (mem_fixedSubspace_iff.1 (by simpa [S] using hy (Fin.last m)))
      have := hsph y.1.1 y.1.2 (fun k hk => (pv _ _).symm.trans (congrArg Subtype.val (yK k hk)))
        (by simpa [hΛ] using e)
      exact Subtype.ext (Subtype.ext this))
  have lθ : ∀ μ y, l (θ (.ofAdd μ) y) = laurentEval z (xx μ) * l y := fun μ y => by rw [← lx]; exact l1 _ _
  have W' : (⟨⟨W, hW⟩, WI⟩ : fx π (UnitaryIwahori (m + 1) v)) = ⟨⟨W, hW⟩, WI⟩ := rfl
  have q0 := qc0 (v := v)
  obtain ⟨c, hc⟩ : ∃ c : (Fin (m + 1) → ℤ) → ℂ, ∀ μ, c μ = laurentEval z (xx μ) * (qv v : ℂ) ^ (-hρU μ) := ⟨_, fun _ => rfl⟩
  have c0 : ∀ μ, c μ ≠ 0 := fun μ => hc μ ▸ mul_ne_zero (by
    rw [eval_laurentMonomial_eq_prod_zpow]; exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (z i).ne_zero) (zpow_ne_zero _ q0)
  have c1 : ∀ μ ν, c (μ + ν) = c μ * c ν := fun μ ν => by
    simp only [hc, monomial_xx_map_add, map_mul, hρU_add, neg_add, zpow_add₀ q0]; ring
  have hl : ∀ μ : Fin (m + 1) → ℤ, Antitone μ → 0 ≤ lastZ μ → ∀ y : fx π (UnitaryIwahori (m + 1) v),
      l ⟨_, ej_mem_fx hs I_cpt (π (tU μ) y)⟩ = c μ * l y := fun μ a b y => by
    have := functional_iwahoriAverage_torus_translate hs θ hθ l (fun μ => laurentEval z (xx μ)) lθ μ (D_of a b) y
    rw [hc]; exact this
  obtain ⟨L, L1, L2, L3, L4⟩ := frob F v (m + 1) 𝒲 π hs l c c1 c0 hl
  obtain ⟨ι, hι⟩ : ∃ ι : 𝒲 →ₗ[ℂ] (OddUnitaryAtPlace (m + 1) v → ℂ), ∀ y g, ι y g = L (π g y) :=
    ⟨LinearMap.pi fun g => L ∘ₗ π g, fun _ _ => rfl⟩
  have eq : ∀ g y, ι (π g y) = rt g (ι y) := fun g y => funext fun x => by rw [rt, hι, hι, pi_mul]
  have inj : LinearMap.ker ι = ⊥ := (hi.2 _ fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [eq, hy]; rfl).resolve_right fun zz => l0 (LinearMap.ext fun y => by
      have := hι y.1 1
      rw [LinearMap.ker_eq_top.1 zz, map_one] at this
      rw [← L1]; exact this.symm)
  obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective inj
  have hg : ∀ y, g (ι y) = y := DFunLike.congr_fun hg
  have cμ : ∀ μ, c μ = (∏ i, (z i : ℂ) ^ μ i) * (δU v μ : ℂ) := fun μ => by simp only [hc, eval_laurentMonomial_eq_prod_zpow, δU_eq]
  refine ⟨z, ⟨LinearMap.range ι, 𝒲.subtype ∘ₗ g, ?_, ?_, ?_, ?_⟩, fun μ => ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨?_, fun u hu μ k hk hd x => ?_⟩
    · let S : Subgroup (OddUnitaryAtPlace (m + 1) v) := ⟨⟨⟨{g | rt g (ι y) = ι y}, fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, rightTranslate_mul₂] at *; rw [hb, ha]⟩, rightTranslate_one₃ _⟩, fun {a} ha => by
          have : rt a⁻¹ (rt a (ι y)) = ι y := by rw [← rightTranslate_mul₂, inv_mul_cancel, rightTranslate_one₃]
          rwa [show rt a (ι y) = ι y from ha] at this⟩
      exact S.isOpen_of_mem_nhds ((smooth_iff.1 hs y).mono fun g e => show rt g (ι y) = ι y by rw [← eq, e])
    · rw [hι, hι]; simp only [pi_mul]
      rw [L3, L4 k hk hd, L2 u hu, cμ]
  · rintro x _ ⟨y, rfl⟩; exact ⟨_, eq x y⟩
  · refine le_antisymm ?_ fun y hy => ⟨_, ⟨⟨y, hy⟩, rfl⟩, by simp [hg]⟩
    rintro _ ⟨y, -, rfl⟩; exact (g y).2
  · rintro x _ ⟨y, rfl⟩
    simp only [← eq, LinearMap.comp_apply, hg]; exact pv _ _
  · have E : W (tU μ) = Λ (π (tU μ) ⟨W, hW⟩) := by
      rw [hΛ, pv]; show W _ = W (1 * tU μ); rw [one_mul]
    rw [E]
    by_cases hd : Antitone μ ∧ 0 ≤ lastZ μ
    · rw [if_pos hd]
      have h2 := l2 μ hd.1 hd.2
      rw [lx] at h2
      exact formula hs θ hθ Λ kn WI μ (D_of hd.1 hd.2) h2
    · rw [if_neg hd]; exact van μ hd _ WI
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
open Fr (W W_add W_neg W_nsmul cocharacterWeight_swap cocharacterWeight_borel_eq_position unitaryTorus_add torusElement_neg D)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ} {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
def IsIwahoriAndElementFixed (π : Representation ℂ (OddUnitaryAtPlace n v) V) (g : OddUnitaryAtPlace n v) (y : V) : Prop := y ∈ fx π (UnitaryIwahori n v) ∧ π g y = y
theorem mem_fixedSubspace_iff_isIwahoriAndElementFixed {g : OddUnitaryAtPlace n v} {y : fx π (UnitaryIwahori n v)} : y ∈ IwahoriFixedVectorsFixedBy π g ↔ IsIwahoriAndElementFixed π g y.1 := by simp [IwahoriFixedVectorsFixedBy, IsIwahoriAndElementFixed, sub_eq_zero]
theorem IsIwahoriAndElementFixed.smul {g : OddUnitaryAtPlace n v} {y : V} (hy : IsIwahoriAndElementFixed π g y) (c : ℂ) : IsIwahoriAndElementFixed π g (c • y) :=
  ⟨Submodule.smul_mem _ _ hy.1, by rw [map_smul, hy.2]⟩
theorem apply_translate_eq_of_conj_mem_iwahori {g k : OddUnitaryAtPlace n v} {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) (h : g⁻¹ * k * g ∈ UnitaryIwahori n v) : π k (π g y) = π g y := by
  rw [← pi_mul, show k * g = g * (g⁻¹ * k * g) by group, pi_mul, hy _ h]
def IsIntegralRadicalInvariant (π : Representation ℂ (OddUnitaryAtPlace n v) V) (L : V →ₗ[ℂ] X) : Prop :=
  ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, L (π u z) = L z
def Low (l : OddUnitaryAtPlace n v) : Prop := ∀ i j, pp j < pp i → mat l i j = 0
theorem IsIntegralRadicalInvariant.low {L : V →ₗ[ℂ] X} (h : IsIntegralRadicalInvariant π L) {w : V} (H : ∀ l ∈ UnitaryIwahori n v, Low l → π l w = w) : L (ej hs I_cpt w) = L w :=
  master hs I_cpt L w fun j hj => by
    obtain ⟨u, a, b, l, c, d, rfl⟩ := fact j hj
    rw [pi_mul, h u a b, H l c d]
theorem low_bd {P : OddUnitaryIndex n → ℤ} {l : OddUnitaryAtPlace n v} (hl : l ∈ UnitaryIwahori n v) (h : Low l)
    (H : ∀ i j, pp i < pp j → -(2 * n + 1 : ℤ) ≤ P i - P j) : Bd P l := bd_of fun i j => by
  rcases lt_trichotomy (pp i) (pp j) with e | e | e
  · exact .inr ⟨-1, by simpa using (mem_I.1 hl).2 i j e, by have := H i j e; linarith⟩
  · obtain rfl := eq_iff_position_eq.2 e
    exact .inr ⟨0, by simpa using (mem_I.1 hl).1 i i, by simp⟩
  · exact .inl (h i j e)
theorem Dkn (h : D μ) : IsIntegralRadicalInvariant π (ej hs I_cpt ∘ₗ π (tU μ)) := fun u hu hI z => Fr.kn hs h hu hI z
theorem jacquet_iwahoriAverage_of_dominant (h : D μ) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) {L : V →ₗ[ℂ] X} (hL : IsIntegralRadicalInvariant π L) :
    L (ej hs I_cpt (π (tU μ) y)) = L (π (tU μ) y) :=
  hL.low hs fun l a b => apply_translate_eq_of_conj_mem_iwahori hy ((Fr.mon_t μ).bd (low_bd a b fun i j e => by
    have h1 := h i j e; have := neg_le_position_and_le i; have := neg_le_position_and_le j
    have N : (0 : ℤ) ≤ 2 * n + 1 := by positivity
    simp only [Pg, Equiv.Perm.one_apply]
    nlinarith [mul_nonneg N (sub_nonneg.2 h1)]))
theorem bd_Φ {r : ℕ} {f : Fin r → OddUnitaryIndex n} (hf : Function.Injective f) {M : Matrix (Fin r) (Fin r) (Fv F v)}
    {g : OddUnitaryAtPlace n v} (hg : mat g = Φ f M) {P : OddUnitaryIndex n → ℤ}
    (H : ∀ p q, M p q = 0 ∨ ∃ m, ‖M p q‖ ≤ qv v ^ m ∧ (2 * n + 1) * m ≤ P (f p) - P (f q)) : Bd P g := bd_of fun i j => by
  have off : (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j = 0 ∨
      ∃ m : ℤ, ‖(1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j‖ ≤ qv v ^ m ∧ (2 * n + 1) * m ≤ P i - P j := by
    by_cases e : i = j
    · subst e; exact .inr ⟨0, by simp, by simp⟩
    · exact .inl (one_apply_ne e)
  rw [hg]
  by_cases hi : ∃ p, i = f p
  · by_cases hj : ∃ q, j = f q
    · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact H p q
    · push Not at hj; rw [Φ_off _ (.inr hj)]; exact off
  · push Not at hi; rw [Φ_off _ (.inl hi)]; exact off
variable (hw : wtB n a = wtB n b + 1)
include hw
set_option maxHeartbeats 4000000 in
theorem bd_xA {P : OddUnitaryIndex n → ℤ} (hP : ∀ i, P (sw i) = -P i) {c : Fv F v} {m : ℤ} (hc : ‖c‖ ≤ qv v ^ m)
    (e : (2 * n + 1) * m ≤ P (l a) - P (l b)) : Bd P (xA (hne hw) (nsw hw) c) := by
  have e2 : (2 * n + 1) * m ≤ P (l b.swap) - P (l a.swap) := by
    have x := hP (l a); have y := hP (l b); simp only [indexSwap_isotropic] at x y; rw [x, y]; linarith
  refine bd_Φ (quadrupleIndex_injective (hne hw) (nsw hw)) rfl fun p q => ?_
  fin_cases p <;> fin_cases q <;> simp [XAm, f4] <;>
    first
    | exact .inr ⟨m, hc, e⟩
    | exact .inr ⟨m, hc, e2⟩
    | exact ⟨0, by simp, by simp⟩
theorem mat_reflectionConjRootElem (c : Fv F v) : mat (sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c * (sA (hne hw) (nsw hw))⁻¹) =
    Φ (f4 a b) (YAm c) := by
  rw [sA_inv, mat_mul, mat_mul]; change Φ (f4 a b) SAm * Φ (f4 a b) (XAm c) * Φ (f4 a b) SAm = _
  rw [← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), ← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), reflection_conj_root_matrix]
set_option maxHeartbeats 4000000 in
theorem bounded_conj_adjacentRootElement {P : OddUnitaryIndex n → ℤ} (hP : ∀ i, P (sw i) = -P i) {c : Fv F v} {m : ℤ} (hc : ‖c‖ ≤ qv v ^ m)
    (e : (2 * n + 1) * m ≤ P (l b) - P (l a)) :
    Bd P (sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c * (sA (hne hw) (nsw hw))⁻¹) := by
  have e2 : (2 * n + 1) * m ≤ P (l a.swap) - P (l b.swap) := by
    have x := hP (l a); have y := hP (l b); simp only [indexSwap_isotropic] at x y; rw [x, y]; linarith
  refine bd_Φ (quadrupleIndex_injective (hne hw) (nsw hw)) (mat_reflectionConjRootElem hw c) fun p q => ?_
  fin_cases p <;> fin_cases q <;> simp [YAm, f4] <;>
    first
    | exact .inr ⟨m, hc, e⟩
    | exact .inr ⟨m, hc, e2⟩
    | exact ⟨0, by simp, by simp⟩
theorem weight_transposition_eq_sub (i : OddUnitaryIndex n) : pp (τG (hne hw) i) = pp i - εG a b i := by
  have := P_τG (hne hw) pp_sw i
  simp only [position_isotropic_eq_weight] at this; rw [this, hw]; ring
theorem tlt {i j : OddUnitaryIndex n} (x : pp i < pp j) : pp (τG (hne hw) i) < pp (τG (hne hw) j) ∨ i = l b ∧ j = l a ∨
    i = l a.swap ∧ j = l b.swap := by
  rw [weight_transposition_eq_sub hw, weight_transposition_eq_sub hw]
  have e1 := εG_eq (hne hw) i; have e2 := εG_eq (hne hw) j
  have := borelWeight_bounds a; have := borelWeight_bounds b
  by_cases p : pp i = wtB n b ∧ pp j = wtB n a
  · exact .inr (.inl ⟨eq_iff_position_eq.2 p.1, eq_iff_position_eq.2 p.2⟩)
  by_cases p' : pp i = -wtB n a ∧ pp j = -wtB n b
  · exact .inr (.inr ⟨eq_iff_position_eq.2 (by rw [position_isotropic_eq_weight, borelWeight_swap_eq_neg]; exact p'.1), eq_iff_position_eq.2 (by rw [position_isotropic_eq_weight, borelWeight_swap_eq_neg]; exact p'.2)⟩)
  left
  split_ifs at e1 e2 <;> omega
theorem mon_sT (lam : Fin n → ℤ) : Mon (sA (hne hw) (nsw hw) * tU lam : OddUnitaryAtPlace n v) (1 * τG (hne hw))
    (fun i => 0 + W lam (τG (hne hw) i)) := (mon_sA (hne hw) (nsw hw)).mul (Fr.mon_t lam)
end UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
open Fr (W W_add W_neg W_nsmul cocharacterWeight_swap cocharacterWeight_borel_eq_position unitaryTorus_add torusElement_neg D)
variable {n : ℕ} [NeZero n] {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ} {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
section conc
variable {i j : Fin n} (h : (Sum.inl i : SymplecticIndex₂ n) ≠ Sum.inl j)
include h
theorem τ_l (c : Fin n) : τ h (.inl c) = .inl (Equiv.swap i j c) := by
  by_cases x : c = i
  · subst x; rw [τa]; simp
  by_cases y : c = j
  · subst y; rw [τb]; simp
  rw [τ_off h (by simpa using x) (by simpa using y) (by simp) (by simp), Equiv.swap_apply_of_ne_of_ne x y]
theorem τ_r (c : Fin n) : τ h (.inr c) = .inr (Equiv.swap i j c) := by
  have := τ_swap h (.inl c)
  rw [τ_l] at this; exact this
theorem reflectCocharacter_apply (μ : Fin n → ℤ) (c : Fin n) : rf h μ c = μ (Equiv.swap i j c) := by
  show wtL μ (τ h (.inl c)) = _
  rw [τ_l]; rfl
theorem torusEntry_reflectCocharacter (μ : Fin n → ℤ) (x : OddUnitaryIndex n) : Fr.e v (rf h μ) x = Fr.e v μ (τG h x) := by
  rcases x with (c | c) | c
  · rw [show τG h (Sum.inl (Sum.inl c)) = Sum.inl (τ h (Sum.inl c)) from rfl, τ_l]
    show (unif v ^ (rf h μ c)).val = (unif v ^ (μ (Equiv.swap i j c))).val
    rw [reflectCocharacter_apply]
  · rw [show τG h (Sum.inl (Sum.inr c)) = Sum.inl (τ h (Sum.inr c)) from rfl, τ_r]
    show star (unif v ^ (-rf h μ c)).val = star (unif v ^ (-μ (Equiv.swap i j c))).val
    rw [reflectCocharacter_apply]
  · rfl
theorem sT_c (e) (μ : Fin n → ℤ) : sA h e * tU μ = tU (rf h μ) * (sA h e : OddUnitaryAtPlace n v) := oddUnitaryAtPlace_ext (by
  rw [mat_mul, mat_mul, Fr.mat_torusElement_eq_diagonal, Fr.mat_torusElement_eq_diagonal]
  ext x y
  rw [mul_diagonal, diagonal_mul, torusEntry_reflectCocharacter h]
  by_cases z : y = τG h x
  · rw [z, mul_comm]
  · have := norm_eq_zero.1 (((mon_sA (v := v) h e).1 x y).trans (if_neg z))
    rw [this]; simp)
end conc
variable (hw : wtB n a = wtB n b + 1)
abbrev S (hw : wtB n a = wtB n b + 1) : OddUnitaryAtPlace n v := sA (hne hw) (nsw hw)
theorem Q_eq : (((AdjacentPairRankOneDatum v hw).Q : ℕ) : ℂ) = qc v := by
  have ab := position_adjacent_pair (n := n) hw
  have e : (AdjacentPairRankOneDatum v hw).Q = Nat.card (Rp v) := by
    refine relIndex_eq _ _ (fun r : Rp v => xA (hne hw) (nsw hw) r.1) (fun r => xA_I hw (Rp_residue_representatives.2.1 _ r.2)) (fun g hg => ?_)
      fun r r' x => ?_
    · have d := I_diag hg (l a)
      have d0 : mat g (l a) (l a) ≠ 0 := fun z => by simp [z] at d
      have hc : ‖mat g (l a) (l b) / mat g (l a) (l a)‖ ≤ 1 := by rw [norm_div, d, div_one]; exact (mem_I.1 hg).1 _ _
      obtain ⟨r, hr, h3⟩ := Rp_residue_representatives.2.2.2 _ hc
      refine ⟨⟨r, hr⟩, mem_conjSubgroup_iff₁₀.2 ?_⟩
      have A := sA_conj_mul_xA_inv_mem_iwahori hw hg hc (mat_mul_xA_inv_apply_eq_zero hw d0)
      have B := conj_adjacentRootElement_mem_unitaryIwahori (v := v) hw (norm_lt_one_iff _ |>.1 h3)
      have E : (xA (hne hw) (nsw hw) r)⁻¹ = (xA (hne hw) (nsw hw) (mat g (l a) (l b) / mat g (l a) (l a)))⁻¹ *
          xA (hne hw) (nsw hw) (mat g (l a) (l b) / mat g (l a) (l a) - r) := by
        rw [xA_inv, xA_inv, xA_mul]; congr 1; ring
      have := mul_mem A B
      show (sA (hne hw) (nsw hw))⁻¹⁻¹ * (g * (xA (hne hw) (nsw hw) r)⁻¹) * (sA (hne hw) (nsw hw))⁻¹ ∈ _
      rw [E, inv_inv]
      convert this using 1
      group
    · have x' : (sA (hne hw) (nsw hw))⁻¹⁻¹ * (xA (hne hw) (nsw hw) r.1 * (xA (hne hw) (nsw hw) r'.1)⁻¹) *
          (sA (hne hw) (nsw hw))⁻¹ ∈ UnitaryIwahori n v := mem_conjSubgroup_iff₁₀.1 x
      rw [inv_inv, xA_inv, xA_mul] at x'
      have y := (mem_I.1 x').2 (l b) (l a) (by omega)
      rw [conj_adjacentRootElement_entry hw] at y
      exact Subtype.ext (Rp_residue_representatives.2.2.1 _ r.2 _ r'.2 (by
        rw [sub_eq_add_neg]; exact y.trans_lt qInv_lt))
  rw [e, qc, ← card_residueClasses_eq_residueCard]; simp
theorem iwahoriAverage_reflection_iwahoriAverage (w : V) (h : ∀ c : Fv F v, ‖c‖ ≤ 1 → π (xA (hne hw) (nsw hw) c) w = w) :
    ej hs I_cpt (π (S hw) (ej hs I_cpt w)) = ej hs I_cpt (π (S hw) w) :=
  (AdjacentPairRankOneDatum v hw).step hs I_cpt w (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)
theorem star2S (w : V) (h : ∀ c : Fv F v, ‖c‖ ≤ 1 → π (S hw * xA (hne hw) (nsw hw) c * (S hw)⁻¹) w = w) :
    qc v • ej hs I_cpt (π (S hw) (ej hs I_cpt w)) = ej hs I_cpt (π (S hw) w) + (qc v - 1) • ej hs I_cpt w := by
  have := (AdjacentPairRankOneDatum v hw).average_reflection_average_eq hs I_cpt w (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)
  rw [Q_eq] at this; exact this
theorem iwahoriFixed_add_average_reflection_mem {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) : IsIwahoriAndElementFixed π (S hw) (y + qc v • ej hs I_cpt (π (S hw) y)) := by
  have := (AdjacentPairRankOneDatum v hw).reflection_fixes_add_smul_average hs I_cpt hy
  rw [Q_eq] at this
  exact ⟨add_mem hy (Submodule.smul_mem _ _ (ej_mem_fx _ _ _)), this⟩
variable (hab : ∃ i j, a = .inl i ∧ b = .inl j)
include hab
theorem sT (μ : Fin n → ℤ) : S hw * tU μ = tU (rf (hne hw) μ) * (S hw : OddUnitaryAtPlace n v) := by
  obtain ⟨i, j, rfl, rfl⟩ := hab
  exact sT_c _ _ μ
theorem MsT {y : V} (hy : IsIwahoriAndElementFixed π (S hw) y) (μ : Fin n → ℤ) : π (S hw * tU μ) y = π (tU (rf (hne hw) μ)) y := by
  rw [sT hw hab, pi_mul, hy.2]
theorem inv (e : W μ (l a) = W μ (l b)) {y : V} (hy : IsIwahoriAndElementFixed π (S hw) y) : IsIwahoriAndElementFixed π (S hw) (ej hs I_cpt (π (tU μ) y)) := by
  have ab := position_adjacent_pair (n := n) hw
  have h1 := iwahoriAverage_reflection_iwahoriAverage hs hw (π (tU μ) y) fun c hc => apply_translate_eq_of_conj_mem_iwahori hy.1 ((Fr.mon_t (v := v) μ).bd (bd_xA hw (Fr.mon_t (v := v) μ).sym (m := 0)
    (by simpa using hc) (by simp only [Pg, Equiv.Perm.one_apply, e]; omega)))
  have h2 : rf (hne hw) μ = μ := funext fun c => by
    rw [rf_apply_eq_sub_weight_mul]; simp [show wtL μ a = wtL μ b from e]
  have := iwahoriFixed_add_average_reflection_mem hs hw (ej_mem_fx hs I_cpt (π (tU μ) y))
  rw [h1, ← pi_mul, MsT hw hab hy, h2] at this
  have q : (1 + qc v) ≠ 0 := by
    have := residueCard_pos₃ v; rw [qc]; exact_mod_cast (show (1 + qv v) ≠ 0 by positivity)
  convert this.smul (1 + qc v)⁻¹ using 1
  rw [eq_inv_smul_iff₀ q]; module
theorem sum (e : 1 ≤ W lam (l a) - W lam (l b)) {y : V} (hy : IsIwahoriAndElementFixed π (S hw) y) :
    IsIwahoriAndElementFixed π (S hw) (qc v • ej hs I_cpt (π (tU lam) y) + ej hs I_cpt (π (tU (rf (hne hw) lam)) y)) := by
  have ab := position_adjacent_pair (n := n) hw
  have N : (0 : ℤ) ≤ n := by positivity
  have h1 := star2S hs hw (π (tU lam) y) fun c hc => apply_translate_eq_of_conj_mem_iwahori hy.1 ((Fr.mon_t (v := v) lam).bd (bounded_conj_adjacentRootElement hw (Fr.mon_t (v := v) lam).sym (m := 0)
    (by simpa using hc) (by simp only [Pg, Equiv.Perm.one_apply]; nlinarith)))
  have := iwahoriFixed_add_average_reflection_mem hs hw (ej_mem_fx hs I_cpt (π (tU lam) y))
  rw [h1, ← pi_mul, MsT hw hab hy] at this
  convert this using 1; module
theorem lower_iwahori_fixes_torus_translate (d : D lam) (e : W lam (l a) - W lam (l b) ≤ 1) {y : V} (hy : IsIwahoriAndElementFixed π (S hw) y) {g : OddUnitaryAtPlace n v} (hg : g ∈ UnitaryIwahori n v)
    (h' : Low g) : π g (π (tU (rf (hne hw) lam)) y) = π (tU (rf (hne hw) lam)) y := by
  have ab := position_adjacent_pair (n := n) hw
  have N : (0 : ℤ) ≤ n := by positivity
  rw [← MsT hw hab hy]
  refine apply_translate_eq_of_conj_mem_iwahori hy.1 ((mon_sT hw lam).bd (low_bd hg h' fun x y' z => ?_))
  have key : ∀ x, Pg (1 * τG (hne hw)) (fun i => 0 + W lam (τG (hne hw) i)) x =
      pp (τG (hne hw) x) - (2 * n + 1) * W lam (τG (hne hw) x) := fun x => by simp [Pg]
  rw [key, key]
  rcases tlt hw z with p | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := d _ _ p; have := neg_le_position_and_le (τG (hne hw) x); have := neg_le_position_and_le (τG (hne hw) y')
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * n + 1 by omega) (sub_nonneg.2 h1)]
  · rw [τG_l, τG_l, τb, τa]; nlinarith
  · rw [τG_l, τG_l, τ_swap, τ_swap, τb, τa, ← indexSwap_isotropic, ← indexSwap_isotropic, cocharacterWeight_swap, cocharacterWeight_swap, pp_sw, pp_sw]; nlinarith
theorem short (d : D lam) (e : W lam (l a) - W lam (l b) ≤ 1) {y : V} (hy : IsIwahoriAndElementFixed π (S hw) y) {L : V →ₗ[ℂ] X} (hL : IsIntegralRadicalInvariant π L) :
    L (ej hs I_cpt (π (tU (rf (hne hw) lam)) y)) = L (π (tU (rf (hne hw) lam)) y) :=
  hL.low hs fun g x z => lower_iwahori_fixes_torus_translate hw hab d e hy x z
end UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
open Fr (W W_add W_neg W_nsmul cocharacterWeight_swap cocharacterWeight_borel_eq_position unitaryTorus_add torusElement_neg D)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (OddUnitaryAtPlace n v) V} {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ}
theorem torusEntry_swap (μ : Fin n → ℤ) (x : OddUnitaryIndex n) : Fr.e v μ (sw x) = (star (Fr.e v μ x))⁻¹ := by
  rcases x with (c | c) | c
  · show star (unif v ^ (-μ c)).val = (star (unif v ^ (μ c)).val)⁻¹
    rw [← star_inv₀, _root_.zpow_neg, Units.val_inv_eq_inv_val]
  · show (unif v ^ (μ c)).val = (star (star (unif v ^ (-μ c)).val))⁻¹
    rw [star_star, _root_.zpow_neg, Units.val_inv_eq_inv_val, inv_inv]
  · show (1 : Fv F v) = (star (1 : Fv F v))⁻¹
    simp
theorem e_ne (μ : Fin n → ℤ) (x : OddUnitaryIndex n) : Fr.e v μ x ≠ 0 := fun z => by
  have := Fr.e_mul (v := v) (μ := μ) x
  rw [z, mul_zero] at this; exact zero_ne_one this
theorem T_X (h : a ≠ b) (e : b ≠ a.swap) (c : Fv F v) :
    tU μ * xA h e c = xA h e (Fr.e v μ (l a) * c * (Fr.e v μ (l b))⁻¹) * (tU μ : OddUnitaryAtPlace n v) := oddUnitaryAtPlace_ext (by
  have eb := e_ne (v := v) μ (l b)
  have ea := e_ne (v := v) μ (l a)
  rw [mat_mul, mat_mul, Fr.mat_torusElement_eq_diagonal, mat_xA, mat_xA]
  ext x y
  rw [diagonal_mul, mul_diagonal]
  simp only [Matrix.add_apply, mul_add, add_mul]
  have t1 : Fr.e v μ x * (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) x y = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) x y * Fr.e v μ y := by
    by_cases z : x = y
    · subst z; simp
    · simp [one_apply_ne z]
  have t2 : Fr.e v μ x * single (l a) (l b) c x y =
      single (l a) (l b) (Fr.e v μ (l a) * c * (Fr.e v μ (l b))⁻¹) x y * Fr.e v μ y := by
    by_cases z : l a = x ∧ l b = y
    · rw [single_apply, single_apply, if_pos z, if_pos z]
      obtain ⟨rfl, rfl⟩ := z
      field_simp
    · rw [single_apply, single_apply, if_neg z, if_neg z]; simp
  have t3 : Fr.e v μ x * single (l b.swap) (l a.swap) (-star c) x y =
      single (l b.swap) (l a.swap) (-star (Fr.e v μ (l a) * c * (Fr.e v μ (l b))⁻¹)) x y * Fr.e v μ y := by
    by_cases z : l b.swap = x ∧ l a.swap = y
    · rw [single_apply, single_apply, if_pos z, if_pos z]
      obtain ⟨rfl, rfl⟩ := z
      have sa : star (Fr.e v μ (l a)) ≠ 0 := by simpa using ea
      have sb : star (Fr.e v μ (l b)) ≠ 0 := by simpa using eb
      simp only [← indexSwap_isotropic, torusEntry_swap, star_mul', star_inv₀]
      field_simp
    · rw [single_apply, single_apply, if_neg z, if_neg z]; simp
  rw [t1, t2, t3])
theorem norm_whittakerArgument_le_one {g : OddUnitaryAtPlace n v} (h : ∀ i j, ‖mat g i j‖ ≤ 1) : ‖whittakerArgument g‖ ≤ 1 := by
  refine norm_add_le_of_le_local (norm_sum_le_of_le_local _ _ zero_le_one fun p _ => norm_sum_le_of_le_local _ _ zero_le_one fun q _ => ?_)
    (norm_sum_le_of_le_local _ _ zero_le_one fun p _ => ?_)
  · split_ifs
    · exact h _ _
    · simp
  · rw [norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (h _ _)
    simp only [eA]; split_ifs <;> simp
theorem whittakerArgument_adjacentRootElement {i j : Fin n} (hj : (j : ℕ) = i + 1) (h : (Sum.inl i : SymplecticIndex₂ n) ≠ Sum.inl j) (e) (c : Fv F v) :
    whittakerArgument (xA h e c : OddUnitaryAtPlace n v) = c := by
  have X : ∀ p q, (mat (xA h e c : OddUnitaryAtPlace n v)).toBlocks₁₁.toBlocks₁₁ p q =
      (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) (l (.inl p)) (l (.inl q)) + (if p = i ∧ q = j then c else 0) := fun p q => by
    show mat (xA h e c : OddUnitaryAtPlace n v) (l (.inl p)) (l (.inl q)) = _
    rw [mat_xA]
    simp [Matrix.add_apply, single_apply, l, eq_comm]
  have cov : i ⋖ j := ⟨Fin.lt_def.2 (by omega), fun k h1 h2 => by
    have := Fin.lt_def.1 h1; have := Fin.lt_def.1 h2; omega⟩
  have Z : ∀ p q, (p ≠ i ∨ q ≠ j) → p ⋖ q → (mat (xA h e c : OddUnitaryAtPlace n v)).toBlocks₁₁.toBlocks₁₁ p q = 0 := fun p q x y => by
    rw [X, one_apply_ne (fun z => y.ne (Sum.inl_injective (Sum.inl_injective z))), if_neg (by tauto)]; simp
  rw [whittakerArgument, supA, Finset.sum_eq_zero (s := Finset.univ) (f := fun i => eA n _ i * _) fun p _ => ?_, add_zero,
    Finset.sum_eq_single i (fun p _ hp => Finset.sum_eq_zero fun q _ => ?_) (by simp),
    Finset.sum_eq_single j (fun q _ hq => ?_) (by simp), if_pos cov, X, one_apply_ne, if_pos ⟨rfl, rfl⟩, zero_add]
  · exact fun z => cov.ne (Sum.inl_injective (Sum.inl_injective z))
  · split_ifs with x
    · exact Z _ _ (.inr hq) x
    · rfl
  · split_ifs with x
    · exact Z _ _ (.inl hp) x
    · rfl
  · rw [mat_xA]
    simp [Matrix.add_apply, one_apply, l]
theorem xA_N (hw : wtB n a = wtB n b + 1) (c : Fv F v) : xA (hne hw) (nsw hw) c ∈ OddUnitaryBorelRadical n (Fv F v) :=
  Subgroup.mem_subgroupOf.2 (mem_unipotentRadicalGL.2 fun x y z => by
    have ab := position_adjacent_pair (n := n) hw
    have z' : pp x ≤ pp y := z
    show mat (xA (hne hw) (nsw hw) c : OddUnitaryAtPlace n v) x y = _
    rw [mat_xA, Matrix.add_apply, Matrix.add_apply, single_apply, single_apply, if_neg, if_neg, add_zero, add_zero]
    · rintro ⟨rfl, rfl⟩; omega
    · rintro ⟨rfl, rfl⟩; omega)
theorem Wkn (ur : Unram v ψ) (wh : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z) : IsIntegralRadicalInvariant π Λ := fun u hu hI z => by
  rw [wh u hu, chU, ur.1 _ (norm_whittakerArgument_le_one (mem_I.1 hI).1)]; simp
theorem van (ur : Unram v ψ) (wh : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z) {i j : Fin n}
    (hj : (j : ℕ) = i + 1) (hw : wtB n (.inl i) = wtB n (.inl j) + 1) (l0 : W μ (l (.inl i)) < W μ (l (.inl j))) {y : V}
    (hy : y ∈ fx π (UnitaryIwahori n v)) : Λ (π (tU μ) y) = 0 := by
  obtain ⟨x, hx, h3⟩ := ur.2
  have ea := e_ne (v := v) μ (l (.inl i))
  have eb := e_ne (v := v) μ (l (.inl j))
  have hc : ‖Fr.e v μ (l (.inl j)) * (Fr.e v μ (l (.inl i)))⁻¹ * x‖ ≤ 1 := by
    rw [norm_mul, norm_mul, _root_.norm_inv, Fr.norm_e, Fr.norm_e, ← _root_.zpow_neg, ← zpow_add₀ (residueCard_ne_zero₄ v)]
    calc _ ≤ qv v ^ (-W μ (l (.inl j)) + - -W μ (l (.inl i))) * qv v :=
          mul_le_mul_of_nonneg_left hx (zpow_pos (residueCard_pos₃ v) _).le
      _ = qv v ^ (-W μ (l (.inl j)) + - -W μ (l (.inl i)) + 1) := by rw [zpow_add_one₀ (residueCard_ne_zero₄ v)]
      _ ≤ qv v ^ (0 : ℤ) := zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)
      _ = 1 := by simp
  have t := T_X (v := v) (μ := μ) (hne hw) (nsw hw) (Fr.e v μ (l (.inl j)) * (Fr.e v μ (l (.inl i)))⁻¹ * x)
  rw [show Fr.e v μ (l (.inl i)) * (Fr.e v μ (l (.inl j)) * (Fr.e v μ (l (.inl i)))⁻¹ * x) * (Fr.e v μ (l (.inl j)))⁻¹ = x by
    field_simp] at t
  have := congrArg (fun g => Λ (π g y)) t
  simp only [pi_mul] at this
  rw [hy _ (xA_I hw hc), wh _ (xA_N hw _), chU, whittakerArgument_adjacentRootElement hj, eq_comm] at this
  exact by_contra fun z => h3 (Circle.ext (inv_eq_one.1 ((mul_eq_right₀ z).1 this)))
end UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
open Fr (W W_add W_neg W_nsmul cocharacterWeight_swap cocharacterWeight_borel_eq_position unitaryTorus_add torusElement_neg D)
variable {n : ℕ} [NeZero n] {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {μ ν : Fin n → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π) {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ}
  {θ : (Fin n → ℤ) → Module.End ℂ (fx π (UnitaryIwahori n v))}
theorem weight_reflectCocharacter (h : a ≠ b) (x : OddUnitaryIndex n) : W (rf h μ) x = W μ (τG h x) := by
  rcases x with c | c
  · exact weight_rootReflection h c
  · rfl
theorem W_zero (x : OddUnitaryIndex n) : W (0 : Fin n → ℤ) x = 0 := by
  rcases x with (i | i) | i <;> simp [W, wG, wtL]
theorem dominant_add (h : D μ) (h' : D ν) : D (μ + ν) := fun i j x => by
  rw [W_add, W_add]; exact add_le_add (h i j x) (h' i j x)
theorem coe_iwahoriTranslationOperator (μ : Fin n → ℤ) (y : fx π (UnitaryIwahori n v)) : (IwahoriTranslationOperator hs μ y : V) = qc v ^ hρ μ • ej hs I_cpt (π (tU μ) y) := rfl
variable (hw : wtB n a = wtB n b + 1)
include hw
theorem W_ζ (x : OddUnitaryIndex n) : W (ζ (hne hw)) x = pp x + pp (τG (hne hw) x) := by
  show W (lB n + rf (hne hw) (lB n)) x = _
  rw [W_add, cocharacterWeight_borel_eq_position, weight_reflectCocharacter, cocharacterWeight_borel_eq_position]
theorem eventually_dominant_nsmul_add (h : W μ (l b) ≤ W μ (l a)) : ∀ᶠ k : ℕ in atTop, D (k • ζ (hne hw) + μ) := by
  have ab := position_adjacent_pair (n := n) hw
  refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (W μ i - W μ j).toNat).mono
    fun k hk x => ?_
  simp only [W_add, W_nsmul, W_ζ hw]
  rcases tlt hw x with y | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : W μ i - W μ j ≤ k := by omega
    nlinarith
  · rw [τG_l, τG_l, τa, τb]; linarith
  · rw [τG_l, τG_l, τ_swap, τ_swap, τa, τb, ← indexSwap_isotropic, ← indexSwap_isotropic, cocharacterWeight_swap, cocharacterWeight_swap]; linarith
variable (hab : ∃ i j, a = .inl i ∧ b = .inl j)
include hab
theorem core [FiniteDimensional ℂ (fx π (UnitaryIwahori n v))] (H : HeckeRelationHypotheses π hs ψ Λ θ)
    (vanH : ∀ μ : Fin n → ℤ, W μ (l a) < W μ (l b) → ∀ y ∈ fx π (UnitaryIwahori n v), Λ (π (tU μ) y) = 0) :
    (∀ z : Fin n → ℤ, W z (l a) = W z (l b) → ∀ y ∈ IwahoriFixedVectorsFixedBy π (S hw), θ z y ∈ IwahoriFixedVectorsFixedBy π (S hw)) ∧
    ∀ y ∈ IwahoriFixedVectorsFixedBy π (S hw), θ (ev a) y + θ (ev b) y ∈ IwahoriFixedVectorsFixedBy π (S hw) ∧ Λ (θ (ev b) y : V) = 0 := by
  have ad := H.add
  have z0 := H.zero
  have hθ : ∀ μ, D μ → θ μ = IwahoriTranslationOperator hs μ := fun μ d => H.dom μ (Fr.D.anti d) (Fr.D.last d)
  have cn : ∀ μ y, θ (-μ) (θ μ y) = y := fun μ y => by rw [← ad, neg_add_cancel, z0]
  have inj : ∀ μ, Function.Injective (θ μ) := fun μ => Function.LeftInverse.injective (cn μ)
  have zi : ∀ k : ℕ, W (k • ζ (hne hw)) (l a) = W (k • ζ (hne hw)) (l b) := fun k => by
    show wtL _ a = wtL _ b
    simp only [wt_nsmul, wt_ζ, τ_a, τ_b, add_comm]
  have i0 : ∀ z, D z → W z (l a) = W z (l b) → ∀ y ∈ IwahoriFixedVectorsFixedBy π (S hw), θ z y ∈ IwahoriFixedVectorsFixedBy π (S hw) := fun z d e y hy => by
    rw [hθ z d, mem_fixedSubspace_iff_isIwahoriAndElementFixed, coe_iwahoriTranslationOperator]; exact (inv hs hw hab e (mem_fixedSubspace_iff_isIwahoriAndElementFixed.1 hy)).smul _
  have w0 : W (0 : Fin n → ℤ) (l b) ≤ W (0 : Fin n → ℤ) (l a) := by rw [W_zero, W_zero]
  have i1 : ∀ z, W z (l a) = W z (l b) → ∀ y ∈ IwahoriFixedVectorsFixedBy π (S hw), θ z y ∈ IwahoriFixedVectorsFixedBy π (S hw) := fun z e y hy => by
    obtain ⟨k, x, x'⟩ := ((eventually_dominant_nsmul_add hw e.ge).and (eventually_dominant_nsmul_add (μ := 0) hw w0)).exists
    rw [add_zero] at x'
    obtain ⟨y', e'⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((θ _).restrict (i0 _ x' (zi k))) from
      fun _ _ h => Subtype.ext (inj _ (congrArg Subtype.val h))) ⟨_, i0 _ x (by rw [W_add, W_add, zi, e]) y hy⟩
    rw [← inj _ ((congrArg Subtype.val e').trans (ad _ _ _))]; exact y'.2
  refine ⟨i1, ?_⟩
  have H' := hne hw
  have H2 := nsw hw
  have Hn := nl a
  have wa : W (ev a) (l a) = 1 := by show wtL (ev a) a = 1; simp [wt_ev]
  have wb : W (ev a) (l b) = 0 := by show wtL (ev a) b = 0; simp [wt_ev, H'.symm, H2]
  have ea : W (ev a) (l b) < W (ev a) (l a) := by omega
  have eb' : ∀ c, wtL (ev a) (τ (hne hw) c) = wtL (ev b) c := fun c => by
    simp only [wt_ev, ← (τ (hne hw)).eq_symm_apply, show (τ (hne hw)).symm = τ (hne hw) from rfl, τ_a, τ_swap]
  have eb : ∀ x : OddUnitaryIndex n, W (ev a) (τG (hne hw) x) = W (ev b) x := fun x => by
    rcases x with c | c
    · exact eb' c
    · rfl
  obtain ⟨k, ⟨d1, d2⟩, d3⟩ := (((eventually_dominant_nsmul_add hw ea.le).and (eventually_dominant_nsmul_add (μ := ev a + ev b) hw (by
    rw [W_add, W_add, ← eb, ← eb, τG_l, τG_l, τa, τb, add_comm]))).and (eventually_dominant_nsmul_add (μ := 0) hw w0)).exists
  rw [add_zero] at d3
  have zk := zi k
  have e1 : rf (hne hw) (k • ζ (hne hw) + ev a) = k • ζ (hne hw) + ev b := wt_inj fun i => by
    rw [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.weight_rootReflection]; simp only [wt_add, eb', wt_nsmul, wt_ζ, τ_τ]; ring
  generalize k • ζ (hne hw) = z at *
  have nz : W (-z) (l a) = W (-z) (l b) := by rw [W_neg, W_neg, zk]
  have q0 := qc_ne (v := v)
  have vn : ∀ y : fx π (UnitaryIwahori n v), Λ (π (tU (z + ev b)) y) = 0 := fun y => vanH _ (by
    rw [W_add, W_add, ← eb, ← eb, τG_l, τG_l, τa, τb]; omega) y y.2
  suffices S : ∀ y ∈ IwahoriFixedVectorsFixedBy π (S hw), θ (z + ev a) y + θ (z + ev b) y ∈ IwahoriFixedVectorsFixedBy π (S hw) ∧ Λ (θ (z + ev b) y : V) = 0 from
    fun y hy => by
      have := S _ (i1 _ nz y hy)
      simpa only [← ad, add_neg_cancel_comm, add_neg_cancel, z0] using this
  intro y hy
  have s := sum hs hw hab (lam := z + ev a) (by rw [W_add, W_add]; omega) (mem_fixedSubspace_iff_isIwahoriAndElementFixed.1 hy)
  rw [e1] at s
  have kl := Dkn hs (π := π) d1
  have le : W (z + ev a) (l a) - W (z + ev a) (l b) ≤ 1 := by rw [W_add, W_add]; omega
  have h1 := short hs hw hab d1 le (mem_fixedSubspace_iff_isIwahoriAndElementFixed.1 hy) kl
  have h2 := short hs hw hab d1 le (mem_fixedSubspace_iff_isIwahoriAndElementFixed.1 hy) (Wkn H.ur H.wh)
  rw [e1] at h1 h2
  have h3 : θ (z + ev b) y = IwahoriTranslationOperator hs (z + ev b) y := inj (z + ev a) (by
    rw [← ad, hθ _ d1, hθ _ (by rw [add_add_add_comm, add_assoc]; exact dominant_add d3 d2)]
    refine Subtype.ext ?_
    simp only [LinearMap.comp_apply] at h1
    simp only [coe_iwahoriTranslationOperator, map_smul, unitaryTorus_add (μ := z + ev a), pi_mul, hρ_add (μ := z + ev a), zpow_add₀ q0, h1, mul_smul])
  refine ⟨?_, by rw [h3, coe_iwahoriTranslationOperator, map_smul, h2, vn]; simp⟩
  rw [mem_fixedSubspace_iff_isIwahoriAndElementFixed]; convert s.smul (qc v ^ hρ (z + ev b)) using 1
  simp only [h3, hθ _ d1, Submodule.coe_add, coe_iwahoriTranslationOperator, hρ_add, hρ_ev, hw, zpow_add₀ q0, zpow_one]
  module
end UnitaryLift.UnitaryCasselmanShalika₂.IwahoriFixedVectors₂
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
theorem heckeA : StHeckeA := by
  intro F _ _ v _ _ n V _ _ π hs ψ Λ θ fd H i j h e hj
  have : NeZero n := ⟨fun z => by subst z; exact i.elim0⟩
  have hw : wtB n (.inl i) = wtB n (.inl j) + 1 := by simp [wtB]; omega
  have c := IwahoriFixedVectors₂.core hs hw ⟨i, j, rfl, rfl⟩ H fun μ x y hy => IwahoriFixedVectors₂.van H.ur H.wh hj hw x hy
  have ei : ∀ c : Fin n, ev (.inl c : SymplecticIndex₂ n) = Pi.single c 1 := fun c => by
    funext x; simp [ev, Pi.single_apply]
  rw [ei, ei] at c
  exact ⟨fun z x y hy => c.1 z x y hy, c.2⟩
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
section gen
variable {k : Type} [Field k] [StarRing k]
def LowerCornerMatrix (c : k) : Matrix (Fin 3) (Fin 3) k := !![1, 0, 0; 0, 1, 0; c, 0, 1]
def Tm (w : k) : Matrix (Fin 3) (Fin 3) k := !![w⁻¹, 0, 0; 0, 1, 0; 0, 0, star w]
theorem Ym_mul_Jr_mul_conjTranspose {c : k} (h : star c = -c) : LowerCornerMatrix c * AntidiagonalMatrix₄ 3 k * (LowerCornerMatrix c)ᴴ = AntidiagonalMatrix₄ 3 k := by
  rw [J3]; ext p q; fin_cases p <;> fin_cases q <;> simp [LowerCornerMatrix, Matrix.mul_apply, Fin.sum_univ_three, h]
theorem lowerCornerMatrix_mul (c c' : k) : LowerCornerMatrix c * LowerCornerMatrix c' = LowerCornerMatrix (c + c') := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [LowerCornerMatrix, Matrix.mul_apply, Fin.sum_univ_three]
theorem Ym_zero_eq_one : LowerCornerMatrix (0 : k) = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [LowerCornerMatrix]
theorem blockY {c w : k} (hc : c ≠ 0) (hw : w ≠ 0) (h : star c = -c) :
    LowerCornerMatrix c * Tm w = XBm 0 c⁻¹ * Mam (-star w / c) * XBm 0 (w * star w / c) := by
  have hs : star w ≠ 0 := by simpa using hw
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [LowerCornerMatrix, Tm, XBm, Mam, Matrix.mul_apply, Fin.sum_univ_three, hc, hw, hs, star_div₀, h] <;> field_simp <;> ring
theorem blockS {w : k} (hw : w ≠ 0) : Tm w * Mam (w / star w) * Tm w = Mam 1 := by
  have hs : star w ≠ 0 := by simpa using hw
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [Tm, Mam, Matrix.mul_apply, Fin.sum_univ_three, hw, hs, star_div₀] <;> field_simp
end gen
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
def LowerCornerRootElement (a : SymplecticIndex₂ n) (c : Fv F v) (h : star c = -c) : OddUnitaryAtPlace n v :=
  mkU oddFormMatrix_mul_self (Φ (f3 a) (LowerCornerMatrix c)) (Φ_unit (f3_inj a) (indexSwap_tripleIndex a) (Ym_mul_Jr_mul_conjTranspose h))
theorem mat_Y (a : SymplecticIndex₂ n) (c : Fv F v) (h) : mat (LowerCornerRootElement a c h) = 1 + single (l a.swap) (l a) c := by
  have H := ne3 a
  ext i j
  by_cases hi : ∃ p, i = f3 a p
  · by_cases hj : ∃ q, j = f3 a q
    · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj
      rw [mat, LowerCornerRootElement, mkU]; simp only
      rw [blockEmbedding_apply_apply (f3_inj a)]
      fin_cases p <;> fin_cases q <;> simp [LowerCornerMatrix, f3, single_apply, H, one_apply]
    · push Not at hj
      have j0 : j ≠ l a := hj 0
      have j1 : j ≠ o := hj 1
      have j2 : j ≠ l a.swap := hj 2
      rw [mat, LowerCornerRootElement, mkU]; simp only
      rw [Φ_off _ (.inr hj)]
      obtain ⟨p, rfl⟩ := hi
      fin_cases p <;> simp [f3, single_apply, one_apply, Ne.symm j0, Ne.symm j1, Ne.symm j2, j0, j1, j2]
  · push Not at hi
    have h2 : i ≠ l a.swap := hi 2
    rw [mat, LowerCornerRootElement, mkU]; simp only
    rw [Φ_off _ (.inl hi)]
    simp [single_apply, Ne.symm h2]
theorem Y_row (c : Fv F v) (h) (g : OddUnitaryAtPlace n v) (j) :
    mat (LowerCornerRootElement a c h * g) (l a.swap) j = mat g (l a.swap) j + c * mat g (l a) j := by
  rw [mat_mul, mat_Y, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  simp [Matrix.mul_apply, single_apply]
theorem Y_mul (c c' : Fv F v) (h h') : LowerCornerRootElement a c h * LowerCornerRootElement a c' h' = LowerCornerRootElement a (c + c') (by simp [h, h']; ring) := oddUnitaryAtPlace_ext (by
  rw [mat_mul]; show Φ (f3 a) (LowerCornerMatrix c) * Φ (f3 a) (LowerCornerMatrix c') = Φ (f3 a) (LowerCornerMatrix _)
  rw [← Φ_mul (f3_inj a), lowerCornerMatrix_mul])
theorem Y_inv (c : Fv F v) (h) : (LowerCornerRootElement a c h)⁻¹ = LowerCornerRootElement a (-c) (by simp [h]) := by
  rw [inv_eq_iff_mul_eq_one, Y_mul]
  exact oddUnitaryAtPlace_ext (by
    rw [mat_one]; show Φ (f3 a) (LowerCornerMatrix _) = 1
    rw [add_neg_cancel, Ym_zero_eq_one, Φ_one])
variable (n v) in
def Lo : Subgroup (OddUnitaryAtPlace n v) := (weightParabolicGL v (-pp)).comap (UG _).subtype
theorem mem_Lo {g : OddUnitaryAtPlace n v} : g ∈ Lo n v ↔ ∀ i j, pp j < pp i → mat g i j = 0 :=
  ⟨fun h i j e => h i j (by simpa using e), fun h i j e => h i j (by simpa using e)⟩
theorem cont_ent (i j : OddUnitaryIndex n) : Continuous fun g : OddUnitaryAtPlace n v => mat g i j :=
  (continuous_id.matrix_elem i j).comp (Units.continuous_val.comp continuous_subtype_val)
theorem Lo_closed : IsClosed (Lo n v : Set (OddUnitaryAtPlace n v)) := by
  have : (Lo n v : Set (OddUnitaryAtPlace n v)) = ⋂ i, ⋂ j, ⋂ (_ : pp j < pp i), {g | mat g i j = 0} := by
    ext g; simp [mem_Lo]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (cont_ent i j) continuous_const
variable (n v) in
def LowerIwahoriSubgroup : Subgroup (OddUnitaryAtPlace n v) := UnitaryIwahori n v ⊓ Lo n v
theorem J_cpt : IsCompact (LowerIwahoriSubgroup n v : Set (OddUnitaryAtPlace n v)) := I_cpt.inter_right Lo_closed
theorem pp_lt_neg_one_or_eq_or_one_lt (hw : wtB n a = 1) (c : OddUnitaryIndex n) : pp c < -1 ∨ c = l a.swap ∨ c = o ∨ c = l a ∨ 1 < pp c := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  rcases lt_or_ge (pp c) (-1) with h | h
  · exact .inl h
  rcases lt_or_ge 1 (pp c) with h' | h'
  · exact .inr (.inr (.inr (.inr h')))
  have : pp c = -1 ∨ pp c = 0 ∨ pp c = 1 := by omega
  rcases this with e | e | e
  · exact .inr (.inl (eq_iff_position_eq.2 (e.trans p2.symm)))
  · exact .inr (.inr (.inl (eq_iff_position_eq.2 (e.trans p1.symm))))
  · exact .inr (.inr (.inr (.inl (eq_iff_position_eq.2 (e.trans p0.symm)))))
def LowerIwahoriEntryBoundSubgroup (hw : wtB n a = 1) : Subgroup (OddUnitaryAtPlace n v) where
  carrier := {g | g ∈ LowerIwahoriSubgroup n v ∧ ‖mat g (l a.swap) (l a)‖ ≤ (qv v)⁻¹ ^ 2}
  one_mem' := ⟨one_mem _, by
    have := (ne3 a).2.2.2.1
    rw [mat_one, one_apply_ne this, norm_zero]; positivity⟩
  mul_mem' := by
    rintro g g' ⟨⟨g1, g2⟩, g3⟩ ⟨⟨h1, h2⟩, h3⟩
    refine ⟨mul_mem ⟨g1, g2⟩ ⟨h1, h2⟩, ?_⟩
    obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
    have a1 := mem_I.1 g1; have b1 := mem_I.1 h1
    rw [mat_mul, mul_apply]
    refine norm_sum_le_of_le_local _ _ (by positivity) fun c _ => ?_
    rw [norm_mul]
    rcases pp_lt_neg_one_or_eq_or_one_lt hw c with x | rfl | rfl | rfl | x
    · rw [mem_Lo.1 g2 _ _ (by omega)]; simp; positivity
    · rw [mul_comm]; exact ml1 h3 (a1.1 _ _) (norm_nonneg _)
    · rw [pow_two]
      exact mul_le_mul (a1.2 _ _ (by omega)) (b1.2 _ _ (by omega)) (norm_nonneg _) Rb.q0
    · exact ml1 g3 (b1.1 _ _) (norm_nonneg _)
    · rw [mem_Lo.1 h2 _ _ (by omega)]; simp; positivity
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    refine ⟨inv_mem g1, ?_⟩
    rw [norm_inv]
    simpa [indexSwap_isotropic] using g2
end UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
theorem Y_ent (c : Fv F v) (h) : mat (LowerCornerRootElement a c h) (l a.swap) (l a) = c := by
  rw [mat_Y, Matrix.add_apply, one_apply_ne (ne3 a).2.2.2.1]; simp [single_apply]
theorem Y_J (hw : wtB n a = 1) {c : Fv F v} (h) (hc : ‖c‖ ≤ (qv v)⁻¹) : LowerCornerRootElement a c h ∈ LowerIwahoriSubgroup n v := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  have c1 := hc.trans Rb.qle
  refine ⟨Rb.mem_unitaryIwahori_of_lower_entries_small (M := LowerCornerMatrix c) hw rfl (fun p q => ?_) (by simp [LowerCornerMatrix, (residueCard_pos₃ v).le]) (by simpa [LowerCornerMatrix] using hc) (by simp [LowerCornerMatrix, (residueCard_pos₃ v).le]),
    mem_Lo.2 fun i j e => ?_⟩
  · fin_cases p <;> fin_cases q <;> simp [LowerCornerMatrix, c1]
  · have ij : i ≠ j := fun z => by rw [z] at e; exact e.false
    rw [mat_Y, Matrix.add_apply, one_apply_ne ij, single_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; omega
theorem Y_H (hw : wtB n a = 1) {c : Fv F v} (h) (hc : ‖c‖ ≤ (qv v)⁻¹ ^ 2) : LowerCornerRootElement a c h ∈ LowerIwahoriEntryBoundSubgroup (v := v) hw :=
  ⟨Y_J hw h (hc.trans (by rw [pow_two]; exact ml1 le_rfl Rb.qle Rb.q0)), by rwa [Y_ent]⟩
theorem norm_star_mul_add_star_mul_le_inv_sq (hw : wtB n a = 1) {j : OddUnitaryAtPlace n v} (hj : j ∈ LowerIwahoriSubgroup n v) :
    ‖star (mat j (l a) (l a)) * mat j (l a.swap) (l a) + star (mat j (l a.swap) (l a)) * mat j (l a) (l a)‖ ≤ (qv v)⁻¹ ^ 2 := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  have j1 := mem_I.1 hj.1
  have j2 := mem_Lo.1 hj.2
  have := iso j⁻¹ (l a.swap) (by simpa [indexSwap_isotropic] using (ne3 a).2.2.2.1) (ρ := (qv v)⁻¹ ^ 2) (by positivity) fun c c1 c2 => by
    rw [norm_inv, norm_inv]
    simp only [indexSwap_indexSwap, indexSwap_isotropic, Sum.swap_swap] at c2 ⊢
    rcases pp_lt_neg_one_or_eq_or_one_lt hw c with x | rfl | rfl | rfl | x
    · rw [j2 (sw c) _ (by rw [pp_sw]; omega)]; simp; positivity
    · exact absurd rfl c1
    · rw [indexSwap_middle, pow_two]
      exact mul_le_mul (j1.2 _ _ (by omega)) (j1.2 _ _ (by omega)) (norm_nonneg _) Rb.q0
    · exact absurd rfl c2
    · rw [j2 c _ (by omega)]; simp; positivity
  rw [inv_apply, inv_apply] at this
  simpa only [indexSwap_isotropic, Sum.swap_swap, star_star] using this
theorem star_mul_of_selfAdjoint_of_skewAdjoint {p r : Fv F v} (hp : star p = p) (hr : star r = -r) : star (p * r) = -(p * r) := by
  rw [star_mul', hp, hr]; ring
theorem dec (h2 : ‖(2 : Fv F v)‖ = 1) {p : Fv F v} (hp : ‖p‖ = (qv v)⁻¹) (hs : star p = p) (K : SkewResidueRepresentatives v)
    (hw : wtB n a = 1) {j : OddUnitaryAtPlace n v} (hj : j ∈ LowerIwahoriSubgroup n v) :
    ∃ i, LowerCornerRootElement a (p * K.r i) (star_mul_of_selfAdjoint_of_skewAdjoint hs (K.sk i)) * j ∈ LowerIwahoriEntryBoundSubgroup (v := v) hw := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  have d := I_diag hj.1 (l a)
  have s1 := norm_star_mul_add_star_mul_le_inv_sq hw hj
  have hA := (mem_I.1 hj.1).2 (l a.swap) (l a) (by omega)
  set A := mat j (l a.swap) (l a) with hAd
  set D := mat j (l a) (l a) with hDd
  have D0 : D ≠ 0 := fun z => by simp [z] at d
  have Ds : star D ≠ 0 := by simpa using D0
  have p0' : p ≠ 0 := fun z => by
    rw [z, norm_zero] at hp; exact (inv_pos.2 (residueCard_pos₃ v)).ne hp
  have sD : ‖star D‖ = 1 := by rw [norm_star]; exact d
  have hsum : ‖A / D + star (A / D)‖ ≤ (qv v)⁻¹ ^ 2 := by
    rw [show A / D + star (A / D) = (star D * A + star A * D) / (D * star D) by
      rw [star_div₀]; field_simp, norm_div, norm_mul, d, sD]
    simpa using s1
  have hc0 : ‖A / D‖ ≤ (qv v)⁻¹ := by rw [norm_div, d, div_one]; exact hA
  have hσ : ‖(A / D - star (A / D)) / 2‖ ≤ (qv v)⁻¹ := by
    rw [norm_div, h2, div_one]; exact completion_norm_sub_le₂ hc0 (by rwa [norm_star])
  have hρ : ‖-((A / D - star (A / D)) / 2 / p)‖ ≤ 1 := by
    rw [norm_neg, norm_div, hp, div_le_one (inv_pos.2 (residueCard_pos₃ v))]; exact hσ
  obtain ⟨i, hi⟩ := K.dec (-((A / D - star (A / D)) / 2 / p)) (by
    simp only [star_neg, star_div₀, star_sub, star_star, hs, star_ofNat]; ring) hρ
  have hr := K.le i
  have pr : ‖p * K.r i‖ ≤ (qv v)⁻¹ := by rw [norm_mul, hp]; exact ml1 le_rfl hr Rb.q0
  refine ⟨i, mul_mem (Y_J hw _ pr) hj, ?_⟩
  rw [Y_row, ← hAd, ← hDd, show A + p * K.r i * D = D * ((A / D + star (A / D)) / 2 -
    p * (-((A / D - star (A / D)) / 2 / p) - K.r i)) by field_simp; ring, norm_mul, d, one_mul]
  refine completion_norm_sub_le₂ (by rw [norm_div, h2, div_one]; exact hsum) ?_
  rw [norm_mul, hp, pow_two]
  exact mul_le_mul_of_nonneg_left ((norm_lt_one_iff _).1 hi) Rb.q0
theorem idx (h2 : ‖(2 : Fv F v)‖ = 1) {p : Fv F v} (hp : ‖p‖ = (qv v)⁻¹) (hs : star p = p) (K : SkewResidueRepresentatives v)
    (hw : wtB n a = 1) : (LowerIwahoriEntryBoundSubgroup (v := v) hw).relIndex (LowerIwahoriSubgroup n v) = Nat.card K.κ := by
  refine relIndex_eq _ _ (fun i => LowerCornerRootElement a (p * K.r i) (star_mul_of_selfAdjoint_of_skewAdjoint hs (K.sk i))) (fun i => Y_J hw _ ?_) (fun j hj => ?_) fun i i' e => ?_
  · rw [norm_mul, hp]; exact ml1 le_rfl (K.le i) Rb.q0
  · obtain ⟨i, hi⟩ := dec h2 hp hs K hw (inv_mem hj)
    exact ⟨i, by simpa using inv_mem hi⟩
  · rw [Y_inv, Y_mul] at e
    have := e.2
    rw [Y_ent, ← mul_neg, ← mul_add, norm_mul, hp, pow_two] at this
    refine K.uniq _ _ (lt_of_le_of_lt ?_ (qInv_lt (v := v)))
    rw [sub_eq_add_neg]
    exact le_of_mul_le_mul_left this (inv_pos.2 (residueCard_pos₃ v))
theorem card_ne (K : SkewResidueRepresentatives v) : Nat.card K.κ ≠ 0 := fun z => by
  have := K.card; rw [z] at this; simp at this; exact (residueCard_pos₃ v).ne this
variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
  (hs : Smooth π)
theorem functional_iwahoriAverage_eq_of_invariant (h2 : ‖(2 : Fv F v)‖ = 1) {p : Fv F v} (hp : ‖p‖ = (qv v)⁻¹) (hst : star p = p) (K : SkewResidueRepresentatives v)
    (hw : wtB n a = 1) (L : V →ₗ[ℂ] X) (hN : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, L (π u z) = L z) (w : V) (B : X)
    (hH : ∀ h ∈ LowerIwahoriEntryBoundSubgroup (v := v) hw, π h w = w)
    (hB : ∀ c h, ‖c‖ = (qv v)⁻¹ → L (π (LowerCornerRootElement a c h) w) = B) :
    (Nat.card K.κ : ℂ) • L (ej hs I_cpt w) = L w + ((Nat.card K.κ : ℂ) - 1) • B := by
  have e1 : ej hs I_cpt w = ej hs I_cpt (ej hs J_cpt w) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]; exact ej_eq_zero_of_mem_cv _ _ (cv_mono inf_le_left (ej_sub_mem_cv hs J_cpt w))
  have e2 : L (ej hs I_cpt (ej hs J_cpt w)) = L (ej hs J_cpt w) := master hs I_cpt L _ fun j hj => by
    obtain ⟨u, u1, u2, l', l1, l2, rfl⟩ := fact j hj
    rw [pi_mul, hN u u1 u2, ej_mem_fx hs J_cpt w l' ⟨l1, mem_Lo.2 l2⟩]
  have I := idx h2 hp hst K hw
  have := avg hs J_cpt (LowerIwahoriEntryBoundSubgroup (v := v) hw) (by rw [I]; exact card_ne K) L w (A := L w) (B := B)
    (fun j _ hj => by rw [hH j hj]) fun j hj hn => by
      obtain ⟨i, hi⟩ := dec h2 hp hst K hw hj
      have hr : ‖p * K.r i‖ = (qv v)⁻¹ := by
        rw [norm_mul, hp]
        refine mul_eq_left₀ (inv_pos.2 (residueCard_pos₃ v)).ne' |>.2 ((K.le i).eq_or_lt.resolve_right fun x => hn ?_)
        have y := Y_H (v := v) hw (star_mul_of_selfAdjoint_of_skewAdjoint hst (K.sk i)) (by
          rw [norm_mul, hp, pow_two]; exact mul_le_mul_of_nonneg_left ((norm_lt_one_iff _).1 x) Rb.q0)
        simpa using mul_mem (inv_mem y) hi
      have e : j = LowerCornerRootElement a (-(p * K.r i)) (by simp [star_mul_of_selfAdjoint_of_skewAdjoint hst (K.sk i)]) * (LowerCornerRootElement a (p * K.r i) (star_mul_of_selfAdjoint_of_skewAdjoint hst (K.sk i)) * j) := by
        rw [← Y_inv _ (star_mul_of_selfAdjoint_of_skewAdjoint hst (K.sk i))]; group
      rw [e, pi_mul, hH _ hi]
      exact hB _ _ (by rw [norm_neg]; exact hr)
  rw [I] at this
  rw [e1, e2]; exact this
end UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n} {i : Fin n} {μ : Fin n → ℤ}
section gen
variable {k : Type} [Field k] [StarRing k]
def RankOneDiagonalMatrix (u : k) : Matrix (Fin 3) (Fin 3) k := !![u, 0, 0; 0, 1, 0; 0, 0, (star u)⁻¹]
theorem monomialMatrix_mul_eq_diagonal (u : k) : Mam u * Mam (star 1) = RankOneDiagonalMatrix u := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [Mam, RankOneDiagonalMatrix, Matrix.mul_apply, Fin.sum_univ_three]
end gen
theorem norm_unitDiagonal_entry_le_one {u : Fv F v} (u1 : ‖u‖ = 1) (p q) : ‖RankOneDiagonalMatrix u p q‖ ≤ 1 := by
  fin_cases p <;> fin_cases q <;> simp [RankOneDiagonalMatrix, u1]
theorem diag_Φ {d : OddUnitaryIndex n → Fv F v} {M : Matrix (Fin 3) (Fin 3) (Fv F v)}
    (h1 : ∀ p q, M p q = if p = q then d (f3 a p) else 0) (h2 : ∀ c, (∀ p, c ≠ f3 a p) → d c = 1) :
    diagonal d = Φ (f3 a) M := by
  refine Matrix.ext fun r s => ?_
  by_cases hi : ∃ p, r = f3 a p
  · obtain ⟨p, rfl⟩ := hi
    by_cases hj : ∃ q, s = f3 a q
    · obtain ⟨q, rfl⟩ := hj
      rw [blockEmbedding_apply_apply (f3_inj a), h1, diagonal_apply]; simp only [(f3_inj a).eq_iff]
    · push Not at hj
      rw [Φ_off _ (.inr hj), diagonal_apply_ne _ (Ne.symm (hj p)), one_apply_ne (Ne.symm (hj p))]
  · push Not at hi
    rw [Φ_off _ (.inl hi), diagonal_apply, one_apply]; split_ifs with e
    · subst e; exact h2 _ hi
    · rfl
theorem matrix_torusElement_single (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] (i : Fin n) :
    mat (tU (v := v) (-Pi.single i 1)) = Φ (f3 (Sum.inl i)) (Tm (unif v).val) := by
  rw [Fr.mat_torusElement_eq_diagonal]
  refine diag_Φ (fun p q => ?_) fun c hc => ?_
  · fin_cases p <;> fin_cases q <;> simp [Tm, f3, Fr.e]
  · rcases c with (j | j) | j
    · have : j ≠ i := fun z => hc 0 (by simp [f3, z])
      simp [Fr.e, this]
    · have : j ≠ i := fun z => hc 2 (by simp [f3, z])
      simp [Fr.e, this]
    · rfl
theorem e_one (h : μ i = 0) (p) : Fr.e v μ (f3 (Sum.inl i) p) = 1 := by
  fin_cases p <;> simp [Fr.e, f3, h]
theorem torusElement_commute_of_eq_zero (h : μ i = 0) {g : OddUnitaryAtPlace n v} {M} (hg : mat g = Φ (f3 (Sum.inl i)) M) : tU μ * g = g * tU μ := oddUnitaryAtPlace_ext (by
  rw [mat_mul, mat_mul, hg, Fr.mat_torusElement_eq_diagonal]
  have e1 : diagonal (Fr.e v μ) * PP (Fv F v) (f3 (Sum.inl i)) = PP (Fv F v) (f3 (Sum.inl i)) := by
    refine Matrix.ext fun r p => ?_; rw [diagonal_mul]; simp only [PP, of_apply]; split_ifs with z
    · rw [z, e_one h, one_mul]
    · simp
  have e2 : (PP (Fv F v) (f3 (Sum.inl i)))ᵀ * diagonal (Fr.e v μ) = (PP (Fv F v) (f3 (Sum.inl i)))ᵀ := by
    refine Matrix.ext fun p r => ?_; rw [mul_diagonal]; simp only [PP, transpose_apply, of_apply]; split_ifs with z
    · rw [z, e_one h, mul_one]
    · simp
  simp only [Φ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1]
  simp only [Matrix.mul_assoc, e2])
theorem hz0 {t : Fv F v} (ht : star t = -t) : t + star t + star (0 : Fv F v) * 0 = 0 := by simp [ht]
theorem sk_inv {c : Fv F v} (h : star c = -c) : star c⁻¹ = -c⁻¹ := by rw [star_inv₀, h, inv_neg]
theorem sk_w (w : Fv F v) {c : Fv F v} (h : star c = -c) (hc : c ≠ 0) : star (w * star w / c) = -(w * star w / c) := by
  rw [star_div₀, star_mul', star_star, h]; field_simp
theorem u1_ne {w c : Fv F v} (hw : w ≠ 0) (hc : c ≠ 0) : -star w / c ≠ 0 := by
  have : star w ≠ 0 := by simpa using hw
  exact div_ne_zero (neg_ne_zero.2 this) hc
theorem u2_ne {w : Fv F v} (hw : w ≠ 0) : w / star w ≠ 0 := by
  have : star w ≠ 0 := by simpa using hw
  exact div_ne_zero hw this
theorem unif_ne : (unif v).val ≠ 0 := (unif v).ne_zero
theorem Y_t {c : Fv F v} (h : star c = -c) (hc : c ≠ 0) :
    LowerCornerRootElement (Sum.inl i) c h * tU (-Pi.single i 1) = rankOneRootElement (Sum.inl i) 0 c⁻¹ (hz0 (sk_inv h)) *
      mA (Sum.inl i) (-star (unif v).val / c) (u1_ne unif_ne hc) *
      rankOneRootElement (Sum.inl i) 0 ((unif v).val * star (unif v).val / c) (hz0 (sk_w _ h hc)) := oddUnitaryAtPlace_ext (by
  rw [mat_mul, mat_mul, mat_mul, matrix_torusElement_single]
  show Φ (f3 _) (LowerCornerMatrix c) * Φ (f3 _) (Tm _) = Φ (f3 _) (XBm _ _) * Φ (f3 _) (Mam _) * Φ (f3 _) (XBm _ _)
  rw [← Φ_mul (f3_inj _), ← Φ_mul (f3_inj _), ← Φ_mul (f3_inj _), blockY hc unif_ne h])
theorem s_t : mA (Sum.inl i) 1 one_ne_zero * tU (Pi.single i 1) =
    tU (-Pi.single i 1) * mA (Sum.inl i) ((unif v).val / star (unif v).val) (u2_ne unif_ne) := by
  have : tU (-Pi.single i 1) * mA (Sum.inl i) ((unif v).val / star (unif v).val) (u2_ne unif_ne) * tU (-Pi.single i 1) =
      mA (Sum.inl i) 1 one_ne_zero := oddUnitaryAtPlace_ext (by
    rw [mat_mul, mat_mul, matrix_torusElement_single]
    show Φ (f3 _) (Tm _) * Φ (f3 _) (Mam _) * Φ (f3 _) (Tm _) = Φ (f3 _) (Mam _)
    rw [← Φ_mul (f3_inj _), ← Φ_mul (f3_inj _), blockS unif_ne])
  rw [← this, Fr.torusElement_neg]; group
theorem mA_mul_inv_mA_one_mem_iwahori (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) :
    mA a u hu * (mA a 1 one_ne_zero)⁻¹ ∈ UnitaryIwahori n v := by
  have E : mat (mA a u hu * (mA a 1 one_ne_zero)⁻¹) = Φ (f3 a) (RankOneDiagonalMatrix u) := by
    rw [monomialElement_inv, mat_mul]
    show Φ (f3 _) (Mam _) * Φ (f3 _) (Mam _) = _
    rw [← Φ_mul (f3_inj _), monomialMatrix_mul_eq_diagonal]
  exact Rb.mem_unitaryIwahori_of_lower_entries_small hw E (norm_unitDiagonal_entry_le_one u1) (by simp [RankOneDiagonalMatrix, (residueCard_pos₃ v).le]) (by simp [RankOneDiagonalMatrix, (residueCard_pos₃ v).le]) (by simp [RankOneDiagonalMatrix, (residueCard_pos₃ v).le])
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
theorem monomialElement_fixes_of_norm_eq_one (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v))
    (h : π (mA a 1 one_ne_zero) y = y) : π (mA a u hu) y = y := by
  rw [show mA a u hu = mA a u hu * (mA a 1 one_ne_zero)⁻¹ * mA a 1 one_ne_zero by group, pi_mul, h, hy _ (mA_mul_inv_mA_one_mem_iwahori hw hu u1)]
end UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
def UnitPartInt (x : ℤ) : ℤ := if x = 1 then 1 else if x = -1 then -1 else 0
def StepTowardZero (x : ℤ) : ℤ := if 0 < x then x - 1 else if x < 0 then x + 1 else 0
theorem ineq {N m x y : ℤ} (hN : N = 2 * m + 1) (hm : 1 ≤ m) (hx : -m ≤ x) (hy : y ≤ m) (hxy : x < y) (h : ¬(x = -1 ∧ y = 1)) :
    -N ≤ x - 2 * UnitPartInt x - N * (StepTowardZero x - UnitPartInt x) - (y - 2 * UnitPartInt y - N * (StepTowardZero y - UnitPartInt y)) := by
  have K : (1 ≤ (StepTowardZero y - UnitPartInt y) - (StepTowardZero x - UnitPartInt x) + 1 ∧ -N ≤ x - y - 2 * (UnitPartInt x - UnitPartInt y)) ∨
      ((StepTowardZero y - UnitPartInt y) - (StepTowardZero x - UnitPartInt x) + 1 = 0 ∧ 0 ≤ x - y - 2 * (UnitPartInt x - UnitPartInt y)) := by
    unfold StepTowardZero UnitPartInt; split_ifs <;> omega
  rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · nlinarith
  · have : StepTowardZero y - UnitPartInt y = StepTowardZero x - UnitPartInt x - 1 := by omega
    rw [this]; nlinarith
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {i : Fin n}
variable (n) in
def zt : Fin n → ℤ := fun j => (n : ℤ) - 1 - j
theorem zt_last_eq_zero (hi : (i : ℕ) + 1 = n) : zt n i = 0 := by simp [zt]; omega
theorem weight_eq_stepTowardZero (c : OddUnitaryIndex n) : Fr.W (zt n) c = StepTowardZero (pp c) := by
  rcases c with (j | j) | j
  · have := j.2
    simp only [Fr.W, wG, wtL, Sum.elim_inl, zt, StepTowardZero, pp, wtB, Sum.elim_inl]; split_ifs <;> omega
  · have := j.2
    simp only [Fr.W, wG, wtL, Sum.elim_inl, Sum.elim_inr, zt, StepTowardZero, pp, wtB]; split_ifs <;> omega
  · simp [Fr.W, wG, StepTowardZero, pp]
theorem W_e (hi : (i : ℕ) + 1 = n) (c : OddUnitaryIndex n) : Fr.W (Pi.single i 1) c = UnitPartInt (pp c) := by
  rcases c with (j | j) | j
  · have := j.2
    by_cases e : j = i
    · subst e; simp only [Fr.W, wG, wtL, Sum.elim_inl, UnitPartInt, pp, wtB, Pi.single_eq_same]; split_ifs <;> omega
    · have e' : (j : ℕ) ≠ i := fun z => e (Fin.ext z)
      simp only [Fr.W, wG, wtL, Sum.elim_inl, UnitPartInt, pp, wtB, Pi.single_eq_of_ne e]; split_ifs <;> omega
  · have := j.2
    by_cases e : j = i
    · subst e; simp only [Fr.W, wG, wtL, Sum.elim_inl, Sum.elim_inr, UnitPartInt, pp, wtB, Pi.single_eq_same]; split_ifs <;> omega
    · have e' : (j : ℕ) ≠ i := fun z => e (Fin.ext z)
      simp only [Fr.W, wG, wtL, Sum.elim_inl, Sum.elim_inr, UnitPartInt, pp, wtB, Pi.single_eq_of_ne e]; split_ifs <;> omega
  · simp [Fr.W, wG, UnitPartInt, pp]
theorem wa (hi : (i : ℕ) + 1 = n) : wtB n (Sum.inl i) = 1 := by simp [wtB]; omega
theorem D_add {μ ν : Fin n → ℤ} (h : Fr.D μ) (h' : Fr.D ν) : Fr.D (μ + ν) := fun r s e => by
  rw [Fr.W_add, Fr.W_add]; exact add_le_add (h r s e) (h' r s e)
theorem D_z : Fr.D (zt n) := fun r s e => by
  rw [weight_eq_stepTowardZero, weight_eq_stepTowardZero]; unfold StepTowardZero; split_ifs <;> omega
theorem dominant_add_single_last (hi : (i : ℕ) + 1 = n) : Fr.D (zt n + Pi.single i 1) := fun r s e => by
  rw [Fr.W_add, Fr.W_add, weight_eq_stepTowardZero, weight_eq_stepTowardZero, W_e hi, W_e hi]; unfold StepTowardZero UnitPartInt; split_ifs <;> omega
theorem eps_eq (hw : wtB n (Sum.inl i) = 1) (c : OddUnitaryIndex n) : εG (Sum.inl i) (Sum.inl i : SymplecticIndex₂ n).swap c = UnitPartInt (pp c) := by
  rw [εG_eq (index_ne_swap _), hw, borelWeight_swap_eq_neg, hw]; unfold UnitPartInt; split_ifs <;> omega
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
theorem translate_fixed_of_conj_mem_iwahori₂ {g k : OddUnitaryAtPlace n v} {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) (h : g⁻¹ * k * g ∈ UnitaryIwahori n v) : π k (π g y) = π g y := by
  rw [← pi_mul, show k * g = g * (g⁻¹ * k * g) by group, pi_mul, hy _ h]
theorem H_fix (hi : (i : ℕ) + 1 = n) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) (hs : π (mA (Sum.inl i) 1 one_ne_zero) y = y) {h : OddUnitaryAtPlace n v}
    (hh : h ∈ LowerIwahoriEntryBoundSubgroup (v := v) (wa hi)) : π h (π (tU (zt n + -Pi.single i 1)) y) = π (tU (zt n + -Pi.single i 1)) y := by
  have hw := wa hi
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  have M := (Fr.mon_t (v := v) (zt n + -Pi.single i 1)).mul (monomial_monomialElement (v := v) (Sum.inl i) one_ne_zero (k := 0) (by simp))
  have P : ∀ c : OddUnitaryIndex n, Pg (τG (index_ne_swap (Sum.inl i : SymplecticIndex₂ n)) * 1) (fun r => Fr.W (zt n + -Pi.single i 1) r + 0 * εG (Sum.inl i) (Sum.inl i : SymplecticIndex₂ n).swap ((1 : Equiv.Perm (OddUnitaryIndex n)) r)) c =
      pp c - 2 * UnitPartInt (pp c) - (2 * n + 1) * (StepTowardZero (pp c) - UnitPartInt (pp c)) := fun c => by
    have := P_τG (index_ne_swap (Sum.inl i : SymplecticIndex₂ n)) (P := pp) pp_sw c
    simp only [Pg, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, this, p0, p2, eps_eq hw, Fr.W_add, Fr.W_neg, weight_eq_stepTowardZero, W_e hi]
    ring
  have h1 := mem_I.1 hh.1.1
  have h2 := mem_Lo.1 hh.1.2
  have B : Bd (Pg (τG (index_ne_swap (Sum.inl i : SymplecticIndex₂ n)) * 1) (fun r => Fr.W (zt n + -Pi.single i 1) r + 0 * εG (Sum.inl i) (Sum.inl i : SymplecticIndex₂ n).swap ((1 : Equiv.Perm (OddUnitaryIndex n)) r))) h :=
    bd_of fun r s => by
      rw [P, P]
      have n1 : 1 ≤ (n : ℤ) := by omega
      rcases lt_trichotomy (pp r) (pp s) with x | x | x
      · have b1 := neg_le_position_and_le r; have b2 := neg_le_position_and_le s
        by_cases e : pp r = -1 ∧ pp s = 1
        · right
          refine ⟨-2, by
            obtain rfl : r = l (Sum.inl i : SymplecticIndex₂ n).swap := eq_iff_position_eq.2 (e.1.trans p2.symm)
            obtain rfl : s = l (Sum.inl i : SymplecticIndex₂ n) := eq_iff_position_eq.2 (e.2.trans p0.symm)
            simpa [_root_.zpow_neg, inv_pow] using hh.2, ?_⟩
          rw [e.1, e.2]; simp only [UnitPartInt, StepTowardZero]; norm_num; linarith
        · exact .inr ⟨-1, by simpa using h1.2 r s x, by
            have := ineq (N := 2 * n + 1) (m := n) rfl n1 b1.1 b2.2 x e
            linarith⟩
      · obtain rfl := eq_iff_position_eq.2 x
        exact .inr ⟨0, by simpa using h1.1 r r, by simp⟩
      · exact .inl (h2 r s x)
  have := M.bd B
  have e : π (tU (zt n + -Pi.single i 1)) y = π (tU (zt n + -Pi.single i 1) * mA (Sum.inl i) 1 one_ne_zero) y := by
    rw [pi_mul, hs]
  rw [e]; exact translate_fixed_of_conj_mem_iwahori₂ hy this
end UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n} {i : Fin n} {μ : Fin n → ℤ}
theorem bounded_heisenbergElement {P : OddUnitaryIndex n → ℤ} (hP : ∀ i, P (sw i) = -P i) {x c : Fv F v} (h) {e e' : ℤ} (hx : ‖x‖ ≤ qv v ^ e)
    (hc : ‖c‖ ≤ qv v ^ e') (p : (2 * n + 1) * e ≤ P (l a)) (p' : (2 * n + 1) * e' ≤ 2 * P (l a)) :
    Bd P (rankOneRootElement a x c h) := fun i j => by
  have o0 : P (o : OddUnitaryIndex n) = 0 := by have := hP o; rw [indexSwap_middle] at this; omega
  have s : P (l a.swap) = -P (l a) := hP (l a)
  rw [mat_rankOneUnipotent]; simp only [Matrix.add_apply]
  exact norm_add_le_of_le_local (norm_add_le_of_le_local (norm_add_le_of_le_local (In.one_bd P i j) (In.norm_single_le_residueCardRoot_zpow (e := e) (by simpa using hx) (by rw [o0]; linarith) i j))
    (In.norm_single_le_residueCardRoot_zpow (e := e') hc (by rw [s]; linarith) i j)) (In.norm_single_le_residueCardRoot_zpow (e := e) hx (by rw [o0, s]; linarith) i j)
theorem bdΦ {P : OddUnitaryIndex n → ℤ} {g : OddUnitaryAtPlace n v} {M : Matrix (Fin 3) (Fin 3) (Fv F v)} (hg : mat g = Φ (f3 a) M)
    (H : ∀ p q, M p q = (1 : Matrix (Fin 3) (Fin 3) (Fv F v)) p q ∨
      ∃ m : ℤ, ‖M p q‖ ≤ qv v ^ m ∧ (2 * n + 1) * m ≤ P (f3 a p) - P (f3 a q)) : Bd P g := fun r s => by
  rw [hg]
  by_cases hi : ∃ p, r = f3 a p
  · by_cases hj : ∃ q, s = f3 a q
    · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj
      rw [blockEmbedding_apply_apply (f3_inj a)]
      rcases H p q with e | ⟨m, x, y⟩
      · rw [e]
        by_cases z : p = q
        · subst z; simp
        · rw [one_apply_ne z, norm_zero]; exact (zpow_pos zero_lt_cq _).le
      · exact le_c x y
    · push Not at hj; rw [Φ_off _ (.inr hj)]; exact In.one_bd P r s
  · push Not at hi; rw [Φ_off _ (.inl hi)]; exact In.one_bd P r s
theorem arg_int {u : OddUnitaryAtPlace n v} (h : ∀ r s, ‖mat u r s‖ ≤ 1) : ‖UnitaryLift.whittakerArgument u‖ ≤ 1 := by
  unfold UnitaryLift.whittakerArgument supA
  refine norm_add_le_of_le_local (norm_sum_le_of_le_local _ _ zero_le_one fun r _ => norm_sum_le_of_le_local _ _ zero_le_one fun s _ => ?_)
    (norm_sum_le_of_le_local _ _ zero_le_one fun r _ => ?_)
  · split_ifs
    · exact h _ _
    · simp
  · rw [norm_mul]; simp only [eA]; split_ifs
    · simpa using h _ _
    · simp
theorem whittakerCharacter_eq_one_of_integral {ψ : AddChar (Fv F v) Circle} (ur : Unram v ψ) {u : OddUnitaryAtPlace n v} (h : ∀ r s, ‖mat u r s‖ ≤ 1) : chU ψ u = 1 := by
  rw [chU, ur.1 _ (arg_int h)]; simp
theorem heisenbergElement_mem_borelRadical (hw : wtB n a = 1) {x b : Fv F v} (h) : rankOneRootElement a x b h ∈ OddUnitaryBorelRadical n (Fv F v) := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  refine Subgroup.mem_subgroupOf.2 (mem_unipotentRadicalGL.2 fun r s e => ?_)
  have e' : pp r ≤ pp s := e
  show mat (rankOneRootElement a x b h) r s = _
  rw [mat_rankOneUnipotent]; simp only [Matrix.add_apply]
  rw [single_apply, single_apply, single_apply, if_neg, if_neg, if_neg]; simp
  all_goals rintro ⟨rfl, rfl⟩; omega
theorem whittakerArgument_heisenbergElement (hi : (i : ℕ) + 1 = n) (x b : Fv F v) (h) : UnitaryLift.whittakerArgument (rankOneRootElement (Sum.inl i) x b h) = -star x := by
  have H := ne3 (Sum.inl i : SymplecticIndex₂ n)
  unfold UnitaryLift.whittakerArgument supA
  rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single i]
  · simp [eA, hi, mat_rankOneUnipotent, single_apply, one_apply]
  · intro j _ e
    have : (j : ℕ) + 1 ≠ n := fun z => e (Fin.ext (by omega))
    simp [eA, this]
  · simp
  · intro r _
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with c
    · have : r ≠ s := c.1.ne
      show mat (rankOneRootElement (Sum.inl i) x b h) (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inl s)) = 0
      simp [mat_rankOneUnipotent, single_apply, one_apply, this]
    · rfl
variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
  (hs : Smooth π)
theorem low_L (L : V →ₗ[ℂ] X) (hN : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, L (π u z) = L z) (hD : Fr.D μ) {y : V}
    (hy : y ∈ fx π (UnitaryIwahori n v)) : L (ej hs I_cpt (π (tU μ) y)) = L (π (tU μ) y) :=
  master hs I_cpt L _ fun j hj => by
    obtain ⟨u, u1, u2, l', l1, l2, rfl⟩ := fact j hj
    have N : (0 : ℤ) ≤ 2 * n + 1 := by positivity
    rw [pi_mul, hN u u1 u2, translate_fixed_of_conj_mem_iwahori₂ hy ((Fr.mon_t μ).bd (bd_of fun r s => ?_))]
    rcases lt_trichotomy (pp r) (pp s) with x | x | x
    · refine .inr ⟨-1, by simpa using (mem_I.1 l1).2 r s x, ?_⟩
      have := hD r s x; have b1 := neg_le_position_and_le r; have b2 := neg_le_position_and_le s
      simp only [Pg, Equiv.Perm.one_apply]
      nlinarith [mul_nonneg N (sub_nonneg.2 this)]
    · obtain rfl := eq_iff_position_eq.2 x
      exact .inr ⟨0, by simpa using (mem_I.1 l1).1 r r, by simp⟩
    · exact .inl (l2 r s x)
theorem F1 (hi : (i : ℕ) + 1 = n) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) (hsy : π (mA (Sum.inl i) 1 one_ne_zero) y = y)
    {c : Fv F v} (h : star c = -c) (hc : ‖c‖ = (qv v)⁻¹) :
    π (LowerCornerRootElement (Sum.inl i) c h) (π (tU (zt n + -Pi.single i 1)) y) =
      π (rankOneRootElement (Sum.inl i) 0 c⁻¹ (hz0 (sk_inv h))) (π (tU (zt n)) y) := by
  have c0 : c ≠ 0 := fun z => by rw [z, norm_zero] at hc; exact (inv_pos.2 (residueCard_pos₃ v)).ne hc
  have hw := wa hi
  have z0 := zt_last_eq_zero hi
  have nu : ‖(unif v).val‖ = (qv v)⁻¹ := norm_unif v
  have q0 := inv_pos.2 (residueCard_pos₃ v)
  have E : LowerCornerRootElement (Sum.inl i) c h * tU (zt n + -Pi.single i 1) = rankOneRootElement (Sum.inl i) 0 c⁻¹ (hz0 (sk_inv h)) * tU (zt n) *
      (mA (Sum.inl i) (-star (unif v).val / c) (u1_ne unif_ne c0) *
      rankOneRootElement (Sum.inl i) 0 ((unif v).val * star (unif v).val / c) (hz0 (sk_w _ h c0))) := by
    rw [Fr.unitaryTorus_add, ← mul_assoc, ← torusElement_commute_of_eq_zero z0 (g := LowerCornerRootElement (Sum.inl i) c h) (M := LowerCornerMatrix c) rfl, mul_assoc, Y_t h c0, mul_assoc (rankOneRootElement _ _ _ _),
      ← mul_assoc (tU (zt n)), torusElement_commute_of_eq_zero z0 (g := rankOneRootElement (Sum.inl i) 0 c⁻¹ (hz0 (sk_inv h))) (M := XBm 0 c⁻¹) rfl, mul_assoc]
  rw [← pi_mul, E, pi_mul, pi_mul, pi_mul, hy _ (Rb.xB_mem_iwahori_of_weight_one hw _ (by simp) (by
    rw [norm_div, norm_mul, norm_star, nu, hc, div_le_one q0]; exact ml1 le_rfl Rb.qle q0.le)),
    monomialElement_fixes_of_norm_eq_one hw _ (by rw [norm_div, norm_neg, norm_star, nu, hc, div_self q0.ne']) hy hsy]
theorem monomialElement_torus_translate (hi : (i : ℕ) + 1 = n) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) (hsy : π (mA (Sum.inl i) 1 one_ne_zero) y = y) :
    π (mA (Sum.inl i) 1 one_ne_zero) (π (tU (zt n + Pi.single i 1)) y) = π (tU (zt n + -Pi.single i 1)) y := by
  have nu : ‖(unif v).val‖ = (qv v)⁻¹ := norm_unif v
  have q0 := inv_pos.2 (residueCard_pos₃ v)
  rw [← pi_mul, Fr.unitaryTorus_add, ← mul_assoc, ← torusElement_commute_of_eq_zero (zt_last_eq_zero hi) (g := mA (Sum.inl i) 1 one_ne_zero) (M := Mam 1) rfl, mul_assoc, s_t,
    Fr.unitaryTorus_add, ← mul_assoc, pi_mul,
    monomialElement_fixes_of_norm_eq_one (wa hi) _ (by rw [norm_div, norm_star, nu, div_self q0.ne']) hy hsy]
theorem keyL (un : IsOddUnramifiedInvolution v) (K : SkewResidueRepresentatives v) {p : Fv F v} (hp : ‖p‖ = (qv v)⁻¹) (hst : star p = p) (hi : (i : ℕ) + 1 = n) {y : V}
    (hy : y ∈ fx π (UnitaryIwahori n v)) (hsy : π (mA (Sum.inl i) 1 one_ne_zero) y = y) :
    (Nat.card K.κ : ℂ) • ej hs I_cpt (π (tU (zt n + Pi.single i 1)) (ej hs I_cpt (π (tU (zt n + -Pi.single i 1)) y))) =
      ej hs I_cpt (π (tU (zt n + Pi.single i 1)) (π (tU (zt n + -Pi.single i 1)) y)) +
      ((Nat.card K.κ : ℂ) - 1) • ej hs I_cpt (π (tU (zt n + Pi.single i 1)) (π (tU (zt n)) y)) := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one (wa hi)
  refine functional_iwahoriAverage_eq_of_invariant hs un.1 hp hst K (wa hi) (ej hs I_cpt ∘ₗ π (tU (zt n + Pi.single i 1)))
    (fun u u1 u2 z => Fr.kn hs (dominant_add_single_last hi) u1 u2 z) _ _ (fun h hh => H_fix hi hy hsy hh) fun c h hc => ?_
  rw [LinearMap.comp_apply, F1 hi hy hsy h hc]
  have W1 : Fr.W (zt n + Pi.single i 1) (l (Sum.inl i : SymplecticIndex₂ n)) = 1 := by
    rw [Fr.W_add, weight_eq_stepTowardZero, W_e hi, p0]; norm_num [StepTowardZero, UnitPartInt]
  have P1 : Pg 1 (Fr.W (-(zt n + Pi.single i 1))) (l (Sum.inl i : SymplecticIndex₂ n)) = 1 + (2 * n + 1) := by
    simp only [Pg, Equiv.Perm.one_apply, Fr.W_neg, W1, p0]; ring
  exact Fr.average_unitaryTorus_apply_eq_of_bound hs (In.bdB (Fr.mon_t (v := v) _).sym _ (e := 1) (by simp [(residueCard_pos₃ v).le]) (by
    rw [_root_.norm_inv, hc]; simp) (by rw [P1]; linarith) (by rw [P1]; linarith)) _
theorem keyΛ {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ} (un : IsOddUnramifiedInvolution v) (K : SkewResidueRepresentatives v) {p : Fv F v} (hp : ‖p‖ = (qv v)⁻¹)
    (hst : star p = p) (ur : Unram v ψ) (wh : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z)
    (hi : (i : ℕ) + 1 = n) {y : V}
    (hy : y ∈ fx π (UnitaryIwahori n v)) (hsy : π (mA (Sum.inl i) 1 one_ne_zero) y = y) :
    (Nat.card K.κ : ℂ) • Λ (ej hs I_cpt (π (tU (zt n + -Pi.single i 1)) y)) =
      Λ (π (tU (zt n + -Pi.single i 1)) y) + ((Nat.card K.κ : ℂ) - 1) • Λ (π (tU (zt n)) y) := by
  refine functional_iwahoriAverage_eq_of_invariant hs un.1 hp hst K (wa hi) Λ (fun u u1 u2 z => ?_) _ _ (fun h hh => H_fix hi hy hsy hh) fun c h hc => ?_
  · rw [wh u u1, whittakerCharacter_eq_one_of_integral ur (mem_I.1 u2).1, one_mul]
  · have hw := wa hi
    rw [F1 hi hy hsy h hc, wh _ (heisenbergElement_mem_borelRadical hw _), chU, whittakerArgument_heisenbergElement hi]; simp
theorem van {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ} (un : IsOddUnramifiedInvolution v) (ur : Unram v ψ)
    (wh : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z) (hi : (i : ℕ) + 1 = n) {y : V}
    (hy : y ∈ fx π (UnitaryIwahori n v)) : Λ (π (tU (zt n + -Pi.single i 1)) y) = 0 := by
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one (wa hi)
  obtain ⟨x, hx, hψ⟩ := ur.2
  have hb := Rb.hbb (-star x) (d := 0) (by simp)
  have nb : ‖Rb.bb (-star x) 0‖ ≤ qv v ^ (2 : ℤ) := by
    rw [Rb.bb, add_zero, norm_div, un.1, div_one, zpow_ofNat, pow_two]
    simp only [norm_neg, norm_star, norm_mul, star_neg, star_star]
    exact mul_le_mul hx hx (norm_nonneg _) (residueCard_pos₃ v).le
  have W1 : Fr.W (zt n + -Pi.single i 1) (l (Sum.inl i : SymplecticIndex₂ n)) = -1 := by
    rw [Fr.W_add, Fr.W_neg, weight_eq_stepTowardZero, W_e hi, p0]; norm_num [StepTowardZero, UnitPartInt]
  have P1 : Pg 1 (Fr.W (zt n + -Pi.single i 1)) (l (Sum.inl i : SymplecticIndex₂ n)) = 1 + (2 * n + 1) := by
    simp only [Pg, Equiv.Perm.one_apply, W1, p0]; ring
  have B := bounded_heisenbergElement (Fr.mon_t (v := v) (zt n + -Pi.single i 1)).sym hb (e := 1) (e' := 2) (by simpa using hx) nb
    (by rw [P1]; linarith) (by rw [P1]; linarith)
  have e := translate_fixed_of_conj_mem_iwahori₂ hy ((Fr.mon_t (v := v) (zt n + -Pi.single i 1)).bd B)
  have := congrArg Λ e
  rw [wh _ (heisenbergElement_mem_borelRadical (wa hi) _), chU, whittakerArgument_heisenbergElement hi] at this
  simp only [star_neg, star_star, neg_neg] at this
  exact by_contra fun z => hψ (Circle.ext (inv_eq_one.1 ((mul_eq_right₀ z).1 this)))
end UnitaryLift.UnitaryCasselmanShalika₂.RankOneHeckeRelation
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
namespace RankOneHeckeRelation
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {i : Fin n} {μ ν : Fin n → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
  {hs : Smooth π} {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ} {θ : (Fin n → ℤ) → Module.End ℂ (fx π (UnitaryIwahori n v))}
theorem mem_fixedSubspace_iff_apply_eq {g : OddUnitaryAtPlace n v} {y : fx π (UnitaryIwahori n v)} : y ∈ IwahoriFixedVectorsFixedBy π g ↔ π g y = y := by
  simp [IwahoriFixedVectorsFixedBy, sub_eq_zero]
theorem coe_iwahoriTranslationOperator_eq_smul (μ) (y : fx π (UnitaryIwahori n v)) : (IwahoriTranslationOperator hs μ y : V) = ((qv v : ℂ) ^ hρU μ) • ej hs I_cpt (π (tU μ) y) := rfl
theorem hρ_add : hρU (μ + ν) = hρU μ + hρU ν := by simp [hρU, mul_add, Finset.sum_add_distrib]
theorem hρ_e (hi : (i : ℕ) + 1 = n) : hρU (Pi.single i 1 : Fin n → ℤ) = 1 := by
  rw [hρU, Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp)]
  simp; omega
theorem W_i (h : μ i = 0) : Fr.W μ (l (Sum.inl i : SymplecticIndex₂ n)) = 0 := h
theorem W_is (h : μ i = 0) : Fr.W μ (l (Sum.inl i : SymplecticIndex₂ n).swap) = 0 := by
  have := Fr.cocharacterWeight_swap (μ := μ) (l (Sum.inl i : SymplecticIndex₂ n)); rw [W_i h, neg_zero] at this; exact this
theorem W_o : Fr.W μ (o : OddUnitaryIndex n) = 0 := rfl
theorem W_nsmul' (k : ℕ) (c : OddUnitaryIndex n) : Fr.W (k • zt n) c = k * StepTowardZero (pp c) := by rw [Fr.W_nsmul, weight_eq_stepTowardZero]
theorem D_k (k : ℕ) : Fr.D (k • zt n) := fun r s e => by
  rw [W_nsmul', W_nsmul']; exact mul_le_mul_of_nonneg_left (by have := D_z (n := n) r s e; rwa [weight_eq_stepTowardZero, weight_eq_stepTowardZero] at this) (by positivity)
theorem D_gen (hi : (i : ℕ) + 1 = n) (h : μ i = 0) : ∃ k : ℕ, Fr.D (k • zt n + μ) := by
  have hw := wa hi
  obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one hw
  have Wz : ∀ c : OddUnitaryIndex n, -1 ≤ pp c → pp c ≤ 1 → Fr.W μ c = 0 ∧ StepTowardZero (pp c) = 0 := fun c x y => ⟨by
    rcases pp_lt_neg_one_or_eq_or_one_lt hw c with z | rfl | rfl | rfl | z
    · omega
    · exact W_is h
    · exact W_o
    · exact W_i h
    · omega, by unfold StepTowardZero; split_ifs <;> omega⟩
  have E : ∀ᶠ k : ℕ in atTop, ∀ r s : OddUnitaryIndex n, pp r < pp s → Fr.W (k • zt n + μ) r ≤ Fr.W (k • zt n + μ) s := by
    refine eventually_all.2 fun r => eventually_all.2 fun s =>
      (eventually_ge_atTop (Fr.W μ r - Fr.W μ s).toNat).mono fun k hk x => ?_
    rw [Fr.W_add, Fr.W_add, W_nsmul', W_nsmul']
    have hk' : Fr.W μ r - Fr.W μ s ≤ k := by omega
    by_cases b : -1 ≤ pp r ∧ pp s ≤ 1
    · obtain ⟨a1, a2⟩ := Wz r b.1 (by omega)
      obtain ⟨b1, b2⟩ := Wz s (by omega) b.2
      rw [a1, a2, b1, b2]
    · have d : 1 ≤ StepTowardZero (pp s) - StepTowardZero (pp r) := by unfold StepTowardZero; split_ifs <;> omega
      have k0 : (0 : ℤ) ≤ k := by positivity
      nlinarith
  obtain ⟨k, hk⟩ := E.exists
  exact ⟨k, hk⟩
section parts
variable (R : R1 (UnitaryIwahori n v)) (hRs : R.s = mA (Sum.inl i) 1 one_ne_zero)
  (hRX : R.X = {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-(0 : ℤ)) ∧ ‖b‖ ≤ qv v ^ (-(0 : ℤ)) ∧ g = rankOneRootElement (Sum.inl i) x b h})
  (H : HeckeRelationHypotheses π hs ψ Λ θ) (hi : (i : ℕ) + 1 = n)
include hRs hRX H hi
theorem part1 (hD : Fr.D μ) (h : μ i = 0) {y : fx π (UnitaryIwahori n v)} (hy : y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero)) :
    θ μ y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero) := by
  have hy' := mem_fixedSubspace_iff_apply_eq.1 hy
  have comm : π R.s (π (tU μ) y) = π (tU μ) y := by
    rw [hRs, ← pi_mul, ← torusElement_commute_of_eq_zero h (M := Mam 1) rfl, pi_mul, hy']
  have h1 := R.step hs I_cpt (π (tU μ) y) fun x hx => by
    have hI := R.xI x hx
    rw [hRX] at hx; obtain ⟨x', b, hb, -, -, rfl⟩ := hx
    rw [← pi_mul, ← torusElement_commute_of_eq_zero h (M := XBm x' b) rfl, pi_mul, y.2 _ hI]
  have sf := R.reflection_fixes_add_smul_average hs I_cpt (ej_mem_fx hs I_cpt (π (tU μ) y))
  rw [h1, comm] at sf
  have hθ := H.dom μ hD.anti hD.last
  have qn : (1 + (R.Q : ℂ)) ≠ 0 := by rw [add_comm]; exact Nat.cast_add_one_ne_zero R.Q
  have e2 : (1 + (R.Q : ℂ)) • π R.s (ej hs I_cpt (π (tU μ) y)) = (1 + (R.Q : ℂ)) • ej hs I_cpt (π (tU μ) y) := by
    rw [add_smul, add_smul, one_smul, one_smul]
    simpa only [map_add, map_smul] using sf
  have e3 := smul_right_injective V qn e2
  rw [mem_fixedSubspace_iff_apply_eq, hθ, coe_iwahoriTranslationOperator_eq_smul, map_smul, ← hRs, e3]
theorem i1 [FiniteDimensional ℂ (fx π (UnitaryIwahori n v))] (h : μ i = 0) {y : fx π (UnitaryIwahori n v)}
    (hy : y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero)) : θ μ y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero) := by
  have cn : ∀ (μ : Fin n → ℤ) y, θ (-μ) (θ μ y) = y := fun μ y => by rw [← H.add, neg_add_cancel, H.zero]
  have inj : ∀ μ, Function.Injective (θ μ) := fun μ => Function.LeftInverse.injective (cn μ)
  obtain ⟨k, hk⟩ := D_gen hi h
  have zk : (k • zt n) i = 0 := by simp [zt_last_eq_zero hi]
  have i0 : ∀ μ : Fin n → ℤ, Fr.D μ → μ i = 0 → ∀ y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero),
      θ μ y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero) := fun μ d e y hy => part1 R hRs hRX H hi d e hy
  obtain ⟨y', e'⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((θ (k • zt n)).restrict (i0 _ (D_k k) zk)) from
    fun _ _ h => Subtype.ext (inj _ (congrArg Subtype.val h))) ⟨_, i0 _ hk (by rw [Pi.add_apply, zk, h, add_zero]) y hy⟩
  rw [← inj _ ((congrArg Subtype.val e').trans (H.add _ _ _))]; exact y'.2
theorem part2 [FiniteDimensional ℂ (fx π (UnitaryIwahori n v))] (K : SkewResidueRepresentatives v) (hQ : (R.Q : ℝ) = qv v * Nat.card K.κ) {y : fx π (UnitaryIwahori n v)}
    (hy : y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero)) :
    θ (zt n + Pi.single i 1) y + θ (zt n + -Pi.single i 1) y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero) ∧
      Λ (θ (zt n + -Pi.single i 1) y : V) = 0 := by
  have cn : ∀ (μ : Fin n → ℤ) y, θ (-μ) (θ μ y) = y := fun μ y => by rw [← H.add, neg_add_cancel, H.zero]
  have inj : ∀ μ, Function.Injective (θ μ) := fun μ => Function.LeftInverse.injective (cn μ)
  have un := H.un
  obtain ⟨p, hp, hst⟩ := un.herm
  have hsy := mem_fixedSubspace_iff_apply_eq.1 hy
  have k1 := keyL hs un K hp hst hi y.2 hsy
  have k2 := keyΛ hs un K hp hst H.ur H.wh hi y.2 hsy
  have v0 := van un H.ur H.wh hi y.2
  have Dzz : Fr.D (zt n + zt n) := D_add D_z D_z
  have Dzez := D_add (dominant_add_single_last hi) D_z
  have d1 := H.dom _ (dominant_add_single_last hi).anti (dominant_add_single_last hi).last
  have d2 := H.dom _ (D_z (n := n)).anti (D_z (n := n)).last
  have d3 := H.dom _ Dzz.anti Dzz.last
  have d4 := H.dom _ Dzez.anti Dzez.last
  have e1 : zt n + Pi.single i 1 + (zt n + -Pi.single i 1) = zt n + zt n := by abel
  have hρ1 : hρU (zt n + Pi.single i 1) = hρU (zt n) + 1 := by rw [hρ_add, hρ_e hi]
  have hρ2 : hρU (zt n + zt n) = hρU (zt n) + hρU (zt n) := hρ_add
  have hρ3 : hρU (zt n + Pi.single i 1 + zt n) = hρU (zt n) + 1 + hρU (zt n) := by rw [hρ_add, hρ1]
  have hκ : ((Nat.card K.κ : ℂ)) * (Nat.card K.κ : ℂ) = ((qv v : ℝ) : ℂ) := by rw [← K.card]; push_cast; ring
  have κ0 : (Nat.card K.κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne K)
  have q0 : ((qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
  have Q0 : ((qv v : ℝ) : ℂ) ^ hρU (zt n) ≠ 0 := zpow_ne_zero _ q0
  have hQ' : (R.Q : ℂ) = ((qv v : ℝ) : ℂ) * (Nat.card K.κ : ℂ) := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hQ
  rw [← pi_mul, ← pi_mul, ← Fr.unitaryTorus_add, ← Fr.unitaryTorus_add, e1] at k1
  obtain ⟨Em, hEm⟩ : ∃ Em : fx π (UnitaryIwahori n v), (Em : V) = ej hs I_cpt (π (tU (zt n + -Pi.single i 1)) y) :=
    ⟨⟨_, ej_mem_fx hs I_cpt _⟩, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep : fx π (UnitaryIwahori n v), (Ep : V) = ej hs I_cpt (π (tU (zt n + Pi.single i 1)) y) :=
    ⟨⟨_, ej_mem_fx hs I_cpt _⟩, rfl⟩
  rw [← hEm] at k1 k2
  have Eform : Em = (((qv v : ℝ) : ℂ) ^ hρU (zt n))⁻¹ • ((Nat.card K.κ : ℂ) • θ (zt n + -Pi.single i 1) y +
      (1 - (Nat.card K.κ : ℂ)⁻¹) • θ (zt n) y) := by
    apply inj (zt n + Pi.single i 1)
    rw [map_smul, map_add, map_smul, map_smul, ← H.add, ← H.add, e1, d1, d3, d4]
    refine Subtype.ext ?_
    simp only [Submodule.coe_smul, Submodule.coe_add, coe_iwahoriTranslationOperator_eq_smul, hρ1, hρ2, hρ3]
    rw [(eq_inv_smul_iff₀ κ0).2 k1]
    simp only [zpow_add₀ q0, zpow_one]
    generalize ((qv v : ℝ) : ℂ) ^ hρU (zt n) = Qc at Q0 ⊢
    rw [← hκ]
    match_scalars <;> field_simp <;> ring
  have hN : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, Λ (π u z) = Λ z := fun u u1 u2 z => by
    rw [H.wh u u1, whittakerCharacter_eq_one_of_integral H.ur (mem_I.1 u2).1, one_mul]
  have hzΛ : Λ (θ (zt n) y : V) = ((qv v : ℝ) : ℂ) ^ hρU (zt n) * Λ (π (tU (zt n)) y) := by
    rw [d2, coe_iwahoriTranslationOperator_eq_smul, map_smul, low_L hs Λ hN D_z y.2, smul_eq_mul]
  have hE := congrArg (fun x : fx π (UnitaryIwahori n v) => Λ (x : V)) Eform
  simp only [Submodule.coe_smul, Submodule.coe_add, map_smul, map_add, smul_eq_mul] at hE
  rw [v0, zero_add, smul_eq_mul, smul_eq_mul, hE, hzΛ] at k2
  have hX : (Nat.card K.κ : ℂ) * (Nat.card K.κ : ℂ) * (((qv v : ℝ) : ℂ) ^ hρU (zt n))⁻¹ *
      Λ (θ (zt n + -Pi.single i 1) y : V) = 0 := by
    generalize ((qv v : ℝ) : ℂ) ^ hρU (zt n) = Qc at Q0 k2
    have t : (Nat.card K.κ : ℂ) * (Qc⁻¹ * ((1 - (Nat.card K.κ : ℂ)⁻¹) * (Qc * Λ (π (tU (zt n)) y)))) =
        ((Nat.card K.κ : ℂ) - 1) * Λ (π (tU (zt n)) y) := by field_simp
    linear_combination k2 - t
  refine ⟨?_, ((mul_eq_zero.1 hX).resolve_left (mul_ne_zero (mul_ne_zero κ0 κ0) (inv_ne_zero Q0)))⟩
  have st := R.average_reflection_average_eq hs I_cpt (π (tU (zt n + Pi.single i 1)) y) fun x hx => by
    rw [hRX] at hx; obtain ⟨x', b, hb, h1, h2, rfl⟩ := hx
    rw [hRs]
    obtain ⟨p0, p1, p2⟩ := Rb.positions_of_weight_eq_one (wa hi)
    have n1 : (1 : ℤ) ≤ n := by omega
    have W1 : Fr.W (zt n + Pi.single i 1) (l (Sum.inl i : SymplecticIndex₂ n)) = 1 := by
      rw [Fr.W_add, weight_eq_stepTowardZero, W_e hi, p0]; norm_num [StepTowardZero, UnitPartInt]
    have Ws : Fr.W (zt n + Pi.single i 1) (l (Sum.inl i : SymplecticIndex₂ n).swap) = -1 := by
      rw [Fr.W_add, weight_eq_stepTowardZero, W_e hi, p2]; norm_num [StepTowardZero, UnitPartInt]
    have Pf : ∀ q, Pg 1 (Fr.W (zt n + Pi.single i 1)) (f3 (Sum.inl i) q) = ![-2 * (n : ℤ), 0, 2 * n] q := fun q => by
      fin_cases q
      · show pp (l (Sum.inl i : SymplecticIndex₂ n)) - (2 * n + 1) * Fr.W (zt n + Pi.single i 1) (l (Sum.inl i : SymplecticIndex₂ n)) = _
        rw [p0, W1]; simp
      · show pp (o : OddUnitaryIndex n) - (2 * n + 1) * Fr.W (zt n + Pi.single i 1) (o : OddUnitaryIndex n) = _
        rw [p1, W_o]; simp
      · show pp (l (Sum.inl i : SymplecticIndex₂ n).swap) - (2 * n + 1) * Fr.W (zt n + Pi.single i 1) (l (Sum.inl i : SymplecticIndex₂ n).swap) = _
        rw [p2, Ws]; simp
    have h1' : ‖x'‖ ≤ 1 := by simpa using h1
    have h2' : ‖b‖ ≤ 1 := by simpa using h2
    have L := Rb.LM_le (u := (1 : Fv F v)) (x := x') (b := b) (by simpa using h1') (by simpa using h2') (by simpa using h1')
    refine translate_fixed_of_conj_mem_iwahori₂ y.2 ((Fr.mon_t _).bd (bdΦ (Rb.mat_reflectionConjRootElem one_ne_zero x' b hb) fun p q => ?_))
    simp only [Pf]
    fin_cases p <;> fin_cases q <;>
      first
      | (left; simp [Rb.RankOneLowerMatrix]; done)
      | (right; exact ⟨0, by simpa using L _ _, by simp⟩)
  have sf := R.reflection_fixes_add_smul_average hs I_cpt (ej_mem_fx hs I_cpt (π (tU (zt n + Pi.single i 1)) y))
  rw [st, hRs, monomialElement_torus_translate hi y.2 hsy, ← hEp, ← hEm] at sf
  have hT : Ep + (Em + ((R.Q : ℂ) - 1) • Ep) ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero) := mem_fixedSubspace_iff_apply_eq.2 (by
    simpa only [Submodule.coe_smul, Submodule.coe_add] using sf)
  have hz' := i1 R hRs hRX H hi (zt_last_eq_zero hi) hy
  have hθp : θ (zt n + Pi.single i 1) y = (((qv v : ℝ) : ℂ) ^ hρU (zt n) * ((qv v : ℝ) : ℂ)) • Ep := Subtype.ext (by
    rw [d1, coe_iwahoriTranslationOperator_eq_smul, hρ1, zpow_add₀ q0, zpow_one, Submodule.coe_smul, hEp])
  have E1 : θ (zt n + Pi.single i 1) y + θ (zt n + -Pi.single i 1) y =
      (((qv v : ℝ) : ℂ) ^ hρU (zt n) * (Nat.card K.κ : ℂ)⁻¹) • (Ep + (Em + ((R.Q : ℂ) - 1) • Ep)) -
      ((Nat.card K.κ : ℂ)⁻¹ * (1 - (Nat.card K.κ : ℂ)⁻¹)) • θ (zt n) y := by
    rw [Eform, hθp, hQ']
    generalize ((qv v : ℝ) : ℂ) ^ hρU (zt n) = Qc at Q0 ⊢
    rw [← hκ]
    match_scalars <;> field_simp <;> ring
  rw [E1]
  exact sub_mem (Submodule.smul_mem _ _ hT) (Submodule.smul_mem _ _ hz')
end parts
end RankOneHeckeRelation
open RankOneHeckeRelation in
theorem heckeB : StHeckeB := fun hR F _ _ v _ _ n V _ _ π hs ψ Λ θ fd H i hi => by
  haveI := fd
  obtain ⟨K⟩ := H.un.nonempty_skewResidueRepresentatives
  obtain ⟨R, r1, r2, r3⟩ := hR F v n (Sum.inl i) 0 1 one_ne_zero H.un (by simp) (.inl ⟨rfl, wa hi⟩)
  refine ⟨fun z hz y hy => i1 R r1 r2 H hi hz hy, fun y hy => ?_⟩
  have y1 := i1 R r1 r2 H hi (μ := -zt n) (by simp [zt_last_eq_zero hi]) hy
  obtain ⟨a, b⟩ := part2 R r1 r2 H hi K (r3 rfl K) y1
  rw [← H.add, ← H.add, show zt n + Pi.single i 1 + -zt n = Pi.single i 1 by abel,
    show zt n + -Pi.single i 1 + -zt n = -Pi.single i 1 by abel] at a
  rw [← H.add, show zt n + -Pi.single i 1 + -zt n = -Pi.single i 1 by abel] at b
  exact ⟨a, b⟩
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals
namespace TorusMonomialElements
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] {n : ℕ}
def dU (μ : Fin n → ℤ) : OddUnitaryIndex n → ℤ := Sum.elim (Sum.elim μ fun i => -μ i) 0
theorem t_val (μ : Fin n → ℤ) (i j : Fin n) : (tμ n v μ).val i j = if i = j then ((unif v ^ μ i : (Fv F v)ˣ) : Fv F v) else 0 := by
  simp [tμ, diagonalGL_val, diagonal_apply]
theorem inv_torusElement_apply (μ : Fin n → ℤ) (i j : Fin n) : ((tμ n v μ)⁻¹).val i j = if i = j then ((unif v ^ (-μ i) : (Fv F v)ˣ) : Fv F v) else 0 := by
  rw [tμ, ← diagonalGL_inv₃, diagonalGL_val, diagonal_apply]; simp
theorem monomial_torusElement (μ : Fin n → ℤ) : Mon (tU μ : OddUnitaryAtPlace n v) 1 (dU μ) := by
  refine ⟨fun i j => ?_, fun _ => rfl, fun i => ?_⟩
  · rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp only [tU, mat_emb, mat_siegelLevi₂, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        conjTranspose_apply, t_val, inv_torusElement_apply, dU, Sum.elim_inl, Sum.elim_inr, Equiv.Perm.one_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Matrix.zero_apply, one_apply_eq, norm_zero, Pi.zero_apply]
    · by_cases e : i = j
      · subst e; rw [if_pos rfl, if_pos rfl, norm_unif_zpow]
      · rw [if_neg e, if_neg (Ne.symm e), norm_zero]
    · by_cases e : i = j
      · subst e; rw [if_pos rfl, if_pos rfl, norm_star, norm_unif_zpow, neg_neg]
      · rw [if_neg (Ne.symm e), if_neg (Ne.symm e), star_zero, norm_zero]
    all_goals first | rfl | simp
  · rcases i with (i | i) | i <;> simp [dU, sw]
theorem bd_one (P : OddUnitaryIndex n → ℤ) (i j : OddUnitaryIndex n) : ‖(1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j‖ ≤ cq v n ^ (P i - P j) := by
  by_cases e : i = j
  · subst e; rw [one_apply_eq, norm_one, sub_self, zpow_zero]
  · rw [one_apply_ne e, norm_zero]; exact (zpow_pos zero_lt_cq _).le
theorem bd_single (P : OddUnitaryIndex n → ℤ) {p q : OddUnitaryIndex n} {c : Fv F v} {m : ℤ} (h : ‖c‖ ≤ qv v ^ m)
    (e : (2 * n + 1) * m ≤ P p - P q) (i j : OddUnitaryIndex n) :
    ‖(single p q c : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j‖ ≤ cq v n ^ (P i - P j) := by
  rw [single_apply]; split_ifs with k
  · obtain ⟨rfl, rfl⟩ := k; exact le_c h e
  · rw [norm_zero]; exact (zpow_pos zero_lt_cq _).le
theorem norm_whittakerArgument_le_one_of_mem_iwahori {g : OddUnitaryAtPlace n v} (h : g ∈ UnitaryIwahori n v) : ‖whittakerArgument g‖ ≤ 1 := by
  have h1 := (mem_I.1 h).1
  refine norm_add_le_of_le_local ?_ (norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_)
  · rw [superdiagonalSum_fin]
    refine norm_sum_le_of_le_local _ _ zero_le_one fun i _ => norm_sum_le_of_le_local _ _ zero_le_one fun j _ => ?_
    split_ifs
    · exact h1 _ _
    · simp
  · rw [norm_mul, eA]; split_ifs
    · simpa using h1 _ _
    · simp
theorem key {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} {Λ : V →ₗ[ℂ] ℂ}
    {t u : OddUnitaryAtPlace n v} {c : ℂ} (h : t⁻¹ * u * t ∈ UnitaryIwahori n v) (hc : c ≠ 1) (hu : ∀ z, Λ (π u z) = c * Λ z)
    {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) : Λ (π t y) = 0 := by
  have e : π u (π t y) = π t y := by
    rw [← Module.End.mul_apply, ← map_mul, show u * t = t * (t⁻¹ * u * t) by group, map_mul, Module.End.mul_apply, hy _ h]
  have := hu (π t y)
  rw [e] at this
  have k : (1 - c) * Λ (π t y) = 0 := by linear_combination this
  exact (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 hc.symm)
theorem whittakerCharacter_ne_one {ψ : AddChar (Fv F v) Circle} {x : Fv F v} {g : OddUnitaryAtPlace n v} (e : whittakerArgument g = x) (h : ψ x ≠ 1) : chU ψ g ≠ 1 := by
  intro k
  apply h
  rw [chU, e, inv_eq_one] at k
  exact Subtype.ext (by simpa using k)
theorem nat_idx {μ : Fin n → ℤ} (h : ¬ Antitone μ) : ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ μ i < μ j := by
  cases n with
  | zero => exact absurd (fun a => a.elim0) h
  | succ m =>
    rw [Fin.antitone_iff_succ_le] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i.castSucc, i.succ, by simp, hi⟩
theorem last_idx {μ : Fin n → ℤ} (h : ¬ 0 ≤ lastZ μ) : ∃ i : Fin n, (i : ℕ) + 1 = n ∧ μ i < 0 := by
  cases n with
  | zero => simp [lastZ] at h
  | succ m =>
    refine ⟨Fin.last m, by simp, ?_⟩
    simpa [lastZ, eA_succ_eq_single_last] using h
end TorusMonomialElements
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals
namespace TorusMonomialElements
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] {n : ℕ}
theorem rad_of {g : OddUnitaryAtPlace n v} (H : ∀ p q, pp p ≤ pp q → mat g p q = (1 : Matrix _ _ _) p q) : g ∈ OddUnitaryBorelRadical n (Fv F v) :=
  mem_unipotentRadicalGL.2 H
theorem whittakerArgument_adjacentRootElement_eq {i j : Fin n} (hj : (j : ℕ) = i + 1) (h : (Sum.inl i : SymplecticIndex₂ n) ≠ Sum.inl j)
    (e : (Sum.inl j : SymplecticIndex₂ n) ≠ (Sum.inl i : SymplecticIndex₂ n).swap) (c : Fv F v) : whittakerArgument (xA h e c) = c := by
  have ij : i ≠ j := fun z => h (congrArg _ z)
  have e1 : ∀ p q : Fin n, mat (xA h e c) (l (.inl p)) (l (.inl q)) =
      (1 : Matrix (Fin n) (Fin n) (Fv F v)) p q + if p = i ∧ q = j then c else 0 := fun p q => by
    rw [mat_xA]; simp [single_apply, one_apply, @eq_comm _ i p, @eq_comm _ j q]
  have e2 : ∀ p : Fin n, mat (xA h e c) (l (.inl p)) o = 0 := fun p => by
    rw [mat_xA]; simp [one_apply]
  rw [whittakerArgument, superdiagonalSum_fin, Finset.sum_eq_zero (s := Finset.univ) (f := fun i => eA n (Fv F v) i * _) fun p _ => by
    rw [show mat (xA h e c) (.inl (.inl p)) (.inr ()) = 0 from e2 p, mul_zero], add_zero,
    Finset.sum_eq_single i, Finset.sum_eq_single j]
  · show (if (j : ℕ) = i + 1 then mat (xA h e c) (l (.inl i)) (l (.inl j)) else 0) = c
    rw [if_pos hj, e1, one_apply_ne ij, if_pos ⟨rfl, rfl⟩, zero_add]
  · intro q _ k
    refine if_neg fun z => k (Fin.ext (by omega))
  · simp
  · intro p _ k
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with z
    · show mat (xA h e c) (l (.inl p)) (l (.inl q)) = 0
      rw [e1, if_neg fun w => k w.1, one_apply_ne fun w => by subst w; omega, add_zero]
    · rfl
  · simp
theorem whittakerArgument_heisenbergElement_eq_neg_star {i : Fin n} (hi : (i : ℕ) + 1 = n) (x b : Fv F v) (h) : whittakerArgument (rankOneRootElement (.inl i) x b h) = -star x := by
  have e1 : ∀ p q : Fin n, mat (rankOneRootElement (.inl i) x b h) (l (.inl p)) (l (.inl q)) = (1 : Matrix (Fin n) (Fin n) (Fv F v)) p q := fun p q => by
    rw [mat_rankOneUnipotent]; simp [one_apply]
  have e2 : ∀ p : Fin n, mat (rankOneRootElement (.inl i) x b h) (l (.inl p)) o = if p = i then -star x else 0 := fun p => by
    rw [mat_rankOneUnipotent]; simp [single_apply, one_apply, eq_comm]
  rw [whittakerArgument, superdiagonalSum_fin, Finset.sum_eq_zero (s := Finset.univ) (f := fun p => ∑ q, _) fun p _ =>
    Finset.sum_eq_zero fun q _ => by
      split_ifs with z
      · show mat (rankOneRootElement (.inl i) x b h) (l (.inl p)) (l (.inl q)) = 0
        rw [e1, one_apply_ne fun w => by subst w; omega]
      · rfl, zero_add, Finset.sum_eq_single i]
  · show eA n (Fv F v) i * mat (rankOneRootElement (.inl i) x b h) (l (.inl i)) o = _
    rw [e2, if_pos rfl, eA, if_pos hi, one_mul]
  · intro p _ k
    show eA n (Fv F v) p * mat (rankOneRootElement (.inl i) x b h) (l (.inl p)) o = 0
    rw [e2, if_neg k, mul_zero]
  · simp
theorem xA_N {a b : SymplecticIndex₂ n} (w : wtB n a = wtB n b + 1) (h : a ≠ b) (e : b ≠ a.swap) (c : Fv F v) :
    xA h e c ∈ OddUnitaryBorelRadical n (Fv F v) := rad_of fun p q k => by
  have := borelWeight_swap_eq_neg a; have := borelWeight_swap_eq_neg b
  rw [mat_xA, Matrix.add_apply, Matrix.add_apply, single_apply, single_apply, if_neg, if_neg, add_zero, add_zero]
  · rintro ⟨rfl, rfl⟩; simp only [position_isotropic_eq_weight] at k; omega
  · rintro ⟨rfl, rfl⟩; simp only [position_isotropic_eq_weight] at k; omega
theorem heisenbergElement_mem_oddUnitaryBorelRadical {a : SymplecticIndex₂ n} (w : wtB n a = 1) (x b : Fv F v) (h) : rankOneRootElement a x b h ∈ OddUnitaryBorelRadical n (Fv F v) := rad_of fun p q k => by
  have := borelWeight_swap_eq_neg a
  rw [mat_rankOneUnipotent, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, single_apply, single_apply, single_apply,
    if_neg, if_neg, if_neg, add_zero, add_zero, add_zero]
  · rintro ⟨rfl, rfl⟩; simp only [position_isotropic_eq_weight, pp_o_eq_zero] at k; omega
  · rintro ⟨rfl, rfl⟩; simp only [position_isotropic_eq_weight] at k; omega
  · rintro ⟨rfl, rfl⟩; simp only [position_isotropic_eq_weight, pp_o_eq_zero] at k; omega
theorem monomialActionPoint_inl (μ : Fin n → ℤ) (i : Fin n) : Pg 1 (dU μ) (l (.inl i)) = (n - i) - (2 * n + 1) * μ i := by
  simp [Pg, dU, position_isotropic_eq_weight, wtB]
theorem monomialActionPoint_inr (μ : Fin n → ℤ) (i : Fin n) : Pg 1 (dU μ) (l (.inr i)) = (i - n) + (2 * n + 1) * μ i := by
  simp [Pg, dU, position_isotropic_eq_weight, wtB]
theorem Pg_one_dU_o_eq_zero (μ : Fin n → ℤ) : Pg 1 (dU μ) o = 0 := by simp [Pg, dU, pp_o_eq_zero]
theorem xA_conj {μ : Fin n → ℤ} {i j : Fin n} (hj : (j : ℕ) = i + 1) (hμ : μ i < μ j) (h : (Sum.inl i : SymplecticIndex₂ n) ≠ Sum.inl j)
    (e : (Sum.inl j : SymplecticIndex₂ n) ≠ (Sum.inl i : SymplecticIndex₂ n).swap) {c : Fv F v} (hc : ‖c‖ ≤ qv v) :
    (tU μ : OddUnitaryAtPlace n v)⁻¹ * xA h e c * tU μ ∈ UnitaryIwahori n v := by
  have P : (0 : ℤ) ≤ (2 * n + 1) * (μ j - μ i - 1) := mul_nonneg (by omega) (by omega)
  refine (monomial_torusElement μ).bd fun p q => ?_
  have hc' : ‖c‖ ≤ qv v ^ (1 : ℤ) := by simpa using hc
  rw [mat_xA, Matrix.add_apply, Matrix.add_apply]
  refine norm_add_le_of_le_local (norm_add_le_of_le_local (bd_one _ p q) (bd_single _ hc' ?_ p q)) (bd_single _ (m := 1) (by simpa using hc') ?_ p q)
  · rw [monomialActionPoint_inl, monomialActionPoint_inl]; push_cast [hj]; linarith
  · show _ ≤ Pg 1 (dU μ) (l (.inr j)) - Pg 1 (dU μ) (l (.inr i))
    rw [monomialActionPoint_inr, monomialActionPoint_inr]; push_cast [hj]; linarith
theorem inv_torusElement_conj_xB_mem_iwahori {μ : Fin n → ℤ} {i : Fin n} (hi : (i : ℕ) + 1 = n) (hμ : μ i < 0) {x b : Fv F v} (h)
    (hx : ‖x‖ ≤ qv v) (hb : ‖b‖ ≤ qv v ^ (2 : ℤ)) : (tU μ : OddUnitaryAtPlace n v)⁻¹ * rankOneRootElement (.inl i) x b h * tU μ ∈ UnitaryIwahori n v := by
  have P : (0 : ℤ) ≤ (2 * n + 1) * (-μ i - 1) := mul_nonneg (by omega) (by omega)
  have hn : (n : ℤ) - i = 1 := by omega
  refine (monomial_torusElement μ).bd fun p q => ?_
  have hx' : ‖x‖ ≤ qv v ^ (1 : ℤ) := by simpa using hx
  rw [mat_rankOneUnipotent, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
  refine norm_add_le_of_le_local (norm_add_le_of_le_local (norm_add_le_of_le_local (bd_one _ p q) (bd_single _ (m := 1) (by simpa using hx') ?_ p q))
    (bd_single _ hb ?_ p q)) (bd_single _ hx' ?_ p q)
  · rw [monomialActionPoint_inl, Pg_one_dU_o_eq_zero]; linarith
  · show _ ≤ _ - Pg 1 (dU μ) (l (.inr i))
    rw [monomialActionPoint_inl, monomialActionPoint_inr]; linarith
  · show _ ≤ _ - Pg 1 (dU μ) (l (.inr i))
    rw [Pg_one_dU_o_eq_zero, monomialActionPoint_inr]; linarith
end TorusMonomialElements
open TorusMonomialElements
theorem van : StVan := by
  intro F _ _ v _ _ n V _ _ π ψ Λ hU hψ hΛ
  refine ⟨fun u hu hI z => ?_, fun μ hμ y hy => ?_⟩
  · rw [hΛ u hu, chU, hψ.1 _ (norm_whittakerArgument_le_one_of_mem_iwahori hI)]; simp
  obtain ⟨-, x0, hx, hψx⟩ := hψ
  by_cases hA : Antitone μ
  · obtain ⟨i, hi, hm⟩ := last_idx (fun z => hμ ⟨hA, z⟩)
    have t0 : (2 : Fv F v) ≠ 0 := two_ne_zero
    have s2 : star (2 : Fv F v)⁻¹ = 2⁻¹ := by simp
    obtain ⟨x, hxd⟩ : ∃ x : Fv F v, x = -star x0 := ⟨_, rfl⟩
    have hxs : -star x = x0 := by simp [hxd]
    have hn : ‖x‖ ≤ qv v := by simpa [hxd] using hx
    have h : -(x * star x) * 2⁻¹ + star (-(x * star x) * 2⁻¹) + star x * x = 0 := by
      simp only [star_mul', star_neg, star_star, s2]; field_simp; ring
    have hb : ‖-(x * star x) * 2⁻¹‖ ≤ qv v ^ (2 : ℤ) := by
      rw [norm_mul, norm_neg, norm_mul, norm_star, _root_.norm_inv, hU.1, inv_one, mul_one, zpow_ofNat, sq]
      exact mul_le_mul hn hn (norm_nonneg _) (residueCard_pos₃ v).le
    have w : wtB n (Sum.inl i : SymplecticIndex₂ n) = 1 := by simp [wtB]; omega
    exact key (inv_torusElement_conj_xB_mem_iwahori hi hm h hn hb) (whittakerCharacter_ne_one (by rw [whittakerArgument_heisenbergElement_eq_neg_star hi, hxs]) hψx) (hΛ _ (heisenbergElement_mem_oddUnitaryBorelRadical w _ _ h)) hy
  · obtain ⟨i, j, hj, hm⟩ := nat_idx hA
    have w : wtB n (Sum.inl i : SymplecticIndex₂ n) = wtB n (Sum.inl j : SymplecticIndex₂ n) + 1 := by simp [wtB]; omega
    have h : (Sum.inl i : SymplecticIndex₂ n) ≠ Sum.inl j := fun z => by rw [z] at w; omega
    have e : (Sum.inl j : SymplecticIndex₂ n) ≠ (Sum.inl i : SymplecticIndex₂ n).swap := nsw w
    exact key (xA_conj hj hm h e hx) (whittakerCharacter_ne_one (whittakerArgument_adjacentRootElement_eq hj h e x0) hψx) (hΛ _ (xA_N w h e x0)) hy
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
noncomputable section
namespace UnitaryLift
theorem UnitaryCasselmanShalika₂.core {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) [StarRing (AdelicSymplecticBasics.Fv F v)]
    [NormedStarGroup (AdelicSymplecticBasics.Fv F v)] (n : ℕ) (hn : 1 ≤ n) : UnitaryCasselmanShalika₂.StCore v n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact UnitaryCasselmanShalika₂.core0 UnitaryCasselmanShalika₂.heckeA UnitaryCasselmanShalika₂.heckeB UnitaryCasselmanShalika₂.rbc UnitaryCasselmanShalika₂.inj UnitaryCasselmanShalika₂.van
theorem tCS : IwasawaPropertiesAll → TSphOne → UnitaryCasselmanShalikaAll := fun _ => unitaryCasselmanShalikaAll_of_inert fun _ _ _ v _ _ n hn => UnitaryCasselmanShalika₂.core v n hn
end UnitaryLift
end
end
