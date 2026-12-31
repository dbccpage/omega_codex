import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.PlacesAbove
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.ConductorBound
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
set_option autoImplicit false
set_option maxHeartbeats 400000
open Polynomial
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

def PMf (M : Multiset ℂ) (f : ℕ) : ℂ[X] := (M.map fun l => C 1 - C l * X ^ f).prod

theorem eval_eulerPolynomial₂ (M : Multiset ℂ) (f : ℕ) (t : ℂ) : (PMf M f).eval t = (M.map fun l => 1 - l * t ^ f).prod := by
  simp [PMf, Polynomial.eval_multiset_prod, Multiset.map_map]

theorem factor_lc (l : ℂ) (hl : l ≠ 0) {f : ℕ} (hf : 1 ≤ f) :
    (C 1 - C l * X ^ f : ℂ[X]).leadingCoeff = -l ∧ (C 1 - C l * X ^ f : ℂ[X]).natDegree = f := by
  have e : (C 1 - C l * X ^ f : ℂ[X]) = C (-l) * X ^ f + C 1 := by rw [C_neg]; ring
  have hd : (C 1 : ℂ[X]).degree < (C (-l) * X ^ f).degree := by
    rw [degree_C one_ne_zero, degree_C_mul_X_pow f (neg_ne_zero.2 hl)]; exact_mod_cast (by omega : 0 < f)
  rw [e]
  exact ⟨by rw [leadingCoeff_add_of_degree_lt' hd, leadingCoeff_C_mul_X_pow],
    by rw [natDegree_add_eq_left_of_degree_lt hd, natDegree_C_mul_X_pow f _ (neg_ne_zero.2 hl)]⟩

theorem prod_map_neg_ne_zero (M : Multiset ℂ) (h0 : ∀ l ∈ M, l ≠ 0) : (M.map fun l => -l).prod ≠ 0 :=
  Multiset.prod_ne_zero fun h => by
    obtain ⟨l, hl, he⟩ := Multiset.mem_map.1 h
    exact h0 l hl (neg_eq_zero.1 he)

theorem leadingCoeff_natDegree_eulerPolynomial (M : Multiset ℂ) (f : ℕ) (hf : 1 ≤ f) (h0 : ∀ l ∈ M, l ≠ 0) :
    (PMf M f).leadingCoeff = (M.map fun l => -l).prod ∧ (PMf M f).natDegree = f * Multiset.card M := by
  constructor
  · rw [PMf, leadingCoeff_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun l hl => (factor_lc l (h0 l hl) hf).1)
  · rw [PMf, natDegree_multiset_prod, Multiset.map_map]
    · have e : M.map (natDegree ∘ fun l => (C 1 - C l * X ^ f : ℂ[X])) = M.map fun _ => f :=
        Multiset.map_congr rfl fun l hl => (factor_lc l (h0 l hl) hf).2
      rw [e, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]
    intro h
    obtain ⟨l, hl, he⟩ := Multiset.mem_map.1 h
    have := (factor_lc l (h0 l hl) hf).1
    rw [he, leadingCoeff_zero] at this
    exact h0 l hl (neg_eq_zero.1 this.symm)

theorem eulerPolynomial_ne_zero₂ (M : Multiset ℂ) (f : ℕ) (hf : 1 ≤ f) (h0 : ∀ l ∈ M, l ≠ 0) : PMf M f ≠ 0 := fun h => by
  have := (leadingCoeff_natDegree_eulerPolynomial M f hf h0).1
  rw [h, leadingCoeff_zero] at this
  exact prod_map_neg_ne_zero M h0 this.symm

theorem top_eq {k : ℕ} (M : Multiset ℂ) (Ms : Fin k → Multiset ℂ) (f : Fin k → ℕ) (hf : ∀ i, 1 ≤ f i)
    (h0 : ∀ l ∈ M, l ≠ 0) (h0' : ∀ i, ∀ l ∈ Ms i, l ≠ 0) (T : Set ℂ) (hT : T.Infinite)
    (h : ∀ t ∈ T, (M.map fun l => 1 - l * t).prod = ∏ i, ((Ms i).map fun l => 1 - l * t ^ f i).prod) (t : ℂ) :
    (M.map fun l => -l).prod * t ^ Multiset.card M =
      ∏ i, ((Ms i).map fun l => -l).prod * t ^ (f i * Multiset.card (Ms i)) := by
  have hp : PMf M 1 = ∏ i, PMf (Ms i) (f i) := by
    refine eq_of_infinite_eval_eq _ _ (hT.mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq, eval_eulerPolynomial₂, eval_prod, pow_one]
    exact h t ht
  have hl : (M.map fun l => -l).prod = ∏ i, ((Ms i).map fun l => -l).prod := by
    rw [← (leadingCoeff_natDegree_eulerPolynomial M 1 le_rfl h0).1, hp, leadingCoeff_prod]
    exact Finset.prod_congr rfl fun i _ => (leadingCoeff_natDegree_eulerPolynomial _ _ (hf i) (h0' i)).1
  have hd : Multiset.card M = ∑ i, f i * Multiset.card (Ms i) := by
    have := (leadingCoeff_natDegree_eulerPolynomial M 1 le_rfl h0).2
    rw [hp, natDegree_prod _ _ (fun i _ => eulerPolynomial_ne_zero₂ _ _ (hf i) (h0' i)), one_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => (leadingCoeff_natDegree_eulerPolynomial _ _ (hf i) (h0' i)).2
  rw [hl, hd, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]

section wd
open Matrix
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem A_det_ne (V : WD x n) (Φ : x.W) : LinearMap.det (ArtinGaloisProofs.e_e22.A V Φ) ≠ 0 := by
  refine (((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_).map (LinearMap.det (M := V.inertiaInvariantsKerMonodromy) (A := ℂ))).ne_zero
  refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
  have h0 : V.ρ Φ *ᵥ (u : Fin n → ℂ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
  have h1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ (u : Fin n → ℂ)) = u := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at h1
  exact h1.symm

theorem A_det_eq (V : WD x n) (Φ : x.W) : LinearMap.det (ArtinGaloisProofs.e_e22.A V Φ) = (ArtinGaloisProofs.e_e22.S V Φ).prod := by
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  rw [← LinearMap.det_toMatrix b, Matrix.det_eq_prod_roots_charpoly, LinearMap.charpoly_toMatrix]
  rfl

theorem S_ne (V : WD x n) (Φ : x.W) : ∀ l ∈ ArtinGaloisProofs.e_e22.S V Φ, l ≠ 0 := fun l hl h0 => by
  have := A_det_eq V Φ
  rw [Multiset.prod_eq_zero (h0 ▸ hl)] at this
  exact A_det_ne V Φ this

theorem card_S (V : WD x n) (Φ : x.W) : Multiset.card (ArtinGaloisProofs.e_e22.S V Φ) = Module.finrank ℂ V.inertiaInvariantsKerMonodromy := by
  rw [ArtinGaloisProofs.e_e22.S, ← LinearMap.charpoly_natDegree (ArtinGaloisProofs.e_e22.A V Φ)]
  exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _))

theorem detOn_neg (V : WD x n) (Φ : x.W) {t : ℂ} (ht : t ≠ 0) :
    LocalCorrespondence.detOn (-t • V.ρ Φ) V.inertiaInvariantsKerMonodromy = ((ArtinGaloisProofs.e_e22.S V Φ).map fun l => -l).prod * t ^ Multiset.card (ArtinGaloisProofs.e_e22.S V Φ) := by
  rw [ArtinGaloisProofs.InducedConductorBound.det_smul_on _ _ (neg_ne_zero.2 ht)]
  have : LocalCorrespondence.detOn (V.ρ Φ) V.inertiaInvariantsKerMonodromy = LinearMap.det (ArtinGaloisProofs.e_e22.A V Φ) := by
    rw [LocalCorrespondence.detOn, dif_pos (ArtinGaloisProofs.e_e22.inv_st V Φ)]; rfl
  rw [this, A_det_eq, card_S, show (fun l : ℂ => -l) = Neg.neg from rfl, Multiset.prod_map_neg, card_S, neg_pow]
  ring

def forgetN (V : WD x n) : WD x n where
  ρ := V.ρ
  N := 0
  smooth := V.smooth
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := V.ss

theorem monodromyInvariants_forgetMonodromy (V : WD x n) : (forgetN V).inertiaInvariantsKerMonodromy = V.inv := by
  simp [WD.inertiaInvariantsKerMonodromy, WD.inv, forgetN]

theorem forgetN_inv (V : WD x n) : (forgetN V).inv = V.inv := rfl

theorem forgetN_ind {k m : ℕ} {y : Fin k → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)} {V : ∀ i, WD (y i) m} {U : WD x n}
    (h : WD.IsInd e V U) : WD.IsInd e (fun i => forgetN (V i)) (forgetN U) := by
  obtain ⟨hn, j, hj, hj2⟩ := h
  exact ⟨hn, j, hj, fun i => ⟨by simp [forgetN], (hj2 i).2⟩⟩

end wd

theorem natpow_cpow (q f : ℕ) (z : ℂ) : (((q ^ f : ℕ) : ℂ)) ^ z = ((q : ℂ) ^ z) ^ f := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem range_inf (x : LocalCorrespondence.LF) : (Set.range fun z : ℂ => (x.q : ℂ) ^ (-z)).Infinite := by
  have hq : 1 < x.q := by exact_mod_cast ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (x.q : ℂ) ^ (-(n : ℂ))) (fun a b hab => ?_)
    fun n => ⟨n, rfl⟩
  simp only [Complex.cpow_neg, Complex.cpow_natCast, inv_inj] at hab
  exact Nat.pow_right_injective hq (by exact_mod_cast hab)

theorem detOn_monodromyInvariants_ind (hW : ArtinGalois.EL.WDc) {x : LocalCorrespondence.LF} {k : ℕ} {y : Fin k → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (y i)) {m n : ℕ}
    (V : ∀ i, WD (y i) m) (U : WD x n) (hU : WD.IsInd e V U) (f : Fin k → ℕ) (hf : ∀ i, 1 ≤ f i)
    (hq : ∀ i, (y i).q = x.q ^ f i) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {Ψ : ∀ i, (y i).W}
    (hΨ : ∀ i, LocalCorrespondence.LF.deg (Ψ i) = -1) (s : ℂ) :
    LocalCorrespondence.detOn (-(x.q : ℂ) ^ (-s) • U.ρ Φ) U.inertiaInvariantsKerMonodromy =
      ∏ i, LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (V i).ρ (Ψ i)) (V i).inertiaInvariantsKerMonodromy := by
  have hL : ∀ z, U.WeilDeligneLFactorInv Φ z = ∏ i, (V i).WeilDeligneLFactorInv (Ψ i) z := fun z =>
    (hW x k n y e m V U hU).2.2 Φ Ψ z hΦ hΨ
  have hpow : ∀ i (z : ℂ), ((y i).q : ℂ) ^ (-z) = ((x.q : ℂ) ^ (-z)) ^ f i := fun i z => by
    rw [hq i]; exact natpow_cpow _ _ _
  have hc : ∀ (M : Multiset ℂ) (t : ℂ), (M.map fun l => 1 - t * l) = M.map fun l => 1 - l * t :=
    fun M t => Multiset.map_congr rfl fun l _ => by ring
  have key := top_eq (ArtinGaloisProofs.e_e22.S U Φ) (fun i => ArtinGaloisProofs.e_e22.S (V i) (Ψ i)) f hf (S_ne U Φ)
    (fun i => S_ne (V i) (Ψ i)) _ (range_inf x) (by
      rintro t ⟨z, rfl⟩
      dsimp only
      have := hL z
      simp only [ArtinGaloisProofs.e_e22.invLFactor_eq_prod, hc] at this
      rw [this]
      exact Finset.prod_congr rfl fun i _ => by rw [hpow i z]) ((x.q : ℂ) ^ (-s))
  rw [detOn_neg U Φ (ArtinGaloisProofs.e_e22.q_pow x _), key]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [detOn_neg (V i) (Ψ i) (ArtinGaloisProofs.e_e22.q_pow _ _), hpow i s, ← pow_mul]

theorem ratio_ind (hW : ArtinGalois.EL.WDc) {x : LocalCorrespondence.LF} {k : ℕ} {y : Fin k → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (y i)) {m n : ℕ}
    (V : ∀ i, WD (y i) m) (U : WD x n) (hU : WD.IsInd e V U) (f : Fin k → ℕ) (hf : ∀ i, 1 ≤ f i)
    (hq : ∀ i, (y i).q = x.q ^ f i) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {Ψ : ∀ i, (y i).W}
    (hΨ : ∀ i, LocalCorrespondence.LF.deg (Ψ i) = -1) (s : ℂ) :
    LocalCorrespondence.detOn (-(x.q : ℂ) ^ (-s) • U.ρ Φ) U.inv / LocalCorrespondence.detOn (-(x.q : ℂ) ^ (-s) • U.ρ Φ) U.inertiaInvariantsKerMonodromy =
      ∏ i, (LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (V i).ρ (Ψ i)) (V i).inv /
        LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (V i).ρ (Ψ i)) (V i).inertiaInvariantsKerMonodromy) := by
  have h1 := detOn_monodromyInvariants_ind hW e V U hU f hf hq hΦ hΨ s
  have h2 := detOn_monodromyInvariants_ind hW e (fun i => forgetN (V i)) (forgetN U) (forgetN_ind hU) f hf hq hΦ hΨ s
  simp only [monodromyInvariants_forgetMonodromy] at h2
  rw [Finset.prod_div_distrib, ← h1]
  congr 1

def trivialWeilDeligneOfRank (x : LocalCorrespondence.LF) (m : ℕ) : WD x m where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by simp

theorem eps_loc {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hW : ArtinGalois.EL.WDc) {x : LocalCorrespondence.LF} {k : ℕ}
    {y : Fin k → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (y i)) (D : LocalCorrespondence.Ms x) (D' : ∀ i, LocalCorrespondence.Ms (y i))
    (hD : ∀ i b, (D' i).ψ b = D.ψ ((e i).tr b)) {m n n1 : ℕ} (V : ∀ i, WD (y i) m) (U : WD x n)
    (hU : WD.IsInd e V U) (U1 : WD x n1) (hU1 : WD.IsInd e (fun i => trivialWeilDeligneOfRank (y i) m) U1) (f : Fin k → ℕ)
    (hf : ∀ i, 1 ≤ f i) (hq : ∀ i, (y i).q = x.q ^ f i) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {Ψ : ∀ i, (y i).W}
    (hΨ : ∀ i, LocalCorrespondence.LF.deg (Ψ i) = -1) (s : ℂ) :
    U.eps ε Φ D.ψ s * ∏ i, (trivialWeilDeligneOfRank (y i) m).eps ε (Ψ i) (D' i).ψ s =
      (∏ i, (V i).eps ε (Ψ i) (D' i).ψ s) * U1.eps ε Φ D.ψ s := by
  have hε := hL.2.1
  have r1 := ratio_ind hW e V U hU f hf hq hΦ hΨ s
  have r2 := ratio_ind hW e (fun i => trivialWeilDeligneOfRank (y i) m) U1 hU1 f hf hq hΦ hΨ s
  choose W hWi using fun i => ArtinGaloisProofs.InducedConductorBound.ind_ex (e i) (V i)
  choose W1 hW1i using fun i => ArtinGaloisProofs.InducedConductorBound.ind_ex (e i) (trivialWeilDeligneOfRank (y i) m)
  have t1 := ArtinGaloisProofs.InducedConductorBound.ind_tr e V U hU W hWi
  have t2 := ArtinGaloisProofs.InducedConductorBound.ind_tr e _ U1 hU1 W1 hW1i
  have s1 := ArtinGaloisProofs.InducedConductorBound.eps_sum hε D k _ (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (W i) s) n (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ U s)
    (by simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, t1, Finset.sum_mul])
  have s2 := ArtinGaloisProofs.InducedConductorBound.eps_sum hε D k _ (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (W1 i) s) n1 (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ U1 s)
    (by simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, t2, Finset.sum_mul])
  have hi : ∀ i, ε x D.ψ (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (W i) s).tr * ε (y i) (D' i).ψ (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (trivialWeilDeligneOfRank (y i) m) s).tr =
      ε x D.ψ (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (W1 i) s).tr * ε (y i) (D' i).ψ (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (V i) s).tr := fun i =>
    hε.ind x (y i) (e i) D (D' i) m _ _ _ _ _ (hD i) (ArtinGaloisProofs.InducedConductorBound.ind_tw (e i) _ _ s (hWi i))
      (ArtinGaloisProofs.InducedConductorBound.ind_tw (e i) _ _ s (hW1i i))
  simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw] at s1 s2 hi
  simp only [WD.eps]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, s1, s2, r1, r2]
  have hp : (∏ i, ε x D.ψ ((W i).tr * LocalCorrespondence.LF.nrm s)) *
      ∏ i, ε (y i) (D' i).ψ ((trivialWeilDeligneOfRank (y i) m).tr * LocalCorrespondence.LF.nrm s) =
      (∏ i, ε x D.ψ ((W1 i).tr * LocalCorrespondence.LF.nrm s)) * ∏ i, ε (y i) (D' i).ψ ((V i).tr * LocalCorrespondence.LF.nrm s) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hi i
  set RV := ∏ i, LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (V i).ρ (Ψ i)) (V i).inv /
    LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (V i).ρ (Ψ i)) (V i).inertiaInvariantsKerMonodromy
  set RT := ∏ i, LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (trivialWeilDeligneOfRank (y i) m).ρ (Ψ i)) (trivialWeilDeligneOfRank (y i) m).inv /
    LocalCorrespondence.detOn (-((y i).q : ℂ) ^ (-s) • (trivialWeilDeligneOfRank (y i) m).ρ (Ψ i)) (trivialWeilDeligneOfRank (y i) m).inertiaInvariantsKerMonodromy
  linear_combination RV * RT * hp

end ArtinGaloisProofs.InductionFunctionalEquation
