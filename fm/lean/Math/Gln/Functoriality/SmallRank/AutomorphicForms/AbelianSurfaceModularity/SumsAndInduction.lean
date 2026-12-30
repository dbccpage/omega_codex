import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialObjects
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace ModularSumsAndInduction
theorem root_ps {f : ℕ} (hf : 0 < f) (c : ℂ) (j : ℕ) :
    ((nthRoots f c).map (· ^ j)).sum = if f ∣ j then (f : ℂ) * c ^ (j / f) else 0 := by
  by_cases hc : c = 0
  · subst hc
    have e : nthRoots f (0 : ℂ) = Multiset.replicate f 0 := by
      have h0 : (0 : ℂ) ^ f = 0 := zero_pow hf.ne'
      rw [(Complex.isPrimitiveRoot_exp f hf.ne').nthRoots_eq h0]
      simp [Multiset.map_const']
    rw [e, Multiset.map_replicate, Multiset.sum_replicate]
    by_cases hj : j = 0
    · subst hj; simp
    · split_ifs with hd
      · have : j / f ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd) hf).ne'
        simp [hj, this]
      · simp [hj]
  · exact SolubleTowers.CocycleEigenvalues.root_pow_sum hf hc j
theorem ps_bind {f : ℕ} (hf : 0 < f) (s : ℂ) (b : Multiset ℂ) (j : ℕ) :
    ((b.bind (nthRoots f)).map (fun z => (s * z) ^ j)).sum =
      (f : ℂ) * if f ∣ j then ((b.map (s ^ f * ·)).map (· ^ (j / f))).sum else 0 := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  have e : ∀ c : ℂ, ((nthRoots f c).map (fun z => (s * z) ^ j)).sum = s ^ j * if f ∣ j then (f : ℂ) * c ^ (j / f) else 0 := fun c => by
    rw [← root_ps hf, ← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => mul_pow _ _ _)
  simp only [e]
  by_cases hd : f ∣ j
  · obtain ⟨m, rfl⟩ := hd
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left m hf, Multiset.map_map, Function.comp_def]
    rw [← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun c _ => by rw [mul_pow, pow_mul]; ring)
  · simp [hd]
theorem ps_sum {α : Type} (g : ℂ → ℂ) (t : Finset α) (A : α → Multiset ℂ) :
    ((∑ w ∈ t, A w).map g).sum = ∑ w ∈ t, ((A w).map g).sum := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]
theorem bind_sum {α : Type} (t : Finset α) (A : α → Multiset ℂ) (F : ℂ → Multiset ℂ) :
    (∑ w ∈ t, A w).bind F = ∑ w ∈ t, (A w).bind F := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih, Multiset.add_bind]
theorem sq_pow (q f w : ℕ) : (((√(q : ℝ) : ℝ) : ℂ) ^ w) ^ f = ((√((q ^ f : ℕ) : ℝ) : ℝ) : ℂ) ^ w := by
  have : √((q ^ f : ℕ) : ℝ) = √(q : ℝ) ^ f := by
    induction f with
    | zero => simp
    | succ f ih => rw [pow_succ, pow_succ, ← ih, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [this, Complex.ofReal_pow, ← pow_mul, ← pow_mul, mul_comm]
variable {l n n' : ℕ} [Fact l.Prime]
theorem mod_ind (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (k' : Fld)
    [NumberField k'] (hk : TR k) (le : k ≤ k') (hc : TR k' ∨ IsCMSubfield₂ k') (hr : IsContinuousFinitelyRamified k r) (hr' : IsContinuousFinitelyRamified k' r') (hi : IsInd k k' r' r)
    (hm : Mod w ι k' r') : Mod w ι k r := by
  obtain ⟨d, σ, hσ, hu, ht⟩ := hi
  obtain ⟨S', u', rk', B', H'⟩ := hm
  letI alg : Algebra k k' := (AutomorphicRepresentationsGL.incl le).toAlgebra
  haveI : IsTotallyReal k := hk.2
  have hC : RamanujanSelberg.C1 k k' := (((RamanujanSelberg.main k).2.2.2.2 k').2 (hc.imp (·.2) isCMField_of_isCMSubfield)).1
  choose T hrank hunit hsat hinf using fun j => hC (S'.f j)
  have hdim : n = d * n' := by
    have e1 := ht 1 (one_mem _)
    simp only [mul_one, inv_mul_cancel, one_mem, if_true, hr.hom.one, hr'.hom.one, Units.val_one, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
    exact_mod_cast e1
  have hd : Module.finrank k k' = d := (BaseChangeAndInduction.Q.finrank_eq le).trans (card_idx hσ hu)
  obtain ⟨B₁, hB₁⟩ := hr'.fin
  obtain ⟨B₂, hB₂⟩ := SolubleTowers.FrobeniusMatching.unram k' inferInstance
  refine ⟨cat T, cat_unitary _ hunit, ?_, B' ∪ B₁ ∪ B₂, fun P hP ho φ hφ => ?_⟩
  · rw [cat_rank, Finset.sum_congr rfl fun j _ => hrank j, ← Finset.sum_mul, hd]
    show S'.rank * d = n
    rw [rk', hdim, mul_comm]
  haveI := hP
  obtain ⟨v, hvd⟩ : ∃ v, v = TotallyRealModularity.pl k P hP := ⟨_, rfl⟩
  rw [← hvd]
  have hv : P.under (𝓞 k) = v.asIdeal := hvd ▸ under_eq_place_asIdeal k P hP
  have hO : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → Off (B' ∪ B₁ ∪ B₂) Q := fun Q hQ e p hp hpp hq => by
    haveI := hQ
    exact ho p hp hpp ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat (trans_primes k P Q (hv.trans e.symm)) p).2 hq)
  have hUn : AutomorphicTensorProduct.UnrIn le v := (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).2 fun q hq => by
    obtain ⟨Q, hQ, e1, e2⟩ := BaseChangeAndInduction.Q.exists_max le hq
    haveI := hQ
    haveI : IsScalarTower k k' Qb := .of_algebraMap_eq fun _ => rfl
    rw [← e1]
    refine (CharactersWithLocalConditions.dict k k' Q).1.2 ?_
    rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact inf_le_left.trans (hB₂ Q hQ (off_r (hO Q hQ e2)))
  have hram : ∀ x : AutomorphicTensorProduct.Pl k', x.under (𝓞 k) = v → x.asIdeal.ramificationIdx (𝓞 k) = 1 := fun x e =>
    (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).1 hUn x.asIdeal ⟨x.isPrime, ⟨by rw [← e]; rfl⟩⟩
  have hund : ∀ x : AutomorphicTensorProduct.Pl k', AutomorphicTensorProduct.und le x = x.under (𝓞 k) := fun x => (AutomorphicTensorProduct.placeBelow_eq_iff₃ le x _).2 rfl
  have exF : ∀ x : AutomorphicTensorProduct.Pl k', ∃ (Q : Ideal Zb) (ψ : G), Q.IsMaximal ∧ Q.under (𝓞 k') = x.asIdeal ∧ IsFrob k' Q ψ := fun x => by
    obtain ⟨ψ, hψ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k') _ (WeilDeligneTheory.ptV k' x).max
    exact ⟨_, ψ, (WeilDeligneTheory.ptV k' x).max, (WeilDeligneTheory.ptV k' x).ov, hψ⟩
  choose Pw φw hPm hPo hPf using exF
  have exB : ∀ x : AutomorphicTensorProduct.Pl k', ∃ b : Fin S'.r → Multiset ℂ, x ∈ BaseChangeAndInduction.ov le v → (∀ i, RamanujanSelberg.Sat x (S'.f i).φ (b i)) ∧
      (∑ i, b i).map (fun z : ℂ => ((√(normOfPlaceUnder k' (Pw x)) : ℝ) : ℂ) ^ w * z) =
        ((r' (φw x)).val.charpoly.map ι.toRingHom).roots := fun x => by
    by_cases hx : x ∈ BaseChangeAndInduction.ov le v
    · have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
      obtain ⟨a, ⟨b, hb, hab⟩, e⟩ := H' (Pw x) (hPm x) (off_l (off_l (hO _ (hPm x) (under_of le (hPo x) ux)))) (φw x) (hPf x)
      have ep : TotallyRealModularity.pl k' (Pw x) (hPm x) = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans (hPo x))
      rw [ep] at hb hab
      refine ⟨b, fun _ => ⟨hb, ?_⟩⟩
      have : a = ∑ i, b i := by
        rw [hab]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [u' i]
        simp
      rw [← this]
      exact e
    · exact ⟨0, fun h => absurd h hx⟩
  choose bb hbb using exB
  have hs : {x : AutomorphicTensorProduct.Pl k' | x.under (𝓞 k) = v} = ((BaseChangeAndInduction.ov le v : Finset _) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, AutomorphicTensorProduct.mem_placesOver₅, hund]
  have hSat : ∀ i, (T i).HasIsobaricSatakeParameters v (∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x))) := fun i => by
    have := hsat i v (fun x => bb x i) fun x e => ⟨hram x e, (hbb x (AutomorphicTensorProduct.mem_placesOver₅.2 ((hund x).trans e))).1 i⟩
    rw [hs, finsum_mem_coe_finset] at this
    have e : ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x)) =
        ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (x.asIdeal.inertiaDeg (𝓞 k))) :=
      Finset.sum_congr rfl fun x _ => by rw [BaseChangeAndInduction.Q.fd_eq le x]
    rw [e]
    exact this
  refine ⟨_, cat_sat T v _ hSat, ?_⟩
  refine SolubleTowers.CocycleEigenvalues.multiset_eq _ _ fun j => ?_
  have e1 := tr_formula le ι hr'.hom hσ hu ht hφ hv hUn (fun Q hQ e => hB₁ Q hQ (off_r (off_l (hO Q hQ e)))) Pw φw
    (fun x _ => ⟨hPm x, hPo x, hPf x⟩) j
  have e2 : (∑ i, ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x))) =
      ∑ x ∈ BaseChangeAndInduction.ov le v, (∑ i, bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (bind_sum _ _ _).symm
  rw [tr_pow_roots, ← Units.val_pow_eq_pow_val, ← hr.hom.pow hφ.1, e1, Multiset.map_map, e2, ps_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
  have eq : normOfPlaceUnder k' (Pw x) = normOfPlaceUnder k P ^ AutomorphicTensorProduct.fd le x := by
    rw [q_up le (hPo x) ux, qP_eq_absNorm v (under_of le (hPo x) ux), ← qP_eq_absNorm v hv]
  have h2 := ps_bind (BaseChangeAndInduction.fd_pos le x) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (∑ i, bb x i) j
  rw [sq_pow, ← eq, (hbb x hx).2] at h2
  exact h2
end ModularSumsAndInduction
theorem modularSumInduction_holds : T.ModularSumInduction := fun l n n' _ ι w k _ r r' =>
  ⟨ModularSumsAndInduction.mod_zero r, fun n'' r'' h' h'' hc => ModularSumsAndInduction.mod_sum r r' r'' h' h'' hc,
    fun k' _ hk le hc hr hr' hi hm => ModularSumsAndInduction.mod_ind ι w k r r' k' hk le hc hr hr' hi hm⟩
end AbelianSurfaceModularity
