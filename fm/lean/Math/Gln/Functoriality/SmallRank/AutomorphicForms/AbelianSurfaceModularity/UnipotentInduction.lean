import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.SumsAndInduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AbelianSurfaceModularity
namespace InducedUnipotentInertiaLemmas
variable {l n n' : ℕ} [Fact l.Prime]
abbrev rho (ι : Ql l ≃+* ℂ) {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) : Multiset ℂ := (A.charpoly.map ι.toRingHom).roots
theorem rho_card (ι : Ql l ≃+* ℂ) {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) : (rho ι A).card = m := by
  have := (IsAlgClosed.splits (A.charpoly.map ι.toRingHom)).natDegree_eq_card_roots
  rw [← this, (Matrix.charpoly_monic A).natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem rho_uni (ι : Ql l ≃+* ℂ) {m : ℕ} {A : Matrix (Fin m) (Fin m) (Ql l)} (h : A.charpoly = (X - 1) ^ m) :
    rho ι A = Multiset.replicate m 1 := by
  have e : ((X - 1 : (Ql l)[X]) ^ m).map ι.toRingHom = (X - C (1 : ℂ)) ^ m := by simp
  rw [rho, h, e, roots_pow, roots_X_sub_C]
  simp [Multiset.nsmul_singleton]
theorem charpoly_eq_X_sub_one_pow_of_roots_eq_one (ι : Ql l ≃+* ℂ) {m : ℕ} {A : Matrix (Fin m) (Fin m) (Ql l)} (h : ∀ z ∈ rho ι A, z = 1) :
    A.charpoly = (X - 1) ^ m := by
  have hr : rho ι A = Multiset.replicate m 1 := Multiset.eq_replicate.2 ⟨rho_card ι A, h⟩
  have e := (IsAlgClosed.splits (A.charpoly.map ι.toRingHom)).eq_prod_roots_of_monic ((Matrix.charpoly_monic A).map _)
  apply Polynomial.map_injective ι.toRingHom ι.injective
  rw [e]
  change ((rho ι A).map fun a => X - C a).prod = _
  rw [hr]
  simp
theorem tr_uni (ι : Ql l ≃+* ℂ) {m : ℕ} {A : Matrix (Fin m) (Fin m) (Ql l)} (h : A.charpoly = (X - 1) ^ m) :
    A.trace = m := by
  have := ModularSumsAndInduction.tr_pow_roots ι A 1
  rw [show (A.charpoly.map ι.toRingHom).roots = rho ι A from rfl, rho_uni ι h] at this
  apply ι.injective
  simpa using this.symm
theorem sum_re_le_card_of_norm_eq_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : s.sum.re ≤ s.card ∧ (s.sum.re = s.card → ∀ z ∈ s, z = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨i1, i2⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have ha := h a (Multiset.mem_cons_self a s)
    have h1 : a.re ≤ 1 := ha ▸ Complex.re_le_norm a
    simp only [Multiset.sum_cons, Multiset.card_cons, Complex.add_re, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, fun e z hz => ?_⟩
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · have hre : z.re = 1 := by linarith
      have := Complex.sq_norm z
      rw [ha, Complex.normSq_apply, hre] at this
      exact Complex.ext hre (by simpa using (by nlinarith : z.im = 0))
    · exact i2 (by linarith) z hz
theorem charpoly_rep_conj {H : Subgroup G} {r : Rep n (Ql l)} (hR : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (r (a * b * a⁻¹)).val.charpoly = (r b).val.charpoly := by
  rw [hR _ (mul_mem ha hb) _ (inv_mem ha), hR _ ha _ hb, hR.inv ha, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj]
theorem ex_pow {k k' : Fld} {d : ℕ} {σ : Fin d → G} (hσ : ∀ i, σ i ∈ Gal k) (hu : ∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k')
    {x : G} (hx : x ∈ Gal k) : ∃ M : ℕ, 0 < M ∧ ∀ i, (σ i)⁻¹ * x ^ M * σ i ∈ Gal k' := by
  have one : ∀ i, ∃ m : ℕ, 0 < m ∧ (σ i)⁻¹ * x ^ m * σ i ∈ Gal k' := fun i => by
    have ex : ∀ a : ℕ, ∃ i', (σ i')⁻¹ * (x ^ a * σ i) ∈ Gal k' := fun a =>
      (hu _ (mul_mem (pow_mem hx a) (hσ i))).exists
    choose idx hidx using ex
    have st : ∀ a c : ℕ, 0 < c → idx a = idx (a + c) → ∃ m : ℕ, 0 < m ∧ (σ i)⁻¹ * x ^ m * σ i ∈ Gal k' := fun a c hc e => by
      refine ⟨c, hc, ?_⟩
      have m := mul_mem (inv_mem (hidx a)) (hidx (a + c))
      rw [e] at m
      have e2 : ((σ (idx (a + c)))⁻¹ * (x ^ a * σ i))⁻¹ * ((σ (idx (a + c)))⁻¹ * (x ^ (a + c) * σ i)) = (σ i)⁻¹ * x ^ c * σ i := by
        rw [pow_add]; group
      rwa [e2] at m
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite idx
    rcases lt_or_gt_of_ne hab with c | c
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt c
      exact st a (t + 1) (by omega) (by simpa [add_assoc] using e)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt c
      exact st b (t + 1) (by omega) (by simpa [add_assoc] using e.symm)
  choose m hm0 hm using one
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ => hm0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have : (σ i)⁻¹ * x ^ (m i * c) * σ i = ((σ i)⁻¹ * x ^ m i * σ i) ^ c := by
    rw [pow_mul]
    simpa using (conj_pow (a := (σ i)⁻¹) (b := x ^ m i) (i := c)).symm
  rw [hc, this]
  exact pow_mem (hm i) c

theorem core (ι : Ql l ≃+* ℂ) {k k' : Fld} (hn : 0 < n') {r : Rep n (Ql l)} {r' : Rep n' (Ql l)} (hr : IsHom (Gal k) r)
    (hr' : IsHom (Gal k') r') {d : ℕ} {σ : Fin d → G} (hσ : ∀ i, σ i ∈ Gal k) (hu : ∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k')
    (ht : ∀ g ∈ Gal k, (r g).val.trace = ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal k' then (r' ((σ i)⁻¹ * g * σ i)).val.trace else 0)
    {x : G} (hx : x ∈ Gal k) (hU : ∀ j : ℕ, (r (x ^ j)).val.charpoly = (X - 1) ^ n) (i : Fin d) :
    (σ i)⁻¹ * x * σ i ∈ Gal k' ∧ (r' ((σ i)⁻¹ * x * σ i)).val.charpoly = (X - 1) ^ n' := by
  have hdim : n = d * n' := by
    have e1 := ht 1 (one_mem _)
    simp only [mul_one, inv_mul_cancel, one_mem, if_true, hr.one, hr'.one, Units.val_one, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
    exact_mod_cast e1
  obtain ⟨M, hM, hMi⟩ := ex_pow hσ hu hx
  let y : Fin d → G := fun i => (σ i)⁻¹ * x * σ i
  have ey : ∀ i (a : ℕ), (σ i)⁻¹ * x ^ a * σ i = y i ^ a := fun i a => by
    simpa [y] using (conj_pow (a := (σ i)⁻¹) (b := x) (i := a)).symm
  have hyM : ∀ i, y i ^ M ∈ Gal k' := fun i => ey i M ▸ hMi i
  let A : Fin d → Matrix (Fin n') (Fin n') (Ql l) := fun i => (r' (y i ^ M)).val
  have hA : ∀ z i, z ∈ rho ι (A i) → z = 1 := by
    have hE : ∑ i, rho ι (A i) = Multiset.replicate n 1 := by
      refine SolubleTowers.CocycleEigenvalues.multiset_eq _ _ fun j => ?_
      have e := ht (x ^ (M * j)) (pow_mem hx _)
      rw [tr_uni ι (hU _)] at e
      rw [ModularSumsAndInduction.ps_sum]
      simp only [Multiset.map_replicate, one_pow, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
      have e2 := congrArg ι e
      rw [map_natCast, map_sum] at e2
      rw [e2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have m : (σ i)⁻¹ * x ^ (M * j) * σ i = (y i ^ M) ^ j := by rw [ey, pow_mul]
      rw [m, if_pos (pow_mem (hyM i) j), hr'.pow (hyM i), Units.val_pow_eq_pow_val, ← ModularSumsAndInduction.tr_pow_roots]
    intro z i hz
    have : z ∈ ∑ i, rho ι (A i) := Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩
    rw [hE] at this
    exact Multiset.eq_of_mem_replicate this
  have hnorm : ∀ i, y i ∈ Gal k' → ∀ z ∈ rho ι (r' (y i)).val, ‖z‖ = 1 := fun i hy z hz => by
    have e : (rho ι (r' (y i)).val).map (· ^ M) = rho ι (A i) := by
      refine SolubleTowers.CocycleEigenvalues.multiset_eq _ _ fun j => ?_
      rw [Multiset.map_map]
      simp only [Function.comp_def, ← pow_mul]
      have eA : A i = (r' (y i)).val ^ M := by simp only [A]; rw [hr'.pow hy, Units.val_pow_eq_pow_val]
      rw [ModularSumsAndInduction.tr_pow_roots, ModularSumsAndInduction.tr_pow_roots, eA, pow_mul]
    exact Complex.norm_eq_one_of_pow_eq_one (hA _ i (e ▸ Multiset.mem_map_of_mem _ hz)) hM.ne'
  have hb := fun i (hy : y i ∈ Gal k') => sum_re_le_card_of_norm_eq_one _ (hnorm i hy)
  have tr1 : ∀ i (hy : y i ∈ Gal k'), ι (r' (y i)).val.trace = (rho ι (r' (y i)).val).sum := fun i hy => by
    simpa [rho] using (ModularSumsAndInduction.tr_pow_roots ι (r' (y i)).val 1).symm
  let t : Fin d → ℝ := fun i => (ι (if y i ∈ Gal k' then (r' (y i)).val.trace else 0)).re
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)), t i ≤ (n' : ℝ) := fun i _ => by
    by_cases hy : y i ∈ Gal k'
    · have := (hb i hy).1
      simp only [t, if_pos hy, tr1 i hy]
      rwa [rho_card] at this
    · simp [t, if_neg hy]
  have hs : ∑ i, t i = ∑ i : Fin d, (n' : ℝ) := by
    have e := congrArg (fun a => (ι a).re) (ht x hx)
    simp only [map_sum, Complex.re_sum] at e
    have e0 := tr_uni ι (A := (r x).val) (by simpa using hU 1)
    rw [e0] at e
    simp only [map_natCast, Complex.natCast_re] at e
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← hdim, e]
  have he := (Finset.sum_eq_sum_iff_of_le hle).1 hs i (Finset.mem_univ i)
  have hy : y i ∈ Gal k' := by
    by_contra hy
    have : t i = 0 := by simp [t, if_neg hy]
    rw [this] at he
    have : (n' : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact this he.symm
  refine ⟨hy, charpoly_eq_X_sub_one_pow_of_roots_eq_one ι ((hb i hy).2 ?_)⟩
  rw [rho_card, ← tr1 i hy, ← he]
  simp [t, if_pos hy]
end InducedUnipotentInertiaLemmas
theorem inducedUnipotentInertia_holds : T.InducedUnipotentInertia := by
  intro l n n' _ k k' r r' P hn le _ hr hr' ⟨d, σ, hσ, hu, ht⟩ hP hU g hg
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have key : ∀ x ∈ Ine (g • P) ⊓ Gal k, ∀ i, (σ i)⁻¹ * x * σ i ∈ Gal k' ∧
      (r' ((σ i)⁻¹ * x * σ i)).val.charpoly = (X - 1) ^ n' := fun x hx i => by
    refine InducedUnipotentInertiaLemmas.core ι hn hr hr' hσ hu ht hx.2 (fun j => ?_) i
    have m : x ^ j ∈ Ine (g • P) ⊓ Gal k := pow_mem hx j
    have m2 := (Subgroup.mem_inf.1 m).2
    have e := InducedUnipotentInertiaLemmas.charpoly_rep_conj hr hg (b := g⁻¹ * x ^ j * g) (mul_mem (mul_mem (inv_mem hg) m2) hg)
    have e2 : g * (g⁻¹ * x ^ j * g) * g⁻¹ = x ^ j := by group
    rw [e2] at e
    rw [e]
    exact hU _ (Subgroup.mem_inf.2 ⟨DworkFamily.R.Z.conj_mem_inertia_of_mem_smul (Subgroup.mem_inf.1 m).1, mul_mem (mul_mem (inv_mem hg) m2) hg⟩)
  obtain ⟨i₀, h₀, -⟩ := hu 1 (one_mem _)
  have s₀ : σ i₀ ∈ Gal k' := by simpa using inv_mem h₀
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have e : x = σ i₀ * ((σ i₀)⁻¹ * x * σ i₀) * (σ i₀)⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem s₀ (key x hx i₀).1) (inv_mem s₀)
  · have h2 := (Subgroup.mem_inf.1 hx).2
    have hk : x ∈ Gal k := Gal_anti le h2
    have e := InducedUnipotentInertiaLemmas.charpoly_rep_conj hr' (inv_mem s₀) h2
    rw [inv_inv] at e
    rw [← e]
    exact (key x (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, hk⟩) i₀).2
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace InducedUnipotentInertiaLemmas
open ModularSumsAndInduction
section
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {l n n' : ℕ} [Fact l.Prime]
theorem tr_form (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} {r' : Rep n' (Ql l)} (hr : IsHom (Gal k') r') {d : ℕ} {σ : Fin d → G}
    (hσ : ∀ i, σ i ∈ Gal k) (hu : ∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k')
    (ht : ∀ g ∈ Gal k, (r g).val.trace = ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal k' then (r' ((σ i)⁻¹ * g * σ i)).val.trace else 0)
    {P : Ideal Zb} [P.IsMaximal] {φ : G} (hφ : IsFrob k P φ) {v : AutomorphicTensorProduct.Pl k} (hv : P.under (𝓞 k) = v.asIdeal)
    (hur : AutomorphicTensorProduct.UnrIn h v)
    (Pw : AutomorphicTensorProduct.Pl k' → Ideal Zb) (φw : AutomorphicTensorProduct.Pl k' → G)
    (hw : ∀ w ∈ BaseChangeAndInduction.ov h v, (Pw w).IsMaximal ∧ (Pw w).under (𝓞 k') = w.asIdeal ∧ IsFrob k' (Pw w) (φw w))
    (U : ∀ (Q : Ideal Zb) (ψ : G), Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → ∀ w ∈ BaseChangeAndInduction.ov h v, Q.under (𝓞 k') = w.asIdeal → IsFrob k' Q ψ →
      ((r' ψ).val.charpoly.map ι.toRingHom).roots = ((r' (φw w)).val.charpoly.map ι.toRingHom).roots) (j : ℕ) :
    ι (r (φ ^ j)).val.trace = ∑ w ∈ BaseChangeAndInduction.ov h v, (AutomorphicTensorProduct.fd h w : ℂ) * if AutomorphicTensorProduct.fd h w ∣ j then
      ((((r' (φw w)).val.charpoly.map ι.toRingHom).roots).map (· ^ (j / AutomorphicTensorProduct.fd h w))).sum else 0 := by
  have hmax : ∀ i, ((σ i)⁻¹ • P).IsMaximal := fun i => Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb _)
  let π : Fin d → AutomorphicTensorProduct.Pl k' := fun i => TotallyRealModularity.pl k' _ (hmax i)
  have hov : ∀ i, ((σ i)⁻¹ • P).under (𝓞 k') = (π i).asIdeal := fun i => under_eq_place_asIdeal k' _ _
  have hvi : ∀ i, ((σ i)⁻¹ • P).under (𝓞 k) = v.asIdeal := fun i => (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (inv_mem (hσ i))).trans hv
  have hund : ∀ i, AutomorphicTensorProduct.und h (π i) = v := fun i => placeUnder_eq_of_under_eq h (hov i) (hvi i)
  have hm : ∀ i, π i ∈ BaseChangeAndInduction.ov h v := fun i => AutomorphicTensorProduct.mem_placesOver₅.2 (hund i)
  let y : Fin d → G := fun i => (σ i)⁻¹ * φ * σ i
  have hy : ∀ i, IsFrob k ((σ i)⁻¹ • P) (y i) := fun i => by
    simpa [y] using EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (inv_mem (hσ i)) hφ
  have ey : ∀ i a, (σ i)⁻¹ * φ ^ a * σ i = y i ^ a := fun i a => by
    simpa [y] using (conj_pow (a := (σ i)⁻¹) (b := φ) (i := a)).symm
  have key : ∀ i a, y i ^ a ∈ Gal k' → AutomorphicTensorProduct.fd h (π i) ∣ a := fun i a ha => by
    haveI := hmax i
    exact dvd_of_mem h (hy i) (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn h hur (hvi i)) (q_up h (hov i) (hund i)) (BaseChangeAndInduction.fd_pos h _) (q_gt v (hvi i)) ha
  have hl : ∀ w ∈ BaseChangeAndInduction.ov h v, AutomorphicTensorProduct.fd h w ≤ (Finset.univ.filter (π · = w)).card := by
    intro w hw'
    obtain ⟨m1, m2, m3⟩ := hw w hw'
    haveI := m1
    obtain ⟨i, hi⟩ := ex_idx hu (P := P) (R := Pw w) (hv.trans (under_of h m2 (AutomorphicTensorProduct.mem_placesOver₅.1 hw')).symm)
    have hpi : π i = w := IsDedekindDomain.HeightOneSpectrum.ext ((hov i).symm.trans (hi.trans m2))
    have ex : ∀ a : ℕ, ∃ i', (σ i')⁻¹ * (φ ^ a * σ i) ∈ Gal k' := fun a =>
      (hu _ (mul_mem (pow_mem hφ.1 a) (hσ i))).exists
    choose idx hidx using ex
    have hfix : ∀ a : ℕ, φ ^ a • P = P := fun a => pow_mem (WeilDeligneTheory.frob_loc hφ).1 a
    have same : ∀ a, π (idx a) = w := fun a => by
      have := EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (F := k') (P := (σ i)⁻¹ • P) (hidx a)
      rw [mul_smul, mul_smul, smul_inv_smul, hfix] at this
      exact IsDedekindDomain.HeightOneSpectrum.ext ((hov _).symm.trans (this.trans ((hov i).trans (by rw [hpi]))))
    have inj : ∀ a b, a ≤ b → b < AutomorphicTensorProduct.fd h w → idx a = idx b → a = b := by
      intro a b hab hb e
      have m := mul_mem (inv_mem (hidx a)) (hidx b)
      rw [e] at m
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      have e2 : ((σ (idx (a + c)))⁻¹ * (φ ^ a * σ i))⁻¹ * ((σ (idx (a + c)))⁻¹ * (φ ^ (a + c) * σ i)) = y i ^ c := by
        rw [← ey, pow_add]; group
      rw [e2] at m
      have := key i _ m
      rw [hpi] at this
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    calc AutomorphicTensorProduct.fd h w = (Finset.range (AutomorphicTensorProduct.fd h w)).card := by simp
      _ ≤ _ := Finset.card_le_card_of_injOn idx (fun a _ => by simp [same a]) (fun a ha b hb e => by
        have ha' := Finset.mem_range.1 ha
        have hb' := Finset.mem_range.1 hb
        rcases le_total a b with c | c
        · exact inj a b c hb' e
        · exact (inj b a c ha' e.symm).symm)
  have hc := fib_card (BaseChangeAndInduction.ov h v) π (AutomorphicTensorProduct.fd h) hm (by rw [sum_fd h hur, card_idx hσ hu]) hl
  let c : AutomorphicTensorProduct.Pl k' → ℂ := fun w => if AutomorphicTensorProduct.fd h w ∣ j then
    ((((r' (φw w)).val.charpoly.map ι.toRingHom).roots).map (· ^ (j / AutomorphicTensorProduct.fd h w))).sum else 0
  have ht2 : ∀ i, ι (if (σ i)⁻¹ * φ ^ j * σ i ∈ Gal k' then (r' ((σ i)⁻¹ * φ ^ j * σ i)).val.trace else 0) = c (π i) := by
    intro i
    rw [ey]
    haveI := hmax i
    obtain ⟨m1, m2, m3⟩ := hw _ (hm i)
    haveI := m1
    have hF := frob_up h (hy i) (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn h hur (hvi i)) (q_up h (hov i) (hund i))
    by_cases hd : AutomorphicTensorProduct.fd h (π i) ∣ j
    · obtain ⟨m, hmj⟩ := id hd
      have e : y i ^ j = (y i ^ AutomorphicTensorProduct.fd h (π i)) ^ m := by rw [← pow_mul, ← hmj]
      have hmem : y i ^ j ∈ Gal k' := e ▸ pow_mem hF.1 m
      have hdiv : j / AutomorphicTensorProduct.fd h (π i) = m := by rw [hmj]; exact Nat.mul_div_cancel_left m (BaseChangeAndInduction.fd_pos h _)
      simp only [c]
      rw [if_pos hmem, if_pos hd, hdiv, e, hr.pow hF.1, Units.val_pow_eq_pow_val, ← tr_pow_roots,
        U _ _ (hmax i) (hvi i) _ (hm i) (hov i) hF]
    · simp only [c]
      rw [if_neg (fun hmem => hd (key i j hmem)), if_neg hd, map_zero]
  rw [ht (φ ^ j) (pow_mem hφ.1 j), map_sum]
  calc _ = ∑ i, c (π i) := Finset.sum_congr rfl fun i _ => ht2 i
    _ = ∑ w ∈ BaseChangeAndInduction.ov h v, ∑ i ∈ Finset.univ.filter (π · = w), c (π i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => hm i) _).symm
    _ = _ := Finset.sum_congr rfl fun w hw' => by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const, hc w hw', nsmul_eq_mul]
end
theorem cat_inf {F : Type} [Field F] [NumberField F] {m : ℕ} (T : Fin m → RamanujanSelberg.RealIsobaricSum F) (τ : F →+* ℂ) (a : Fin m → Multiset ℂ)
    (h : ∀ i, (T i).HasIsobaricInfinitesimalCharacter τ (a i)) : (cat T).HasIsobaricInfinitesimalCharacter τ (∑ i, a i) := by
  choose b hb ha using h
  refine ⟨fun j => b (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2, fun j => hb _ _, ?_⟩
  have := Equiv.sum_comp (finSigmaFinEquiv (n := fun i => (T i).r)).symm
    (fun p => (b p.1 p.2).map fun z : ℂ => z + ((T p.1).x p.2 : ℂ))
  refine Eq.trans ?_ this.symm
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => ha i
theorem isobaric_satake_unique {F : Type} [Field F] [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) {v : RamanujanSelberg.Pl F} {a b : Multiset ℂ} (ha : S.HasIsobaricSatakeParameters v a)
    (hb : S.HasIsobaricSatakeParameters v b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact Finset.sum_congr rfl fun i _ => by rw [CyclicBaseChange.InertEulerFactor.sat_uniq _ (hx i) (hy i)]
variable {l n n' n'' p : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {w : ℕ} {k : Fld} [NumberField k]
theorem isExactlyModularAt_of_rank_zero (r : Rep n (Ql l)) (h : n = 0) : IsExactlyModularAt p w ι k r := by
  subst h
  refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, fun i => i.elim0, rfl, ⟨fun _ => 0, fun τ => ⟨⟨Fin.elim0, fun i => i.elim0, by simp⟩, by simp, by simp⟩⟩,
    ∅, fun P hP _ φ _ => ⟨0, ⟨Fin.elim0, fun i => i.elim0, rfl⟩, ?_⟩⟩
  simp [Matrix.charpoly, Matrix.det_isEmpty]
theorem uni_fac {m a b : ℕ} {A : Matrix (Fin a) (Fin a) (Ql l)} {B : Matrix (Fin b) (Fin b) (Ql l)}
    (h : (X - 1 : (Ql l)[X]) ^ m = A.charpoly * B.charpoly) : A.charpoly = (X - 1) ^ a := by
  have hp : Prime (X - 1 : (Ql l)[X]) := by simpa using prime_X_sub_C (1 : Ql l)
  have hm : (X - 1 : (Ql l)[X]).Monic := by simpa using monic_X_sub_C (1 : Ql l)
  obtain ⟨i, -, e⟩ := (dvd_prime_pow hp m).1 (Dvd.intro _ h.symm)
  have e2 := eq_of_monic_of_associated (Matrix.charpoly_monic A) (hm.pow i) e
  have d := congrArg natDegree e2
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hm.natDegree_pow, show (X - 1 : (Ql l)[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one] at d
  rw [e2, ← d]
theorem isExactlyModularAt_of_charpoly_eq_mul (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (r'' : Rep n'' (Ql l)) (h' : IsExactlyModularAt p w ι k r') (h'' : IsExactlyModularAt p w ι k r'')
    (hc : ∀ g ∈ Gal k, (r g).val.charpoly = (r' g).val.charpoly * (r'' g).val.charpoly) : IsExactlyModularAt p w ι k r := by
  obtain ⟨S', u', k', ⟨t', i'⟩, B', H'⟩ := h'
  obtain ⟨S'', u'', k'', ⟨t'', i''⟩, B'', H''⟩ := h''
  have hn : n = n' + n'' := by
    have := congrArg natDegree (hc 1 (one_mem _))
    rwa [(Matrix.charpoly_monic _).natDegree_mul (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
  refine ⟨cat ![S', S''], cat_unitary _ ?_, ?_, ⟨fun τ => t' τ + t'' τ, fun τ => ⟨?_, ?_, ?_⟩⟩, B' ∪ B'', fun P hP ho φ hφ => ?_⟩
  · intro i; fin_cases i
    exacts [u', u'']
  · rw [cat_rank, Fin.sum_univ_two]; simp [k', k'', hn]
  · have := cat_inf ![S', S''] τ ![t' τ, t'' τ] (by
      intro i; fin_cases i
      exacts [(i' τ).1, (i'' τ).1])
    rwa [Fin.sum_univ_two] at this
  · beta_reduce
    rw [(i' τ).2.1, (i'' τ).2.1, Multiset.map_add]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [(i' τ).2.2 z hz, (i'' τ).2.2 z hz]
  · have ho' : (Off B' P ∨ (LiesOverPrimeNe l p P ∧ Uni k P r')) ∧ (Off B'' P ∨ (LiesOverPrimeNe l p P ∧ Uni k P r'')) := by
      rcases ho with ho | ⟨ov, un⟩
      · exact ⟨.inl (off_l ho), .inl (off_r ho)⟩
      · have e := fun g (hg : g ∈ Ine P ⊓ Gal k) => (hc g (Subgroup.mem_inf.1 hg).2).symm.trans (un g hg)
        exact ⟨.inr ⟨ov, fun g hg => uni_fac (e g hg).symm⟩, .inr ⟨ov, fun g hg => uni_fac (m := n) (by rw [mul_comm]; exact (e g hg).symm)⟩⟩
    obtain ⟨a', s', e'⟩ := H' P hP ho'.1 φ hφ
    obtain ⟨a'', s'', e''⟩ := H'' P hP ho'.2 φ hφ
    refine ⟨∑ i, ![a', a''] i, cat_sat _ _ _ ?_, ?_⟩
    · intro i; fin_cases i
      exacts [s', s'']
    · rw [Fin.sum_univ_two, hc φ hφ.1, Polynomial.map_mul, roots_mul
        (mul_ne_zero ((Matrix.charpoly_monic _).map _).ne_zero ((Matrix.charpoly_monic _).map _).ne_zero), ← e', ← e'']
      simp
end InducedUnipotentInertiaLemmas
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace InducedUnipotentInertiaLemmas
open ModularSumsAndInduction
variable {l n n' : ℕ} [Fact l.Prime]
theorem conj_over {F K : Type} [Field F] [Field K] [Algebra F K] (a : K →+* ℂ) (b : F →+* ℂ) (e : a.comp (algebraMap F K) = b) :
    (ComplexEmbedding.conjugate a).comp (algebraMap F K) = ComplexEmbedding.conjugate b := by
  subst e; rfl
theorem isExactlyModularAt_induced (p : ℕ) (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (k' : Fld)
    [NumberField k'] (hk : TR k) (le : k ≤ k') (hc : TR k' ∨ IsCMSubfield₂ k') (hr : IsContinuousFinitelyRamified k r) (hr' : IsContinuousFinitelyRamified k' r') (hi : IsInd k k' r' r)
    (hm : IsExactlyModularAt p w ι k' r') : IsExactlyModularAt p w ι k r := by
  have hi' := hi
  obtain ⟨d, σ, hσ, hu, ht⟩ := hi
  obtain ⟨S', u', rk', ⟨t', it⟩, B', H'⟩ := hm
  letI alg : Algebra k k' := (AutomorphicRepresentationsGL.incl le).toAlgebra
  haveI : IsTotallyReal k := hk.2
  have hC : RamanujanSelberg.C1 k k' := (((RamanujanSelberg.main k).2.2.2.2 k').2 (hc.imp (·.2) isCMField_of_isCMSubfield)).1
  choose T hrank hunit hsat hinf using fun j => hC (S'.f j)
  have hdim : n = d * n' := by
    have e1 := ht 1 (one_mem _)
    simp only [mul_one, inv_mul_cancel, one_mem, if_true, hr.hom.one, hr'.hom.one, Units.val_one, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
    exact_mod_cast e1
  rcases Nat.eq_zero_or_pos n' with h0 | hpos
  · exact isExactlyModularAt_of_rank_zero r (by rw [hdim, h0, mul_zero])
  have hd : Module.finrank k k' = d := (BaseChangeAndInduction.Q.finrank_eq le).trans (card_idx hσ hu)
  obtain ⟨B₂, hB₂⟩ := SolubleTowers.FrobeniusMatching.unram k' inferInstance
  choose bi hb1 hb2 using fun τ' => (it τ').1
  have hb3 : ∀ τ', t' τ' = ∑ i, bi τ' i := fun τ' => by
    rw [hb2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [u' i]
    simp
  let tt : (k →+* ℂ) → Multiset ℂ := fun τ => ∑ τ' with τ'.comp (algebraMap k k') = τ, t' τ'
  refine ⟨cat T, cat_unitary _ hunit, ?_, ⟨tt, fun τ => ⟨?_, ?_, ?_⟩⟩, B' ∪ B₂, fun P hP ho φ hφ => ?_⟩
  · rw [cat_rank, Finset.sum_congr rfl fun j _ => hrank j, ← Finset.sum_mul, hd]
    show S'.rank * d = n
    rw [rk', hdim, mul_comm]
  · have := cat_inf T τ _ fun j => hinf j τ (fun τ' => bi τ' j) fun τ' _ => hb1 τ' j
    rw [Finset.sum_comm] at this
    simp only [tt, hb3]
    convert this
  · simp only [tt]
    have em : ∀ s : Finset (k' →+* ℂ), Multiset.map (fun x : ℂ => -x) (∑ a ∈ s, t' a) = ∑ a ∈ s, (t' a).map (fun x : ℂ => -x) :=
      fun s => map_sum (Multiset.mapAddMonoidHom (fun x : ℂ => -x)) _ _
    rw [em]
    refine Finset.sum_nbij' ComplexEmbedding.conjugate ComplexEmbedding.conjugate ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have := conj_over (F := k) (K := k') a _ (Finset.mem_filter.1 ha).2
      simpa using this
    · intro a ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, conj_over a _ (Finset.mem_filter.1 ha).2⟩
    · intro a _; simp
    · intro a _; simp
    · intro a ha
      have := (it (ComplexEmbedding.conjugate a)).2.1
      rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate a) = a from star_star a] at this
      rw [this]
  · intro z hz
    obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 hz
    exact (it a).2.2 z ha
  haveI := hP
  obtain ⟨v, hvd⟩ : ∃ v, v = TotallyRealModularity.pl k P hP := ⟨_, rfl⟩
  rw [← hvd]
  have hv : P.under (𝓞 k) = v.asIdeal := hvd ▸ under_eq_place_asIdeal k P hP
  have hO : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal →
      (Off B' Q ∨ (LiesOverPrimeNe l p Q ∧ Uni k' Q r')) ∧ Ine Q ⊓ Gal k ≤ Gal k' := fun Q hQ e => by
    haveI := hQ
    have s := trans_primes k P Q (hv.trans e.symm)
    have sn := TameTaylorWilesSystems.UnitaryFormTowers.same_nat s
    rcases ho with ho | ⟨⟨o1, o2, o3⟩, un⟩
    · have o : Off (B' ∪ B₂) Q := fun p hp hpp hq => ho p hp hpp ((sn p).2 hq)
      exact ⟨.inl (off_l o), inf_le_left.trans (hB₂ Q hQ (off_r o))⟩
    · obtain ⟨g, hg, rfl⟩ := s
      obtain ⟨i1, i2⟩ := inducedUnipotentInertia_holds l n n' k k' r r' P hpos le inferInstance hr.hom hr'.hom hi' hP un g hg
      exact ⟨.inr ⟨⟨o1, o2, (sn p).1 o3⟩, i2⟩, i1⟩
  have hUn : AutomorphicTensorProduct.UnrIn le v := (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).2 fun q hq => by
    obtain ⟨Q, hQ, e1, e2⟩ := BaseChangeAndInduction.Q.exists_max le hq
    haveI := hQ
    haveI : IsScalarTower k k' Qb := .of_algebraMap_eq fun _ => rfl
    rw [← e1]
    refine (CharactersWithLocalConditions.dict k k' Q).1.2 ?_
    rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact (hO Q hQ e2).2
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
      obtain ⟨a, ⟨b, hb, hab⟩, e⟩ := H' (Pw x) (hPm x) (hO _ (hPm x) (under_of le (hPo x) ux)).1 (φw x) (hPf x)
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
  have hU : ∀ (Q : Ideal Zb) (ψ : G), Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → ∀ x ∈ BaseChangeAndInduction.ov le v, Q.under (𝓞 k') = x.asIdeal →
      IsFrob k' Q ψ → ((r' ψ).val.charpoly.map ι.toRingHom).roots = ((r' (φw x)).val.charpoly.map ι.toRingHom).roots := by
    intro Q ψ hQ e x hx e' hF
    have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
    obtain ⟨a, sa, ea⟩ := H' Q hQ (hO Q hQ e).1 ψ hF
    obtain ⟨a', sa', ea'⟩ := H' (Pw x) (hPm x) (hO _ (hPm x) (under_of le (hPo x) ux)).1 (φw x) (hPf x)
    have ep : TotallyRealModularity.pl k' Q hQ = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans e')
    have ep' : TotallyRealModularity.pl k' (Pw x) (hPm x) = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans (hPo x))
    rw [ep] at sa
    rw [ep'] at sa'
    rw [← ea, ← ea', isobaric_satake_unique _ sa sa', qP_eq_absNorm x e', qP_eq_absNorm x (hPo x)]
  refine ⟨_, cat_sat T v _ hSat, ?_⟩
  refine SolubleTowers.CocycleEigenvalues.multiset_eq _ _ fun j => ?_
  have e1 := tr_form le ι hr'.hom hσ hu ht hφ hv hUn Pw φw (fun x _ => ⟨hPm x, hPo x, hPf x⟩) hU j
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
end InducedUnipotentInertiaLemmas
theorem modularSumInductionExact_holds : T.ModularSumInductionExact := fun p l n n' _ ι w k _ r r' =>
  ⟨InducedUnipotentInertiaLemmas.isExactlyModularAt_of_rank_zero r, fun n'' r'' h' h'' hc => InducedUnipotentInertiaLemmas.isExactlyModularAt_of_charpoly_eq_mul r r' r'' h' h'' hc,
    fun k' _ hk le hc hr hr' hi hm => InducedUnipotentInertiaLemmas.isExactlyModularAt_induced p ι w k r r' k' hk le hc hr hr' hi hm⟩
end AbelianSurfaceModularity
end
end
