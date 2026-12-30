import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem add_pow_sub_pow_sub_smul_mem_filtration {j : ℕ} {a w : NoncommPowerSeries p n} (ha : a [] = 1) (hw : w ∈ J p n (j + 1)) (m : ℕ) : (a + w) ^ m - a ^ m - (m : ℤ_[p]) • w ∈ J p n (j + 2) := by
  have h1 : ∀ k : ℕ, a ^ k - 1 ∈ J p n 1 := fun k => J_one.2 (by
    induction k with
    | zero => simp
    | succ k ih => simpa [pow_succ, ha] using ih)
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : a + w - 1 ∈ J p n 1 := by simpa [add_sub_right_comm] using add_mem (h1 1) (J_mono (by omega) hw)
    have := add_mem (add_mem (J_mul_right ih (a + w)) ((J p n (j + 1 + 1)).smul_mem (m : ℤ_[p]) (J_mul hw h2))) (add_comm 1 (j + 1) ▸ J_mul (h1 m) hw)
    convert this using 1
    simp only [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_add, smul_mul_assoc, smul_sub, smul_add, mul_one, one_mul]
    abel
theorem padicPow_sub_sub_smul_mem_filtration {j : ℕ} {w : NoncommPowerSeries p n} (F G : Multiplicative ℤ_[p] →* NoncommPowerSeries p n) (hF : Continuous F) (hG : Continuous G) (ha : G (.ofAdd 1) [] = 1) (hw : w ∈ J p n (j + 1))
    (h : F (.ofAdd 1) = G (.ofAdd 1) + w) (u : ℤ_[p]) : F (.ofAdd u) - G (.ofAdd u) - u • w ∈ J p n (j + 2) := by
  refine PadicInt.denseRange_natCast.induction_on u ((J_closed _).preimage (f := fun u : ℤ_[p] => F (.ofAdd u) - G (.ofAdd u) - u • w) (by fun_prop)) fun m => ?_
  have : Multiplicative.ofAdd (m : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ m := by rw [← ofAdd_nsmul]; simp
  rw [this, map_pow, map_pow, h]; exact add_pow_sub_pow_sub_smul_mem_filtration ha hw m
theorem mul_sub_mul_sub_constCoeff_smul_mem_filtration {j : ℕ} {v v' : NoncommPowerSeries p n} (h : NoncommPowerSeries p n) (hv : v ∈ J p n j) (hv' : v' ∈ J p n j) : v' * h - h * v - h [] • (v' - v) ∈ J p n (j + 1) := by
  have h1 : h - h [] • 1 ∈ J p n 1 := J_one.2 (by simp)
  convert sub_mem (J_mul hv' h1) (add_comm 1 j ▸ J_mul h1 hv) using 1
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub]; abel
theorem commutator_sub_smul_commutator_X_mem_J {k : ℕ} {i : Fin n} {la : ℤ_[p]} {A f : NoncommPowerSeries p n} (hA : A - 1 - la • X i ∈ J p n 2) (hf : f ∈ J p n k) :
    f * A - A * f - la • (f * X i - X i * f) ∈ J p n (k + 2) := by
  convert sub_mem (J_mul hf hA) (add_comm 2 k ▸ J_mul hA hf) using 1
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub]; abel
theorem exists_isConj_one_add_X_add_mem_filtration_succ (ev : NoncommPowerSeriesSubstitution) (cm : CommutatorWithGenerator) {j : ℕ} {i : Fin n} {la c : ℤ_[p]} {A h w : NoncommPowerSeries p n} (hl : la ≠ 0) (hc : c ≠ 0) (hA : A - 1 - la • X i ∈ J p n 2) (hX : Commute (X i) A)
    (hw : w ∈ J p n (j + 2)) (hh : h * A - A * h - c • w ∈ J p n (j + 3)) : ∃ w' ∈ J p n (j + 3), IsConj (1 + X i + w) (1 + X i + w') := by
  have h0 : h * A - A * h ∈ J p n (j + 2) := by simpa using add_mem (J_mono (Nat.le_succ _) hh) ((J p n _).smul_mem c hw)
  have h1 : ∀ k ≤ j + 1, ∃ f ∈ J p n k, f * A - A * f = h * A - A * h := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨h, J_zero _, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf, e⟩ := ih (by omega)
      obtain ⟨d, hd⟩ := (cm p n i k).1 f hf (J_smul hl (by convert sub_mem (e ▸ J_mono (show k + 2 ≤ j + 2 by omega) h0) (commutator_sub_smul_commutator_X_mem_J hA hf) using 1; abel))
      refine ⟨_, hd, ?_⟩
      rw [← e, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, (hX.pow_left k).eq]; abel
  obtain ⟨f, hf, e⟩ := h1 _ le_rfl
  obtain ⟨g, hg, hg'⟩ := (cm p n i (j + 1)).2 c hc w hw (la • f) ((J p n _).smul_mem la hf) (by
    convert sub_mem (commutator_sub_smul_commutator_X_mem_J hA hf) (e ▸ hh) using 1
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]; abel)
  obtain ⟨U, hU⟩ := (ev p n).2.2 (1 - g) (by simp [J_one.1 (J_mono (by omega) hg)])
  refine ⟨_, J_mul_right (sub_mem hg' (J_mono (by omega) (J_mul hg hw))) ↑U⁻¹, U, ?_⟩
  rw [SemiconjBy, add_mul (1 + X i), Units.inv_mul_cancel_right, hU]
  noncomm_ring
theorem exists_commutator_sub_smul_mem_of_isConj_key {Q : Type} [Group Q] [TopologicalSpace Q] {μ : Q →* NoncommPowerSeries p n} (mc : Continuous μ) (h1 : ∀ q, μ q [] = 1) {c : Q → Q} {la : ℤ_[p]} (l0 : la ≠ 0) (lf : ¬ IsOfFinOrder la)
    {S : NoncommPowerSeries p n →ₐ[ℤ_[p]] NoncommPowerSeries p n} (s1 : ∀ q, S (μ q) = μ (c q)) (s2 : ∀ j, ∀ f ∈ J p n j, S f - la ^ j • f ∈ J p n (j + 1)) {y y' z : Q} (hy : IsPadicPower₅ p y la y') (hc : IsConj (c y) y')
    (hz : IsPadicPower₅ p z la (c z)) {j : ℕ} {w : NoncommPowerSeries p n} (hw : w ∈ J p n (j + 2)) (hU : IsConj (μ y) (μ z + w)) :
    ∃ (h : NoncommPowerSeries p n) (d : ℤ_[p]), d ≠ 0 ∧ h * μ (c z) - μ (c z) * h - d • w ∈ J p n (j + 3) := by
  have hS := S.toRingHom.toMonoidHom.map_isConj hU
  obtain ⟨U, hU⟩ := hU
  obtain ⟨e, ec, rfl, rfl⟩ := hy
  obtain ⟨e', ec', rfl, ez⟩ := hz
  have r := padicPow_sub_sub_smul_mem_filtration (w := w) ⟨⟨fun u => U * μ (e u) * ↑U⁻¹, by simp⟩, by simp [mul_assoc]⟩ (μ.comp e') (by show Continuous fun u => U * μ (e u) * ↑U⁻¹; fun_prop) (mc.comp ec')
    (h1 _) hw (by simp [hU.eq]) la
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, ez] at r
  have t : IsConj (μ (e (.ofAdd la))) (U * μ (e (.ofAdd la)) * ↑U⁻¹) := ⟨U, by simp [SemiconjBy]⟩
  obtain ⟨H, hH⟩ := (IsConj.symm (by simpa [s1] using hS)).trans ((μ.map_isConj hc).trans t)
  generalize U * μ (e (.ofAdd la)) * ↑U⁻¹ = B at r hH
  generalize μ (c (e' (.ofAdd 1))) = A at r hH ⊢
  have s := s2 _ _ hw
  have a := mul_sub_mul_sub_constCoeff_smul_mem_filtration (v := S w) (v' := B - A) H (by simpa using add_mem (J_mono (Nat.le_succ _) s) ((J p n _).smul_mem (la ^ (j + 2)) hw))
    (by simpa using add_mem (J_mono (Nat.le_succ _) r) ((J p n _).smul_mem la hw))
  refine ⟨H, H.1 [] * (la - la ^ (j + 2)), mul_ne_zero (left_ne_zero_of_mul_eq_one (b := H⁻¹.1 []) (by rw [← mul_nil, Units.mul_inv, one_nil])) fun h => lf ?_, ?_⟩
  · exact isOfFinOrder_iff_pow_eq_one.2 ⟨j + 1, by omega, mul_left_cancel₀ l0 (by linear_combination -h)⟩
  · convert add_mem a ((J p n _).smul_mem (H.1 []) (sub_mem r s)) using 1
    rw [sub_mul, ← hH.eq]
    simp only [mul_add, smul_sub, mul_sub, sub_smul, mul_smul]; abel
theorem isConj_of_isConj_monoidAlgebra_single {R P : Type} [CommRing R] [Nontrivial R] [Group P] {a b : P} (h : IsConj (MonoidAlgebra.single a (1 : R)) (MonoidAlgebra.single b 1)) : IsConj a b := by
  have T : ∀ f g : MonoidAlgebra R P, MonoidAlgebra.mapDomain ConjClasses.mk (f * g) = MonoidAlgebra.mapDomain ConjClasses.mk (g * f) := fun f g => by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h h' => simp only [add_mul, mul_add, MonoidAlgebra.mapDomain_add, h, h']
    | single u r =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h h' => simp only [add_mul, mul_add, MonoidAlgebra.mapDomain_add, h, h']
      | single v s =>
        simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single, mul_comm r]
        rw [ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨v, by group⟩ : IsConj (u * v) (v * u))]
  obtain ⟨U, hU⟩ := h
  have := T (↑U⁻¹) (U.1 * MonoidAlgebra.single a 1)
  rw [Units.inv_mul_cancel_left, hU.eq, Units.mul_inv_cancel_right, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.single_left_inj one_ne_zero] at this
  exact ConjClasses.mk_eq_mk_iff_isConj.1 this
theorem weightOneConjugacyClasses_of_magnusEmbeddingsExist : PW → MarksGenerate → NoncommPowerSeriesSubstitution → CommutatorWithGenerator → MagnusEmbeddingsExist → G1 → WeightOneConjugacyClasses := by
  intro _ _ ev cm ma g1 p _ Q _ _ _ _ _ _ n x mk pp c la y q st lf hy
  obtain ⟨μ, hμ⟩ := ma p Q n x mk pp
  obtain ⟨-, -, -, g, gc, -⟩ := g1 p Q n x mk pp
  have n3 := mk.1
  have l0 : la ≠ 0 := by obtain ⟨-, _, h, -⟩ := g c c _ _ st st; exact left_ne_zero_of_mul_eq_one h
  have b : ∀ o z, (∀ j k l, IsMarkDifferenceCharacter p x j k l → l y = l z) → μ o y - μ o z ∈ J p n 2 := fun o z h v hv => by
    obtain ⟨-, -, h1, -, -, hl, -⟩ := hμ o
    match v, hv with
    | [], _ => simp [h1]
    | [k], _ => obtain ⟨l, ll, e⟩ := hl k; simp [e, h _ _ _ ll]
  refine ⟨fun h => ?_, fun i h => ?_⟩
  · obtain ⟨mc, inj, h1, -, -, -, -, hS, -⟩ := hμ ⟨0, by omega⟩
    obtain ⟨S, -, s1, s2⟩ := hS c la st
    refine inj (sub_eq_zero.1 (J_inf fun j => J_mono (Nat.le_add_right j 2) ?_))
    induction j with
    | zero => exact b _ 1 (by simpa using h)
    | succ j ih =>
      obtain ⟨H, d, d0, hd⟩ := exists_commutator_sub_smul_mem_of_isConj_key (z := 1) mc h1 l0 lf s1 s2 hy (isConj_iff.2 ⟨q⁻¹, by simp⟩) ⟨1, continuous_const, rfl, by simp⟩ ih (by simp [IsConj.refl])
      exact J_smul d0 (by simpa using hd)
  obtain ⟨o, ho⟩ : ∃ o, i ≠ o := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact (exists_ne i).imp fun _ h => h.symm
  obtain ⟨mc, -, h1, hx, -, -, -, hS, hP⟩ := hμ o
  obtain ⟨u, hu⟩ := st.2
  obtain ⟨S, -, s1, s2⟩ := hS _ la (by simpa using (g _ _ _ _ (gc (u i)⁻¹) st).1)
  have hz : IsPadicPower₅ p (x i) la ((((MulAut.conj (u i))⁻¹ * c :) : Q → Q) (x i)) := by simpa using hu i
  have I : ∀ j, ∃ w ∈ J p n (j + 2), IsConj (μ o y) (μ o (x i) + w) := fun j => by
    induction j with
    | zero => exact ⟨_, b o _ h, by simp [IsConj.refl]⟩
    | succ j ih =>
      obtain ⟨w, hw, hc⟩ := ih
      obtain ⟨H, d, d0, hd⟩ := exists_commutator_sub_smul_mem_of_isConj_key mc h1 l0 lf s1 s2 hy (isConj_iff.2 ⟨q⁻¹ * u i, by simp [mul_assoc]⟩) hz hw hc
      obtain ⟨e, ec, e1, e2⟩ := hz
      rw [← e2] at hd
      rw [hx i ho] at hc ⊢
      obtain ⟨w', hw', hc'⟩ := exists_isConj_one_add_X_add_mem_filtration_succ ev cm l0 d0 (padicPow_sub_sub_smul_mem_filtration ((μ o).comp e) 1 (mc.comp ec) continuous_const rfl (X_mem i) (by simp [e1, hx i ho]) la)
        (by simpa [e1, hx i ho] using ((Commute.all (.ofAdd 1) (.ofAdd la)).map ((μ o).comp e)).sub_left (Commute.one_left _)) hw hd
      exact ⟨w', hw', hc.trans hc'⟩
  by_contra hn
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (Set.range fun s => (s * y * s⁻¹)⁻¹ * x i)ᶜ)
    (isCompact_range (by fun_prop)).isClosed.isOpen_compl fun ⟨s, hs⟩ => hn (isConj_iff.2 ⟨s, inv_mul_eq_one.1 hs⟩)
  obtain ⟨k, hk⟩ := pp U.toOpenSubgroup
  have : DiscreteTopology (Q ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  obtain ⟨E, N, e1, e2⟩ := hP (Q ⧸ U.toSubgroup) (IsPGroup.of_card hk) (QuotientGroup.mk' _) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
  obtain ⟨w, hw, hc⟩ := I N
  obtain ⟨s, hs⟩ := isConj_iff.1 (isConj_of_isConj_monoidAlgebra_single (R := ZMod p) (by simpa [e1, e2 w (J_mono (Nat.le_add_right N 2) hw)] using E.toMonoidHom.map_isConj hc) :
    IsConj (y : Q ⧸ U.toSubgroup) (x i : Q ⧸ U.toSubgroup))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  exact hU (QuotientGroup.eq.1 hs) ⟨s, rfl⟩
end ProPGrothendieck.MarkedLine
