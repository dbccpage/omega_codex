import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.FrobeniusMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F : Fld} [NumberField F]

theorem deg_zpow (P : Ideal Zb) (hP : P.IsMaximal) {a : G} (ha : a ∈ WW F P) (n : ℤ) :
    deg F P (a ^ n) = n * deg F P a := by
  have e := map_zpow (LocalLanglandsCorrespondence.ml.weilDegreeHom₆ (PolarisedDeformation.pt F P hP)) (⟨a, ha⟩ : (PolarisedDeformation.pt F P hP).W) n
  have e2 := congrArg Multiplicative.toAdd e
  rw [toAdd_zpow] at e2
  have e3 : deg F P (a ^ n) = n • deg F P a := e2
  rwa [smul_eq_mul] at e3
theorem W_le (P : Ideal Zb) (hP : P.IsMaximal) {g : G} (hg : g ∈ WW F P) : g ∈ Gal F :=
  ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt F P hP)).2 hg).2
theorem deg_mul (P : Ideal Zb) (hP : P.IsMaximal) {a b : G} (ha : a ∈ WW F P) (hb : b ∈ WW F P) :
    deg F P (a * b) = deg F P a + deg F P b := WeilDeligneTheory.weil.mul (PolarisedDeformation.pt F P hP) a ha b hb
theorem mem_inertia_of_deg_eq_zero (P : Ideal Zb) (hP : P.IsMaximal) {a : G} (ha : a ∈ WW F P) (h : deg F P a = 0) : a ∈ LocalInertiaGroup F P :=
  ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt F P hP) a ha).1).1 h
theorem II_le_WW_of_isMaximal (P : Ideal Zb) (hP : P.IsMaximal) : LocalInertiaGroup F P ≤ WW F P := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt F P hP)).1
theorem deg_eq_zero_of_mem_inertia (P : Ideal Zb) (hP : P.IsMaximal) {a : G} (h : a ∈ LocalInertiaGroup F P) : deg F P a = 0 :=
  ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt F P hP) a (II_le_WW_of_isMaximal P hP h)).1).2 h
theorem W_dec (w : PrimeWithFrobenius F) {a : G} (ha : a ∈ WW F w.P) : ((w.g : G) ^ (-deg F w.P a))⁻¹ * a ∈ LocalInertiaGroup F w.P := by
  have m : (w.g : G) ^ (-deg F w.P a) ∈ WW F w.P := zpow_mem w.mem _
  refine mem_inertia_of_deg_eq_zero _ w.hP (mul_mem (inv_mem m) ha) ?_
  have d := deg_zpow w.P w.hP w.mem (-deg F w.P a)
  have i : deg F w.P ((w.g : G) ^ (-deg F w.P a))⁻¹ = - deg F w.P ((w.g : G) ^ (-deg F w.P a)) := by
    have := deg_zpow w.P w.hP m (-1)
    simpa using this
  rw [deg_mul _ w.hP (inv_mem m) ha, i, d, w.dg]; ring
theorem exists_frobenius_datum_at_prime (P : Ideal Zb) (hP : P.IsMaximal) : ∃ w : PrimeWithFrobenius F, w.P = P := by
  obtain ⟨h1, h2, -⟩ := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt F P hP)
  exact ⟨⟨P, hP, ⟨Phi F P, W_le P hP h1⟩, h1, h2⟩, rfl⟩
theorem ex_p {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  exact ⟨p, hp, by simpa [Ideal.mem_comap] using this⟩
theorem off_place (T : Finset (AutomorphicTensorProduct.Pl F)) : ∃ B : Finset ℕ, ∀ P hP, Off B P → (PolarisedDeformation.pt F P hP).v ∉ T := by
  have ex : ∀ v : AutomorphicTensorProduct.Pl F, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := fun v => by
    obtain ⟨p, a, b⟩ := ex_p (ptV F v).max
    exact ⟨p, a, LB.natCast_mem_point_iff.1 b⟩
  choose p hp hm using ex
  refine ⟨T.image p, fun P hP o m => ?_⟩
  exact o _ (Finset.mem_image_of_mem p m) (hp _) (LB.mem_pt.1 (hm _))
theorem normal_conj {N : Fld} (hN : Normal ℚ N) (g : G) {h : G} (hh : h ∈ Gal N) : g * h * g⁻¹ ∈ Gal N := by
  refine mem_Gal.2 fun x hx => ?_
  have y : g⁻¹ x ∈ N := (IntermediateField.normal_iff_forall_map_le.1 hN) (g⁻¹ : G).toAlgHom ⟨x, hx, rfl⟩
  have := mem_Gal.1 hh _ y
  show g (h (g⁻¹ x)) = x
  rw [this]; exact g.apply_symm_apply x
theorem exists_finite_normal_extension_ge (E : Fld) (hE : FiniteDimensional ℚ E) : ∃ N : Fld, E ≤ N ∧ FiniteDimensional ℚ N ∧ Normal ℚ N :=
  ⟨IntermediateField.normalClosure ℚ E Qb, IntermediateField.le_normalClosure _, inferInstance, normalClosure.normal ℚ E Qb⟩
theorem unram (L : Fld) (hL : FiniteDimensional ℚ L) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal L := by
  obtain ⟨N, l, fN, nN⟩ := exists_finite_normal_extension_ge L hL
  have : NumberField N := { to_finiteDimensional := fN }
  have g : GalOver Q0 N := ⟨rationals_le N, fun a _ b hb => normal_conj nN a hb⟩
  have f := CMBaseChange.f1 Q0 N g
  have fin : {v : AutomorphicTensorProduct.Pl Q0 | ¬ UnrIn g.1 v}.Finite := Filter.eventually_cofinite.1 f.2.2.1
  obtain ⟨B, hB⟩ := off_place fin.toFinset
  refine ⟨B, fun P hP o a ha => ?_⟩
  have u : UnrIn g.1 (PolarisedDeformation.pt Q0 P hP).v := by
    by_contra c
    exact hB P hP o (fin.mem_toFinset.2 c)
  refine Gal_anti l ((f.2.1 P hP).1 u ⟨ha, mem_Gal.2 fun x hx => ?_⟩)
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact a.commutes y
theorem mat_one {n : ℕ} (A : Mat n ℂ) (e : ℕ) (e0 : 0 < e) (h : A ^ e = 1) (t : ∀ m : ℕ, (A ^ m).trace = n) : A = 1 := by
  let Q : Mat n ℂ := (e : ℂ)⁻¹ • ∑ k ∈ Finset.range e, A ^ k
  have ec : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have aq : A * Q = Q := by
    simp only [Q, Matrix.mul_smul, Finset.mul_sum, ← pow_succ']
    have := Finset.sum_range_succ' (fun k => A ^ k) e
    rw [Finset.sum_range_succ, h, pow_zero] at this
    rw [add_right_cancel this.symm]
  have aq' : ∀ k : ℕ, A ^ k * Q = Q := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, aq, ih]
  have qq : Q * Q = Q := by
    have : Q * Q = (e : ℂ)⁻¹ • ∑ k ∈ Finset.range e, A ^ k * Q := by
      simp only [Q, Matrix.smul_mul, Finset.sum_mul]
    rw [this, Finset.sum_congr rfl fun k _ => aq' k]
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ec]
  have tq : Q.trace = n := by
    simp only [Q, Matrix.trace_smul, Matrix.trace_sum, t]
    simp [ec]
  have ip : IsIdempotentElem (Matrix.toLin' Q) := by
    show Matrix.toLin' Q * Matrix.toLin' Q = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, qq]
  have tr := (LinearMap.IsIdempotentElem.isProj_range _ ip).trace
  rw [Matrix.trace_toLin'_eq, tq] at tr
  have rk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)) = n := by exact_mod_cast tr.symm
  have top : LinearMap.range (Matrix.toLin' Q) = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using rk)
  have q1 : Q = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (Matrix.toLin' Q) := top ▸ Submodule.mem_top
    rw [Matrix.toLin'_one]
    exact LinearMap.congr_fun ip y
  have := aq
  rw [q1, mul_one] at this
  exact this
theorem extendByZero_coe₂ {H : Subgroup G} {A : Type} [Zero A] (f : H → A) (g : H) : subgroupExtendByZero₃ f (g : G) = f g := dif_pos g.2
section rep
variable {Γ : Subgroup G} {n : ℕ} (ρ : Γ →* Mat n ℂ)
theorem finiteIndex_ker_of_hasFiniteLevel (h : HasFiniteLevel₅ ρ) : ρ.ker.FiniteIndex := by
  obtain ⟨N, fN, hN⟩ := h
  have := finiteIndex_gal_of_finiteDimensional N
  have : ((Gal N).subgroupOf Γ).FiniteIndex := inferInstance
  exact Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf Γ) fun g hg => hN g hg
theorem ex_ord (h : HasFiniteLevel₅ ρ) : ∃ e : ℕ, 0 < e ∧ ∀ g, ρ (g ^ e) = 1 := by
  have := finiteIndex_ker_of_hasFiniteLevel ρ h
  exact ⟨ρ.ker.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g => Subgroup.pow_index_mem ρ.ker g⟩
theorem ev_zpow (hf : HasFiniteLevel₅ ρ) (g : Γ) (s : Multiset ℂ) (hs : ∀ j : ℕ, (s.map (· ^ j)).sum = (ρ (g ^ j)).trace) (z : ℤ) :
    (s.map (· ^ z)).sum = (ρ (g ^ z)).trace := by
  obtain ⟨e, e0, he⟩ := ex_ord ρ hf
  have c1 : (s.map (· ^ e)) = Multiset.replicate (Multiset.card s) 1 := AutomorphicRepresentationsGL.psum_inj fun j => by
    have h0 := hs 0
    simp only [pow_zero, map_one, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at h0
    have l : s.map ((· ^ j) ∘ (· ^ e)) = s.map (· ^ (e * j)) := Multiset.map_congr rfl fun a _ => by simp [pow_mul]
    have k : (g ^ e) ^ j ∈ ρ.ker := pow_mem (show g ^ e ∈ ρ.ker from he g) _
    rw [Multiset.map_map, Multiset.map_replicate, one_pow, Multiset.sum_replicate, l, hs (e * j), pow_mul,
      show ρ ((g ^ e) ^ j) = 1 from k, nsmul_eq_mul, mul_one, h0]
  have a1 : ∀ a ∈ s, a ^ e = 1 := fun a m => Multiset.eq_of_mem_replicate (c1 ▸ Multiset.mem_map_of_mem _ m)
  have he' : (e : ℤ) ≠ 0 := by exact_mod_cast e0.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = z % e := ⟨(z % e).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ he')⟩
  have hz : z = e * (z / e) + r := by rw [hr]; exact (Int.mul_ediv_add_emod z e).symm
  have aR : ∀ a ∈ s, a ^ z = a ^ r := fun a m => by
    have a0 : a ≠ 0 := fun h0 => by
      have := a1 a m
      rw [h0, zero_pow e0.ne'] at this
      exact zero_ne_one this
    conv_lhs => rw [hz]
    rw [zpow_add₀ a0, zpow_mul, zpow_natCast, a1 a m, one_zpow, one_mul, zpow_natCast]
  have gR : ρ (g ^ z) = ρ (g ^ r) := by
    conv_lhs => rw [hz]
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, map_mul]
    have : (g ^ e) ^ (z / e) ∈ ρ.ker := zpow_mem (show g ^ e ∈ ρ.ker from he g) _
    rw [show ρ ((g ^ e) ^ (z / e)) = 1 from this, one_mul]
  rw [Multiset.map_congr rfl aR, gR]
  exact hs r
theorem tr_one (hf : HasFiniteLevel₅ ρ) (i : Γ) (h : ∀ m : ℕ, (ρ (i ^ m)).trace = n) : ρ i = 1 := by
  obtain ⟨e, e0, he⟩ := ex_ord ρ hf
  exact mat_one (ρ i) e e0 (by rw [← map_pow, he]) fun m => by rw [← map_pow, h]
end rep
theorem eigenvalues_of_matchesSatakeAt (A : Isob F) (θ : Gal F → ℂ) (w : PrimeWithFrobenius F) (h : MatchesSatakeAt A (subgroupExtendByZero₃ θ) w.P w.hP) : IsEigenvalueMultiset (satI A w.v) θ w.g := by
  intro j
  have m : ((w.g ^ j : Gal F) : G) ∈ WW F w.P := by
    rw [Subgroup.coe_pow]; exact pow_mem w.mem j
  have d : deg F w.P ((w.g ^ j : Gal F) : G) = -(j : ℤ) := by
    rw [Subgroup.coe_pow, ← zpow_natCast, deg_zpow _ w.hP w.mem, w.dg]; ring
  have := h _ m
  rw [extendByZero_coe₂, d, neg_neg] at this
  rw [this]
  simp only [zpow_natCast]
theorem matchesAlmostEverywhere_of_frobenius_eigenvalues (A : Isob F) (θ : Gal F → ℂ) {n : ℕ} (ρ : Gal F →* Mat n ℂ) (hf : HasFiniteLevel₅ ρ) (ht : ∀ g, θ g = (ρ g).trace)
    (u : AutomorphicTensorProduct.Unit A) (B : Finset ℕ) (hB : ∀ w : PrimeWithFrobenius F, Off B w.P → IsEigenvalueMultiset (satI A w.v) θ w.g) : MatchesAlmostEverywhere₂ A (subgroupExtendByZero₃ θ) := by
  obtain ⟨N, fN, hN⟩ := id hf
  obtain ⟨B₂, h₂⟩ := unram N fN
  refine ⟨u, B ∪ B₂, fun P hP o g hg => ?_⟩
  have o1 : Off B P := fun p m => o p (Finset.mem_union_left _ m)
  have o2 : Off B₂ P := fun p m => o p (Finset.mem_union_right _ m)
  obtain ⟨w, rfl⟩ := exists_frobenius_datum_at_prime (F := F) P hP
  have z := ev_zpow ρ hf w.g _ (fun j => (hB w o1 j).trans (ht _)) (-deg F w.P g)
  rw [z]
  have mem := W_le (F := F) _ w.hP hg
  have d := W_dec w hg
  have e1 : ρ ((w.g ^ (-deg F w.P g))⁻¹ * ⟨g, mem⟩) = 1 := hN _ (h₂ _ w.hP o2 d.1)
  have e2 : (⟨g, mem⟩ : Gal F) = w.g ^ (-deg F w.P g) * ((w.g ^ (-deg F w.P g))⁻¹ * ⟨g, mem⟩) := by group
  have e3 : subgroupExtendByZero₃ θ g = (ρ ⟨g, mem⟩).trace := (extendByZero_coe₂ θ ⟨g, mem⟩).trans (ht _)
  rw [e3, e2, map_mul, e1, mul_one]
theorem trace_frobenius_pow_eq_of_place_eq (θ : Gal F → ℂ) {n : ℕ} (ρ : Gal F →* Mat n ℂ) (hf : HasFiniteLevel₅ ρ) (ht : ∀ g, θ g = (ρ g).trace)
    (w w' : PrimeWithFrobenius F) (e : w.v = w'.v) (hI : ∀ g ∈ LocalInertiaGroup F w.P, subgroupExtendByZero₃ θ g = θ 1) (j : ℕ) : θ (w.g ^ j) = θ (w'.g ^ j) := by
  have un : w.P.under (𝓞 F) = w'.P.under (𝓞 F) := congrArg (·.asIdeal) e
  haveI := w.hP.isPrime
  haveI := w'.hP.isPrime
  obtain ⟨s, hs, eP⟩ := trans_primes F w.P w'.P un
  have c := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt F w.P w.hP) s w'.g hs
  have am : s⁻¹ * (w'.g : G) * s ∈ WW F w.P := c.1.1 (by
    show _ ∈ WW F (s • w.P)
    rw [← eP]; exact w'.mem)
  have ad : deg F w.P (s⁻¹ * (w'.g : G) * s) = -1 := by
    have c2 : deg F (s • w.P) w'.g = deg F w.P (s⁻¹ * (w'.g : G) * s) := c.2
    rw [← c2, ← eP]; exact w'.dg
  have d := W_dec w am
  rw [ad, neg_neg, zpow_one] at d
  let S : Gal F := ⟨s, hs⟩
  let b : Gal F := S⁻¹ * w'.g * S
  have bi : ∀ m : ℕ, (((w.g⁻¹ * b) ^ m : Gal F) : G) ∈ LocalInertiaGroup F w.P := fun m => by
    rw [Subgroup.coe_pow]; exact pow_mem d m
  have r1 : ρ (w.g⁻¹ * b) = 1 := tr_one ρ hf _ fun m => by
    have := hI _ (bi m)
    rw [extendByZero_coe₂, ht, ht, map_one, Matrix.trace_one, Fintype.card_fin] at this
    exact this
  have r2 : ρ b = ρ w.g := by
    have : b = w.g * (w.g⁻¹ * b) := by group
    rw [this, map_mul, r1, mul_one]
  have r3 : w'.g ^ j = S * b ^ j * S⁻¹ := by
    rw [← conj_pow]; congr 1; simp only [b]; group
  rw [ht, ht, r3, map_mul, map_mul, map_pow, map_pow, r2, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
theorem mtE : MtE := fun F _ => ⟨fun P hP => exists_frobenius_datum_at_prime P hP, unram, off_place, fun A θ hθ => by
  obtain ⟨n, ρ, hf, ht⟩ := hθ
  have ht' : ∀ g : Gal F, θ g = (ρ g).trace := fun g => by rw [← ht, extendByZero_coe₂]
  exact ⟨eigenvalues_of_matchesSatakeAt A θ, fun u ⟨B, hB⟩ => matchesAlmostEverywhere_of_frobenius_eigenvalues A θ ρ hf ht' u B hB, fun w w' e hI j => trace_frobenius_pow_eq_of_place_eq θ ρ hf ht' w w' e hI j⟩⟩
end SolubleTowers.FrobeniusMatching
