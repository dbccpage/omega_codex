import Gln.Functoriality.SmallRank.NumberFields.Towers.OddDegreeAbelian
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.InducedPolarisation
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.X.AbelianExtensionSplitPrimes
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower AutomorphyLifting.E AutomorphyLifting.E.HarrisFieldConjugatePlaces

theorem placeS (S : Finset ℕ) (c : ℕ) (K X : Fld) (hc : 0 < c) [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ X] (hS : ∀ q ∈ S, q.Prime) : ∃ p m : ℕ, p.Prime ∧ p ∉ S ∧ ¬ p ∣ c ∧ p - 1 = c * m ∧
      (∀ q ∈ S, (q : ZMod p) ^ m = 1) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X) := by
  choose a ha using fun q : ℕ => IsAlgClosed.exists_pow_nat_eq (q : Qb) hc
  have ia : ∀ q, IsIntegral ℤ (a q) := fun q => IsIntegral.of_pow hc (by rw [ha]; exact isIntegral_natCast q)
  have fc := fd_cyc (n := c) hc
  have fS : Finite (a '' (S : Set ℕ)) := (S.finite_toSet.image a).to_subtype
  have fT : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (a '' (S : Set ℕ))) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, -, rfl⟩; exact (ia q).tower_top)
  obtain ⟨N', f', le', n⟩ := exists_normal (K ⊔ X ⊔ cyc c ⊔ IntermediateField.adjoin ℚ (a '' (S : Set ℕ)))
  obtain ⟨Q, hQ, hB, hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place N' (S ∪ c.primeFactors) (by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    exacts [hS q h, Nat.prime_of_mem_primeFactors h])
  have := hQ
  obtain ⟨p, hp, pQ⟩ := exists_prime_under Q
  have pl : p ∉ S := fun e => hB p (Finset.mem_union_left _ e) pQ
  have pc : ¬ p ∣ c := fun d =>
    hB p (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hp, d, hc.ne'⟩)) pQ
  have cQ : (c : Zb) ∉ Q := fun z => pc (nat_mem hQ hp pQ z)
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have qp := mk2.qq_eq_of_dec_le_gal (F := ⊥) hQ hp pQ (fun g _ => Gal_bot g)
  have le1 : cyc c ≤ N' := (le_sup_right.trans le_sup_left).trans le'
  have hmod := mk2.qq_modEq_one_of_loc_le_gal_cyc (F := ⊥) hQ cQ fun g hg => Gal_anti le1 (hD hg.1)
  rw [qp] at hmod
  have one_le : 1 ≤ p := hp.pos
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' one_le).1 hmod.symm
  refine ⟨p, m, hp, pl, pc, hm, fun l lS => ?_, fun P hP pP => ?_⟩
  · have lp := hS l lS
    have lQ : (l : Zb) ∉ Q := hB l (Finset.mem_union_left _ lS)
    obtain ⟨φ, hφ⟩ := exists_frob (⊥ : Fld) Q
    have φa : φ (a l) = a l := mem_Gal.1 (Gal_anti (le_sup_right.trans le') (hD (frob_Dec hφ)))
      (a l) (IntermediateField.subset_adjoin ℚ _ ⟨l, lS, rfl⟩)
    let y : Zb := ⟨a l, ia l⟩
    have yc : y ^ c = (l : Zb) := NumberField.RingOfIntegers.ext ((ha l).trans (by simp))
    have fy : φ • y = y := NumberField.RingOfIntegers.ext φa
    have hd := hφ.2 y
    rw [fy, show Nat.card (𝓞 (⊥ : Fld) ⧸ Q.under (𝓞 (⊥ : Fld))) = p from qp] at hd
    have yQ : y ∉ Q := fun z => lQ (yc ▸ Q.pow_mem_of_mem z _ hc)
    have e : y - y ^ p = y * (1 - (l : Zb) ^ m) := by
      rw [← yc, ← pow_mul, ← hm, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel one_le]
    rw [e] at hd
    have h1 := (hQ.isPrime.mem_or_mem hd).resolve_left yQ
    have h2 : (((l ^ m - 1 : ℕ)) : Zb) ∈ Q := by
      have := Q.neg_mem_iff.2 h1
      rw [Nat.cast_sub (Nat.one_le_pow _ _ lp.pos)]
      simpa using this
    have h3 := nat_mem hQ hp pQ h2
    have := Fact.mk hp
    have h4 := (ZMod.natCast_eq_zero_iff _ _).2 h3
    rw [Nat.cast_sub (Nat.one_le_pow _ _ lp.pos)] at h4
    simpa [sub_eq_zero] using h4
  · obtain ⟨g, rfl⟩ := same_bot hp hQ hP pQ pP
    intro x hx
    have h0 : g⁻¹ * x * g ∈ Dec Q := by
      show (g⁻¹ * x * g) • Q = Q
      have : x • g • Q = g • Q := hx
      rw [mul_smul, mul_smul, this, inv_smul_smul]
    have h1 := hD h0
    have h2 := n g _ h1
    have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [this] at h2
    exact Gal_anti ((le_sup_left.trans le_sup_left).trans le') h2


theorem place2 (S : Finset ℕ) (c : ℕ) (K X : Fld) (hc : 0 < c) [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ X] (hS : ∀ q ∈ S, q.Prime) : ∃ p m : ℕ, p.Prime ∧ p ∉ S ∧ ¬ p ∣ c ∧ p - 1 = c * m ∧ Even m ∧
      (∀ q ∈ S, (q : ZMod p) ^ m = 1) ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X) := by
  obtain ⟨p, m, hp, pl, pc, hm, lm, dec⟩ := placeS S (2 * c) K X (by omega) hS
  refine ⟨p, 2 * m, hp, pl, fun d => pc (d.mul_left 2), by rw [hm]; ring, even_two_mul m, fun q hq => ?_, dec⟩
  rw [mul_comm, pow_mul, lm q hq, one_pow]

theorem abelianExtensionSplitOverPrimes_holds₂ : AutomorphyLifting.X.AbelianExtensionSplitOverPrimes := by
  intro l c _ K X B hc hK fX gX
  have fK := hK.1.fd
  have lp : l.Prime := Fact.out
  obtain ⟨p, m, hp, pS, pc, hm, em, lm, dec⟩ := place2 (insert l (B.filter Nat.Prime)) c K X hc (by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | h
    exacts [lp, (Finset.mem_filter.1 h).2])
  have pl : p ≠ l := fun e => pS (by simp [e])
  have := Fact.mk hp
  have fF : FiniteDimensional ℚ (kp K) := fd_le inf_le_left
  have fcp := fd_cyc (n := p) hp.pos
  have KF : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  have hom : IsHom (Gal (kp K)) (fun g => Th p m g) := fun a _ b _ => map_mul _ a b
  obtain ⟨N, fN, FN, mN⟩ := exists_field_cut_out_by_character fF fcp hom (fun g _ hg => by
    rw [Th_one, chi_one_iff.2 hg, one_pow])
  have ker : ∀ g ∈ Gal (kp K), Th p m g = 1 ↔ g ∈ Gal N := fun g hg => by
    rw [mN g]; exact ⟨fun z => ⟨hg, z⟩, fun z => z.2⟩
  have inN : ∀ g ∈ Gal K, chi p g ^ m = 1 → g ∈ Gal (N ⊔ K) := fun g hg e =>
    mem_Gal_sup.2 ⟨(ker g (KF hg)).1 (Th_one.2 e), hg⟩
  have ineY : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ h ∈ Ine P, h ∈ Gal (K ⊔ X) := fun P hP pP h hh =>
    dec P hP pP (Ine_le_Dec P hh)
  have chi_eq' : ∀ {h g : G}, h⁻¹ * g ∈ Gal (cyc p) → chi p h = chi p g := fun {h g} z => by
    have := chi_one_iff.2 z
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  obtain ⟨Q₀, hQ₀, pQ₀⟩ := exists_over hp
  have sur : ∀ a : PowerSubgroupUnitsZMod p m, ∃ g ∈ Gal (kp K) ⊓ Gal (K ⊔ X), Th p m g = a := fun a => by
    obtain ⟨u, hu⟩ := a.2
    obtain ⟨g, hg⟩ := chi_surj u
    obtain ⟨h, hh, hz⟩ := ha.cycTot p hp Q₀ hQ₀ pQ₀ g
    have hY := ineY Q₀ hQ₀ pQ₀ h hh
    refine ⟨h, ⟨KF (Gal_sup_le_left hY), hY⟩, Subtype.ext ?_⟩
    show chi p h ^ m = a
    rw [chi_eq' hz, hg]; exact hu
  have cA := card_powerSubgroupUnitsZMod hm hc
  have pre : TotallyRealAbelianGaloisData (kp K) (K ⊔ X) (kp K) N N (fun g => Th p m g) :=
    ⟨tr_of fN fun s hs => (mN s).2 ⟨hu.conj_mem hs, cyclotomic_even_pow_complexConj_eq_one em hs⟩,
      ⟨FN, fun g hg h hh => (mN _).2 ⟨mul_mem (mul_mem hg ((mN h).1 hh).1) (inv_mem hg), by
        have e := ((mN h).1 hh).2
        rw [map_mul, map_mul, e, mul_one, map_inv, mul_inv_cancel]⟩⟩,
      le_rfl, FN, le_rfl, FN, hom, ker, sur,
      tow _ (PowerSubgroupUnitsZMod p m) _ _ _ rfl fF fN FN hom ker sur,
      (inf_eq_left.2 (Gal_anti FN)).symm, .inl ⟨rfl, rfl⟩⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → Ine P ⊓ Gal K ≤ Gal (N ⊔ K) := fun P hP pP g hg =>
    inN g hg.2 (by rw [chi_one_iff.2 (ha.x_cyc hP pP hg.1), one_pow])
  have C : HarrisFieldSetting K K (kp K) (K ⊔ X) (kp K) N N (fun g => Th p m g) :=
    ⟨hK, inf_le_left, pre, le_sup_left, le_rfl, hK, fun g hg => ⟨g, hg, by simp [one_mem]⟩, fun P hP => by
      by_cases pP : (p : Zb) ∈ P
      · exact .inl fun g hg => Gal_sup_le_left (dec P hP pP hg.1)
      · exact .inr fun g hg => Gal_sup_le_left (out P hP pP hg)⟩
  obtain ⟨σ, har, hσ⟩ := C.har hc (Finite.equivFinOfCardEq cA).symm
  have E : kp K ⊔ K = K := sup_eq_right.2 inf_le_left
  rw [E] at har
  have lP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (l : Zb) ∉ P := fun P hP pP z =>
    pl ((Nat.prime_dvd_prime_iff_eq hp lp).1 (nat_mem hP hp pP z))
  refine ⟨{P | P.IsMaximal ∧ (p : Zb) ∈ P}, N ⊔ K, σ, ⟨fun P h => h.1,
    fun P h g hg => Gal_sup_le_left (dec P h.1 h.2 hg.1), fun P h => lP P h.1 h.2,
    ⟨{p}, fun P h o => o p (by simp) hp h.2⟩,
    fun P h g hg => ⟨WeilDeligneTheory.A.max_smul h.1 g, Same.nat ⟨g, hg, rfl⟩ h.2⟩⟩, ⟨Q₀, hQ₀, pQ₀⟩,
    fun P h => ⟨fun q qB qp z => pS ?_, fun z => pc (nat_mem h.1 hp h.2 z), dec P h.1 h.2, fun j => ?_⟩, fun g hg => ?_, har,
    fun P hP lQ g hg => ?_, fun P hP nD => out P hP fun z => nD ⟨hP, z⟩⟩
  · rw [(Nat.prime_dvd_prime_iff_eq hp qp).1 (nat_mem h.1 hp h.2 z)]
    simp [qB, qp]
  · obtain ⟨i, hi, hz⟩ := ha.cycTot p hp P h.1 h.2 (σ j)
    have iK := Gal_sup_le_left (ineY P h.1 h.2 i hi)
    refine ⟨i, hi, inN _ (mul_mem (inv_mem (hσ j).2.1) iK) ?_⟩
    rw [map_mul, map_inv, chi_eq' hz, inv_mul_cancel, one_pow]
  · obtain ⟨g', hg', e⟩ := sur (Th p m g)
    have gK : g' ∈ Gal K := Gal_sup_le_left hg'.2
    refine ⟨g * g'⁻¹, mem_Gal_sup.2 ⟨(ker _ (KF (mul_mem hg (inv_mem gK)))).1 ?_, mul_mem hg (inv_mem gK)⟩, ?_⟩
    · rw [map_mul, map_inv, e, mul_inv_cancel]
    · simpa using Gal_sup_le_right hg'.2
  · have ex : ∃ q ∈ insert l (B.filter Nat.Prime), q.Prime ∧ (q : Zb) ∈ P := by
      rcases lQ with z | z
      · exact ⟨l, by simp, lp, z⟩
      · by_contra n
        exact z fun q qB qp qP => n ⟨q, by simp [qB, qp], qp, qP⟩
    obtain ⟨q, qS, qp, qP⟩ := ex
    have := Fact.mk qp
    obtain ⟨i, hi⟩ := chi_dec (l := q) (p := p) (fun e => pS (e ▸ qS)) hP qP hg.1
    refine inN g hg.2 (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, hi, ← pow_mul, mul_comm, pow_mul, lm q qS, one_pow, Units.val_one]
end AutomorphyLifting.X.AbelianExtensionSplitPrimes
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X.AbelianExtensionSplitPrimes
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.hf hiding alpha_deRham not_dvd_card_residualInducedHom_range chi_ex harrisFields_conj_mem_inertia Dat fil_of gen_mul harrisFields_inv_mul_mem_iff harrisFields_intermediate_le_top₂ harrisFields_base_le_intermediate₂ harrisFields_inducing_le_top₂ harrisFields_gal_top_le_gal_base₂ harrisFields_exists_coset_perm₂ exists_harrisFields_sup harrisFields_rep_mem_gal₂ ind indA_mul indA_one ind_diag ind_diag_val residualInducedHom₂ residualInducedHom_range_finite residualInducedHom_range₂ ind_gen ind_hom ind_isInd ind_pol ind_pol_conj ind_rep ind_sep ind_tr ind_val WeightDataAtEll₂ placeRepresentatives_cov placeRepresentatives_inj placeRepresentatives_lT nbar_ex relIndex_local_of_isNonsplitIn inertia_mem_gal_top_of_isNonsplitIn pol_conj pow_mem ram_ex red_diag red_eq red_one theta_ex oddStep_reflTransGen_sup exists_wildCharacter_of_isNonsplitIn wild_of wt_ex θ_conj
open AutomorphyLifting.E AutomorphyLifting.E.HarrisInducedRep
section
variable {l : ℕ} [Fact l.Prime]
variable {c e : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} {θ : G → (Ol l)ˣ}
theorem alphaW {K : Fld} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hK : Fd K) (hKL : K ≤ L) (hr : IsRep (Gal M) (c1 θ))
    (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : LocalLiftingRing.HodgeTateWeightFamily l} (hT : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P))
    (hψ : ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ t j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ t j)) fun τ => {v t j τ})
    (hv : ∀ t ∈ T, ∀ τ, PadicHodge.Ind τ t → (Finset.univ.val.map fun j => v t j τ) = w τ)
    (hw : IsConjugateSymmetricWeights K (2 * e) w)
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (lT : ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
      θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ a : Fin c → (Qb →+* Ql l) → ℤ, (∀ j, PadicHodge.cris 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) fun τ => {a j τ}) ∧
      ∀ τ, PadicHodge.Ind τ P → (Finset.univ.val.map fun j => a j τ) = w τ := by
  have fL : FiniteDimensional ℚ L := h.fdL.1.fd
  have hθ := c1_hom hr
  have nP := (hT P hP).1 hl
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at nP
  obtain ⟨t, ht, x, hx, rfl⟩ := nP
  have GMt : ∀ g ∈ loc L (x • t), g ∈ Gal Mt := fun g hg => hell _ hP hl hg
  have rα : ∀ j, IsRep (loc L (x • t)) (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) := fun j =>
    c1_conj_rep hr fun g hg => Gal_anti (harrisFields_inducing_le_top h) (by
      simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j))) g (GMt g hg))
  by_cases hxK : x ∈ Gal K
  · obtain ⟨π, hπ⟩ := lT t ht x hxK
    refine ⟨fun j τ => v t (π j) (τ.comp (x : Qb →+* Qb)), fun j => exists_conjugate_character_on_inertia hKL hxK hP hl
      (hψ t ht (π j)).1 (hψ t ht (π j)).2.1 (hψ t ht (π j)).2.2 (rα j) (hπ j), fun τ hτ => ?_⟩
    rw [map_perm π (fun j => v t j (τ.comp (x : Qb →+* Qb)))]
    exact (hv t ht _ hτ.smul).trans ((hw τ).1 x hxK)
  · obtain ⟨c', hc⟩ := hu.conj_ex
    have hsq := conj_sq hc
    have ci := conj_inv hc
    have x'K : c' * x ∈ Gal K := hK.1.two c' (hu.conj_mem hc) x hx (hK.1.cx c' hc) hxK
    obtain ⟨π, hπ⟩ := lT t ht (c' * x) x'K
    refine ⟨fun j τ => 2 * (e : ℤ) - v t (π j) (τ.comp (x : Qb →+* Qb)), fun j => exists_character_at_conjugate_place hK.1 hKL hx hP hl e
      (hψ t ht (π j)).1 (hψ t ht (π j)).2.1 (hψ t ht (π j)).2.2 (rα j) (fun g hg => ?_), fun τ hτ => ?_⟩
    · have gMt : g ∈ Gal Mt := GMt g ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩
      rw [pol_conj h hr polarization_condition hc j gMt]
      have m1 : c' * g * c' ∈ Ine ((c' * x) • t) ⊓ Gal L := by
        refine ⟨?_, ?_⟩
        · rw [mul_smul]; simpa [ci] using conj_mem_inertia_smul₁₀ (g := c') hg.1
        · simpa [ci] using conj_mem_gal_of_cm₃ h.fdL.1 (hu.conj_mem hc) hg.2
      rw [hπ j _ m1]
      congr 2
      have e2 : (c' * x)⁻¹ * (c' * g * c') * (c' * x) = x⁻¹ * (c'⁻¹ * c') * g * (c' * c') * x := by group
      rw [e2, hsq, inv_mul_cancel, mul_one, mul_one]
    · rw [map_perm π (fun j => 2 * (e : ℤ) - v t j (τ.comp (x : Qb →+* Qb)))]
      have := congrArg (Multiset.map fun a => 2 * (e : ℤ) - a) (hv t ht _ hτ.smul)
      rw [(hw τ).2 x hx hxK, Multiset.map_map, Multiset.map_map] at this
      refine this.trans ?_
      simp
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ}
structure WeightDataAtEll (e : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (ψ : Ideal Zb → Fin c → G → (Ol l)ˣ)
    (v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ) (w : LocalLiftingRing.HodgeTateWeightFamily l) : Prop where
  fd : Fd K
  cov : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)
  ch : ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ t j)) ∧
    PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ t j)) fun τ => {v t j τ}
  wt : ∀ t ∈ T, ∀ τ, PadicHodge.Ind τ t → (Finset.univ.val.map fun j => v t j τ) = w τ
  ok : IsConjugateSymmetricWeights K (2 * e) w
variable {e : ℕ} {K L M Mt L₂ : Fld} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ}
  {v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ} {w : LocalLiftingRing.HodgeTateWeightFamily l} {D : Set (Ideal Zb)} {σ : Fin c → G}
  {θ : G → (Ol l)ˣ}
theorem exists_heckeCharacter_principalSeries_spherical [NumberField M] (I : WeightDataAtEll e K T ψ v w) (d : Dat e K T ψ D L M Mt L₂ σ θ) (ι : Ql l ≃+* ℂ) :
    ∃ χ : Cusp M (Fin 1), IsUnitaryConjSelfDual χ ∧ PolarisedDeformation.IsAttachedIntegerExponent χ ι e (c1 θ) ∧
    (∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
      (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
        wD ι e w φ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}) ∧
      ((l : Zb) ∈ P → Sph χ P) := by
  obtain ⟨u, hu1, hu2⟩ := wt_ex d.har d.rep d.ell fun P hP hl =>
    alphaW d.har I.fd d.le d.rep d.pol I.cov I.ch I.wt I.ok d.ell d.lT hP hl
  obtain ⟨χ, a1, a2, a3, a4, -⟩ := PolarisedDeformation.K.ch l M ι e θ u d.har.fdM d.rep (fun s hs sn g hg => by
    have := d.pol s hs sn g hg
    rwa [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at this) fun P hP hl => (hu1 P hP hl).2
  refine ⟨χ, a1, a2, ⟨fun φ => ((e - u (ι.symm.toRingHom.comp φ) : ℤ) : ℂ), fun φ => ⟨?_, ?_⟩⟩,
    fun P hP => ⟨(a4 P hP).1, fun hl => ((a4 P hP).2 hl).2 (hu1 P hP hl).1⟩⟩
  · have := a3 (ι.symm.toRingHom.comp φ)
    rwa [show ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ from RingHom.ext fun x => by simp] at this
  · have := congrArg (Multiset.map fun a : ℤ => ((e - a : ℤ) : ℂ)) (hu2 (ι.symm.toRingHom.comp φ))
    rw [Multiset.map_map] at this
    exact this
theorem character_finitely_ramified (hLo : PolarisedDeformation.K.Lo) (I : WeightDataAtEll e K T ψ v w) (d : Dat e K T ψ D L M Mt L₂ σ θ) (ι : Ql l ≃+* ℂ) :
    (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧
      ∀ g ∈ Ine P ⊓ Gal M, g ∈ Gal N → θ g = 1 := by
  have := hu.nf d.har.fdM
  obtain ⟨χ, a1, ⟨-, B, hB⟩, -, a4⟩ := exists_heckeCharacter_principalSeries_spherical I d ι
  refine ⟨⟨B, fun P hP o g hg => c1_one.1 ((hB P hP o).2.1 g hg)⟩, fun P hP hl => ?_⟩
  obtain ⟨N, fN, gN, hN⟩ := ((hLo 1 M χ P one_pos d.har.fdM a1.1).2.2.2.2.2.2.2.1 _ ((a4 P hP).1 hl)).2.2.2
  refine ⟨N, fN, fun g h hh => gN.2 g (Gal_bot g) h hh, fun g hg gn => units_eq (ι.injective ?_)⟩
  simpa using hN _ (Multiset.mem_singleton_self _) g ⟨hg, gn⟩
theorem exists_auxiliaryInducedCharacterData [NumberField M] (hLo : PolarisedDeformation.K.Lo) (I : WeightDataAtEll e K T ψ v w) (d : Dat e K T ψ D L M Mt L₂ σ θ)
    (hD : IsSplitPlaceSetAwayFromEll l K D) (ι : Ql l ≃+* ℂ)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) :
    ∃ χ, AuxiliaryInducedCharacterData L M Mt L₂ σ ι e w D θ (ind d.har (c1_hom d.rep)) χ := by
  have h := d.har
  have hθ := c1_hom d.rep
  have fL := h.fdL.1.fd
  obtain ⟨χ, a1, a2, a3, a4⟩ := exists_heckeCharacter_principalSeries_spherical I d ι
  have rW := ind_rep h hθ (c1_cont d.rep)
  refine ⟨χ, a1, a2, ind_isInd h hθ, rW, ind_pol h hθ d.pol, fun s hs sn g hg => ?_, a3,
    fun P hP => (a4 P hP).1, fun P hP nD => ⟨?_, d.out P hP nD, fun hl g hg => ?_⟩, d.wild,
    fun P hP hl => ⟨d.ell P hP hl, ?_⟩⟩
  · have p := d.pol s hs sn g hg
    have u1 : θ g⁻¹ * θ g = 1 := by rw [← hθ _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one hθ]
    have yy : ((θ g⁻¹ : Ol l) : Ql l) * ((θ g : Ol l) : Ql l) = 1 := by
      simpa using congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) u1
    simp only [Matrix.trace_fin_one, c1_gen]
    linear_combination ((θ g⁻¹ : Ol l) : Ql l) * p -
      eps l g ^ (2 * e) * ((θ (s * g * s⁻¹) : Ol l) : Ql l) * yy
  · by_cases hl : (l : Zb) ∈ P
    · exact (a4 P hP).2 hl
    · have lo := hLo 1 M χ P one_pos h.fdM a1.1
      refine lo.2.2.2.1.2 ((lo.2.2.2.2.2.2.2.1 _ ((a4 P hP).1 hl)).2.2.1 _ ?_)
      rw [Multiset.replicate_one]
      exact Multiset.Rel.cons (fun g hg => by simp [unr P hP nD hl g hg]) Multiset.Rel.zero
  · have gM := d.out P hP nD hg
    rw [ind_diag h hθ gM]
    have one : ∀ j, θ ((σ j)⁻¹ * g * σ j) = 1 := fun j =>
      unr _ (WeilDeligneTheory.A.max_smul hP _) (fun z => nD (by
        simpa using hD.inv _ z (σ j) (Gal_anti (inf_le_left.trans d.le) (harrisFields_rep_mem_gal h j))))
        (fun z => hl (Same.nat (k := L) ⟨σ j, harrisFields_rep_mem_gal h j, by simp⟩ z)) _ (conj_mem_inertia_inf_gal₂ h j hg.1 gM)
    exact Units.ext (by simp [TensorProductLifting.dg, one])
  · obtain ⟨a, b1, b2⟩ := alphaW h I.fd d.le d.rep d.pol I.cov I.ch I.wt I.ok d.ell d.lT hP hl
    have eq : ∀ g ∈ loc L P, ind h hθ g = TensorProductLifting.dg (fun j x => θ ((σ j)⁻¹ * x * σ j)) g :=
      fun g hg => ind_diag h hθ (d.ell P hP hl hg)
    have cl := kf.deRham_diagonal_characters (at_of hP hl : LocalLiftingRing.At l L P) (fun j x => θ ((σ j)⁻¹ * x * σ j))
      (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun j => isCharacter_of_isRep₂ (b1 j).1.1.2.2.2)
    have iso : Iso (loc L P) (gen (TensorProductLifting.dg fun j x => θ ((σ j)⁻¹ * x * σ j))) (gen (ind h hθ)) :=
      ⟨1, fun g hg => by simp only [one_mul, inv_one, mul_one, gen, eq g hg]⟩
    exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fL le_rfl iso (cl.1.2 fun j => (b1 j).1),
      deRham_congr_weights₂ (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL le_rfl iso (cl.2 a fun j => (b1 j).2)) b2⟩
lemma auxiliaryInducedCharacterData_cast [NumberField M] {L₃ : Fld} (q : L₂ = L₃) {ι} {W : Rep c (Ol l)} {χ}
    (f : AuxiliaryInducedCharacterData L M Mt L₂ σ ι e w D θ W χ) : AuxiliaryInducedCharacterData L M Mt L₃ σ ι e w D θ W χ := q ▸ f
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
theorem killZ (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (ι : Ql l ≃+* ℂ) (b₀ : Bool) {e : ℕ} {T : Finset (Ideal Zb)}
    {ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : Bool → LocalLiftingRing.HodgeTateWeightFamily l} {D Z : Set (Ideal Zb)} {θ : Bool → G → (Ol l)ˣ}
    (I : ∀ b, WeightDataAtEll e K T (ψ b) (v b) (w b)) (d : ∀ b, Dat e K T (ψ b) D L M Mt L₂ σ (θ b))
    (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (dz : Disjoint D Z) (zM : ∀ P ∈ Z, loc L P ≤ Gal Mt)
    (uZ : ∀ P ∈ Z, ∀ b, ∀ g ∈ Ine P ⊓ Gal M, θ b g = 1) (rq : ∀ g, ru l (θ false g) = ru l (θ true g))
    {X : Fld} (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L) X) :
    ∃ L' Nb, FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧ LinearlyDisjointFromGalois L L' (X ⊔ Nb) ∧
      (∀ b, ∀ x ∈ Gal Nb, x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ b (g⁻¹ * x * g)) = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → b₀ = false → loc L P ≤ Gal L') ∧
      (∀ P ∈ D, loc L' P ≤ Gal Mt) ∧ (∀ P ∈ Z, Ine P ⊓ Gal L ≤ Gal L' ∧ loc L' P ≤ Gal Nb) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → b₀ = true → loc L' P ≤ Gal Nb) ∧
      ∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (M ⊔ L'), θ b g = 1 := by
  have h := (d true).har
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have fMt := (harrisFields_fd_top h).1.fd
  have r := fun b => character_finitely_ramified hLo (I b) (d b) ι
  choose B hB using fun b => (r b).1
  obtain ⟨BD, hBD⟩ := hD.fin
  obtain ⟨BZ, hBZ⟩ := hZ.fin
  have kk : Gal (kp L) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono (d true).le)
  let B' := B true ∪ B false ∪ BD ∪ {l} ∪ BZ
  choose N₁ f1 n1 using fun b => exists_normal_field_killing_ramification fM (c1_hom (d b).rep) B' (r b).2
  have := f1 true
  have := f1 false
  obtain ⟨Ns, fs, ls, ns⟩ := exists_normal (N₁ true ⊔ N₁ false ⊔ Mt)
  have ls' : ∀ b, N₁ b ≤ Ns := fun b => by
    cases b
    exacts [(le_sup_right.trans le_sup_left).trans ls, (le_sup_left.trans le_sup_left).trans ls]
  obtain ⟨Nb, fb, nb⟩ := nbar_ex h (d true).rep
  have nbn : ∀ g ∈ Gal (kp L), ∀ x ∈ Gal Nb, g * x * g⁻¹ ∈ Gal Nb := fun g hg x hx =>
    (nb _).2 ⟨h.nor g hg x ((nb x).1 hx).1, fun g' hg' => by
      simpa [mul_assoc] using ((nb x).1 hx).2 _ (mul_mem (inv_mem hg) hg')⟩
  let N : Ideal Zb → Fld := fun P => if (l : Zb) ∈ P then (if b₀ = true then Nb else L) else
    if P ∈ Z then Nb else Ns
  obtain ⟨L', a1, a2, a3, a4, a5⟩ := exists_disjoint_field_with_local_groups hFl h.fdL (X := X ⊔ Nb) inferInstance
    ⟨gX.1.trans le_sup_left, fun g hg x hx => mem_Gal_sup.2
      ⟨gX.2 g hg x (Gal_sup_le_left hx), nbn g hg x (Gal_sup_le_right hx)⟩⟩ B' N
    (fun P => by
      have : N P = L ∨ N P = Nb ∨ N P = Ns := by simp only [N]; split_ifs <;> simp
      rcases this with q | q | q <;> rw [q] <;> assumption)
    (fun P g hg x => by
      simp only [N]; split_ifs
      exacts [nbn g hg x, conj_mem_gal_of_cm₃ h.fdL.1 hg, nbn g hg x, ns g x])
    (fun P g hg => by
      have : (l : Zb) ∈ g • P ↔ (l : Zb) ∈ P :=
        ⟨Same.nat (Same.symm ⟨g, hg, rfl⟩), Same.nat ⟨g, hg, rfl⟩⟩
      have z : g • P ∈ Z ↔ P ∈ Z :=
        ⟨fun q => by simpa using hZ.inv _ q _ (inv_mem (kk hg)), fun q => hZ.inv _ q _ (kk hg)⟩
      simp only [N, this, z])
  have oZ : ∀ P ∈ Z, ¬ Off B' P := fun P hP o => hBZ P hP fun p q => o p (by simp [B', q])
  have NZ : ∀ P ∈ Z, N P = Nb := fun P hP => by simp [N, hP, hZ.ne P hP]
  have oD : ∀ P ∈ D, ¬ Off B' P := fun P hP o => hBD P hP fun p q => o p (by simp [B', q])
  have ol : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B' P := fun P hP o => o l (by simp [B']) Fact.out hP
  refine ⟨L', Nb, a1, a2, disj_mono a3 le_sup_left, a4, fun b x hx => ⟨((nb x).1 hx).1, fun g hg => ?_⟩,
    fun P p1 p2 p3 x hx => ?_, fun P hP x hx => ?_, fun P hP => ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun P p1 p2 p3 x hx => ?_, fun b P hP nl x hx => ?_⟩
  · have := ((nb x).1 hx).2 g hg
    cases b
    · rw [rq, this]
    · exact this
  · refine ((a5 P p1 (ol P p2) x).2 ⟨hx, ?_⟩).2
    have : N P = L := by simp [N, p2, p3]
    rw [this]; exact hx.2
  · have := ((a5 P (hD.max P hP) (oD P hP) x).1 hx).2
    simp only [N, if_neg (hD.ne P hP), if_neg (Set.disjoint_left.1 dz hP)] at this
    exact Gal_anti (le_sup_right.trans ls) this
  · have xl : x ∈ loc L P := mem_local_of_mem_inertia₂ hx.1 hx.2
    refine ((a5 P (hZ.max P hP) (oZ P hP) x).2 ⟨xl, ?_⟩).2
    rw [NZ P hP, nb]
    refine ⟨zM P hP xl, fun g hg => ?_⟩
    rw [uZ (g⁻¹ • P) (hZ.inv _ hP _ (inv_mem (kk hg))) true _ ⟨by simpa using conj_mem_inertia_smul₁₀ (g := g⁻¹) hx.1,
      Gal_anti (harrisFields_inducing_le_top h) (by simpa using h.nor _ (inv_mem hg) x (zM P hP xl))⟩, map_one]
  · rw [← NZ P hP]; exact ((a5 P (hZ.max P hP) (oZ P hP) x).1 hx).2
  · have : N P = Nb := by simp [N, p2, p3]
    rw [← this]; exact ((a5 P p1 (ol P p2) x).1 hx).2
  · have xM : x ∈ Ine P ⊓ Gal M := ⟨hx.1, Gal_sup_le_left hx.2⟩
    by_cases z : P ∈ Z
    · exact uZ P z b x xM
    by_cases o : Off B' P
    · exact hB b P hP (fun p q => o p (by cases b <;> simp [B', q])) x xM
    · have := ((a5 P hP o x).1 (mem_local_of_mem_inertia₂ hx.1 (Gal_sup_le_right hx.2))).2
      simp only [N, if_neg nl, if_neg z] at this
      exact n1 b Ns (ls' b) ns P hP nl o x xM this
end
end AutomorphyLifting.X.AbelianExtensionSplitPrimes
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X.AbelianExtensionSplitPrimes
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.hf hiding alpha_deRham not_dvd_card_residualInducedHom_range chi_ex harrisFields_conj_mem_inertia Dat fil_of gen_mul harrisFields_inv_mul_mem_iff harrisFields_intermediate_le_top₂ harrisFields_base_le_intermediate₂ harrisFields_inducing_le_top₂ harrisFields_gal_top_le_gal_base₂ harrisFields_exists_coset_perm₂ exists_harrisFields_sup harrisFields_rep_mem_gal₂ ind indA_mul indA_one ind_diag ind_diag_val residualInducedHom₂ residualInducedHom_range_finite residualInducedHom_range₂ ind_gen ind_hom ind_isInd ind_pol ind_pol_conj ind_rep ind_sep ind_tr ind_val WeightDataAtEll₂ placeRepresentatives_cov placeRepresentatives_inj placeRepresentatives_lT nbar_ex relIndex_local_of_isNonsplitIn inertia_mem_gal_top_of_isNonsplitIn pol_conj pow_mem ram_ex red_diag red_eq red_one theta_ex oddStep_reflTransGen_sup exists_wildCharacter_of_isNonsplitIn wild_of wt_ex θ_conj
open AutomorphyLifting.E AutomorphyLifting.E.HarrisInducedRep

theorem _root_.AutomorphyLifting.X.abelianExtensionSplitOverPrimes_holds : AutomorphyLifting.X.AbelianExtensionSplitOverPrimes := abelianExtensionSplitOverPrimes_holds₂

theorem _root_.AutomorphyLifting.X.existsAuxiliaryInducedCharacter_of_split (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) (hF : AutomorphyLifting.X.AbelianExtensionSplitOverPrimes) : AutomorphyLifting.X.ExistsAuxiliaryInducedCharacter := by
  intro l c e _ b₀ K X ι Z T w v ψ oc hZ ok lc hK fX gX rT cov sT wt hψ
  have fK := hK.1.fd
  have nK := hu.nf hK
  obtain ⟨B, hB⟩ := hZ.fin
  obtain ⟨D, M, σ, hD, nD, aD', d3, h, ell', out⟩ := hF l c K X B oc hK fX gX
  have aD := fun P hP => (aD' P hP).2
  have ell := fun P hP hl => ell' P hP (.inl hl)
  have zM : ∀ P ∈ Z, loc K P ≤ Gal M := fun P hP => ell' P (hZ.max P hP) (.inr (hB P hP))
  have dz : Disjoint D Z := Set.disjoint_left.2 fun P a b => hB P b (aD' P a).1
  have h0 : IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  have ns : ∀ P ∈ D, IsNonsplitIn K M K σ P := fun P hP => ⟨inf_le_right, fun j => by
    obtain ⟨g, hg, hm⟩ := (aD P hP).2.2 j
    exact ⟨g, mem_local_of_mem_inertia₂ hg (Gal_sup_le_left ((aD P hP).2.1 (Ine_le_Dec P hg))), hm⟩⟩
  have hp : ∀ P ∈ D, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime c := fun P hP => by
    have := hD.max P hP
    obtain ⟨p, pp, pP⟩ := exists_prime_under P
    refine ⟨p, pp, pP, (Nat.Prime.coprime_iff_not_dvd pp).2 fun q => (aD P hP).1 ?_⟩
    obtain ⟨k, rfl⟩ := q
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ pP
  have I : ∀ b, WeightDataAtEll e K T (ψ b) (v b) (w b) := fun b =>
    ⟨hK, cov, fun t ht j => ⟨(hψ b t ht j).1, (hψ b t ht j).2.1, (hψ b t ht j).2.2.1⟩, wt b, ok b⟩
  obtain ⟨θ, d, -, uZ, rq⟩ := theta_ex e h hK le_rfl hD hZ dz rT cov sT hψ ell out ns hp
  have fMt := (harrisFields_fd_top h).1.fd
  obtain ⟨L', Nb, tw', fd', e1, e2, nb, k1, k2, kZ, k3, k4⟩ := killZ hFl hLo ι b₀ I d hD hZ dz zM uZ rq
    (X := X ⊔ M) inferInstance ⟨(inf_le_left.trans h.le).trans le_sup_right, fun g hg x hx =>
      mem_Gal_sup.2 ⟨gX.2 g hg x (Gal_sup_le_left hx), h.nor g hg x (Gal_sup_le_right hx)⟩⟩
  have le' := hu.le_of_fieldTower₂ tw'
  have e3 := disj_mono e2 le_sup_left
  obtain ⟨σ', h', hσ⟩ := exists_harrisFieldsEveryRank_sup h fd' le' (disj_mono e3 le_sup_right)
  have lT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t := fun t ht =>
    ⟨rT.1 t ht, (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)⟩
  have d' := fun b => dat_sup_empty_everyRank h' le' hσ k2 lT (d b)
  have nM := hu.nf h'.fdM
  choose χ hχ using fun b => exists_auxiliaryInducedCharacterData hLo (I b) (d' b) h0 ι fun P hP _ => k4 b P hP
  have dM : LinearlyDisjointFromGalois K (M ⊔ L') X := fun g hg => by
    obtain ⟨x, hx, m1⟩ := d3 g hg
    obtain ⟨y, hy, m2⟩ := e3 x (harrisFields_gal_top_le_gal_base h hx)
    refine ⟨y, mem_Gal_sup.2 ⟨by simpa using mul_mem hx (inv_mem (Gal_sup_le_right m2)), hy⟩, ?_⟩
    simpa [mul_assoc] using mul_mem (Gal_sup_le_left m2) m1
  have E : K ⊔ L' = L' := sup_eq_right.2 le'
  refine ⟨L', M ⊔ L', nM, σ', θ, fun b => ind (d' b).har (c1_hom (d' b).rep), χ,
    tw', disj_mono e1 le_sup_left, disj_mono e3 le_sup_left, dM,
    harrisFieldsEveryRank_congr E h',
    fun P hP => ⟨(kZ P hP).1, fun g hg => mem_Gal_sup.2 ⟨(nb true g ((kZ P hP).2 hg)).1, hg.2⟩, fun b g hg =>
      red_one _ _ (mem_Gal_sup.2 ⟨(nb true g ((kZ P hP).2 hg)).1, hg.2⟩) fun j =>
        (nb b g ((kZ P hP).2 hg)).2 _ (Gal_anti (inf_le_left.trans le') (hσ j).1)⟩,
    fun hb P hP hl => k1 P hP hl hb,
    fun hb P hP hl b g hg => red_one _ _ ((d' true).ell P hP hl hg) fun j =>
      (nb b g (k3 P hP hl hb hg)).2 _ (Gal_anti (inf_le_left.trans le') (hσ j).1),
    fun g hg => red_eq _ _ _ rq hg, fun b => ⟨auxiliaryInducedCharacterData_cast E (hχ b), ?_,
      ⟨(residualInducedHom (d' b).har (c1_hom (d' b).rep)).range, finite_range_residualInducedHom _ _ (c1_cont (d' b).rep),
        not_dvd_card_range_residualInducedHom _ _ (c1_cont (d' b).rep) rfl lc, fun g hg => ⟨⟨g, hg⟩, rfl⟩⟩, fun P hP s hs => ?_⟩⟩
  · obtain ⟨P, hP⟩ := nD
    exact irr_up h (c1_hom (d b).rep) _ _ hσ (hD.ne P hP) ((d b).wild P hP)
      (fun x hx => Gal_sup_le_right ((aD P hP).2.1 (Ine_le_Dec P hx))) (nb b)
      (disj_mono e2 (sup_le_sup_right le_sup_left _)) fun x hx => dM x (Gal_anti le' hx)
  · obtain ⟨π, hπ⟩ := (d' b).lT P hP s hs
    exact ⟨fun j x => θ b ((σ' j)⁻¹ * x * σ' j), π, fun g hg => ind_diag _ _ ((d' b).ell _
      (WeilDeligneTheory.A.max_smul (lT P hP).1 s) (Same.nat ⟨s, hs, rfl⟩ (lT P hP).2) hg), hπ⟩


end AutomorphyLifting.X.AbelianExtensionSplitPrimes

end
end
