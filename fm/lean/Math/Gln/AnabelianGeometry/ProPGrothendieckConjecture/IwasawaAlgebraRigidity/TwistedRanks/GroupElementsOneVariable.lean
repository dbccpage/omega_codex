import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.TorsionPointsContinuous
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.MatrixAction.Level

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open MvPowerSeries IsLocalRing Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
theorem mem_maximalIdeal_iff_norm_constantCoeff_lt_one {a : IwasawaAlgebra₂ p r} : a ∈ maximalIdeal (IwasawaAlgebra₂ p r) ↔ ‖constantCoeff a‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, ← PadicInt.mem_nonunits, mem_nonunits_iff]
theorem mem_maximalIdeal_iff_isTopologicallyNilpotent {a : IwasawaAlgebra₂ p r} : a ∈ maximalIdeal (IwasawaAlgebra₂ p r) ↔ IsTopologicallyNilpotent a := by
  have := IR.isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  exact mem_maximalIdeal_iff_norm_constantCoeff_lt_one.trans ((LinearTopology.isTopologicallyNilpotent_iff_constantCoeff a).trans tendsto_pow_atTop_nhds_zero_iff_norm_lt_one).symm
theorem iwasawaAlgebra_uniqueFactorizationMonoid : UniqueFactorizationMonoid (IwasawaAlgebra₂ p 1) :=
  (renameEquiv ℤ_[p] (Equiv.equivPUnit (Fin 1))).toMulEquiv.symm.uniqueFactorizationMonoid (inferInstanceAs (UniqueFactorizationMonoid (PowerSeries ℤ_[p])))
theorem iwasawaAlgebra_isNoetherianRing : IsNoetherianRing (IwasawaAlgebra₂ p 1) :=
  isNoetherianRing_of_ringEquiv (PowerSeries ℤ_[p]) (renameEquiv ℤ_[p] (Equiv.equivPUnit (Fin 1))).toRingEquiv.symm
theorem map_mem_maximalIdeal_of_continuous {ρ : IwasawaAlgebra₂ p r →+* IwasawaAlgebra₂ p 1} (c : Continuous ρ) {a} (h : a ∈ maximalIdeal _) : ρ a ∈ maximalIdeal _ := mem_maximalIdeal_iff_isTopologicallyNilpotent.2 ((mem_maximalIdeal_iff_isTopologicallyNilpotent.1 h).map c)
theorem continuous_semilinear_comp {G O : Type} [TopologicalSpace G] [AddCommGroup O] [Module (IwasawaAlgebra₂ p r) O] {φ : G → O} (h : ∀ k, IsLocallyConstant fun u => (maximalIdeal (IwasawaAlgebra₂ p r) ^ k • ⊤ : Submodule (IwasawaAlgebra₂ p r) O).mkQ (φ u))
    {ρ : IwasawaAlgebra₂ p r →+* IwasawaAlgebra₂ p 1} (c : Continuous ρ) (g : O →ₛₗ[ρ] IwasawaAlgebra₂ p 1) : Continuous fun u => g (φ u) := by
  have := IR.isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  have := iwasawaAlgebra_isNoetherianRing (p := p)
  refine continuous_iff_continuousAt.2 fun u => tendsto_sub_nhds_zero_iff.1 (IsLinearTopology.hasBasis_ideal.tendsto_right_iff.2 fun I hI => ?_)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal (IwasawaAlgebra₂ p 1)) (J := I) (fun a b => ((mem_maximalIdeal_iff_isTopologicallyNilpotent.1 b).eventually hI).exists) (IsNoetherian.noetherian _)
  filter_upwards [(h k).eventually_eq u] with y e
  rw [← map_sub]
  refine Submodule.smul_induction_on ((Submodule.Quotient.eq _).1 e) (fun a b x _ => ?_) fun x y a b => by rw [map_add]; exact I.add_mem a b
  rw [map_smulₛₗ]
  exact I.mul_mem_right _ (hk (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun _ => map_mem_maximalIdeal_of_continuous c) k (Ideal.map_pow ρ _ k ▸ Ideal.mem_map_of_mem ρ b)))
def groupLikeOneVariable (a : ℤ_[p]) : IwasawaAlgebra₂ p 1 := bn fun _ => a
theorem groupLikeOneVariable_add (a b : ℤ_[p]) : groupLikeOneVariable (a + b) = groupLikeOneVariable a * groupLikeOneVariable b := binomialSeries_pi_add _ _
theorem groupLikeOneVariable_natCast (n : ℕ) : groupLikeOneVariable (n : ℤ_[p]) = (1 + X 0) ^ n := (binomialSeries_pi_natCast fun _ => n).trans (by simp)
theorem groupLikeOneVariable_natCast_mul (n : ℕ) (a : ℤ_[p]) : groupLikeOneVariable ((n : ℤ_[p]) * a) = groupLikeOneVariable a ^ n := by
  induction n with
  | zero => simpa using groupLikeOneVariable_natCast (p := p) 0
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, groupLikeOneVariable_add, ih, pow_succ]
theorem continuous_groupLikeOneVariable : Continuous (groupLikeOneVariable (p := p)) := continuous_binomialSeries_pi.comp (by fun_prop)
theorem constantCoeff_groupLikeOneVariable (a : ℤ_[p]) : constantCoeff (groupLikeOneVariable a) = 1 := constantCoeff_binomialSeries_pi _
theorem isUniversalCharacterCocycle_groupLikeOneVariable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (κ : G →ₜ* Multiplicative ℤ_[p]) : IsUniversalCharacterCocycle (fun u (_ : Fin 1) => (κ u).toAdd) fun u => groupLikeOneVariable (κ u).toAdd - 1 := by
  refine ⟨fun u v => by dsimp only; rw [map_mul, toAdd_mul, groupLikeOneVariable_add, smul_eq_mul, groupLikeOneVariable]; ring, fun k => (IsLocallyConstant.iff_exists_open _).2 fun u => ⟨(u⁻¹ * ·) ⁻¹' padicLayerSubgroup κ k, (nz_Ho k).preimage (by fun_prop), by simp, fun v a => ?_⟩⟩
  obtain ⟨c, hc⟩ := nz_H.1 a
  have := SModEq.pow_pow_add_one (p := p) (I := maximalIdeal (IwasawaAlgebra₂ p 1)) (mem_maximalIdeal_iff_norm_constantCoeff_lt_one.2 (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))) (x := groupLikeOneVariable c) (y := 1) (SModEq.sub_mem.2 (mem_maximalIdeal_iff_norm_constantCoeff_lt_one.2 (by simp [constantCoeff_groupLikeOneVariable]))) k
  refine (Submodule.Quotient.eq _).2 ?_
  dsimp only at hc ⊢
  rw [← mul_inv_cancel_left u v, map_mul, toAdd_mul, hc, ← Nat.cast_pow, groupLikeOneVariable_add, groupLikeOneVariable_natCast_mul, smul_eq_mul, Ideal.mul_top]
  convert Ideal.mul_mem_left _ (groupLikeOneVariable (κ u).toAdd) (Ideal.pow_le_pow_right k.le_succ (SModEq.sub_mem.1 this)) using 1
  ring
theorem exists_prime_dvd_iff_map_eq_zero {ε : IwasawaAlgebra₂ p 1 →+* ℤ_[p]} (c : Continuous ε) (h : ∀ a, ε (C a) = a) : ∃ π, Prime π ∧ ∀ a, π ∣ a ↔ ε a = 0 := by
  have a g : X 0 - C (ε (X 0)) ∣ g - C (ε g) := by
    refine WithPiTopology.denseRange_toMvPowerSeries.induction_on g ((isClosed_setOf_dvd_iwasawaAlgebra _).preimage (f := fun g => g - C (ε g)) (continuous_id.sub (WithPiTopology.continuous_C.comp c))) fun F => ?_
    induction F using MvPolynomial.induction_on with
    | C a => simp [h]
    | add a b ha hb => rw [MvPolynomial.coe_add, map_add, map_add, add_sub_add_comm]; exact ha.add hb
    | mul_X a j ha =>
      rw [MvPolynomial.coe_mul, map_mul, map_mul, MvPolynomial.coe_X, Subsingleton.elim j 0]
      convert (ha.mul_right (X 0)).add (dvd_rfl.mul_left (C (ε a))) using 1
      ring
  have b g : X 0 - C (ε (X 0)) ∣ g ↔ ε g = 0 := ⟨fun ⟨y, hy⟩ => by rw [hy, map_mul, map_sub, h, sub_self, zero_mul], fun h => by simpa [h] using a g⟩
  refine ⟨_, ⟨fun z => ?_, fun z => by simpa using (b 1).1 z.dvd, fun x y => by simp only [b, map_mul]; exact mul_eq_zero.1⟩, b⟩
  simpa [coeff_C] using congrArg (coeff (Finsupp.single 0 1)) z
theorem exists_continuous_eval_of_isTopologicallyNilpotent {S : Type} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S] {φ : ℤ_[p] →+* S} (c : Continuous φ)
    (b : Fin r → S) (h : ∀ i, IsTopologicallyNilpotent (b i)) : ∃ ρ : IwasawaAlgebra₂ p r →+* S, Continuous ρ ∧ (∀ a, ρ (C a) = φ a) ∧ ∀ i, ρ (X i) = b i := by
  have hb : HasEval b := ⟨h, by simp [Filter.cofinite_eq_bot]⟩
  exact ⟨eval₂Hom c hb, coe_eval₂Hom c hb ▸ continuous_eval₂ c hb, fun a => by rw [coe_eval₂Hom, eval₂_C], fun i => by rw [coe_eval₂Hom, eval₂_X]⟩
theorem eq_character_of_eq_pow_on_nat {G S : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Monoid S] [TopologicalSpace S] [T2Space S] {κ : G →ₜ* Multiplicative ℤ_[p]} {g : G} (hg : κ g = ofAdd 1) {F : ℤ_[p] → S} (c : Continuous F)
    {η : G →* S} (d : Continuous η) (k : ∀ u, κ u = 1 → η u = 1) (h : ∀ n : ℕ, F n = η g ^ n) (u : G) : F (κ u).toAdd = η u := by
  have e : Continuous fun u => (κ u).toAdd := continuous_toAdd.comp κ.continuous
  obtain ⟨v, a, b⟩ := PadicInt.denseRange_natCast.induction_on (p := (· ∈ (fun u => (κ u).toAdd) '' {y | F (κ y).toAdd = η y})) (κ u).toAdd ((isClosed_eq (c.comp e) d).isCompact.image e).isClosed fun n => ⟨g ^ n, by simp [hg, h], by simp [hg]⟩
  dsimp only at b
  rw [← b, ← mul_inv_cancel_left v u, map_mul η, k (v⁻¹ * u) (by rw [map_mul, map_inv, toAdd.injective b, inv_mul_cancel]), mul_one]
  exact a
def padicIntToPadicComplex₂ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
theorem padicIntToPadicComplex_apply (c : ℤ_[p]) : padicIntToPadicComplex₂ c = algebraMap ℚ_[p] ℂ_[p] c := rfl
theorem padicIntToPadicComplex_injective₂ : Function.Injective (padicIntToPadicComplex₂ (p := p)) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem continuous_padicIntToPadicComplex₂ : Continuous (padicIntToPadicComplex₂ (p := p)) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
def trivialTorsionPoint : IwasawaAlgebra₂ p r →+* ℂ_[p] := padicIntToPadicComplex₂.comp constantCoeff
theorem trivialTorsionPoint_mem : trivialTorsionPoint ∈ FiniteOrderPoints₂ p r := ⟨fun c => by simp [trivialTorsionPoint, padicIntToPadicComplex_apply], 0, by simp [trivialTorsionPoint]⟩
def hasFiniteLayerImage (q : ℕ) [NeZero q] (f : IwasawaAlgebra₂ p 1) (a : ZMod q → ℤ_[p]) : Prop := ∀ e ∈ FiniteOrderPoints₂ p 1, e (1 + X 0) ^ q = 1 → e f = ∑ t, padicIntToPadicComplex₂ (a t) * e (1 + X 0) ^ t.val
theorem exists_hasFiniteLayerImage (q : ℕ) [NeZero q] (f : IwasawaAlgebra₂ p 1) : ∃ a, hasFiniteLayerImage q f a := by
  obtain ⟨a, h, rfl⟩ := exists_division_by_one_add_X_pow_sub_one _ (NeZero.pos q) f
  refine ⟨fun t => a fun _ => ⟨t.val, t.val_lt⟩, fun e t z => ?_⟩
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, map_add e (∑ _, _), map_sum, map_mul, map_pow, map_sub, z, map_one, sub_self, mul_zero, add_zero, t.1, ← padicIntToPadicComplex_apply]
  let ε : ZMod q ≃ (Fin 1 → Fin q) := ⟨fun t _ => ⟨t.val, t.val_lt⟩, fun g => (g 0).1, fun t => by simp, fun g => by
    ext i; simp [Subsingleton.elim i 0, ZMod.val_cast_of_lt (g 0).2]⟩
  exact (ε.sum_comp fun g => padicIntToPadicComplex₂ (a g) * e (1 + X 0) ^ (g 0).1).symm
theorem hasFiniteLayerImage_unique (j : ℕ) [NeZero (p ^ j)] {f : IwasawaAlgebra₂ p 1} {a b} (h : hasFiniteLayerImage (p ^ j) f a) (h' : hasFiniteLayerImage (p ^ j) f b) : a = b := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ j)
  have := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (f := ∑ t, Polynomial.monomial t.val (padicIntToPadicComplex₂ (a t - b t))) (Polynomial.nthRootsFinset (p ^ j) 1) (by
    rw [hζ.card_nthRootsFinset]
    exact Polynomial.mem_degreeLT.1 (sum_mem fun t _ => Polynomial.mem_degreeLT.2 ((Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 t.val_lt)))) fun z hz => by
    have z1 := (Polynomial.mem_nthRootsFinset (NeZero.pos _) _).1 hz
    obtain ⟨e, t, k, -⟩ := existsUnique_isFiniteOrderPoint (fun _ : Fin 1 => z) j (funext fun _ => z1)
    have := (h e (mem_torsionPoints_of_isFiniteOrderPoint t) (by rw [k, z1])).symm.trans (h' e (mem_torsionPoints_of_isFiniteOrderPoint t) (by rw [k, z1]))
    rw [k] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sub padicIntToPadicComplex₂, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  funext t
  have := congrArg (Polynomial.coeff · t.val) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, (ZMod.val_injective _).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, Polynomial.coeff_zero] at this
  exact sub_eq_zero.1 (padicIntToPadicComplex_injective₂ (this.trans (map_zero _).symm))
theorem isClosed_hasFiniteLayerImage (q : ℕ) [NeZero q] : IsClosed {z : IwasawaAlgebra₂ p 1 × (ZMod q → ℤ_[p]) | hasFiniteLayerImage q z.1 z.2} := by
  simp only [hasFiniteLayerImage, Set.ofPred_forall]
  exact isClosed_iInter fun e => isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq ((continuous_of_mem_torsionPoints t).comp continuous_fst)
    (continuous_finsetSum _ fun t _ => (continuous_padicIntToPadicComplex₂.comp ((continuous_apply t).comp continuous_snd)).mul continuous_const)
theorem exists_continuous_finite_layer_coefficients (j : ℕ) : ∃ E : IwasawaAlgebra₂ p 1 → ZMod (p ^ j) → ℤ_[p], Continuous E ∧ (∀ a, ∑ᶠ t, E a t = constantCoeff a) ∧ ∀ a b c v t, E (a + C c * groupLikeOneVariable v * b) t = E a t + c * E b (t - PadicInt.toZModPow j v) := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.out.pos j).ne'⟩
  choose E hE using exists_hasFiniteLayerImage (p := p) (p ^ j)
  refine ⟨E, continuous_iff_isClosed.2 fun s hs => ?_, fun a => padicIntToPadicComplex_injective₂ ?_, fun a b c v => congrFun (hasFiniteLayerImage_unique j (hE _) fun e t z => ?_)⟩
  · convert isClosedMap_fst_of_compactSpace _ ((isClosed_hasFiniteLayerImage _).inter (hs.preimage continuous_snd))
    exact Set.ext fun f => ⟨fun h => ⟨(f, E f), ⟨hE f, h⟩, rfl⟩, fun ⟨z, h, e⟩ => by rw [Set.mem_preimage, ← e, hasFiniteLayerImage_unique j (hE _) h.1]; exact h.2⟩
  · have := hE a trivialTorsionPoint trivialTorsionPoint_mem (by simp [trivialTorsionPoint])
    rw [finsum_eq_sum_of_fintype, map_sum]
    simpa [trivialTorsionPoint] using this.symm
  · obtain ⟨w, hw⟩ : (p : ℤ_[p]) ^ j ∣ v - (PadicInt.toZModPow j v).val := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have : e (groupLikeOneVariable v) = e (1 + X 0) ^ (PadicInt.toZModPow j v).val := by
      rw [← map_pow, ← groupLikeOneVariable_natCast]
      conv_lhs => rw [eq_add_of_sub_eq hw, ← Nat.cast_pow, groupLikeOneVariable_add, groupLikeOneVariable_natCast_mul, map_mul, map_pow, groupLikeOneVariable, eval_bn_pow_eq_one (continuous_of_mem_torsionPoints t) (fun i => Subsingleton.elim 0 i ▸ z), one_mul]
    rw [map_add, map_mul, map_mul, hE a e t z, hE b e t z, this, t.1, ← padicIntToPadicComplex_apply, Finset.mul_sum]
    simp only [map_add padicIntToPadicComplex₂, map_mul, add_mul, Finset.sum_add_distrib]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addRight (PadicInt.toZModPow j v)) _ _ fun s => ?_)
    rw [Equiv.coe_addRight, add_sub_cancel_right, ZMod.val_add, ← pow_eq_pow_mod _ z, pow_add]
    ring
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
