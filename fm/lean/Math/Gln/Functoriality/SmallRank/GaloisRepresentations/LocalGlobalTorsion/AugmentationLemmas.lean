import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.DegreeShiftingStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.FrobeniusDensityDiscreteLogarithms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial

noncomputable section
namespace LocalGlobalTorsion.T.TameTorsionLemmas

theorem mem_tors {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : R) (x : M) :
    x ∈ (⨆ n : ℕ, Submodule.torsionBy R M (f ^ n)) ↔ ∃ n : ℕ, f ^ n • x = 0 := by
  rw [Submodule.mem_iSup_of_directed]
  · simp only [Submodule.mem_torsionBy_iff]
  · refine Monotone.directed_le fun m n h y hy => ?_
    rw [Submodule.mem_torsionBy_iff] at hy ⊢
    rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hy, smul_zero]

theorem mem_primaryPart_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (𝔪 : Ideal R) (x : M) :
    x ∈ DerivedPatching.PrimaryPart 𝔪 M ↔ ∀ f ∈ 𝔪, ∃ n : ℕ, f ^ n • x = 0 := by
  simp only [DerivedPatching.PrimaryPart, Submodule.mem_iInf, mem_tors]

theorem primaryPart_ne_bot_of_equiv {R R' M M' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] (ψ : R →+* R') (e : M ≃+ M') (he : ∀ (f : R) x, e (f • x) = ψ f • e x)
    {𝔪 : Ideal R} {𝔪' : Ideal R'} (h𝔪 : ∀ f ∈ 𝔪, ψ f ∈ 𝔪') (hne : DerivedPatching.PrimaryPart 𝔪' M' ≠ ⊥) : DerivedPatching.PrimaryPart 𝔪 M ≠ ⊥ := by
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine (Submodule.ne_bot_iff _).2 ⟨e.symm y, (mem_primaryPart_iff _ _).2 fun f hf => ?_, fun h => y0 ?_⟩
  · obtain ⟨n, hn⟩ := (mem_primaryPart_iff _ _).1 hy _ (h𝔪 f hf)
    refine ⟨n, e.injective ?_⟩
    rw [he, map_pow, map_zero, AddEquiv.apply_symm_apply, hn]
  · simpa using congrArg e h

section
variable {F : Fld} [NumberField F] [IsCMField F]
theorem primaryCohomologyAnnihilator_ne_top {S : Type} [CommRing S] {Y Yu B : Finset (TameTaylorWilesSystems.Pl F)} {c : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → S}
    {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} (Z : DerivedPatching.PGL2IwahoriSystem S Y c (opI Yu B) ϖ) (𝔪 : Ideal (MvPolynomial (opI Yu B) S))
    (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) (h : DerivedPatching.PrimaryPart 𝔪 (Z.H N j) ≠ ⊥) : primaryCohomologyAnnihilator Z 𝔪 N ≠ ⊤ := by
  intro ht
  apply h
  have h1 : (1 : MvPolynomial _ S) ∈ primaryCohomologyAnnihilator Z 𝔪 N := ht ▸ Submodule.mem_top
  have h2 := Ideal.mem_comap.1 ((Submodule.mem_iInf _).1 h1 j)
  have h3 : (1 : MvPolynomial (opI Yu B) S) ∈ Module.annihilator (MvPolynomial (opI Yu B) S)
      (DerivedPatching.PrimaryPart 𝔪 (Z.H N j)) := by convert h2 using 1; exact (map_one _).symm
  rw [Module.mem_annihilator] at h3
  rw [eq_bot_iff]
  intro x hx
  have := h3 ⟨x, hx⟩
  rw [one_smul] at this
  simpa using congrArg Subtype.val this
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem aug_alg (N : ℕ) (o : OE E) : PolarisedDeformation.aug E 0 N (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) o) = o :=
  (PolarisedDeformation.aug E 0 N).commutes o

theorem alg_aug (N : ℕ) (f : PolarisedDeformation.DiamondGroupRing E 0 N) : algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (PolarisedDeformation.aug E 0 N f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m r =>
    rw [Subsingleton.elim m 0]
    simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.coe_algebraMap]

def trivialGroupRingAugEquiv (N : ℕ) : PolarisedDeformation.DiamondGroupRing E 0 N ≃+* OE E where
  toFun := PolarisedDeformation.aug E 0 N
  invFun := algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N)
  left_inv := alg_aug N
  right_inv := aug_alg N
  map_mul' := map_mul _
  map_add' := map_add _

theorem map_trivialGroupRingAugEquiv_lamS (N : ℕ) : (DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 N) ^ 1).map (trivialGroupRingAugEquiv N) = DerivedPatching.maximalIdealExtension₂ E (OE E) := by
  rw [pow_one, DerivedPatching.maximalIdealExtension₂, DerivedPatching.maximalIdealExtension₂, Ideal.map_span]
  congr 1
  ext s
  constructor
  · rintro ⟨t, ⟨o, ho, rfl⟩, rfl⟩
    exact ⟨o, ho, by show PolarisedDeformation.aug E 0 N _ = _; rw [aug_alg]; rfl⟩
  · rintro ⟨o, ho, hs⟩
    exact ⟨algebraMap _ _ o, ⟨o, ho, rfl⟩, by rw [hs]; show PolarisedDeformation.aug E 0 N _ = _; rw [aug_alg]; rfl⟩

def trivialGroupRingResidueEquiv (N : ℕ) : (PolarisedDeformation.DiamondGroupRing E 0 N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 N) ^ 1) ≃+* (OE E ⧸ DerivedPatching.maximalIdealExtension₂ E (OE E)) :=
  Ideal.quotientEquiv _ _ (trivialGroupRingAugEquiv N) (map_trivialGroupRingAugEquiv_lamS N).symm

theorem trivialGroupRingResidueEquiv_smul (N : ℕ) (s : PolarisedDeformation.DiamondGroupRing E 0 N) (x : PolarisedDeformation.DiamondGroupRing E 0 N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 N) ^ 1) :
    trivialGroupRingResidueEquiv N (s • x) = PolarisedDeformation.aug E 0 N s • trivialGroupRingResidueEquiv N x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq,
    ← map_mul]
  simp [trivialGroupRingResidueEquiv, Ideal.quotientEquiv_apply, Ideal.quotientMap_mk, trivialGroupRingAugEquiv, map_mul]

theorem unit_nat {n : ℕ} (h : n ≡ 1 [MOD l]) : IsUnit (n : OE E) := by
  have l1 : 1 < l := (Fact.out : l.Prime).one_lt
  obtain ⟨k, hk⟩ : ∃ k, n = 1 + l * k := ⟨n / l, by
    have := Nat.mod_add_div n l
    rw [h, Nat.mod_eq_of_lt l1] at this
    omega⟩
  subst hk
  by_contra hn
  have h1 : ((1 + l * k : ℕ) : OE E) ∈ maximalIdeal (OE E) := hn
  have h2 : ((l : OE E) * ((k : ℕ) : OE E)) ∈ maximalIdeal (OE E) :=
    Ideal.mul_mem_right _ _ (LocalLiftingRing.mem_lam.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one)
  have h3 := sub_mem h1 h2
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_sub_cancel_right] at h3
  exact (maximalIdeal.isMaximal (OE E)).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem isUnit_of_reduction_ne_zero {o : OE E} (h : rs E o ≠ 0) : IsUnit o :=
  LocalLiftingRing.unit_iff.2 fun h' => h (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.2 h')

theorem charP_kl (E : Cf l) : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (rs E)]
  exact LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one)

theorem reduction_eq_one_of_pow_eq_one {z : OE E} (hz : z ^ l = 1) : rs E z = 1 := by
  have := charP_kl E
  have h : (rs E z - 1) ^ l = 0 := by
    rw [sub_pow_char, ← map_pow, hz, map_one, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 h)

theorem sq_ne {z : OE E} (hz : z ^ l = 1) (h1 : z ≠ 1) (hl : 2 < l) : z ^ 2 ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := ((Fact.out : l.Prime).odd_of_ne_two (by omega))
  apply h1
  have e : z ^ l = z ^ (2 * k + 1) := by rw [← hk]
  rw [← hz, e, pow_succ, pow_mul, h, one_pow, one_mul]

theorem sig_ne {z : OE E} (hz : z ^ l = 1) (h1 : z ≠ 1) (hl : 2 < l) (σ : OE E →+* Ol l) : σ (z ^ 2) ≠ 1 := by
  intro hs
  set x := z ^ 2 with hx
  have x1 : x ≠ 1 := sq_ne hz h1 hl
  have xl : x ^ l = 1 := by rw [hx, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hg := geom_sum_mul x l
  rw [xl, sub_self] at hg
  have h0 : (∑ i ∈ Finset.range l, x ^ i) = 0 :=
    (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 x1)
  have h2 := congrArg σ h0
  simp only [map_sum, map_pow, hs, one_pow, Finset.sum_const, Finset.card_range, map_zero, nsmul_eq_mul,
    mul_one] at h2
  have h3 := congrArg (fun t : Ol l => (t : Ql l)) h2
  exact LocalLiftingRing.l_ne (by exact_mod_cast h3)

end LocalGlobalTorsion.T.TameTorsionLemmas
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial

noncomputable section
namespace LocalGlobalTorsion.T.TameTorsionLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {U : Set (Ideal Zb)}
  {D : Finset (TameTaylorWilesSystems.Pl F)}

theorem spl_iff (hd : PolarisedDeformation.Fd F) {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) : PolarisedDeformation.Spl F P ↔ conjPlace F w ≠ w :=
  (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict F hd).2.2.2.2.1 w P o

theorem nat_mem (hd : PolarisedDeformation.Fd F) (p : ℕ) {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) :
    (p : Zb) ∈ P ↔ (p : 𝓞 F) ∈ w.asIdeal :=
  (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict F hd).2.2.2.2.2.1 p w P o

theorem conjugatePlace_mem_of_mem (hd : PolarisedDeformation.Fd F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ D) : conjPlace F w ∈ D := by
  obtain ⟨P, hPU, o⟩ := (und w).1 hw
  obtain ⟨P', o'⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict F hd).2.2.1 (conjPlace F w)
  obtain ⟨g, hg, rfl⟩ := ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict F hd).2.2.2.1 w (conjPlace F w) P P' o o').2 (Or.inr rfl)
  exact (und _).2 ⟨_, lv.inv P hPU g hg, o'⟩

theorem ne_D (hd : PolarisedDeformation.Fd F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ D) : conjPlace F w ≠ w := by
  obtain ⟨P, hPU, o⟩ := (und w).1 hw
  exact (spl_iff hd o).1 (lv.spl P hPU)

theorem notMem_placesOver_of_mem (hd : PolarisedDeformation.Fd F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ D) :
    w ∉ UnitaryTraceFormula.ovP F l := by
  obtain ⟨P, hPU, o⟩ := (und w).1 hw
  exact fun h => lv.ne P hPU ((nat_mem hd l o).2 h)

theorem q_D (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ D) :
    qw w ≡ 1 [MOD l] := by
  obtain ⟨P, hPU, o⟩ := (und w).1 hw
  have h := (DerivedPatching.G.discreteLog_character_exists l F w P 2 o (lv.ne P hPU) (lv.q P hPU)).1
  exact Nat.ModEq.of_dvd (dvd_pow_self l two_ne_zero) h

theorem n_D (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ D) :
    ∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n] := by
  obtain ⟨P, hPU, o⟩ := (und w).1 hw
  obtain ⟨n, np, n50, nl, hn⟩ := lv.aux
  haveI : Fact n.Prime := ⟨np⟩
  have h := (DerivedPatching.G.discreteLog_character_exists n F w P 1 o (hn P hPU).1 (by rw [pow_one]; exact (hn P hPU).2)).1
  rw [pow_one] at h
  exact ⟨n, np, nl, by omega, h⟩

theorem gal_cyc {g : G} (h : g ∈ Gal (cyc (l ^ 2))) : g ∈ Gal (cyc l) := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at h ⊢
  intro x hx
  apply h
  refine IntermediateField.adjoin.mono _ _ _ (fun z (hz : z ^ l = 1) => ?_) hx
  show z ^ (l ^ 2) = 1
  rw [pow_two, pow_mul, hz, one_pow]

theorem pv_mem_of_mem_of_und (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ D) : RankTwoModularityLifting.PrimeTypeCoefficientField.pv w ∈ U := by
  obtain ⟨P, hPU, o⟩ := (und w).1 hw
  obtain ⟨g, hg, e⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o (RankTwoModularityLifting.PrimeTypeCoefficientField.ov_pv_self w)
  rw [e]
  refine lv.inv P hPU g ?_
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  have hle : PolarisedDeformation.kp F ≤ F := inf_le_left
  exact fun x hx => hg x (hle hx)

section char
open RankTwoModularityLifting.PrimeTypeCoefficientField
variable {E : Cf l}

theorem zeta_pow_prime_eq_one : zt l ^ l = 1 := isPrimitiveRoot_zt.pow_eq_one

def zu (h : zt l ∈ E) : (OE E)ˣ :=
  Units.ofPowEqOne ⟨zt l, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h, ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1
      (by rw [← norm_pow, zeta_pow_prime_eq_one, norm_one])).le⟩⟩ l
    (Subtype.ext zeta_pow_prime_eq_one) (Fact.out : l.Prime).ne_zero

theorem zetaUnit_pow_eq_one_and_ne_one (h : zt l ∈ E) : zu h ^ l = 1 ∧ zu h ≠ 1 := by
  refine ⟨Units.pow_ofPowEqOne _ _, fun e => ?_⟩
  have e1 : zt l = 1 := congrArg (fun u : (OE E)ˣ => ((u : OE E) : Ql l)) e
  have := (isPrimitiveRoot_zt (l := l)).eq_orderOf
  rw [e1, orderOf_one] at this
  exact (Fact.out : l.Prime).one_lt.ne' this

theorem pow_zmod_val_add₄ {z : OE E} (hz : z ^ l = 1) (a b : ZMod (l ^ 1)) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  have : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (by rwa [pow_one]), pow_add]

theorem pow_zmod_val_one (z : OE E) : z ^ (1 : ZMod (l ^ 1)).val = z := by
  have : Fact (1 < l ^ 1) := ⟨by simpa using (Fact.out : l.Prime).one_lt⟩
  rw [ZMod.val_one, pow_one]

theorem exists_tame_characters_order_prime {D : Finset (TameTaylorWilesSystems.Pl F)} (z : OE E) (hz : z ^ l = 1)
    (hq : ∀ w ∈ D, (l : Zb) ∉ pv w ∧ loc F (pv w) ≤ Gal (cyc l)) {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) : ∃ cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E, DerivedPatching.Tm D cU ϖ ∧
      (∀ w ∈ D, ∀ y, cU w y ^ l = 1) ∧ ∀ w ∈ D, cU w (TameTaylorWilesSystems.rc w (pv w) (tg l F (pv w))) = z := by
  have fK : FiniteDimensional ℚ F := inferInstance
  have H : ∀ w : TameTaylorWilesSystems.Pl F, ∃ lg : TameTaylorWilesSystems.Fv w → ZMod (l ^ 1), w ∈ D → lg (TameTaylorWilesSystems.rc w (pv w) (tg l F (pv w))) = 1 ∧
      (∀ x y, Valued.v x = 1 → Valued.v y = 1 → lg (x * y) = lg x + lg y) ∧
      ∀ x, Valued.v (x - 1) < 1 → lg x = 0 := fun w => by
    by_cases hw : w ∈ D
    · obtain ⟨hl, hc⟩ := hq w hw
      obtain ⟨-, -, -, h⟩ := DerivedPatching.G.discreteLog_character_exists l F w (pv w) 1 (ov_pv_self w) hl (by rwa [pow_one])
      obtain ⟨lg, h⟩ := h _ (lGen_tg_of_notMem fK (ov_pv_self w).1 hl)
      exact ⟨lg, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose lg hlg using H
  have pl : ∀ (w : TameTaylorWilesSystems.Pl F) y, (z ^ (lg w y).val) ^ l = 1 := fun w y => by
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  refine ⟨fun w y => z ^ (lg w y).val, ⟨fun w hw => ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩, hϖ⟩,
    fun w _ y => pl w y, fun w hw => ?_⟩
  · show z ^ (lg w 1).val = 1
    rw [(hlg w hw).2.2 1 (by simp), ZMod.val_zero, pow_zero]
  · show z ^ (lg w (x * y)).val = z ^ (lg w x).val * z ^ (lg w y).val
    rw [(hlg w hw).2.1 x y hx hy, pow_zmod_val_add₄ hz]
  · show z ^ (lg w x).val = 1
    rw [(hlg w hw).2.2 x hx, ZMod.val_zero, pow_zero]
  · show z ^ (lg w _).val = z
    rw [(hlg w hw).1, pow_zmod_val_one]
end char

def badPlaces (l : ℕ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) (B : Finset ℕ) : Set (TameTaylorWilesSystems.Pl F) :=
  ↑D ∪ ⋃ p ∈ (insert l B : Finset ℕ), {w : TameTaylorWilesSystems.Pl F | p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal}

omit [IsCMField F] in
theorem badPlaces_fin (B : Finset ℕ) : (badPlaces l F D B).Finite := by
  refine D.finite_toSet.union (Set.Finite.biUnion (insert l B).finite_toSet fun p _ => ?_)
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    exact (DerivedPatching.PlaceRepresentatives₂.fin_l p F).1.subset fun w h => h.2
  · exact Set.finite_empty.subset fun w h => (hp h.1).elim

def badPlacesFinset₂ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) (B : Finset ℕ) :
    Finset (TameTaylorWilesSystems.Pl F) :=
  (badPlaces_fin (l := l) (F := F) (D := D) B).toFinset

theorem mem_badPlacesFinset {B : Finset ℕ} {w : TameTaylorWilesSystems.Pl F} : w ∈ badPlacesFinset₂ l F D B ↔ w ∈ D ∨
    ∃ p ∈ (insert l B : Finset ℕ), p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal := by
  simp only [badPlacesFinset₂, badPlaces, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion₂, Finset.mem_coe,
    Set.mem_setOf_eq, exists_prop]

theorem D_sub {B : Finset ℕ} : D ⊆ badPlacesFinset₂ l F D B := fun w h => mem_badPlacesFinset.2 (Or.inl h)

theorem l_sub {B : Finset ℕ} : UnitaryTraceFormula.ovP F l ⊆ ↑(badPlacesFinset₂ l F D B) := fun w h =>
  mem_badPlacesFinset.2 (Or.inr ⟨l, Finset.mem_insert_self _ _, Fact.out, h⟩)

theorem cPl_mem_bigB (hd : PolarisedDeformation.Fd F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : DerivedPatching.IsPlacesUnder U D) {B : Finset ℕ} {w : TameTaylorWilesSystems.Pl F}
    (hw : w ∈ badPlacesFinset₂ l F D B) : conjPlace F w ∈ badPlacesFinset₂ l F D B := by
  rcases mem_badPlacesFinset.1 hw with h | ⟨p, hp, pp, h⟩
  · exact D_sub (conjugatePlace_mem_of_mem hd lv und h)
  · refine mem_badPlacesFinset.2 (Or.inr ⟨p, hp, pp, ?_⟩)
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact h

theorem opI_subset_insert_comparisonPlaces (hd : PolarisedDeformation.Fd F) (und : DerivedPatching.IsPlacesUnder U D) {B : Finset ℕ} (v : TameTaylorWilesSystems.Pl F) :
    opI {v} (badPlacesFinset₂ l F D B) ⊆ insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) := by
  rintro w (⟨hB, hc⟩ | hv)
  · refine Set.mem_insert_of_mem _ fun P o => ⟨fun p hp pp hP => hB ?_, fun hU => hB ?_, fun hl => hB ?_,
      (spl_iff hd o).2 hc⟩
    · exact mem_badPlacesFinset.2 (Or.inr ⟨p, Finset.mem_insert_of_mem hp, pp, (nat_mem hd p o).1 hP⟩)
    · exact D_sub ((und w).2 ⟨P, hU, o⟩)
    · exact mem_badPlacesFinset.2 (Or.inr ⟨l, Finset.mem_insert_self _ _, Fact.out, (nat_mem hd l o).1 hl⟩)
  · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hv
    exact hv ▸ Set.mem_insert _ _

end LocalGlobalTorsion.T.TameTorsionLemmas
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial
open UnitaryLift (cP)

noncomputable section
namespace LocalGlobalTorsion.T.TameTorsionLemmas
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

theorem tame_one (S : Type) [CommRing S] (w : TameTaylorWilesSystems.Pl F) : TameTaylorWilesSystems.IsTameChar w (fun _ => (1 : S)) :=
  ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩

theorem tame_map' {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {w : TameTaylorWilesSystems.Pl F} {χ : TameTaylorWilesSystems.Fv w → S}
    (h : TameTaylorWilesSystems.IsTameChar w χ) : TameTaylorWilesSystems.IsTameChar w fun y => φ (χ y) :=
  ⟨by simp [h.1], fun x y hx hy => by simp [h.2.1 x y hx hy], fun x hx => by simp [h.2.2 x hx]⟩

theorem v_one {w : TameTaylorWilesSystems.Pl F} {x : TameTaylorWilesSystems.Fv w} (hx : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  have := Valuation.map_add_eq_of_lt_right (Valued.v) (x := x - 1) (y := 1) (by rwa [Valuation.map_one])
  rwa [sub_add_cancel, Valuation.map_one] at this

theorem ne_zero_of_v {w : TameTaylorWilesSystems.Pl F} {x : TameTaylorWilesSystems.Fv w} (hx : Valued.v x = 1) : x ≠ 0 := fun e => by
  rw [e, map_zero] at hx; exact zero_ne_one hx

theorem v_inv {w : TameTaylorWilesSystems.Pl F} {x : TameTaylorWilesSystems.Fv w} (hx : Valued.v x = 1) : Valued.v x⁻¹ = 1 := by
  rw [Valuation.map_inv, hx, inv_one]

theorem tame_inv {S : Type} [CommRing S] {w : TameTaylorWilesSystems.Pl F} {χ : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w χ) :
    TameTaylorWilesSystems.IsTameChar w fun y => χ y⁻¹ := by
  refine ⟨by simp [h.1], fun x y hx hy => ?_, fun x hx => ?_⟩
  · show χ (x * y)⁻¹ = χ x⁻¹ * χ y⁻¹
    rw [mul_inv, h.2.1 _ _ (v_inv hx) (v_inv hy)]
  · show χ x⁻¹ = 1
    have h1 := v_one hx
    have x0 := ne_zero_of_v h1
    apply h.2.2
    have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
    rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
    exact hx

theorem tame_mul_inv {S : Type} [CommRing S] {w : TameTaylorWilesSystems.Pl F} {χ : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w χ) {y : TameTaylorWilesSystems.Fv w}
    (hy : Valued.v y = 1) : χ y * χ y⁻¹ = 1 := by
  rw [← h.2.1 _ _ hy (v_inv hy), mul_inv_cancel₀ (ne_zero_of_v hy), h.1]

theorem map_tameChar_ne_map_tameChar_inv {N : ℕ} {w : TameTaylorWilesSystems.Pl F} {cU : TameTaylorWilesSystems.Fv w → OE E} (ht : TameTaylorWilesSystems.IsTameChar w cU) {y : TameTaylorWilesSystems.Fv w}
    (hy : Valued.v y = 1) {z : OE E} (hz : z ^ l = 1) (h1 : z ≠ 1) (hl : 2 < l) (hcy : cU y = z)
    (σ : PolarisedDeformation.DiamondGroupRing E 0 N →+* Ol l) :
    σ (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU y)) ≠ σ (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU y⁻¹)) := by
  intro e
  set σ' := σ.comp (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N)) with hσ
  have e' : σ' (cU y) = σ' (cU y⁻¹) := e
  apply sig_ne hz h1 hl σ'
  rw [← hcy]
  calc σ' (cU y ^ 2) = σ' (cU y) * σ' (cU y) := by rw [pow_two, map_mul]
    _ = σ' (cU y) * σ' (cU y⁻¹) := congrArg (σ' (cU y) * ·) e'
    _ = 1 := by rw [← map_mul, tame_mul_inv ht hy, map_one]

variable [IsCMField F]

theorem heckeData_admissible (fE : FiniteDimensional ℚ_[l] E) (N : ℕ) {D Yu B : Finset (TameTaylorWilesSystems.Pl F)}
    (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E) (ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ) (u : TameTaylorWilesSystems.Pl F → OE E)
    (hsub : Yu ⊆ D ∧ D ⊆ B ∧ UnitaryTraceFormula.ovP F l ⊆ ↑B)
    (hcj : (∀ w ∈ B, cP (E := F) w ∈ B) ∧ ∀ w ∈ D, cP (E := F) w ∈ D ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l)
    (hq : ∀ w ∈ D, qw w ≡ 1 [MOD l]) (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (ht : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (cU w))
    (hl : ∀ w ∈ D, ∀ y, cU w y ^ l = 1) (hu : ∀ w, IsUnit (u w)) :
    (heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E 0 N) (PolarisedDeformation.aug E 0 N) D Yu B (fun w y => algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU w y)) ϖ u).Ok where
  fd := fE
  sub := hsub
  cj := hcj
  q := hq
  unif := hϖ
  tame w i := by
    simp only [heckeDataOfPGL2System]
    split_ifs with hw
    · fin_cases i
      · exact tame_map' _ (ht w hw)
      · exact tame_inv (tame_map' _ (ht w hw))
    · exact tame_one _ w
  det w y hy := by
    simp only [heckeDataOfPGL2System]
    split_ifs with hw
    · show algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU w y) * algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU w y⁻¹) = 1
      rw [← map_mul, tame_mul_inv (ht w hw) hy, map_one]
    · show (1 : PolarisedDeformation.DiamondGroupRing E 0 N) * 1 = 1
      exact mul_one 1
  gen := by
    rw [eq_top_iff]
    rintro p -
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine Algebra.subset_adjoin (Or.inl ⟨a, ?_⟩)
      show IsScalarTower.toAlgHom (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) _ a = C a
      rw [IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      refine mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i.1, i.2, ?_⟩))
      show (if h : i.1 ∉ B ∧ cP (E := F) i.1 ≠ i.1 then X ⟨i.1, h⟩ else 0) = X i
      rw [dif_pos (show i.1 ∉ B ∧ cP (E := F) i.1 ≠ i.1 from i.2)]
  un := hu
  one w i y hy := by
    simp only [heckeDataOfPGL2System]
    split_ifs with hw
    · fin_cases i
      · show rs E (PolarisedDeformation.aug E 0 N (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU w y))) = 1
        rw [aug_alg, reduction_eq_one_of_pow_eq_one (hl w hw y)]
      · show rs E (PolarisedDeformation.aug E 0 N (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 N) (cU w y⁻¹))) = 1
        rw [aug_alg, reduction_eq_one_of_pow_eq_one (hl w hw y⁻¹)]
    · show rs E (PolarisedDeformation.aug E 0 N 1) = 1
      rw [map_one, map_one]

end LocalGlobalTorsion.T.TameTorsionLemmas
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial
open UnitaryLift (cP)

noncomputable section
namespace LocalGlobalTorsion.T
open TameTorsionLemmas

theorem th2p_of_pglTwoSystemExists (hlg : DistinctConjugateCharacters) (hds : DegreeShiftingUniform) (hres : ModularityOverCMFields.ResOf) (hsy : DerivedPatching.PGLTwoSystemExists) (hch : DerivedPatching.B.CongruentCharacterCohomology)
    (hu : DerivedPatching.B.UOperatorInvertible) (hbc : DerivedPatching.B.BCh) : DerivedPatching.LocalGlobalModUniformizer := by
  obtain ⟨C1, hC1⟩ := hlg
  obtain ⟨C2, hC2⟩ := hds
  obtain ⟨C3, hC3⟩ := hres
  refine ⟨max (max C1 C2) (max C3 2), ?_⟩
  intro l _ F _ B U D R hbs hlrg hlv hund htg
  obtain ⟨hcm, -⟩ := PolarisedDeformation.fd_cm F hbs.1
  have hd := hbs.1
  have lr : ∀ C ≤ max (max C1 C2) (max C3 2), PolarisedDeformation.Lrg C l F := fun C hC =>
    ⟨lt_of_le_of_lt hC hlrg.1, hlrg.2⟩
  have l2 : 2 < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlrg.1
  obtain ⟨E₀, -, fE₀, hz⟩ := PolarisedDeformation.th3.exists_finiteDimensional_ge_mem ⊥ inferInstance {RankTwoModularityLifting.PrimeTypeCoefficientField.zt l}
  refine ⟨E₀, fE₀, ?_⟩
  intro E v ϖ a Y j hE fE hov hvD hϖ htr hprm P φ hPv hφ
  obtain ⟨δ, hδ⟩ := hC2 F
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have hzE : RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ∈ E := hE (hz _ (Finset.mem_singleton_self _))
  have hz1 : (zu hzE : OE E) ^ l = 1 := by
    rw [← Units.val_pow_eq_pow_val, (zetaUnit_pow_eq_one_and_ne_one hzE).1, Units.val_one]
  have hz2 : (zu hzE : OE E) ≠ 1 := fun e => (zetaUnit_pow_eq_one_and_ne_one hzE).2 (Units.ext e)
  have hq : ∀ w ∈ D, (l : Zb) ∉ RankTwoModularityLifting.PrimeTypeCoefficientField.pv w ∧ loc F (RankTwoModularityLifting.PrimeTypeCoefficientField.pv w) ≤ Gal (cyc l) := fun w hw =>
    ⟨hlv.ne _ (pv_mem_of_mem_of_und hlv hund hw), fun g hg => gal_cyc (hlv.q _ (pv_mem_of_mem_of_und hlv hund hw) hg)⟩
  obtain ⟨cU, hTm, hcl, hcz⟩ := exists_tame_characters_order_prime _ hz1 hq hϖ
  have hI : opI {v} (badPlacesFinset₂ l F D B) ⊆ insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) := opI_subset_insert_comparisonPlaces hd hund v
  have tm1 : DerivedPatching.Tm D (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → PolarisedDeformation.DiamondGroupRing E 0 0) ϖ := ⟨fun w _ => tame_one _ w, hϖ⟩
  have tm1' : DerivedPatching.Tm D (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E) ϖ := ⟨fun w _ => tame_one _ w, hϖ⟩
  have tmc : DerivedPatching.Tm D (fun w y => algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 0) (cU w y)) ϖ :=
    ⟨fun w hw => tame_map' _ (hTm.1 w hw), hϖ⟩
  obtain ⟨Z1⟩ := hsy F (PolarisedDeformation.DiamondGroupRing E 0 0) D 1 (opI {v} (badPlacesFinset₂ l F D B)) ϖ tm1
  obtain ⟨Z⟩ := hsy F (PolarisedDeformation.DiamondGroupRing E 0 0) D _ (opI {v} (badPlacesFinset₂ l F D B)) ϖ tmc
  obtain ⟨e1, he1⟩ := hbc F (PolarisedDeformation.DiamondGroupRing E 0 0) (OE E) (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E) D 1 1
    (opI {v} (badPlacesFinset₂ l F D B)) (insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U)) hI ϖ Z1 Y (PolarisedDeformation.DiamondGroupRing E 0 0 ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1)
    (OE E ⧸ DerivedPatching.maximalIdealExtension₂ E (OE E)) (trivialGroupRingResidueEquiv 0).toAddEquiv j tm1 tm1' (fun _ _ _ _ => map_one _)
    (fun s x => trivialGroupRingResidueEquiv_smul 0 s x)
  have p1 : DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E) (fun w => a (Set.inclusion hI w)))
      (Z1.H (PolarisedDeformation.DiamondGroupRing E 0 0 ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1) j) ≠ ⊥ := by
    refine primaryPart_ne_bot_of_equiv ((rename (Set.inclusion hI)).toRingHom.comp (map (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E)))
      e1 (fun f x => he1 f x) (fun f hf => ?_) hprm
    simp only [DerivedPatching.residualSystemMaximalIdeal, RingHom.mem_ker, RingHom.comp_apply, coe_eval₂Hom] at hf ⊢
    simp only [eval₂_rename, Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    convert hf using 2
    exact eval_map _ _ _
  have hcong : ∀ w ∈ D, ∀ y, Valued.v y = 1 → (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → PolarisedDeformation.DiamondGroupRing E 0 0) w y -
      algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 0) (cU w y) ∈ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1 := by
    intro w hw y _
    rw [pow_one]
    have h0 : rs E (1 - cU w y) = 0 := by rw [map_sub, map_one, reduction_eq_one_of_pow_eq_one (hcl w hw y), sub_self]
    refine Ideal.subset_span ⟨1 - cU w y, LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 h0, ?_⟩
    show (1 : PolarisedDeformation.DiamondGroupRing E 0 0) - _ = _
    rw [map_sub, map_one]
  obtain ⟨e2⟩ := hch F (PolarisedDeformation.DiamondGroupRing E 0 0) D 1 _ (opI {v} (badPlacesFinset₂ l F D B)) ϖ Z1 Z (DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1) j
    tm1 tmc hcong
  have p2 : DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E) (fun w => a (Set.inclusion hI w)))
      (Z.H (PolarisedDeformation.DiamondGroupRing E 0 0 ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1) j) ≠ ⊥ :=
    primaryPart_ne_bot_of_equiv (RingHom.id _) e2.symm.toAddEquiv (fun f x => e2.symm.map_smul f x) (fun f hf => hf) p1
  have hann := primaryCohomologyAnnihilator_ne_top Z _ _ j p2
  let vI : (insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) : Set (TameTaylorWilesSystems.Pl F)) := ⟨v, Set.mem_insert _ _⟩
  have hbij := hu F (OE E) D (insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U)) ϖ Y (OE E ⧸ DerivedPatching.maximalIdealExtension₂ E (OE E)) vI j
    hϖ hvD (unit_nat (q_D hlv hund hvD))
  have hav : IsUnit (a vI) := by
    refine isUnit_of_reduction_ne_zero fun h0 => hprm ?_
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨n, hn⟩ := (mem_primaryPart_iff _ _).1 hx (X vI) (by simp [DerivedPatching.residualSystemMaximalIdeal, h0])
    have key : ∀ n (y : Y.H (OE E ⧸ DerivedPatching.maximalIdealExtension₂ E (OE E)) j),
        (X vI : MvPolynomial (insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) : Set (TameTaylorWilesSystems.Pl F)) (OE E)) ^ n • y = 0 → y = 0 := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        rw [pow_succ, mul_smul] at hy
        exact hbij.1 (show (X vI : MvPolynomial (insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) : Set (TameTaylorWilesSystems.Pl F)) (OE E)) • y =
          (X vI : MvPolynomial (insert v (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) : Set (TameTaylorWilesSystems.Pl F)) (OE E)) • 0 by rw [ih _ hy, smul_zero])
    exact (Submodule.mem_bot _).2 (key n x hn)
  let u : TameTaylorWilesSystems.Pl F → OE E := fun w => if w = v then a vI else 1
  have hu' : ∀ w, IsUnit (u w) := fun w => by
    simp only [u]
    split_ifs
    exacts [hav, isUnit_one]
  have hOk := heckeData_admissible fE 0 cU ϖ u (Yu := {v}) (B := badPlacesFinset₂ l F D B) ⟨Finset.singleton_subset_iff.2 hvD, D_sub, l_sub⟩
    ⟨fun w hw => cPl_mem_bigB hd hlv hund hw, fun w hw => ⟨conjugatePlace_mem_of_mem hd hlv hund hw, ne_D hd hlv hund hw, notMem_placesOver_of_mem hd hlv hund hw⟩⟩
    (fun w hw => q_D hlv hund hw) hϖ hTm.1 hcl hu'
  have hRes := hC3 l F E U R hbs (lr C3 ((le_max_left _ _).trans (le_max_right _ _))) htg hov
  have htr' : ∀ w : opI {v} (badPlacesFinset₂ l F D B), if w.1 ∈ ({v} : Finset (TameTaylorWilesSystems.Pl F)) then
      a (Set.inclusion hI w) = u w.1 else DerivedPatching.Trc (red R) w.1 (a (Set.inclusion hI w)) := by
    intro w
    split_ifs with h
    · rw [Finset.mem_singleton] at h
      simp only [u, if_pos h]
      exact congrArg a (Subtype.ext h)
    · exact htr (Set.inclusion hI w) (fun e => h (Finset.mem_singleton.2 e))
  have hDS := hδ l ι E 0 0 1 D {v} (badPlacesFinset₂ l F D B) _ ϖ (fun w => a (Set.inclusion hI w)) u Z (red R) hbs hRes.bs.1
    (lr C2 ((le_max_right _ _).trans (le_max_left _ _))) hOk htr'
  have hdist : ∀ σ : PolarisedDeformation.DiamondGroupRing E 0 0 →+* Ol l, ∀ v', v' = v ∨ v' = cP (E := F) v → ∃ y, Valued.v y = 1 ∧
      σ ((heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E 0 0) (PolarisedDeformation.aug E 0 0) D {v} (badPlacesFinset₂ l F D B)
        (fun w y => algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 0) (cU w y)) ϖ u).d v' 0 y) ≠
      σ ((heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E 0 0) (PolarisedDeformation.aug E 0 0) D {v} (badPlacesFinset₂ l F D B)
        (fun w y => algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 0) (cU w y)) ϖ u).d v' 1 y) := by
    intro σ v' hv'
    have hv'D : v' ∈ D := by
      rcases hv' with rfl | rfl
      exacts [hvD, conjugatePlace_mem_of_mem hd hlv hund hvD]
    have hP := RankTwoModularityLifting.PrimeTypeCoefficientField.ov_pv_self v'
    have hl' : (l : Zb) ∉ RankTwoModularityLifting.PrimeTypeCoefficientField.pv v' := (hq v' hv'D).1
    have ch := DerivedPatching.G.discreteLog_character_exists l F v' (RankTwoModularityLifting.PrimeTypeCoefficientField.pv v') 1 hP hl' (by rw [pow_one]; exact (hq v' hv'D).2)
    have fK : FiniteDimensional ℚ F := inferInstance
    have tgI := (RankTwoModularityLifting.PrimeTypeCoefficientField.lGen_tg_of_notMem (K := F) fK hP.1 hl').1
    refine ⟨TameTaylorWilesSystems.rc v' (RankTwoModularityLifting.PrimeTypeCoefficientField.pv v') (RankTwoModularityLifting.PrimeTypeCoefficientField.tg l F (RankTwoModularityLifting.PrimeTypeCoefficientField.pv v')), ch.2.2.1 _ tgI, ?_⟩
    simp only [heckeDataOfPGL2System, if_pos hv'D]
    exact map_tameChar_ne_map_tameChar_inv (hTm.1 v' hv'D) (ch.2.2.1 _ tgI) hz1 hz2 l2 (hcz v' hv'D) σ
  have hroot := hC1 l F ι E _ (red R) _ δ v (lr C1 ((le_max_left _ _).trans (le_max_left _ _))) hOk hRes hDS hann
    (Finset.mem_singleton_self v) (n_D hlv hund hvD) hdist P φ hPv hφ
  have hu1 : (heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E 0 0) (PolarisedDeformation.aug E 0 0) D {v} (badPlacesFinset₂ l F D B)
      (fun w y => algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 0) (cU w y)) ϖ u).u v = a vI := if_pos rfl
  rw [hu1] at hroot
  exact hroot

end LocalGlobalTorsion.T

theorem LocalGlobalTorsion.th2p_of (hlg : LocalGlobalTorsion.DistinctConjugateCharacters) (hds : LocalGlobalTorsion.DegreeShiftingUniform) (hres : ModularityOverCMFields.ResOf) (hsy : DerivedPatching.PGLTwoSystemExists) (hch : DerivedPatching.B.CongruentCharacterCohomology)
    (hu : DerivedPatching.B.UOperatorInvertible) (hbc : DerivedPatching.B.BCh) : DerivedPatching.LocalGlobalModUniformizer := LocalGlobalTorsion.T.th2p_of_pglTwoSystemExists hlg hds hres hsy hch hu hbc

end
end
