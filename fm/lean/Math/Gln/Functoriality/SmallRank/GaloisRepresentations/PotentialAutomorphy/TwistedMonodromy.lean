import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SubfieldMatrices
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.RankTwoFibres
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.ActionOnConstants
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over kc tt Kb rd)
open DworkFamily.M (HasFrobeniusFixedEntries om rs)
open DworkFamily.R (Sg FunctionFieldGaloisGroup MemPlaceDecompositionGroup)
noncomputable section
namespace TotallyRealModularity.D.c
variable {l N : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {F : Fld}
def wc (l : ℕ) [Fact l.Prime] : G →* (kl l)ˣ :=
  (Units.map (ZMod.castHom (dvd_refl l) (kl l)).toMonoidHom).comp (modCyclotomicCharacter l)
theorem coe_wc_eq_castHom_modCyclotomicCharacter (g : G) : (wc l g : kl l) = ZMod.castHom (dvd_refl l) (kl l) (modCyclotomicCharacter l g) := rfl
theorem coe_wc_eq_ek (g : G) : (wc l g : kl l) = G.ek l g := by
  rw [coe_wc_eq_castHom_modCyclotomicCharacter, G.ek, ZMod.natCast_val]
  rfl
theorem coe_wc_eq_residue_eu (g : G) : (wc l g : kl l) = residue (Ol l) (eu l g : Ol l) := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  rw [coe_wc_eq_castHom_modCyclotomicCharacter, ← h2]
  exact congrArg _ (Subtype.ext h1)
theorem coe_wc_eq_om (g : G) : (wc l g : kl l) = om l g := by
  rw [coe_wc_eq_residue_eu, om, DworkFamily.M.rs, dif_pos (show eps l g ∈ Ol l from (eu l g : Ol l).2)]
  rfl
theorem wc_mem_subfield (K : Subfield (kl l)) (g : G) : (wc l g : kl l) ∈ K := by
  rw [coe_wc_eq_ek]
  exact natCast_mem K _
theorem coe_wc_eq_neg_one_of_Cc {c : G} (h : IsComplexConjugation₄ c) : (wc l c : kl l) = -1 := by
  rw [coe_wc_eq_residue_eu, eu, EllipticTateModule.ComplexConjugationCMFields.ez_eq_neg_one_of_Cc h]
  simp
theorem wc_eq_one_of_mem_gal_cyc {g : G} (h : g ∈ Gal (cyc l)) : wc l g = 1 := by simp [wc, modCyclotomicCharacter_one h]
abbrev sc {k : Type} [Field k] : kˣ →* M2 k := Matrix.GeneralLinearGroup.scalar (Fin 2)
theorem sc_val {k : Type} [Field k] (x : kˣ) (g : M2 k) : (sc x * g).val = (x : k) • g.val := by
  ext a b
  simp [Matrix.GeneralLinearGroup.scalar]
theorem sc_comm {k : Type} [Field k] (x : kˣ) (g : M2 k) : g * sc x = sc x * g := by
  refine Units.ext ?_
  rw [sc_val]
  ext a b
  simp [Matrix.GeneralLinearGroup.scalar, mul_comm]
theorem sc_conj {k : Type} [Field k] (x : kˣ) (X g Y : M2 k) : X * (sc x * g) * Y = sc x * (X * g * Y) := by
  rw [← mul_assoc, sc_comm, mul_assoc (sc x), mul_assoc (sc x)]
theorem red_weightZeroOneTwistedFibre (D : RankTwoDworkFamily N l j J) (a : Qb) (g : G) :
    red (WeightZeroOneTwistedFibre D a) g = sc (wc l g ^ ((N - 3) / 2)) * red (D.R 1 a) g := by
  refine Units.ext ?_
  rw [sc_val, Units.val_pow_eq_pow_val, coe_wc_eq_residue_eu]
  ext a b
  simp [red, WeightZeroOneTwistedFibre, TensorProductLifting.tw, TensorProductLifting.dg]
theorem kc_injective : Function.Injective kc :=
  ((algebraMap Qb[X] Kb).comp (C : Qb →+* Qb[X])).injective
theorem exists_finset_fixing_imp_mem_Gal (S : Sg F) (M : Fld) (fM : FiniteDimensional ℚ M) :
    ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup F, (∀ z ∈ T, h.1 z = z) → S.σ h ∈ Gal M := by
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => kc (b i), fun h hT => mem_Gal.2 fun x hx => ?_⟩
  have : (S.σ h).toLinearMap ∘ₗ M.val.toLinearMap = M.val.toLinearMap := b.ext fun i =>
    kc_injective ((S.act h _).symm.trans (hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  exact LinearMap.congr_fun this ⟨x, hx⟩
theorem in0 (S : Sg F) (hN : RankTwoDworkParameters N) (hK : K0 N 2 (N - 1) ≤ F) (h : FunctionFieldGaloisGroup F) : ScalesParameterByRootOfUnity N 2 (N - 1) h.1 := by
  obtain ⟨a, ha, hO⟩ := DworkFamily.G.base_field_acts_through_subgroup N 2 (N - 1) hN.1 (S.σ h) (Gal_anti hK (S.mem h))
  exact ⟨S.σ h, a, 1, S.act h, ha, hO, one_pow _, by rw [DworkFamily.R.F.constEmbedding_one, one_mul, DworkFamily.R.F.galois_fixes_variable₂]⟩
theorem dec_of (S : Sg F) {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {h : FunctionFieldGaloisGroup F} (hs : MemPlaceDecompositionGroup pl h) :
    MoretBaillyTheory.DecOn pl h.1 Set.univ (S.σ h) := ⟨hs, fun x _ => S.act h x⟩
theorem exists_conj_specialization_monodromy (S : Sg F) (D : RankTwoDworkFamily N l j J) (hN : RankTwoDworkParameters N) (hK : K0 N 2 (N - 1) ≤ F) (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (k : Fld)
    (ha : a ^ N ≠ 1) (fd : FiniteDimensional ℚ k) (le : F ≤ k) (ak : a ∈ k) :
    ∃ X : M2 (kl l), ∀ h, MemPlaceDecompositionGroup pl h → S.σ h ∈ Gal k → D.rhob h.1 = X * red (D.R 1 a) (S.σ h) * X⁻¹ := by
  have N0 : N ≠ 0 := by have := hN.2; omega
  by_cases a0 : a = 0
  · subst a0
    obtain ⟨X, hX⟩ := D.spec0 pl
    refine ⟨X, fun h hs _ => ?_⟩
    rw [hX h.1 (S.σ h) 1 (in0 S hN hK h) (dec_of S hs) (by rw [DworkFamily.R.F.constEmbedding_one, one_mul, DworkFamily.R.F.galois_fixes_variable₂]),
      D.v0R _ (Gal_anti hK (S.mem h))]
    rfl
  · obtain ⟨X, hX⟩ := D.spec a pl a0 ha
    obtain ⟨W, hW⟩ := D.scale₃ k (a ^ N)⁻¹ 1 a fd (hK.trans le) (inv_mem (pow_mem ak N)) k.one_mem ak a0
    rw [inv_mul_cancel₀ (pow_ne_zero N a0), one_mul] at hW
    refine ⟨X * (rd W)⁻¹, fun h hs hk => ?_⟩
    rw [hX h.1 (S.σ h) (in0 S hN hK h) (dec_of S hs), DworkFamily.R.G.red_conj (hW _ hk)]
    group
structure Side (S : Sg F) (N : ℕ) (K : Subfield (kl l)) (V : Qb → Rep 2 (kl l)) (A : FunctionFieldGaloisGroup F →* M2 (kl l)) : Prop where
  rat : ∀ h, A h ∈ GLTwoOverSubfield K
  det : ∀ h, (wc l (S.σ h) : kl l) * (A h).val.det = 1
  opn : ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup F, (∀ z ∈ T, h.1 z = z) → A h = 1
  sur : ∀ x ∈ SLTwoOverSubfield K, ∃ h ∈ S.σ.ker, A h = x
  spc : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (k : Fld), a ^ N ≠ 1 → FiniteDimensional ℚ k → F ≤ k → a ∈ k →
    ∃ X : M2 (kl l), ∀ h, MemPlaceDecompositionGroup pl h → S.σ h ∈ Gal k → A h = X * V a (S.σ h) * X⁻¹
theorem side (S : Sg F) (D : RankTwoDworkFamily N l j J) (hN : RankTwoDworkParameters N) (hK : K0 N 2 (N - 1) ≤ F) {f : ℕ} {Y : M2 (kl l)}
    (m : Mon D (l ^ f) Y) : ∃ A, Side S N (IterateFrobeniusFixedField (kl l) l f) (fun a => red (WeightZeroOneTwistedFibre D a)) A := by
  have i0 := in0 S hN hK
  have mu : ∀ a b : FunctionFieldGaloisGroup F, D.rhob (a * b).1 = D.rhob a.1 * D.rhob b.1 := fun a b => D.mul _ _ (i0 a) (i0 b)
  have r1 : D.rhob (1 : FunctionFieldGaloisGroup F).1 = 1 := by simpa using mu 1 1
  let A : FunctionFieldGaloisGroup F →* M2 (kl l) := MonoidHom.mk'
    (fun h => sc (wc l (S.σ h) ^ ((N - 3) / 2)) * (Y⁻¹ * D.rhob h.1 * Y)) fun a b => by
      rw [mu, map_mul, map_mul, mul_pow, map_mul, mul_assoc _ (Y⁻¹ * D.rhob a.1 * Y), ← mul_assoc (Y⁻¹ * D.rhob a.1 * Y),
        sc_comm _ (Y⁻¹ * D.rhob a.1 * Y)]
      group
  have hA : ∀ h, A h = sc (wc l (S.σ h) ^ ((N - 3) / 2)) * (Y⁻¹ * D.rhob h.1 * Y) := fun _ => rfl
  refine ⟨A, fun h a b => ?_, fun h => ?_, ?_, fun x hx => ?_, fun a pl k ha fd le ak => ?_⟩
  · rw [hA, sc_val, Matrix.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val]
    exact mul_mem (pow_mem (wc_mem_subfield _ _) _) (m.rat _ (i0 h) a b)
  · have := m.det _ _ (i0 h) (S.act h)
    have e : N - 2 = (N - 3) / 2 * 2 + 1 := by
      have := hN.2
      obtain ⟨r, hr⟩ := hN.1.odd
      omega
    rw [← coe_wc_eq_om, e, pow_succ, pow_mul] at this
    rw [hA, sc_val, Matrix.det_smul, Units.val_mul, Units.val_mul, Matrix.det_units_conj', Fintype.card_fin, Units.val_pow_eq_pow_val]
    linear_combination this
  · obtain ⟨T, hT⟩ := D.cont
    obtain ⟨T', hT'⟩ := exists_finset_fixing_imp_mem_Gal S (cyc l) (AutomorphyLiftingStatement.fd_cyc (Fact.out : l.Prime).pos)
    refine ⟨T ∪ T', fun h hz => ?_⟩
    rw [hA, hT _ _ (i0 h) (i0 1) fun y hy => hz y (Finset.mem_union_left _ hy), r1,
      wc_eq_one_of_mem_gal_cyc (hT' h fun y hy => hz y (Finset.mem_union_right _ hy))]
    simp
  · obtain ⟨g, hg, e⟩ := m.sl x hx.1 hx.2
    have hg' : MoretBaillyTheory.Geo g := DworkFamily.R.F.geo_poly hg
    have s1 : S.σ ⟨g, fun q => hg' _⟩ = 1 := (S.geo _).1 hg'
    refine ⟨⟨g, fun q => hg' _⟩, s1, ?_⟩
    rw [hA, s1, e]
    simp [mul_assoc]
  · obtain ⟨X, hX⟩ := exists_conj_specialization_monodromy S D hN hK a pl k ha fd le ak
    refine ⟨Y⁻¹ * X, fun h hs hk => ?_⟩
    rw [hA, hX h hs hk, red_weightZeroOneTwistedFibre, sc_conj]
    group
end TotallyRealModularity.D.c
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over kc tt Kb rd)
open DworkFamily.M (HasFrobeniusFixedEntries om rs)
open DworkFamily.R (Sg FunctionFieldGaloisGroup MemPlaceDecompositionGroup)
noncomputable section
namespace TotallyRealModularity.D.c
section act
variable {H k k' : Type} [Group H] [Field k] [Field k'] {K : Subfield k} {K' : Subfield k'}
@[reducible] def act (A B : H →* M2 k) (ra : ∀ h, A h ∈ GLTwoOverSubfield K) (rb : ∀ h, B h ∈ GLTwoOverSubfield K)
    (d : ∀ h, (A h).val.det = (B h).val.det) : MulAction H (SLTwoOverSubfield K) where
  smul h x := ⟨A h * x.1 * (B h)⁻¹, act_mem (ra h) (rb h) (d h) x.2⟩
  one_smul x := Subtype.ext (show A 1 * x.1 * (B 1)⁻¹ = x.1 by simp)
  mul_smul a b x := Subtype.ext (show A (a * b) * x.1 * (B (a * b))⁻¹ = A a * (A b * x.1 * (B b)⁻¹) * (B a)⁻¹ by
    simp [mul_assoc])
theorem ex_act (A B : H →* M2 k) (ra : ∀ h, A h ∈ GLTwoOverSubfield K) (rb : ∀ h, B h ∈ GLTwoOverSubfield K)
    (d : ∀ h, (A h).val.det = (B h).val.det) (A' B' : H →* M2 k') (ra' : ∀ h, A' h ∈ GLTwoOverSubfield K')
    (rb' : ∀ h, B' h ∈ GLTwoOverSubfield K') (d' : ∀ h, (A' h).val.det = (B' h).val.det) :
    ∃ φ : H →* Equiv.Perm (SLTwoOverSubfield K × SLTwoOverSubfield K'), ∀ h (x y : SLTwoOverSubfield K × SLTwoOverSubfield K'), φ h • x = y ↔
      A h * x.1.1 * (B h)⁻¹ = y.1.1 ∧ A' h * x.2.1 * (B' h)⁻¹ = y.2.1 := by
  let _ := act A B ra rb d
  let _ := act A' B' ra' rb' d'
  exact ⟨MulAction.toPermHom H _, fun h x y => Prod.ext_iff.trans (and_congr Subtype.ext_iff Subtype.ext_iff)⟩
end act
variable {l : ℕ} [Fact l.Prime] {F : Fld}
structure IsRationalInverseCyclotomicDetRep (F : Fld) (K : Subfield (kl l)) (T : Rep 2 (kl l)) : Prop where
  hom : IsHom (Gal F) T
  sm : Sm (Gal F) T
  rat : ∀ g ∈ Gal F, T g ∈ GLTwoOverSubfield K
  det : ∀ g ∈ Gal F, (wc l g : kl l) * (T g).val.det = 1
def tg (S : Sg F) {T : Rep 2 (kl l)} (t : IsHom (Gal F) T) : FunctionFieldGaloisGroup F →* M2 (kl l) :=
  MonoidHom.mk' (fun h => T (S.σ h)) fun a b => by rw [map_mul, t _ (S.mem a) _ (S.mem b)]
theorem hom_conj {T : Rep 2 (kl l)} (t : IsHom (Gal F) T) (X : M2 (kl l)) : IsHom (Gal F) fun g => X * T g * X⁻¹ :=
  fun a ha b hb => by simp [t a ha b hb, mul_assoc]
theorem levelCoprimality_conj {T : Rep 2 (kl l)} (t : Sm (Gal F) T) (X : M2 (kl l)) : Sm (Gal F) fun g => X * T g * X⁻¹ :=
  let ⟨M, f, h⟩ := t; ⟨M, f, fun g a b => by simp [h g a b]⟩
theorem det_eq {S : Sg F} {N K V A T} (s : Side (l := l) S N K V A) (t : IsRationalInverseCyclotomicDetRep F K T) (h : FunctionFieldGaloisGroup F) :
    (A h).val.det = (tg S t.hom h).val.det :=
  mul_left_cancel₀ (wc l (S.σ h)).ne_zero ((s.det h).trans (t.det _ (S.mem h)).symm)
theorem sigma_eq_of_decOn (S : Sg F) {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {h : FunctionFieldGaloisGroup F} {σ : Qb → Qb} (d : MoretBaillyTheory.DecOn pl h.1 Set.univ σ) (x : Qb) :
    S.σ h x = σ x := kc_injective ((S.act h x).symm.trans (d.2 x trivial))
theorem iso_of {S : Sg F} {N K V A} {T : Rep 2 (kl l)} (s : Side (l := l) S N K V A) {k : Fld} {a : Qb}
    (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) (fd : FiniteDimensional ℚ k) (le : F ≤ k) (ak : a ∈ k) (x : M2 (kl l))
    (hx : ∀ h, MemPlaceDecompositionGroup pl h → S.σ h ∈ Gal k → A h * x * (T (S.σ h))⁻¹ = x) : Iso (Gal k) T (V a) := by
  obtain ⟨X, hX⟩ := s.spc a pl k ha fd le ak
  refine ⟨X⁻¹ * x, fun g hg => ?_⟩
  obtain ⟨h, hs, rfl⟩ := S.lift a pl g (Gal_anti le hg) (mem_Gal.1 hg a ak)
  have := hx h hs hg
  rw [hX h hs hg, mul_inv_eq_iff_eq_mul] at this
  rw [mul_assoc X⁻¹, ← this]
  group
theorem main (mb : MoretBaillyTheory.MoretBaillyTotallyReal) {p N : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (N0 : N ≠ 0) (tF : TR F) (S : Sg F)
    {K : Subfield (kl p)} {K' : Subfield (kl l)} [Finite K] [Finite K'] (lt : Nat.card K ^ 2 < l)
    {V : Qb → Rep 2 (kl p)} {V' : Qb → Rep 2 (kl l)} {A A'} (s : Side S N K V A) (s' : Side S N K' V' A')
    {T : Rep 2 (kl p)} (t : IsRationalInverseCyclotomicDetRep F K T) (h0 : IsHom (Gal F) (V 0)) (h0' : IsHom (Gal F) (V' 0)) (sm : Sm (Gal F) (V' 0))
    (R : Finset (Ideal Zb)) (hR : ∀ P ∈ R, P.IsMaximal ∧ ∃ c, (c = 1 ∨ IsComplexConjugation₄ c) ∧ ∀ σ ∈ loc F P,
      (T σ = 1 ∧ V 0 σ = 1) ∨ (T σ = T c ∧ V 0 σ = V 0 c)) :
    ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') T (V a) ∧
      Iso (Gal F') (V' 0) (V' a) ∧
      ∀ P ∈ R, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∀ O, IsValuationRingOf O (g • P) → O.valuation a < 1 := by
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (algebraMap F Qb 0)
  have z0 : algebraMap F Qb 0 = 0 := map_zero _
  have n0 : algebraMap F Qb 0 ^ N ≠ 1 := by simp [N0]
  have lift : ∀ σ ∈ Gal F, ∃ h, MemPlaceDecompositionGroup p0 h ∧ S.σ h = σ := fun σ hσ => S.lift _ p0 σ hσ (by simp)
  obtain ⟨X, hX⟩ := s.spc _ p0 F n0 tF.1 le_rfl (0 : F).2
  obtain ⟨X', hX'⟩ := s'.spc _ p0 F n0 tF.1 le_rfl (0 : F).2
  have hA : ∀ h, MemPlaceDecompositionGroup p0 h → A h = X * V 0 (S.σ h) * X⁻¹ := fun h hs => by rw [hX h hs (S.mem h), z0]
  have hA' : ∀ h, MemPlaceDecompositionGroup p0 h → A' h = X' * V' 0 (S.σ h) * X'⁻¹ := fun h hs => by rw [hX' h hs (S.mem h), z0]
  have t' : IsRationalInverseCyclotomicDetRep F K' fun g => X' * V' 0 g * X'⁻¹ := by
    refine ⟨hom_conj h0' _, levelCoprimality_conj sm _, fun g hg => ?_, fun g hg => ?_⟩ <;> obtain ⟨h, hs, rfl⟩ := lift g hg
    exacts [hA' h hs ▸ s'.rat h, hA' h hs ▸ s'.det h]
  obtain ⟨φ, hφ⟩ := ex_act A (tg S t.hom) s.rat (fun h => t.rat _ (S.mem h)) (det_eq s t)
    A' (tg S t'.hom) s'.rat (fun h => t'.rat _ (S.mem h)) (det_eq s' t')
  have triv : ∀ h, A h = 1 → A' h = 1 → tg S t.hom h = 1 → tg S t'.hom h = 1 → φ h = 1 := fun h a b c d =>
    Equiv.ext fun x => (hφ h x x).2 (by simp [a, b, c, d])
  have g1 : ∀ h, S.σ h = 1 → tg S t.hom h = 1 ∧ tg S t'.hom h = 1 := fun h e =>
    ⟨(congrArg T e).trans (AutomorphyLiftingStatement.IsHom.one t.hom), (congrArg (fun g => X' * V' 0 g * X'⁻¹) e).trans (AutomorphyLiftingStatement.IsHom.one t'.hom)⟩
  have ref : ∀ c, (c = 1 ∨ IsComplexConjugation₄ c) → ∀ Hs : Set G, (∀ σ ∈ Hs, (T σ = 1 ∧ V 0 σ = 1) ∨ (T σ = T c ∧ V 0 σ = V 0 c)) →
      ∃ x : SLTwoOverSubfield K × SLTwoOverSubfield K', MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) Hs 0 p0 x := by
    intro c hc Hs hH
    obtain ⟨x, hx, ex⟩ : ∃ x ∈ SLTwoOverSubfield K, X * V 0 c * X⁻¹ * x * (T c)⁻¹ = x := by
      rcases hc with rfl | hc
      · exact ⟨1, one_mem _, by simp [AutomorphyLiftingStatement.IsHom.one t.hom, AutomorphyLiftingStatement.IsHom.one h0]⟩
      have cF := EllipticTateModule.ComplexConjugationCMFields.complexConjugation_mem_gal_of_totallyReal tF hc
      have cc := MoretBaillyTheory.WeierstrassNormalFormTorsion.cc_sq hc
      obtain ⟨h, hs, rfl⟩ := lift c cF
      have d := t.det _ cF
      have d' := s.det h
      rw [coe_wc_eq_neg_one_of_Cc hc] at d d'
      refine hA h hs ▸ inv_conj (fun e => p2 ?_) (s.rat h) (t.rat _ cF) ?_ ?_ (by linear_combination -d')
        (by linear_combination -d)
      · exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
          ((CharP.cast_eq_zero_iff (kl p) p 2).1 (by exact_mod_cast e))
      · rw [hA h hs, ← hom_conj h0 X _ cF _ cF, cc]
        exact AutomorphyLiftingStatement.IsHom.one (hom_conj h0 X)
      · rw [← t.hom _ cF _ cF, cc, AutomorphyLiftingStatement.IsHom.one t.hom]
    refine ⟨(⟨x, hx⟩, 1), fun h d => ?_, fun σ hσ h d => (hφ _ _ _).2 ⟨?_, ?_⟩, by simp [N0]⟩
    · have e : S.σ h = 1 := AlgEquiv.ext (sigma_eq_of_decOn S d)
      refine triv h ?_ ?_ (g1 h e).1 (g1 h e).2
      · simp [hA h d.1, e, AutomorphyLiftingStatement.IsHom.one h0]
      · simp [hA' h d.1, e, AutomorphyLiftingStatement.IsHom.one h0']
    · have e : S.σ h = σ := AlgEquiv.ext (sigma_eq_of_decOn S d)
      show A h * x * (T (S.σ h))⁻¹ = x
      rw [hA h d.1, e]
      rcases hH σ hσ with ⟨a, b⟩ | ⟨a, b⟩
      · simp [a, b]
      · rw [a, b, ex]
    · show A' h * 1 * (X' * V' 0 (S.σ h) * X'⁻¹)⁻¹ = 1
      rw [← hA' h d.1, mul_one, mul_inv_cancel]
  obtain ⟨R', sub, dis, cov⟩ := MoretBaillyTheory.WeierstrassNormalFormTorsion.reps F R
  have ex : ∀ P : Ideal Zb, ∃ x : SLTwoOverSubfield K × SLTwoOverSubfield K', P ∈ R' → MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) (loc F P) 0 p0 x := fun P => by
    by_cases hP : P ∈ R'
    · obtain ⟨-, c, hc, h⟩ := hR P (sub hP)
      exact (ref c hc _ h).imp fun _ a _ => a
    · exact ⟨1, fun a => (hP a).elim⟩
  choose x₀ hx₀ using ex
  obtain ⟨F', a, pl, x, gal, tr, aF, ne, fix, lo⟩ := mb F tF R' (fun P hP => (hR P (sub hP)).1) dis _ _ φ (Polynomial.X ^ N - 1)
    (by
      obtain ⟨T₁, h₁⟩ := s.opn
      obtain ⟨T₂, h₂⟩ := s'.opn
      obtain ⟨M₃, f₃, e₃⟩ := t.sm
      obtain ⟨M₄, f₄, e₄⟩ := t'.sm
      obtain ⟨T₃, h₃⟩ := exists_finset_fixing_imp_mem_Gal S M₃ f₃
      obtain ⟨T₄, h₄⟩ := exists_finset_fixing_imp_mem_Gal S M₄ f₄
      exact ⟨T₁ ∪ T₂ ∪ T₃ ∪ T₄, fun h hz => triv h (h₁ h fun z m => hz z (by simp [m])) (h₂ h fun z m => hz z (by simp [m]))
        (e₃ _ (S.mem h) (h₃ h fun z m => hz z (by simp [m]))) (e₄ _ (S.mem h) (h₄ h fun z m => hz z (by simp [m])))⟩)
    (fun x y => by
      obtain ⟨h, hk, e, e'⟩ := goursat_SLTwoOverSubfield Fact.out (CharP.cast_eq_zero (kl l) l) lt S.σ.ker A A' (fun g _ => s.rat g)
        (fun g hg => ⟨s'.rat g, by simpa [show S.σ g = 1 from hg] using s'.det g⟩) s.sur s'.sur
        _ (mul_mem y.1.2 (inv_mem x.1.2)) _ (mul_mem y.2.2 (inv_mem x.2.2))
      exact ⟨h, (S.geo h).2 hk, (hφ _ _ _).2 (by simp [e, e', g1 h hk])⟩)
    (fun _ => 0) (fun _ => 1) (fun _ => p0) x₀ (fun P hP => ⟨one_ne_zero, hx₀ P hP⟩)
    (fun c hc => ⟨0, p0, ref c (.inr hc) {c} fun σ e => .inr (by rw [show σ = c from e]; exact ⟨rfl, rfl⟩)⟩)
  have aN : a ^ N ≠ 1 := fun e => ne (by simp [e])
  have fx : ∀ h, MemPlaceDecompositionGroup pl h → S.σ h ∈ Gal F' → φ h • x = x := fun h hs hg =>
    fix h ⟨hs, fun c hc => (S.act h c).trans (congrArg kc (mem_Gal.1 hg c hc))⟩
  refine ⟨F', a, gal, tr, aF, aN, iso_of s pl aN tr.1 gal.1 aF x.1 fun h hs hg => ((hφ _ _ _).1 (fx h hs hg)).1, ?_,
    fun P hP g hg => ?_⟩
  · obtain ⟨Y, hY⟩ := iso_of (T := fun g => X' * V' 0 g * X'⁻¹) s' pl aN tr.1 gal.1 aF x.2
      fun h hs hg => ((hφ _ _ _).1 (fx h hs hg)).2
    exact ⟨Y * X', fun g hg => by rw [hY g hg]; group⟩
  · obtain ⟨g', hg', P', hP', rfl⟩ := cov P hP
    have m := mul_mem hg hg'
    rw [← mul_smul]
    refine ⟨((lo P' hP').1 _ m).1, fun O hO => ?_⟩
    have c := MoretBaillyTheory.AbsoluteGaloisTransfer.centre_comap_smul hO (g * g')⁻¹
    rw [inv_smul_smul] at c
    have := ((lo P' hP').1 _ (inv_mem m)).2 _ c
    rw [ZeroMemClass.coe_zero, sub_zero, OneMemClass.coe_one, map_one, MoretBaillyTheory.AbsoluteGaloisTransfer.cm_lt] at this
    have e : MoretBaillyTheory.AbsoluteGaloisTransfer.ti (g * g')⁻¹ ((g * g')⁻¹ a) = a := by
      show ((g * g')⁻¹⁻¹ * (g * g')⁻¹) a = a
      rw [inv_mul_cancel, AlgEquiv.one_apply]
    rwa [e] at this
end TotallyRealModularity.D.c
namespace TotallyRealModularity.D
open TotallyRealModularity.D.c in
theorem twistedDworkCurve_implication : CurvePointReduction := by
  intro mb dv N p q l _ _ jp jl Jp Jl Fp Fl Yp Yl F ρb Z S hN p2 pN lN ⟨f, f0, hq⟩ lt mp ml tF hK fz hρ hS
  subst hq
  obtain ⟨Sσ⟩ := DworkFamily.R.sig F
  have N0 : N ≠ 0 := by have := hN.2; omega
  have n0 : (0 : Qb) ^ N ≠ 1 := by simp [N0]
  have l2 : l ≠ 2 := by
    have := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
    nlinarith
  obtain ⟨A, s⟩ := side Sσ Fp hN hK mp
  obtain ⟨A', s'⟩ := side Sσ Fl hN hK (f := 1) (by rwa [pow_one])
  obtain ⟨fp, cp⟩ := finite_Fq_and_card_le_pow (k := kl p) (p := p) f0
  have fl := (finite_Fq_and_card_le_pow (k := kl l) (p := l) one_pos).1
  have rp := (dv N p _ jp Jp Fp Yp F 0 hN p2 mp tF hK (zero_mem _) n0 pN).1
  have rl := (dv N l _ jl Jl Fl Yl F 0 hN l2 ml tF hK (zero_mem _) n0 lN).1
  have t : c.IsRationalInverseCyclotomicDetRep F (IterateFrobeniusFixedField (kl p) p f) fun g => Z⁻¹ * ρb g * Z⁻¹⁻¹ := by
    refine ⟨hom_conj fz.1 _, levelCoprimality_conj (fz.2.imp fun _ h => ⟨h.1, fun g a b => h.2 g ⟨a, b⟩⟩) _, fun g hg => ?_,
      fun g hg => ?_⟩
    · exact (hρ g hg).1
    · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, coe_wc_eq_ek, (hρ g hg).2]
  obtain ⟨F', a, h1, h2, h3, h4, ⟨Y, hY⟩, h6⟩ := main mb p2 N0 tF Sσ ((Nat.pow_le_pow_left cp 2).trans_lt lt) s s' t
    (AutomorphyLiftingStatement.IsHom.red rp.1) (AutomorphyLiftingStatement.IsHom.red rl.1) (PolarisedDeformation.th2.sm_red_of_isRep rl) S fun P hP => by
      obtain ⟨m, c, hc, h⟩ := hS P hP
      exact ⟨m, c, hc, fun σ hσ => (h σ hσ).imp (fun e => ⟨by simp [e.1], e.2⟩) fun e => ⟨by rw [e.1], e.2⟩⟩
  exact ⟨F', a, h1, h2, h3, h4, ⟨Y * Z⁻¹, fun g hg => by rw [hY g hg]; group⟩, h6⟩
end TotallyRealModularity.D
end
end
