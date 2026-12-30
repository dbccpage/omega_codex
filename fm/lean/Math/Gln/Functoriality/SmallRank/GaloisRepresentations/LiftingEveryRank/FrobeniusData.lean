import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AttachedRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting.E.HalfExponentFrobenius
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem hp_HP (hn : 0 < n) (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    UnitaryTraceFormula.NormalizedHeckePolynomial n (pt K P hP).v (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)) = hp π (hf n) P hP := by
  have q : ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) = (GaloisComparison.qq K P : ℂ) := by
    rw [SymplecticTransfer.qv, Complex.ofReal_natCast, ka.absNorm_pt]
  have e : (((n - 1 : ℕ) : ℤ) : ℂ) = (n : ℂ) - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hp, hf, q, e]

def tF (π : Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun α => (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) * α else 0

lemma hp_eq (π : Cusp K (Fin n)) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    hp π e P hP = AutomorphicRepresentationsGL.polyOf (tF π e P) := by
  simp only [hp, tF, hP, dite_true, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Function.comp_def]

lemma isAttachedHalfExponent_iff_hasFr {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} :
    IsAttachedHalfExponent π ι e R ↔ IsRep (Gal K) R ∧ AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (Sph π) ∧ AutomorphicRepresentationsGL.HasFr K ι (gen R) (tF π e) := by
  constructor
  · rintro ⟨r, B, h⟩
    exact ⟨r, ⟨B, fun P m o => (h P m o).1⟩, B, fun P m o =>
      ⟨ka.unram_gen.2 (h P m o).2.1, fun φ hφ => ((h P m o).2.2 φ hφ).trans (hp_eq π e m)⟩⟩
  · rintro ⟨r, ⟨B, s⟩, B', f⟩
    refine ⟨r, B ∪ B', fun P m o => ⟨s P m fun p hp => o p (Finset.mem_union_left _ hp), ?_⟩⟩
    have f := f P m fun p hp => o p (Finset.mem_union_right _ hp)
    exact ⟨ka.unram_gen.1 f.1, fun φ hφ => (f.2 φ hφ).trans (hp_eq π e m).symm⟩

end AutomorphyLifting.E.HalfExponentFrobenius
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HalfExponentFrobenius
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma half_ne {q : ℂ} (q0 : q ≠ 0) (z : ℂ) : q ^ z ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, q0]

lemma half_id {q : ℂ} (q0 : q ≠ 0) (c : ℕ) (x : ℂ) :
    (q ^ (((c : ℤ) : ℂ) / 2) * x)⁻¹ * q ^ c = q ^ (((c : ℤ) : ℂ) / 2) * x⁻¹ := by
  have hh : q ^ c = q ^ (((c : ℤ) : ℂ) / 2) * q ^ (((c : ℤ) : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ q0, add_halves, Int.cast_natCast, Complex.cpow_natCast]
  have := half_ne q0 (((c : ℤ) : ℂ) / 2)
  rw [hh, mul_inv]
  field_simp

theorem cj_eq_self_of_isAttachedHalfExponent (hAt : AutomorphyLifting.E.At) (gl : BaseChangeAndInduction.Glob) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G}
    {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) {π' : Cusp K' (Fin n)} (hn : 0 < n)
    (u : π'.Unitary) {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (r : IsRep (Gal K) R) (h' : IsAttachedHalfExponent π' ι e R) :
    π'.cj σ = π' := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hsk : ∀ g, g ∈ Gal K' ↔ s * g * s⁻¹ ∈ Gal K' := fun g => by
    by_cases hg : g ∈ Gal K
    · have hc : s * g * s⁻¹ ∈ Gal K := mul_mem (mul_mem C.mem hg) (inv_mem C.mem)
      rw [← hξ ⟨g, hg⟩, ← hξ ⟨_, hc⟩]
      have : (⟨s * g * s⁻¹, hc⟩ : Gal K) = ⟨s, C.mem⟩ * ⟨g, hg⟩ * ⟨s, C.mem⟩⁻¹ := rfl
      rw [this, map_mul, map_mul, map_inv, mul_comm (ξ ⟨s, C.mem⟩) (ξ ⟨g, hg⟩), mul_inv_cancel_right]
    · refine ⟨fun h => absurd (Gal_anti C.le h) hg, fun h => absurd ?_ hg⟩
      have := mul_mem (mul_mem (inv_mem C.mem) (Gal_anti C.le h)) C.mem
      simpa [mul_assoc] using this
  obtain ⟨r', -, f⟩ := isAttachedHalfExponent_iff_hasFr.1 h'
  have f2 := ka.hasFr_conj r.1.gen (Gal_anti C.le) C.mem hsk f
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K' ι (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r') f2
  have ev := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj gl {AutomorphicTensorProduct.cf π' hn} σ)) s
  have hq : ∀ P, GaloisComparison.qq K' (s • P) = GaloisComparison.qq K' P := fun P => AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
  have key : ∀ v w : AutomorphicTensorProduct.Pl K', AutomorphicTensorProduct.below σ.toRingHom w = v →
      AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI σ {AutomorphicTensorProduct.cf π' hn}) (AutomorphicTensorProduct.below σ.toRingHom w) = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π' hn} w →
      AutomorphicTensorProduct.sat ((π'.cj σ).loc v) = AutomorphicTensorProduct.sat (π'.loc w) := by
    rintro v w rfl h
    simpa [AutomorphicTensorProduct.satI, BaseChangeAndInduction.cjI] using h
  have ac : IsAttachedHalfExponent (π'.cj σ) ι e R := isAttachedHalfExponent_iff_hasFr.2 ⟨r', ka.sph_AE _, F.2.1 _ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono ev fun P m h => by
    simp only [tF, m, WeilDeligneTheory.smul_max m s, dite_true, hq]
    exact congrArg (Multiset.map _) (key _ _ (ka.below_pt C.res P m) (h (WeilDeligneTheory.smul_max m s))).symm)⟩
  exact ((hAt l n K' ι π' e R).2 hn u h').2.2.2.2.2.1 _ (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u σ) ac

theorem isAttachedHalfExponent_tw_pow_neg (gl : BaseChangeAndInduction.Glob) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'}
    {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) {χ : Gal K →* ℂˣ} (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K')
    (aη : AutomorphicRepresentationsGL.IsArt χ η) {ι : Ql l ≃+* ℂ} {a₁ : Cusp K (Fin n)} (hn : 0 < n) {e : ℤ} {r₀ R₁ : Rep n (Ol l)}
    (h0 : IsAttachedHalfExponent a₁ ι e r₀) (r1 : IsRep (Gal K) R₁) (X : GL (Fin n) (Ql l)) {c : G → Ql l}
    (hB : ∀ g ∈ Gal K, (gen r₀ g).val = c g • (X * gen R₁ g * X⁻¹).val) (j : ℕ)
    (hj : ∀ g (hg : g ∈ Gal K), ι (c g) = ((χ ⟨g, hg⟩ : ℂˣ) : ℂ) ^ j) :
    IsAttachedHalfExponent (a₁.tw (η.pow (-(j : ℤ)))) ι e R₁ := by
  have fd' : FiniteDimensional ℚ K' := inferInstance
  obtain ⟨-, -, f⟩ := isAttachedHalfExponent_iff_hasFr.1 h0
  have tw := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_tw gl {AutomorphicTensorProduct.cf a₁ hn} (η.pow (-(j : ℤ))))
  obtain ⟨B, hB'⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f tw) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K' fd')
  refine isAttachedHalfExponent_iff_hasFr.2 ⟨r1, ka.sph_AE _, B, fun P m o => ?_⟩
  obtain ⟨⟨⟨un, fr⟩, ht⟩, ram⟩ := hB' P m o
  have cne : ∀ g ∈ Gal K, c g ≠ 0 := fun g hg h0' => by
    have := congrArg ι h0'
    rw [hj g hg, map_zero] at this
    exact pow_ne_zero _ (Units.ne_zero _) this
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have c1 : c g = 1 := ι.injective (by rw [hj g hg.2, (hχ _).2 (ram hg.1), Units.val_one, one_pow, map_one])
    have e := hB g hg.2
    rw [un g hg, c1, one_smul, Units.val_one] at e
    have h1 : X * gen R₁ g * X⁻¹ = 1 := Units.ext e.symm
    calc gen R₁ g = X⁻¹ * (X * gen R₁ g * X⁻¹) * X := by group
      _ = 1 := by rw [h1]; group
  · have hφi := inv_mem hφ.1
    have cp := ka.charpoly_map_of_smul_conj X (cne _ hφi) ι ((congrArg (fun M => Polynomial.map ι.toRingHom (Matrix.charpoly M))
      (hB _ hφi)).symm.trans (fr φ hφ))
    refine cp.trans (congrArg _ ?_)
    have ef := ka.eta_frob fd' hχ aη m (fun x hx => ram hx.1) hφ
    have key : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI (AutomorphicTensorProduct.twI (η.pow (-(j : ℤ))) {AutomorphicTensorProduct.cf a₁ hn}) v =
        (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a₁ hn} v).map (· * ((η.pow (-(j : ℤ))).loc v (SymplecticTransfer.unif v) : ℂ)) →
        η.loc v (SymplecticTransfer.unif v) = (χ ⟨φ, hφ.1⟩)⁻¹ →
        AutomorphicTensorProduct.sat ((a₁.tw (η.pow (-(j : ℤ)))).loc v) =
          (AutomorphicTensorProduct.sat (a₁.loc v)).map (· * ((χ ⟨φ, hφ.1⟩ : ℂˣ) : ℂ) ^ j) := by
      intro v h2 e2
      simp only [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.twI, Multiset.map_singleton, Multiset.singleton_bind] at h2
      rw [h2, ka.loc_pow, e2]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp [zpow_neg]
    have k2 := key _ (ht m) ef
    simp only [tF, m, dite_true]
    rw [k2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    rw [hj _ hφi, show (⟨φ⁻¹, hφi⟩ : Gal K) = (⟨φ, hφ.1⟩ : Gal K)⁻¹ from rfl, map_inv,
      Units.val_inv_eq_inv_val, inv_pow, inv_inv]
    ring

lemma charpoly_conj_eq_charpoly_smul_inv {K : Fld} {T : Rep n (Ql l)} (hT : IsHom (Gal K) T) {c₀ : G}
    (pol : Pol (kp K) K (eps l) T) (m0 : c₀ ∈ Gal (kp K)) (n0 : c₀ ∉ Gal K)
    (hsk : ∀ g, g ∈ Gal K ↔ c₀ * g * c₀⁻¹ ∈ Gal K) (ι : Ql l ≃+* ℂ) {g : G} (hg : g ∈ Gal K) :
    (T (c₀ * g * c₀⁻¹)).val.charpoly = ((eps l g ^ (n - 1))⁻¹ • (T g⁻¹).val).charpoly := by
  refine ka.charpoly_eq_of_trace_pow_eq₂ ι.toRingHom fun k => ?_
  have hk : g ^ k ∈ Gal K := pow_mem hg k
  have p1 := pol c₀ m0 n0 _ hk
  have ne : eps l (g ^ k) ^ (n - 1) ≠ 0 := pow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _)
  have e1 : (T (c₀ * g * c₀⁻¹)).val ^ k = (T (c₀ * g ^ k * c₀⁻¹)).val := by
    rw [← Units.val_pow_eq_pow_val, ← hT.pow ((hsk g).1 hg), conj_pow]
  have e2 : (T g⁻¹).val ^ k = (T (g ^ k)⁻¹).val := by
    rw [← Units.val_pow_eq_pow_val, ← hT.pow (inv_mem hg), inv_pow]
  rw [e1, _root_.smul_pow, Matrix.trace_smul, e2, ← p1, smul_eq_mul, ka.eps_pow']
  have h0 : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
  rw [← mul_assoc, inv_pow, ← pow_mul, ← pow_mul, mul_comm (n - 1) k,
    inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem conjSelfDual_of_isAttachedHalfExponent (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] [IsCMField K] (cm : CM (kp K) K)
    {a : Cusp K (Fin n)} (hn : 0 < n) (u : a.Unitary) {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)}
    (r : IsRep (Gal K) R) (pol : Pol (kp K) K (eps l) (gen R)) (h : IsAttachedHalfExponent a ι (hf n) R) : IsUnitaryConjSelfDual a := by
  obtain ⟨c₀, hc⟩ := ka.exists_conj
  have m0 : c₀ ∈ Gal (kp K) := PolarisedDeformation.kb.conj_mem hc
  have n0 : c₀ ∉ Gal K := cm.cx c₀ hc
  have nor : ∀ g ∈ Gal (kp K), ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K := fun g hg x hx => by
    by_cases a' : g ∈ Gal K
    · exact mul_mem (mul_mem a' hx) (inv_mem a')
    · have l' := Gal_anti cm.le
      refine cm.two _ (mul_mem hg (l' hx)) _ (inv_mem hg) (fun z => a' ?_) (fun z => a' (by simpa using inv_mem z))
      simpa using mul_mem z (inv_mem hx)
  have hsk : ∀ g, g ∈ Gal K ↔ c₀ * g * c₀⁻¹ ∈ Gal K := fun g => ⟨nor c₀ m0 g, fun hg => by
    have := nor c₀⁻¹ (inv_mem m0) _ hg
    simpa [mul_assoc] using this⟩
  set cc : K ≃+* K := (IsCMField.complexConj K).toRingEquiv
  have hres : ∀ x : K, ((cc x : K) : Qb) = c₀ x := fun x => AutomorphicRepresentationsGL.La.cc_eq hc x
  obtain ⟨rr, -, f⟩ := isAttachedHalfExponent_iff_hasFr.1 h
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF a (hf n)) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rr) f
  have fc := F.2.2.2.2.2.1 c₀ hsk
  have A4 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj gl {AutomorphicTensorProduct.cf a hn} cc)) c₀
  have A5 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_dual gl {AutomorphicTensorProduct.cf a hn})
  have key4 : ∀ v w : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.below cc.toRingHom w = v →
      AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI cc {AutomorphicTensorProduct.cf a hn}) (AutomorphicTensorProduct.below cc.toRingHom w) = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} w →
      AutomorphicTensorProduct.sat ((a.cj cc).loc v) = AutomorphicTensorProduct.sat (a.loc w) := by
    rintro v w rfl h; simpa [AutomorphicTensorProduct.satI, BaseChangeAndInduction.cjI] using h
  have key5 : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI (AutomorphicTensorProduct.dualI {AutomorphicTensorProduct.cf a hn}) v = (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} v).map (·⁻¹) →
      AutomorphicTensorProduct.sat (a.dual.loc v) = (AutomorphicTensorProduct.sat (a.loc v)).map (·⁻¹) := by
    intro v h; simpa [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.dualI] using h
  have E : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal,
      AutomorphicTensorProduct.sat ((a.cj cc).loc (pt K P hP).v) = AutomorphicTensorProduct.sat (a.dual.loc (pt K P hP).v) := by
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f fc) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and A4 A5))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l))) fun P m H hP => ?_
    obtain ⟨⟨⟨⟨-, f1⟩, ⟨-, f2⟩⟩, ⟨a4, a5⟩⟩, nl⟩ := H
    have := m
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    have e4 := key4 _ _ (ka.below_pt hres P m) (a4 (WeilDeligneTheory.smul_max m c₀))
    have e5 := key5 _ (a5 m)
    rw [e4, e5]
    have g1 := f1 φ hφ
    have g2 := f2 φ hφ
    rw [charpoly_conj_eq_charpoly_smul_inv rr.1.gen pol m0 n0 hsk ι (inv_mem hφ.1), inv_inv] at g2
    rw [← Matrix.charpoly_map, ka.charpoly_eq_poly_of_roots] at g1
    have hi : ((gen R φ⁻¹).val.map ι) * ((gen R φ).val.map ι) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, ← rr.1.gen _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel,
        (rr.1.gen).one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have cpi := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ (ka.charpoly_eq_poly_of_roots _) hi
    have M1 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g1
    have e6 : ((eps l φ⁻¹ ^ (n - 1))⁻¹ • (gen R φ).val).map ι.toRingHom =
        ι (eps l φ⁻¹ ^ (n - 1))⁻¹ • (gen R φ).val.map ι := by ext i j; simp
    rw [← Matrix.charpoly_map, e6, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ cpi] at g2
    have M2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g2
    rw [show ((gen R φ⁻¹).val.map ι).charpoly.roots = tF a (hf n) P from M1] at M2
    have hw : φ⁻¹ ∈ WeilDeligneTheory.WW K P := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
    have ep : eps l φ⁻¹ = ((GaloisComparison.qq K P : Ql l))⁻¹ := by
      rw [WeilDeligneTheory.eps_W nl hw, WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, zpow_neg_one]
    have hq : GaloisComparison.qq K (c₀ • P) = GaloisComparison.qq K P := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
    have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
    rw [ep, inv_pow, inv_inv, map_pow, map_natCast] at M2
    simp only [tF, m, WeilDeligneTheory.smul_max m c₀, dite_true, hq] at M2
    refine (Multiset.map_injective (mul_right_injective₀ (half_ne q0 (((hf n : ℤ) : ℂ) / 2)))) ?_
    rw [← M2, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    exact half_id q0 _ _
  refine ⟨u, inferInstance, ?_⟩
  have uc : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf (a.cj cc) hn} := by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u cc
  have ud : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf a.dual hn} := by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.Cusp.Unitary.dual u
  refine eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 (hS K _ _ uc ud ?_)))).2
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof E] with w hw
  have key : ∀ v : AutomorphicTensorProduct.Pl K, (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v = v →
      AutomorphicTensorProduct.sat ((a.cj cc).loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) =
        AutomorphicTensorProduct.sat (a.dual.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) →
      AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (a.cj cc) hn} v = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a.dual hn} v := by
    rintro v rfl h
    simpa [AutomorphicTensorProduct.satI] using h
  exact key w (ka.place_point_of_place w) (hw (WeilDeligneTheory.ptV K w).max)

end AutomorphyLifting.E.HalfExponentFrobenius
end
end
