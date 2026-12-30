import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualTwist
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.ResidualTwistData
open TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]

theorem th_val (c : ℤ) (g : G) : ((th l c g : Ol l) : Ql l) = eps l g ^ c := by
  rw [← WeilDeligneTheory.A.coe_integralUnit_inclusion, th, map_zpow, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem gen_tw (r : Rep 2 (Ol l)) (c : ℤ) (g : G) :
    (gen (TensorProductLifting.tw r (th l c)) g).val = eps l g ^ c • (gen r g).val := by
  rw [← th_val]; exact map_tw _ r _ g

theorem rep_t {H : Subgroup G} {r : Rep 2 (Ol l)} (h : IsRep H r) (c : ℤ) : IsRep H (TensorProductLifting.tw r (th l c)) :=
  AutomorphicRepresentationsGL.rep_tw h (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter c)

theorem th_eq_one_of_mem_Ine {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) (c : ℤ) : th l c g = 1 := by
  refine Units.ext (Subtype.ext ?_)
  rw [th_val, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hl hg]
  simp

theorem tw_one {r : Rep 2 (Ol l)} {g : G} (c : ℤ) (h : th l c g = 1) (h' : r g = 1) : TensorProductLifting.tw r (th l c) g = 1 := by
  show TensorProductLifting.dg _ g * r g = 1
  rw [h', mul_one]
  refine Units.ext ?_
  ext i j
  simp [TensorProductLifting.dg, h, Matrix.one_apply, Matrix.diagonal_apply]

theorem det_of {F : Fld} (tF : TR F) {r : Rep 2 (Ol l)} (hr : IsRep (Gal F) r) {u n : ℕ} (hu : Odd u) (hn : 0 < n)
    (hd : ∀ g ∈ Gal F, ((gen r g).val.det * eps l g ^ u) ^ n = 1) (ho : ∀ c, EllipticTateModule.IsComplexConjugation₄ c → (gen r c).val.det = -1) :
    ∃ N : Fld, TR N ∧ SolStep F N ∧ ∀ g ∈ Gal N, (gen r g).val.det * eps l g ^ u = 1 := by
  have fF := tF.1
  let f : Gal F →* (Ql l)ˣ := MonoidHom.mk' (fun x => Matrix.GeneralLinearGroup.det (gen r x) * WeilDeligneTheory.A.uq l (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l x) ^ u)
    fun a b => by
      have e : gen r ((a : G) * b) = gen r a * gen r b := by
        simp only [gen, show r ((a : G) * b) = r a * r b from hr.1 _ a.2 _ b.2, map_mul]
      simp only [Subgroup.coe_mul, e, map_mul, mul_pow]
      exact mul_mul_mul_comm _ _ _ _
  have fv : ∀ x : Gal F, ((f x : (Ql l)ˣ) : Ql l) = (gen r x).val.det * eps l x ^ u := fun x => by
    show ((Matrix.GeneralLinearGroup.det (gen r x) * WeilDeligneTheory.A.uq l (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l x) ^ u : (Ql l)ˣ) : Ql l) = _
    rw [Units.val_mul, Units.val_pow_eq_pow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
    rfl
  have c1 : ContinuousOn (fun g => (gen r g).val.det * eps l g ^ u) (Gal F : Set G) :=
    (Continuous.matrix_det continuous_id |>.comp_continuousOn hr.2).mul
      ((WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter.2.congr fun g _ => (WeilDeligneTheory.A.coe_integralCyclotomicCharacter g).symm).pow u)
  obtain ⟨N₀, f₀, h₀⟩ := DworkFamily.SatakeParameterLemmas.const_near (F := F) (fun g => (gen r g).val.det * eps l g ^ u) 1 (Gal F : Set G) c1
    (by have := fv 1; rw [map_one] at this; exact this.symm)
    (((Polynomial.nthRootsFinset n (1 : Ql l)).finite_toSet).subset (by
      rintro _ ⟨g, hg, rfl⟩
      exact (Polynomial.mem_nthRootsFinset hn 1).2 (hd g hg)))
  let K : Subgroup G := f.ker.map (Gal F).subtype
  have mK : ∀ g, g ∈ K ↔ ∃ h : g ∈ Gal F, (gen r g).val.det * eps l g ^ u = 1 := fun g => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : f x = 1 := hx
      exact ⟨x.2, (fv x).symm.trans (by rw [h1]; rfl)⟩
    · rintro ⟨h, e⟩
      exact ⟨⟨g, h⟩, MonoidHom.mem_ker.2 (Units.ext (by rw [fv]; exact e)), rfl⟩
  obtain ⟨E, fE, hE⟩ := SLTwoPerfect.fix (L := F ⊔ N₀) K fun g hg => by
    have := mem_Gal_sup.1 hg
    exact (mK g).2 ⟨this.1, h₀ g this.1 this.2⟩
  have le : Gal E ≤ Gal F := by rw [hE]; exact fun g hg => ((mK g).1 hg).1
  have e : (Gal E).subgroupOf (Gal F) = f.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, hE, mK, MonoidHom.mem_ker]
    exact ⟨fun ⟨_, h⟩ => Units.ext (by rw [fv]; exact h), fun h => ⟨x.2, by rw [← fv, h]; rfl⟩⟩
  refine ⟨E, SLTwoPerfect.tr_of fE fun c hc => ?_, ⟨SLTwoPerfect.gal_le le, fE, ?_⟩, fun g hg => ?_⟩
  · rw [hE]
    refine (mK c).2 ⟨SLTwoPerfect.cc_mem tF hc, ?_⟩
    rw [ho c hc, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc, hu.neg_one_pow]
    simp
  · rw [e]
    exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective f)⟩
  · rw [hE] at hg
    exact ((mK g).1 hg).2
theorem sr1 (z t : ℂ) : (X - C z).scaleRoots t = X - C (t * z) := by
  ext i
  rcases i with _ | _ | i <;> simp [coeff_X, coeff_C, mul_comm]

theorem scaleRoots_prod_X_sub_C (a : Multiset ℂ) (b : ℂ → ℂ) (t : ℂ) :
    ((a.map fun z => X - C (b z)).prod).scaleRoots t = (a.map fun z => X - C (t * b z)).prod := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_scaleRoots_of_noZeroDivisors, ih, sr1]

theorem sr2 (a b t : ℂ) : (X ^ 2 - C a * X + C b : ℂ[X]).scaleRoots t = X ^ 2 - C (t * a) * X + C (t ^ 2 * b) := by
  have nd : (X ^ 2 - C a * X + C b : ℂ[X]).natDegree = 2 := by
    have := natDegree_quadratic (R := ℂ) (a := 1) (b := -a) (c := b) one_ne_zero
    simpa [sub_eq_add_neg] using this
  ext i
  rw [coeff_scaleRoots, nd]
  rcases i with _ | _ | _ | i <;> simp [coeff_X, coeff_C, -map_mul, -map_pow] <;> ring

theorem charpoly_map_eq_prod_of_twist (ι : Ql l ≃+* ℂ) {M N : Matrix (Fin 2) (Fin 2) (Ql l)} {t : Ql l} (e : M = t • N) {a : Multiset ℂ} {b : ℂ}
    (h : N.charpoly.map ι.toRingHom = (a.map fun z => X - C (b * z)).prod) :
    M.charpoly.map ι.toRingHom = (a.map fun z => X - C (ι t * b * z)).prod := by
  have e1 : M.charpoly.map ι.toRingHom = (N.charpoly.map ι.toRingHom).scaleRoots (ι t) := by
    rw [e, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, sr2,
      Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin]
    simp
  rw [e1, h, scaleRoots_prod_X_sub_C a (fun z => b * z)]
  simp only [mul_assoc]

theorem potCrystallineOddWeightRep_twist_of_geom {p m : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] [IsTotallyReal F] {r : Rep 2 (Ol p)}
    (g : G.FontaineMazurStatements.IsGeometricParallelWeight (2 * m + 1) F r) :
    IsRep (Gal F) r ∧ PotCrystallineOddWeightRep (2 * m + 1) (-(m : ℤ)) F (TensorProductLifting.tw r (th p (m : ℤ))) := by
  have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep g.rep hX
  have tF : TR F := ⟨inferInstance, inferInstance⟩
  refine ⟨hr, rep_t hr _, ?_, fun P hP hl => ?_, ?_, fun P hP hl => ?_⟩
  · obtain ⟨B, hB⟩ := g.unr
    refine ⟨insert p B, fun P hP ho x hx => tw_one _ (th_eq_one_of_mem_Ine hP (ho p (Finset.mem_insert_self _ _) Fact.out) hx.1 _)
      (hB P hP (fun q hq => ho q (Finset.mem_insert_of_mem hq)) x hx)⟩
  · obtain ⟨N, fN, h⟩ := DworkFamily.SatakeParameterLemmas.fin_lift g.rep hX (P := P) (by
      have := (g.fin P hP hl).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this)
    exact ⟨N, fN, fun x hx => tw_one _ (th_eq_one_of_mem_Ine hP hl hx.1.1 _) (h x hx)⟩
  · obtain ⟨n, hn, hd⟩ := g.det
    obtain ⟨N, tN, sN, h⟩ := det_of tF hr (u := 2 * m + 1) (n := n) ⟨m, rfl⟩ hn hd g.odd
    refine ⟨N, tN, sN, fun x hx => ?_⟩
    rw [gen_tw, Matrix.det_smul, Fintype.card_fin, ← h x hx, zpow_natCast]
    ring
  · obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := g.pcr P hP hl
    have e : ∀ x, eps p x ^ (-(m : ℤ)) * ((th p (m : ℤ) x : Ol p) : Ql p) = 1 := fun x => by
      rw [th_val, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero _ (DworkFamily.SatakeParameterLemmas.eps_ne x))
    refine ⟨⟨F', le, fd, (PolarisedDeformation.mk1.tw_of (k := F') (P := P) (m : ℤ) e r).1 ⟨⟨fd, hP, hl, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩⟩, ?_⟩
    have := (PolarisedDeformation.mk1.tw_of (k := F) (P := P) (m : ℤ) e r).2 (fun _ => {0, ((2 * m + 1 : ℕ) : ℤ)})
      ⟨⟨inferInstance, hP, hl, hr.mono inf_le_right⟩, hd⟩
    have e2 : (fun _ : Qb →+* Ql p => (Multiset.range 2).map fun j : ℕ => -(m : ℤ) + ((2 * m + 1 : ℕ) : ℤ) * j) =
        fun j => ((fun _ : Qb →+* Ql p => ({0, ((2 * m + 1 : ℕ) : ℤ)} : Multiset ℤ)) j).map (· - (m : ℤ)) := by
      funext _
      simp [Multiset.range_succ, sub_eq_add_neg, add_comm]
      exact Multiset.pair_comm _ _
    rw [e2]
    exact this
theorem apM_two (u : ℕ) : PolarisedDeformation.apM 2 u = {(u : ℂ) / 2, -(u : ℂ) / 2} := by
  have e : PolarisedDeformation.apM 2 u = ({(u : ℂ) * (((0 : ℕ) : ℂ) - (((2 : ℕ) : ℂ) - 1) / 2),
      (u : ℂ) * (((1 : ℕ) : ℂ) - (((2 : ℕ) : ℂ) - 1) / 2)} : Multiset ℂ) := rfl
  have a : (u : ℂ) * (((0 : ℕ) : ℂ) - (((2 : ℕ) : ℂ) - 1) / 2) = -(u : ℂ) / 2 := by push_cast; ring
  have b : (u : ℂ) * (((1 : ℕ) : ℂ) - (((2 : ℕ) : ℂ) - 1) / 2) = (u : ℂ) / 2 := by push_cast; ring
  rw [e, a, b, Multiset.pair_comm]

theorem sq_pow (q m : ℕ) : (q : ℂ) ^ m * ((√(q : ℝ) : ℝ) : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ (2 * m + 1) := by
  have e : (q : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    simp
  rw [pow_succ, pow_mul]
  nth_rw 1 [e]

theorem frob_of (ι : Ql l ≃+* ℂ) (m : ℕ) {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {r : Rep 2 (Ol l)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {s : G} (hs : IsFrob F P s)
    (h : (gen (TensorProductLifting.tw r (th l (m : ℤ))) s⁻¹).val.charpoly.map ι.toRingHom = TotallyRealModularity.hp2 π P hP) :
    (gen r s⁻¹).val.charpoly.map ι.toRingHom = ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)).map fun z =>
      X - C (((√(GaloisComparison.qq F P : ℝ) : ℝ) : ℂ) ^ (2 * m + 1) * z)).prod := by
  have q := LocalLiftingRing.B.eps_frob hP hl hs
  have e : (gen r s⁻¹).val = eps l s ^ m • (gen (TensorProductLifting.tw r (th l (m : ℤ))) s⁻¹).val := by
    rw [gen_tw, smul_smul, zpow_natCast, ← mul_pow, ← LocalLiftingRing.B.eps_mul, mul_inv_cancel, GaloisComparison.eps_one]
    simp
  have := charpoly_map_eq_prod_of_twist ι e h
  rw [this, q]
  simp only [map_pow, map_natCast, sq_pow]
end TotallyRealModularity.ResidualTwistData
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.G
theorem fontaineMazur_of_oddWeight (h : FontaineMazurOddWeight 6 entriesInPrimeField) (k : LgK) (u : RamanujanSelberg.Up) : FontaineMazurStatements.FontaineMazurParallelWeight := by
  intro p n _ F _ _ ι r h7 hodd hnd g ⟨Y, y1, y2⟩
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨hr, tg⟩ := ResidualTwistData.potCrystallineOddWeightRep_twist_of_geom g
  have rs := ResidualTwistData.auxiliaryCharacterExistence_twist_bot (c := (m : ℤ)) (by omega) hr (ResidualTwistData.rep_t hr _) y1 y2
  obtain ⟨π, ⟨hU, hA, -⟩, B, hB⟩ := h p (2 * m + 1) (-(m : ℤ)) F ι _ ⊥ Y (by omega) ⟨inferInstance, inferInstance⟩
    ⟨m, rfl⟩ hnd (by push_cast; ring) tg rs
  obtain ⟨⟨m', hm, φ, hφ⟩, e, fs, fi⟩ := u F ⟨⟨2, π⟩, two_pos, hU⟩
  obtain rfl : m' = 2 := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨φ, hφ, fun τ => ?_, insert p B, fun P v hP ho hv => ?_⟩
  · have := fi τ
    rw [show π.inf τ = PolarisedDeformation.apM 2 (2 * m + 1) from hA τ, ResidualTwistData.apM_two] at this
    exact this
  · obtain ⟨⟨_, s⟩, hf⟩ := hB P hP fun q hq => ho q (Finset.mem_insert_of_mem hq)
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have q := DworkFamily.SatakeParameterLemmas.q_eq hv
    simp only [q]
    subst e
    refine ⟨_, fs' _ s, fun x hx => ?_⟩
    exact ResidualTwistData.frob_of ι m hP (ho p (Finset.mem_insert_self _ _) Fact.out) hx (hf.2 x hx)
end TotallyRealModularity.G
end
end
