import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularCentralisers
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.AdelicEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNorm
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.TwistedClasses
section
open scoped NumberField Topology Classical ENNReal Pointwise
open MeasureTheory Filter
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
noncomputable section
namespace SimpleTraceFormula
theorem gcVol : GcVol := by
  intro T _ _ _ _ ν _ Λ Λ' _ E E' le h0 hE hE'
  have : Countable Λ := (Subgroup.inclusion_injective le).countable
  let S := Λ.subgroupOf Λ'
  have : S.FiniteIndex := ⟨h0⟩
  have : Fintype (Λ' ⧸ S) := Fintype.ofFinite _
  let e : (Λ' ⧸ S) × Λ ≃ Λ' := .ofBijective (fun p => p.1.out * Subgroup.inclusion le p.2) ⟨fun p q e => by
      have m : ∀ x : Λ, Subgroup.inclusion le x ∈ S := fun x => x.2
      have : p.1 = q.1 := by
        simpa [QuotientGroup.mk_mul_of_mem _ (m _)] using congrArg (QuotientGroup.mk (s := S)) e
      exact Prod.ext this (Subgroup.inclusion_injective le (mul_left_cancel (a := p.1.out) (by simpa [this] using e))),
    fun g => by
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul S g
      exact ⟨(g, ⟨h.1⁻¹, Λ.inv_mem h.2⟩), by
        show (g : Λ' ⧸ S).out * _ = _
        rw [hh, mul_assoc]; exact (congrArg (g * ·) (Subtype.ext (mul_inv_cancel _))).trans (mul_one g)⟩⟩
  rw [hE.measure_eq_tsum E', ← e.tsum_eq, ENNReal.tsum_prod', tsum_fintype]
  have : ∀ q : Λ' ⧸ S, ∑' l : Λ, ν (e (q, l) • E' ∩ E) = ν E := fun q => by
    rw [← measure_smul ν (q.out⁻¹ : Λ') E, hE'.measure_eq_tsum']
    refine tsum_congr fun l => ?_
    rw [← measure_smul ν (q.out⁻¹ : Λ'), Set.smul_set_inter, Set.inter_comm]
    congr 2
    show q.out⁻¹ • (q.out * Subgroup.inclusion le l) • E' = _
    rw [smul_smul, inv_mul_cancel_left]; rfl
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]; rfl
theorem gcIdx : GcIdx := by
  intro K _ _ n hn sf c hc m γ
  have pw : (scA (aI ((m + 1) * c)) : GA K (Fin n)) = scA (aI c) ^ (m + 1) := by
    rw [← GeometricComparison.scalarIdele_natCast_mul]; push_cast; rfl
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  have le : Gam K n ((m + 1) * c) ≤ Gam K n c := sup_le_sup_left (Subgroup.zpowers_le.2 (pw ▸ ⟨(m + 1 : ℕ), zpow_natCast _ _⟩)) _
  refine ⟨fun x h => le h, ?_⟩
  choose p hp up using fun x : Gam K n c => (sf.mem hn c hc x.1).1 x.2
  have cm : ∀ (k : ℤ) g, Commute ((scA (aI c) : GA K (Fin n)) ^ k) g := fun k g => (GeometricComparison.commute_scalarIdele _ g).zpow_left k
  let φ : Gam K n c →* Multiplicative (ZMod (m + 1)) := MonoidHom.mk' (fun x => .ofAdd ((p x).2 : ZMod (m + 1))) fun x y => by
    rw [← up (x * y) ((p x).1 * (p y).1, (p x).2 + (p y).2) (by
      show x.1 * y.1 = _
      rw [hp x, hp y, map_mul, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (_ ^ _), (cm _ _).eq, mul_assoc])]
    simp
  let ψ : (Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)) →* Multiplicative (ZMod (m + 1)) :=
    φ.comp (((Subgroup.subtype _).comp (Subgroup.subtype _)).codRestrict _ fun x => x.2)
  have k : ((Gam K n ((m + 1) * c)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ))).subgroupOf _ = ψ.ker := Subgroup.ext fun x => by
    show x.1.1 ∈ Gam K n _ ↔ ((p ⟨x.1.1, x.2⟩).2 : ZMod (m + 1)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      obtain ⟨q, e, -⟩ := (sf.mem hn _ hc' _).1 h
      rw [← up ⟨x.1.1, x.2⟩ (q.1, (m + 1 : ℕ) * q.2) (by
        show x.1.1 = rationalToAdelicGL₄ K _ q.1 * scA (aI c) ^ (((m + 1 : ℕ) : ℤ) * q.2)
        rw [zpow_mul, zpow_natCast, ← pw]; exact e)]
      exact dvd_mul_right _ _
    · rintro ⟨j, e⟩
      have : x.1.1 = rationalToAdelicGL₄ K _ (p ⟨x.1.1, x.2⟩).1 * scA (aI c) ^ (p ⟨x.1.1, x.2⟩).2 := hp ⟨x.1.1, x.2⟩
      rw [e, zpow_mul, zpow_natCast, ← pw] at this
      exact this ▸ mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ⟨j, rfl⟩)
  have s : Function.Surjective ψ := fun z => by
    obtain ⟨j, e⟩ := ZMod.intCast_surjective z.toAdd
    have m1 : (scA (aI c) : GA K (Fin n)) ^ j ∈ Gam K n c := Subgroup.mem_sup_right ⟨j, rfl⟩
    refine ⟨⟨⟨_, fun g hg => (cm j g).eq.symm⟩, m1⟩, ?_⟩
    show Multiplicative.ofAdd ((p ⟨_, m1⟩).2 : ZMod (m + 1)) = z
    rw [← up ⟨_, m1⟩ (1, j) (by simp), e]; rfl
  rw [Subgroup.relIndex, k, Subgroup.index_ker, MonoidHom.range_eq_top.2 s]
  simp
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.BaseChangeClassIndex
theorem cz {G : Type} [Group G] (p d q z w : G) (hz : ∀ g, Commute z g) (hw : ∀ g, Commute w g) :
    (p * z)⁻¹ * (d * w) * (q * z) = p⁻¹ * d * q * w :=
  calc (p * z)⁻¹ * (d * w) * (q * z) = z⁻¹ * ((p⁻¹ * (d * w) * q) * z) := by group
    _ = p⁻¹ * (d * w) * q := by rw [← (hz (p⁻¹ * (d * w) * q)).eq, inv_mul_cancel_left]
    _ = p⁻¹ * d * q * w := by simp only [mul_assoc]; rw [(hw q).eq]
theorem cc {G : Type} [Group G] (p g z : G) (hz : ∀ x, Commute z x) (h : p * z * g = g * (p * z)) :
    p * g * z = g * p * z := by
  rw [mul_assoc p g z, ← (hz g).eq, ← mul_assoc, h, mul_assoc]
theorem cc' {G : Type} [Group G] (p g z : G) (hz : ∀ x, Commute z x) (h : p * g = g * p) :
    p * z * g = g * (p * z) := by
  rw [mul_assoc, (hz g).eq, ← mul_assoc, h, mul_assoc]
theorem commute_conj_and_twistedNorm_conj_eq {G : Type} [Group G] (θ : G →* G) (d : ℕ) (h g δ : G) (hθ : θ h = h)
    (hc : Commute δ (h * g * h⁻¹)) (hN : nrm θ d δ = h * g * h⁻¹) :
    Commute (h⁻¹ * δ * h) g ∧ nrm θ d (h⁻¹ * δ * h) = g := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun y => h⁻¹ * y * h) hc.eq
    simpa [Commute, SemiconjBy, mul_assoc] using this
  · have := GeometricComparison.nrm_conj θ d δ h
    rw [hθ, Function.iterate_fixed hθ d, hN] at this
    rw [this]; group
theorem charpoly_inv_mul_mul₂ {R : Type} [CommRing R] {n : ℕ} (h γ : GL (Fin n) R) :
    (h⁻¹ * γ * h).val.charpoly = γ.val.charpoly := by
  simp [Units.val_mul]
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rat_mem (c : ℝ) (γ : GL (Fin n) K) (k : ℤ) : rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k ∈ Gam K n c :=
  mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (zpow_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) k)
theorem uq (hs : Soft K n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {γ γ' : GL (Fin n) K} {k k' : ℤ}
    (h : rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k = rationalToAdelicGL₄ K _ γ' * scA (aI c) ^ k') : γ = γ' ∧ k = k' := by
  have := ((hs.mem hn c hc _).1 (rat_mem c γ k)).unique (y₁ := (γ, k)) (y₂ := (γ', k')) rfl h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
theorem dec (hs : Soft K n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {g : GA K (Fin n)} (h : g ∈ Gam K n c) :
    ∃ (γ : GL (Fin n) K) (k : ℤ), g = rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k :=
  let ⟨p, e, _⟩ := (hs.mem hn c hc g).1 h; ⟨p.1, p.2, e⟩
theorem rc (c : ℝ) (h γ : GL (Fin n) K) (k l : ℤ) :
    (rationalToAdelicGL₄ K _ h * scA (aI c) ^ l)⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k) * (rationalToAdelicGL₄ K _ h * scA (aI c) ^ l) =
      rationalToAdelicGL₄ K _ (h⁻¹ * γ * h) * scA (aI c) ^ k := by
  rw [cz _ _ _ _ _ (GeometricComparison.a_cen c l) (GeometricComparison.a_cen c k), map_mul, map_mul, map_inv]
end
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem tw (σ : L ≃ₐ[F] L) {n : ℕ} (c : ℝ) (h δ : GL (Fin n) L) (k l : ℤ) :
    (GeometricComparison.th σ n (rationalToAdelicGL₄ L _ h * scA (aI c) ^ l))⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * (rationalToAdelicGL₄ L _ h * scA (aI c) ^ l) =
      rationalToAdelicGL₄ L _ ((GeneralLinearGroup.map σ.toRingHom h)⁻¹ * δ * h) * scA (aI c) ^ k := by
  rw [map_mul, map_zpow, GeometricComparison.th_rat, GeometricComparison.th_a, cz _ _ _ _ _ (GeometricComparison.a_cen c l) (GeometricComparison.a_cen c k), map_mul, map_mul, map_inv]
theorem th_fix [IsGalois F L] (σ : L ≃ₐ[F] L) {n : ℕ} (x : GL (Fin n) F) :
    GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map (algebraMap F L) x) = GeneralLinearGroup.map (algebraMap F L) x :=
  Units.ext (CyclicCentraliserAlgebra.sm_mF_eq_mF _)
theorem charpoly_map_algebraMap {n : ℕ} (γ : GL (Fin n) F) :
    (GeneralLinearGroup.map (algebraMap F L) γ).val.charpoly = γ.val.charpoly.map (algebraMap F L) :=
  Matrix.charpoly_map _ _
end SimpleTraceFormula.BaseChangeClassIndex
namespace SimpleTraceFormula
open BaseChangeClassIndex
theorem gcDist : GcDist := by
  intro F L _ _ _ _ _ _ _ σ m n hp hd ho hn hS c hc
  have hC : 0 < ((m : ℝ) + 1) * c := by positivity
  refine ⟨fun γ γ' k k' g hg e => ?_, fun γ γ' δ δ' k k' hN hN' g hg e => ?_⟩
  · obtain ⟨h, l, rfl⟩ := dec (hS F n) hn hC hg
    rw [rc] at e
    obtain ⟨e1, e2⟩ := uq (hS F n) hn hC e
    exact ⟨by rw [← e1, charpoly_inv_mul_mul₂], e2⟩
  · obtain ⟨h, l, rfl⟩ := dec (hS L n) hn hc hg
    rw [tw] at e
    obtain ⟨e1, e2⟩ := uq (hS L n) hn hc e
    have h1 := GeometricComparison.nrm_conj' (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ h (CyclicCentraliserAlgebra.th_order ho h)
    rw [e1, hN, hN'] at h1
    refine ⟨Polynomial.map_injective _ (algebraMap F L).injective ?_, e2⟩
    rw [← charpoly_map_algebraMap, ← charpoly_map_algebraMap, h1, charpoly_inv_mul_mul₂]
theorem gcConjL : GcConjL := by
  intro F L _ _ _ _ _ _ _ σ m n hp hd ho hn hS hA hG γ γ' δ δ' hirr hcp hc hc' hN hN' c hc0 j
  obtain ⟨x, rfl⟩ := isConj_iff.1 (((hA F n hn).2.2.2 1 one_pos γ hirr).2.2.1 γ' hcp.symm)
  have hθ := th_fix σ x
  simp only [map_mul, map_inv] at hc' hN'
  obtain ⟨h1, h2⟩ := commute_conj_and_twistedNorm_conj_eq (GeneralLinearGroup.map σ.toRingHom) (m + 1) _ _ δ' hθ hc' hN'
  obtain ⟨k, hk⟩ := ((hG F L σ m n hp hd ho hn).2 γ hirr).2.1 δ _ hc h1 hN h2
  refine ⟨_, rat_mem c (k * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹) 0, ?_⟩
  have e : δ' = (GeneralLinearGroup.map σ.toRingHom (k * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹))⁻¹ * δ *
      (k * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹) := by
    rw [map_mul, map_inv, hθ]
    calc δ' = GeneralLinearGroup.map (algebraMap F L) x * ((GeneralLinearGroup.map (algebraMap F L) x)⁻¹ * δ' *
          GeneralLinearGroup.map (algebraMap F L) x) * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹ := by group
      _ = _ := by rw [hk]; group
  rw [tw, ← e]
theorem gcStabL : GcStabL := by
  intro F L _ _ _ _ _ _ _ σ m n hp hd ho hn hS hG hx T N b γ hirr δ hcom hN c hc k β
  have hsF := hS F n
  have hsL := hS L n
  have hsep : (GeneralLinearGroup.map (algebraMap F L) γ).val.charpoly.Separable := by
    rw [charpoly_map_algebraMap]; exact hirr.separable.map
  have hio : ∀ (h : GL (Fin n) F) (l : ℤ), GeometricComparison.iota b (rationalToAdelicGL₄ F _ h * scA (aI c) ^ l) =
      rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) h) * scA (aI c) ^ l := fun h l => by
    rw [map_mul, map_zpow, GeometricComparison.iota_rat, GeometricComparison.iota_a b hsF.ext]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h, l, e⟩ := dec hsF hn hc (Subgroup.mem_subgroupOf.1 ht)
    have hct := Subgroup.mem_centralizer_singleton_iff.1 t.2
    rw [e] at hct
    have hhγ : h * γ = γ * h := (uq hsF hn hc (k := l) (k' := l) (by
      rw [map_mul, map_mul]; exact cc _ _ _ (GeometricComparison.a_cen c l) hct)).1
    have hm : GeneralLinearGroup.map (algebraMap F L) h * GeneralLinearGroup.map (algebraMap F L) γ =
        GeneralLinearGroup.map (algebraMap F L) γ * GeneralLinearGroup.map (algebraMap F L) h := by
      rw [← map_mul, ← map_mul, hhγ]
    have hdc : GeneralLinearGroup.map (algebraMap F L) h * δ = δ * GeneralLinearGroup.map (algebraMap F L) h :=
      Units.ext (CyclicCentraliserAlgebra.cen_comm hn hsep (congrArg Units.val hm) (congrArg Units.val hcom.eq))
    change GeometricComparison.iota b t.1 ∈ _ ∧ (GeometricComparison.th σ n (GeometricComparison.iota b t.1))⁻¹ * _ * GeometricComparison.iota b t.1 = _
    rw [e, hio]
    refine ⟨rat_mem _ _ _, ?_⟩
    rw [tw, th_fix, GeometricComparison.fix0 hdc]
  · rintro ⟨hβ, e⟩
    obtain ⟨h, l, rfl⟩ := dec hsL hn hc hβ
    rw [tw] at e
    obtain ⟨e1, -⟩ := uq hsL hn hc e
    obtain ⟨b', hb, rfl⟩ := ((hG F L σ m n hp hd ho hn).2 γ hirr).1 δ h hcom hN e1
    refine Subgroup.mem_map.2 ⟨⟨rationalToAdelicGL₄ F _ b' * scA (aI c) ^ l, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩,
      Subgroup.mem_subgroupOf.2 (rat_mem c b' l), hio b' l⟩
    exact cc' _ _ _ (GeometricComparison.a_cen c l) (by rw [← map_mul, ← map_mul, hb.eq])
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem gc_fin (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (hσ : orderOf σ = m + 1) (hn : 0 < n)
    (hsoft : AdelicGroupProperties) (hAP : AdelicToriProperties) (hAl : CyclicGlobalAlgebra) (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hTPLu : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep) (hTPS : TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _))
    (cU : ℝ) (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL))
    (hOMS : OrbitalIntegralsMatch b.jS b.θS (m + 1) sF sL (HasRegularRationalCharpoly _) cU (one b.SL) (one (T ∪ N))) (c : ℝ) (hc : 0 < c)
    (μF : Measure (GA F (Fin n))) (μL : Measure (GA L (Fin n))) (DF DL : Set _) (m₀ : Measure (G0 n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u))) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [∀ u, (mL u).IsHaarMeasure] [sF.IsHaarMeasure] [sL.IsHaarMeasure]
    (hμF : μF.map b.eF = (m₀.prod (Measure.pi mF)).prod sF)
    (hμL : μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod sL)
    (hDF : IsFundamentalDomain (Gam F n ((m + 1) * c)) DF μF) (hDL : IsFundamentalDomain (Gam L n c) DL μL)
    (φ₀ : Fin (m + 1) → G0 n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ)
    (a : N → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (hloc : ∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u))
    {ι : Type} [Fintype ι] (γ : ι → GL (Fin n) F) (δ : ι → GL (Fin n) L) (k : ι → ℤ)
    (hγ : ∀ p, Irreducible (γ p).val.charpoly) (hδc : ∀ p, Commute (δ p) (GeneralLinearGroup.map (algebraMap F L) (γ p)))
    (hδn : ∀ p, nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) (δ p) = GeneralLinearGroup.map (algebraMap F L) (γ p))
    (hdF : ∀ p p', ∀ g ∈ Gam F n ((m + 1) * c), (MonoidHom.id _ g)⁻¹ * (rationalToAdelicGL₄ F _ (γ p) * scA (aI ((m + 1) * c)) ^ k p) * g =
      rationalToAdelicGL₄ F _ (γ p') * scA (aI ((m + 1) * c)) ^ k p' → p = p')
    (hcF : ∀ γ'' ∈ Gam F n ((m + 1) * c), ∀ x, Psi b m₀ φ₀ f ((MonoidHom.id _ x)⁻¹ * γ'' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam F n ((m + 1) * c), γ'' = (MonoidHom.id _ g)⁻¹ * (rationalToAdelicGL₄ F _ (γ p) * scA (aI ((m + 1) * c)) ^ k p) * g)
    (hdL : ∀ p p', ∀ g ∈ Gam L n c, (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g =
      rationalToAdelicGL₄ L _ (δ p') * scA (aI c) ^ k p' → p = p')
    (hcL : ∀ δ' ∈ Gam L n c, ∀ x, Phi b φ₀ φ ((th σ n x)⁻¹ * δ' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam L n c, δ' = (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g) :
    ∫ x in DL, AutomorphicKernel (Gam L n c) (Phi b φ₀ φ) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μL =
      ((cU / (m + 1) : ℝ) : ℂ) * (∏ u, a u) * ∫ x in DF, AutomorphicKernel (Gam F n ((m + 1) * c)) (Psi b m₀ φ₀ f) x x ∂μF := by
  have hsF := hsoft F n; have hsL := hsoft L n
  haveI := hsF.lgA; haveI := hsL.lgA; haveI := lcscGroup_away hsF T; haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v
  haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v; haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have hsep := fun p => (hγ p).separable
  choose νA hνA using fun p => exists_isHaarMeasure_elementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).1.1
  choose νB hνB using fun p (u : N) => exists_isHaarMeasure_elementCentralizer ((b.eF (rationalToAdelicGL₄ F _ (γ p))).1.2 u)
  choose νC hνC using fun p => exists_isHaarMeasure_elementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).2
  haveI : ∀ p, LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).1.1) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ (γ p))).1.2 u)) := fun p u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).2) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, LG (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, IsTwoSidedHaarMeasure (νA p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νA p) (hνA p)
    (fun x y => Subtype.ext ((rational_fst_component_proper_and_centralizer_comm b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p u, IsTwoSidedHaarMeasure (νB p u) := fun p u => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νB p u) (hνB p u) (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn (hsep p) u) x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (νC p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νC p) (hνC p)
    (fun x y => Subtype.ext ((prp_and_comm_centralizer_rational_snd b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (((νA p).prod (Measure.pi (νB p))).prod (νC p)) := fun p => inferInstance
  haveI hνH : ∀ p, ((((νA p).prod (Measure.pi (νB p))).prod (νC p)).map (sT b.eF (rationalToAdelicGL₄ F _ (γ p))).symm).IsHaarMeasure :=
    fun p => (sT b.eF (rationalToAdelicGL₄ F _ (γ p))).symm.isHaarMeasure_map _
  haveI : ∀ p, IsTwoSidedHaarMeasure ((((νA p).prod (Measure.pi (νB p))).prod (νC p)).map (sT b.eF (rationalToAdelicGL₄ F _ (γ p))).symm) := fun p =>
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (((hAP F n hn).2.2.2 1 one_pos (γ p) (hγ p)).2.1 x x.2 y y.2))
  haveI := unimodular_away hsF T m₀; haveI := fun u : N => hsF.localHaarTwoSided u.1 (mF u) inferInstance
  haveI := fun u : N => hsL.localHaarTwoSided _ (mL u) inferInstance
  haveI := hsF.uhS _ sF inferInstance; haveI := hsL.uhS _ sL inferInstance
  haveI : IsTwoSidedHaarMeasure ((m₀.prod (Measure.pi mF)).prod sF) := inferInstance
  haveI : IsTwoSidedHaarMeasure (((Measure.pi fun _ : Fin (m + 1) => m₀).prod (Measure.pi mL)).prod sL) := inferInstance
  haveI : μF.IsHaarMeasure := haar_of_map b.eF μF _ hμF
  haveI : μL.IsHaarMeasure := haar_of_map b.eL μL _ hμL
  have hF := fun p => orbital_integral_class_base_field b qt qp qm' hAP hn hsF (γ p) (hγ p) c (k p) μF m₀ mF sF hμF (νA p) (νB p) (νC p) φ₀ hφ₀ f
    (fun u => (hloc u).2.1)
  have hL := fun p => orbital_integral_class_extension_field b qt qp qm' qs hAP hn hσ hsF hsL hx hTPLu hTPS (γ p) (hγ p) (δ p) (hδc p) (hδn p) c (k p) μL
    m₀ mF mL sF sL hμL (νA p) (νB p) (νC p) φ₀ hφ₀ φ f a cU (fun u => ⟨(hloc u).1, (hloc u).2.2⟩) hOMS
  have mPsi : Measurable (Psi b m₀ φ₀ f) := (continuous_compactSupport_triple_prod b.eF.toHomeomorph _ _ _ (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution m φ₀ hφ₀)
    (fun u => ⟨(hloc u).2.1.1.continuous, (hloc u).2.1.2⟩) ⟨(hsF.one_locConstCompact _).1.continuous, (hsF.one_locConstCompact _).2⟩).1.measurable
  have mPhi : Measurable (Phi b φ₀ φ) := (continuous_compactSupport_triple_prod b.eL.toHomeomorph _ _ _ (continuous_and_hasCompactSupport_prod φ₀ hφ₀)
    (fun u => ⟨(hloc u).1.1.continuous, (hloc u).1.2⟩) ⟨(hsL.one_locConstCompact _).1.continuous, (hsL.one_locConstCompact _).2⟩).1.measurable
  obtain ⟨EF, hEF, -, hRHS⟩ := geometric_side_expansion hAP hn hsF ((m + 1) * c) (by positivity) μF DF hDF (Psi b m₀ φ₀ f) mPsi γ k hγ _
    (fun p => (hF p).1) hdF hcF
  obtain ⟨EL, hEL, hELf, hLHS⟩ := twisted_geometric_side_expansion b hAP hn hsF hsL (iota_emb b (fun u => (hTPLu u).1) hTPS.1) c hc μL DL hDL
    (Phi b φ₀ φ) mPhi γ δ k hγ _ (fun p => (hL p).2.1)
    (fun p β => gcStabL F L σ m n hp hd hσ hn hsoft hAl hx T N b (γ p) (hγ p) (δ p) (hδc p) (hδn p) c hc (k p) β)
    (fun p => (hL p).1) hdL hcL
  have hvol : ∀ p, (((((νA p).prod (Measure.pi (νB p))).prod (νC p)).map (sT b.eF (rationalToAdelicGL₄ F _ (γ p))).symm).real (EF p)) =
      (m + 1) * ((((νA p).prod (Measure.pi (νB p))).prod (νC p)).map (sT b.eF (rationalToAdelicGL₄ F _ (γ p))).symm).real (EL p) := by
    intro p
    obtain ⟨hle, hidx⟩ := gcIdx F n hn hsF c hc m (γ p)
    haveI : Countable ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p)))) := by
      haveI := hsF.cnt c
      exact Function.Injective.countable (f := fun x => (⟨x.1.1, x.2⟩ : Gam F n c))
        (fun x y h => Subtype.ext (Subtype.ext (by have := congrArg Subtype.val h; exact this)))
    have := gcVol _ _ _ _ (EL p) (EF p) hle (by rw [hidx]; exact Nat.succ_ne_zero m) (hEL p) (hEF p)
    rw [hidx] at this
    simp only [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_natCast]; push_cast; ring
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(hL p).2.2, ← (hF p).2, hvol p]
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugacyIndexComparison
theorem chain {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] (μ : Measure H) :
    ∀ (m : ℕ) (φ : Fin (m + 1) → H → ℂ) (g : H), cvF μ m φ g ≠ 0 →
      ∃ y : Fin (m + 1) → H, (∀ k, φ k (y k) ≠ 0) ∧ (List.ofFn y).reverse.prod = g
  | 0, φ, g, h => ⟨fun _ => g, fun k => by
      obtain rfl : k = 0 := Fin.ext (by omega)
      exact h, by simp⟩
  | m + 1, φ, g, h => by
    have h1 : ∃ y, φ (Fin.last _) y * cvF μ m (Fin.init φ) (y⁻¹ * g) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h
      change ∫ y, φ (Fin.last _) y * cvF μ m (Fin.init φ) (y⁻¹ * g) ∂μ = 0
      simp [hc]
    obtain ⟨y, hy⟩ := h1
    obtain ⟨z, hz, e⟩ := chain μ m (Fin.init φ) _ (right_ne_zero_of_mul hy)
    refine ⟨Fin.snoc (α := fun _ => H) z y, fun k => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa using left_ne_zero_of_mul hy
      · simpa [Fin.init] using hz i
    · have e1 : (fun i : Fin (m + 1) => Fin.snoc (α := fun _ => H) z y i.castSucc) = z := funext fun i => by simp
      rw [List.ofFn_succ', e1, Fin.snoc_last, List.concat_eq_append, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.prod_cons, e,
        mul_inv_cancel_left]
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem conj_fin (x : GA K (Fin n)) (γ : GL (Fin n) K) (t : ℝ) (k : ℤ) :
    (x⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI t) ^ k) * x).2 = x.2⁻¹ * (rationalToAdelicGL₄ K _ γ).2 * x.2 := by
  simp only [Prod.snd_mul, Prod.snd_inv, GeometricComparison.snd_zpow', GeometricComparison.scalarIdele_archimedean_snd, _root_.one_zpow, mul_one]
end SimpleTraceFormula.ConjugacyIndexComparison
namespace SimpleTraceFormula
open ConjugacyIndexComparison in
theorem gcCompF : GcCompF := by
  intro F L _ _ _ _ _ _ _ σ m n hp hf ho hn hS hAP hHN T N b hU c hc m₀ v φ₀ f hφ hE hNl hSl γ'' hγ'' x hx
  obtain ⟨⟨γ', k⟩, rfl⟩ := Soft.mem_Gam.1 hγ''
  have hext := (hS F n).ext
  dsimp only at hx ⊢
  unfold GeometricComparison.Psi at hx
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h3 := right_ne_zero_of_mul hx
  have hcj : ∀ w : Pl F, cp w (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x).2 =
      (cp w x.2)⁻¹ * cp w (rationalToAdelicGL₄ F _ γ').2 * cp w x.2 := fun w => by
    rw [conj_fin, map_mul, map_mul, map_inv]
  have hirr : Irreducible γ'.val.charpoly := by
    obtain ⟨y, hy, e⟩ := chain m₀ m φ₀ _ h1
    have hell : Irreducible ((List.ofFn y).reverse.prod.2 v).val.charpoly := hE y hy
    rw [e, b.F_T, hcj, GeometricComparison.component_rational_eq_map] at hell
    have e3 : ((cp v.1 x.2)⁻¹ * GeneralLinearGroup.map (algebraMap F (Fv F v.1)) γ' * cp v.1 x.2).val.charpoly =
        (GeneralLinearGroup.map (algebraMap F (Fv F v.1)) γ').val.charpoly := by
      simp
    rw [e3, GeometricComparison.charpoly_generalLinearGroup_map] at hell
    exact Polynomial.Monic.irreducible_of_irreducible_map _ _ (Matrix.charpoly_monic _) hell
  have hsep : γ'.val.charpoly.Separable := hirr.separable
  have hN : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ')).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ')).1.2 u) := fun u =>
    hNl u _ (GeometricComparison.B_sep b hAP hn hsep u) ⟨(b.eF x).1.2 u, by
      have := Finset.prod_ne_zero_iff.1 h2 u (Finset.mem_univ u)
      rwa [b.F_N, hcj, ← b.F_N, ← b.F_N] at this⟩
  have e2 : (b.eF (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x)).2 =
      ((b.eF x).2)⁻¹ * (b.eF (rationalToAdelicGL₄ F _ γ')).2 * (b.eF x).2 := by
    simp only [map_mul, map_inv, map_zpow, Prod.snd_mul, Prod.snd_inv, GeometricComparison.snd_zpow', GeometricComparison.decomposition_centralScalar_away_eq_one b hext, _root_.one_zpow, mul_one]
  have hO := hSl (b.eF (rationalToAdelicGL₄ F _ γ')).2 ⟨_, hsep, GeometricComparison.C_eval hAP hn hsep, GeometricComparison.rational_away_component_hasCharpoly b hAP hn hsep⟩
    ⟨(b.eF x).2, by rw [← e2]; exact h3⟩
  exact ⟨γ', k, rfl, hirr, hHN F L σ m n hp hf ho hn T N b hU γ' hirr hN hO⟩
end SimpleTraceFormula
end
end
section
open scoped Classical TensorProduct
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CyclicCentraliserAlgebra
open SimpleTraceFormula.GeometricComparison SimpleTraceFormula.SupercuspidalOrbitalVanishing DefiniteUnitaryGroup.CyclicAlgebraConstruction
section eig
variable {R : Type} [CommRing R] {n : ℕ}
theorem cen_poly' (hF : IsField R) (hn : 0 < n) {A x : Matrix (Fin n) (Fin n) R} (h : A.charpoly.Separable)
    (hx : x * A = A * x) : ∃ p : R[X], x = aeval A p := by
  let := hF.toField
  exact cen_poly hn h hx
theorem aeval_eig {A : Matrix (Fin n) (Fin n) R} {v : Fin n → R} {a : R} (h : A *ᵥ v = a • v) (p : R[X]) :
    aeval A p *ᵥ v = p.eval a • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = a ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k c =>
    rw [aeval_monomial, eval_monomial, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_smul]
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, Matrix.smul_mulVec]
    rw [mul_comm]
theorem eig_norm (hF : IsField R) (hn : 0 < n) (τ : R →+* R) (d : ℕ) {g M : GL (Fin n) R} {v : Fin n → R} {a : R}
    (hsep : g.val.charpoly.Separable) (hv : g.val *ᵥ v = a • v) (v0 : v ≠ 0) (hτ : ∀ i, τ (v i) = v i)
    (hc : Commute M g) (hN : nrm (GeneralLinearGroup.map τ) d M = g) :
    ∃ y : R, ∏ i ∈ Finset.range d, τ^[i] y = a := by
  obtain ⟨p, hp⟩ := cen_poly' hF hn hsep (congrArg Units.val hc.eq)
  set y := p.eval a with hy
  have hM : M.val *ᵥ v = y • v := by rw [hp]; exact aeval_eig hv p
  have key : ∀ k, (nrm (GeneralLinearGroup.map τ) k M).val *ᵥ v = (∏ i ∈ Finset.range k, τ^[i] y) • v := fun k => by
    induction k with
    | zero => simp [nrm_zero]
    | succ k ih =>
      have e1 : ((GeneralLinearGroup.map τ) (nrm (GeneralLinearGroup.map τ) k M)).val *ᵥ v =
          τ (∏ i ∈ Finset.range k, τ^[i] y) • v := by
        ext i
        have := τ.map_mulVec (nrm (GeneralLinearGroup.map τ) k M).val v i
        rw [ih] at this
        have e2 : τ ∘ v = v := funext hτ
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, hτ] at this
        rw [e2] at this
        exact this.symm
      rw [nrm_succ', Units.val_mul, ← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul, e1, smul_smul,
        Finset.prod_range_succ', map_prod]
      simp only [← Function.iterate_succ_apply' τ, Function.iterate_zero, id, mul_comm]
  refine ⟨y, ?_⟩
  have h1 := key d
  rw [hN, hv] at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  let := hF.toField
  exact (mul_right_cancel₀ hi h2).symm
end eig
section ten
variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ}
  {B E Lx : Type} [Field B] [Algebra F B] [Field E] [Algebra F E] [Field Lx]
theorem exPhi (hE : IsField (E ⊗[F] L)) (φ : B →ₐ[F] E) (ι : B →+* Lx) (lam : L →+* Lx) (s : Lx →+* Lx)
    (f : B ⊗[F] L →+* Lx) (hf : ∀ c l, f (c ⊗ₜ l) = ι c * lam l) (fs : Function.Surjective f)
    (sι : ∀ c, s (ι c) = ι c) (sl : ∀ l, s (lam l) = lam (σ l)) :
    ∃ Φ : Lx →+* E ⊗[F] L, (∀ c, Φ (ι c) = φ c ⊗ₜ 1) ∧ (∀ l, Φ (lam l) = 1 ⊗ₜ l) ∧
      ∀ z, Φ (s z) = T E σ (Φ z) := by
  let J : B ⊗[F] L →ₐ[F] E ⊗[F] L := Algebra.TensorProduct.map φ (AlgHom.id F L)
  have hJ : Function.Injective J := by
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := L) φ.toLinearMap φ.toRingHom.injective
    exact this
  have : Nontrivial (E ⊗[F] L) := hE.nontrivial
  have : IsDomain (E ⊗[F] L) := by
    let := hE.toField
    infer_instance
  have : Nontrivial (B ⊗[F] L) := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have := congrArg f e
    simp at this
  have : IsDomain (B ⊗[F] L) := hJ.isDomain J.toRingHom
  have hB : IsField (B ⊗[F] L) := isField_of_isIntegral_of_isField' (R := B) (Field.toIsField B)
  have fi : Function.Injective f := by
    let := hB.toField
    exact f.injective
  let e := RingEquiv.ofBijective f ⟨fi, fs⟩
  have he : ∀ t, e.symm (f t) = t := fun t => e.symm_apply_apply t
  let Φ : Lx →+* E ⊗[F] L := J.toRingHom.comp e.symm.toRingHom
  have hΦ : ∀ t, Φ (f t) = J t := fun t => congrArg J (he t)
  have hs : ∀ t, s (f t) = f (T B σ t) := fun t => by
    induction t with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul c l => rw [T_tmul, hf, hf, map_mul, sι, sl]
  have hJT : ∀ t, J (T B σ t) = T E σ (J t) := fun t => by
    induction t with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul c l => rfl
  refine ⟨Φ, fun c => ?_, fun l => ?_, fun z => ?_⟩
  · have := hΦ (c ⊗ₜ 1)
    rw [hf, map_one, mul_one] at this
    exact this
  · have := hΦ (1 ⊗ₜ l)
    rw [hf, map_one, one_mul] at this
    exact this.trans (by simp [J])
  · obtain ⟨t, rfl⟩ := fs z
    rw [hs, hΦ, hΦ, hJT]
theorem loc_norm (hd : Module.finrank F L = m + 1) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (hn : 0 < n)
    (hE : IsField (E ⊗[F] L)) (φ : B →ₐ[F] E) (ι : B →+* Lx) (lam : L →+* Lx) (s : Lx →+* Lx)
    (f : B ⊗[F] L →+* Lx) (hf : ∀ c l, f (c ⊗ₜ l) = ι c * lam l) (fs : Function.Surjective f)
    (sι : ∀ c, s (ι c) = ι c) (sl : ∀ l, s (lam l) = lam (σ l)) {γ : GL (Fin n) F}
    (hs : γ.val.charpoly.Separable) {a : E} (ha : aeval a γ.val.charpoly = 0) (δ : GL (Fin n) Lx)
    (hc : Commute δ (GeneralLinearGroup.map (lam.comp (algebraMap F L)) γ))
    (hN : nrm (GeneralLinearGroup.map s) (m + 1) δ = GeneralLinearGroup.map (lam.comp (algebraMap F L)) γ) :
    ∃ y : E ⊗[F] L, Algebra.norm E y = a := by
  obtain ⟨Φ, h1, h2, h3⟩ := exPhi (σ := σ) hE φ ι lam s f hf fs sι sl
  have : Nontrivial (E ⊗[F] L) := hE.nontrivial
  let aE : E →+* E ⊗[F] L := algebraMap E (E ⊗[F] L)
  let Fr : F →+* E ⊗[F] L := aE.comp (algebraMap F E)
  let τ : E ⊗[F] L →+* E ⊗[F] L := (T E σ).toRingHom
  have hΦF : ∀ c : F, Φ (lam (algebraMap F L c)) = Fr c := fun c => by
    rw [h2]
    change _ = (algebraMap F E c) ⊗ₜ 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  let g : GL (Fin n) (E ⊗[F] L) := GeneralLinearGroup.map Fr γ
  let M : GL (Fin n) (E ⊗[F] L) := GeneralLinearGroup.map Φ δ
  have hm : GeneralLinearGroup.map Φ (GeneralLinearGroup.map (lam.comp (algebraMap F L)) γ) = g :=
    Units.ext (by ext i j; exact hΦF _)
  have hMc : Commute M g := by rw [← hm]; exact hc.map _
  have hMN : nrm (GeneralLinearGroup.map τ) (m + 1) M = g := by
    rw [← hm, ← hN]
    refine (nrm_map _ _ (GeneralLinearGroup.map Φ) (fun x => Units.ext ?_) _ _).symm
    ext i j; exact h3 _
  have hsep : g.val.charpoly.Separable := by
    have := hs.map (f := Fr)
    rwa [← Matrix.charpoly_map] at this
  let γE : Matrix (Fin n) (Fin n) E := γ.val.map (algebraMap F E)
  have hcp : γE.charpoly.eval a = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]; exact ha
  rw [Matrix.eval_charpoly] at hcp
  obtain ⟨v0, hv0, hv1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hcp
  have hv2 : γE *ᵥ v0 = a • v0 := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv1
    rw [← hv1]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hv : g.val *ᵥ (aE ∘ v0) = aE a • (aE ∘ v0) := by
    ext i
    have := aE.map_mulVec γE v0 i
    rw [hv2] at this
    rw [show g.val = γE.map aE from rfl]
    simpa using this.symm
  have hv3 : aE ∘ v0 ≠ 0 := fun e => hv0 (funext fun i => aE.injective (by
    simpa using congrFun e i))
  obtain ⟨y, hy⟩ := eig_norm hE hn τ (m + 1) hsep hv hv3 (fun i => (T E σ).commutes _) hMc hMN
  refine ⟨y, aE.injective ?_⟩
  rw [← hy]
  exact norm_eq' E hd hσ y
end ten
end SimpleTraceFormula.CyclicCentraliserAlgebra
end
end
section
open scoped Classical TensorProduct NumberField Topology
open Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CyclicCentraliserAlgebra
open SimpleTraceFormula.GeometricComparison DefiniteUnitaryGroup.CyclicAlgebraConstruction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem exF [FiniteDimensional F L] {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) :
    ∃ f : Fv F u ⊗[F] L →+* Fv L x, (∀ c l, f (c ⊗ₜ l) = ι c * algebraMap L _ l) ∧ Function.Surjective f := by
  let : Algebra F (Fv L x) := ((algebraMap L (Fv L x)).comp (algebraMap F L)).toAlgebra
  let ιa : Fv F u →ₐ[F] Fv L x := { ι with commutes' := h.2 }
  let la : L →ₐ[F] Fv L x := { algebraMap L (Fv L x) with commutes' := fun _ => rfl }
  let f : Fv F u ⊗[F] L →+* Fv L x := (Algebra.TensorProduct.productMap ιa la).toRingHom
  have hf : ∀ c l, f (c ⊗ₜ l) = ι c * algebraMap L _ l := fun c l => by
    simp [f, ιa, la]
  refine ⟨f, hf, ?_⟩
  let : Algebra (Fv F u) (Fv L x) := ι.toAlgebra
  have hsm : ∀ (c : Fv F u) (z : Fv L x), c • z = ι c * z := fun c z => Algebra.smul_def c z
  have : ContinuousSMul (Fv F u) (Fv L x) := ⟨by
    simp only [hsm]; exact (h.1.comp continuous_fst).mul continuous_snd⟩
  let f' : Fv F u ⊗[F] L →ₗ[Fv F u] Fv L x :=
    { toFun := f, map_add' := map_add f, map_smul' := fun c t => by
        induction t with
        | zero => simp
        | add x y a b => simp only [smul_add, map_add, a, b]
        | tmul d l => 
          rw [TensorProduct.smul_tmul', hf, hf, smul_eq_mul, map_mul, RingHom.id_apply, hsm, mul_assoc] }
  have hcl := Submodule.closed_of_finiteDimensional (LinearMap.range f')
  have hd : ∀ z : L, algebraMap L (Fv L x) z ∈ LinearMap.range f' := fun z => ⟨1 ⊗ₜ z, (hf 1 z).trans (by rw [map_one, one_mul])⟩
  intro z
  have hz : z ∈ closure (Set.range (algebraMap L (Fv L x))) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L x z
  have := hcl.closure_subset_iff.2 (by rintro _ ⟨w, rfl⟩; exact hd w) hz
  exact this
theorem noSplit [FiniteDimensional F L] {E : Type} [Field E] [Algebra F E] (hm : 2 ≤ Module.finrank F L)
    {u : Pl F} (hE : IsField (E ⊗[F] L)) (φ : Fv F u →ₐ[F] E) : ¬ Splits L u := by
  rintro ⟨x, ι, hι, hs⟩
  let e := RingEquiv.ofBijective ι ⟨ι.injective, hs⟩
  have he : ∀ z, e.symm (ι z) = z := fun z => e.symm_apply_apply z
  let lF : L →ₐ[F] E := { φ.toRingHom.comp (e.symm.toRingHom.comp (algebraMap L (Fv L x))) with
    commutes' := fun a => by
      change φ (e.symm (algebraMap L _ (algebraMap F L a))) = _
      rw [← hι.2, he, φ.commutes] }
  let pr : E ⊗[F] L →ₐ[E] E := Algebra.TensorProduct.lift (AlgHom.id E E) lF fun _ _ => Commute.all _ _
  have pi : Function.Injective pr := by
    let := hE.toField
    exact pr.toRingHom.injective
  have := LinearMap.finrank_le_finrank_of_injective (f := pr.toLinearMap) pi
  rw [Module.finrank_baseChange, Module.finrank_self] at this
  omega
end SimpleTraceFormula.CyclicCentraliserAlgebra
end
end
section
open scoped Classical TensorProduct NumberField Topology
open Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CyclicCentraliserAlgebra
open SimpleTraceFormula.GeometricComparison DefiniteUnitaryGroup.CyclicAlgebraConstruction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)}
theorem sData (x : Pl L) (e : AutomorphicRepresentationsGL.plE σ.toRingEquiv x = x) : ∃ s : Fv L x ≃+* Fv L x, Continuous s ∧
    (∀ l, s (algebraMap L _ l) = algebraMap L _ (σ l)) ∧
    ∀ g : GF L n, cp x (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ.toRingEquiv) g) = GeneralLinearGroup.map s.toRingHom (cp x g) := by
  have gen : ∀ (y : Pl L) (t : Fv L y ≃+* Fv L x), y = x → Continuous t →
      (∀ l, t (algebraMap L _ l) = algebraMap L _ (σ l)) →
      (∀ g : GF L n, cp x (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ.toRingEquiv) g) =
        GeneralLinearGroup.map t.toRingHom (cp y g)) →
      ∃ s : Fv L x ≃+* Fv L x, Continuous s ∧ (∀ l, s (algebraMap L _ l) = algebraMap L _ (σ l)) ∧
      ∀ g : GF L n, cp x (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ.toRingEquiv) g) =
        GeneralLinearGroup.map s.toRingHom (cp x g) := by
    rintro y t rfl h1 h2 h3; exact ⟨t, h1, h2, h3⟩
  refine gen _ (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x) e (AutomorphicRepresentationsGL.continuous_completionTransportEquiv x) (fun l => AutomorphicRepresentationsGL.completionTransportEquiv_toV x l) fun g => ?_
  rw [cp_generalLinearGroup_map, show (AutomorphicRepresentationsGL.ev x).comp (AutomorphicRepresentationsGL.afH σ.toRingEquiv) =
    (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x).toRingHom.comp (AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE σ.toRingEquiv x)) from rfl, ← generalLinearGroup_map_map]
  rfl
theorem sl_N (hn : 0 < n) (b : BaseChangeDecomposition σ m n T N) (u : N) (l : L) :
    (b.le u).s (algebraMap L _ l) = algebraMap L _ (σ l) := by
  by_cases l0 : l = 0
  · simp [l0]
  let c : Lˣ := Units.mk0 l l0
  let gl : GL (Fin n) L := GeneralLinearGroup.scalar (Fin n) c
  have h1 := congrArg (fun z => z.1.2 u) (b.cj (rationalToAdelicGL₄ L _ gl))
  simp only at h1
  rw [b.L_N, b.L_N, galoisConj_rationalPoint, component_rational_eq_map, component_rational_eq_map] at h1
  have := congrArg (fun z : GL (Fin n) _ => z.val ⟨0, hn⟩ ⟨0, hn⟩) h1
  simpa [gl, c, GeneralLinearGroup.scalar] using this.symm
variable [FiniteDimensional F L] [IsGalois F L]
theorem loc_core (hd : Module.finrank F L = m + 1) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (hn : 0 < n)
    {E : Type} [Field E] [Algebra F E] (hE : IsField (E ⊗[F] L)) (u : Pl F) (φ : Fv F u →ₐ[F] E) {x : Pl L}
    {ι : Fv F u →+* Fv L x} (hι : IsExt ι) (s : Fv L x →+* Fv L x) (sι : ∀ c, s (ι c) = ι c)
    (sl : ∀ l, s (algebraMap L _ l) = algebraMap L _ (σ l)) {γ : GL (Fin n) F} (hs : γ.val.charpoly.Separable)
    {a : E} (ha : aeval a γ.val.charpoly = 0) (δ : GL (Fin n) (Fv L x))
    (hc : Commute δ (GeneralLinearGroup.map ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ)))
    (hN : nrm (GeneralLinearGroup.map s) (m + 1) δ =
      GeneralLinearGroup.map ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ)) :
    ∃ y : E ⊗[F] L, Algebra.norm E y = a := by
  obtain ⟨f, hf, fs⟩ := exF hι
  have e : GeneralLinearGroup.map ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) =
      GeneralLinearGroup.map ((algebraMap L (Fv L x)).comp (algebraMap F L)) γ :=
    Units.ext (Matrix.ext fun i j => hι.2 _)
  rw [e] at hc hN
  exact loc_norm hd hσ hn hE φ ι (algebraMap L _) s f hf fs sι sl hs ha δ hc hN
theorem local_all (hd : Module.finrank F L = m + 1) (hm : 0 < m) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (BaseChangeDecomposition σ m n T N))
    (b : BaseChangeDecomposition σ m n T N) {γ : GL (Fin n) F} (hs : γ.val.charpoly.Separable)
    (hNl : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u))
    (hSl : ∃ δ, Commute δ (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2) ∧ nrm b.θS (m + 1) δ = b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2)
    {E : Type} [Field E] [Algebra F E] (hE : IsField (E ⊗[F] L)) (u : Pl F) (φ : Fv F u →ₐ[F] E)
    {a : E} (ha : aeval a γ.val.charpoly = 0) : ∃ y : E ⊗[F] L, Algebra.norm E y = a := by
  have hσ := gen hd ho
  have hns := noSplit (by omega) hE φ
  have huT : u ∉ T := fun h => hns ⟨b.wT ⟨u, h⟩ ⟨0, by omega⟩, (b.ιT ⟨u, h⟩ _).toRingHom, (b.ιT_ext _ _).1,
    (b.ιT ⟨u, h⟩ _).surjective⟩
  by_cases huN : u ∈ N
  · let u' : N := ⟨u, huN⟩
    obtain ⟨δ, hc, hN⟩ := hNl u'
    have e : (b.le u').j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u') =
        GeneralLinearGroup.map (b.le u').ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) := by
      rw [b.F_N]; exact congrArg _ (component_rational_eq_map u γ)
    rw [e] at hc hN
    exact loc_core hd hσ hn hE u φ (b.le_ext u') (b.le u').s.toRingHom (fun c => ((b.le u').fix _).2 ⟨c, rfl⟩)
      (sl_N hn b u') hs ha δ hc hN
  · have huS : u ∉ T ∪ N := by simp [huT, huN]
    obtain ⟨δ, hc, hN⟩ := hSl
    obtain ⟨b'⟩ := h6 ∅ {u} (by simp) (by simpa using hns)
    let u' : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    let x := b'.w u'
    let ι := (b'.le u').ι
    have hι : IsExt ι := b'.le_ext u'
    have hy : AutomorphicRepresentationsGL.plE σ.toRingEquiv x = x := by
      obtain ⟨u2, ι2, hi2⟩ := h1 (AutomorphicRepresentationsGL.plE σ.toRingEquiv x)
      have e1 : IsExt ((AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x).toRingHom.comp ι2) := ⟨(AutomorphicRepresentationsGL.continuous_completionTransportEquiv x).comp hi2.1, fun a => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hi2.2]
        exact (AutomorphicRepresentationsGL.completionTransportEquiv_toV x _).trans (congrArg _ (σ.commutes a))⟩
      obtain rfl := h2 x u2 u _ ι e1 hι
      exact b'.w_uniq u' _ ι2 hi2
    obtain ⟨s, sc, sl, sg⟩ := sData (n := n) x hy
    have sι : ∀ c, s (ι c) = ι c := fun c => by
      have e2 : IsExt (s.toRingHom.comp ι) := ⟨sc.comp hι.1, fun a => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hι.2]
        exact (sl _).trans (congrArg _ (σ.commutes a))⟩
      exact congrArg (fun f : Fv F u →+* Fv L x => f c) (h3 x u _ ι e2 hι)
    let π : FiniteAdelicGLAwayFrom₂ n b.SL →* GL (Fin n) (Fv L x) := (cp x).comp (FiniteAdelicGLAwayFrom₂ n b.SL).subtype
    have hπ : ∀ g, π (b.θS g) = GeneralLinearGroup.map s.toRingHom (π g) := fun g => by
      change cp x (b.θS g).1 = _
      rw [θS_val b]; exact sg _
    have eJ : π (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2) =
        GeneralLinearGroup.map ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) := by
      change cp x (b.jS _).1 = _
      rw [b.j_S _ u x ι hι, b.F_S _ u huS, component_rational_eq_map]
    refine loc_core hd hσ hn hE u φ hι s.toRingHom sι sl hs ha (π δ) ?_ ?_
    · rw [← eJ]; exact hc.map π
    · rw [← eJ, ← hN]; exact (nrm_map _ _ π hπ _ _).symm
end SimpleTraceFormula.CyclicCentraliserAlgebra
end
end
section
open scoped Classical TensorProduct NumberField Topology
open Matrix Polynomial NumberField IsDedekindDomain
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CyclicCentraliserAlgebra
open SimpleTraceFormula.GeometricComparison DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
section hasse
variable {F L K : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L] [Field K] [NumberField K] [Algebra F K]
theorem no_real' (ψ : F →+* K) (φ : K →+* ℝ) : False := by
  have := IsTotallyComplex.isComplex (InfinitePlace.mk (Complex.ofRealHom.comp (φ.comp ψ)))
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff] at this
  exact this (by ext x; simp)
theorem hasse' (hp : (Module.finrank F L).Prime) (hF : IsField (K ⊗[F] L)) (a : K) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Fv K u ⊗[F] L, Algebra.norm (Fv K u) y = algebraMap K _ a) :
    ∃ y : K ⊗[F] L, Algebra.norm K y = a := by
  let _ := hF.toField
  have hd : Module.finrank K (K ⊗[F] L) = Module.finrank F L := Module.finrank_baseChange
  let t : (L ≃ₐ[F] L) → ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) := fun g => Algebra.TensorProduct.congr AlgEquiv.refl g
  have ht : Function.Injective t := fun g g' hg => AlgEquiv.ext fun x => one_tmul_inj (K := K) (by
    simpa [t] using DFunLike.congr_fun hg (1 ⊗ₜ x))
  have hc : Nat.card ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) = Module.finrank K (K ⊗[F] L) := le_antisymm
    (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    (by rw [hd, ← IsGalois.card_aut_eq_finrank]; exact Nat.card_le_card_of_injective t ht)
  have := IsGalois.of_card_aut_eq_finrank K (K ⊗[F] L) hc
  have : Fact (Module.finrank F L).Prime := ⟨hp⟩
  exact ClassFieldsTheory.hasseNorm K (K ⊗[F] L) (isCyclic_of_prime_card (hc.trans hd)) a ha (fun u => by
      obtain ⟨y, hy⟩ := h u
      let ε := (Algebra.TensorProduct.cancelBaseChange F K (Fv K u) (Fv K u) L).symm
      exact ⟨ε y, by rw [Algebra.norm_eq_of_algEquiv, hy]⟩)
    fun φ => (no_real' (algebraMap F K) φ).elim
end hasse
section glob
variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ}
theorem comm_ae {A : Type} [Ring A] [Algebra F A] (x : A) (p : F[X]) : aeval x p * x = x * aeval x p := by
  calc aeval x p * x = aeval x p * aeval x (X : F[X]) := by rw [aeval_X]
    _ = aeval x (X * p) := by rw [mul_comm X p, map_mul]
    _ = x * aeval x p := by rw [map_mul, aeval_X]
theorem sm_aeval_eq_self_of_fixed {A : Matrix (Fin n) (Fin n) L} (hA : sm σ n A = A) (p : F[X]) :
    sm σ n (aeval A p) = aeval A p := by
  let sa : Matrix (Fin n) (Fin n) L →ₐ[F] Matrix (Fin n) (Fin n) L := (σ : L →ₐ[F] L).mapMatrix
  have h := Polynomial.aeval_algHom_apply sa A p
  rw [show sa A = A from hA] at h
  exact h.symm
theorem ex_kf {P : F[X]} {A : Matrix (Fin n) (Fin n) L} (h : aeval A P = 0) :
    ∃ kf : AdjoinRoot P →ₐ[F] Matrix (Fin n) (Fin n) L, ∀ p, kf (AdjoinRoot.mk P p) = aeval A p := by
  refine ⟨Ideal.Quotient.liftₐ (Ideal.span {P}) (aeval A) fun a ha => ?_, fun p => ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, h, zero_mul]
  · exact Ideal.Quotient.liftₐ_apply _ _ _ _
theorem glob {K : Type} [Field K] [Algebra F K] (hd : Module.finrank F L = m + 1)
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {A : Matrix (Fin n) (Fin n) L}
    (kf : K →ₐ[F] Matrix (Fin n) (Fin n) L) (c1 : ∀ k, kf k * A = A * kf k) (c2 : ∀ k, sm σ n (kf k) = kf k)
    {a : K} (a0 : a ≠ 0) (hk : kf a = A) (y : K ⊗[F] L) (hy : Algebra.norm K y = a) (g : GL (Fin n) L)
    (hg : g.val = A) :
    ∃ δ : GL (Fin n) L, Commute δ g ∧ nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = g := by
  let lf : L →ₐ[F] Matrix (Fin n) (Fin n) L := (Algebra.ofId L _).restrictScalars F
  let ρ : K ⊗[F] L →ₐ[F] Matrix (Fin n) (Fin n) L := Algebra.TensorProduct.lift kf lf
    fun x l => (Algebra.commutes (R := L) l (kf x)).symm
  have hρ : ∀ k l, ρ (k ⊗ₜ l) = kf k * algebraMap L _ l := fun k l =>
    Algebra.TensorProduct.lift_tmul _ _ _ k l
  have hsc : ∀ l : L, sm σ n (algebraMap L _ l) = algebraMap L _ (σ l) := fun l => by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  have hT : ∀ t, ρ (T K σ t) = sm σ n (ρ t) := fun t => by
    induction t with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul k l => rw [T_tmul, hρ, hρ, map_mul, c2, hsc]
  have hC : ∀ t, ρ t * A = A * ρ t := fun t => by
    induction t with
    | zero => simp
    | add x y a b => simp only [map_add, add_mul, mul_add, a, b]
    | tmul k l =>
      rw [hρ, mul_assoc, Algebra.commutes, ← mul_assoc, c1, mul_assoc]
  have hprod := norm_eq' K hd hσ y
  rw [hy] at hprod
  have hyu : IsUnit y := by
    have hu : IsUnit (algebraMap K (K ⊗[F] L) a) := (IsUnit.mk0 a a0).map _
    rw [hprod, Finset.prod_range_succ'] at hu
    exact isUnit_of_mul_isUnit_right hu
  let δ : GL (Fin n) L := (hyu.map ρ).unit
  have hδ : δ.val = ρ y := IsUnit.unit_spec _
  have key : ∀ k, (nrm (GeneralLinearGroup.map σ.toRingHom) k δ).val = ρ (∏ i ∈ Finset.range k, (T K σ)^[i] y) :=
    fun k => by
      induction k with
      | zero => simp [nrm_zero]
      | succ k ih =>
        rw [nrm_succ', Units.val_mul, hδ, Finset.prod_range_succ', map_mul, Function.iterate_zero, id]
        change sm σ n _ * _ = _
        rw [ih, ← hT, map_prod]
        simp only [← Function.iterate_succ_apply' (T K σ)]
  refine ⟨δ, Units.ext ?_, Units.ext ?_⟩
  · rw [Units.val_mul, Units.val_mul, hδ, hg]; exact hC y
  · rw [key, ← hprod, hg, ← hk]
    have : algebraMap K (K ⊗[F] L) a = a ⊗ₜ 1 := rfl
    rw [this, hρ, map_one, mul_one]
end glob
end SimpleTraceFormula.CyclicCentraliserAlgebra
namespace SimpleTraceFormula
open CyclicCentraliserAlgebra GeometricComparison DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
theorem hasse_norm_theorem_for_matrices : LF → HasseNormTheoremForMatrices := by
  intro hLF F L _ _ _ _ _ _ _ σ m n hp hd ho hn T N b _ γ hirr hNl hSl
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hLF F L σ m n hp hd ho hn
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hσ := gen hd ho
  have hp' : (Module.finrank F L).Prime := hd ▸ hp
  have hm : 0 < m := by have := hp.two_le; omega
  set P := γ.val.charpoly with hP
  have : Fact (Irreducible P) := ⟨hirr⟩
  have : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField (AdjoinRoot P) := NumberField.of_module_finite F (AdjoinRoot P)
  have hr : aeval (AdjoinRoot.root P) P = 0 := by
    simp [aeval_def]
  have a0 : AdjoinRoot.root P ≠ 0 := fun e => by
    have h0 : P.coeff 0 ≠ 0 := fun c => (Matrix.isUnits_det_units γ).ne_zero (by
      rw [Matrix.det_eq_sign_charpoly_coeff, ← hP, c, mul_zero])
    rw [e, aeval_def, eval₂_at_zero] at hr
    exact h0 ((algebraMap F (AdjoinRoot P)).injective (by rw [hr, map_zero]))
  obtain ⟨y, hy⟩ : ∃ y : AdjoinRoot P ⊗[F] L, Algebra.norm (AdjoinRoot P) y = AdjoinRoot.root P := by
    rcases isField_tensor_or_norm_surjective (K := AdjoinRoot P) hp' with hF | hall
    · refine hasse' hp' hF _ a0 fun w => ?_
      rcases isField_tensor_or_norm_surjective (E := F) (L := L) (K := Fv (AdjoinRoot P) w) hp' with hE | hall
      · obtain ⟨u, ⟨φ⟩⟩ := ex_phi F w
        exact local_all hd hm ho hn h1 h2 h3 h6 b hirr.separable hNl hSl hE u φ
          (by rw [aeval_algebraMap_apply, hr, map_zero])
      · exact hall _
    · exact hall _
  set g := GeneralLinearGroup.map (algebraMap F L) γ with hg
  have hA : aeval g.val P = 0 := by
    rw [← aeval_map_algebraMap L, hP, ← Matrix.charpoly_map]
    exact Matrix.aeval_self_charpoly _
  have hgs : sm σ n g.val = g.val := sm_mF_eq_mF _
  obtain ⟨kf, hkf⟩ := ex_kf hA
  refine glob hd hσ kf (fun k => ?_) (fun k => ?_) a0 ?_ y hy g rfl
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
    rw [hkf]; exact comm_ae _ _
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
    rw [hkf]; exact sm_aeval_eq_self_of_fixed hgs p
  · rw [AdjoinRoot.root, hkf, aeval_X]
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
open GeometricComparison in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem gc' (hsoft : AdelicGroupProperties) (hAP : AdelicToriProperties) (hLF : LF) (hTPL : LocalTwistedCentraliserProperties) (hUNIT : UnitFundamentalLemma) (hAl : CyclicGlobalAlgebra) (hHN : HasseNormTheoremForMatrices) : GeometricSidesAgree := by
  intro F L _ _ _ _ _ _ _ σ m n hp hd hσ hn T N b hU c μF μL DF DL m₀ mF mL sF sL hc hm₀ hmF hmL hsF' hsL' hμF hμL hDF hDL
  have hsF := hsoft F n; have hsL := hsoft L n
  obtain ⟨cU, hcU, hOMS⟩ := (hUNIT F L σ m n hp hd hσ hn T N b hU).2 sF sL hsF' hsL'
  have hTPS := (hUNIT F L σ m n hp hd hσ hn T N b hU).1
  have hTPLu : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep := fun u =>
    hTPL F L u.1 (b.w u) (m + 1) (b.le u) n (mF u) (mL u) hn (Nat.succ_pos m) (hmF u) (hmL u)
  have hx := (hLF F L σ m n hp hd hσ hn).1
  refine ⟨((cU / (m + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (div_pos hcU (by positivity)).ne', ?_⟩
  intro v φ₀ φ f a hφ₀ hell hloc
  haveI := hsF.lgA; haveI := hsL.lgA; haveI := lcscGroup_away hsF T; haveI := hm₀; haveI := unimodular_away hsF T m₀
  haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v
  haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have cPsi := continuous_compactSupport_triple_prod b.eF.toHomeomorph _ _ _ (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution (μ := m₀) m φ₀ hφ₀)
    (fun u => ⟨(hloc u).2.1.1.continuous, (hloc u).2.1.2⟩) ⟨(hsF.one_locConstCompact (T ∪ N)).1.continuous, (hsF.one_locConstCompact _).2⟩
  have cPhi := continuous_compactSupport_triple_prod b.eL.toHomeomorph _ _ _ (continuous_and_hasCompactSupport_prod φ₀ hφ₀)
    (fun u => ⟨(hloc u).1.1.continuous, (hloc u).1.2⟩) ⟨(hsL.one_locConstCompact b.SL).1.continuous, (hsL.one_locConstCompact _).2⟩
  have hQF : IsCompact (tsupport (Psi b m₀ φ₀ f)) := cPsi.2
  have hQL : IsCompact (nrm (th σ n) (m + 1) '' tsupport (Phi b φ₀ φ)) :=
    cPhi.2.isCompact.image (nrm_cont _ th_cont _)
  have SF := (hAP F n hn).2.2.1 ((m + 1) * c) (by positivity) _ hQF
  have SL := (hAP L n hn).2.2.1 c hc _ hQL
  set I : Set (F[X] × ℤ) := {p | (∃ γ : GL (Fin n) F, γ.val.charpoly = p.1 ∧ Irreducible p.1 ∧
    ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ) ∧
    (p ∈ {p : F[X] × ℤ | ∃ γ : GL (Fin n) F, γ.val.charpoly = p.1 ∧ ∃ x : GA F (Fin n),
      x⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ p.2) * x ∈ tsupport (Psi b m₀ φ₀ f)} ∨
      (p.1.map (algebraMap F L), ((m + 1 : ℕ) : ℤ) * p.2) ∈ {p : L[X] × ℤ | ∃ γ : GL (Fin n) L, γ.val.charpoly = p.1 ∧
        ∃ x : GA L (Fin n), x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ p.2) * x ∈
          nrm (th σ n) (m + 1) '' tsupport (Phi b φ₀ φ)})} with hI
  have hIfin : I.Finite := by
    refine (SF.union (SL.preimage (f := fun p : F[X] × ℤ => (p.1.map (algebraMap F L), ((m + 1 : ℕ) : ℤ) * p.2))
      fun p _ q _ h => ?_)).subset fun p hp => ?_
    · exact Prod.ext (Polynomial.map_injective _ (algebraMap F L).injective (congrArg Prod.fst h))
        (mul_left_cancel₀ (by positivity) (congrArg Prod.snd h))
    · exact hp.2
  haveI := hIfin.fintype
  choose γ hγc hγi δ hδc hδn using fun p : I => p.2.1
  have hγi' : ∀ p, Irreducible (γ p).val.charpoly := fun p => by rw [hγc p]; exact hγi p
  haveI := hsF'; haveI := hsL'; haveI := hmF; haveI := hmL
  refine gc_fin b hp hd hσ hn hsoft hAP hAl hx hTPLu hTPS cU sF sL hOMS c hc μF μL DF DL m₀ mF mL hμF hμL hDF hDL
    φ₀ φ f a hφ₀ hloc γ δ (fun p => p.1.2) hγi' hδc hδn ?_ ?_ ?_ ?_
  · intro p p' g hg h
    obtain ⟨h1, h2⟩ := (gcDist F L σ m n hp hd hσ hn hsoft c hc).1 (γ p) (γ p') _ _ g hg h
    exact Subtype.ext (Prod.ext (by rw [← hγc p, ← hγc p', h1]) h2)
  · intro γ'' hγ'' x hne
    obtain ⟨γ', k', rfl, hirr, δ', hc', hn'⟩ := gcCompF F L σ m n hp hd hσ hn hsoft hAP hHN T N b hU c hc m₀ v φ₀ f
      hφ₀ hell (fun u γ hs hne => ((hloc u).2.2 γ hs).2 hne) (fun γ hr hne => (hOMS γ hr).2 hne) _ hγ'' x hne
    let p : I := ⟨(γ'.val.charpoly, k'), ⟨γ', rfl, hirr, δ', hc', hn'⟩, Or.inl ⟨γ', rfl, x, subset_tsupport _ hne⟩⟩
    obtain ⟨h, hh⟩ := isConj_iff.1 (((hAP F n hn).2.2.2 1 one_pos (γ p) (hγi' p)).2.2.1 γ' (hγc p).symm)
    refine ⟨p, rationalToAdelicGL₄ F _ h⁻¹, Subgroup.mem_sup_left ⟨_, rfl⟩, ?_⟩
    have e := (a_cen ((m + 1) * c) k' (rationalToAdelicGL₄ F _ h)⁻¹).eq
    rw [← hh]; change _ = (rationalToAdelicGL₄ F _ h⁻¹)⁻¹ * (rationalToAdelicGL₄ F _ (γ p) * scA (aI ((m + 1) * c)) ^ k') * rationalToAdelicGL₄ F _ h⁻¹
    simp only [map_mul, map_inv, inv_inv, mul_assoc, e]
  · intro p p' g hg h
    obtain ⟨h1, h2⟩ := (gcDist F L σ m n hp hd hσ hn hsoft c hc).2 (γ p) (γ p') (δ p) (δ p') _ _ (hδn p) (hδn p') g hg h
    exact Subtype.ext (Prod.ext (by rw [← hγc p, ← hγc p', h1]) h2)
  · intro δ' hδ' x hne
    obtain ⟨γ0, δ0, j, g, hg, hirr, hc0, hn0, rfl⟩ := gcCompL F L σ m n hp hd hσ hn hsoft hAl T N b c hc v φ₀ φ hφ₀ hell
      _ hδ' x hne
    have e1 : nrm (th σ n) (m + 1) (rationalToAdelicGL₄ L _ δ0 * scA (aI c) ^ j) =
        rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ0) * scA (aI c) ^ (((m + 1 : ℕ) : ℤ) * j) := by
      rw [nrm_δL b hσ hsF.ext γ0 δ0 hn0 c j, map_mul, iota_rat, map_zpow, iota_a b hsF.ext,
        show ((m : ℝ) + 1) * c = ((m + 1 : ℕ) : ℝ) * c by push_cast; ring, scalarIdele_natCast_mul, ← zpow_natCast,
        ← _root_.zpow_mul]
    let p : I := ⟨(γ0.val.charpoly, j), ⟨γ0, rfl, hirr, δ0, hc0, hn0⟩, Or.inr ⟨GeneralLinearGroup.map (algebraMap F L) γ0,
      charpoly_generalLinearGroup_map _ _, g * x, _, subset_tsupport _ hne, by
        rw [nrm_conj' _ _ _ _ (th_iter hσ x), nrm_conj' _ _ _ _ (th_iter hσ g), e1]; group⟩⟩
    obtain ⟨g', hg', heq⟩ := gcConjL F L σ m n hp hd hσ hn hsoft hAP hAl (γ p) γ0 (δ p) δ0 (hγi' p) (hγc p) (hδc p) hc0
      (hδn p) hn0 c hc j
    refine ⟨p, g' * g, mul_mem hg' hg, ?_⟩
    change (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ0 * scA (aI c) ^ j) * g = _
    rw [heq, map_mul]; group; rfl
theorem gc : AdelicGroupProperties → AdelicToriProperties → LF → LocalTwistedCentraliserProperties → UnitFundamentalLemma → GeometricSidesAgree := fun hs hA hL hT hU => gc' hs hA hL hT hU cyclicGlobalAlgebra_holds (hasse_norm_theorem_for_matrices hL)
end SimpleTraceFormula
end
end
