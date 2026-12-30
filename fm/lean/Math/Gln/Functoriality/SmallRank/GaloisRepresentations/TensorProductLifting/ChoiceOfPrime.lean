import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1

theorem big_l {K : Fld} [NumberField K] {D : Set (Ideal Zb)} (m m' k : ℕ) (N0 : 0 < m * m' * k) (dv : IsSplitPlaceSetAwayFromEll 1 K D) :
    ∃ C : ℕ, ∀ l : ℕ, l.Prime → C < l → (∀ P ∈ D, (l : Zb) ∉ P) ∧
      (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]) ∧
      m.factorial * (m * (m ^ 1 * k) + 1) + 1 < l ∧ m'.factorial * (m' * (m ^ 2 * k) + 1) + 1 < l ∧
      2 * (m ^ 2 * k) < l ∧ m' < l := by
  obtain ⟨B, hB⟩ := dv.fin
  obtain ⟨Q, hQ⟩ := exists_placeNorm_bound K B
  refine ⟨Q ^ (m * m' * k) + B.sup id + (m.factorial * (m * (m ^ 1 * k) + 1) + 1) +
    (m'.factorial * (m' * (m ^ 2 * k) + 1) + 1) + 2 * (m ^ 2 * k) + m', fun l hl hC =>
    ⟨fun P hP => not_mem_of_big (dv.max P hP) (hB P hP) hl (by omega), fun P hP => ?_, by omega, by omega, by omega,
      by omega⟩⟩
  have q2 : 2 ≤ GaloisComparison.qq K P := TensorProductLifting.ST.two_le_residueCard_of_isMaximal inferInstance (dv.max P hP)
  have q1 : GaloisComparison.qq K P ^ (m * m' * k) ≤ Q ^ (m * m' * k) := Nat.pow_le_pow_left (hQ P (dv.max P hP) (hB P hP)) _
  have q3 : 1 < GaloisComparison.qq K P ^ (m * m' * k) := Nat.one_lt_pow N0.ne' (by omega)
  intro h
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl.one_lt] at h
  omega

lemma isDivisionPlaceSet_of_notMem {K : Fld} {m l : ℕ} {D : Set (Ideal Zb)} (d : IsDivisionPlaceSet 1 m K D) (h : ∀ P ∈ D, (l : Zb) ∉ P) : IsDivisionPlaceSet l m K D :=
  ⟨⟨d.1.max, d.1.spl, h, d.1.fin, d.1.inv⟩, d.2⟩

lemma isTypedIwahoriForm_one₂ {K : Fld} [NumberField K] {n u l : ℕ} {π : Cusp K (Fin n)} {D U : Set (Ideal Zb)} (h : IsTypedIwahoriForm π u l D U) :
    IsTypedIwahoriForm π u 1 D U := by
  refine ⟨h.rg, h.ap, fun P hP => ?_, h.sph, h.iwa⟩
  obtain ⟨e, ϑ, pe, J, -, t⟩ := h.ty P hP
  exact ⟨e, ϑ, pe, J, pe.ne_one, t⟩

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem iso_red_of_baseChange (hy : Hy) {E₀ E : Fld} [NumberField E₀] [NumberField E] {ι : Ql l ≃+* ℂ} {π : Cusp E₀ (Fin n)}
    {σ : Cusp E (Fin n)} {R r : Rep n (Ol l)} (n0 : 0 < n) (le : E₀ ≤ E) (u : π.Unitary) (v : σ.Unitary)
    (aR : IsAttachedIntegerExponent π ι (hf n) R) (b : IsWeakBaseChangeOf π σ) (ar : IsAttachedIntegerExponent σ ι (hf n) r) (ir : Irr (Gal E) (red R)) :
    Iso (Gal E) (red R) (red r) := by
  have sR : IsAttachedIntegerExponent σ ι (hf n) R := ((hy.att l n E₀ ι π _ R n0 u aR).1 E σ le).1 b
  obtain ⟨X, hX⟩ := ((hy.att l n E ι σ _ R n0 v sR).2.2.2.1 r ar).2.2 ir
  exact iso_red hX

theorem ims_of_disjoint_extension (hy : Hy) {E : Fld} {m m' c : ℕ} {r : Rep m (Ol l)} {r' : Rep m' (Ol l)} (fd : Fd E)
    (ir : IsRep (Gal E) r) (ir' : IsRep (Gal E) r') (h : Ims c E r r') (lc : ¬ l ∣ c) :
    ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ E ≤ X ∧
      ∀ E' : Fld, E ≤ E' → LinearlyDisjointFromGalois E E' X → Ims c E' r r' := by
  obtain ⟨X₁, f1, g1, l1, -, -, h1⟩ := hy.imUp l m E r fd ir
  obtain ⟨X₂, f2, g2, l2, -, -, h2⟩ := hy.imUp l m' E r' fd ir'
  obtain ⟨X₃, f3, g3, l3, -, -, h3⟩ := hy.imUp l (m * m') E (tn r r') fd (mt1.isRep_tensor₂ ir ir')
  refine ⟨X₁ ⊔ X₂ ⊔ X₃, inferInstance, galOver_sup (galOver_sup g1 g2) g3, l1.trans (le_sup_left.trans le_sup_left),
    fun E' le d => ⟨(h1 _ E' (le_sup_left.trans le_sup_left) le d).2.1 h.1,
      (h2 _ E' (le_sup_right.trans le_sup_left) le d).2.1 h.2.1,
      (h3 _ E' le_sup_right le d).2.2 h.2.2.1, fun hc => absurd hc lc⟩⟩

lemma galOver_kp_of_galOver_bot₂ {E X : Fld} (le : E ≤ X) (g : GalOver ⊥ X) : GalOver (kp E) X :=
  ⟨inf_le_left.trans le, fun a _ h hh => g.2 a (Gal_bot a) h hh⟩

end mm1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1

lemma irr_tensor_red {l : ℕ} [Fact l.Prime] {m n : ℕ} {H : Subgroup G} {r : Rep m (Ol l)} {r' : Rep n (Ol l)}
    (h : Irr H (red (tn r r'))) : Irr H (tn (red r) (red r')) := by
  rwa [show red (tn r r') = tn (red r) (red r') from funext (mt1.red_tensor r r')] at h

theorem stage2 (hy : Hy) {m m' k : ℕ} (pm : PrimeRankParameters m m' k) {K₀ E₁ : Fld} [NumberField K₀] [NumberField E₁]
    {π₀ : Cusp K₀ (Fin m)} {σ₁ : Cusp E₁ (Fin m)} {σ₁' : Cusp E₁ (Fin m')} {D : Set (Ideal Zb)}
    (fd₀ : Fd K₀) (w0 : W0 π₀) (tw : FieldTower₃ K₀ E₁) (dg : IsDivisionPlaceSet 1 m E₁ D) (hk : ∀ P ∈ D, (k : Zb) ∉ P)
    (keep : ∀ P ∈ D, loc K₀ P ≤ Gal E₁ ∧ HasLargePrimeOrderType π₀ 1 P) (seed : ∃ P ∈ D, PSeed π₀ P)
    (sph0 : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin m)), FieldTower₃ E₁ K' → π'.Unitary → IsWeakBaseChangeOf π₀ π' →
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P)
    (same : ∃ P ∈ D, HaveTypesOfSameOrder π₀ σ₁ P)
    (fa : IsTypedIwahoriForm σ₁ (m * k) 1 D ∅) (fb : IsTypedIwahoriForm σ₁' (m ^ 2 * k) 1 D ∅) : PT σ₁ σ₁' := by
  have fdE : Fd E₁ := fa.rg.fd
  have m0 : 0 < m := pm.pm.pos
  have m0' : 0 < m' := pm.pm'.pos
  have k0' : 0 < k := pm.pk.pos
  have mlt := pm.lt
  have m2 := pm.pm.two_le
  have N0 : 0 < m * m' * k := by positivity
  obtain ⟨C, hC⟩ := big_l (K := E₁) m m' k N0 dg.1
  obtain ⟨l, hl, Cl, lr⟩ := exists_large_prime_split_completely E₁ inferInstance C
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨nD, nq, b1, b2, b3, b4⟩ := hC l hl Cl
  have l2 : ¬ l ∣ m ^ 2 * k := fun h => by have := Nat.le_of_dvd (by positivity) h; omega
  have lc : ¬ l ∣ 2 * (m * k) := fun h => by
    have := Nat.le_of_dvd (by positivity) h
    have : m * k ≤ m ^ 2 * k := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have dgl : IsDivisionPlaceSet l m E₁ D := isDivisionPlaceSet_of_notMem dg nD
  have fal : IsTypedIwahoriForm σ₁ (m * k) l D ∅ := typedForm_l fa ⟨m' * k, by ring⟩ nq
  have fbl : IsTypedIwahoriForm σ₁' (m ^ 2 * k) l D ∅ := typedForm_l fb ⟨m * k, by ring⟩ nq
  have spE : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl E₁ P := fun P hP h g hg => lr P hP h hg.1
  obtain ⟨r₁, ar₁, sr₁⟩ := rep_of hy ι fal dgl spE
  obtain ⟨r₁', ar₁', sr₁'⟩ := rep_of hy ι fbl dgl spE
  have I1 : Ims (2 * (m * k)) E₁ r₁ r₁' := ims hy pm dgl hk fal fbl ar₁ ar₁' sr₁ sr₁' lr b1 b2 l2 lc
  obtain ⟨P₀, hP₀, -⟩ := dg.2.1
  obtain ⟨π₃, c3, ap3, cg3, ut3, out3⟩ := hy.w2 l m (m * k) 1 E₁ ι σ₁ D fa.rg fa.ap one_pos dgl.1 ⟨P₀, hP₀⟩
    (fun P hP => lo_sc hy.lo fa.rg (fa.ty P hP))
    (fun P hP h => ⟨spE P hP h, (by omega : m ≤ l).trans (le_placeNorm_of_mem E₁ hP h)⟩)
    (fun P hP hD => fa.sph P hP hD (by simp))
  have u3 : π₃.Unitary := c3.1
  have lo3 := fun P => hy.lo m E₁ π₃ P m0 fdE u3
  have gd3 : Gd π₃ := fun P hP => by
    by_cases hD : P ∈ D
    · exact Or.inl (dg.1.spl P hD)
    by_cases h : (l : Zb) ∈ P
    · exact Or.inl (spE P hP h)
    · exact Or.inr ((out3 P hP hD).1 h)
  have rg3 : Rg π₃ := ⟨fa.rg.odd, fa.rg.one, fdE, c3, (lo3 P₀).2.1 1 one_pos fa.rg.odd ap3, gd3⟩
  have tyT : ∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType σ₁ P e ϑ → IsDepthZeroSupercuspidalType π₃ P e ϑ := fun P hP =>
    ((lo3 P).2.2.2.2.2.2.2.2.2.1 σ₁ fa.rg.conjSelfDual₂.1 (ut3 P hP)).2.2
  have ty3 : ∀ P ∈ D, HasLargePrimeOrderType π₃ l P := fun P hP => by
    obtain ⟨e, ϑ, pe, J, el, t⟩ := fal.ty P hP
    exact ⟨e, ϑ, pe, J, el, tyT P hP e ϑ t⟩
  obtain ⟨N₃, fN₃, gN₃, k3⟩ := hy.kill m E₁ π₃ {P | P.IsMaximal ∧ (l : Zb) ∈ P} {l} fdE u3
    (fun P hP h => h l (Finset.mem_singleton_self l) hl hP.2)
  obtain ⟨X, fX, gX, lX, hX⟩ := ims_of_disjoint_extension hy fdE ar₁.1 ar₁'.1 I1 lc
  obtain ⟨Bs, hBs⟩ := dg.1.fin
  obtain ⟨E₂, t12, fd2, -, dj, kD, kl⟩ := enlarge2 hy.fl fdE fX (galOver_kp_of_galOver_bot₂ lX gX) fN₃ gN₃
    (S := D) (Z := {P | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := insert l Bs)
    (fun P hP => ⟨dg.1.max P hP, fun h => hBs P hP fun p hp => h p (Finset.mem_insert_of_mem hp)⟩)
    (fun P hP => ⟨hP.1, fun h => h l (Finset.mem_insert_self l Bs) hl hP.2⟩) dg.1.inv
  haveI : NumberField E₂ := mt1.nf fd2
  have le12 := mh1.le_of_fieldTower₃ t12
  have I2 : Ims (2 * (m * k)) E₂ r₁ r₁' := hX E₂ le12 dj
  have keep12 : ∀ P ∈ D, loc E₁ P ≤ Gal E₂ := fun P hP => by rw [← (kD P hP).2]; exact inf_le_right
  have tw02 : FieldTower₃ K₀ E₂ := tw.trans t12
  have k0 : ∀ P ∈ D, loc K₀ P ≤ Gal E₂ := fun P hP => keep_tr (mh1.le_of_fieldTower₃ tw) (keep P hP).1 (keep12 P hP)
  have dm := dg.1.max
  obtain ⟨ρ₁, v1, bc1⟩ := hy.baseChangeSupercuspidal₂ m E₁ E₂ σ₁ P₀ m0 fdE t12 fa.rg.conjSelfDual₂.1 (lo_sc hy.lo fa.rg (fa.ty P₀ hP₀))
    (keep12 P₀ hP₀)
  obtain ⟨ρ₁', v1', bc1'⟩ := hy.baseChangeSupercuspidal₂ m' E₁ E₂ σ₁' P₀ m0' fdE t12 fb.rg.conjSelfDual₂.1 (lo_sc hy.lo fb.rg (fb.ty P₀ hP₀))
    (keep12 P₀ hP₀)
  obtain ⟨ρ₃, v3, bc3⟩ := hy.baseChangeSupercuspidal₂ m E₁ E₂ π₃ P₀ m0 fdE t12 u3 (lo_sc hy.lo rg3 (ty3 P₀ hP₀)) (keep12 P₀ hP₀)
  have sc0 : IsSupercuspidalAt₂ π₀ P₀ := by
    obtain ⟨e0, ϑ0, -, -, -, t0⟩ := (keep P₀ hP₀).2
    exact (hy.lo m K₀ π₀ P₀ m0 fd₀ w0.1.1).2.2.2.2.2.2.2.2.1 e0 ϑ0 t0
  obtain ⟨ρ₀, v0, bc0⟩ := hy.baseChangeSupercuspidal₂ m K₀ E₂ π₀ P₀ m0 fd₀ tw02 w0.1.1 sc0 (k0 P₀ hP₀)
  have fa2 : IsTypedIwahoriForm ρ₁ (m * k) l D ∅ := isTypedIwahoriForm_baseChange hy.up fdE t12 fa.rg.conjSelfDual₂.1 v1 bc1 dm keep12 fal
  have fb2 : IsTypedIwahoriForm ρ₁' (m ^ 2 * k) l D ∅ := isTypedIwahoriForm_baseChange hy.up fdE t12 fb.rg.conjSelfDual₂.1 v1' bc1' dm keep12 fbl
  have up3 := hy.up m E₁ E₂ π₃ ρ₃ fdE t12 u3 v3 bc3
  have f3 : IsTypedIwahoriForm ρ₃ 1 l D ∅ := ⟨up3.2.2.2.2.1 rg3, (up3.2.2.2.2.2.1 1).1 ap3,
    fun P hP => ty1_up hy.up fdE t12 u3 v3 bc3 (dm P hP) (keep12 P hP) (ty3 P hP),
    fun P hP hD _ => by
      by_cases h : (l : Zb) ∈ P
      · exact (k3 E₂ ρ₃ t12 v3 bc3 P ⟨hP, h⟩ (kl P ⟨hP, h⟩ hD)).1 ((out3 P hP hD).2 h)
      · exact sph_up hy.up fdE t12 u3 v3 bc3 ((out3 P hP hD).1 h),
    fun P hP => absurd hP (by simp)⟩
  have up0 := hy.up m K₀ E₂ π₀ ρ₀ fd₀ tw02 w0.1.1 v0 bc0
  have ap0 : HasArithmeticProgressionWeights π₀ 1 := ((hy.lo m K₀ π₀ P₀ m0 fd₀ w0.1.1).1.1 w0).2
  have sph0' : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph ρ₀ P := sph0 E₂ ρ₀ t12 v0 bc0
  have f0 : IsTypedIwahoriForm ρ₀ 1 1 D ∅ := ⟨⟨fa.rg.odd, fa.rg.one, fd2, up0.2.1 w0.1,
      (hy.lo m E₂ ρ₀ P₀ m0 fd2 v0).2.1 1 one_pos fa.rg.odd ((up0.2.2.2.2.2.1 1).1 ap0),
      fun P hP => if h : P ∈ D then Or.inl (mh1.spl_mono fdE.1 fd2.1 le12 (dg.1.spl P h))
        else Or.inr (sph0' P hP h)⟩,
    (up0.2.2.2.2.2.1 1).1 ap0, fun P hP => ty1_up hy.up fd₀ tw02 w0.1.1 v0 bc0 (dm P hP) (k0 P hP) (keep P hP).2,
    fun P hP hD _ => sph0' P hP hD, fun P hP => absurd hP (by simp)⟩
  have dg2 : IsDivisionPlaceSet 1 m E₂ D := degreeSet_up fdE fd2 le12 keep12 dg
  have dgl2 : IsDivisionPlaceSet l m E₂ D := isDivisionPlaceSet_of_notMem dg2 nD
  obtain ⟨Ps, hPs, ps⟩ := seed
  obtain ⟨e, ϑ, pe, -, -, te⟩ := fb2.ty Ps hPs
  have pt0 : PT ρ₀ ρ₁' := ps E₂ m' ρ₀ ρ₁' e ϑ tw02 (k0 Ps hPs) v0 bc0 fb2.rg.conjSelfDual₂
    ((Nat.coprime_primes pm.pm pm.pm').2 pm.lt.ne) pe te
  obtain ⟨Pq, hPq, e', ϑa, ϑb, pe', J', t0, t1⟩ := same
  have sm : HaveTypesOfSameOrder ρ₃ ρ₀ Pq := ⟨e', ϑb, ϑa, pe', J',
    isDepthZeroSupercuspidalType_baseChange hy.up fdE t12 u3 v3 bc3 (dm Pq hPq) (keep12 Pq hPq) (tyT Pq hPq e' ϑb t1),
    isDepthZeroSupercuspidalType_baseChange hy.up fd₀ tw02 w0.1.1 v0 bc0 (dm Pq hPq) (k0 Pq hPq) t0⟩
  have pt3 : PT ρ₃ ρ₁' := hy.core m m' k E₂ ρ₃ ρ₀ ρ₁' D pm dg2 hk (isTypedIwahoriForm_one₂ f3) f0 (isTypedIwahoriForm_one₂ fb2) ⟨Pq, hPq, sm⟩ pt0
  have spE2 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl E₂ P := fun P hP h =>
    mh1.spl_mono fdE.1 fd2.1 le12 (spE P hP h)
  obtain ⟨ra, ara, sra⟩ := rep_of hy ι fa2 dgl2 spE2
  obtain ⟨rb, arb, srb⟩ := rep_of hy ι f3 dgl2 spE2
  obtain ⟨r', ar', sr'⟩ := rep_of hy ι fb2 dgl2 spE2
  obtain ⟨R₃, aR₃, -, -⟩ := hy.gal l m E₁ ι π₃ P₀ rg3 (Or.inr spE) (dg.1.spl P₀ hP₀) (lo_sc hy.lo rg3 (ty3 P₀ hP₀))
    (dgl.1.ne P₀ hP₀)
  have irr1 : Irr (Gal E₂) (red r₁) := irr_mono inf_le_left (mh1.irr_left (irr_tensor_red I2.2.2.1) m0')
  have irr1' : Irr (Gal E₂) (red r₁') := irr_mono inf_le_left (mh1.irr_right (irr_tensor_red I2.2.2.1) m0)
  have i1 : Iso (Gal E₂) (red r₁) (red ra) := iso_red_of_baseChange hy m0 le12 fa.rg.conjSelfDual₂.1 v1 ar₁ bc1 ara irr1
  have i1' : Iso (Gal E₂) (red r₁') (red r') := iso_red_of_baseChange hy m0' le12 fb.rg.conjSelfDual₂.1 v1' ar₁' bc1' ar' irr1'
  have I3 : Ims (2 * (m * k)) E₂ ra r' := ims_of_iso_red i1 i1' I2
  have iab : Iso (Gal E₂) (red ra) (red rb) := cong_iso hy m0 fdE le12 fa.rg.conjSelfDual₂.1 u3 v1 v3 ar₁ aR₃ cg3 bc1 bc3
    ara arb (irr_iso i1 irr1)
  have ptab : PT ρ₁ ρ₁' := hy.hs l m m' k (m * k) 1 E₂ ι ρ₁ ρ₃ ρ₁' ra rb r' D pm (Or.inr ⟨rfl, rfl⟩) dgl2 hk fa2 f3
    fb2 ara arb ar' sra srb sr' iab I3 pt3
  obtain ⟨Pa, hPa, Pb, hPb, far, -, -⟩ := dg.2.1
  have h2 : ∀ P ∈ D, Spl E₁ P ∧ loc E₁ P ≤ Gal E₂ ∧ HasLargePrimeOrderType σ₁ 1 P ∧ HasLargePrimeOrderType σ₁' 1 P :=
    fun P hP => ⟨dg.1.spl P hP, keep12 P hP, fa.ty P hP, fb.ty P hP⟩
  exact (hy.auxLiftingHypothesis m m' (m * k) (m ^ 2 * k) E₁ E₂ σ₁ σ₁' ρ₁ ρ₁' ![Pa, Pb] pm.pm pm.pm' pm.lt.ne t12 fa.rg fb.rg
    fa.ap fb.ap (by positivity) (le_of_eq (by ring)) v1 v1' bc1 bc1' (by simpa using far)
    (fun i => by fin_cases i; exacts [h2 Pa hPa, h2 Pb hPb])).2 ptab

end mm1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1
variable {l : ℕ} [Fact l.Prime]

theorem exists_attached_semisimple_of_split (hy : Hy) {K : Fld} [NumberField K] {n m : ℕ} {D : Set (Ideal Zb)} (ι : Ql l ≃+* ℂ)
    {π : Cusp K (Fin n)} (rg : Rg π) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P) (dg : IsDivisionPlaceSet l m K D)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) := by
  obtain ⟨P, hP, -, -, -, -, -⟩ := dg.2.1
  obtain ⟨R, a, b, -⟩ := hy.gal l n K ι π P rg (Or.inr sp) (dg.1.spl P hP) (lo_sc hy.lo rg (ty P hP)) (dg.1.ne P hP)
  exact ⟨R, a, b⟩

theorem reps_step (hy : Hy) {m m' k : ℕ} (pm : PrimeRankParameters m m' k) {K₁ E₁ : Fld} [NumberField K₁] [NumberField E₁]
    (ι : Ql l ≃+* ℂ) {τa τ₁ : Cusp K₁ (Fin m)} {τa' τ₁' : Cusp K₁ (Fin m')} {σ σ₁ : Cusp E₁ (Fin m)}
    {σ' σ₁' : Cusp E₁ (Fin m')} {D U : Set (Ideal Zb)} (fd1 : Fd K₁) (le : K₁ ≤ E₁)
    (inDefiniteUnitaryRange₂ : Rg τa) (rga' : Rg τa') (rg1 : Rg τ₁) (rg1' : Rg τ₁')
    (tya : ∀ P ∈ D, HasLargePrimeOrderType τa l P) (tya' : ∀ P ∈ D, HasLargePrimeOrderType τa' l P) (ty1 : ∀ P ∈ D, HasLargePrimeOrderType τ₁ l P)
    (ty1' : ∀ P ∈ D, HasLargePrimeOrderType τ₁' l P) (cg : HasCongruentHeckePolynomials ι τa τ₁) (cg' : HasCongruentHeckePolynomials ι τa' τ₁')
    (dgK : IsDivisionPlaceSet l m K₁ D) (spK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P)
    (dgE : IsDivisionPlaceSet l m E₁ D) (hk : ∀ P ∈ D, (k : Zb) ∉ P) (lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₁)
    (fσ : IsTypedIwahoriForm σ (m * k) l D U) (fσ₁ : IsTypedIwahoriForm σ₁ (m * k) l D ∅) (fσ' : IsTypedIwahoriForm σ' (m ^ 2 * k) l D U)
    (fσ₁' : IsTypedIwahoriForm σ₁' (m ^ 2 * k) l D ∅) (ba : IsWeakBaseChangeOf τa σ) (b1 : IsWeakBaseChangeOf τ₁ σ₁) (ba' : IsWeakBaseChangeOf τa' σ') (b1' : IsWeakBaseChangeOf τ₁' σ₁')
    (h1 : m.factorial * (m * (m ^ 1 * k) + 1) + 1 < l) (h2 : m'.factorial * (m' * (m ^ 2 * k) + 1) + 1 < l)
    (l2 : ¬ l ∣ m ^ 2 * k) :
    ∃ (ra rb : Rep m (Ol l)) (ra' rb' : Rep m' (Ol l)), IsAttachedIntegerExponent σ ι (hf m) ra ∧ IsAttachedIntegerExponent σ₁ ι (hf m) rb ∧
      IsAttachedIntegerExponent σ' ι (hf m') ra' ∧ IsAttachedIntegerExponent σ₁' ι (hf m') rb' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E₁) (gen ra) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E₁) (gen rb) ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E₁) (gen ra') ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E₁) (gen rb') ∧ Iso (Gal E₁) (red ra) (red rb) ∧
      Iso (Gal E₁) (red ra') (red rb') ∧ Ims 1 E₁ ra ra' := by
  have m0 : 0 < m := pm.pm.pos
  have m0' : 0 < m' := pm.pm'.pos
  have spE : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl E₁ P := fun P hP h g hg => lr P hP h hg.1
  obtain ⟨ra, ara, sra⟩ := rep_of hy ι fσ dgE spE
  obtain ⟨rb, arb, srb⟩ := rep_of hy ι fσ₁ dgE spE
  obtain ⟨ra', ara', sra'⟩ := rep_of hy ι fσ' dgE spE
  obtain ⟨rb', arb', srb'⟩ := rep_of hy ι fσ₁' dgE spE
  obtain ⟨Ra, aRa, -⟩ := exists_attached_semisimple_of_split hy ι inDefiniteUnitaryRange₂ tya dgK spK
  obtain ⟨Ra', aRa', -⟩ := exists_attached_semisimple_of_split hy ι rga' tya' dgK spK
  obtain ⟨R1, aR1, -⟩ := exists_attached_semisimple_of_split hy ι rg1 ty1 dgK spK
  obtain ⟨R1', aR1', -⟩ := exists_attached_semisimple_of_split hy ι rg1' ty1' dgK spK
  have I : Ims 1 E₁ rb rb' := ims hy pm dgE hk fσ₁ fσ₁' arb arb' srb srb' lr h1 h2 l2 (Nat.Prime.not_dvd_one Fact.out)
  have ib : Irr (Gal E₁) (red rb) := irr_mono inf_le_left (mh1.irr_left (irr_tensor_red I.2.2.1) m0')
  have ib' : Irr (Gal E₁) (red rb') := irr_mono inf_le_left (mh1.irr_right (irr_tensor_red I.2.2.1) m0)
  have i : Iso (Gal E₁) (red rb) (red ra) := cong_iso hy m0 fd1 le rg1.conjSelfDual₂.1 inDefiniteUnitaryRange₂.conjSelfDual₂.1 fσ₁.rg.conjSelfDual₂.1 fσ.rg.conjSelfDual₂.1
    aR1 aRa (cg_symm cg) b1 ba arb ara ib
  have i' : Iso (Gal E₁) (red rb') (red ra') := cong_iso hy m0' fd1 le rg1'.conjSelfDual₂.1 rga'.conjSelfDual₂.1 fσ₁'.rg.conjSelfDual₂.1
    fσ'.rg.conjSelfDual₂.1 aR1' aRa' (cg_symm cg') b1' ba' arb' ara' ib'
  exact ⟨ra, rb, ra', rb', ara, arb, ara', arb', sra, srb, sra', srb', iso_symm i, iso_symm i', ims_of_iso_red i i' I⟩

end mm1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1

lemma not_off_mono {B B' : Finset ℕ} {P : Ideal Zb} (h : B ⊆ B') (n : ¬ Off B P) : ¬ Off B' P :=
  fun o => n fun p hp => o p (h hp)

theorem exists_tower_split_local (hFl : PolarisedDeformation.K.Fl) {K N : Fld} (hK : Fd K) (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N)
    {D Z : Set (Ideal Zb)} {l : ℕ} {BZ : Finset ℕ} (hl : l.Prime) (dv : IsSplitPlaceSetAwayFromEll 1 K D)
    (lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off BZ P) (ZD : ∀ P ∈ Z, P ∉ D) (Zl : ∀ P ∈ Z, (l : Zb) ∉ P) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ (∀ P ∈ D, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₁) ∧ ∀ P ∈ Z, loc K₁ P ≤ Gal N := by
  obtain ⟨Bs, hBs⟩ := dv.fin
  have gK : GalOver (kp K) K := ⟨inf_le_left, fun g hg x hx => mh1.conj_mem_gal_of_cm_kp hK.1 hg hx⟩
  obtain ⟨K₁, t, fd, -, -, kS, kZ⟩ := enlarge2 hFl hK hK.1.fd gK fN gN
    (S := D ∪ {P | P.IsMaximal ∧ (l : Zb) ∈ P}) (Z := Z) (B := Bs ∪ BZ ∪ {l})
    (fun P hP => hP.elim (fun h => ⟨dv.max P h, not_off_mono (by intro x; simp; tauto) (hBs P h)⟩)
      fun h => ⟨h.1, fun o => o l (by simp) hl h.2⟩)
    (fun P hP => ⟨(hZ P hP).1, not_off_mono (by intro x; simp; tauto) (hZ P hP).2⟩)
    (fun P hP g hg => hP.elim (fun h => Or.inl (dv.inv P h g hg))
      fun h => Or.inr ⟨WeilDeligneTheory.max_smul g h.1, mh1.nat_mem_smul.2 h.2⟩)
  refine ⟨K₁, t, fd, fun P hP => kS P (Or.inl hP), fun P hP h x hx => ?_,
    fun P hP => kZ P hP fun h => h.elim (ZD P hP) fun h' => Zl P hP h'.2⟩
  have e := (kS P (Or.inr ⟨hP, h⟩)).2
  have : x ∈ loc K₁ P := by rw [e]; exact ⟨hx, lr P hP h hx⟩
  exact this.2

theorem inDefiniteUnitaryRangeOdd_of_ap (hLo : PolarisedDeformation.K.Lo) {K : Fld} [NumberField K] {n u : ℕ} {π : Cusp K (Fin n)} (fd : Fd K) (c : IsUnitaryConjSelfDual π)
    (ap : HasArithmeticProgressionWeights π u) (u0 : 0 < u) (od : Odd n) (one : 1 < n) (gd : Gd π) : Rg π :=
  ⟨od, one, fd, c, (hLo n K π ⊥ (by omega) fd c.1).2.1 u u0 od ap, gd⟩

theorem cong_step (hy : Hy) {K : Fld} [NumberField K] {n u l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    {π : Cusp K (Fin n)} {D U : Set (Ideal Zb)} (fm : IsTypedIwahoriForm π u l D U)
    (lrg : Lrg (Classical.choose (hy.cong1 n u)) l K) (dv : IsSplitPlaceSetAwayFromEll l K D) (dvU : IsSplitPlaceSetAwayFromEll l K U) (ne : D.Nonempty)
    (dj : Disjoint D U) (cy : ∀ P ∈ U, loc K P ≤ Gal (cyc l)) (u0 : 0 < u) :
    ∃ π₁ : Cusp K (Fin n), Rg π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ HasCongruentHeckePolynomials ι π π₁ ∧ (∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π₁ P e ϑ) ∧
      (∀ P ∈ D, HasLargePrimeOrderType π₁ l P) ∧ (∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π₁ P X) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π₁ P := by
  have n0 : 0 < n := by have := fm.rg.one; omega
  obtain ⟨π₁, c, ap, cg, ut, ps, sp⟩ := Classical.choose_spec (hy.cong1 n u) l K ι π D U fm.rg fm.ap lrg dv dvU ne dj
    (fun P hP => lo_sc hy.lo fm.rg (fm.ty P hP)) (fun P hP => ⟨fm.iwa P hP, cy P hP⟩) fm.sph
  have ty : ∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π₁ P e ϑ := fun P hP =>
    ((hy.lo n K π₁ P n0 fm.rg.fd c.1).2.2.2.2.2.2.2.2.2.1 π fm.rg.conjSelfDual₂.1 (ut P hP)).2.2
  have gd : Gd π₁ := fun P hP => by
    by_cases hD : P ∈ D
    · exact Or.inl (dv.spl P hD)
    by_cases hU : P ∈ U
    · exact Or.inl (dvU.spl P hU)
    · exact Or.inr (sp P hP hD hU)
  refine ⟨π₁, inDefiniteUnitaryRangeOdd_of_ap hy.lo fm.rg.fd c ap u0 fm.rg.odd fm.rg.one gd, ap, cg, ty, fun P hP => ?_, ps, sp⟩
  obtain ⟨e, ϑ, pe, J, el, t⟩ := fm.ty P hP
  exact ⟨e, ϑ, pe, J, el, ty P hP e ϑ t⟩

theorem isTypedIwahoriForm_empty_of_spherical (hy : Hy) {K E : Fld} [NumberField K] [NumberField E] {n u l : ℕ} {π : Cusp K (Fin n)}
    {σ : Cusp E (Fin n)} {D U : Set (Ideal Zb)} (fd : Fd K) (t : FieldTower₃ K E) (rg : Rg π) (ap : HasArithmeticProgressionWeights π u)
    (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P) (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π P)
    (ps : ∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π P X) (v : σ.Unitary) (bc : IsWeakBaseChangeOf π σ) (dm : ∀ P ∈ D, P.IsMaximal)
    (keep : ∀ P ∈ D, loc K P ≤ Gal E) (kill : ∀ P ∈ U, (∃ X, IsUnlinkedPrincipalSeries π P X) → Sph σ P) : IsTypedIwahoriForm σ u l D ∅ := by
  have c := hy.up n K E π σ fd t rg.conjSelfDual₂.1 v bc
  refine ⟨c.2.2.2.2.1 rg, (c.2.2.2.2.2.1 u).1 ap,
    fun P hP => ty1_up hy.up fd t rg.conjSelfDual₂.1 v bc (dm P hP) (keep P hP) (ty P hP), fun P hP hD _ => ?_,
    fun P hP => absurd hP (by simp)⟩
  by_cases hU : P ∈ U
  · exact kill P hU (ps P hU)
  · exact sph_up hy.up fd t rg.conjSelfDual₂.1 v bc (sph P hP hD hU)

end mm1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1

theorem main (hy : Hy) : M.Main := by
  intro m m' k K₀ K _ _ π₀ τ τ' D U pm fd₀ twK w0 dg hk keepK seed same pots dvU dj fτ fτ'
  have fdK : Fd K := fτ.rg.fd
  have m0 : 0 < m := pm.pm.pos
  have m0' : 0 < m' := pm.pm'.pos
  have k0' : 0 < k := pm.pk.pos
  have mlt := pm.lt
  have m2 := pm.pm.two_le
  have N0 : 0 < m * m' * k := by positivity
  have dm := dg.1.max
  obtain ⟨C₀, hC₀⟩ := big_l (K := K) m m' k N0 dg.1
  obtain ⟨Ct, hT⟩ := hy.transferHypothesis₂ m m' k pm
  obtain ⟨BU, hBU⟩ := dvU.fin
  obtain ⟨B₀, hB₀⟩ := (hy.lo m K₀ π₀ ⊥ m0 fd₀ w0.1.1).2.2.1
  obtain ⟨N₀, fN₀, gN₀, hN₀⟩ := pots
  obtain ⟨l, hl, Cl, lr⟩ := exists_large_prime_split_completely K inferInstance (C₀ + Ct + Classical.choose (hy.cong1 m (m * k)) +
    Classical.choose (hy.cong1 m' (m ^ 2 * k)) + BU.sup id + B₀.sup id)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨nD, nq, b1, b2, b3, b4⟩ := hC₀ l hl (by omega)
  have l2 : ¬ l ∣ m ^ 2 * k := fun h => by have := Nat.le_of_dvd (by positivity) h; omega
  have nU : ∀ P ∈ U, (l : Zb) ∉ P := fun P hP => not_mem_of_big (dvU.max P hP) (hBU P hP) hl (by omega)
  haveI := fN₀
  haveI := fd_cyc (n := l) hl.pos
  obtain ⟨K₁, t01, fd1, kD1, lr1, kZ1⟩ := exists_tower_split_local hy.fl fdK (N := N₀ ⊔ cyc l) inferInstance
    (galOver_sup gN₀ (galOver_cyc l)) (D := D) (Z := U ∪ {P | P.IsMaximal ∧ ¬ Off B₀ P ∧ P ∉ D})
    (BZ := BU ∪ B₀) hl dg.1 lr
    (fun P hP => hP.elim (fun h => ⟨dvU.max P h, not_off_mono Finset.subset_union_left (hBU P h)⟩)
      fun h => ⟨h.1, not_off_mono Finset.subset_union_right h.2.1⟩)
    (fun P hP => hP.elim (fun h hD => Set.disjoint_left.1 dj hD h) fun h => h.2.2)
    (fun P hP => hP.elim (nU P) fun h => not_mem_of_big h.1 h.2.1 hl (by omega))
  haveI : NumberField K₁ := mt1.nf fd1
  have le01 := mh1.le_of_fieldTower₃ t01
  have keep01 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P hP => by rw [← (kD1 P hP).2]; exact inf_le_right
  obtain ⟨P₀, hP₀, -⟩ := dg.2.1
  obtain ⟨τa, va, bca⟩ := hy.baseChangeSupercuspidal₂ m K K₁ τ P₀ m0 fdK t01 fτ.rg.conjSelfDual₂.1 (lo_sc hy.lo fτ.rg (fτ.ty P₀ hP₀)) (keep01 P₀ hP₀)
  obtain ⟨τa', va', bca'⟩ := hy.baseChangeSupercuspidal₂ m' K K₁ τ' P₀ m0' fdK t01 fτ'.rg.conjSelfDual₂.1 (lo_sc hy.lo fτ'.rg (fτ'.ty P₀ hP₀))
    (keep01 P₀ hP₀)
  have fτl : IsTypedIwahoriForm τ (m * k) l D U := typedForm_l fτ ⟨m' * k, by ring⟩ nq
  have fτl' : IsTypedIwahoriForm τ' (m ^ 2 * k) l D U := typedForm_l fτ' ⟨m * k, by ring⟩ nq
  have fa : IsTypedIwahoriForm τa (m * k) l D U := isTypedIwahoriForm_baseChange hy.up fdK t01 fτ.rg.conjSelfDual₂.1 va bca dm keep01 fτl
  have fa' : IsTypedIwahoriForm τa' (m ^ 2 * k) l D U := isTypedIwahoriForm_baseChange hy.up fdK t01 fτ'.rg.conjSelfDual₂.1 va' bca' dm keep01 fτl'
  have dgl1 : IsDivisionPlaceSet l m K₁ D := isDivisionPlaceSet_of_notMem (degreeSet_up fdK fd1 le01 keep01 dg) nD
  have dvU1 : IsSplitPlaceSetAwayFromEll l K₁ U := ⟨dvU.max, fun P hP => mh1.spl_mono fdK.1 fd1.1 le01 (dvU.spl P hP), nU, dvU.fin,
    fun P hP g hg => dvU.inv P hP g (Gal_anti (mh1.maximalReal_mono le01) hg)⟩
  have cy : ∀ P ∈ U, loc K₁ P ≤ Gal (cyc l) := fun P hP => (kZ1 P (Or.inl hP)).trans (Gal_anti le_sup_right)
  obtain ⟨τ₁, rg1, ap1, cg1, tyT1, ty1, ps1, sp1⟩ :=
    cong_step hy ι fa ⟨by omega, lr1⟩ dgl1.1 dvU1 ⟨P₀, hP₀⟩ dj cy (by positivity)
  obtain ⟨τ₁', rg1', ap1', cg1', -, ty1', ps1', sp1'⟩ :=
    cong_step hy ι fa' ⟨by omega, lr1⟩ dgl1.1 dvU1 ⟨P₀, hP₀⟩ dj cy (by positivity)
  obtain ⟨N₁, fN₁, gN₁, k1⟩ := hy.kill m K₁ τ₁ U BU fd1 rg1.conjSelfDual₂.1 hBU
  obtain ⟨N₁', fN₁', gN₁', k1'⟩ := hy.kill m' K₁ τ₁' U BU fd1 rg1'.conjSelfDual₂.1 hBU
  haveI := fN₁
  haveI := fN₁'
  obtain ⟨E₁, t12, fd2, kD2, lr2, kZ2⟩ := exists_tower_split_local hy.fl fd1 (N := N₁ ⊔ N₁') inferInstance (galOver_sup gN₁ gN₁')
    (D := D) (Z := U) (BZ := BU) hl (degreeSet_up fdK fd1 le01 keep01 dg).1 lr1 (fun P hP => ⟨dvU.max P hP, hBU P hP⟩)
    (fun P hP hD => Set.disjoint_left.1 dj hD hP) nU
  haveI : NumberField E₁ := mt1.nf fd2
  have le12 := mh1.le_of_fieldTower₃ t12
  have keep12 : ∀ P ∈ D, loc K₁ P ≤ Gal E₁ := fun P hP => by rw [← (kD2 P hP).2]; exact inf_le_right
  obtain ⟨σ, v, bc⟩ := hy.baseChangeSupercuspidal₂ m K₁ E₁ τa P₀ m0 fd1 t12 va (lo_sc hy.lo fa.rg (fa.ty P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ', v', bc'⟩ := hy.baseChangeSupercuspidal₂ m' K₁ E₁ τa' P₀ m0' fd1 t12 va' (lo_sc hy.lo fa'.rg (fa'.ty P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ₁, v1, bc1⟩ := hy.baseChangeSupercuspidal₂ m K₁ E₁ τ₁ P₀ m0 fd1 t12 rg1.conjSelfDual₂.1 (lo_sc hy.lo rg1 (ty1 P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ₁', v1', bc1'⟩ := hy.baseChangeSupercuspidal₂ m' K₁ E₁ τ₁' P₀ m0' fd1 t12 rg1'.conjSelfDual₂.1 (lo_sc hy.lo rg1' (ty1' P₀ hP₀))
    (keep12 P₀ hP₀)
  have fσ : IsTypedIwahoriForm σ (m * k) l D U := isTypedIwahoriForm_baseChange hy.up fd1 t12 va v bc dm keep12 fa
  have fσ' : IsTypedIwahoriForm σ' (m ^ 2 * k) l D U := isTypedIwahoriForm_baseChange hy.up fd1 t12 va' v' bc' dm keep12 fa'
  have fσ₁ : IsTypedIwahoriForm σ₁ (m * k) l D ∅ := isTypedIwahoriForm_empty_of_spherical hy fd1 t12 rg1 ap1 ty1 sp1 ps1 v1 bc1 dm keep12
    fun P hP => (k1 E₁ σ₁ t12 v1 bc1 P hP ((kZ2 P hP).trans (Gal_anti le_sup_left))).1
  have fσ₁' : IsTypedIwahoriForm σ₁' (m ^ 2 * k) l D ∅ := isTypedIwahoriForm_empty_of_spherical hy fd1 t12 rg1' ap1' ty1' sp1' ps1' v1' bc1' dm keep12
    fun P hP => (k1' E₁ σ₁' t12 v1' bc1' P hP ((kZ2 P hP).trans (Gal_anti le_sup_right))).1
  have leKE := le01.trans le12
  have keep02 : ∀ P ∈ D, loc K P ≤ Gal E₁ := fun P hP => keep_tr le01 (keep01 P hP) (keep12 P hP)
  have twKE : FieldTower₃ K E₁ := t01.trans t12
  have dg2 : IsDivisionPlaceSet 1 m E₁ D := degreeSet_up fdK fd2 leKE keep02 dg
  have dgl2 : IsDivisionPlaceSet l m E₁ D := isDivisionPlaceSet_of_notMem dg2 nD
  have tw0E : FieldTower₃ K₀ E₁ := twK.trans twKE
  have keep0E : ∀ P ∈ D, loc K₀ P ≤ Gal E₁ ∧ HasLargePrimeOrderType π₀ 1 P := fun P hP =>
    ⟨keep_tr (mh1.le_of_fieldTower₃ twK) (keepK P hP).1 (keep02 P hP), (keepK P hP).2⟩
  have sph0 : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin m)), FieldTower₃ E₁ K' → π'.Unitary → IsWeakBaseChangeOf π₀ π' →
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P := by
    intro K' _ π' t u b P hP hD
    have t0 : FieldTower₃ K₀ K' := tw0E.trans t
    by_cases o : Off B₀ P
    · exact sph_up hy.up fd₀ t0 w0.1.1 u b (hB₀ P hP o)
    · exact hN₀ K' π' t0 u b P hP hD (((loc_mono (le12.trans (mh1.le_of_fieldTower₃ t))).trans
        (kZ1 P (Or.inr ⟨hP, o, hD⟩))).trans (Gal_anti le_sup_left))
  have same' : ∃ P ∈ D, HaveTypesOfSameOrder π₀ σ₁ P := by
    obtain ⟨P, hP, e, ϑ, ϑ', pe, J, t0, t1⟩ := same
    exact ⟨P, hP, e, ϑ, ϑ', pe, J, t0, isDepthZeroSupercuspidalType_baseChange hy.up fd1 t12 rg1.conjSelfDual₂.1 v1 bc1 (dm P hP) (keep12 P hP)
      (tyT1 P hP e ϑ' (isDepthZeroSupercuspidalType_baseChange hy.up fdK t01 fτ.rg.conjSelfDual₂.1 va bca (dm P hP) (keep01 P hP) t1))⟩
  have pt1 : PT σ₁ σ₁' := stage2 hy pm fd₀ w0 tw0E dg2 hk keep0E seed sph0 same' (isTypedIwahoriForm_one₂ fσ₁) (isTypedIwahoriForm_one₂ fσ₁')
  obtain ⟨ra, rb, ra', rb', ara, arb, ara', arb', sra, srb, sra', srb', i, i', I⟩ :=
    reps_step hy pm ι fd1 le12 fa.rg fa'.rg rg1 rg1' fa.ty fa'.ty ty1 ty1' cg1 cg1' dgl1
      (fun P hP h g hg => lr1 P hP h hg.1) dgl2 hk lr2 fσ fσ₁ fσ' fσ₁' bc bc1 bc' bc1' b1 b2 l2
  have nq2 : ∀ P ∈ D, ¬ GaloisComparison.qq E₁ P ^ (m * m' * k) ≡ 1 [MOD l] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ leKE (dm P hP) (keep02 P hP)]; exact nq P hP
  have dvU2 : IsSplitPlaceSetAwayFromEll l E₁ U := ⟨dvU.max, fun P hP => mh1.spl_mono fdK.1 fd2.1 leKE (dvU.spl P hP), nU, dvU.fin,
    fun P hP g hg => dvU.inv P hP g (Gal_anti (mh1.maximalReal_mono leKE) hg)⟩
  obtain ⟨L, _, π₁, π₁', A₁, tL, kL, u1, u1', bcL, bcL', pta, hs⟩ := hT l (m * k) E₁ ι σ σ₁ σ' σ₁' ra rb ra' rb' D U
    (Or.inr rfl) ⟨by omega, lr2⟩ dgl2 hk nq2 dvU2 dj fσ fσ₁ fσ' fσ₁' ara arb ara' arb' sra srb sra' srb' i i' I pt1
  have twKL : FieldTower₃ K L := twKE.trans tL
  have keepL : ∀ P ∈ D, loc K P ≤ Gal L := fun P hP => keep_tr leKE (keep02 P hP) (kL P hP)
  obtain ⟨Rτ, aRτ, -⟩ := exists_attached_semisimple_of_split hy ι fτ.rg fτl.ty (isDivisionPlaceSet_of_notMem dg nD) (fun P hP h g hg => lr P hP h hg.1)
  obtain ⟨Rτ', aRτ', -⟩ := exists_attached_semisimple_of_split hy ι fτ'.rg fτl'.ty (isDivisionPlaceSet_of_notMem dg nD) (fun P hP h g hg => lr P hP h hg.1)
  have bcτ : IsWeakBaseChangeOf τ π₁ := baseChange_trans_of_attached hy.att m0 fτ.rg.conjSelfDual₂.1 v aRτ leKE (mh1.le_of_fieldTower₃ tL)
    (baseChange_trans_of_attached hy.att m0 fτ.rg.conjSelfDual₂.1 va aRτ le01 le12 bca bc) bcL
  have bcτ' : IsWeakBaseChangeOf τ' π₁' := baseChange_trans_of_attached hy.att m0' fτ'.rg.conjSelfDual₂.1 v' aRτ' leKE (mh1.le_of_fieldTower₃ tL)
    (baseChange_trans_of_attached hy.att m0' fτ'.rg.conjSelfDual₂.1 va' aRτ' le01 le12 bca' bc') bcL'
  obtain ⟨Pa, hPa, Pb, hPb, far, -, -⟩ := dg.2.1
  have hP2 : ∀ P ∈ D, Spl K P ∧ loc K P ≤ Gal L ∧ HasLargePrimeOrderType τ 1 P ∧ HasLargePrimeOrderType τ' 1 P :=
    fun P hP => ⟨dg.1.spl P hP, keepL P hP, fτ.ty P hP, fτ'.ty P hP⟩
  obtain ⟨A, ptA, bcA⟩ := (hy.auxLiftingHypothesis m m' (m * k) (m ^ 2 * k) K L τ τ' π₁ π₁' ![Pa, Pb] pm.pm pm.pm' pm.lt.ne twKL
    fτ.rg fτ'.rg fτ.ap fτ'.ap (by positivity) (le_of_eq (by ring)) u1 u1' bcτ bcτ' (by simpa using far)
    (fun i => by fin_cases i; exacts [hP2 Pa hPa, hP2 Pb hPb])).1 A₁ pta
    (fun P ⟨hP, _⟩ _ ns => (hs P hP (fun h => ns (dg.1.spl P h))).1 (fun h => ns (dvU.spl P h)))
  refine ⟨A, L, inferInstance, π₁, π₁', A₁, ptA, fun P hP hD hU => ?_, twKL, keepL, u1, u1', pta.1.1, bcτ, bcτ',
    bcA, fun P hP hD => (hs P hP hD).2⟩
  exact (hy.lg m m' K τ τ' A P fdK fτ.rg.conjSelfDual₂.1 fτ'.rg.conjSelfDual₂.1 ptA.1.1 ptA.2.1).2.2.1 L A₁ twKL pta.1.1 bcA
    (fτ.sph P hP hD hU) (fτ'.sph P hP hD hU) ((hs P hP hD).1 hU)

end mm1

theorem M.main (hTrn : M.Trn) (hHs : M.HarrisStepTensorProduct) (hHtw : M.Htw) (hPde : M.Pde) (hCore : M.Core) (hP92 : H.ResidualImageDichotomy)
    (hIrrT : H.IrreducibleOverCyclotomic) (hImUp : H.ImUp) (hFl : K.Fl) (hAt : K.At) (hBaseChangeSupercuspidalSplit : K.BaseChangeSupercuspidalSplit) (hUp : K.Up) (hLo : K.Lo)
    (hGt : K.InertialTypeCompatibility) (hKill : K.Kill) (hLg : K.WeakTensorLocalConsequences) (hC1 : IwahoriTamePrincipalCongruence) (hW2 : W2) (hGAL : GaloisRepresentationAtSplitPlace) : M.Main :=
  mm1.main ⟨hTrn, hHs, hHtw, hPde, hCore, hP92, hIrrT, hImUp, hFl, hAt, hBaseChangeSupercuspidalSplit, hUp, hLo, hGt, hKill, hLg, hC1, hW2,
    hGAL⟩

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b6
open mm1 (lo_sc iso_red iso_trans iso_mono irr_iso irr_mono imageBigOrPrimeToEll_of_iso₂ keep_tr)

structure TransferHypotheses₃ : Prop where
  transferAssumption : PolarisedDeformation.B.Trn
  hs : PolarisedDeformation.B.HarrisStepSingleFactor
  core : PolarisedDeformation.B.Core
  de : PolarisedDeformation.B.TowerDescent₃
  dn : PolarisedDeformation.B.Dn
  tw : PolarisedDeformation.B.Tw
  htw : M.Htw
  p92 : H.ResidualImageDichotomy
  irrT : H.IrreducibleOverCyclotomic
  imUp : H.ImUp
  fl : PolarisedDeformation.K.Fl
  att : PolarisedDeformation.K.At
  baseChangeSupercuspidalSplit₂ : PolarisedDeformation.K.BaseChangeSupercuspidalSplit
  up : PolarisedDeformation.K.Up
  lo : PolarisedDeformation.K.Lo
  gt : PolarisedDeformation.K.InertialTypeCompatibility
  kill : PolarisedDeformation.K.Kill
  cong1 : IwahoriTamePrincipalCongruence
  w2 : W2
  gal : GaloisRepresentationAtSplitPlace

variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n u m : ℕ} {D U : Set (Ideal Zb)} {P : Ideal Zb}

theorem rep_of (hy : TransferHypotheses₃) (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)} (rg : Rg π) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P)
    (dg : IsDivisionPlaceSet l m K D) (sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) := by
  obtain ⟨P, hP, -, -, -, -, -⟩ := dg.2.1
  obtain ⟨R, a, b, -⟩ := hy.gal l n K ι π P rg (Or.inr sp) (dg.1.spl P hP) (lo_sc hy.lo rg (ty P hP)) (dg.1.ne P hP)
  exact ⟨R, a, b⟩

theorem exists_galois_type_auxiliary_prime (hy : TransferHypotheses₃) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {R : Rep n (Ol l)} (fm : IsTypedIwahoriForm π u l D U) (dg : IsDivisionPlaceSet l m K D)
    (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (hP : P ∈ D) : ∃ e, TyG ι K P R e := by
  obtain ⟨e, ϑ, pe, J, el, t⟩ := fm.ty P hP
  have mx := dg.1.max P hP
  obtain ⟨P', hP', -, f⟩ := mh1.two_far dg.2.1 mx
  have g := (hy.gt l n K ι π R P P' fm.rg att (dg.1.spl P' hP') (lo_sc hy.lo fm.rg (fm.ty P' hP')) (dg.1.ne P' hP') f ss
    mx (dg.1.ne P hP)).1 _ t.2.2.2
  exact ⟨e, pe, J, el, mx, dg.1.ne P hP, ϑ, t.1, t.2.1, t.2.2.1, g.1⟩

theorem tyG_of_loc_le {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {e : ℕ} (le : K ≤ F)
    (s : loc K P ≤ Gal F) (h : TyG ι K P R e) : TyG ι F P R e := by
  obtain ⟨a, b, c, d, f, ϑ, t, g, o, i⟩ := h
  have e1 := mh1.inertia_inf_gal_eq_of_decomposition_le le s
  have e2 := mh1.residueCard_eq_of_split₂ le d s
  refine ⟨a, b, c, d, f, ϑ, ?_, by rwa [e2], by rwa [e2], ?_⟩
  · unfold Tm at t ⊢; rwa [e1]
  · rw [e2]; unfold InT at i ⊢; rwa [e1]

theorem box_eq {E F : Fld} {h : ℕ} {R : Rep n (Ol l)} (fd : FiniteDimensional ℚ F) (e : loc E P = loc F P)
    (b : IsCrystallineWeightsInInterval h E P R) : IsCrystallineWeightsInInterval h F P R := by
  have eH : ∀ j : Qb →+* Ql l, PadicHodge.localGaloisComap j F P = PadicHodge.localGaloisComap j E P := fun j => by simp only [PadicHodge.localGaloisComap, e]
  obtain ⟨⟨⟨-, hm, hl, ir⟩, c⟩, M, a, ⟨⟨-, -, -, -⟩, d⟩, f⟩ := b
  refine ⟨⟨⟨fd, hm, hl, e ▸ ir⟩, fun j hj => by rw [eH]; exact c j hj⟩, M, a,
    ⟨⟨fd, hm, hl, e ▸ ir⟩, fun j hj => by rw [eH]; exact d j hj⟩, f⟩

theorem cyclotomicImageCondition_of_boxT (hy : TransferHypotheses₃) {E : Fld} {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} {h c e : ℕ} (pm : m.Prime) (m2 : m ≠ 2)
    (fd : FiniteDimensional ℚ E) (ir : IsRep (Gal E) r) (ty : TyG ι E P r e)
    (lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E)
    (box : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → IsCrystallineWeightsInInterval h E P' r)
    (b1 : m.factorial * (h + 1) + 1 < l) (lc : ¬ l ∣ c) : CyclotomicImageCondition c E r := by
  have un : UnramIn l E := fun P hP h => (Ine_le_Dec P).trans (lr P hP h)
  have ia := (hy.p92 l m h E ι r P e pm m2 fd ir ty).1 b1 un box
  have A := hy.irrT l m E ι r P e pm m2 fd ir ty ia
  exact ⟨A.1, A.2.1, fun h => absurd h lc⟩

theorem images_of_splits_completely (hy : TransferHypotheses₃) {F : Fld} [NumberField F] {k c : ℕ} {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin m)} {r : Rep m (Ol l)}
    (pk : Pk m k) (dg : IsDivisionPlaceSet l m K D) (hk : ∀ P ∈ D, (k : Zb) ∉ P) (ov : IsSplitChainField K F D) (fm : IsTypedIwahoriForm π (m * k) l D ∅)
    (a : IsAttachedIntegerExponent π ι (hf m) r) (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F)
    (b1 : m.factorial * (m * (m ^ 1 * k) + 1) + 1 < l) (lc : ¬ l ∣ c) : CyclotomicImageCondition c K r ∧ CyclotomicImageCondition c F r := by
  have ok : Odd k := pk.pk.odd_of_ne_two pk.k2
  have fm' : IsTypedIwahoriForm π (m ^ 1 * k) l D ∅ := by rw [pow_one]; exact fm
  have ha := hy.htw l m m k 1 K ι π r D pk.pm pk.pm pk.m2 le_rfl (Or.inr pk.pk) ok pk.km pk.km (by norm_num)
    (by norm_num) (fun _ => rfl) dg hk fm' a s
  have lrK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := fun P hP h =>
    (lr P hP h).trans (Gal_anti ov.2.1)
  obtain ⟨P, hP, -⟩ := dg.2.1
  obtain ⟨e, te⟩ := exists_galois_type_auxiliary_prime hy fm dg a s hP
  refine ⟨cyclotomicImageCondition_of_boxT hy pk.pm pk.m2 inferInstance a.1 te lrK (fun P' h1 h2 => (ha P' h1 h2).1) b1 lc,
    cyclotomicImageCondition_of_boxT hy pk.pm pk.m2 inferInstance (hu.isRep_mono (Gal_anti ov.2.1) a.1)
      (tyG_of_loc_le ov.2.1 (ov.2.2 P hP) te) lr (fun P' h1 h2 => ?_) b1 lc⟩
  refine box_eq inferInstance ?_ (ha P' h1 h2).1
  show Dec P' ⊓ Gal K = Dec P' ⊓ Gal F
  rw [inf_eq_left.2 (lrK P' h1 h2), inf_eq_left.2 (lr P' h1 h2)]

lemma cyclotomicImageCondition_of_iso {E : Fld} {c : ℕ} {r s : Rep m (Ol l)} (a : Iso (Gal E) (red r) (red s)) (lc : ¬ l ∣ c) (h : CyclotomicImageCondition c E r) :
    CyclotomicImageCondition c E s := by
  refine ⟨imageBigOrPrimeToEll_of_iso₂ a h.1, irr_iso (iso_mono inf_le_left a) h.2.1, fun hc => absurd hc lc⟩

end b6
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b6
open mm1 (lo_sc iso_red iso_trans iso_mono irr_iso irr_mono imageBigOrPrimeToEll_of_iso₂ keep_tr inDefiniteUnitaryRangeOdd_of_ap ty1_up)

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem cong_iso (hy : TransferHypotheses₃) {E₀ E : Fld} [NumberField E₀] [NumberField E] {ι : Ql l ≃+* ℂ}
    {π π₁ : Cusp E₀ (Fin n)} {σ σ₁ : Cusp E (Fin n)} {Ra Rb r r₁ : Rep n (Ol l)}
    (n0 : 0 < n) (fd : Fd E₀) (le : E₀ ≤ E) (u : π.Unitary) (u₁ : π₁.Unitary) (v : σ.Unitary) (v₁ : σ₁.Unitary)
    (aRa : IsAttachedIntegerExponent π ι (hf n) Ra) (aRb : IsAttachedIntegerExponent π₁ ι (hf n) Rb) (cg : HasCongruentHeckePolynomials ι π π₁) (b : IsWeakBaseChangeOf π σ) (b₁ : IsWeakBaseChangeOf π₁ σ₁)
    (ar : IsAttachedIntegerExponent σ ι (hf n) r) (ar₁ : IsAttachedIntegerExponent σ₁ ι (hf n) r₁) (ir : Irr (Gal E) (red r)) :
    Iso (Gal E) (red r) (red r₁) := by
  have sRa : IsAttachedIntegerExponent σ ι (hf n) Ra := ((hy.att l n E₀ ι π _ Ra n0 u aRa).1 E σ le).1 b
  have sRb : IsAttachedIntegerExponent σ₁ ι (hf n) Rb := ((hy.att l n E₀ ι π₁ _ Rb n0 u₁ aRb).1 E σ₁ le).1 b₁
  obtain ⟨X, hX⟩ := ((hy.att l n E ι σ _ r n0 v ar).2.2.2.1 Ra sRa).2.2 ir
  have i1 : Iso (Gal E) (red r) (red Ra) := iso_red hX
  have i2 : Iso (Gal E₀) (red Ra) (red Rb) :=
    ((hy.att l n E₀ ι π _ Ra n0 u aRa).2.2.2.2.2.2.1 π₁ Rb fd rfl aRb cg).2
      (irr_mono (Gal_anti le) (irr_iso i1 ir))
  have i2' := iso_mono (Gal_anti le) i2
  obtain ⟨Y, hY⟩ := ((hy.att l n E ι σ₁ _ Rb n0 v₁ sRb).2.2.2.1 r₁ ar₁).2.2 (irr_iso i2' (irr_iso i1 ir))
  exact iso_trans (iso_trans i1 i2') (iso_red hY)

theorem iso_red_of_baseChange_irr (hy : TransferHypotheses₃) {E₀ E : Fld} [NumberField E₀] [NumberField E] {ι : Ql l ≃+* ℂ} {π : Cusp E₀ (Fin n)}
    {σ : Cusp E (Fin n)} {R r : Rep n (Ol l)} (n0 : 0 < n) (le : E₀ ≤ E) (u : π.Unitary) (v : σ.Unitary)
    (aR : IsAttachedIntegerExponent π ι (hf n) R) (b : IsWeakBaseChangeOf π σ) (ar : IsAttachedIntegerExponent σ ι (hf n) r) (ir : Irr (Gal E) (red R)) :
    Iso (Gal E) (red R) (red r) := by
  have sR : IsAttachedIntegerExponent σ ι (hf n) R := ((hy.att l n E₀ ι π _ R n0 u aR).1 E σ le).1 b
  obtain ⟨X, hX⟩ := ((hy.att l n E ι σ _ R n0 v sR).2.2.2.1 r ar).2.2 ir
  exact iso_red hX

theorem cong_step (hy : TransferHypotheses₃) {K : Fld} [NumberField K] {n u l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    {π : Cusp K (Fin n)} {D U : Set (Ideal Zb)} (fm : IsTypedIwahoriForm π u l D U)
    (lrg : Lrg (Classical.choose (hy.cong1 n u)) l K) (dv : IsSplitPlaceSetAwayFromEll l K D) (dvU : IsSplitPlaceSetAwayFromEll l K U) (ne : D.Nonempty)
    (dj : Disjoint D U) (cy : ∀ P ∈ U, loc K P ≤ Gal (cyc l)) (u0 : 0 < u) :
    ∃ π₁ : Cusp K (Fin n), Rg π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ HasCongruentHeckePolynomials ι π π₁ ∧ (∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π₁ P e ϑ) ∧
      (∀ P ∈ D, HasLargePrimeOrderType π₁ l P) ∧ (∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π₁ P X) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π₁ P := by
  have n0 : 0 < n := by have := fm.rg.one; omega
  obtain ⟨π₁, c, ap, cg, ut, ps, sp⟩ := Classical.choose_spec (hy.cong1 n u) l K ι π D U fm.rg fm.ap lrg dv dvU ne dj
    (fun P hP => lo_sc hy.lo fm.rg (fm.ty P hP)) (fun P hP => ⟨fm.iwa P hP, cy P hP⟩) fm.sph
  have ty : ∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π₁ P e ϑ := fun P hP =>
    ((hy.lo n K π₁ P n0 fm.rg.fd c.1).2.2.2.2.2.2.2.2.2.1 π fm.rg.conjSelfDual₂.1 (ut P hP)).2.2
  have gd : Gd π₁ := fun P hP => by
    by_cases hD : P ∈ D
    · exact Or.inl (dv.spl P hD)
    by_cases hU : P ∈ U
    · exact Or.inl (dvU.spl P hU)
    · exact Or.inr (sp P hP hD hU)
  refine ⟨π₁, inDefiniteUnitaryRangeOdd_of_ap hy.lo fm.rg.fd c ap u0 fm.rg.odd fm.rg.one gd, ap, cg, ty, fun P hP => ?_, ps, sp⟩
  obtain ⟨e, ϑ, pe, J, el, t⟩ := fm.ty P hP
  exact ⟨e, ϑ, pe, J, el, ty P hP e ϑ t⟩

theorem isTypedIwahoriForm_empty_of_principalSeries_spherical (hy : TransferHypotheses₃) {K E : Fld} [NumberField K] [NumberField E] {n u l : ℕ} {π : Cusp K (Fin n)}
    {σ : Cusp E (Fin n)} {D U : Set (Ideal Zb)} (fd : Fd K) (t : FieldTower₃ K E) (rg : Rg π) (ap : HasArithmeticProgressionWeights π u)
    (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P) (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π P)
    (ps : ∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π P X) (v : σ.Unitary) (bc : IsWeakBaseChangeOf π σ) (dm : ∀ P ∈ D, P.IsMaximal)
    (keep : ∀ P ∈ D, loc K P ≤ Gal E) (kill : ∀ P ∈ U, (∃ X, IsUnlinkedPrincipalSeries π P X) → Sph σ P) : IsTypedIwahoriForm σ u l D ∅ := by
  have c := hy.up n K E π σ fd t rg.conjSelfDual₂.1 v bc
  refine ⟨c.2.2.2.2.1 rg, (c.2.2.2.2.2.1 u).1 ap,
    fun P hP => ty1_up hy.up fd t rg.conjSelfDual₂.1 v bc (dm P hP) (keep P hP) (ty P hP), fun P hP hD _ => ?_,
    fun P hP => absurd hP (by simp)⟩
  by_cases hU : P ∈ U
  · exact kill P hU (ps P hU)
  · exact mm1.sph_up hy.up fd t rg.conjSelfDual₂.1 v bc (sph P hP hD hU)

lemma isSplitPlaceSetAwayFromEll_empty₂ {K : Fld} {l : ℕ} : IsSplitPlaceSetAwayFromEll l K ∅ :=
  ⟨fun P h => absurd h (by simp), fun P h => absurd h (by simp), fun P h => absurd h (by simp),
    ⟨∅, fun P h => absurd h (by simp)⟩, fun P h => absurd h (by simp)⟩

lemma ov_sup_of_le {K K' F : Fld} {D : Set (Ideal Zb)} (le : K ≤ K') (ov : IsSplitChainField K F D) (fd : Fd (K' ⊔ F)) :
    IsSplitChainField K' (K' ⊔ F) D :=
  ⟨fd, le_sup_left, fun P hP x hx => mem_Gal_sup.2 ⟨hx.2, ov.2.2 P hP ⟨hx.1, Gal_anti le hx.2⟩⟩⟩

lemma keep_sup {K K' F : Fld} {P : Ideal Zb} (le : K ≤ F) (a : loc K P ≤ Gal K') : loc F P ≤ Gal (K' ⊔ F) :=
  fun x hx => mem_Gal_sup.2 ⟨a ⟨hx.1, Gal_anti le hx.2⟩, hx.2⟩

theorem descent_of_baseChange (hy : TransferHypotheses₃) {E E' F L : Fld} [NumberField E] [NumberField E'] [NumberField F] [NumberField L]
    {n u : ℕ} {π : Cusp E (Fin n)} {π' : Cusp E' (Fin n)} {A' : Cusp L (Fin n)} {D U : Set (Ideal Zb)}
    (dv : IsSplitPlaceSetAwayFromEll 1 E D) (two : Two D ∅) (ov : IsSplitChainField E F D) (fm : IsTypedIwahoriForm π u 1 D U) (u0 : 0 < u)
    (tw : FieldTower₃ F L) (kp' : ∀ P ∈ D, loc F P ≤ Gal L) (ba : BXa π A')
    (sc : ∀ P ∈ D, IsSupercuspidalAt₂ A' P ∧ ∃ Y, IsPotentiallyPrincipalSeries A' P Y) (sph : ∀ P, Sph π P → ¬ Spl F P → Sph A' P) :
    ∃ A : Cusp F (Fin n), BXa π A ∧ IsWeakBaseChangeOf A A' ∧ (∀ P, Sph π P → Sph A' P → Sph A P) ∧
      ∀ P ∈ D, IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y := by
  obtain ⟨A, a1, a2, a3, a4⟩ := hy.de n u E F L π A' D ∅ dv two isSplitPlaceSetAwayFromEll_empty₂ (by rwa [Set.union_empty])
    fm.rg fm.ap (by rw [Set.union_empty]; exact fm.ty) u0 tw kp' ba
    (fun P hP => ⟨1, one_mem _, by simpa using sc P hP⟩) (fun P hP => absurd hP (by simp)) sph
  exact ⟨A, a1, a2, a3, fun P hP => a4 P (Or.inl hP)⟩

end b6
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b6
open mm1 (lo_sc iso_mono irr_mono keep_tr big_l exists_large_prime_split_completely isDivisionPlaceSet_of_notMem degreeSet_up typedForm_l isTypedIwahoriForm_one₂ isTypedIwahoriForm_baseChange ty1_up isDepthZeroSupercuspidalType_baseChange sph_up
  enlarge2 galOver_sup le_placeNorm_of_mem)

lemma galOver_of {E X : Fld} (le : E ≤ X) (g : GalOver ⊥ X) : GalOver E X :=
  ⟨le, fun a _ h hh => g.2 a (Gal_bot a) h hh⟩

theorem stage2 (hy : TransferHypotheses₃) {m k : ℕ} (pk : Pk m k) {K₀ E₁ F₁ : Fld} [NumberField K₀] [NumberField E₁] [NumberField F₁]
    {π₀ : Cusp K₀ (Fin m)} {σ₁ : Cusp E₁ (Fin m)} {D : Set (Ideal Zb)}
    (fd₀ : Fd K₀) (w0 : W0 π₀) (tw : FieldTower₃ K₀ E₁) (dg : IsDivisionPlaceSet 1 m E₁ D) (hk : ∀ P ∈ D, (k : Zb) ∉ P) (ov : IsSplitChainField E₁ F₁ D)
    (keep : ∀ P ∈ D, loc K₀ P ≤ Gal E₁ ∧ HasLargePrimeOrderType π₀ 1 P) (seed : BSeed π₀ D)
    (sph0 : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin m)), FieldTower₃ E₁ K' → π'.Unitary → IsWeakBaseChangeOf π₀ π' →
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P)
    (same : ∃ P ∈ D, HaveTypesOfSameOrder π₀ σ₁ P) (fa : IsTypedIwahoriForm σ₁ (m * k) 1 D ∅) : HasTypedTransfer F₁ σ₁ D := by
  have fdE : Fd E₁ := fa.rg.fd
  have m0 : 0 < m := pk.pm.pos
  have k0' : 0 < k := pk.pk.pos
  have m2 := pk.pm.two_le
  have leEF := ov.2.1
  have N0 : 0 < m * 1 * k := by positivity
  obtain ⟨C, hC⟩ := big_l (K := E₁) m 1 k N0 dg.1
  obtain ⟨l, hl, Cl, lr⟩ := exists_large_prime_split_completely F₁ inferInstance C
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨nD, nq, b1, b2, b3, b4⟩ := hC l hl Cl
  have nq' : ∀ P ∈ D, ¬ GaloisComparison.qq E₁ P ^ (m * k) ≡ 1 [MOD l] := fun P hP => by
    have := nq P hP; rwa [mul_one] at this
  have lc : ¬ l ∣ 2 * (m * k) := fun h => by
    have := Nat.le_of_dvd (by positivity) h
    have : m * k ≤ m ^ 2 * k := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have dgl : IsDivisionPlaceSet l m E₁ D := isDivisionPlaceSet_of_notMem dg nD
  have fal : IsTypedIwahoriForm σ₁ (m * k) l D ∅ := typedForm_l fa (Dvd.intro _ rfl) nq'
  have lrE : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₁ := fun P hP h =>
    (lr P hP h).trans (Gal_anti leEF)
  have spE : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl E₁ P := fun P hP h g hg => lrE P hP h hg.1
  obtain ⟨r₁, ar₁, sr₁⟩ := rep_of hy ι fal.rg fal.ty dgl spE
  obtain ⟨I1E, I1F⟩ := images_of_splits_completely hy pk dgl hk ov fal ar₁ sr₁ lr b1 lc
  obtain ⟨P₀, hP₀, -⟩ := dg.2.1
  obtain ⟨π₃, c3, ap3, cg3, ut3, out3⟩ := hy.w2 l m (m * k) 1 E₁ ι σ₁ D fa.rg fa.ap one_pos dgl.1 ⟨P₀, hP₀⟩
    (fun P hP => lo_sc hy.lo fa.rg (fa.ty P hP))
    (fun P hP h => ⟨spE P hP h, (by nlinarith : m ≤ l).trans (le_placeNorm_of_mem E₁ hP h)⟩)
    (fun P hP hD => fa.sph P hP hD (by simp))
  have u3 : π₃.Unitary := c3.1
  have lo3 := fun P => hy.lo m E₁ π₃ P m0 fdE u3
  have gd3 : Gd π₃ := fun P hP => by
    by_cases hD : P ∈ D
    · exact Or.inl (dg.1.spl P hD)
    by_cases h : (l : Zb) ∈ P
    · exact Or.inl (spE P hP h)
    · exact Or.inr ((out3 P hP hD).1 h)
  have rg3 : Rg π₃ := ⟨fa.rg.odd, fa.rg.one, fdE, c3, (lo3 P₀).2.1 1 one_pos fa.rg.odd ap3, gd3⟩
  have tyT : ∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType σ₁ P e ϑ → IsDepthZeroSupercuspidalType π₃ P e ϑ := fun P hP =>
    ((lo3 P).2.2.2.2.2.2.2.2.2.1 σ₁ fa.rg.conjSelfDual₂.1 (ut3 P hP)).2.2
  have ty3 : ∀ P ∈ D, HasLargePrimeOrderType π₃ l P := fun P hP => by
    obtain ⟨e, ϑ, pe, J, el, t⟩ := fal.ty P hP
    exact ⟨e, ϑ, pe, J, el, tyT P hP e ϑ t⟩
  obtain ⟨N₃, fN₃, gN₃, k3⟩ := hy.kill m E₁ π₃ {P | P.IsMaximal ∧ (l : Zb) ∈ P} {l} fdE u3
    (fun P hP h => h l (Finset.mem_singleton_self l) hl hP.2)
  obtain ⟨X₁, f1, g1, l1, -, -, h1⟩ := hy.imUp l m E₁ r₁ fdE ar₁.1
  obtain ⟨X₂, f2, g2, l2, -, -, h2⟩ := hy.imUp l m F₁ r₁ ov.1 (hu.isRep_mono (Gal_anti leEF) ar₁.1)
  haveI := f1
  haveI := f2
  have gX : GalOver ⊥ (X₁ ⊔ X₂) := galOver_sup g1 g2
  have leX : E₁ ≤ X₁ ⊔ X₂ := l1.trans le_sup_left
  obtain ⟨Bs, hBs⟩ := dg.1.fin
  obtain ⟨E₂, t12, fd2, -, dj, kD, kl⟩ := enlarge2 hy.fl fdE (X := X₁ ⊔ X₂) inferInstance
    (mm1.galOver_kp_of_galOver_bot₂ leX gX) fN₃ gN₃
    (S := D) (Z := {P | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := insert l Bs)
    (fun P hP => ⟨dg.1.max P hP, fun h => hBs P hP fun p hp => h p (Finset.mem_insert_of_mem hp)⟩)
    (fun P hP => ⟨hP.1, fun h => h l (Finset.mem_insert_self l Bs) hl hP.2⟩) dg.1.inv
  haveI : NumberField E₂ := mt1.nf fd2
  have le12 := mh1.le_of_fieldTower₃ t12
  obtain ⟨twF, fdF2, djF⟩ := hy.tw E₁ E₂ F₁ fdE ov.1 leEF t12
  haveI : NumberField (E₂ ⊔ F₁ : Fld) := mt1.nf fdF2
  have dj2 : LinearlyDisjointFromGalois F₁ (E₂ ⊔ F₁) (X₁ ⊔ X₂) := djF _ (l2.trans le_sup_right) inferInstance (galOver_of leX gX) dj
  have J1 := h1 (X₁ ⊔ X₂) E₂ le_sup_left le12 dj
  have J2 := h2 (X₁ ⊔ X₂) (E₂ ⊔ F₁) le_sup_right le_sup_right dj2
  have I2E : CyclotomicImageCondition (2 * (m * k)) E₂ r₁ := ⟨J1.2.1 I1E.1, J1.2.2 I1E.2.1, fun h => absurd h lc⟩
  have I2F : CyclotomicImageCondition (2 * (m * k)) (E₂ ⊔ F₁ : Fld) r₁ := ⟨J2.2.1 I1F.1, J2.2.2 I1F.2.1, fun h => absurd h lc⟩
  have keep12 : ∀ P ∈ D, loc E₁ P ≤ Gal E₂ := fun P hP => by rw [← (kD P hP).2]; exact inf_le_right
  have tw02 : FieldTower₃ K₀ E₂ := tw.trans t12
  have k0 : ∀ P ∈ D, loc K₀ P ≤ Gal E₂ := fun P hP => keep_tr (mh1.le_of_fieldTower₃ tw) (keep P hP).1 (keep12 P hP)
  have dm := dg.1.max
  obtain ⟨ρ₁, v1, bc1⟩ := hy.baseChangeSupercuspidalSplit₂ m E₁ E₂ σ₁ P₀ m0 fdE t12 fa.rg.conjSelfDual₂.1 (lo_sc hy.lo fa.rg (fa.ty P₀ hP₀))
    (keep12 P₀ hP₀)
  obtain ⟨ρ₃, v3, bc3⟩ := hy.baseChangeSupercuspidalSplit₂ m E₁ E₂ π₃ P₀ m0 fdE t12 u3 (lo_sc hy.lo rg3 (ty3 P₀ hP₀)) (keep12 P₀ hP₀)
  have sc0 : IsSupercuspidalAt₂ π₀ P₀ := by
    obtain ⟨e0, ϑ0, -, -, -, t0⟩ := (keep P₀ hP₀).2
    exact (hy.lo m K₀ π₀ P₀ m0 fd₀ w0.1.1).2.2.2.2.2.2.2.2.1 e0 ϑ0 t0
  obtain ⟨ρ₀, v0, bc0⟩ := hy.baseChangeSupercuspidalSplit₂ m K₀ E₂ π₀ P₀ m0 fd₀ tw02 w0.1.1 sc0 (k0 P₀ hP₀)
  have fa2 : IsTypedIwahoriForm ρ₁ (m * k) l D ∅ := isTypedIwahoriForm_baseChange hy.up fdE t12 fa.rg.conjSelfDual₂.1 v1 bc1 dm keep12 fal
  have up3 := hy.up m E₁ E₂ π₃ ρ₃ fdE t12 u3 v3 bc3
  have f3 : IsTypedIwahoriForm ρ₃ 1 l D ∅ := ⟨up3.2.2.2.2.1 rg3, (up3.2.2.2.2.2.1 1).1 ap3,
    fun P hP => ty1_up hy.up fdE t12 u3 v3 bc3 (dm P hP) (keep12 P hP) (ty3 P hP),
    fun P hP hD _ => by
      by_cases h : (l : Zb) ∈ P
      · exact (k3 E₂ ρ₃ t12 v3 bc3 P ⟨hP, h⟩ (kl P ⟨hP, h⟩ hD)).1 ((out3 P hP hD).2 h)
      · exact sph_up hy.up fdE t12 u3 v3 bc3 ((out3 P hP hD).1 h),
    fun P hP => absurd hP (by simp)⟩
  have up0 := hy.up m K₀ E₂ π₀ ρ₀ fd₀ tw02 w0.1.1 v0 bc0
  have ap0 : HasArithmeticProgressionWeights π₀ 1 := ((hy.lo m K₀ π₀ P₀ m0 fd₀ w0.1.1).1.1 w0).2
  have sph0' : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph ρ₀ P := sph0 E₂ ρ₀ t12 v0 bc0
  have f0 : IsTypedIwahoriForm ρ₀ 1 1 D ∅ := ⟨⟨fa.rg.odd, fa.rg.one, fd2, up0.2.1 w0.1,
      (hy.lo m E₂ ρ₀ P₀ m0 fd2 v0).2.1 1 one_pos fa.rg.odd ((up0.2.2.2.2.2.1 1).1 ap0),
      fun P hP => if h : P ∈ D then Or.inl (mh1.spl_mono fdE.1 fd2.1 le12 (dg.1.spl P h))
        else Or.inr (sph0' P hP h)⟩,
    (up0.2.2.2.2.2.1 1).1 ap0, fun P hP => ty1_up hy.up fd₀ tw02 w0.1.1 v0 bc0 (dm P hP) (k0 P hP) (keep P hP).2,
    fun P hP hD _ => sph0' P hP hD, fun P hP => absurd hP (by simp)⟩
  have dg2 : IsDivisionPlaceSet 1 m E₂ D := degreeSet_up fdE fd2 le12 keep12 dg
  have dgl2 : IsDivisionPlaceSet l m E₂ D := isDivisionPlaceSet_of_notMem dg2 nD
  have ov2 : IsSplitChainField E₂ (E₂ ⊔ F₁) D := ov_sup_of_le le12 ov fdF2
  have ov0 : IsSplitChainField K₀ (E₂ ⊔ F₁) D := ⟨fdF2, (mh1.le_of_fieldTower₃ tw02).trans le_sup_left,
    fun P hP => keep_tr (mh1.le_of_fieldTower₃ tw02) (k0 P hP) (ov2.2.2 P hP)⟩
  have pt0 : HasTypedTransfer (E₂ ⊔ F₁) ρ₀ D := seed E₂ (E₂ ⊔ F₁) ρ₀ tw02 le_sup_left ov0 v0 bc0
  obtain ⟨Pq, hPq, e', ϑa, ϑb, pe', J', t0, t1⟩ := same
  have sm : HaveTypesOfSameOrder ρ₃ ρ₀ Pq := ⟨e', ϑb, ϑa, pe', J',
    isDepthZeroSupercuspidalType_baseChange hy.up fdE t12 u3 v3 bc3 (dm Pq hPq) (keep12 Pq hPq) (tyT Pq hPq e' ϑb t1),
    isDepthZeroSupercuspidalType_baseChange hy.up fd₀ tw02 w0.1.1 v0 bc0 (dm Pq hPq) (k0 Pq hPq) t0⟩
  have pt3 : HasTypedTransfer (E₂ ⊔ F₁) ρ₃ D := hy.core m k E₂ (E₂ ⊔ F₁) ρ₃ ρ₀ D pk dg2 hk ov2 (isTypedIwahoriForm_one₂ f3)
    ⟨f0.rg, f0.ap, f0.ty, f0.sph, f0.iwa⟩ ⟨Pq, hPq, sm⟩ pt0
  have spE2 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl E₂ P := fun P hP h =>
    mh1.spl_mono fdE.1 fd2.1 le12 (spE P hP h)
  obtain ⟨ra, ara, sra⟩ := rep_of hy ι fa2.rg fa2.ty dgl2 spE2
  obtain ⟨rb, arb, srb⟩ := rep_of hy ι f3.rg f3.ty dgl2 spE2
  obtain ⟨R₃, aR₃, -, -⟩ := hy.gal l m E₁ ι π₃ P₀ rg3 (Or.inr spE) (dg.1.spl P₀ hP₀) (lo_sc hy.lo rg3 (ty3 P₀ hP₀))
    (dgl.1.ne P₀ hP₀)
  have irr1 : Irr (Gal E₂) (red r₁) := irr_mono inf_le_left I2E.2.1
  have i1 : Iso (Gal E₂) (red r₁) (red ra) := iso_red_of_baseChange_irr hy m0 le12 fa.rg.conjSelfDual₂.1 v1 ar₁ bc1 ara irr1
  have I3E : CyclotomicImageCondition (2 * (m * k)) E₂ ra := cyclotomicImageCondition_of_iso i1 lc I2E
  have I3F : CyclotomicImageCondition (2 * (m * k)) (E₂ ⊔ F₁ : Fld) ra := cyclotomicImageCondition_of_iso (iso_mono (Gal_anti le_sup_left) i1) lc I2F
  have iab : Iso (Gal E₂) (red ra) (red rb) := cong_iso hy m0 fdE le12 fa.rg.conjSelfDual₂.1 u3 v1 v3 ar₁ aR₃ cg3 bc1 bc3
    ara arb (mm1.irr_iso i1 irr1)
  obtain ⟨A', ba, bs, bd⟩ : HasTypedTransfer (E₂ ⊔ F₁) ρ₁ D := hy.hs l m k (m * k) 1 E₂ (E₂ ⊔ F₁) ι ρ₁ ρ₃ ra rb D pk
    (Or.inr ⟨rfl, rfl⟩) dgl2 hk ov2 fa2 f3 ara arb sra srb iab I3E I3F pt3
  have up1 := hy.up m E₁ E₂ σ₁ ρ₁ fdE t12 fa.rg.conjSelfDual₂.1 v1 bc1
  have ba' : BXa σ₁ A' := (hy.dn m E₁ E₂ (E₂ ⊔ F₁) σ₁ ρ₁ A' le_sup_left bc1 up1.2.2.1).1 ba
  have bs' : ∀ P, Sph σ₁ P → Sph A' P := fun P s => bs P (sph_up hy.up fdE t12 fa.rg.conjSelfDual₂.1 v1 bc1 s)
  obtain ⟨A, a1, -, a3, a4⟩ := descent_of_baseChange (E' := E₁) (π' := σ₁) hy dg.1 dg.2.1 ov fa (by positivity) twF
    (fun P hP => keep_sup leEF (keep12 P hP)) ba' bd fun P s _ => bs' P s
  exact ⟨A, a1, fun P s => a3 P s (bs' P s), a4⟩

end b6
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b6
open mm1 (lo_sc keep_tr big_l exists_large_prime_split_completely isDivisionPlaceSet_of_notMem degreeSet_up typedForm_l isTypedIwahoriForm_one₂ isTypedIwahoriForm_baseChange isDepthZeroSupercuspidalType_baseChange sph_up not_mem_of_big
  exists_tower_split_local galOver_sup galOver_cyc irr_iso)

variable {l : ℕ} [Fact l.Prime]

theorem reps_step (hy : TransferHypotheses₃) {m k : ℕ} (pk : Pk m k) {K₁ E₁ F₁ : Fld} [NumberField K₁] [NumberField E₁]
    [NumberField F₁] (ι : Ql l ≃+* ℂ) {τa τ₁ : Cusp K₁ (Fin m)} {σ σ₁ : Cusp E₁ (Fin m)} {D U : Set (Ideal Zb)}
    (fd1 : Fd K₁) (le : K₁ ≤ E₁) (inDefiniteUnitaryRange₂ : Rg τa) (rg1 : Rg τ₁) (tya : ∀ P ∈ D, HasLargePrimeOrderType τa l P)
    (ty1 : ∀ P ∈ D, HasLargePrimeOrderType τ₁ l P) (cg : HasCongruentHeckePolynomials ι τa τ₁) (dgK : IsDivisionPlaceSet l m K₁ D)
    (spK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P) (dgE : IsDivisionPlaceSet l m E₁ D)
    (hk : ∀ P ∈ D, (k : Zb) ∉ P) (ov : IsSplitChainField E₁ F₁ D) (lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F₁)
    (fσ : IsTypedIwahoriForm σ (m * k) l D U) (fσ₁ : IsTypedIwahoriForm σ₁ (m * k) l D ∅) (ba : IsWeakBaseChangeOf τa σ) (b1 : IsWeakBaseChangeOf τ₁ σ₁)
    (h1 : m.factorial * (m * (m ^ 1 * k) + 1) + 1 < l) :
    ∃ ra rb : Rep m (Ol l), IsAttachedIntegerExponent σ ι (hf m) ra ∧ IsAttachedIntegerExponent σ₁ ι (hf m) rb ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E₁) (gen ra) ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E₁) (gen rb) ∧ Iso (Gal E₁) (red ra) (red rb) ∧ CyclotomicImageCondition 1 F₁ ra := by
  have m0 : 0 < m := pk.pm.pos
  have spE : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl E₁ P := fun P hP h g hg =>
    Gal_anti ov.2.1 (lr P hP h hg.1)
  obtain ⟨ra, ara, sra⟩ := rep_of hy ι fσ.rg fσ.ty dgE spE
  obtain ⟨rb, arb, srb⟩ := rep_of hy ι fσ₁.rg fσ₁.ty dgE spE
  obtain ⟨Ra, aRa, -⟩ := rep_of hy ι inDefiniteUnitaryRange₂ tya dgK spK
  obtain ⟨R1, aR1, -⟩ := rep_of hy ι rg1 ty1 dgK spK
  have lc : ¬ l ∣ 1 := Nat.Prime.not_dvd_one Fact.out
  obtain ⟨IE, IF⟩ := images_of_splits_completely hy pk dgE hk ov fσ₁ arb srb lr h1 lc
  have ib : Irr (Gal E₁) (red rb) := mm1.irr_mono inf_le_left IE.2.1
  have i : Iso (Gal E₁) (red rb) (red ra) := cong_iso hy m0 fd1 le rg1.conjSelfDual₂.1 inDefiniteUnitaryRange₂.conjSelfDual₂.1 fσ₁.rg.conjSelfDual₂.1 fσ.rg.conjSelfDual₂.1
    aR1 aRa (mm1.cg_symm cg) b1 ba arb ara ib
  exact ⟨ra, rb, ara, arb, sra, srb, mm1.iso_symm i, cyclotomicImageCondition_of_iso (mm1.iso_mono (Gal_anti ov.2.1) i) lc IF⟩

theorem main (hy : TransferHypotheses₃) : PolarisedDeformation.B.Main := by
  intro m k K₀ K F _ _ _ π₀ τ D U pk fd₀ twK w0 dg hk ov keepK seed same pots dvU dj fτ
  have fdK : Fd K := fτ.rg.fd
  have m0 : 0 < m := pk.pm.pos
  have k0' : 0 < k := pk.pk.pos
  have m2 := pk.pm.two_le
  have N0 : 0 < m * 1 * k := by positivity
  have dm := dg.1.max
  have leKF := ov.2.1
  obtain ⟨C₀, hC₀⟩ := big_l (K := K) m 1 k N0 dg.1
  obtain ⟨Ct, hT⟩ := hy.transferAssumption m k pk
  obtain ⟨BU, hBU⟩ := dvU.fin
  obtain ⟨B₀, hB₀⟩ := (hy.lo m K₀ π₀ ⊥ m0 fd₀ w0.1.1).2.2.1
  obtain ⟨N₀, fN₀, gN₀, hN₀⟩ := pots
  obtain ⟨l, hl, Cl, lrF⟩ := exists_large_prime_split_completely F inferInstance (C₀ + Ct + Classical.choose (hy.cong1 m (m * k)) +
    BU.sup id + B₀.sup id)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨nD, nq, b1, b2, b3, b4⟩ := hC₀ l hl (by omega)
  have nq' : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * k) ≡ 1 [MOD l] := fun P hP => by
    have := nq P hP; rwa [mul_one] at this
  have lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := fun P hP h =>
    (lrF P hP h).trans (Gal_anti leKF)
  have nU : ∀ P ∈ U, (l : Zb) ∉ P := fun P hP => not_mem_of_big (dvU.max P hP) (hBU P hP) hl (by omega)
  haveI := fN₀
  haveI := fd_cyc (n := l) hl.pos
  obtain ⟨K₁, t01, fd1, kD1, lr1, kZ1⟩ := exists_tower_split_local hy.fl fdK (N := N₀ ⊔ cyc l) inferInstance
    (galOver_sup gN₀ (galOver_cyc l)) (D := D) (Z := U ∪ {P | P.IsMaximal ∧ ¬ Off B₀ P ∧ P ∉ D})
    (BZ := BU ∪ B₀) hl dg.1 lr
    (fun P hP => hP.elim (fun h => ⟨dvU.max P h, mm1.not_off_mono Finset.subset_union_left (hBU P h)⟩)
      fun h => ⟨h.1, mm1.not_off_mono Finset.subset_union_right h.2.1⟩)
    (fun P hP => hP.elim (fun h hD => Set.disjoint_left.1 dj hD h) fun h => h.2.2)
    (fun P hP => hP.elim (nU P) fun h => not_mem_of_big h.1 h.2.1 hl (by omega))
  haveI : NumberField K₁ := mt1.nf fd1
  have le01 := mh1.le_of_fieldTower₃ t01
  have keep01 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P hP => by rw [← (kD1 P hP).2]; exact inf_le_right
  obtain ⟨P₀, hP₀, -⟩ := dg.2.1
  obtain ⟨τa, va, bca⟩ := hy.baseChangeSupercuspidalSplit₂ m K K₁ τ P₀ m0 fdK t01 fτ.rg.conjSelfDual₂.1 (lo_sc hy.lo fτ.rg (fτ.ty P₀ hP₀)) (keep01 P₀ hP₀)
  have fτl : IsTypedIwahoriForm τ (m * k) l D U := typedForm_l fτ (Dvd.intro _ rfl) nq'
  have fa : IsTypedIwahoriForm τa (m * k) l D U := isTypedIwahoriForm_baseChange hy.up fdK t01 fτ.rg.conjSelfDual₂.1 va bca dm keep01 fτl
  have dgl1 : IsDivisionPlaceSet l m K₁ D := isDivisionPlaceSet_of_notMem (degreeSet_up fdK fd1 le01 keep01 dg) nD
  have dvU1 : IsSplitPlaceSetAwayFromEll l K₁ U := ⟨dvU.max, fun P hP => mh1.spl_mono fdK.1 fd1.1 le01 (dvU.spl P hP), nU, dvU.fin,
    fun P hP g hg => dvU.inv P hP g (Gal_anti (mh1.maximalReal_mono le01) hg)⟩
  have cy : ∀ P ∈ U, loc K₁ P ≤ Gal (cyc l) := fun P hP => (kZ1 P (Or.inl hP)).trans (Gal_anti le_sup_right)
  obtain ⟨τ₁, rg1, ap1, cg1, tyT1, ty1, ps1, sp1⟩ :=
    cong_step hy ι fa ⟨by omega, lr1⟩ dgl1.1 dvU1 ⟨P₀, hP₀⟩ dj cy (by positivity)
  obtain ⟨N₁, fN₁, gN₁, k1⟩ := hy.kill m K₁ τ₁ U BU fd1 rg1.conjSelfDual₂.1 hBU
  obtain ⟨E₁, t12, fd2, kD2, lr2, kZ2⟩ := exists_tower_split_local hy.fl fd1 (N := N₁) fN₁ gN₁
    (D := D) (Z := U) (BZ := BU) hl (degreeSet_up fdK fd1 le01 keep01 dg).1 lr1 (fun P hP => ⟨dvU.max P hP, hBU P hP⟩)
    (fun P hP hD => Set.disjoint_left.1 dj hD hP) nU
  haveI : NumberField E₁ := mt1.nf fd2
  have le12 := mh1.le_of_fieldTower₃ t12
  have keep12 : ∀ P ∈ D, loc K₁ P ≤ Gal E₁ := fun P hP => by rw [← (kD2 P hP).2]; exact inf_le_right
  obtain ⟨σ, v, bc⟩ := hy.baseChangeSupercuspidalSplit₂ m K₁ E₁ τa P₀ m0 fd1 t12 va (lo_sc hy.lo fa.rg (fa.ty P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ₁, v1, bc1⟩ := hy.baseChangeSupercuspidalSplit₂ m K₁ E₁ τ₁ P₀ m0 fd1 t12 rg1.conjSelfDual₂.1 (lo_sc hy.lo rg1 (ty1 P₀ hP₀)) (keep12 P₀ hP₀)
  have fσ : IsTypedIwahoriForm σ (m * k) l D U := isTypedIwahoriForm_baseChange hy.up fd1 t12 va v bc dm keep12 fa
  have fσ₁ : IsTypedIwahoriForm σ₁ (m * k) l D ∅ := isTypedIwahoriForm_empty_of_principalSeries_spherical hy fd1 t12 rg1 ap1 ty1 sp1 ps1 v1 bc1 dm keep12
    fun P hP => (k1 E₁ σ₁ t12 v1 bc1 P hP (kZ2 P hP)).1
  have leKE := le01.trans le12
  have keep02 : ∀ P ∈ D, loc K P ≤ Gal E₁ := fun P hP => keep_tr le01 (keep01 P hP) (keep12 P hP)
  have twKE : FieldTower₃ K E₁ := t01.trans t12
  have dg2 : IsDivisionPlaceSet 1 m E₁ D := degreeSet_up fdK fd2 leKE keep02 dg
  have dgl2 : IsDivisionPlaceSet l m E₁ D := isDivisionPlaceSet_of_notMem dg2 nD
  obtain ⟨twF, fdF1, -⟩ := hy.tw K E₁ F fdK ov.1 leKF twKE
  haveI : NumberField (E₁ ⊔ F : Fld) := mt1.nf fdF1
  have ov1 : IsSplitChainField E₁ (E₁ ⊔ F) D := ov_sup_of_le leKE ov fdF1
  have lrF1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (E₁ ⊔ F : Fld) := fun P hP h x hx =>
    mem_Gal_sup.2 ⟨lr2 P hP h hx, lrF P hP h hx⟩
  have tw0E : FieldTower₃ K₀ E₁ := twK.trans twKE
  have keep0E : ∀ P ∈ D, loc K₀ P ≤ Gal E₁ ∧ HasLargePrimeOrderType π₀ 1 P := fun P hP =>
    ⟨keep_tr (mh1.le_of_fieldTower₃ twK) (keepK P hP).1 (keep02 P hP), (keepK P hP).2⟩
  have sph0 : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin m)), FieldTower₃ E₁ K' → π'.Unitary → IsWeakBaseChangeOf π₀ π' →
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P := by
    intro K' _ π' t u b P hP hD
    have t0 : FieldTower₃ K₀ K' := tw0E.trans t
    by_cases o : Off B₀ P
    · exact sph_up hy.up fd₀ t0 w0.1.1 u b (hB₀ P hP o)
    · exact hN₀ K' π' t0 u b P hP hD (((loc_mono (le12.trans (mh1.le_of_fieldTower₃ t))).trans
        (kZ1 P (Or.inr ⟨hP, o, hD⟩))).trans (Gal_anti le_sup_left))
  have same' : ∃ P ∈ D, HaveTypesOfSameOrder π₀ σ₁ P := by
    obtain ⟨P, hP, e, ϑ, ϑ', pe, J, t0, t1⟩ := same
    exact ⟨P, hP, e, ϑ, ϑ', pe, J, t0, isDepthZeroSupercuspidalType_baseChange hy.up fd1 t12 rg1.conjSelfDual₂.1 v1 bc1 (dm P hP) (keep12 P hP)
      (tyT1 P hP e ϑ' (isDepthZeroSupercuspidalType_baseChange hy.up fdK t01 fτ.rg.conjSelfDual₂.1 va bca (dm P hP) (keep01 P hP) t1))⟩
  have pt1 : HasTypedTransfer (E₁ ⊔ F) σ₁ D := stage2 hy pk fd₀ w0 tw0E dg2 hk ov1 keep0E seed sph0 same' (isTypedIwahoriForm_one₂ fσ₁)
  obtain ⟨ra, rb, ara, arb, sra, srb, i, I⟩ := reps_step hy pk ι fd1 le12 fa.rg rg1 fa.ty ty1 cg1 dgl1
    (fun P hP h g hg => lr1 P hP h hg.1) dgl2 hk ov1 lrF1 fσ fσ₁ bc bc1 b1
  have nq2 : ∀ P ∈ D, ¬ GaloisComparison.qq E₁ P ^ (m * k) ≡ 1 [MOD l] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ leKE (dm P hP) (keep02 P hP)]; exact nq' P hP
  have dvU2 : IsSplitPlaceSetAwayFromEll l E₁ U := ⟨dvU.max, fun P hP => mh1.spl_mono fdK.1 fd2.1 leKE (dvU.spl P hP), nU, dvU.fin,
    fun P hP g hg => dvU.inv P hP g (Gal_anti (mh1.maximalReal_mono leKE) hg)⟩
  obtain ⟨A', ba, bs, bd⟩ := hT l (m * k) E₁ (E₁ ⊔ F) ι σ σ₁ ra rb D U (Or.inr rfl) ⟨by omega, lrF1⟩ dgl2 hk ov1 nq2
    dvU2 dj fσ fσ₁ ara arb sra srb i I pt1
  have up1 := hy.up m K K₁ τ τa fdK t01 fτ.rg.conjSelfDual₂.1 va bca
  have up2 := hy.up m K₁ E₁ τa σ fd1 t12 va v bc
  have leF1 : K₁ ≤ (E₁ ⊔ F : Fld) := le12.trans le_sup_left
  have ba' : BXa τ A' := (hy.dn m K K₁ (E₁ ⊔ F) τ τa A' leF1 bca up1.2.2.1).1
    ((hy.dn m K₁ E₁ (E₁ ⊔ F) τa σ A' le_sup_left bc up2.2.2.1).1 ba)
  have nsp : ∀ P, Sph τ P → ¬ Spl F P → Sph A' P := fun P s ns => by
    obtain ⟨hP, -⟩ := s
    exact bs P hP (fun h => ns (mh1.spl_mono fdK.1 ov.1.1 leKF (dg.1.spl P h)))
      (fun h => ns (mh1.spl_mono fdK.1 ov.1.1 leKF (dvU.spl P h)))
  obtain ⟨A, a1, -, a3, a4⟩ := descent_of_baseChange (E' := K) (π' := τ) hy dg.1 dg.2.1 ov fτ (by positivity) twF
    (fun P hP => keep_sup leKF (keep02 P hP)) ba' bd nsp
  exact ⟨A, a1, fun P hP hD hU => a3 P (fτ.sph P hP hD hU) (bs P hP hD hU), a4⟩

end b6

theorem B.main (hTrn : PolarisedDeformation.B.Trn) (hHs : PolarisedDeformation.B.HarrisStepSingleFactor) (hCore : PolarisedDeformation.B.Core) (hDe : PolarisedDeformation.B.TowerDescent₃) (hDn : PolarisedDeformation.B.Dn) (hTw : PolarisedDeformation.B.Tw)
    (hHtw : M.Htw) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hImUp : H.ImUp) (hFl : K.Fl) (hAt : K.At) (hBaseChangeSupercuspidalSplit : K.BaseChangeSupercuspidalSplit)
    (hUp : K.Up) (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) (hKill : K.Kill) (hC1 : IwahoriTamePrincipalCongruence) (hW2 : W2) (hGAL : GaloisRepresentationAtSplitPlace) : PolarisedDeformation.B.Main :=
  b6.main ⟨hTrn, hHs, hCore, hDe, hDn, hTw, hHtw, hP92, hIrrT, hImUp, hFl, hAt, hBaseChangeSupercuspidalSplit, hUp, hLo, hGt, hKill, hC1, hW2,
    hGAL⟩

end PolarisedDeformation
end
end
