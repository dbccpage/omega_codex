import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.SeparatingMeasures
import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.BaseMap
import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.SliceOffHypersurface
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0}

def dQ (b : FiniteOrderDiamondBase D c) : Dg D →* (Ql B.p)ˣ := (Units.map (Oof B b.c'.Ep).subtype.toMonoidHom).comp b.δ

omit [CanP] in
theorem isOfFinOrder_dQ (b : FiniteOrderDiamondBase D c) : IsOfFinOrder (dQ b) := by
  obtain ⟨M, hM, hδ⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, MonoidHom.ext fun g => ?_⟩
  show (dQ b g) ^ M = 1
  rw [show dQ b g = Units.map (Oof B b.c'.Ep).subtype.toMonoidHom (b.δ g) from rfl, ← map_pow,
    show b.δ g ^ M = 1 from DFunLike.congr_fun hδ g, map_one]

theorem slice_base (hO : CoefficientRingProperties) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c) {d d2 : ℕ}
    (e : (WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p])) (e2 : Dg D ≃ₜ* Multiplicative (Fin d2 → ℤ_[B.p]))
    (S : Slice a b) (φ : SrW D c →+* A.IW b.c')
    (hle : ArtinGalois.Fam.WW (Oof B c.Ep) ≤ ArtinGalois.Fam.WW (Oof B b.c'.Ep))
    (hA : ∀ (o : c.WW) (o' : b.c'.WW), o.1 = o'.1 → φ (algebraMap c.WW _ o) = algebraMap b.c'.WW _ o')
    (hG : ∀ (w : WeightGroup D) (t : Dg D), φ (Iwasawa.of c.WW (w, t)) =
      Iwasawa.of _ (a.j w) * algebraMap b.c'.WW _ (oW b.c' (b.δ t : b.c'.O)))
    (x : SrW D c) : S.s (𝓕.sW x) = @algebraMap (A.IW b.c') S.Λ _ _ S.alg (φ x) := by
  let _ := S.cr
  have := S.dom
  let _ := S.alg
  have := S.fin
  obtain ⟨hd', hn', -, -⟩ := IW_normal_noetherian_domain_charZero hO A b.c'
  obtain ⟨hp, _, _, -, -⟩ := WW_isAdicComplete_and_isUnit_iff hO c
  obtain ⟨hp', _, _, hc', -⟩ := WW_isAdicComplete_and_isUnit_iff hO b.c'
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  have := ArtinGaloisProofs.F8_zero.zpFinite e2
  have := ArtinGaloisProofs.F8_zero.zpFinite (ContinuousMulEquiv.refl A.Wax)
  have : IsNoetherianRing S.Λ := IsNoetherianRing.of_finite (A.IW b.c') S.Λ
  have : Algebra.IsIntegral (A.IW b.c') S.Λ := Algebra.IsIntegral.of_finite _ _
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S.Λ
  have hq : M.comap (algebraMap (A.IW b.c') S.Λ) = IsLocalRing.maximalIdeal (A.IW b.c') :=
    IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  have : IsHausdorff M S.Λ := IsHausdorff.of_isDomain M hM.ne_top
  let ι : b.c'.WW →+* S.Λ := (algebraMap (A.IW b.c') S.Λ).comp (algebraMap b.c'.WW (A.IW b.c'))
  have hp0 : (B.p : S.Λ) ∈ M := by
    rw [← map_natCast (algebraMap (A.IW b.c') S.Λ)]
    exact (hq ▸ PComplete.mem_maximalIdeal B.p (A.IW b.c') : _ ∈ M.comap (algebraMap (A.IW b.c') S.Λ))
  refine RingHom.congr_fun (Iwasawa.ringHom_ext' (p := B.p) M (F := S.s.comp 𝓕.sW)
    (F' := (algebraMap (A.IW b.c') S.Λ).comp φ) hp0 (fun g => ?_) (fun o => ?_) fun g => ?_) x
  · have h1 : algebraMap (A.IW b.c') S.Λ (Iwasawa.of _ (a.j g.1)) - 1 ∈ M := by
      rw [← map_one (algebraMap (A.IW b.c') S.Λ), ← map_sub, ← Ideal.mem_comap, hq, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, Iwasawa.isUnit_iff (p := B.p), map_sub, Iwasawa.aug_of, map_one, sub_self]
      exact not_isUnit_zero
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem (p := B.p) (ArtinGaloisProofs.F8_zero.kerOpenSubgroup _ (comp_open (oW b.c') e2 b.δ b.fin))
    have hu : (oW b.c' (b.δ g.2 : b.c'.O)) ^ B.p ^ n = 1 := by
      have := congrArg (fun z : b.c'.WWˣ => (z : b.c'.WW)) ((map_pow _ g.2 (B.p ^ n)).symm.trans (hn g.2))
      simpa using this
    have := hM.isPrime
    have h2 : ι (oW b.c' (b.δ g.2 : b.c'.O)) - 1 ∈ M :=
      sub_one_mem B.fp.out M hp0 (n := n) (by rw [← map_pow, hu, map_one])
    rw [RingHom.comp_apply, show g = (g.1, g.2) from rfl, S.sG, map_mul]
    have h3 := add_mem (M.mul_mem_right (ι (oW b.c' (b.δ g.2 : b.c'.O))) h1) h2
    rwa [show ∀ u v : S.Λ, (u - 1) * v + (v - 1) = u * v - 1 from fun u v => by ring] at h3
  · show S.s (𝓕.sW (algebraMap c.WW _ o)) = algebraMap (A.IW b.c') S.Λ (φ (algebraMap c.WW _ o))
    have ho : o.1 = ((Subring.inclusion hle o : b.c'.WW) : PadicComplexUltrapower B.p) := (sub_coe _ _ hle o).symm
    rw [S.sO o _ ho, hA o _ ho]
  · show S.s (𝓕.sW (Iwasawa.of c.WW g)) = algebraMap (A.IW b.c') S.Λ (φ (Iwasawa.of c.WW g))
    rw [show g = (g.1, g.2) from rfl, S.sG, hG]

end ArtinGaloisProofs.SliceExistenceAndDensity

open ArtinGaloisProofs.SliceExistenceAndDensity in
theorem ArtinGalois.Fam.sliceExistenceAndDensity_holds : ArtinGalois.Fam.N_F11_2b := by
  unfold ArtinGalois.Fam.N_F11_2b
  intro _ hUp hO hS hD hF h8 hF10
  unfold ArtinGalois.Fam.SliceExistenceAndDensity ArtinGalois.Fam.AllAx
  intro B D c A 𝔊 φ0 𝓕 a _
  obtain ⟨hfT, h0, hh0, hgood⟩ := exists_good_h hUp hF 𝓕
  have hdom : IsDomain 𝓕.HeckeRingScalarExtension := (h8 B D c 𝔊 φ0 𝓕).1
  have hι := sW_injective hO hS hD 𝓕 hh0 (hgood _)
  have hfin := ArtinGaloisProofs.F8_zero.finite_sW_of_module_finite 𝓕
  obtain ⟨m, ⟨e1⟩⟩ := (hS B D c).1
  have e2 : Dg D ≃ₜ* Multiplicative (Fin D.r → ℤ_[B.p]) := ContinuousMulEquiv.refl _
  obtain ⟨e⟩ := ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) e1
  refine ⟨?_, fun ι b S hdense t ht => by_contra fun ht0 => ?_⟩
  · obtain ⟨h, hh, hspec⟩ := exists_spec_ne hO hD e1 e2 e hh0
    refine ⟨h, hh, fun b f hf hfh => ?_⟩
    obtain ⟨φ, hφ, hA, hG, hker⟩ := exists_phi hO hS hF10 a b
    refine exists_slice hO hS a b hι hfin hgood φ hφ hA hG (fun x hx => (hker x hx).1) fun h00 => ?_
    obtain ⟨μ, hμ, hμ'⟩ := hspec (dQ b) (isOfFinOrder_dQ b) ((Oof B b.c'.Ep).subtype.comp f)
      (fun o => congrArg Subtype.val (hf.1 o)) (fun g => congrArg Subtype.val (hf.2 g))
      fun h' => hfh (Subtype.ext h')
    obtain ⟨F, hF1, hF2, hF3⟩ := (hker _ h00).2 _ (comp_open (cstQ B.p) e1 μ hμ)
    have := ArtinGaloisProofs.F8_zero.zpFinite e
    obtain ⟨hp, -, -⟩ := pcO hO c
    obtain ⟨Mθ, hMθ, hθ⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_prod_character hμ (isOfFinOrder_dQ b))
    have hopen := ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e hMθ _ hθ
    obtain ⟨F0, hA0, hG0⟩ := ArtinGaloisProofs.F8_zero.exists_evalHom (Oof B c.Ep).subtype (pr μ (dQ b)) hopen
    refine hμ' F0 hA0 hG0 ((cstQ B.p).injective ?_)
    rw [map_zero, ← hF3]
    refine (eval_mapCoeff (p := B.p) (oW c) (cstQ B.p) (pr μ (dQ b)) (ArtinGaloisProofs.F8_zero.kerOpenSubgroup _ hopen) (fun g hg => hg)
      F F0 (fun o => ?_) (fun g => ?_) hG0 h0).symm
    · rw [hF1, hA0]; rfl
    · rw [show g = (g.1, g.2) from rfl, hF2]
      exact (map_mul (cstQ B.p) _ _).symm
  · obtain ⟨s, hs, t', ht'⟩ := ArtinGaloisProofs.F8_zero.exists_mul_eq 𝓕.sW hfin t ht0
    obtain ⟨i, μ, hμ, hμ'⟩ := exists_eval_ne hO hD e1 e2 e (fun i => dQ (b i)) (fun i => isOfFinOrder_dQ (b i))
      (fun h hall => hdense h fun i f hf => Subtype.ext (hall i ((Oof B (b i).c'.Ep).subtype.comp f)
        (fun o => congrArg Subtype.val (hf.1 o)) fun g => congrArg Subtype.val (hf.2 g)))
      (s := s) fun hz => hs (by rw [hz, map_zero])
    obtain ⟨φ, hφ, hA, hG, hker⟩ := exists_phi hO hS hF10 a (b i)
    have hle : ArtinGalois.Fam.WW (Oof B c.Ep) ≤ ArtinGalois.Fam.WW (Oof B (b i).c'.Ep) := (hO B c).2 _ (b i).le
    have h00 : φ s = 0 := by
      let _ := (S i).cr
      let _ := (S i).alg
      refine (map_eq_zero_iff _ (S i).inj).1 ?_
      rw [← slice_base hO a (b i) e e2 (S i) φ hle hA hG, ← ht', map_mul, ht i, zero_mul]
    obtain ⟨F, hF1, hF2, hF3⟩ := (hker _ h00).2 _ (comp_open (cstQ B.p) e1 μ hμ)
    refine hμ' F hF1 (fun g => ?_) hF3
    rw [show g = (g.1, g.2) from rfl, hF2]
    exact (map_mul (cstQ B.p) _ _).symm
