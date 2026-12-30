import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.ActionOnForms
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinBlockIdempotentAction
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} (D : Datum B)

section sc
variable {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
  [Algebra O A]

abbrev Ok (r : Ql B.p) (a : PadicGeneralLinearProduct D) : Prop := ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W a) y ∈ Lt

theorem preservesLattice_zero (a : PadicGeneralLinearProduct D) : Ok D Lt 0 a := fun y _ => by
  rw [zero_smul, LinearMap.zero_apply]; exact Lt.zero_mem

theorem preservesLattice_add {r s : Ql B.p} {a : PadicGeneralLinearProduct D} (hr : Ok D Lt r a) (hs : Ok D Lt s a) : Ok D Lt (r + s) a := fun y hy => by
  rw [add_smul, LinearMap.add_apply]; exact Lt.add_mem (hr y hy) (hs y hy)

theorem preservesLattice_mul {r s : Ql B.p} {a b : PadicGeneralLinearProduct D} (hr : Ok D Lt r a) (hs : Ok D Lt s b) : Ok D Lt (r * s) (a * b) := fun y hy => by
  have h := hr _ (hs y hy)
  rw [map_mul]
  simpa [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul, mul_comm r s] using h

theorem preservesLattice_sum {ι : Type} (s : Finset ι) (r : ι → Ql B.p) (a : PadicGeneralLinearProduct D) (h : ∀ i ∈ s, Ok D Lt (r i) a) :
    Ok D Lt (∑ i ∈ s, r i) a := Finset.sum_induction r (fun x => Ok D Lt x a) (fun _ _ => preservesLattice_add D Lt) (preservesLattice_zero D Lt a) h

theorem scAct_mul {r s : Ql B.p} {a b : PadicGeneralLinearProduct D} (hr : Ok D Lt r a) (hs : Ok D Lt s b) (m : TensorProduct O A Lt) :
    scAct D Lt A r a (scAct D Lt A s b m) = scAct D Lt A (r * s) (a * b) m := by
  unfold scAct
  rw [dif_pos hr, dif_pos hs, dif_pos (preservesLattice_mul D Lt hr hs), ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  congr 2
  refine LinearMap.ext fun x => Subtype.ext ?_
  show r • WeylModulePadicRepresentation W a (s • WeylModulePadicRepresentation W b x) = (r * s) • WeylModulePadicRepresentation W (a * b) x
  rw [map_mul, map_smul, smul_smul]
  rfl

theorem scAct_zero (a : PadicGeneralLinearProduct D) : scAct D Lt A 0 a = 0 := by
  unfold scAct
  rw [dif_pos (preservesLattice_zero D Lt a)]
  rw [show (((0 : Ql B.p) • WeylModulePadicRepresentation W a).restrictScalars O).restrict (preservesLattice_zero D Lt a) = 0 from
    LinearMap.ext fun x => Subtype.ext (zero_smul (Ql B.p) (WeylModulePadicRepresentation W a x.1)), LinearMap.baseChange_zero]

theorem scAct_add {r s : Ql B.p} {a : PadicGeneralLinearProduct D} (hr : Ok D Lt r a) (hs : Ok D Lt s a) :
    scAct D Lt A (r + s) a = scAct D Lt A r a + scAct D Lt A s a := by
  unfold scAct
  rw [dif_pos hr, dif_pos hs, dif_pos (preservesLattice_add D Lt hr hs), ← LinearMap.baseChange_add]
  congr 1
  exact LinearMap.ext fun x => Subtype.ext (add_smul r s (WeylModulePadicRepresentation W a x.1))

theorem scAct_sum {ι : Type} (s : Finset ι) (r : ι → Ql B.p) (a : PadicGeneralLinearProduct D) (h : ∀ i ∈ s, Ok D Lt (r i) a) :
    scAct D Lt A (∑ i ∈ s, r i) a = ∑ i ∈ s, scAct D Lt A (r i) a := by
  induction s using Finset.induction_on with
  | empty => simpa using scAct_zero D Lt A a
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, scAct_add D Lt A (h i (Finset.mem_insert_self i s))
      (preservesLattice_sum D Lt s r a fun j hj => h j (Finset.mem_insert_of_mem hj)), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem scAct_smul (o : O) {r : Ql B.p} {a : PadicGeneralLinearProduct D} (hr : Ok D Lt r a) :
    scAct D Lt A ((o : Ql B.p) * r) a = algebraMap O A o • scAct D Lt A r a := by
  have ho : Ok D Lt ((o : Ql B.p) * r) a := fun y hy => by
    rw [mul_smul, LinearMap.smul_apply]; exact Lt.smul_mem o (hr y hy)
  unfold scAct
  rw [dif_pos hr, dif_pos ho, algebraMap_smul, ← LinearMap.baseChange_smul]
  congr 1
  exact LinearMap.ext fun x => Subtype.ext (mul_smul (o : Ql B.p) r (WeylModulePadicRepresentation W a x.1))

end sc

section hop
variable {D} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem heckeOp_sq (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (hh : RamifiedHeckeFunction D c W0) (k : ℕ) (hconv : ConvSq hh k)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hψ : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) : ψ ≫ ψ = ((B.p : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ k) • ψ := by
  obtain ⟨⟨Rs, hR⟩, hsq⟩ := hconv
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)))
  show (Rep.fn D ψ (Rep.fn D ψ f)).1 g = ((B.p : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ k) • (Rep.fn D ψ f).1 g
  let L := DescendedBasicLattice c W0
  let A := LevelWeightDiamondAlgebra D c n ⧸ 𝔞
  let r : FiniteAdelicGL₁₁ D → Ql B.p := fun x => ((hh.h x : c.O) : Ql B.p)
  let T : Ql B.p → FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞 := fun s x => scAct D L A s (pPart D x) (f.1 (g * x))
  have hok : ∀ x, Ok D L (r x) (pPart D x) := fun x y hy => hh.integ x y hy
  have hinv : ∀ (s : Ql B.p) (y u : FiniteAdelicGL₁₁ D), u ∈ LocalLevelProductSet D → Ok D L s (pPart D y) →
      Ok D L s (pPart D (y * u)) ∧ T s (y * u) = T s y := by
    intro s y u hu hs
    have hu' : u ∈ LevelSubgroup D n cc := ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet D hu
    have hV : ∀ z ∈ L, WeylModulePadicRepresentation (WFb W0) (pPart D u) z ∈ L := H.1 ⟨u, hu'⟩
    have hF := f.2 ⟨u⁻¹, (LevelSubgroup D n cc).inv_mem hu'⟩ (g * y * u)
    rw [show g * y * u * u⁻¹ = g * y by group, show (⟨u⁻¹, (LevelSubgroup D n cc).inv_mem hu'⟩ : LevelSubgroup D n cc)⁻¹ = ⟨u, hu'⟩ from
      Subtype.ext (inv_inv u), ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc H ⟨u, hu'⟩] at hF
    have hneb : inverseNebentypus D c n 𝔞 u = inverseNebentypus D c n 𝔞 1 := ArtinGaloisProofs.LocalLevelHeckeOperator.inverseNebentypus_congr D c n 𝔞 fun w hw => by
      rw [map_one]
      refine (hu w).2 ?_
      rintro hcw
      rcases hw with hw | hw
      · exact ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_P_of_isPlaceOutsideP D hcw hw
      · exact ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_auxiliary_of_isPlaceOutsideP D hcw hw
    rw [LinearMap.smul_apply, hneb, ArtinGaloisProofs.LocalLevelHeckeOperator.eps_one D c W0 n 𝔞 cc H] at hF
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, map_mul]
      exact hs _ (hV z hz)
    · show scAct D L A s (pPart D (y * u)) (f.1 (g * (y * u))) = scAct D L A s (pPart D y) (f.1 (g * y))
      rw [hF, ArtinGaloisProofs.LocalLevelHeckeOperator.scaledAction_baseChange_apply D L A s (pPart D y) (pPart D u) hs hV, ← ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, mul_assoc g y u]
  have hmk : ∀ x y : FiniteAdelicGL₁₁ D, (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D) = QuotientGroup.mk y ↔ x⁻¹ * y ∈ LocalLevelProductSet D :=
    fun x y => QuotientGroup.eq
  have hout : ∀ q : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D, ∀ y, QuotientGroup.mk y = q → q.out⁻¹ * y ∈ LocalLevelProductSet D :=
    fun q y hy => (hmk _ _).1 ((QuotientGroup.out_eq' q).trans hy.symm)
  let P : Finset (FiniteAdelicGL₁₁ D × FiniteAdelicGL₁₁ D) := Rs ×ˢ Rs
  let q : FiniteAdelicGL₁₁ D × FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := fun a => QuotientGroup.mk (a.1 * a.2)
  have hp : (((B.p : c.O) ^ k : c.O) : Ql B.p) = (B.p : Ql B.p) ^ k := by norm_cast
  have e1 : (Rep.fn D ψ (Rep.fn D ψ f)).1 g = ∑ a ∈ P, T (r a.1 * r a.2) (a.1 * a.2) := by
    rw [hψ Rs hR.1 hR.2, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hψ Rs hR.1 hR.2, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    show scAct D L A (r x) (pPart D x) (scAct D L A (r z) (pPart D z) (f.1 (g * x * z))) = _
    rw [scAct_mul D L A (hok x) (hok z), ← ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, mul_assoc g x z]
  have exists_place_above₆ : ∀ t : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D, (∑ a ∈ P.filter fun a => q a = t, T (r a.1 * r a.2) (a.1 * a.2)) =
      T ((B.p : Ql B.p) ^ k * r t.out) t.out := by
    intro t
    have hterm : ∀ a ∈ P.filter (fun a => q a = t),
        Ok D L (r a.1 * r a.2) (pPart D t.out) ∧ T (r a.1 * r a.2) (a.1 * a.2) = T (r a.1 * r a.2) t.out := by
      intro a ha
      have hu := hout t _ (Finset.mem_filter.1 ha).2
      have h1 : Ok D L (r a.1 * r a.2) (pPart D (a.1 * a.2)) := by
        rw [ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul]; exact preservesLattice_mul D L (hok _) (hok _)
      have h2 := hinv _ _ _ ((ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).inv_mem hu) h1
      rw [show a.1 * a.2 * (t.out⁻¹ * (a.1 * a.2))⁻¹ = t.out by group] at h2
      exact ⟨h2.1, h2.2.symm⟩
    rw [Finset.sum_congr rfl fun a ha => (hterm a ha).2]
    show ∑ a ∈ _, scAct D L A _ (pPart D t.out) (f.1 (g * t.out)) = _
    rw [← LinearMap.sum_apply, ← scAct_sum D L A _ _ _ fun a ha => (hterm a ha).1]
    suffices h : ∑ a ∈ P.filter (fun a => q a = t), r a.1 * r a.2 = (B.p : Ql B.p) ^ k * r t.out by rw [h]
    have h := congrArg (fun o : c.O => (o : Ql B.p)) (hsq Rs hR t.out)
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at h
    rw [← h, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : ∀ z, q (x, z) = t ↔ z⁻¹ * (x⁻¹ * t.out) ∈ LocalLevelProductSet D := fun z => by
      rw [show t = QuotientGroup.mk t.out from (QuotientGroup.out_eq' t).symm, QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' t]
      refine (hmk _ _).trans ?_
      rw [mul_inv_rev, mul_assoc]
    by_cases h0 : hh.h (x⁻¹ * t.out) = 0
    · rw [h0, ZeroMemClass.coe_zero, mul_zero]
      refine Finset.sum_eq_zero fun z hz => if_neg fun e => hR.1 z hz ?_
      rw [← h0]
      have := hh.binv z 1 (z⁻¹ * (x⁻¹ * t.out)) (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem ((hiff z).1 e)
      rw [one_mul, mul_inv_cancel_left] at this
      exact this.symm
    · obtain ⟨z, ⟨hz, hzu⟩, huniq⟩ := hR.2 _ h0
      rw [Finset.sum_eq_single z (fun b hb hne => if_neg fun e => hne (huniq b ⟨hb, (hiff b).1 e⟩))
        (fun hn => absurd hz hn), if_pos ((hiff z).2 hzu)]
      refine congrArg (r x * ·) (congrArg Subtype.val ?_)
      have := hh.binv z 1 (z⁻¹ * (x⁻¹ * t.out)) (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem hzu
      rw [one_mul, mul_inv_cancel_left] at this
      exact this.symm
  let S0 : Finset (FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D) := P.image q ∪ Rs.image QuotientGroup.mk
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := S0) (g := q)
    (fun a ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)), Finset.sum_congr rfl fun t _ => exists_place_above₆ t,
    hψ Rs hR.1 hR.2, Finset.smul_sum]
  have hinj : Set.InjOn (fun x => (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D)) Rs := fun x hx y hy e => by
    obtain ⟨z, -, hz⟩ := hR.2 y (hR.1 y hy)
    exact (hz x ⟨hx, (hmk x y).1 e⟩).trans (hz y ⟨hy, by rw [inv_mul_cancel]; exact (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem⟩).symm
  rw [← Finset.sum_subset Finset.subset_union_right ?_, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hu := hout (QuotientGroup.mk x) x rfl
    have h2 := hinv ((B.p : Ql B.p) ^ k * r x) x _ ((ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).inv_mem hu)
      (by rw [← hp]; exact fun y hy => by rw [mul_smul, LinearMap.smul_apply]; exact L.smul_mem _ (hok x y hy))
    rw [show x * ((QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).out⁻¹ * x)⁻¹ =
      (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).out by group] at h2
    have hr : hh.h (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).out = hh.h x := by
      have := hh.binv (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).out 1 _ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem hu
      rw [one_mul, mul_inv_cancel_left] at this
      exact this.symm
    show T _ _ = _
    rw [show r (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).out = r x from congrArg Subtype.val hr, h2.2, ← hp]
    show scAct D L A _ _ _ = _
    rw [scAct_smul D L A _ (hok x), LinearMap.smul_apply, map_pow, map_natCast]
  · intro t _ ht
    have h0 : hh.h t.out = 0 := by
      by_contra hne
      obtain ⟨x, ⟨hx, hxu⟩, -⟩ := hR.2 _ hne
      exact ht (Finset.mem_image.2 ⟨x, hx, ((hmk x t.out).2 hxu).trans (QuotientGroup.out_eq' t)⟩)
    show scAct D L A _ _ _ = 0
    rw [show r t.out = 0 by simp [r, h0], mul_zero, scAct_zero, LinearMap.zero_apply]

end hop
end ArtinGaloisProofs.BernsteinBlockIdempotentAction
