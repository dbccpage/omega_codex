import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.DenseCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity
variable {B : Base}

theorem sub_inj {R : Type} [Ring R] (S T : Subring R) (h : S ≤ T) : Function.Injective (Subring.inclusion h) :=
  fun x y e => Subtype.ext (show ((Subring.inclusion h x : T) : R) = (Subring.inclusion h y : T) by rw [e])

theorem sub_coe {R : Type} [Ring R] (S T : Subring R) (h : S ≤ T) (x : S) :
    T.subtype (Subring.inclusion h x) = (x : R) := rfl

theorem units_coe {G K L : Type} [CommGroup G] [CommRing K] [CommRing L] (f : K →+* L) (θ : G →* Kˣ) (g : G) :
    (((Units.map f.toMonoidHom).comp θ) g : L) = f (θ g) := rfl

def wittVectorRingInclusion {c c' : Coef B} (h : ArtinGalois.Fam.WW (Oof B c.Ep) ≤ ArtinGalois.Fam.WW (Oof B c'.Ep)) : c.WW →+* c'.WW :=
  Subring.inclusion h

theorem wittVectorRingInclusion_inj {c c' : Coef B} (h : ArtinGalois.Fam.WW (Oof B c.Ep) ≤ ArtinGalois.Fam.WW (Oof B c'.Ep)) :
    Function.Injective (wittVectorRingInclusion h) :=
  sub_inj _ _ h

theorem exists_functional (hO : CoefficientRingProperties) (c : Coef B) {a : c.WW} (ha : a ≠ 0) :
    ∃ l : c.WW →+ c.O, l a ≠ 0 ∧ ∀ (x : c.WW) (o : c.O), l (x * oW c o) = o * l x := by
  have := c.fin
  have := compactO c
  obtain ⟨-, hpid, -⟩ := pcO hO c
  obtain ⟨π, hπ⟩ := exists_good c.Ep
  have hW := good_WW_of_good_Obr (Obr_good hπ)
  let _ : Algebra c.O c.WW := (oW c).toAlgebra
  have hfs : FaithfulSMul c.O c.WW := (faithfulSMul_iff_algebraMap_injective _ _).2 (ArtinGaloisProofs.F8_zero.coefficientToUltrapower_injective c)
  obtain ⟨l0, hl0⟩ := exists_retract (O := c.O) (W := c.WW) fun o hu => (hπ.isUnit_iff o).2 (by
    have := (hW.isUnit_iff _).1 hu
    exact (norm_cst _).symm.trans this)
  have := hW.isDiscreteValuationRing_of_good
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hW.irreducible
  have e : a * ((u⁻¹ : c.WWˣ) : c.WW) = (⟨π, hπ.mem⟩ : c.O) ^ n • (1 : c.WW) := by
    rw [Algebra.smul_def, mul_one, map_pow, hn, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    rfl
  refine ⟨l0.toAddMonoidHom.comp (AddMonoidHom.mulRight ((u⁻¹ : c.WWˣ) : c.WW)), ?_, fun x o => ?_⟩
  · show l0 (a * _) ≠ 0
    rw [e, map_smul, hl0, smul_eq_mul, mul_one]
    exact pow_ne_zero _ fun h => hπ.ne (congrArg Subtype.val h)
  · show l0 (x * oW c o * _) = o * l0 (x * _)
    rw [mul_right_comm, mul_comm (x * _), ← smul_eq_mul o, ← map_smul, Algebra.smul_def]
    rfl

section
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem eval_map_eq_zero {c : Coef B} {I : ℕ} (w : Fin I → Ql B.p) {n : ℕ}
    (hw : ∀ z : Ql B.p, z ^ B.p ^ n = 1 → ∃ N : c.O, N ≠ 0 ∧ ∃ q : Fin I → c.O,
      (N : Ql B.p) * z = ∑ j, (q j : Ql B.p) * w j)
    (hind : ∀ a : Fin I → c.WW, ∑ j, (a j : PadicComplexUltrapower B.p) * cstQ B.p (w j) = 0 → a = 0)
    (l : c.WW →+ c.O) (hl : ∀ (x : c.WW) (o : c.O), l (x * oW c o) = o * l x)
    (θ : G →* (Ql B.p)ˣ) (hθ : ∀ g, θ g ^ B.p ^ n = 1) (U : OpenSubgroup G) (hU : ∀ g ∈ U, θ g = 1)
    (hU' : ∀ g ∈ U, ((Units.map (cstQ B.p).toMonoidHom).comp θ) g = 1) (y : Iwasawa.Level c.WW U)
    (hy : Iwasawa.evalLevel (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype ((Units.map (cstQ B.p).toMonoidHom).comp θ) U hU' y = 0) :
    Iwasawa.evalLevel (Oof B c.Ep).subtype θ U hU (MonoidAlgebra.map l y) = 0 := by
  have key : ∀ y : Iwasawa.Level c.WW U, ∃ N : c.O, N ≠ 0 ∧ ∃ t : Fin I → c.WW,
      cstQ B.p (N : Ql B.p) * Iwasawa.evalLevel (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype
        ((Units.map (cstQ B.p).toMonoidHom).comp θ) U hU' y = ∑ j, (t j : PadicComplexUltrapower B.p) * cstQ B.p (w j) ∧
      (N : Ql B.p) * Iwasawa.evalLevel (Oof B c.Ep).subtype θ U hU (MonoidAlgebra.map l y) =
        ∑ j, (l (t j) : Ql B.p) * w j := by
    intro y
    induction y using Iwasawa.Level.induction with
    | single g a =>
      obtain ⟨N, hN, q, hq⟩ := hw (θ g : Ql B.p) (by rw [← Units.val_pow_eq_pow_val, hθ g, Units.val_one])
      refine ⟨N, hN, fun j => a * oW c (q j), ?_, ?_⟩
      · rw [Iwasawa.evalLevel_single]
        show cstQ B.p (N : Ql B.p) * ((a : PadicComplexUltrapower B.p) * cstQ B.p (θ g : Ql B.p)) = _
        rw [mul_left_comm, ← map_mul, hq, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show _ = (a : PadicComplexUltrapower B.p) * cstQ B.p (q j : Ql B.p) * _
        rw [map_mul, mul_assoc]
      · rw [MonoidAlgebra.map_single, Iwasawa.evalLevel_single]
        show (N : Ql B.p) * ((l a : Ql B.p) * (θ g : Ql B.p)) = _
        rw [mul_left_comm, hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl, Subring.coe_mul, mul_assoc, mul_left_comm]
    | add x x' hx hx' =>
      obtain ⟨N, hN, t, h1, h2⟩ := hx
      obtain ⟨N', hN', t', h1', h2'⟩ := hx'
      refine ⟨N * N', mul_ne_zero hN hN', fun j => t j * oW c N' + t' j * oW c N, ?_, ?_⟩
      · rw [map_add, Subring.coe_mul, map_mul, mul_add, mul_right_comm, h1, mul_assoc, h1', Finset.sum_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        show _ = ((t j : PadicComplexUltrapower B.p) * cstQ B.p (N' : Ql B.p) + (t' j : PadicComplexUltrapower B.p) * cstQ B.p (N : Ql B.p)) * _
        ring
      · rw [MonoidAlgebra.map_add, map_add, Subring.coe_mul, mul_add, mul_right_comm, h2, mul_assoc, h2',
          Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, hl, hl, Subring.coe_add, Subring.coe_mul, Subring.coe_mul]
        ring
  obtain ⟨N, hN, t, h1, h2⟩ := key y
  rw [hy, mul_zero] at h1
  have ht := hind t h1.symm
  refine (mul_eq_zero.1 (h2.trans ?_)).resolve_left fun h => hN (Subtype.ext h)
  simp [ht]

end

variable {G1 G2 : Type} [CommGroup G1] [TopologicalSpace G1] [CommGroup G2] [TopologicalSpace G2]

section
variable {A A' R G : Type} [CommRing A] [CommRing A'] [CommRing R] [CommGroup G] [TopologicalSpace G]

theorem evalLevel_mapCoeff [IsFiniteZpModule B.p G] [PComplete B.p A] (ι : A →+* A') (f' : A' →+* R) (θ : G →* Rˣ)
    (U : OpenSubgroup G) (hU : ∀ g ∈ U, θ g = 1) (F : Iwasawa A G →+* R)
    (hA : ∀ a, F (algebraMap A _ a) = f' (ι a)) (hG : ∀ g, F (Iwasawa.of A g) = (θ g : R)) (s : Iwasawa A G) :
    Iwasawa.evalLevel f' θ U hU (Iwasawa.proj U (Iwasawa.mapCoeff G ι s)) = F s := by
  refine (RingHom.congr_fun (ArtinGaloisProofs.F8_zero.ringHom_ext_open (p := B.p) U (F := F)
    (F' := ((Iwasawa.evalLevel f' θ U hU).comp (Iwasawa.proj U).toRingHom).comp (Iwasawa.mapCoeff G ι))
    (fun g hg => by rw [hG, hU g hg, Units.val_one]) (fun a => ?_) fun g => ?_) s).symm
  · rw [hA, RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap]
    show _ = Iwasawa.evalLevel f' θ U hU (Iwasawa.proj U (algebraMap A' _ (ι a)))
    rw [Iwasawa.proj_algebraMap, Iwasawa.evalLevel_single, map_one, Units.val_one, mul_one]
  · rw [hG, RingHom.comp_apply, Iwasawa.mapCoeff_of]
    show _ = Iwasawa.evalLevel f' θ U hU (Iwasawa.proj U (Iwasawa.of A' g))
    rw [Iwasawa.proj_of, Iwasawa.evalLevel_single, map_one, one_mul]

theorem eval_down (ι : A →+* A') (f : A →+* R) (f' : A' →+* R) (hι : ∀ a, f' (ι a) = f a) (θ : G →* Rˣ)
    (U : OpenSubgroup G) (hU : ∀ g ∈ U, θ g = 1) {x b : Iwasawa A' G} {h : Iwasawa A G}
    (hb : x * b = Iwasawa.mapCoeff G ι h) (hx : Iwasawa.evalLevel f' θ U hU (Iwasawa.proj U x) = 0)
    (hne : ∀ F : Iwasawa A G →+* R, (∀ a, F (algebraMap A _ a) = f a) → (∀ g, F (Iwasawa.of A g) = (θ g : R)) →
      F h ≠ 0) : False := by
  let E : Iwasawa A' G →+* R := (Iwasawa.evalLevel f' θ U hU).comp (Iwasawa.proj U).toRingHom
  refine hne (E.comp (Iwasawa.mapCoeff G ι)) (fun a => ?_) (fun g => ?_) ?_
  · rw [RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap]
    show Iwasawa.evalLevel f' θ U hU (Iwasawa.proj U (algebraMap A' _ (ι a))) = _
    rw [Iwasawa.proj_algebraMap, Iwasawa.evalLevel_single, map_one, Units.val_one, mul_one, hι]
  · rw [RingHom.comp_apply, Iwasawa.mapCoeff_of]
    show Iwasawa.evalLevel f' θ U hU (Iwasawa.proj U (Iwasawa.of A' g)) = _
    rw [Iwasawa.proj_of, Iwasawa.evalLevel_single, map_one, one_mul]
  · rw [RingHom.comp_apply, ← hb, map_mul, show E x = 0 from hx, zero_mul]

end

theorem exists_eval_ne (hO : CoefficientRingProperties) (hd : FinOrderCharsZariskiDense) {c : Coef B} {d1 d2 d : ℕ}
    (e1 : G1 ≃ₜ* Multiplicative (Fin d1 → ℤ_[B.p])) (e2 : G2 ≃ₜ* Multiplicative (Fin d2 → ℤ_[B.p]))
    (e : (G1 × G2) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p])) {ι : Type} (δ : ι → G2 →* (Ql B.p)ˣ)
    (hδ : ∀ i, IsOfFinOrder (δ i))
    (hdense : ∀ h : Iwasawa c.O G2, (∀ i (f : Iwasawa c.O G2 →+* Ql B.p),
      (∀ o : c.O, f (algebraMap c.O _ o) = o) → (∀ g, f (Iwasawa.of c.O g) = δ i g) → f h = 0) → h = 0)
    {s : Iwasawa c.WW (G1 × G2)} (hs : s ≠ 0) :
    ∃ (i : ι) (μ : G1 →* (Ql B.p)ˣ), IsOfFinOrder μ ∧ ∀ F : Iwasawa c.WW (G1 × G2) →+* PadicComplexUltrapower B.p,
      (∀ a : c.WW, F (algebraMap c.WW _ a) = a) →
      (∀ g, F (Iwasawa.of c.WW g) = cstQ B.p (pr μ (δ i) g : Ql B.p)) → F s ≠ 0 := by
  classical
  obtain ⟨c2, hle, htot⟩ := exists_tot c
  have hleW := (hO B c).2 c2 hle
  obtain ⟨hpc, -, hpW⟩ := pcO hO c
  obtain ⟨hpc2, -, hpW2⟩ := pcO hO c2
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  let s2 := Iwasawa.mapCoeff (G1 × G2) (wittVectorRingInclusion hleW) s
  have hs2 : s2 ≠ 0 := fun h => hs (Iwasawa.mapCoeff_injective (wittVectorRingInclusion_inj hleW) (h.trans (map_zero _).symm))
  obtain ⟨U, q, hq⟩ := exists_coeff_ne hs2
  obtain ⟨l, hla, hl⟩ := exists_functional hO c2 hq
  let x2 := mapAdd l s2
  have hx2 : x2 ≠ 0 := fun h => hla (by
    have := congrArg (fun z => (Iwasawa.proj U z).coeff q) h
    simpa [x2, proj_mapAdd] using this)
  have : CharZero c.O := ⟨fun a b h => by simpa using congrArg Subtype.val h⟩
  have : CharZero c2.O := ⟨fun a b h => by simpa using congrArg Subtype.val h⟩
  have : IsDomain (Iwasawa c2.O (G1 × G2)) := (Iwasawa.coords c2.O e).toRingEquiv.toMulEquiv.isDomain _
  obtain ⟨h, hh, b, hb⟩ := ArtinGaloisProofs.F8_zero.exists_mul_eq (Iwasawa.mapCoeff (G1 × G2) (Coef.inc hle))
    (finite_mapCoeff e (inc_finite hO hle)) x2 hx2
  obtain ⟨h', hh', hspec⟩ := exists_spec_ne hO hd e1 e2 e (x := h) fun h0 => hh (by rw [h0, map_zero])
  by_contra hc
  refine hh' (hdense h' fun i f hfA hfG => by_contra fun hf0 => hc ?_)
  obtain ⟨μ, hμ, hμh⟩ := hspec (δ i) (hδ i) f hfA hfG hf0
  refine ⟨i, μ, hμ, fun F hFA hFG hFs => ?_⟩
  let θ := pr μ (δ i)
  have hθ : IsOfFinOrder θ := isOfFinOrder_prod_character hμ (hδ i)
  obtain ⟨M, hM, hθM⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  let θ' : (G1 × G2) →* (PadicComplexUltrapower B.p)ˣ := (Units.map (cstQ B.p).toMonoidHom).comp θ
  let U0 : OpenSubgroup (G1 × G2) := ArtinGaloisProofs.F8_zero.kerOpenSubgroup θ (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e hM θ hθM)
  have hU : ∀ g ∈ U0, θ g = 1 := fun g hg => hg
  have hU' : ∀ g ∈ U0, θ' g = 1 := fun g hg => by
    show Units.map _ (θ g) = 1
    rw [hU g hg, map_one]
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem (p := B.p) U0
  obtain ⟨I, w, hw, hind⟩ := htot n
  have hz : Iwasawa.evalLevel (ArtinGalois.Fam.WW (Oof B c2.Ep)).subtype θ' U0 hU' (Iwasawa.proj U0 s2) = 0 := by
    rw [evalLevel_mapCoeff (wittVectorRingInclusion hleW) (ArtinGalois.Fam.WW (Oof B c2.Ep)).subtype θ' U0 hU' F
      (fun a => (hFA a).trans (sub_coe _ _ hleW a).symm) (fun g => (hFG g).trans (units_coe _ θ g).symm) s, hFs]
  have hz2 := eval_map_eq_zero w hw hind l hl θ
    (fun g => by rw [← map_pow]; exact hU _ (hn g)) U0 hU hU' _ hz
  rw [← proj_mapAdd] at hz2
  refine eval_down (Coef.inc hle) (Oof B c.Ep).subtype (Oof B c2.Ep).subtype (fun _ => rfl) θ U0 hU hb hz2
    (fun F' hA hG => hμh F' hA hG)

end ArtinGaloisProofs.SliceExistenceAndDensity
