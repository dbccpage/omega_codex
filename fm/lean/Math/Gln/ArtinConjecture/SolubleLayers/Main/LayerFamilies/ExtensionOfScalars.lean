import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryPointsComparison.ContinuousPoints
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)

namespace CompletedScalarExtension
section
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {Bz : Z.Base p} {K K' : LimitField p} {T A A' O W : Type} [CommRing T] [CommRing A] [CommRing A'] [CommRing O] [CommRing W]
  {X : Z.Family Bz K A} {X' : Z.Family Bz K' A'} {κ : W →+* A} {κ' : W →+* A'} {ν : W →+* Ultra ℂ_[p]} {q : O →+* Qp p} {oW : O →+* W} {oT : O →+* T} {t : T →+* A}
  {D : D.Fields p} {Y : ArtinSoluble.D.Data D} {𝒞 : Z.Coeffs Bz} {j : A' →+* A}

variable (κ q oW oT t Y) in
structure Link' where
  e : T ≃+* Y.𝕋
  eW : A ≃+* Y.𝕋W
  eO : O ≃+* Y.O
  toW : ∀ a, eW (t a) = algebraMap _ _ (e a)
  ofO : ∀ o, e (oT o) = algebraMap _ _ (eO o)
  algebraMapIntegersEquivEq : ∀ o, algebraMap _ (Qp p) (eO o) = q o
  comm : ∀ o, t (oT o) = κ (oW o)

theorem consts' (k : Link' κ q oW oT t Y) (hX' : Consts X' κ' ν) (E : Emb ν q oW 𝒞) {b a} (h : X'.IsConst 𝒞 b a) :
    a ∈ Subring.closure (Set.range 𝒞.bd.j ∪ Set.range fun a : Y.O => algebraMap (Qp p) 𝒞.C (algebraMap _ _ a)) := by
  obtain ⟨w, -, e⟩ := hX'.iff.1 h
  obtain ⟨o, -, g⟩ := E.gen
  exact Subring.closure_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨k.eO o, by rw [k.algebraMapIntegersEquivEq, E.ofO]⟩)))
    (g.le ⟨w, 𝒞.emb.injective ((E.emb w).trans e)⟩)

theorem isLin_comp' (hX : Consts X κ ν) (hX' : Consts X' κ' ν) (lj : IsLocalHom j) (hj : ∀ w, j (κ' w) = κ w) {J : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J]
    {y : A → J} (h : X.IsLin 𝒞 y) : X'.IsLin 𝒞 fun a => y (j a) := by
  have := X.isLocalRing; have := X'.isLocalRing
  refine ⟨h.finite, fun a b => by rw [j.map_add, h.add], fun a b x hx => ?_,
    fun r hr => (h.cont r hr).imp fun n hn a ha => hn _ (CompletedScalarExtension.map_mem_pow j lj ha)⟩
  obtain ⟨w, rfl, e⟩ := hX'.iff.1 hx
  rw [j.map_mul]; exact h.smul _ _ x (hX.iff.2 ⟨w, (hj w).symm, e⟩)

theorem null' (k : Link' κ q oW oT t Y) (X : Z.Family Bz K A) (X' : Z.Family Bz K' A') (lj : IsLocalHom j) {e : ℕ → A'} {f : ℕ → T} (hj : ∀ i, j (e i) = t (f i))
    (h : ∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @maximalIdeal _ _ X'.isLocalRing ^ n) (n : ℕ) : ∀ᶠ i in atTop, k.e (f i) ∈ maximalIdeal Y.𝕋 ^ n := by
  have := X.isLocalRing; have := X'.isLocalRing
  obtain ⟨m, hm⟩ := CA.chevalley (fun m : ℕ => (IsLocalRing.maximalIdeal Y.𝕋W ^ m).comap (algebraMap Y.𝕋 _))
    (Antitone.directed_ge fun _ _ h => Ideal.comap_mono (Ideal.pow_le_pow_right h)) (by
      rw [← Ideal.comap_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top']
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)) n
  refine (h m).mono fun i hi => hm ?_
  rw [Ideal.mem_comap, ← k.toW, ← hj]
  exact CompletedScalarExtension.map_mem_pow k.eW.toRingHom (.of_surjective _ k.eW.surjective) (CompletedScalarExtension.map_mem_pow j lj hi)

variable [IsLocalRing T] [IsLocalRing A] (k : Link' κ q oW oT t Y) (hX : Consts X κ ν) (E : Emb ν q oW 𝒞) (sc : CA.IsScalars oT oW t κ)
include hX E sc

theorem lin' (y : Y.𝕋 →ₗ[Y.O] Qp p) (h : Z.ZetaCocycleBoundary.Cont y) : ∃ y' : A → 𝒞.C, (∀ a, y' (t a) = algebraMap _ _ (y (k.e a))) ∧ X.IsLin 𝒞 y' := by
  have := 𝒞.bd.complete
  have : IsUltrametricDist 𝒞.C := .of_normedAlgebra (Qp p)
  let _ : NontriviallyNormedField 𝒞.C := ⟨(NormedField.exists_one_lt_norm (Qp p)).elim fun x h => ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩⟩
  obtain ⟨z, z1, z2⟩ := sc.exists_lin k.comm E.ι E.norm (.mk' (fun a => algebraMap _ 𝒞.C (y (k.e a))) (by simp))
    (fun s a => by
      rw [AddMonoidHom.mk'_apply, map_mul, k.ofO, ← Algebra.smul_def, map_smul, Algebra.smul_def, map_mul, k.algebraMapIntegersEquivEq, E.ofO])
    (((continuous_algebraMap (Qp p) 𝒞.C).tendsto' 0 0 (map_zero _)).comp
      (CA.tendsto_adicZero.2 fun r hr => (h r hr).imp fun n hn a ha => hn _ (CompletedScalarExtension.map_mem_pow k.e.toRingHom (.of_surjective _ k.e.surjective) ha)))
  exact ⟨z, z1, E.isLin hX z.map_add z2⟩

theorem hom' (R : Type) [NormedCommRing R] [NormedAlgebra 𝒞.C R] [Module.Finite 𝒞.C R] (x : Y.𝕋 →+* R) (h : Z.ZetaCocycleBoundary.Cont x)
    (hO : ∀ a : Y.O, x (algebraMap _ _ a) = algebraMap 𝒞.C R (algebraMap (Qp p) _ (algebraMap _ _ a))) :
    ∃ y : A →+* R, (∀ a, y (t a) = x (k.e a)) ∧ X.IsLin 𝒞 y := by
  have := 𝒞.bd.complete
  have : IsUltrametricDist 𝒞.C := .of_normedAlgebra (Qp p)
  let _ : NontriviallyNormedField 𝒞.C := ⟨(NormedField.exists_one_lt_norm (Qp p)).elim fun x h => ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩⟩
  obtain ⟨z, z1, z2⟩ := sc.exists_hom k.comm E.ι E.norm (x.comp k.e.toRingHom) (fun s => by simp [k.ofO, hO, k.algebraMapIntegersEquivEq, E.ofO])
    (CA.tendsto_adicZero.2 fun r hr => (h r hr).imp fun n hn a ha => hn _ (CompletedScalarExtension.map_mem_pow k.e.toRingHom (.of_surjective _ k.e.surjective) ha))
  exact ⟨z, z1, E.isLin hX z.map_add z2⟩

theorem big' [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] [PComplete p W] (_ : IsDomain A) (hν : Function.Injective ν) {H : Type} [CommGroup H] [TopologicalSpace H]
    (b : H ≃ₜ* Multiplicative (Fin Y.n → ℤ_[p])) (sW : Iwasawa W H →+* A) (inj : Function.Injective sW) (fin : sW.Finite) (hκ : ∀ w, sW (algebraMap _ _ w) = κ w)
    (hb : ∀ i, ∃ a, Y.wt (1 + .X i) = k.e a ∧ t a = sW (Iwasawa.of _ (b.symm (.ofAdd (Pi.single i 1)))))
    (hw : ∀ i, ∃ g, Y.axis (Y.wt (1 + .X i)) = Iwasawa.of _ g) : Nonempty (ArtinSoluble.D.Big Y 𝒞.bd) := by
  obtain ⟨o, o1, o2⟩ := E.gen
  obtain ⟨e, he⟩ : ∃ e : W ≃+* E.ι.range, ∀ w, (e w).1 = E.ι w := ⟨.ofBijective E.ι.rangeRestrict
    ⟨fun x y h => hν (by rw [← E.emb, ← E.emb]; exact congrArg (𝒞.emb ·.1) h), E.ι.rangeRestrict_surjective⟩, fun _ => rfl⟩
  generalize E.ι.range = V at *
  have := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have := CA.isCNL_of_surjective_of_nontrivial e.toRingHom e.surjective
  obtain ⟨v, v1, v2⟩ : ∃ v : Iwasawa W H ≃+* MvPowerSeries (Fin Y.n) V, (∀ w, v (algebraMap _ _ w) = .C (e w)) ∧
      ∀ i, v (Iwasawa.of _ (b.symm (.ofAdd (Pi.single i 1)))) = 1 + .X i :=
    ⟨(Iwasawa.coords W b).toRingEquiv.trans (.ofRingHom (MvPowerSeries.map e.toRingHom) (MvPowerSeries.map e.symm.toRingHom)
      (by ext; simp) (by ext; simp)), fun w => by simp [MvPowerSeries.algebraMap_apply], fun i => by simp⟩
  obtain ⟨s, s1, s2, hs⟩ : ∃ s : _ →+* Y.𝕋W, Function.Injective s ∧ s.Finite ∧ ∀ x, s (v x) = k.eW (sW x) :=
    ⟨k.eW.toRingHom.comp (sW.comp v.symm.toRingHom), k.eW.injective.comp (inj.comp v.symm.injective),
      k.eW.finite.comp (fin.comp v.symm.finite), by simp⟩
  have sC : ∀ w, s (.C (e w)) = k.eW (κ w) := fun w => by rw [← v1, hs, hκ]
  refine ⟨⟨V, ⟨{_}, fun _ h => Finset.mem_singleton.1 h ▸ o1, by rwa [Finset.coe_singleton]⟩, Y.n, s, s1, s2, k.eW.surjective.forall.2 fun a => ?_⟩, k.eW.symm.injective.isDomain,
    k.eO.surjective.forall.2 fun a => ⟨e (oW a), ?_, .trans ?_ (sC _).symm⟩, .refl _, fun i => ?_, fun x _ => ?_, fun q hq j i => ?_⟩
  · obtain ⟨w, h⟩ := show ∃ w, ¬ IsUnit (a - κ w) from hX.pt.elim fun x e => ⟨x a, fun h => (h.map x).ne_zero (by rw [x.map_sub, e.2, sub_self])⟩
    exact ⟨e w, by rwa [sC, ← k.eW.map_sub, isUnit_map_iff]⟩
  · rw [k.algebraMapIntegersEquivEq, ← E.ofO]; exact he _
  · rw [← k.ofO, ← k.toW, k.comm]
  · have : s (1 + .X i) = algebraMap Y.𝕋 _ (Y.wt (1 + .X i)) := (hb i).elim fun a h => by rw [h.1, ← v2, hs, ← k.toW, h.2]
    simpa using this
  · obtain ⟨y, y1, y2⟩ := hom' k hX E sc 𝒞.C ((algebraMap (Qp p) _).comp x.toRingHom) (by simpa [Z.ZetaCocycleBoundary.Cont] using Z.ZetaCocycleBoundary.cont_pt x) (by simp)
    refine ⟨y.comp k.eW.symm.toRingHom, e.surjective.forall.2 fun w => ?_, k.e.surjective.forall.2 fun a => by simp [← k.toW, y1]⟩
    simpa [sC, he] using y2.smul 1 _ _ (hX.iff.2 ⟨w, rfl, (E.emb w).symm⟩)
  · obtain ⟨f, ⟨n, hn⟩, hf⟩ := hq.1 j
    obtain ⟨g, hg⟩ := hw i
    exact ⟨n, by simpa [← hg, hf] using hn g⟩

end

def link {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G : Ground Δ c} {D : D.Fields B.p} {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam) :
    Link' (cst G) (Subring.subtype _) (ArtinGalois.Fam.oW c) ((algebraMap (WeightDiamondIwasawaAlgebra G.D c) G.fam.TT).comp (algebraMap c.O _)) G.fam.toW Y :=
  ⟨k.e, k.eW, k.eO, k.toW, k.ofO, k.algebraMapIntegersEquiv, toW_algebraMap_const⟩

end CompletedScalarExtension

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
variable (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) (𝒞 : Z.Coeffs Bz) {D : D.Fields B.p} {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam)
  (hX : X.IsClassicalPointFamily G.fam) (hX' : X'.IsClassicalPointFamily G'.fam) {f : G'.fam.TT →+* G.fam.TT} {j : G'.fam.HeckeRingScalarExtension →+* G.fam.HeckeRingScalarExtension} (hj : IsLinearExtensionOverW G G' f j)
include hF hM

include k hX' in
theorem consts {b a} (h : X'.IsConst 𝒞 b a) :
    a ∈ Subring.closure (Set.range 𝒞.bd.j ∪ Set.range fun a : Y.O => algebraMap (Qp B.p) 𝒞.C (algebraMap _ _ a)) := 
  (CompletedScalarExtension.exists_emb hM hX' 𝒞).elim fun E => CompletedScalarExtension.consts' (CompletedScalarExtension.link k) (CompletedScalarExtension.consts hX') E h

include hX

include hX' hj in
theorem isLin_comp {J : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J] {y : G.fam.HeckeRingScalarExtension → J} (h : X.IsLin 𝒞 y) :
    X'.IsLin 𝒞 fun a => y (j a) := CompletedScalarExtension.isLin_comp' (CompletedScalarExtension.consts hX) (CompletedScalarExtension.consts hX') (CompletedScalarExtension.isLocalHom hX X' hj) hj.const h

include hX' hj in
theorem null {e : ℕ → G'.fam.TT} (h : ∀ n : ℕ, ∀ᶠ i in atTop, G'.fam.toW (e i) ∈ @IsLocalRing.maximalIdeal _ _ X'.isLocalRing ^ n) (n : ℕ) :
    ∀ᶠ i in atTop, k.e (f (e i)) ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ n := CompletedScalarExtension.null' (CompletedScalarExtension.link k) X X' (CompletedScalarExtension.isLocalHom hX X' hj) (fun i => hj.toW (e i)) h n

theorem lin (y : Y.𝕋 →ₗ[Y.O] Qp B.p) (h : Z.ZetaCocycleBoundary.Cont y) :
    ∃ y' : G.fam.HeckeRingScalarExtension → 𝒞.C, (∀ a, y' (G.fam.toW a) = algebraMap _ _ (y (k.e a))) ∧ X.IsLin 𝒞 y' := by
  obtain ⟨E⟩ := CompletedScalarExtension.exists_emb hM hX 𝒞
  have := X.isLocalRing; have := k.e.symm.isLocalRing
  exact CompletedScalarExtension.lin' (CompletedScalarExtension.link k) (CompletedScalarExtension.consts hX) E (CompletedScalarExtension.isScalars hF hM k) y h

theorem hom (R : Type) [NormedCommRing R] [NormedAlgebra 𝒞.C R] [Module.Finite 𝒞.C R] (x : Y.𝕋 →+* R) (h : Z.ZetaCocycleBoundary.Cont x)
    (hO : ∀ a : Y.O, x (algebraMap _ _ a) = algebraMap 𝒞.C R (algebraMap (Qp B.p) _ (algebraMap _ _ a))) :
    ∃ y : G.fam.HeckeRingScalarExtension →+* R, (∀ a, y (G.fam.toW a) = x (k.e a)) ∧ X.IsLin 𝒞 y := by
  obtain ⟨E⟩ := CompletedScalarExtension.exists_emb hM hX 𝒞
  have := X.isLocalRing; have := k.e.symm.isLocalRing
  exact CompletedScalarExtension.hom' (CompletedScalarExtension.link k) (CompletedScalarExtension.consts hX) E (CompletedScalarExtension.isScalars hF hM k) R x h hO

include k in
theorem big (hw : IsWeightDiamondCoordinates G Y.toRings k.e) : Nonempty (ArtinSoluble.D.Big Y 𝒞.bd) := by
  obtain ⟨E⟩ := CompletedScalarExtension.exists_emb hM hX 𝒞
  have := X.isLocalRing; have := k.e.symm.isLocalRing
  obtain ⟨⟨_, _, -, -, -, -, _, _, _, -⟩, -⟩ := hM.rings B c
  obtain ⟨-, _⟩ := CompletedScalarExtension.pComplete hM c
  obtain ⟨b, hb⟩ := hw.vars
  have := CompletedScalarExtension.finite hF hM G
  have : IsDomain (WeightDiamondIwasawaAlgebra G.D c) := G.fam.inj.isDomain
  have : IsDomain (MvPowerSeries (Fin Y.n) c.WW) := NoZeroDivisors.to_isDomain _
  have : IsDomain (SrW G.D c) := (Iwasawa.coords c.WW b).toMulEquiv.isDomain
  have inj : Function.Injective G.fam.sW := CA.includeRight_injective_of_finite (O := WeightDiamondIwasawaAlgebra G.D c) (T := G.fam.TT) (W := SrW G.D c)
    (fun x y e => G.fam.inj (IsFractionRing.injective G.fam.A (FractionRing G.fam.A) (congrArg Subtype.val e)))
    (Iwasawa.mapCoeff_injective (f := ArtinGalois.Fam.oW c) fun x y h => Subring.subtype_injective _ ((ArtinGalois.Fam.cstQ B.p).injective (by simp only [← CompletedScalarExtension.subtype_oW_eq_cstQ, h])))
  exact CompletedScalarExtension.big' (CompletedScalarExtension.link k) (CompletedScalarExtension.consts hX) E (CompletedScalarExtension.isScalars hF hM k) (hF.f8_0 _ _ _ _ _ G.fam).1 (Subring.subtype_injective _) b G.fam.sW inj
    (CA.includeRight_finite (O := WeightDiamondIwasawaAlgebra G.D c) (T := G.fam.TT) (W := SrW G.D c)) (fun _ => rfl)
    (fun i => ⟨_, hb i, (CompletedScalarExtension.toW_algebraMap _).trans (congrArg G.fam.sW (Iwasawa.mapCoeff_of _ _))⟩) hw.axis

end ArtinSoluble.Main.LayerFamilies
