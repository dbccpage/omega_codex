import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.ScalarExtension
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryPointsComparison.ContinuousPoints
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter IsLocalRing Iwasawa
open ArtinGalois.Fam (Coef WeightDiamondIwasawaAlgebra SrW WeightGroup Dg oW)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {D : D.Fields B.p}

variable (G) in
structure IsWeightDiamondCoordinates (Y : ArtinSoluble.D.Rings D) (e : G.fam.TT ≃+* Y.𝕋) : Prop where
  vars : ∃ b : WeightGroup G.D × Dg G.D ≃ₜ* Multiplicative (Fin Y.n → ℤ_[B.p]),
    ∀ i, Y.wt (1 + .X i) = e (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (of c.O (b.symm (.ofAdd (Pi.single i 1)))))
  axis : ∀ i, ∃ g, Y.axis (Y.wt (1 + .X i)) = of _ g

theorem isWeightDiamondCoordinates_rings (M : G.Model Bz) {τ r} (H : BoundaryDataConstruction.Hyp Δ.d10 M.S Bz τ) (hr : BoundaryDataConstruction.IsReg Δ.d10 r) (fin) {n}
    (b : WeightGroup G.D × Dg G.D ≃ₜ* Multiplicative (Fin n → ℤ_[B.p])) : IsWeightDiamondCoordinates G (CrystallineBoundaryPoints.rings M H hr fin b) M.e.symm := by
  have e : ∀ i, CrystallineBoundaryPoints.toS M b (1 + .X i) = of c.O (b.symm (.ofAdd (Pi.single i 1))) := fun i => by
    rw [← coords_of_basis b i]; simp [CrystallineBoundaryPoints.toS, -coords_of_basis]
  refine ⟨⟨b, fun i => congrArg (CrystallineBoundaryPoints.ofS M) (e i)⟩, fun (i : Fin n) => ?_⟩
  change ∃ g, M.Y.axis (M.e.symm (algebraMap _ _ (CrystallineBoundaryPoints.toS M b (1 + .X i)))) = of _ g
  obtain ⟨x, hx⟩ : ∃ x, CrystallineBoundaryPoints.toS M b (1 + .X i) = of c.O x := ⟨_, e i⟩
  obtain ⟨g, hg⟩ : ∃ g, M.toAxisHom g = G.axis.j x.1 := ⟨.ofAdd fun i => (G.axis.j x.1).toAdd (Fin.cast M.fits.d i),
    Multiplicative.toAdd.injective (funext fun i => M.toWax_apply _ (Fin.cast M.fits.d.symm i))⟩
  refine ⟨g, mapCoeff_injective (f := M.eO.toRingHom) M.eO.injective (push_injective (p := B.p) (φ := M.toAxisHom) (fun x y h => ?_) ?_)⟩
  · exact Multiplicative.toAdd.injective (funext fun i => by rw [← M.toWax_apply, h, M.toWax_apply])
  · refine (M.axis _).trans ((congrArg G.axis.α (M.e.apply_symm_apply _)).trans ((G.axis.αS _).trans ?_))
    simp [hx, hg, ArtinGalois.Fam.iwasawaAlgebraMap]; try rfl

namespace CompletedScalarExtension

theorem ramified {A W : Type} [CommRing A] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (f : A →+* W) (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : A)}) A] (p0 : (p : W) ≠ 0) (p1 : (p : W) ∈ maximalIdeal W) (res : ∀ w, ∃ a, w - f a ∈ maximalIdeal W)
    {ϖ : W} (hϖ : Irreducible ϖ) : f.Finite ∧ Subring.closure (Set.range f ∪ {ϖ}) = ⊤ := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible p0 hϖ
  have fin := CA.finite_of_radical (Ideal.span {(p : A)}) f (by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 ((Ideal.span_singleton_le_iff_mem _).2 p1))
      (hϖ.maximalIdeal_eq.trans_le ((Ideal.span_singleton_le_iff_mem _).2 ⟨n, Ideal.mem_span_singleton.2 hn.dvd⟩)))
    (residue_surjective.forall.2 fun w => (res w).imp fun a h => (Ideal.Quotient.eq.2 h).symm)
  refine ⟨fin, eq_top_iff.2 fun w _ => ?_⟩
  algebraize [f]
  refine Algebra.mem_adjoin_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot (N := (Algebra.adjoin A {ϖ}).toSubmodule) Module.Finite.fg_top
    (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (fun w _ => ?_) (Submodule.mem_top (x := w)))
  obtain ⟨a, ha, d⟩ : ∃ a ∈ Algebra.adjoin A {ϖ}, ϖ ^ n ∣ w - a := by
    clear hn
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, x, e⟩ := ih
      obtain ⟨b, hb⟩ := res x
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hϖ.maximalIdeal_eq.le hb)
      exact ⟨a + f b * ϖ ^ n, add_mem ha (mul_mem (Subalgebra.algebraMap_mem _ b) (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)), y,
        by linear_combination e + ϖ ^ n * hy⟩
  obtain ⟨x, e⟩ := hn.dvd.trans d
  exact Submodule.mem_sup.2 ⟨a, ha, (p : A) • x, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial, by simp [Algebra.smul_def, ← e]⟩

theorem tensor_gen {O T W : Type} [CommRing O] [CommRing T] [CommRing W] [Algebra O T] [Algebra O W] (A : Subring (TensorProduct O T W))
    (h : ∀ x, x ⊗ₜ 1 ∈ A) (h' : ∀ x, 1 ⊗ₜ x ∈ A) (u) : u ∈ A :=
  u.induction_on (zero_mem _) (fun x y => by simpa using mul_mem (h x) (h' y)) fun _ _ => add_mem

variable (G) in
def cst : c.WW →+* G.fam.HeckeRingScalarExtension := G.fam.sW.comp (algebraMap _ _)

theorem toW_algebraMap (s : WeightDiamondIwasawaAlgebra G.D c) : G.fam.toW (algebraMap _ _ s) = G.fam.sW (mapCoeff _ (oW c) s) :=
  Algebra.TensorProduct.tmul_one_eq_one_tmul (A := G.fam.TT) (B := SrW G.D c) s

theorem toW_algebraMap_const (o : c.O) : G.fam.toW (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (algebraMap _ _ o)) = cst G (oW c o) := 
  (toW_algebraMap _).trans (congrArg G.fam.sW (mapCoeff_algebraMap _ o))

theorem pt_cst (hX : X.IsClassicalPointFamily G.fam) {x} (h : x ∈ X.pts) (w) : x (cst G w) = w.1 := let ⟨_, _, _, e⟩ := hX.pts.le h; e.2 w

theorem exists_aug {O W T A H H' : Type} [CommRing O] [CommRing W] [CommRing T] [CommRing A] [CommGroup H] [TopologicalSpace H] [CommGroup H'] [TopologicalSpace H']
    (i : O →+* W) (t : T →+* A) (s : Iwasawa W H' →+* A) (α : T →+* Iwasawa O H) (β : A →+* Iwasawa W H) (h : ∀ a, β (t a) = mapCoeff _ i (α a))
    {j : H' →* H} {cj} (h' : ∀ a, β (s a) = ArtinGalois.Fam.iwasawaAlgebraMap (.id _) j cj a) {Q U : Type} [CommRing Q] [CommRing U] (q : O →+* Q) (v : W →+* U) (f : Q →+* U)
    (e : ∀ o, v (i o) = f (q o)) : ∃ x : A →+* W, ((∀ a, v.comp x (t a) = f ((q.comp (aug O H).toRingHom).comp α a)) ∧
      ∀ w, v.comp x (s (algebraMap _ _ w)) = v w) ∧ ∀ w, x (s.comp (algebraMap _ _) w) = w :=
  ⟨(aug W H).toRingHom.comp β, by simp [h, h', ArtinGalois.Fam.iwasawaAlgebraMap, e]⟩

theorem subtype_oW_eq_cstQ (o : c.O) : Subring.subtype _ (oW c o) = ArtinGalois.Fam.cstQ B.p (Subring.subtype _ o) := by
  have : ∀ {Q U : Type} [Ring Q] [Ring U] (f : Q →+* U) (A : Subring Q) (W : Subring U) h o, W.subtype ((f.comp A.subtype).codRestrict W h o) = f (A.subtype o) :=
    fun _ _ _ _ _ => rfl
  unfold oW; exact this _ _ _ _ o

theorem seed_cl (G : Ground Δ c) : ∃ χ, G.fam.Cl χ (((Subring.subtype _).comp (aug c.O G.A.Wax).toRingHom).comp G.axis.α) :=
  (G.axis.cl 1 ((Subring.subtype _).comp (aug c.O _).toRingHom) _ .one ⟨by simp, by simp⟩ G.seed.2.2.2).imp fun _ h => h.2.2.1

set_option maxHeartbeats 600000 in
theorem exists_pt (hX : X.IsClassicalPointFamily G.fam) : ∃ x : G.fam.HeckeRingScalarExtension →+* c.WW, (Subring.subtype _).comp x ∈ X.pts ∧ ∀ w, x (cst G w) = w := by
  obtain ⟨χ, h⟩ := seed_cl G
  have := exists_aug (oW c) G.fam.toW G.fam.sW G.axis.α G.axis.αW G.axis.αWT G.axis.αWS (Subring.subtype _) (Subring.subtype _) (ArtinGalois.Fam.cstQ B.p) subtype_oW_eq_cstQ
  obtain ⟨x, h1, h2⟩ := this
  refine ⟨x, hX.pts.ge ⟨χ, _, h, ?_⟩, ?_⟩
  · refine ⟨h1.1, fun w => ?_⟩
    exact (h1.2 w).trans (Subring.subtype_apply w)
  · exact h2

structure Consts {p : ℕ} [Fact p.Prime] {Bz : Z.Base p} {K} {A W : Type} [CommRing A] [CommRing W] (X : Z.Family Bz K A) (s : W →+* A)
    (v : W →+* Ultra ℂ_[p]) : Prop where
  val : ∀ x ∈ X.pts, ∀ w, x (s w) = v w
  pt : ∃ x : A →+* W, v.comp x ∈ X.pts ∧ ∀ w, x (s w) = w

theorem consts (hX : X.IsClassicalPointFamily G.fam) : Consts X (cst G) (Subring.subtype _) := ⟨fun _ => pt_cst hX, exists_pt hX⟩

theorem isLocalHom (hX : X.IsClassicalPointFamily G.fam) (X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension) {f j} (hj : IsLinearExtensionOverW G G' f j) : IsLocalHom j := by
  obtain ⟨x, -, e⟩ := exists_pt hX
  have := X'.isLocalRing
  have : IsLocalHom (x.comp j) := .of_surjective _ fun w => ⟨_, (congrArg x (hj.const w)).trans (e w)⟩
  exact isLocalHom_of_comp j x

theorem map_mem_pow {A A' : Type} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A'] (f : A →+* A') (hf : IsLocalHom f) {n : ℕ} {a}
    (h : a ∈ maximalIdeal A ^ n) : f a ∈ maximalIdeal A' ^ n := Ideal.le_comap_pow f n (by rwa [maximalIdeal_comap])

theorem pComplete' {p : ℕ} [Fact p.Prime] {O W : Type} [CommRing O] [CommRing W] [IsLocalRing O] [IsLocalRing W] [IsAdicComplete (maximalIdeal O) O]
    [IsAdicComplete (maximalIdeal W) W] (q : O →+* Qp p) (i : O →+* W) (u : ∀ o, IsUnit o ↔ ‖q o‖ = 1) (m : (maximalIdeal O).map i = maximalIdeal W) :
    PComplete p O ∧ PComplete p W := by
  have : (p : O) ∈ maximalIdeal O := fun h => (Padic.norm_p_lt_one (p := p)).ne (by
    rw [← norm_algebraMap' (Qp p), map_natCast, ← map_natCast q]; exact (u _).1 h)
  exact ⟨.of_mem _ this, .of_mem (maximalIdeal _) (map_natCast i p ▸ m.le (Ideal.mem_map_of_mem _ this))⟩

theorem pComplete (hM : AuxiliaryFamilyStatements) (c : Coef B) : PComplete B.p c.O ∧ PComplete B.p c.WW := by
  obtain ⟨⟨_, _, _, -, u, -, _, _, _, m, -⟩, -⟩ := hM.rings B c
  exact pComplete' (Subring.subtype _) (oW c) u m

section
variable {p : ℕ} [Fact p.Prime] {Bz : Z.Base p} {K : LimitField p} {A O W : Type} [CommRing A] [CommRing O] [CommRing W] {X : Z.Family Bz K A} {s : W →+* A}
  {v : W →+* Ultra ℂ_[p]} {q : O →+* Qp p} {i : O →+* W}

theorem Consts.iff (hX : Consts X s v) {𝒞 : Z.Coeffs Bz} {b a} : X.IsConst 𝒞 b a ↔ ∃ w, s w = b ∧ v w = 𝒞.emb a := by
  obtain ⟨x, hx, -⟩ := hX.pt
  refine ⟨fun h => ⟨x b, sub_eq_zero.1 (X.dense _ fun y hy => ?_), h _ hx⟩, fun ⟨w, e, e'⟩ y hy => by rw [← e, hX.val y hy, e']⟩
  rw [y.map_sub, hX.val y hy, h y hy, sub_eq_zero]; exact h _ hx

variable (v q i) in
structure Emb (𝒞 : Z.Coeffs Bz) where
  ι : W →+* 𝒞.C
  emb : ∀ w, 𝒞.emb (ι w) = v w
  norm : ∀ w, ‖ι w‖ ≤ 1
  ofO : ∀ o, ι (i o) = algebraMap (Qp p) _ (q o)
  gen : ∃ o, 𝒞.bd.j.IsIntegralElem (ι (i o)) ∧ ι.range = Subring.closure (Set.range 𝒞.bd.j ∪ {ι (i o)})

theorem Consts.emb [IsDomain O] [IsDomain W] [IsDiscreteValuationRing O] [IsDiscreteValuationRing W] [PComplete p W] (hX : Consts X s v) (𝒞 : Z.Coeffs Bz)
    (m : (maximalIdeal O).map i = maximalIdeal W) (u : ∀ w, IsUnit w ↔ ‖v w‖ = 1) (hq : ∀ o, 𝒞.emb (algebraMap _ _ (q o)) = v (i o))
    (f : _ →+* W) (hf : ∀ a, v (f a) = 𝒞.emb (𝒞.bd.j a)) : Nonempty (Emb v q i 𝒞) := by
  have := v.charZero
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨fin, gen⟩ := ramified f p (NeZero.ne _) (PComplete.mem_maximalIdeal p W) (fun w => by
      obtain ⟨x, hx, -⟩ := hX.pt
      obtain ⟨t, b, h1, h2⟩ := X.residue (s w)
      refine ((𝒞.range_j _).2 ⟨t, h1 _ hx⟩).imp fun a e h => (X.norm_lt _ hx _ h2).ne ?_
      rw [RingHom.map_sub, hX.val _ hx, ← e, ← hf, ← v.map_sub]; exact (u _).1 h)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer (i ϖ)).2 (by rw [← m, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]))
  obtain ⟨ι, hι⟩ : ∃ ι : W →+* 𝒞.C, ∀ w, 𝒞.emb (ι w) = v w := by
    have : ∀ w : W, ∃ a, 𝒞.emb a = v w := fun w => (Subring.closure_le (t := 𝒞.emb.range.comap v)).2
      (by rintro _ (⟨a, rfl⟩ | rfl); exacts [⟨_, (hf a).symm⟩, ⟨_, hq ϖ⟩]) (gen.ge (Subring.mem_top w))
    choose ι h using this
    refine ⟨⟨⟨⟨ι, ?_⟩, ?_⟩, ?_, ?_⟩, h⟩ <;> intros <;> apply 𝒞.emb.injective <;> simp [h]
  have e : ι.comp f = 𝒞.bd.j := RingHom.ext fun a => 𝒞.emb.injective ((hι _).trans (hf a))
  refine ⟨ι, hι, fun w => ?_, fun o => 𝒞.emb.injective ((hι _).trans (hq o).symm), ϖ, e ▸ (fin.to_isIntegral _).map ι, ?_⟩
  · obtain ⟨x, hx, e⟩ := hX.pt
    rw [← 𝒞.norm_emb, hι]
    by_cases h : IsUnit w
    exacts [((u w).1 h).le, hX.val _ hx w ▸ (X.norm_lt _ hx (s w) fun k => h (e w ▸ k.map x)).le]
  · rw [RingHom.range_eq_map, ← gen, RingHom.map_closure, Set.image_union, Set.image_singleton, ← Set.range_comp, ← e]; rfl

theorem Emb.isLin {𝒞 : Z.Coeffs Bz} (E : Emb v q i 𝒞) (hX : Consts X s v) [IsLocalRing A] {J : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J]
    [Module.Finite 𝒞.C J] {z : A → J} (add : ∀ a b, z (a + b) = z a + z b)
    (h : (∀ x u, z (s x * u) = E.ι x • z u) ∧ Tendsto z (CA.adicZero _) (nhds 0)) : X.IsLin 𝒞 z :=
  ⟨‹_›, add, fun a b x hx => by
    obtain ⟨w, rfl, e⟩ := hX.iff.1 hx
    rw [h.1, 𝒞.emb.injective ((E.emb w).trans e)], CA.tendsto_adicZero.1 h.2⟩

theorem isScalars' {σ S S' : Type} [Finite σ] [CommRing S] [CommRing S'] [Algebra O S] [Algebra W S'] [Algebra S S'] [Algebra S A] [IsLocalRing O] [IsLocalRing W]
    [IsLocalRing A] [IsLocalRing (TensorProduct S A S')] (_ : IsNoetherianRing (TensorProduct S A S')) (fin : Module.Finite S A)
    (m : (maximalIdeal O).map i = maximalIdeal W) (u : S ≃ₐ[O] MvPowerSeries σ O) (v : S' ≃ₐ[W] MvPowerSeries σ W)
    (comm : ∀ s, v (algebraMap _ _ s) = (u s).map i) (l : IsLocalHom (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct S A S')) :
    CA.IsScalars ((algebraMap S A).comp (algebraMap O S)) i (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct S A S')
      (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap W S')) := by
  replace comm : ∀ f, algebraMap S S' (u.symm f) = v.symm (f.map i) := fun f => by rw [AlgEquiv.eq_symm_apply, comm, u.apply_symm_apply]
  generalize u.symm = u, v.symm = v at comm
  have := CA.isScalars i ((algebraMap S A).comp u.toRingEquiv.toRingHom) (Algebra.TensorProduct.includeRight.toRingHom.comp v.toRingEquiv.toRingHom) _
    l m ((RingHom.finite_algebraMap.2 fin).comp u.toRingEquiv.finite)
    (CA.includeRight_finite.comp v.toRingEquiv.finite) (fun f => (Algebra.TensorProduct.tmul_one_eq_one_tmul (u f)).trans (congrArg ((1 : A) ⊗ₜ[S] ·) (comm f)))
    (fun A h h' => tensor_gen A h (v.surjective.forall.2 h')) fun Q _ f g h => by
      obtain ⟨r, r1, r2⟩ := CA.exists_tensor_lift (O := S) f (g.comp v.symm.toRingEquiv.toRingHom)
        (u.surjective.forall.2 fun s => (h s).trans (congrArg g (v.eq_symm_apply.2 (comm s).symm)))
      exact ⟨r, r1, fun x => (r2 _).trans (congrArg g (v.symm_apply_apply x))⟩
  rwa [RingHom.comp_assoc, RingHom.comp_assoc, show u.toRingEquiv.toRingHom.comp MvPowerSeries.C = _ from RingHom.ext u.commutes,
    show v.toRingEquiv.toRingHom.comp MvPowerSeries.C = _ from RingHom.ext v.commutes] at this

end

theorem exists_emb (hM : AuxiliaryFamilyStatements) (hX : X.IsClassicalPointFamily G.fam) (𝒞 : Z.Coeffs Bz) : Nonempty (Emb (Subring.subtype _) (Subring.subtype _) (oW c) 𝒞) := by
  obtain ⟨⟨_, _, -, -, -, -, _, _, -, m, -, u⟩, -⟩ := hM.rings B c
  have := (pComplete hM c).2
  refine (consts hX).emb 𝒞 m u (fun o => 𝒞.emb_alg o.1) ((𝒞.emb.comp 𝒞.bd.j).codRestrict (ArtinGalois.Fam.WW (ArtinGalois.Fam.Oof B c.Ep)) fun a => ?_) fun _ => rfl
  obtain ⟨s, hs⟩ := (𝒞.range_j _).1 ⟨a, rfl⟩
  refine ⟨_, fun m => closure_mono (Subring.closure_mono ?_) (s m).2, hs⟩
  exact fun z ⟨n, h, e⟩ => .inr ⟨n, ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h).symm, e⟩

def prodBasis {p n : ℕ} [Fact p.Prime] {H : Type} [CommGroup H] [TopologicalSpace H] (e : H ≃ₜ* Multiplicative (Fin n → ℤ_[p])) (r : ℕ) :
    H × Multiplicative (Fin r → ℤ_[p]) ≃ₜ* Multiplicative (Fin n ⊕ Fin r → ℤ_[p]) :=
  .mk' ((e.toHomeomorph.prodCongr (.refl _)).trans (Homeomorph.sumArrowHomeomorphProdArrow (X := ℤ_[p])).symm) fun x y =>
    funext (Sum.forall.2 ⟨fun i => congrFun (map_mul e x.1 y.1) i, fun _ => rfl⟩)

theorem finite (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) (G : Ground Δ c) : Module.Finite (WeightDiamondIwasawaAlgebra G.D c) G.fam.TT := by
  suffices ∀ (𝔊 : ArtinGalois.Fam.Loci G.D c) (f : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 G.φ0), Module.Finite (WeightDiamondIwasawaAlgebra G.D c) f.TT from this _ _
  intro 𝔊 f
  obtain ⟨H, C, rfl, h0, -⟩ := hF.up.spec B G.D c 𝔊 f.ok.1 f.can
  exact ((hM.fake B G.D c H C f.can h0).2 _ f).2.2.2.2.2.1

theorem isScalars (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) {Y : ArtinSoluble.D.Fam D} (k : Link G Y) [IsLocalRing G.fam.TT] [IsLocalRing G.fam.HeckeRingScalarExtension] :
    CA.IsScalars ((algebraMap (WeightDiamondIwasawaAlgebra G.D c) G.fam.TT).comp (algebraMap c.O _)) (oW c) G.fam.toW (cst G) := by
  obtain ⟨⟨_, _, -, -, -, -, _, _, -, m, -⟩, -⟩ := hM.rings B c
  obtain ⟨_, _⟩ := pComplete hM c
  obtain ⟨⟨n, ⟨e⟩⟩, -⟩ := hM.weights B G.D c
  have b := prodBasis e G.D.r
  exact isScalars' (A := G.fam.TT) (S := WeightDiamondIwasawaAlgebra G.D c) (S' := SrW G.D c) (hF.f8_0 _ _ _ _ _ G.fam).2.2.2.1 (finite hF hM G) m (coords c.O b) (coords c.WW b) (coords_mapCoeff b (oW c))
    ⟨fun a (h : IsUnit (G.fam.toW a)) => IsUnit.of_map k.e a (IsUnit.of_map (algebraMap Y.𝕋 Y.𝕋W) _ ((congrArg IsUnit (k.toW a)).mp (h.map k.eW)))⟩

end CompletedScalarExtension
end ArtinSoluble.Main.LayerFamilies
