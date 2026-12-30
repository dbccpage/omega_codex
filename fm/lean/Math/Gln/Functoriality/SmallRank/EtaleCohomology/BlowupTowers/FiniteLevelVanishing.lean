import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.RingTower
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality.AffineModificationTower EtaleDuality.AffineMixedExtensionVanishing
noncomputable section
namespace EtaleDuality.TowerFiniteLevelVanishing
variable {Λ : Type} [Field Λ]

theorem preimage_zer_spm (hA : MixedExtensionArrowCalculus Λ) {B R : Type} [CommRing B] [CommRing R] (ψ : B →+* R) (s : B) :
    specMapOfRingHom₂ ψ ⁻¹' Zer (fun _ : Fin 1 => gf s) = Zer (fun _ : Fin 1 => gf (ψ s)) := by
  ext x
  have h1 := pt_mem_zer_iff_mem_asIdeal hA s (pr (specMapOfRingHom₂ ψ x))
  have h2 := pt_mem_zer_iff_mem_asIdeal hA (ψ s) (pr x)
  exact h1.trans h2.symm

theorem core (hT : StTow Λ) (hK : StK1 Λ) (hA : MixedExtensionArrowCalculus Λ) {B : Type} [CommRing B] (s : B) {q : ℕ} (v : Fin q → B)
    {P N : Set (Sp B)} (hP : P = Zer (fun _ : Fin 1 => gf s))
    (hN : ∀ 𝔭 : PrimeSpectrum B, (∀ a, v a ∈ 𝔭.asIdeal) → pt 𝔭 ∈ N) (hNc : IsClosed N) (x : MixedExtension Λ (Sp B) P N)
    (hc : IsConstructibleComplex x.A) :
    ∃ d, ∀ (x' : MixedExtension Λ (Sp (AffineModificationTower.Bd s v d)) (specMapOfRingHom₂ (inc s v d) ⁻¹' P) (specMapOfRingHom₂ (inc s v d) ⁻¹' N)) (α),
      x'.IsCanonicalArrow₂ x (specMapOfRingHom₂ (inc s v d)) α → IsZeroOnStalkCohomology α := by
  subst hP
  have : IsQuasiCompactSeparated (Sp B) := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated x.V := hA.qs _ x
  have hPc : IsClosed (Zer (fun _ : Fin 1 => gf s)) := (hA.zer (𝟙 _) _).2
  obtain ⟨y⟩ := hA.ex (S := (AffineModificationTower.cn s v).pt.left) ((AffineModificationTower.cn s v).pt.hom ⁻¹' Zer (fun _ : Fin 1 => gf s))
    ((AffineModificationTower.cn s v).pt.hom ⁻¹' N) (hPc.preimage (Scheme.Hom.continuous _)) (hNc.preimage (Scheme.Hom.continuous _))
  have hy : IsZero y.A := by
    refine vanish' (R := TowerLimitRing s v) hK hA (sig s v s) (Ideal.span (Set.range fun e : ℕ × Fin q => wi s v e.1 e.2))
      (preimage_zer_spm hA (sig s v) s) ?_ ?_ y
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨⟨d, a⟩, rfl⟩
      change wi s v d a ∈ _
      rw [wi_eq_sig_mul_wi_succ]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span ⟨(d + 1, a), rfl⟩)
    · intro 𝔭 _ hJ
      refine hN (pr (specMapOfRingHom₂ (sig s v) (pt 𝔭))) fun a => ?_
      have : sig s v (v a) ∈ 𝔭.asIdeal := by
        rw [← wi_zero_eq_sig]
        exact hJ (Ideal.subset_span ⟨(0, a), rfl⟩)
      exact this
  obtain ⟨i, hi⟩ := hT x hNc hc ℕᵒᵖ (tw s v) (AffineModificationTower.cn s v) (ringTowerConeIsLimit s v)
    (fun i => (⟨inferInstance, inferInstance⟩ : IsQuasiCompactSeparated (Sp (AffineModificationTower.Bd s v i.unop))))
    (fun i j a => (inferInstance : IsAffineHom (Spec.map ((seq s v).map a.unop)))) y hy
  exact ⟨i.unop, hi⟩

end EtaleDuality.TowerFiniteLevelVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality.AffineModificationTower EtaleDuality.AffineMixedExtensionVanishing EtaleDuality.StalkVanishingCover EtaleDuality.TowerFiniteLevelVanishing
noncomputable section
namespace EtaleDuality
namespace TowerChartVanishing
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem fn_cmp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]
  rfl

theorem fn_iso {A : SmallScheme₂} [IsAffine A] (b : Γ(A, ⊤)) : fn A.isoSpec.inv b = gf (A := Γ(A, ⊤)) b := by
  have h1 : fn A.isoSpec.hom (fn A.isoSpec.inv b) = b := by
    rw [← fn_cmp, Iso.hom_inv_id]
    simp [fn]
  have h2 : ∀ t, fn A.isoSpec.hom t = (Scheme.ΓSpecIso Γ(A, ⊤)).hom t := by
    intro t
    simp only [fn, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
  have h3 := h2 (fn A.isoSpec.inv b)
  rw [h1] at h3
  have h4 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso Γ(A, ⊤)) (fn A.isoSpec.inv b)
  rw [← h3] at h4
  exact h4.symm

theorem globalSection_mul {A : Type} [CommRing A] (a b : A) : gf (a * b) = gf a * gf b :=
  (Scheme.ΓSpecIso (.of A)).inv.hom.map_mul a b

theorem commonZeros_eq_of_dvd {Y : SmallScheme₂} {r : ℕ} (g : Fin r → Γ(Y, ⊤)) (t : Γ(Y, ⊤)) (i : Fin r) (hi : g i = t)
    (hk : ∀ k, ∃ u, g k = u * t) : Zer g = Zer (fun _ : Fin 1 => t) := by
  ext y
  constructor
  · intro H _
    rw [← hi]
    exact H i
  · intro H k hy
    obtain ⟨u, hu⟩ := hk k
    rw [hu, Scheme.basicOpen_mul] at hy
    exact H 0 hy.2

theorem chart_good (hT : StTow Λ) (hK : StK1 Λ) (hA : MixedExtensionArrowCalculus Λ) (hM : MixedExtensionConstructible Λ l) {κ : Type} [Field κ] [IsAlgClosed κ]
    (hl : (l : κ) ≠ 0) {S W A : SmallScheme₂} (aS : S ⟶ Sp κ) {r q n : ℕ} (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) (p : W ⟶ S)
    (j : A ⟶ W) [IsOpenImmersion j] [IsAffine A] [LocallyOfFiniteType (j ≫ p ≫ aS)] (i : Fin r) (c : Fin r → Γ(A, ⊤))
    (v : Fin q → Γ(A, ⊤)) (hE : ChartEquations n (j ≫ p) f h i c v) (x : MixedExtension Λ W (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h))) :
    ∃ d, ∀ (x₁ : MixedExtension Λ (Sp (AffineModificationTower.Bd (fn (j ≫ p) (f i)) v d))
        ((specMapOfRingHom₂ (inc (fn (j ≫ p) (f i)) v d) ≫ A.isoSpec.inv ≫ j) ⁻¹' Zer (pullbackSectionTuple p f))
        ((specMapOfRingHom₂ (inc (fn (j ≫ p) (f i)) v d) ≫ A.isoSpec.inv ≫ j) ⁻¹' Zer (pullbackSectionTuple p h))) (α),
      x₁.IsCanonicalArrow₂ x (specMapOfRingHom₂ (inc (fn (j ≫ p) (f i)) v d) ≫ A.isoSpec.inv ≫ j) α → IsZeroOnStalkCohomology α := by
  obtain ⟨-, hc, hv⟩ := hE
  have : IsQuasiCompactSeparated (Sp Γ(A, ⊤)) := ⟨inferInstance, inferInstance⟩
  have cP : IsClosed (Zer (pullbackSectionTuple p f)) := (hA.zer (𝟙 _) (pullbackSectionTuple p f)).2
  have cN : IsClosed (Zer (pullbackSectionTuple p h)) := (hA.zer (𝟙 _) (pullbackSectionTuple p h)).2
  have ePW := (hA.zer p f).1
  have eNW := (hA.zer p h).1
  have hfn : ∀ t : Γ(S, ⊤), fn ((A.isoSpec.inv ≫ j) ≫ p) t = gf (A := Γ(A, ⊤)) (fn (j ≫ p) t) := fun t => by
    rw [Category.assoc, fn_cmp, fn_iso]
  let g₀ : Sp Γ(A, ⊤) ⟶ W := A.isoSpec.inv ≫ j
  have eP := (hA.zer (g₀ ≫ p) f).1
  have eN := (hA.zer (g₀ ≫ p) h).1
  have hP₀ : g₀ ⁻¹' Zer (pullbackSectionTuple p f) = Zer (fun _ : Fin 1 => gf (A := Γ(A, ⊤)) (fn (j ≫ p) (f i))) := by
    rw [ePW]
    refine Eq.trans eP.symm (commonZeros_eq_of_dvd _ _ i (hfn _) fun k => ⟨gf (A := Γ(A, ⊤)) (c k), ?_⟩)
    change fn _ _ = _
    rw [hfn, ← hc k, globalSection_mul]
  have hN : ∀ 𝔭 : PrimeSpectrum Γ(A, ⊤), (∀ a, v a ∈ 𝔭.asIdeal) → pt 𝔭 ∈ g₀ ⁻¹' Zer (pullbackSectionTuple p h) := by
    intro 𝔭 hp
    have e : g₀ ⁻¹' Zer (pullbackSectionTuple p h) = Zer (pullbackSectionTuple (g₀ ≫ p) h) := by rw [eNW, eN]; rfl
    rw [e]
    intro a hy
    have e2 : pullbackSectionTuple (g₀ ≫ p) h a = gf (A := Γ(A, ⊤)) (v a) * gf (A := Γ(A, ⊤)) (fn (j ≫ p) (f i) ^ n) := by
      change fn _ _ = _
      rw [hfn, ← hv a, globalSection_mul]
    rw [e2, Scheme.basicOpen_mul] at hy
    exact (pt_mem_zer_iff_mem_asIdeal hA (v a) 𝔭).2 (hp a) 0 hy.1
  have cP₀ : IsClosed (g₀ ⁻¹' Zer (pullbackSectionTuple p f)) := cP.preimage g₀.continuous
  have cN₀ : IsClosed (g₀ ⁻¹' Zer (pullbackSectionTuple p h)) := cN.preimage g₀.continuous
  obtain ⟨x₀⟩ := hA.ex (g₀ ⁻¹' Zer (pullbackSectionTuple p f)) (g₀ ⁻¹' Zer (pullbackSectionTuple p h)) cP₀ cN₀
  have hcons : IsConstructibleComplex x₀.A := (hM κ hl (A.isoSpec.inv ≫ j ≫ p ≫ aS) x₀ cN₀).2.2
  obtain ⟨d, hd⟩ := core hT hK hA (fn (j ≫ p) (f i)) v hP₀ hN cN₀ x₀ hcons
  refine ⟨d, fun x₁ α₁ h₁ => ?_⟩
  obtain ⟨β₀, hβ₀, -⟩ := hA.arr x₀ x g₀ cN rfl rfl
  obtain ⟨α₂, h₂, -⟩ := hA.arr x₁ x₀ (specMapOfRingHom₂ (inc (fn (j ≫ p) (f i)) v d)) cN₀ rfl rfl
  have h₃ := hA.comp x₁ x₀ x rfl α₂ β₀ h₂ hβ₀
  rw [(hA.arr x₁ x _ cN rfl rfl).unique h₁ h₃]
  exact isZeroOnStalkCohomology_comp_of_left rfl _ _ (hd x₁ α₂ h₂)

end TowerChartVanishing
open TowerChartVanishing
theorem affineTowerStalkVanishing_of_mixedExtension (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] (hT : StTow Λ) (hK : StK1 Λ) (hA : MixedExtensionArrowCalculus Λ) (hM : MixedExtensionConstructible Λ l)
    (hW : BlowupTowerProperties) : AffineTowerStalkVanishing Λ l := by
  intro κ _ _ hl S _ a _ r q f h n W p C hC x
  obtain ⟨hch, hlft, -⟩ := hW.chart C hC
  have isAffineOpen_coverInter : ∀ i, IsAffine (C.A i) := fun i => by
    have := hch i
    exact isAffine_of_isAffineHom (C.j i ≫ p)
  have hg := fun i => have := isAffineOpen_coverInter i; chart_good hT hK hA hM hl a f h p (C.j i) i (C.c i) (C.v i) (hC.1 i) x
  choose d hd using hg
  refine ⟨n + Finset.univ.sup d, Nat.le_add_right _ _, ?_⟩
  intro W' p' C' t hC' htp hTr x' α hα
  subst htp
  have cP : IsClosed (Zer (pullbackSectionTuple p f)) := (hA.zer (𝟙 _) (pullbackSectionTuple p f)).2
  have cN : IsClosed (Zer (pullbackSectionTuple p h)) := (hA.zer (𝟙 _) (pullbackSectionTuple p h)).2
  have cP' : IsClosed (Zer (pullbackSectionTuple (t ≫ p) f)) := (hA.zer (𝟙 _) (pullbackSectionTuple (t ≫ p) f)).2
  have cN' : IsClosed (Zer (pullbackSectionTuple (t ≫ p) h)) := (hA.zer (𝟙 _) (pullbackSectionTuple (t ≫ p) h)).2
  have eP : Zer (pullbackSectionTuple (t ≫ p) f) = t ⁻¹' Zer (pullbackSectionTuple p f) := by
    rw [(hA.zer (t ≫ p) f).1, (hA.zer p f).1]
    rfl
  have eN : Zer (pullbackSectionTuple (t ≫ p) h) = t ⁻¹' Zer (pullbackSectionTuple p h) := by
    rw [(hA.zer (t ≫ p) h).1, (hA.zer p h).1]
    rfl
  refine StalkVanishingCover.isZeroOnStalkCohomology_of_cover α fun y => ?_
  obtain ⟨i, hy⟩ := C'.cov y
  obtain ⟨aa, sq, -, hvv⟩ := hTr i
  have := isAffineOpen_coverInter i
  obtain ⟨xA⟩ := hA.ex (C'.j i ⁻¹' Zer (pullbackSectionTuple (t ≫ p) f)) (C'.j i ⁻¹' Zer (pullbackSectionTuple (t ≫ p) h))
    (cP'.preimage (C'.j i).continuous) (cN'.preimage (C'.j i).continuous)
  obtain ⟨αu, hu, -⟩ := hA.arr xA x' (C'.j i) cN' rfl rfl
  have hcart := hA.cart xA x' (C'.j i) αu cN' rfl rfl hu (baseChangeAlong_etale x'.k (C'.j i))
  refine ⟨C'.A i, C'.j i, inferInstance, xA.A, αu, hy, hcart, ?_⟩
  have hα₂ := hA.comp xA x' x rfl αu α hu hα
  have hle : d i ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ i)
  have hs' : fn aa (fn (C.j i ≫ p) (f i)) = fn (C'.j i ≫ t ≫ p) (f i) := by
    rw [← fn_cmp, ← Category.assoc, sq.w, Category.assoc]
  let ρ := lift (s := fn (C.j i ≫ p) (f i)) (v := C.v i) aa.appTop.hom
    (fun e => fn (C'.j i ≫ t ≫ p) (f i) ^ (Finset.univ.sup d - d i) * C'.v i e) (d i) (fun e => by
      change fn aa _ ^ d i * _ = fn aa (C.v i e)
      have e3 : d i + (Finset.univ.sup d - d i) = Finset.univ.sup d := by omega
      rw [hs', hvv e, Nat.add_sub_cancel_left, ← mul_assoc, ← pow_add, e3])
  have hfac : ((C'.A i).toSpecΓ ≫ specMapOfRingHom₂ ρ) ≫ specMapOfRingHom₂ (inc (fn (C.j i ≫ p) (f i)) (C.v i) (d i)) ≫ (C.A i).isoSpec.inv ≫ C.j i =
      C'.j i ≫ t := by
    have e0 : CommRingCat.ofHom (inc (fn (C.j i ≫ p) (f i)) (C.v i) (d i)) ≫ CommRingCat.ofHom ρ =
        CommRingCat.ofHom aa.appTop.hom := by
      rw [← CommRingCat.ofHom_comp, lift_inc]
    have e1 : specMapOfRingHom₂ ρ ≫ specMapOfRingHom₂ (inc (fn (C.j i ≫ p) (f i)) (C.v i) (d i)) = specMapOfRingHom₂ aa.appTop.hom :=
      (Spec.map_comp _ _).symm.trans (congrArg Spec.map e0)
    have e2 : (C'.A i).toSpecΓ ≫ specMapOfRingHom₂ aa.appTop.hom = aa ≫ (C.A i).toSpecΓ := (Scheme.toSpecΓ_naturality aa).symm
    rw [Category.assoc, reassoc_of% e1, reassoc_of% e2, ← Scheme.isoSpec_hom, Iso.hom_inv_id_assoc, sq.w]
  refine isZeroOnStalkCohomology_of_factor hA x cP cN _ _ _ hfac (hd i) xA ?_ ?_ _ hα₂
  · rw [eP]
    rfl
  · rw [eN]
    rfl

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.MixedExtensionPushforward
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp
variable {Λ : Type} [CommRing Λ] {S S' : SmallScheme₂}

theorem qs_mixedExtension_open [IsQuasiCompactSeparated S] {r : ℕ} (f : Fin r → Γ(S, ⊤)) {N : Set S} (x : MixedExtension Λ S (Zer f) N) : IsQuasiCompactSeparated x.V := by
  have hc : IsCompact (Zer f)ᶜ := by
    have h : (Zer f)ᶜ = ⋃ i, (S.basicOpen (f i) : Set S) := by
      ext y; simp [Zer]
    rw [h]
    exact isCompact_iUnion fun i => isCompact_basicOpen S (by simpa using isCompact_univ) _
  have hV : CompactSpace x.V := by
    rw [← isCompact_univ_iff, x.k.isOpenEmbedding.isInducing.isCompact_iff, Set.image_univ, x.hk]
    exact hc
  have hs : IsSeparated (terminal.from x.V) := by
    rw [← terminal.comp_from x.k]
    infer_instance
  exact ⟨hV, ⟨hs⟩⟩

theorem commonZeros_eq_zeroLocus {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A) :
    Zer (globalSectionFamily f) = PrimeSpectrum.zeroLocus (Set.range f) := by
  ext y
  simp only [Zer, globalSectionFamily, gf, Set.mem_ofPred_eq]
  have e : ∀ i, (Sp A).basicOpen ((Scheme.ΓSpecIso (.of A)).inv (f i)) = PrimeSpectrum.basicOpen (f i) :=
    fun i => basicOpen_eq_of_affine (R := .of A) (f i)
  simp only [e]
  constructor
  · rintro h _ ⟨i, rfl⟩
    by_contra hi
    exact h i hi
  · intro h i hi
    exact hi (h ⟨i, rfl⟩)

theorem push_van [IsQuasiCompactSeparated S] {g : S' ⟶ S} (hg : UniversalPushforwardBaseChange Λ g) {K : D Λ S'} {L : D Λ S} {φ : DerivedArrowOver g 0 K L} (hφ : φ.IsPush)
    (hK : Bdd K) {T : Set S} (h : VanOn K (g ⁻¹' T)) : VanOn L T := by
  intro x hx
  have hq : BCAlong Λ g x.x := hg g (𝟙 S') (𝟙 S) IsPullback.of_id_fst x.x
  obtain ⟨φ', hbc⟩ := exists_isBC (IsPullback.of_hasPullback g x.x) φ (DerivedArrowOver.cartesianArrow (pullback.fst g x.x) K)
    (DerivedArrowOver.cartesianArrow x.x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hpush := hq φ' φ _ _ hbc hK hφ
  have hz : IsZero ((derivedEtalePullback Λ (pullback.fst g x.x)).obj K) := by
    refine h.res_isZero _ fun z => ?_
    have h2 := congrArg (fun t => t z) (pullback.condition (f := g) (g := x.x))
    simp only [Scheme.Hom.comp_apply] at h2
    show g (pullback.fst g x.x z) ∈ T
    rw [h2, geomPoint_apply_eq_pt]
    exact hx
  exact DerivedArrowOver.isZero_of_isPush hpush hz

theorem sub_push {U Y Y' : SmallScheme₂} [IsQuasiCompactSeparated Y] {j : U ⟶ Y} {j' : U ⟶ Y'} [IsOpenImmersion j] [IsOpenImmersion j'] {p : Y' ⟶ Y}
    (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {J : D Λ Y} {J' : D Λ Y'} {ι : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) J}
    {ι' : DerivedArrowOver (𝟙 Y') 0 (done Λ Y') J'} (hι : IsSub (Set.range j)ᶜ ι) (hι' : IsSub (Set.range j')ᶜ ι')
    {a : DerivedArrowOver p 0 J' J} (ha : ι'.comp a p 0 = (DerivedArrowOver.u p).comp ι p 0) : a.IsPush := by
  obtain rfl : j = j' ≫ p := by simpa using sq.w.symm
  have hε : ((DerivedArrowOver.u (j' ≫ p)).comp ι (j' ≫ p) 0).IsExt0 := hι.isExt0 _ (DerivedArrowOver.cst_isCartesianOfDegree _)
  have he : ((DerivedArrowOver.u j').comp ι' j' 0).IsExt0 := hι'.isExt0 _ (DerivedArrowOver.cst_isCartesianOfDegree _)
  have : J'.IsGE 0 := IsSub.isGE hι' 0
  obtain ⟨π, hπ, hπ'⟩ := exists_isPush_comp_eq_of_isExt0 hp sq 0 hε he
  obtain ⟨c, -, uc⟩ := hε.bij sq _ he.1 0 (DerivedArrowOver.id _)
  have ea : ((DerivedArrowOver.u j').comp ι' j' 0).comp a (j' ≫ p) 0 = (DerivedArrowOver.u (j' ≫ p)).comp ι (j' ≫ p) 0 := by
    rw [assoc_zero (DerivedArrowOver.u j') ι' a (ef := j') (fg := p) (efg := j' ≫ p) (Category.comp_id _) (Category.id_comp _) rfl rfl,
      ha, ← assoc_zero (DerivedArrowOver.u j') (DerivedArrowOver.u p) ι (ef := j' ≫ p) (fg := p) (efg := j' ≫ p) rfl (Category.comp_id _)
      (Category.comp_id _) rfl, DerivedArrowOver.cst_comp]
  have e1 : a = c := uc a (by simpa using ea)
  have e2 : π = c := uc π (by simpa using hπ')
  rw [e1, ← e2]
  exact hπ

theorem res_push [IsQuasiCompactSeparated S] {g : S' ⟶ S} (hg : UniversalPushforwardBaseChange Λ g) {M' A' : D Λ S'} {M A : D Λ S} {ρ' : DerivedArrowOver (𝟙 S') 0 A' M'}
    {ρ : DerivedArrowOver (𝟙 S) 0 A M} {T : Set S} (h' : IsRes (g ⁻¹' T) ρ') (h : IsRes T ρ) {b : DerivedArrowOver g 0 M' M} (hb : b.IsPush)
    (hB : Bdd M') {α : DerivedArrowOver g 0 A' A} (w : α.comp ρ g 0 = ρ'.comp b g 0) : α.IsPush := by
  obtain ⟨J, R, rfl⟩ := Tri.exists_fiber ρ'
  have hs : IsSub (g ⁻¹' T) R.a := (res_tri_iff R).2 h'
  obtain ⟨n, hn⟩ := hB
  have hJ : Bdd J := ⟨n, IsSub.isGE hs n⟩
  have hA : Bdd A' := ⟨n, IsRes.isGE h' n⟩
  obtain ⟨L₁, L₂, L₃, R', φ₁, φ₂, φ₃, hA', p₁, p₂, p₃⟩ := R.exists_push g hJ ⟨n, hn⟩
  obtain ⟨e, he, he'⟩ := push_unique p₂ hb
  obtain ⟨c, hc⟩ := (p₃.bij (𝟙 S) g (Category.comp_id _) 0 0 (by simp) A).2 α
  have hc' : φ₃.comp c g 0 (Category.comp_id _) = α := hc
  have v₃ : VanOn L₃ Tᶜ := push_van hg p₃ hA h'.1
  have v₁ : VanOn L₁ T := push_van hg p₁ hJ hs.1
  have hR : IsRes T R'.b := ⟨v₃, fun x hx => (res_tri_b R' x.x).2 (v₁ x hx)⟩
  have hR' : IsRes ((𝟙 S : S ⟶ S) ⁻¹' T) R'.b := by
    have : ((𝟙 S : S ⟶ S) ⁻¹' T) = T := by ext; simp
    rwa [this]
  have hw : c.comp ρ (𝟙 S) 0 = R'.b.comp e (𝟙 S) 0 := by
    refine (p₃.bij (𝟙 S) g (Category.comp_id _) 0 0 (by simp) M).1 ?_
    show φ₃.comp (c.comp ρ (𝟙 S) 0) g 0 (Category.comp_id _) = φ₃.comp (R'.b.comp e (𝟙 S) 0) g 0 (Category.comp_id _)
    rw [← assoc_zero φ₃ c ρ (ef := g) (fg := 𝟙 S) (efg := g) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _), hc', w, ← he',
      ← assoc_zero φ₃ R'.b e (ef := g) (fg := 𝟙 S) (efg := g) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _), ← hA'.b,
      assoc_zero R.b φ₂ e (ef := g) (fg := g) (efg := g) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _)]
  have hcc : c.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree e hR' h he hw
  rw [← hc']
  exact p₃.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree c).2 hcc) _ _
end EtaleDuality.MixedExtensionPushforward
namespace EtaleDuality
theorem stArr (Λ : Type) [Field Λ] : MixedExtensionArrowCalculus Λ where
  ex P N hP hN := MixedExtensionArrowComp.nonempty_mixedExtension P N hP hN
  arr x' x g hN hP hN' := MixedExtensionArrowUniqueness.existsUnique_mixedExtension_arrow x' x g hN hP hN'
  comp x'' x' x _ _ _ h α β hα hβ := MixedExtensionArrowComp.mixedExtension_arrow_comp x'' x' x h α β hα hβ
  ge x := MixedExtensionArrowComp.mixedExtension_degree_bounds x
  cart x' x g α _ hP hN' hα hb := MixedExtensionArrowComp.mixedExtension_arrow_isCartesianOfDegree x' x g α hP hN' hα hb
  qs f _ x := MixedExtensionPushforward.qs_mixedExtension_open f x
  zer g _ f := ⟨zeroSet_fn_eq_preimage g f, isClosed_zeroSet_family f⟩
  commonZeros_spec f := MixedExtensionPushforward.commonZeros_eq_zeroLocus f
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.MixedExtensionCalculus
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.MixedExtensionPushforward
variable {Λ : Type} [CommRing Λ] {S S' : SmallScheme₂}

theorem open_factor {U V Y : SmallScheme₂} (k : V ⟶ Y) [IsOpenImmersion k] (e : U ⟶ Y) [IsOpenImmersion e]
    (h : Set.range e ⊆ Set.range k) :
    ∃ j : U ⟶ V, IsOpenImmersion j ∧ j ≫ k = e ∧ Set.range j = k ⁻¹' Set.range e := by
  have hf : IsOpenImmersion.lift k e h ≫ k = e := IsOpenImmersion.lift_fac _ _ _
  refine ⟨IsOpenImmersion.lift k e h, ?_, hf, ?_⟩
  · have : IsOpenImmersion (IsOpenImmersion.lift k e h ≫ k) := by rw [hf]; infer_instance
    exact IsOpenImmersion.of_comp _ k
  · ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, by rw [← Scheme.Hom.comp_apply, hf]⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, k.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hf, hu]

theorem compl_sets {P N : Set S} (x : MixedExtension Λ S P N) {W : Set x.V} (h : W = x.k ⁻¹' (P ∪ N)ᶜ) : Wᶜ = x.k ⁻¹' N := by
  subst h
  ext v
  have hv : x.k v ∉ P := by
    have h1 : x.k v ∈ Set.range x.k := ⟨v, rfl⟩
    rw [x.hk] at h1
    exact h1
  simp [hv]

theorem isPush_of_comp_iota_eq {P N : Set S} (g : S' ⟶ S) (x' : MixedExtension Λ S' (g ⁻¹' P) (g ⁻¹' N)) (x : MixedExtension Λ S P N) [IsQuasiCompactSeparated x.V]
    (hN : IsClosed N) (hg : UniversalPushforwardBaseChange Λ g) (hi : IsoOver g (P ∪ N)ᶜ) {g₀ : x'.V ⟶ x.V} (w : g₀ ≫ x.k = x'.k ≫ g)
    {a : DerivedArrowOver g₀ 0 x'.J x.J} (h1 : x'.ι.comp a g₀ 0 = (DerivedArrowOver.u g₀).comp x.ι g₀ 0) : a.IsPush := by
  have sq := base_isPullback x' x g rfl w
  have hg₀ : UniversalPushforwardBaseChange Λ g₀ := hg.bc sq.flip
  let O : S.Opens := ⟨(P ∪ N)ᶜ, ((mixedExtension_isClosed x).union hN).isOpen_compl⟩
  have hiso : IsIso (g ∣_ O) := hi O rfl
  have re : Set.range O.ι = (P ∪ N)ᶜ := Scheme.Opens.range_ι O
  have he' : (inv (g ∣_ O) ≫ (g ⁻¹ᵁ O).ι) ≫ g = O.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have re' : Set.range (inv (g ∣_ O) ≫ (g ⁻¹ᵁ O).ι) = g ⁻¹' (P ∪ N)ᶜ := by
    have r0 : Set.range (g ⁻¹ᵁ O).ι = g ⁻¹' (P ∪ N)ᶜ := Scheme.Opens.range_ι (g ⁻¹ᵁ O)
    rw [← r0]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(g ∣_ O) v, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have r1 : Set.range O.ι ⊆ Set.range x.k := by
    rw [re, x.hk]
    exact Set.compl_subset_compl.2 Set.subset_union_left
  have r2 : Set.range (inv (g ∣_ O) ≫ (g ⁻¹ᵁ O).ι) ⊆ Set.range x'.k := by
    rw [re', x'.hk]
    exact Set.preimage_mono (Set.compl_subset_compl.2 Set.subset_union_left)
  obtain ⟨j, oj, hj, rj⟩ := open_factor x.k O.ι r1
  obtain ⟨j', oj', hj', rj'⟩ := open_factor x'.k _ r2
  rw [re] at rj
  rw [re'] at rj'
  have c1 : (Set.range j)ᶜ = x.k ⁻¹' N := compl_sets x rj
  have c2 : (Set.range j')ᶜ = x'.k ⁻¹' (g ⁻¹' N) := compl_sets x' rj'
  have pull : IsPullback j' (𝟙 _) g₀ j := by
    refine (IsOpenImmersion.isPullback (𝟙 _) j' j g₀ ?_ ?_).flip
    · refine (cancel_mono x.k).1 ?_
      rw [Category.assoc, w, ← Category.assoc, hj', he', Category.id_comp, hj]
    · ext v
      have h3 := congrArg (fun t => t v) w
      simp only [Scheme.Hom.comp_apply] at h3
      have h4 : g₀ v ∈ Set.range j ↔ v ∈ Set.range j' := by
        rw [rj, rj']
        simp only [Set.mem_preimage, h3]
      simpa using h4
  exact sub_push hg₀ pull (by rw [c1]; exact x.hι) (by rw [c2]; exact x'.hι) h1
end EtaleDuality.MixedExtensionCalculus
namespace EtaleDuality
theorem stPush (Λ : Type) [Field Λ] : StPush Λ := by
  intro S S' _ P N P' N' x' x _ g α hN hP hN' hα hg hi
  subst hP hN'
  obtain ⟨g₀, w, a, b, h1, h2, h3⟩ := hα
  have ha := MixedExtensionCalculus.isPush_of_comp_iota_eq g x' x hN hg hi w h1
  have hb : b.IsPush := by
    refine DerivedArrowOver.IsPush.of_comp (φ := x'.φ) (fg := x'.k ≫ g) (k := 0) rfl (by simp) ?_ x'.hφ
    rw [h2]
    exact ha.comp x.hφ w _
  exact MixedExtensionPushforward.res_push (T := P ∩ N) hg x'.hρ x.hρ hb ⟨0, (MixedExtensionArrowComp.mixedExtension_degree_bounds x').2.2.1⟩ h3
end EtaleDuality
end
end
