import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ArrowLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.KummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.Fields
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.ProetalePresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.KummerTheoryFields
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def toSpecGlobalSections (R : Type) [CommRing R] : R →+* Γ(Sp R, ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom
theorem toSpecGlobalSections_bijective (R : Type) [CommRing R] : Function.Bijective (toSpecGlobalSections R) :=
  (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective
theorem fn_spm_toSpecGlobalSections (φ : R →+* S) (r : R) : fn (specMapOfRingHom₂ φ) (toSpecGlobalSections R r) = toSpecGlobalSections S (φ r) :=
  (congrArg (fun a => a.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm
theorem spm_comp_spm_eq (φ : R →+* S) (ψ : S →+* B) : specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ φ = specMapOfRingHom₂ (ψ.comp φ) := by
  rw [← Spec.map_comp]; rfl
theorem h1_fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp [fn]; rfl
def h1_ring {T : SmallScheme₂} (g : T ⟶ Sp R) : R →+* Γ(T, ⊤) := g.appTop.hom.comp (toSpecGlobalSections R)
theorem h1_ring_inj {T : SmallScheme₂} {g g' : T ⟶ Sp R} (h : h1_ring g = h1_ring g') : g = g' := by
  apply ext_of_isAffine
  ext y
  obtain ⟨r, rfl⟩ := (toSpecGlobalSections_bijective R).2 y
  exact RingHom.congr_fun h r
theorem h1_ring_surj {T : SmallScheme₂} (c : R →+* Γ(T, ⊤)) : ∃ g : T ⟶ Sp R, h1_ring g = c := by
  refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c), ?_⟩
  ext r
  show fn (T.toSpecΓ ≫ specMapOfRingHom₂ c) (toSpecGlobalSections R r) = c r
  rw [h1_fn_comp, fn_spm_toSpecGlobalSections]
  simp [fn, toSpecGlobalSections]
theorem h1_ring_comp {T : SmallScheme₂} (a : T ⟶ Sp S) (φ : R →+* S) : h1_ring (a ≫ specMapOfRingHom₂ φ) = (h1_ring a).comp φ := by
  ext r
  show fn (a ≫ specMapOfRingHom₂ φ) (toSpecGlobalSections R r) = fn a (toSpecGlobalSections S (φ r))
  rw [h1_fn_comp, fn_spm_toSpecGlobalSections]
theorem isKum_spm_of_universal (n : ℕ) (φ : R →+* S) (z : S) (u : R) (hz : z ^ n = φ u)
    (H : ∀ (B : Type) [CommRing B] (g : R →+* B) (s : B), s ^ n = g u → ∃! a : S →+* B, a.comp φ = g ∧ a z = s) :
    IsKum n (specMapOfRingHom₂ φ) (toSpecGlobalSections S z) (toSpecGlobalSections R u) := by
  refine ⟨by rw [fn_spm_toSpecGlobalSections, ← map_pow, hz], fun T g s hs => ?_⟩
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := H _ (h1_ring g) s hs
  obtain ⟨b, rfl⟩ := h1_ring_surj a
  refine ⟨b, ⟨h1_ring_inj (by rw [h1_ring_comp, h1]), h2⟩, fun c hc => h1_ring_inj (h3 _ ⟨?_, hc.2⟩)⟩
  rw [← h1_ring_comp, hc.1]
open Polynomial in
theorem exists_field_isKum_of_forall_pow_ne (n : ℕ) [Fact n.Prime] {F : Type} [Field F] (u : F) (hp : ∀ b : F, b ^ n ≠ u) :
    ∃ (F' : Type) (_ : Field F') (φ : F →+* F') (s : F'), s ^ n = φ u ∧ IsKum n (specMapOfRingHom₂ φ) (toSpecGlobalSections F' s) (toSpecGlobalSections F u) := by
  have : Fact (Irreducible (X ^ n - C u)) := ⟨X_pow_sub_C_irreducible_of_prime Fact.out hp⟩
  have h0 : AdjoinRoot.root (X ^ n - C u) ^ n = AdjoinRoot.of (X ^ n - C u) u := by
    have := AdjoinRoot.eval₂_root (X ^ n - C u)
    simpa [sub_eq_zero] using this
  refine ⟨AdjoinRoot (X ^ n - C u), inferInstance, AdjoinRoot.of _, AdjoinRoot.root _, h0, ?_⟩
  refine isKum_spm_of_universal n _ _ u h0 fun B _ g s hs => ?_
  refine ⟨AdjoinRoot.lift g s (by simp [hs]), ⟨by ext; simp, by simp⟩, fun a ha => ?_⟩
  apply AdjoinRoot.ringHom_ext
  · rw [ha.1]; ext; simp
  · simp [ha.2]
variable (Λ) in
def h1_res (φ : R →+* S) (q : ℤ) : EtaleHypercohomology (done Λ (Sp R)) q →ₗ[Λ] EtaleHypercohomology (done Λ (Sp S)) q := (DerivedArrowOver.u (specMapOfRingHom₂ φ)).actLinearMap q q
theorem h1_res_apply (φ : R →+* S) (q : ℤ) (c : EtaleHypercohomology (done Λ (Sp R)) q) :
    h1_res Λ φ q c = (DerivedArrowOver.u (specMapOfRingHom₂ φ)).act c q := rfl
theorem h1_res_res (φ : R →+* S) (ψ : S →+* B) (q : ℤ) (c : EtaleHypercohomology (done Λ (Sp R)) q) :
    h1_res Λ ψ q (h1_res Λ φ q c) = h1_res Λ (ψ.comp φ) q c := by
  simp only [h1_res_apply]
  rw [h1_act_act _ _ q c _ (spm_comp_spm_eq φ ψ), DerivedArrowOver.cst_comp]
theorem h1_u_bij {X Y : SmallScheme₂} (e : X ⟶ Y) [IsIso e] (q : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology (done Λ Y) q => (DerivedArrowOver.u e).act c q :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree (DerivedArrowOver.u (Λ := Λ) e)).2 (DerivedArrowOver.cst_isCartesianOfDegree _)).acyc q q (by simp)
theorem h1_res_id (q : ℤ) : Function.Injective (h1_res Λ (RingHom.id R) q) := by
  have : IsIso (specMapOfRingHom₂ (RingHom.id R)) := by
    show IsIso (Spec.map (𝟙 (CommRingCat.of R))); infer_instance
  exact (h1_u_bij _ q).1
section kum
variable (Λ) (n : ℕ) [Tor Λ n]
def unitKummerClass {ζ u : R} (hζ : Prim n ζ) (hu : IsUnit u) : EtaleHypercohomology (done Λ (Sp R)) 1 :=
  (kap n (hζ.map (toSpecGlobalSections R)) (hu.map (toSpecGlobalSections R)) _).act (DerivedArrowOver.id _) 1
variable {Λ n}
theorem res_unitKummerClass (φ : R →+* S) {ζ u : R} (hζ : Prim n ζ) (hu : IsUnit u) :
    h1_res Λ φ 1 (unitKummerClass Λ n hζ hu) = unitKummerClass Λ n (hζ.map φ) (hu.map φ) := by
  have h := kap_nat (hζ.map (toSpecGlobalSections R)) (hu.map (toSpecGlobalSections R)) (DerivedArrowOver.u (Λ := Λ) (specMapOfRingHom₂ φ)) ((hζ.map φ).map (toSpecGlobalSections S))
    ((hu.map φ).map (toSpecGlobalSections S)) (fn_spm_toSpecGlobalSections φ ζ).symm (fn_spm_toSpecGlobalSections φ u).symm
  rw [Int.negOnePow_zero, one_smul] at h
  unfold unitKummerClass
  rw [h1_res_apply, DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (by omega) (by omega) (rfl : (0 : ℤ) + 1 = 0 + 1), ← h,
    ← h1_u_id (specMapOfRingHom₂ φ), DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (by omega) (by omega) (by omega : (1 : ℤ) + 0 = 0 + 1)]
variable [Fact n.Prime] {F : Type} [Field F] {ζ u : F} (hζ : Prim n ζ) (hu : IsUnit u) (hp : ∀ b : F, b ^ n ≠ u)
include hp
theorem unitKummerClass_inj (c : Λ) (h : c • unitKummerClass Λ n hζ hu = 0) : c = 0 := by
  obtain ⟨F', _, φ, s, hs, hK⟩ := exists_field_isKum_of_forall_pow_ne n u hp
  have := kap_inj (hζ.map (toSpecGlobalSections F)) (hu.map (toSpecGlobalSections F)) hK (ModuleCat.of Λ Λ)
    (a₁ := c • DerivedArrowOver.id _) (a₂ := 0) (by
      show DerivedArrowOver.act _ _ _ _ = DerivedArrowOver.act _ _ _ _
      rw [h1_act_smul _ (by simp), h1_act_zero _ (by simp)]; exact h)
  have h2 := congrArg (fun y => lcEquiv (Sp F) (ModuleCat.of Λ Λ) y (IsLocalRing.closedPoint F)) this
  simp only [map_smul, map_zero, LocallyConstant.coe_smul, LocallyConstant.coe_zero] at h2
  erw [Pi.smul_apply, lcEquiv_id, Pi.zero_apply] at h2
  simpa using h2
theorem unitKummerClass_ker (z : EtaleHypercohomology (done Λ (Sp F)) 1)
    (hz : ∀ (F' : Type) [Field F'] (φ : F →+* F') (s : F'), s ^ n = φ u → h1_res Λ φ 1 z = 0) :
    ∃ c : Λ, z = c • unitKummerClass Λ n hζ hu := by
  obtain ⟨F', _, φ, s, hs, hK⟩ := exists_field_isKum_of_forall_pow_ne n u hp
  obtain ⟨b, hb⟩ := kap_ker (hζ.map (toSpecGlobalSections F)) (hu.map (toSpecGlobalSections F)) hK (ModuleCat.of Λ Λ) z
    (hz F' φ s hs)
  obtain ⟨c, rfl⟩ := h1_h0_conn b
  exact ⟨c, by rw [← hb, h1_act_smul _ (by simp)]; rfl⟩
end kum
def h1_Kum (Λ : Type) [CommRing Λ] (n : ℕ) : Prop := ∀ (F : Type) [Field F] (ζ : F), Prim n ζ →
  ∀ z : EtaleHypercohomology (done Λ (Sp F)) 1, ∃ u : F, u ≠ 0 ∧
    ∀ (F' : Type) [Field F'] (φ : F →+* F') (s : F'), s ^ n = φ u → h1_res Λ φ 1 z = 0
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
section alg
variable {O : Type} [CommRing O] [IsDomain O] {π : O} (h0 : π ≠ 0) (h1 : ¬ IsUnit π)
  (hf : ∀ y : O, y ≠ 0 → ∃ (u : O) (m : ℕ), IsUnit u ∧ y = u * π ^ m) {l : ℕ}
include h0 h1 hf in
theorem h1_val_dvd {w : O} (hw : IsUnit w) {m : ℕ} (y : FractionRing O)
    (hy : y ^ l = algebraMap O _ (w * π ^ m)) (hl : l ≠ 0) : l ∣ m := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : algebraMap O (FractionRing O) b ≠ 0 := by simpa using hb0
  have e : a ^ l = w * π ^ m * b ^ l := by
    apply IsFractionRing.injective O (FractionRing O)
    rw [div_pow, div_eq_iff (pow_ne_zero _ hb1)] at hy
    simpa using hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hl] at e
    exact mul_ne_zero (mul_ne_zero hw.ne_zero (pow_ne_zero _ h0)) (pow_ne_zero _ hb0) e.symm
  obtain ⟨u, i, hu, rfl⟩ := hf a ha0
  obtain ⟨v, j, hv, rfl⟩ := hf b hb0
  have e2 : u ^ l * π ^ (l * i) = (w * v ^ l) * π ^ (m + l * j) := by
    linear_combination (exp := 1) e
  have d1 : π ^ (l * i) ∣ π ^ (m + l * j) :=
    (hw.mul (hv.pow l)).dvd_mul_left.1 (e2 ▸ dvd_mul_left _ _)
  have d2 : π ^ (m + l * j) ∣ π ^ (l * i) :=
    (hu.pow l).dvd_mul_left.1 (e2.symm ▸ dvd_mul_left _ _)
  rw [pow_dvd_pow_iff h0 h1] at d1 d2
  have : m + l * j = l * i := le_antisymm d2 d1
  exact (Nat.dvd_add_left (dvd_mul_right l j)).1 (this ▸ dvd_mul_right l i)
include hf in
theorem h1_root_all (hr : ∀ u : O, IsUnit u → ∃ v, v ^ l = u) {F' : Type} [Field F'] (φ : FractionRing O →+* F')
    (s : F') (hs : s ^ l = φ (algebraMap O _ π)) (u : FractionRing O) (hu : u ≠ 0) : ∃ s' : F', s' ^ l = φ u := by
  have H : ∀ a : O, a ≠ 0 → ∃ s' : F', s' ^ l = φ (algebraMap O _ a) := by
    intro a ha
    obtain ⟨w, m, hw, rfl⟩ := hf a ha
    obtain ⟨v, rfl⟩ := hr w hw
    exact ⟨φ (algebraMap O _ v) * s ^ m, by rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, hs]; simp⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) u
  obtain ⟨x, hx⟩ := H a (by rintro rfl; simp at hu)
  obtain ⟨y, hy⟩ := H b (nonZeroDivisors.ne_zero hb)
  exact ⟨x / y, by rw [div_pow, hx, hy, map_div₀]⟩
end alg
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
def h1_ev (g : Polynomial Ω) (a : Ω) (ha : g.eval a ≠ 0) : Localization.Away g →+* Ω :=
  IsLocalization.Away.lift g (g := evalRingHom a) (IsUnit.mk0 _ ha)
omit [IsAlgClosed Ω] in
theorem awayEval_algebraMap (g : Polynomial Ω) (a : Ω) (ha : g.eval a ≠ 0) (p : Polynomial Ω) :
    h1_ev g a ha (algebraMap _ _ p) = p.eval a := IsLocalization.Away.lift_eq _ _ _
omit [IsAlgClosed Ω] in
theorem h1_ev_ker (g : Polynomial Ω) (a : Ω) (ha : g.eval a ≠ 0) :
    RingHom.ker (h1_ev g a ha) = Ideal.span {algebraMap _ (Localization.Away g) (X - C a)} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj g y
    have : p.eval a = 0 := by rw [← awayEval_algebraMap g a ha, ← hp, map_mul, RingHom.mem_ker.1 hy, zero_mul]
    obtain ⟨p', rfl⟩ := dvd_iff_isRoot.2 this
    rw [Ideal.mem_span_singleton, ← (IsLocalization.Away.algebraMap_pow_isUnit g n).dvd_mul_right, hp, map_mul]
    exact dvd_mul_right _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show h1_ev g a ha _ = 0
    rw [awayEval_algebraMap]; simp
variable {Λ : Type} [CommRing Λ] {l : ℕ} [Fact l.Prime]
theorem h1_local_field (hl : (l : Ω) ≠ 0) (g : Polynomial Ω) (a : Ω) (ha : g.eval a ≠ 0) :
    ∃ (F : Type) (_ : Field F) (θ : Localization.Away g →+* F), (∀ h : Polynomial Ω, h ≠ 0 → θ (algebraMap _ _ h) ≠ 0) ∧
      (∀ ξ, h1_res Λ θ 1 ξ = 0) ∧
      ∀ h : Polynomial Ω, h ≠ 0 → ∀ y : F, y ^ l = θ (algebraMap _ _ h) → l ∣ h.rootMultiplicity a := by
  obtain ⟨O, _, _, _, ψ, r, -, hr, h1, hf, -, hA, -⟩ := exists_strLoc_line g a _ (awayEval_algebraMap g a ha)
  have hne : ∀ h : Polynomial Ω, h ≠ 0 → algebraMap O (FractionRing O) (ψ (algebraMap _ _ h)) ≠ 0 := by
    intro h hh h0
    have := hA (h * (X - C a)) (mul_ne_zero hh (X_sub_C_ne_zero a)) (by simp)
    have hu := IsLocalization.Away.algebraMap_isUnit (S := FractionRing O) (ψ (algebraMap _ _ (h * (X - C a))))
    rw [map_mul, map_mul, map_mul, h0, zero_mul] at hu
    exact not_isUnit_zero hu
  refine ⟨FractionRing O, inferInstance, (algebraMap O _).comp ψ, hne, fun ξ => ?_, fun h hh y hy => ?_⟩
  · rw [← h1_res_res]
    have := h1_sh_van (Λ := Λ) (specMapOfRingHom₂ ψ) r 1 one_pos
    have h2 : h1_res Λ ψ 1 ξ = 0 :=
      (h1_act_zero_iff (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _) 1 ξ).1 (Subsingleton.elim _ _)
    rw [h2, map_zero]
  · obtain ⟨p, hp, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h hh a
    have hw : IsUnit (ψ (algebraMap _ _ p)) := by
      by_contra hc
      apply hnd
      rw [dvd_iff_isRoot, IsRoot.def, ← awayEval_algebraMap g a ha, ← hr]
      show r (IsLocalRing.residue O _) = 0
      rw [(IsLocalRing.residue_eq_zero_iff _).2 hc, map_zero]
    refine h1_val_dvd (fun h0 => hne _ (X_sub_C_ne_zero a) (by rw [h0, map_zero])) h1 hf hw y ?_
      (Fact.out : l.Prime).ne_zero
    rw [hy]; conv_lhs => rw [hp]
    simp [mul_comm]
theorem h1_step [Coef Λ l 1] [Tor Λ l] (hK : h1_Kum Λ l) (hl : (l : Ω) ≠ 0) {ζ : Ω} (hζ : Prim l ζ)
    (g : Polynomial Ω) (a : Ω) (ha : g.eval a ≠ 0) (q : ℤ) (hq : 0 < q) :
    Function.Injective (h1_res Λ (algebraMap (Localization.Away g)
      (Localization.Away (algebraMap _ (Localization.Away g) (X - C a)))) q) := by
  obtain ⟨O, _, _, _, ψ, r, hg, hr, h1, hf, hrt, hA, htr⟩ := exists_strLoc_line g a _ (awayEval_algebraMap g a ha)
  set π := algebraMap _ (Localization.Away g) (X - C a) with hπ
  have hA' : IsLocalization.Away (ψ π) (FractionRing O) := hA _ (X_sub_C_ne_zero a) (by simp)
  have hu : IsUnit (((algebraMap O (FractionRing O)).comp ψ) π) := IsLocalization.Away.algebraMap_isUnit (ψ π)
  let γ : Localization.Away π →+* FractionRing O := IsLocalization.Away.lift π hu
  have hγ : γ.comp (algebraMap _ _) = (algebraMap O _).comp ψ := IsLocalization.Away.lift_comp _ _
  have hγπ : γ (algebraMap _ _ π) = algebraMap O _ (ψ π) := RingHom.congr_fun hγ π
  have : IsLocalization ((Submonoid.powers π).map ψ) (FractionRing O) := by rwa [Submonoid.map_powers]
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization ψ γ hγ (Submonoid.powers π)).flip
  have : IsOpenImmersion (specMapOfRingHom₂ (algebraMap _ (Localization.Away π))) := IsOpenImmersion.of_isLocalization π
  have hsurj : Function.Surjective (h1_ev g a ha) := fun c => ⟨_, (awayEval_algebraMap g a ha (C c)).trans eval_C⟩
  have : IsClosedImmersion (specMapOfRingHom₂ (h1_ev g a ha)) := IsClosedImmersion.spec_of_surjective _ hsurj
  refine h1_inj_step (x := specMapOfRingHom₂ (h1_ev g a ha)) ?_ hg (r := r) (by rw [spm_comp_spm_eq, hr]) sq ?_ ?_ q hq
  · have e1 := PrimeSpectrum.localization_away_comap_range (Localization.Away π) π
    have e2 := range_comap_of_surjective _ _ hsurj
    rw [h1_ev_ker, PrimeSpectrum.zeroLocus_span, ← hπ] at e2
    refine e1.trans (.trans ?_ (congrArg compl e2.symm))
    exact PrimeSpectrum.basicOpen_eq_zeroLocus_compl π
  · intro m hm
    exact @subsingleton_cohomology_field_of_trdeg_le_one Λ _ l 1 _ Ω _ _ hl (FractionRing O) _ (RingHom.toAlgebra _) htr _ m hm
  · intro z
    have hζS := ((hζ.map C).map (algebraMap _ (Localization.Away g))).map (algebraMap _ (Localization.Away π))
    have huS : IsUnit (algebraMap _ (Localization.Away π) π) := IsLocalization.Away.algebraMap_isUnit π
    obtain ⟨u, hu0, hz⟩ := hK _ _ (hζS.map γ) z
    have h0 : ψ π ≠ 0 := fun h0 => hu.ne_zero (by rw [RingHom.comp_apply, h0, map_zero])
    obtain ⟨c, rfl⟩ := unitKummerClass_ker (hζS.map γ) (huS.map γ) (fun b hb => by
      have := h1_val_dvd h0 h1 hf isUnit_one (m := 1) b (by rw [hb, hγπ]; simp) (Fact.out : l.Prime).ne_zero
      exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 this)) z (fun F' _ φ s hs => by
      obtain ⟨s', hs'⟩ := h1_root_all hf (hrt l hl) φ s (by rw [hs, hγπ]) u hu0
      exact hz F' φ s' hs')
    exact ⟨c • unitKummerClass Λ l hζS huS, by rw [← res_unitKummerClass γ hζS huS, ← map_smul]; rfl⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {Λ : Type} [CommRing Λ] {l : ℕ} [Fact l.Prime]
omit [IsAlgClosed Ω] in
theorem h1_exists_hom (g : Polynomial Ω) {B : Type} [CommRing B] (φ : Polynomial Ω →+* B) (h : IsUnit (φ g)) :
    ∃ σ : Localization.Away g →+* B, σ.comp (algebraMap _ _) = φ :=
  ⟨IsLocalization.Away.lift g h, IsLocalization.Away.lift_comp _ _⟩
omit [IsAlgClosed Ω] in
theorem h1_hom_ext {g : Polynomial Ω} {B : Type} [CommRing B] {σ τ : Localization.Away g →+* B}
    (h : σ.comp (algebraMap (Polynomial Ω) _) = τ.comp (algebraMap _ _)) : σ = τ :=
  IsLocalization.ringHom_ext (Submonoid.powers g) h
theorem h1_inj_of_comp {R S B : Type} [CommRing R] [CommRing S] [CommRing B] (φ : R →+* S) (ψ : S →+* B) {q : ℤ}
    {χ : R →+* B} (e : ψ.comp φ = χ) (h : Function.Injective (h1_res Λ χ q)) : Function.Injective (h1_res Λ φ q) :=
  fun a b hab => h (by rw [← e, ← h1_res_res, ← h1_res_res, hab])
theorem h1_inj_comp {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {φ : R →+* S} {ψ : S →+* B} {q : ℤ}
    (h : Function.Injective (h1_res Λ φ q)) (h' : Function.Injective (h1_res Λ ψ q)) :
    Function.Injective (h1_res Λ (ψ.comp φ) q) :=
  fun a b hab => h (h' (by rwa [h1_res_res, h1_res_res]))
variable [Coef Λ l 1] [Tor Λ l] (hK : h1_Kum Λ l) (hl : (l : Ω) ≠ 0) {ζ : Ω} (hζ : Prim l ζ) {q : ℤ} (hq : 0 < q)
include hK hl hζ hq
theorem h1_step' (g : Polynomial Ω) (a : Ω) (ρ : Localization.Away g →+* Localization.Away (g * (X - C a)))
    (hρ : ρ.comp (algebraMap (Polynomial Ω) _) = algebraMap _ _) : Function.Injective (h1_res Λ ρ q) := by
  have hg : IsUnit (algebraMap _ (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  by_cases ha : g.eval a = 0
  · obtain ⟨σ, hσ⟩ := h1_exists_hom (g * (X - C a)) (algebraMap _ (Localization.Away g)) (by
      rw [map_mul]; exact hg.mul (IsLocalization.Away.isUnit_of_dvd g (dvd_iff_isRoot.2 ha)))
    exact h1_inj_of_comp ρ σ (h1_hom_ext (by rw [RingHom.comp_assoc, hρ, hσ]; rfl)) (h1_res_id q)
  · obtain ⟨σ, hσ⟩ := h1_exists_hom (g * (X - C a)) ((algebraMap (Localization.Away g)
      (Localization.Away (algebraMap _ (Localization.Away g) (X - C a)))).comp (algebraMap _ _)) (by
      rw [map_mul, RingHom.comp_apply, RingHom.comp_apply]
      exact (RingHom.isUnit_map _ hg).mul (IsLocalization.Away.algebraMap_isUnit _))
    exact h1_inj_of_comp ρ σ (h1_hom_ext (by rw [RingHom.comp_assoc, hρ, hσ])) (h1_step hK hl hζ g a ha q hq)
theorem h1_multi (s : Multiset Ω) : ∀ (g g' : Polynomial Ω) (ρ : Localization.Away g →+* Localization.Away g'),
    ρ.comp (algebraMap (Polynomial Ω) _) = algebraMap _ _ → g' ∣ g * (s.map (X - C ·)).prod →
    Function.Injective (h1_res Λ ρ q) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro g g' ρ hρ hd
    obtain ⟨σ, hσ⟩ := h1_exists_hom g' (algebraMap _ (Localization.Away g))
      (IsLocalization.Away.isUnit_of_dvd g (by simpa using hd))
    exact h1_inj_of_comp ρ σ (h1_hom_ext (by rw [RingHom.comp_assoc, hρ, hσ]; rfl)) (h1_res_id q)
  | cons a s ih =>
    intro g g' ρ hρ hd
    rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at hd
    set g₂ := g * (X - C a) * (s.map (X - C ·)).prod
    obtain ⟨σ, hσ⟩ := h1_exists_hom g' (algebraMap _ (Localization.Away g₂)) (IsLocalization.Away.isUnit_of_dvd g₂ hd)
    obtain ⟨τ₁, h₁⟩ := h1_exists_hom g (algebraMap _ (Localization.Away (g * (X - C a))))
      (IsLocalization.Away.isUnit_of_dvd (g * (X - C a)) (dvd_mul_right _ _))
    obtain ⟨τ₂, h₂⟩ := h1_exists_hom (g * (X - C a)) (algebraMap _ (Localization.Away g₂))
      (IsLocalization.Away.isUnit_of_dvd g₂ (dvd_mul_right _ _))
    exact h1_inj_of_comp ρ σ (χ := τ₂.comp τ₁)
      (h1_hom_ext (by rw [RingHom.comp_assoc, hρ, hσ, RingHom.comp_assoc, h₁, h₂]))
      (h1_inj_comp (h1_step' hK hl hζ hq g a τ₁ h₁) (ih _ _ τ₂ h₂ dvd_rfl))
theorem h1_gen (g : Polynomial Ω) (hg : g ≠ 0) (ι : Localization.Away g →+* FractionRing (Polynomial Ω))
    (hι : ι.comp (algebraMap (Polynomial Ω) _) = algebraMap _ _) : Function.Injective (h1_res Λ ι q) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  let _ := ι.toAlgebra
  let S : Finset (FractionRing (Polynomial Ω)) → Subalgebra (Localization.Away g) (FractionRing (Polynomial Ω)) :=
    fun i => Algebra.adjoin _ i
  have hS : Monotone S := fun i j h => Algebra.adjoin_mono (by exact_mod_cast h)
  obtain ⟨j, hj, h0⟩ := dir_inj S hS (fun b => ⟨{b}, Algebra.subset_adjoin (by simp)⟩) (done Λ _) (bounded_single₂ _) q ∅
    ((DerivedArrowOver.cartesianArrow _ _).act ξ q) (by
      unfold PullbackHypercohomologyAlong.res
      rw [h1_act_act _ _ q ξ _ (dir_w _), DerivedArrowOver.tr_comp_cart_eq_cart]
      exact (h1_act_zero_iff (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _) q ξ).2 hξ)
  unfold PullbackHypercohomologyAlong.res at h0
  rw [h1_act_act _ _ q ξ _ (dir_w' _), DerivedArrowOver.tr_comp_cart_eq_cart] at h0
  have h1 : h1_res Λ (algebraMap _ (S j)) q ξ = 0 :=
    (h1_act_zero_iff (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _) q ξ).1 h0
  obtain ⟨⟨h, hh⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial Ω)) j
  have hh0 : h ≠ 0 := nonZeroDivisors.ne_zero hh
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh0
  obtain ⟨θ, hθ⟩ := h1_exists_hom (g * h) (algebraMap _ (FractionRing (Polynomial Ω)))
    (IsUnit.mk0 _ (by simpa using ⟨hg, hh0⟩))
  have hθ' : ∀ p, θ (algebraMap (Polynomial Ω) _ p) = algebraMap _ _ p := RingHom.congr_fun hθ
  obtain ⟨ρ, hρ⟩ := h1_exists_hom g (algebraMap _ (Localization.Away (g * h)))
    (IsLocalization.Away.isUnit_of_dvd (g * h) (dvd_mul_right _ _))
  have hθρ : θ.comp ρ = ι := h1_hom_ext (by rw [RingHom.comp_assoc, hρ, hθ, hι])
  have hinj : Function.Injective θ := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (g * h) y
    have : p = 0 := by
      apply IsFractionRing.injective _ (FractionRing (Polynomial Ω))
      rw [← hθ', ← hp, map_mul, hy, zero_mul, map_zero]
    rw [this, map_zero] at hp
    exact (IsLocalization.Away.algebraMap_pow_isUnit (g * h) n).mul_left_eq_zero.1 hp
  have hle : ∀ y ∈ S j, y ∈ θ.range := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨p, hp⟩ := hint y hy
      obtain ⟨w, hw⟩ := (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (g * h)) (g * h)
        (dvd_mul_left h g)).exists_left_inv
      refine ⟨w * algebraMap _ _ p, ?_⟩
      rw [map_mul, hθ', hp, Algebra.smul_def, ← hθ', ← mul_assoc, ← map_mul, hw, map_one, one_mul]
    | algebraMap r => exact ⟨ρ r, RingHom.congr_fun hθρ r⟩
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  let E := RingEquiv.ofBijective θ.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), θ.rangeRestrict_surjective⟩
  let μ : S j →+* Localization.Away (g * h) :=
    E.symm.toRingHom.comp ((S j).val.toRingHom.codRestrict θ.range fun y => hle y.1 y.2)
  have hμ : μ.comp (algebraMap _ (S j)) = ρ := by
    refine RingHom.ext fun r => E.symm_apply_eq.2 (Subtype.ext ?_)
    exact (RingHom.congr_fun hθρ r).symm
  have hI := h1_multi hK hl hζ hq h.roots g (g * h) ρ hρ (mul_dvd_mul_left g (by
    have e := (IsAlgClosed.splits h).eq_prod_roots
    have hu : IsUnit (C h.leadingCoeff) := isUnit_C.2 (IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hh0))
    conv_lhs => rw [e]
    exact hu.mul_left_dvd.2 dvd_rfl))
  exact hI (by rw [← hμ, ← h1_res_res, h1, map_zero, map_zero])
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {Λ : Type} [CommRing Λ] {l : ℕ} [Fact l.Prime]
theorem h1_poly_root (p : Polynomial Ω) (hp : p ≠ 0) (h : ∀ a : Ω, a ≠ 0 → l ∣ p.rootMultiplicity a) :
    ∃ w : Polynomial Ω, p = X ^ p.rootMultiplicity 0 * w ^ l := by
  classical
  have e := (IsAlgClosed.splits p).eq_prod_roots
  rw [prod_multiset_root_eq_finset_root] at e
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq p.leadingCoeff (Fact.out : l.Prime).pos
  have e2 : (p.roots.toFinset.prod fun a => (X - C a) ^ rootMultiplicity a p) = X ^ p.rootMultiplicity 0 *
      ((p.roots.toFinset.erase 0).prod fun a => (X - C a) ^ (rootMultiplicity a p / l)) ^ l := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl (g := fun a => (X - C a) ^ rootMultiplicity a p) (s₂ := p.roots.toFinset.erase 0)
      fun a ha => by rw [← pow_mul, Nat.div_mul_cancel (h a (Finset.ne_of_mem_erase ha))]]
    by_cases h0 : (0 : Ω) ∈ p.roots.toFinset
    · rw [← Finset.mul_prod_erase _ _ h0]; simp
    · rw [Finset.erase_eq_of_notMem h0, rootMultiplicity_eq_zero (by simpa [hp] using h0)]; simp
  refine ⟨C c * (p.roots.toFinset.erase 0).prod fun a => (X - C a) ^ (rootMultiplicity a p / l), e.trans ?_⟩
  rw [e2, mul_pow, ← C_pow, hc, mul_left_comm]
omit [IsAlgClosed Ω] in
theorem h1_trdeg : Algebra.trdeg Ω (FractionRing (Polynomial Ω)) ≤ 1 := by
  have : Algebra.IsAlgebraic (Polynomial Ω) (FractionRing (Polynomial Ω)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq Ω (Polynomial Ω), trdeg_eq_zero (R := Polynomial Ω), Polynomial.trdeg_of_isDomain, add_zero]
omit [IsAlgClosed Ω] in
theorem h1_exists_gen (g : Polynomial Ω) (hg : g ≠ 0) : ∃ ι : Localization.Away g →+* FractionRing (Polynomial Ω),
    ι.comp (algebraMap (Polynomial Ω) _) = algebraMap _ _ :=
  h1_exists_hom g _ (IsUnit.mk0 _ (by simpa using hg))
variable [Coef Λ l 1] [Tor Λ l] (hK : h1_Kum Λ l) (hl : (l : Ω) ≠ 0) {ζ : Ω} (hζ : Prim l ζ)
include hK hl hζ
theorem h1_van_two (g : Polynomial Ω) (hg : g ≠ 0) (q : ℤ) (hq : 1 < q) :
    Subsingleton (EtaleHypercohomology (done Λ (Sp (Localization.Away g))) q) := by
  obtain ⟨ι, hι⟩ := h1_exists_gen g hg
  have := subsingleton_cohomology_field_of_trdeg_le_one (Λ := Λ) hl (FractionRing (Polynomial Ω)) h1_trdeg (one Λ _) q hq
  exact (h1_gen hK hl hζ (by omega) g hg ι hι).subsingleton
theorem h1_one (g : Polynomial Ω)
    (ι : Localization.Away g →+* FractionRing (Polynomial Ω)) (hι : ι.comp (algebraMap (Polynomial Ω) _) = algebraMap _ _)
    (ξ : EtaleHypercohomology (done Λ (Sp (Localization.Away g))) 1) : ∃ p : Polynomial Ω, p ≠ 0 ∧
      (∀ a : Ω, g.eval a ≠ 0 → l ∣ p.rootMultiplicity a) ∧ ∀ (F' : Type) [Field F']
        (φ : FractionRing (Polynomial Ω) →+* F') (s : F'), s ^ l = φ (algebraMap _ _ p) →
        h1_res Λ φ 1 (h1_res Λ ι 1 ξ) = 0 := by
  by_cases h0 : h1_res Λ ι 1 ξ = 0
  · exact ⟨1, one_ne_zero, fun a _ => by rw [rootMultiplicity_eq_zero (by simp)]; simp,
      fun F' _ φ s _ => by rw [h0, map_zero]⟩
  have hζK := (hζ.map C).map (algebraMap _ (FractionRing (Polynomial Ω)))
  obtain ⟨u, hu, hz⟩ := hK _ _ hζK (h1_res Λ ι 1 ξ)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) u
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, (Nat.sub_add_cancel (Fact.out : l.Prime).pos).symm⟩
  have hp0 : a * b ^ n ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hb0)
  have hz' : ∀ (F' : Type) [Field F'] (φ : FractionRing (Polynomial Ω) →+* F') (s : F'),
      s ^ l = φ (algebraMap _ _ (a * b ^ n)) → h1_res Λ φ 1 (h1_res Λ ι 1 ξ) = 0 := by
    intro F' _ φ s hs
    have hb1 : φ (algebraMap _ _ b) ≠ 0 := by simpa using hb0
    refine hz F' φ (s / φ (algebraMap _ _ b)) ?_
    rw [div_pow, hs, map_div₀, hn]; simp only [map_mul, map_pow]; field_simp; ring
  refine ⟨a * b ^ n, hp0, fun x hx => ?_, hz'⟩
  generalize a * b ^ n = p at hp0 hz'
  have hpu : IsUnit (algebraMap _ (FractionRing (Polynomial Ω)) p) := IsUnit.mk0 _ (by simpa using hp0)
  obtain ⟨c, hc⟩ := unitKummerClass_ker hζK hpu (fun y hy => h0 (h1_res_id 1 (by
    rw [hz' _ (RingHom.id _) y hy, map_zero]))) _ hz'
  obtain ⟨F, _, θ, hθ, hξ, hd⟩ := h1_local_field (Λ := Λ) hl g x hx
  have hinj : Function.Injective (θ.comp (algebraMap (Polynomial Ω) _)) :=
    (injective_iff_map_eq_zero _).2 fun y hy => by_contra fun h => hθ y h hy
  let κ : FractionRing (Polynomial Ω) →+* F := IsFractionRing.lift hinj
  have hκ : ∀ y, κ (algebraMap _ _ y) = θ (algebraMap (Polynomial Ω) _ y) := IsFractionRing.lift_algebraMap hinj
  have hκι : κ.comp ι = θ := h1_hom_ext (by rw [RingHom.comp_assoc, hι]; exact RingHom.ext hκ)
  by_contra hnd
  have hc0 := unitKummerClass_inj (hζK.map κ) (hpu.map κ) (fun y hy => hnd (hd p hp0 y (by rw [hy, hκ]))) c (by
    rw [← res_unitKummerClass κ hζK hpu, ← map_smul, ← hc, h1_res_res, hκι, hξ])
  exact h0 (by rw [hc, hc0, zero_smul])
theorem h1_A_one :
    Subsingleton (EtaleHypercohomology (done Λ (Sp (Localization.Away (1 : Polynomial Ω)))) 1) := by
  obtain ⟨ι, hι⟩ := h1_exists_gen (1 : Polynomial Ω) one_ne_zero
  have H : ∀ ξ, h1_res Λ ι 1 ξ = 0 := by
    intro ξ
    obtain ⟨p, hp, hd, hz⟩ := h1_one hK hl hζ 1 ι hι ξ
    obtain ⟨w, hw⟩ := h1_poly_root p hp fun a _ => hd a (by simp)
    obtain ⟨k, hk⟩ := hd 0 (by simp)
    apply h1_res_id 1
    rw [hz _ (RingHom.id _) (algebraMap _ _ (X ^ k * w)) (by
      rw [← map_pow, mul_pow, ← pow_mul, mul_comm k, ← hk, ← hw]; rfl), map_zero]
  exact ⟨fun a b => h1_gen hK hl hζ one_pos 1 one_ne_zero ι hι ((H a).trans (H b).symm)⟩
theorem h1_G_one :
    ∃ a : EtaleHypercohomology (done Λ (Sp (Localization.Away (X : Polynomial Ω)))) 1 → Λ, Function.Injective a := by
  obtain ⟨ι, hι⟩ := h1_exists_gen (X : Polynomial Ω) X_ne_zero
  have hζK := (hζ.map C).map (algebraMap _ (FractionRing (Polynomial Ω)))
  have hu : IsUnit (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) X) := IsUnit.mk0 _ (by simp)
  have hX : ∀ y, y ^ l ≠ algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) X := by
    intro y hy
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := Polynomial Ω)
      (Fact.out : l.Prime).pos (hy ▸ isIntegral_algebraMap : IsIntegral _ (y ^ l))
    rw [← hw, ← map_pow] at hy
    have := congrArg natDegree (IsFractionRing.injective _ _ hy)
    rw [natDegree_pow, natDegree_X] at this
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.eq_one_of_mul_eq_one_right this)
  have H : ∀ ξ, ∃ c : Λ, h1_res Λ ι 1 ξ = c • unitKummerClass Λ l hζK hu := by
    intro ξ
    obtain ⟨p, hp, hd, hz⟩ := h1_one hK hl hζ X ι hι ξ
    obtain ⟨w, hw⟩ := h1_poly_root p hp fun a ha => hd a (by simpa using ha)
    refine unitKummerClass_ker hζK hu hX _ fun F' _ φ s hs => hz F' φ (s ^ p.rootMultiplicity 0 * φ (algebraMap _ _ w)) ?_
    rw [mul_pow, ← pow_mul, mul_comm _ l, pow_mul, hs]
    conv_rhs => rw [hw]
    simp
  choose c hc using H
  exact ⟨c, fun a b hab => h1_gen hK hl hζ one_pos X X_ne_zero ι hι (by rw [hc, hc, hab])⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem h1_coef (l : ℕ) [Fact l.Prime] : Coef (ZMod l) l 1 := ⟨Fact.out, one_pos, ⟨by rw [pow_one]⟩⟩
theorem h1_tor (l : ℕ) [Fact l.Prime] : Tor (ZMod l) l := ⟨(Fact.out : l.Prime).ne_zero, ZMod.natCast_self l⟩
theorem kummer_zmod_prime_holds (l : ℕ) [Fact l.Prime] : h1_Kum (ZMod l) l := fun F _ _ hζ z => kummer_field F hζ z
theorem h1_prim_ex {l : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hl : (l : Ω) ≠ 0) : ∃ ζ : Ω, Prim l ζ := by
  have : NeZero (l : Ω) := ⟨hl⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω l
  exact ⟨ζ, h.pow_eq_one, fun i a b => IsUnit.mk0 _ (sub_ne_zero.2 (h.pow_ne_one_of_pos_of_lt a.ne' b))⟩
theorem h1_model {Ω : Type} [Field Ω] {A : SmallScheme₂} {f : A ⟶ Sp Ω} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) :
    ∃ e : Sp (Polynomial Ω) ⟶ A, IsIso e ∧ fn e t = toSpecGlobalSections _ Polynomial.X := by
  have h' := isA1_spec Ω
  obtain ⟨e, ⟨e1, e2⟩, -⟩ := h _ (specMapOfRingHom₂ (algebraMap Ω (Polynomial Ω))) fun _ => toSpecGlobalSections _ Polynomial.X
  obtain ⟨d, ⟨d1, d2⟩, -⟩ := h' _ f fun _ => t
  have e3 : fn e t = toSpecGlobalSections _ Polynomial.X := e2 ()
  have d3 : fn d (toSpecGlobalSections _ Polynomial.X) = t := d2 ()
  refine ⟨e, ⟨d, ?_, ?_⟩, e3⟩
  · refine (h' _ (specMapOfRingHom₂ (algebraMap Ω (Polynomial Ω))) fun _ => toSpecGlobalSections _ Polynomial.X).unique
      ⟨by rw [Category.assoc, d1, e1], fun _ => ?_⟩ ⟨by simp, fun _ => by simp [fn]; rfl⟩
    exact (h1_fn_comp e d _).trans ((congrArg (fn e) d3).trans e3)
  · refine (h _ f fun _ => t).unique ⟨by rw [Category.assoc, e1, d1], fun _ => ?_⟩ ⟨by simp, fun _ => by simp [fn]⟩
    exact (h1_fn_comp d e _).trans ((congrArg (fn d) e3).trans d3)
theorem h1_open_model {Ω : Type} [Field Ω] {A G : SmallScheme₂} (e : Sp (Polynomial Ω) ⟶ A) [IsIso e] (g : Polynomial Ω)
    (s : Γ(A, ⊤)) (hs : fn e s = toSpecGlobalSections _ g) (j : G ⟶ A) [IsOpenImmersion j] (hj : Set.range j = A.basicOpen s) :
    Nonempty (Sp (Localization.Away g) ≅ G) := by
  have : IsOpenImmersion (specMapOfRingHom₂ (algebraMap _ (Localization.Away g))) := IsOpenImmersion.of_isLocalization g
  refine ⟨IsOpenImmersion.isoOfRangeEq (specMapOfRingHom₂ (algebraMap _ (Localization.Away g)) ≫ e) j ?_⟩
  have e1 : Set.range (specMapOfRingHom₂ (algebraMap _ (Localization.Away g))) = e ⁻¹' A.basicOpen s := by
    have := e.preimage_basicOpen_top s
    refine (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).trans ?_
    refine .trans ?_ (congrArg SetLike.coe this).symm
    exact congrArg SetLike.coe
      ((congrArg _ hs).trans (basicOpen_eq_of_affine (R := .of (Polynomial Ω)) g)).symm
  rw [hj, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, e1,
    Set.image_preimage_eq _ e.surjective]
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hl : (l : Ω) ≠ 0) {A : SmallScheme₂} {f : A ⟶ Sp Ω}
  {t : Γ(A, ⊤)} (h : IsAffineLineOver f t)
include hl h
theorem subsingleton_cohomology_zmod_affineLine (n : ℤ) (hn : 0 < n) : Subsingleton (EtaleHypercohomology (done (ZMod l) A) n) := by
  have := h1_coef l
  have := h1_tor l
  obtain ⟨ζ, hζ⟩ := h1_prim_ex hl
  obtain ⟨e, _, -⟩ := h1_model h
  obtain ⟨i⟩ := h1_open_model e 1 1 (by simp) (𝟙 A) (by simp)
  have : Subsingleton (EtaleHypercohomology (done (ZMod l) (Sp (Localization.Away (1 : Polynomial Ω)))) n) := by
    rcases (show n = 1 ∨ 1 < n by omega) with rfl | h1
    · exact h1_A_one (kummer_zmod_prime_holds l) hl hζ
    · exact h1_van_two (kummer_zmod_prime_holds l) hl hζ 1 one_ne_zero n h1
  exact (h1_u_bij i.hom n).1.subsingleton
variable {G : SmallScheme₂} (j : G ⟶ A) [IsOpenImmersion j] (hj : Set.range j = A.basicOpen t)
include hj
theorem subsingleton_cohomology_zmod_Gm (n : ℤ) (hn : 1 < n) : Subsingleton (EtaleHypercohomology (done (ZMod l) G) n) := by
  have := h1_coef l
  have := h1_tor l
  obtain ⟨ζ, hζ⟩ := h1_prim_ex hl
  obtain ⟨e, _, he⟩ := h1_model h
  obtain ⟨i⟩ := h1_open_model e _ t he j hj
  have := h1_van_two (kummer_zmod_prime_holds l) hl hζ _ Polynomial.X_ne_zero n hn
  exact (h1_u_bij i.hom n).1.subsingleton
theorem card_cohomology_one_zmod_Gm_le : Finite (EtaleHypercohomology (done (ZMod l) G) 1) ∧ Nat.card (EtaleHypercohomology (done (ZMod l) G) 1) ≤ l := by
  have := h1_coef l
  have := h1_tor l
  obtain ⟨ζ, hζ⟩ := h1_prim_ex hl
  obtain ⟨e, _, he⟩ := h1_model h
  obtain ⟨i⟩ := h1_open_model e _ t he j hj
  obtain ⟨a, ha⟩ := h1_G_one (kummer_zmod_prime_holds l) hl hζ
  have hi := ha.comp (h1_u_bij i.hom 1).1
  exact ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective _ hi).trans (Nat.card_zmod l).le⟩
end EtaleCohomologyTheory
end
end
