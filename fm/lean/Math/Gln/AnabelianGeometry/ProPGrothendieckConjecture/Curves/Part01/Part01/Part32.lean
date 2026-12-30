import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part53
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
section
variable {F F' : Type} [Field F] [Field F']
theorem isIntegralElem_of_isIntegral_map (ε : F →+* F') (R : Subring F) {b : F'} (h : IsIntegral (R.map ε) b) : (ε.comp R.subtype).IsIntegralElem b := by
  obtain ⟨P, m, e⟩ := h
  let φ := R.equivMapOfInjective ε ε.injective
  refine ⟨P.map φ.symm.toRingHom, m.map _, ?_⟩
  rw [eval₂_map, ← e]
  congr 1
  exact RingHom.ext (φ.surjective.forall.2 fun r => congrArg (fun z : R => ε z) (φ.symm_apply_apply r))
theorem isIntegral_map_subring_iff₂ (ε : F →+* F') (R : Subring F) {a : F} : IsIntegral (R.map ε) (ε a) ↔ IsIntegral R a :=
  ⟨fun h => let ⟨P, m, e⟩ := isIntegralElem_of_isIntegral_map ε R h; ⟨P, m, ε.injective ((hom_eval₂ P _ ε a).trans (e.trans (map_zero ε).symm))⟩,
    fun h => h.map_of_comp_eq (R.equivMapOfInjective ε ε.injective).toRingHom ε (RingHom.ext fun _ => rfl)⟩
variable [Algebra (Qb p) F] [Algebra (Qb p) F'] {ε : F →ₐ[Qb p] F'} {L : IntermediateField (Qb p) F} {W : ValuationSubring F} {W' : ValuationSubring F'} {x a : F} (h : ∀ a, ε a ∈ W' ↔ a ∈ W)
include h
theorem map_mem_Lr_map_iff : ε a ∈ ModelLocalRing (L.map ε) (ε x) W' ↔ a ∈ ModelLocalRing L x W := ⟨fun m => let ⟨_, n, e⟩ := exists_mem_Lr_map_eq h m; ε.injective e ▸ n, fun ⟨y, y1, y2, c, c1, c2, c3⟩ =>
  ⟨ε y, (h y).2 y1, y2.imp (congrArg ε) fun e => (congrArg ε e).trans (map_inv₀ ε x), ε c, map_mem_Ch_iff.2 c1, (compatibility₄ h).eq_one_iff_eq_one.2 c2, map_mul ε a c ▸ map_mem_Ch_iff.2 c3⟩⟩
theorem exists_smul_isIntegral_map_iff : (∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing (L.map ε) (ε x) W')) (c • ε a)) ↔ ∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing L x W)) (c • a) := by
  rw [show ModelLocalRing (L.map ε) (ε x) W' = ε.toRingHom '' ModelLocalRing L x W from Set.ext fun _ => ⟨exists_mem_Lr_map_eq h, by rintro ⟨b, m, rfl⟩; exact (map_mem_Lr_map_iff h).2 m⟩, ← RingHom.map_closure]
  exact exists_congr fun c => and_congr_right' (map_smul ε c a ▸ isIntegral_map_subring_iff₂ ε.toRingHom _)
open Classical in
theorem exists_ptN_extension {A : Subring F'} (hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (L.map ε) (ε x) W') {z} (n : pointCondition p W (A.comap ε.toRingHom) z) : ∃ z', pointCondition p W' A z' ∧ ∀ a, ε a ∈ ptR p A → z' (ε a) = z a := by
  have hB : ∀ {a}, a ∈ A.comap ε.toRingHom ↔ a ∈ ModelLocalRing L x W := hA.trans (map_mem_Lr_map_iff h)
  have r : ∀ a, ε a ∈ ptR p A ↔ a ∈ ptR p (A.comap ε.toRingHom) := fun a => (pt_rw hA).symm.trans ((exists_smul_isIntegral_map_iff h).trans (pt_rw hB))
  let f := ε.toRingHom.restrict _ _ fun a => (r a).2
  have l : ptM p A ≤ (ptR p (A.comap ε.toRingHom)).map ε.toRingHom := pt_MU (fun b m => let ⟨a, o, e⟩ := exists_mem_Lr_map_eq h (hA.1 m); ⟨a, le_discRing₂ (hB.2 o), e⟩) fun c => ⟨_, discSubring_le_discRing (pt_cM hB c), ε.commutes c⟩
  obtain ⟨χ, g⟩ := OpenSubgroupCriterionThirdCase.exists_ringHom_extend_of_isIntegral₂ f (fun a b e => Subtype.ext (ε.injective (congrArg Subtype.val e))) (fun b => by
    obtain ⟨P, m, e⟩ := isIntegralElem_of_isIntegral_map _ _ (IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id F') rfl b.2)
    exact ⟨P, m, Subtype.ext ((hom_eval₂ P f (ptR p A).subtype b).trans e)⟩) n.h
  let y : F' → ℂ_[p] := fun a => if m : a ∈ ptR p A then χ ⟨a, m⟩ else 0
  have z1 : ∀ a m, y a = χ ⟨a, m⟩ := fun a m => dif_pos m
  have z2 : ∀ a, ε a ∈ ptR p A → y (ε a) = z a := fun a m => (z1 _ m).trans (g ⟨a, (r a).1 m⟩)
  refine ⟨y, ⟨fun c => by rw [← ε.commutes, z2 _ ((r _).2 (discSubring_le_discRing (pt_cM hB c))), n.1], fun a m b o => ?_, fun b m o => ?_⟩, z2⟩
  · rw [z1 a m, z1 b o, z1 _ (add_mem m o), z1 _ (mul_mem m o), ← map_add, ← map_mul]
    exact ⟨rfl, rfl⟩
  · obtain ⟨a, -, rfl⟩ := exists_mem_Lr_map_eq h (hA.1 m)
    rw [z2 a (le_discRing₂ m)]
    exact n.2.2 a m ((valuation_map_lt_one_iff h).1 o)
end
variable {Y Y' : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {π : Y.Q →* Y'.Q}
theorem exists_Sb_of_surjective (T : BranchedGaloisCover (Qb p) Y.Q) (c : Continuous π) (s : Function.Surjective π) : ∃ T' ι, IsKernelFixedSubtower T π T' ι := by
  obtain ⟨T', ι, a, b⟩ := allQuotientTowerExists_holds (Qb p) Y'.Q Y.Q T ⊤ (π.comp (Subgroup.subtype _)) isOpen_univ (c.comp continuous_subtype_val) (s.comp fun d => ⟨⟨d, trivial⟩, rfl⟩)
  exact ⟨T', ι, c, s, SetLike.ext fun y => (b y).trans ⟨fun h => (tower_mem_fixedField_iff T _ y).2 fun d m => h ⟨d, trivial⟩ m, fun h d => (tower_mem_fixedField_iff T _ y).1 h d.1⟩, fun d => a ⟨d, trivial⟩⟩
variable {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι : T'.KK →ₐ[Qb p] T.KK} {v' : AbsoluteValue T'.KK ℝ} {x s a : T'.KK} {W : ValuationSubring T.KK} {N : Subfield T.KK} (sb : IsKernelFixedSubtower T π T' ι)
variable (ι) in
theorem subtower_map_injective : Function.Injective ι := ι.injective
include sb
theorem map_fx_eq_fx_comap (O : Subgroup Y'.Q) : (fx (Qb p) T'.af O).map ι = fx (Qb p) T.af (O.comap π) := SetLike.ext fun y => ⟨by
  rintro ⟨a, m, rfl⟩
  exact (tower_mem_fixedField_iff T _ _).2 fun d o => (sb.2.2.2 d a).symm.trans (congrArg ι ((tower_mem_fixedField_iff T' _ _).1 m _ o)), fun m => by
  obtain ⟨a, rfl⟩ := exists_eq_of_mem_fixedField_of_ker_le sb (MonoidHom.ker_le_comap _ _) m
  exact apply_mem_map_intermediateField_iff₂.2 (mem_fx_of_map_mem_fx sb (fun _ => id) m)⟩
theorem map_fx_top : (fx (Qb p) T'.af ⊤).map ι = fx (Qb p) T.af ⊤ := by rw [map_fx_eq_fx_comap sb, Subgroup.comap_top]
theorem map_mem_Lr_fx_iff_comap : ι a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) (ι x) W ↔ a ∈ ModelLocalRing (fx (Qb p) T'.af ⊤) x (W.comap ι.toRingHom) := map_fx_top sb ▸ map_mem_Lr_map_iff fun _ => .rfl
theorem map_mem_Rw_iff : ι a ∈ OrdinaryDiscRegularFunctions T (ι x) W ↔ a ∈ OrdinaryDiscRegularFunctions T' x (W.comap ι.toRingHom) := by
  rw [OrdinaryDiscRegularFunctions, ← map_fx_top sb]
  exact exists_smul_isIntegral_map_iff fun _ => .rfl
theorem exists_ringAut_restrict_of_commute (Φ : RingAut T.KK) (c : ∀ q, Commute Φ (T.af q)) : ∃ Φ' : RingAut T'.KK, ∀ a, ι (Φ' a) = Φ (ι a) := by
  have k : ∀ Φ : RingAut T.KK, (∀ q, Commute Φ (T.af q)) → ∀ a, ∃ b, ι b = Φ (ι a) := fun Φ c a => exists_eq_of_mem_fixedField_of_ker_le sb le_rfl ((tower_mem_fixedField_iff T _ _).2 fun d o =>
    (DFunLike.congr_fun (c d).eq _).symm.trans (congrArg Φ ((tower_mem_fixedField_iff T _ _).1 (sb.2.2.1.le ⟨a, rfl⟩) d o)))
  choose f hf using k Φ c
  choose g hg using k Φ⁻¹ fun q => (c q).inv_left
  exact ⟨⟨⟨f, g, fun a => subtower_map_injective ι (by rw [hg, hf]; exact Φ.symm_apply_apply _), fun a => subtower_map_injective ι (by rw [hf, hg]; exact Φ.apply_symm_apply _)⟩,
    fun a b => subtower_map_injective ι (by simp only [hf, map_mul]), fun a b => subtower_map_injective ι (by simp only [hf, map_add])⟩, hf⟩
theorem Md_comap_of_Nk (md : IsModelSubfield T N) (nk : SubfieldSubgroupRelation T N π.ker) : IsModelSubfield T' (N.comap ι.toRingHom) := by
  obtain ⟨⟨B, hB⟩, ad, no⟩ := md
  have im : ∀ z ∈ N, ∃ a, ι a = z := fun z m => exists_eq_of_mem_fixedField_of_ker_le sb le_top (ad.le (subset_adjoin _ _ m))
  have i1 : ι '' (N.comap ι.toRingHom : Set T'.KK) = N := Set.image_preimage_eq_of_subset im
  refine ⟨⟨B.preimage ι ι.injective.injOn, ?_⟩, IntermediateField.map_injective ι (by rw [adjoin_map, i1, ad, map_fx_top sb]), ?_⟩
  · rw [← Subfield.comap_map ι.toRingHom (Subfield.closure _), RingHom.map_field_closure, Set.image_union, ← Set.range_comp, Finset.coe_preimage]
    refine congrArg _ (hB.trans (congrArg _ (congrArg₂ _ (Set.image_preimage_eq_of_subset fun z m => im z (hB.ge (Subfield.subset_closure (.inl m)))).symm (congrArg _ (funext fun c => (ι.commutes _).symm)))))
  let E := (fx (Qb p) T.af π.ker).toSubfield.toIntermediateField (K := N) fun z => sb.2.2.1.le (im z z.2)
  have : Normal N E := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨z, m, rfl⟩
    exact nk σ z m
  let f := RingEquiv.ofBijective (ι.toRingHom.restrict (N.comap ι.toRingHom) N fun _ => id) ⟨fun a b e => Subtype.ext (ι.injective (congrArg Subtype.val e)), fun ⟨z, m⟩ => by
    obtain ⟨a, rfl⟩ := im z m
    exact ⟨⟨a, m⟩, rfl⟩⟩
  let g := RingEquiv.ofBijective (ι.toRingHom.codRestrict E fun a => sb.2.2.1.le ⟨a, rfl⟩) ⟨fun a b e => ι.injective (congrArg Subtype.val e), fun ⟨z, m⟩ => (exists_eq_of_mem_fixedField_of_ker_le sb le_rfl m).imp fun _ => Subtype.ext⟩
  exact Normal.of_equiv_equiv (f := f.symm) (g := g.symm) (RingHom.ext (f.surjective.forall.2 fun a => (congrArg Subtype.val (f.symm_apply_apply a)).trans (g.symm_apply_apply a).symm))
variable (hv : ∀ a, v (ι a) = v' a)
include hv
theorem coordinate_comap_of_isometric (na : IsNonarchimedean v) (iso : ∀ d a, v (T.af d a) = v a) (co : IsUnbranchedDiscParameter T v (ι x) W (ι s)) : IsUnbranchedDiscParameter T' v' x (W.comap ι.toRingHom) s := by
  obtain ⟨⟨w1, w2, w3, b, b1, b2⟩, ⟨l, u1, u2, u3⟩, ur⟩ := co
  have h : ∀ a, ι a ∈ W ↔ a ∈ W.comap ι.toRingHom := fun _ => .rfl
  refine ⟨⟨fun a m => hv a ▸ w1 _ m, fun a m => w2 _ ((hv a).trans_lt m), fun c m => (h _).1 ((ι.commutes c).symm ▸ w3 c m), by_contra fun n => ?_⟩,
    ⟨(map_mem_Lr_fx_iff_comap sb).1 l, apply_mem_map_intermediateField_iff₂.1 ((map_fx_top sb).ge u1), (valuation_map_lt_one_iff h).1 u2, fun a m o => (compatibility₄ h a s).1 (u3 _ ((map_fx_top sb).le (apply_mem_map_intermediateField_iff₂.2 m)) ((valuation_map_lt_one_iff h).2 o))⟩, fun V => sb.2.1.forall.2 fun d z k => ?_⟩
  · obtain ⟨R, r1, -⟩ := exists_valuationSubring_of_isNonarchimedean v na
    obtain ⟨d, -, e⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T ⊤ W R fun z m => ⟨fun o => (r1 z).2 (w1 z o), fun o => by
      obtain ⟨a, rfl⟩ := exists_eq_of_mem_fixedField_of_ker_le sb le_top m
      exact by_contra fun i => n ⟨a, hv a ▸ (r1 _).1 o, i⟩⟩
    exact b2 ((e b).1 ((r1 _).2 ((iso d b).trans_le b1)))
  have hr : ∀ y, y ∈ Set.range ι ↔ ∀ d ∈ (π.comp (⊤ : Subgroup Y.Q).subtype).ker, T.af d y = y := fun y =>
    (SetLike.ext_iff.1 sb.2.2.1 y).trans ((tower_mem_fixedField_iff T _ y).trans ⟨fun h d m => h d m, fun h d m => h ⟨d, trivial⟩ m⟩)
  have hc := sb.1.comp (continuous_subtype_val (p := (· ∈ (⊤ : Subgroup Y.Q))))
  obtain ⟨O, o⟩ := (quo_orb hr isOpen_univ hc).1 ⟨V, fun c => z.1.2 _ (isAlgebraic_algebraMap c), z.1.1⟩
  obtain ⟨w, e, m⟩ := quo_up (bf := T'.af) (fun d => sb.2.2.2 d) hr isOpen_univ hc (v := ⟨d, trivial⟩) o o fun a => (k a).symm
  have := ur O.1 w (map_fx_top sb ▸ Sz_map₂ h (SetLike.ext_iff.1 o) (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed O.2.2 O.2.1) z) fun a => (m a).symm
  exact e.symm.trans ((congrArg π this).trans (map_one π))
theorem Tm_comap (kI : ∀ d ∈ π.ker, d ∈ DistinguishedElements T v) (hI : DistinguishedElements T' v' = π '' DistinguishedElements T v) {A : Subring T.KK} (hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) (ι x) W) {n} (tm : Tm T v (ι x) W (ι s) N n) :
    Tm T' v' x (W.comap ι.toRingHom) s (N.comap ι.toRingHom) n := by
  obtain ⟨Φ, ⟨z1, z2, z3⟩, ⟨k1, k2⟩, fs, g, g1, g2, g3⟩ := tm
  obtain ⟨Ψ, e⟩ := exists_ringAut_restrict_of_commute sb Φ z2
  have h : ∀ a, ι a ∈ W ↔ a ∈ W.comap ι.toRingHom := fun _ => .rfl
  have cg : ∀ {g : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p}, (∀ c, Φ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (g c) := fun o c => subtower_map_injective ι (by rw [e, ι.commutes, ι.commutes, o])
  have fi : ∀ a, (∀ d ∈ DistinguishedElements T' v', T'.af d a = a) ↔ ∀ d ∈ DistinguishedElements T v, T.af d (ι a) = ι a := fun a => by
    simp only [hI, Set.forall_mem_image, ← sb.2.2.2, (subtower_map_injective ι).eq_iff]
  have hR : OrdinaryDiscRegularFunctions T (ι x) W = ptR p A := Set.ext fun _ => pt_rw hA
  have hR' : OrdinaryDiscRegularFunctions T' x (W.comap ι.toRingHom) = ptR p (A.comap ι.toRingHom) := Set.ext fun _ => pt_rw (hA.trans (map_mem_Lr_fx_iff_comap sb))
  refine ⟨Ψ, ⟨fun a m => ι.injective ((e a).trans (z1 _ m)), sb.2.1.forall.2 fun q => RingEquiv.ext fun a => subtower_map_injective ι ?_, fun a => by rw [← hv, ← hv, e, z3]⟩,
    ⟨Set.ext (Ψ.surjective.forall.2 fun a => by rw [Ψ.injective.mem_set_image, ← map_mem_Rw_iff sb, ← map_mem_Rw_iff sb, e, ← Φ.injective.mem_set_image, k1]), fun z ⟨⟨n1, n2, n3⟩, n4⟩ => ?_⟩,
    ι.injective ((e s).trans fs), g, cg g1, fun c m => by rw [← hv, map_sub, e, ι.commutes]; exact g2 c m, g3⟩
  · rw [RingAut.mul_apply, RingAut.mul_apply, e, sb.2.2.2, sb.2.2.2, e]
    exact DFunLike.congr_fun (z2 q).eq _
  rw [hR'] at n2
  obtain ⟨y, ⟨y1, y2, y3⟩, y4⟩ := exists_ptN_extension h (hA.trans (by rw [map_fx_top sb])) (z := z) ⟨n1, n2, fun a m => n3 a ((map_mem_Lr_fx_iff_comap sb).1 (hA.1 m))⟩
  obtain ⟨u, ⟨⟨u1, u2, u3⟩, u4⟩, j, j1, j2⟩ := k2 y ⟨⟨y1, hR ▸ y2, fun a m => y3 a (hA.2 m)⟩, fun b m f o => by
    obtain ⟨a, rfl⟩ := exists_eq_of_mem_fixedField_of_ker_le sb le_rfl ((tower_mem_fixedField_iff T _ b).2 fun d i => f d (kI d i))
    rw [y4 a (hR.le m)]
    exact n4 a ((map_mem_Rw_iff sb).1 m) ((fi a).2 f) ((valuation_map_lt_one_iff h).1 o)⟩
  exact ⟨u ∘ ι, ⟨⟨fun c => (congrArg u (ι.commutes c)).trans (u1 c), fun a m b o => by
    simpa only [Function.comp, map_add, map_mul] using u2 _ ((map_mem_Rw_iff sb).2 m) _ ((map_mem_Rw_iff sb).2 o), fun a m o => u3 _ ((map_mem_Lr_fx_iff_comap sb).2 m) ((valuation_map_lt_one_iff h).2 o)⟩,
    fun a m f o => u4 _ ((map_mem_Rw_iff sb).2 m) ((fi a).1 f) ((valuation_map_lt_one_iff h).2 o)⟩, j, cg j1, fun a m => by
      rw [Function.comp_apply, e, j2 _ ((map_mem_Rw_iff sb).2 m), y4 a (hR.le ((map_mem_Rw_iff sb).2 m))]⟩
end ProPGrothendieck.CurveTowers.A.P
