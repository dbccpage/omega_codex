import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Statement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
noncomputable section
open scoped Classical
namespace ArtinAllFields.RankOneForms.ClassFieldTheory₄
open NumberField Function WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R
open ArtinSoluble (Qb GQ QPlace)
open ArtinSoluble.C.Zeta (pl)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt place_surjective₂)
open ArtinAllFieldsProofs.Z (FinitePlaceType FiniteAdeles₆ cls clKer IsUnif)
open ArtinAllFieldsProofs.Z.G (galKer IsRec)
variable {k L : IntermediateField ℚ Qb} [NumberField k] [NumberField L] {S : Set (FinitePlaceType k)}

variable (S) in
def mu : WeilDeligneTheory.IdeleGroup₄ k →* ArtinAllFieldsProofs.Z.Gal k S := (QuotientGroup.mk' (clKer k S)).comp (.snd _ _)

theorem continuous_mu : Continuous (mu S) := QuotientGroup.continuous_mk.comp continuous_snd

theorem mu_principal₂ (a : kˣ) : mu S (WeilDeligneTheory.principalIdele₄ k a) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨a, Units.ext rfl⟩))

theorem valuation_eq_exp_neg_order₄ {v : FinitePlaceType k} (b : (v.adicCompletion k)ˣ) : Valued.v b.1 = WithZero.exp (-od b) := by
  rw [od, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 b.ne_zero)]

theorem mu_unit {v} (n : v ∉ S) {b : (v.adicCompletion k)ˣ} (h : od b = 0) : mu S (atF v b) = 1 := by
  obtain ⟨-, e, o⟩ := localIdele_spec v b
  refine (QuotientGroup.eq_one_iff (atF v b).2).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure fun w => ?_)))
  obtain rfl | ne := eq_or_ne w v
  · exact ⟨fun m => (n m).elim, fun _ => by rw [e, valuation_eq_exp_neg_order₄, h]; rfl⟩
  · rw [o w ne]; exact ⟨fun _ => rfl, fun _ => Valuation.map_one _⟩

theorem galKer_le {A : Type} [Group A] [TopologicalSpace A] [T2Space A] (cm : ∀ a b : A, a * b = b * a) {θ : k.fixingSubgroup →* A} (c : Continuous θ)
    (h : ∀ u, pl k u ∉ S → ∀ g : k.fixingSubgroup, g.1 ∈ u.I → θ g = 1) : galKer k S ≤ θ.ker :=
  letI : CommGroup A := { mul_comm := cm }
  Subgroup.topologicalClosure_minimal _ (sup_le (Abelianization.commutator_subset_ker θ)
    (Subgroup.normalClosure_le_normal fun g ⟨u, n, m⟩ => h u (fun e => n _ e rfl) g m)) (isClosed_eq c continuous_const)

theorem mk_inertia {u} (n : pl k u ∉ S) {g : k.fixingSubgroup} (m : g.1 ∈ u.I) : (QuotientGroup.mk g : _ ⧸ galKer k S) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_normalClosure
    ⟨u, fun w h e => n ((IsDedekindDomain.HeightOneSpectrum.ext e : pl k u = w) ▸ h), m⟩)))

theorem quot_comm (a b : k.fixingSubgroup ⧸ galKer k S) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact QuotientGroup.eq.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (QuotientGroup.eq.1 (mul_comm (Abelianization.of a) (.of b)))))

local instance closed_galKer : IsClosed (galKer k S : Set k.fixingSubgroup) := Subgroup.isClosed_topologicalClosure _

theorem exists_sym (u : QPlace) (b : ((pl k u).adicCompletion k)ˣ) : ∃ w : (pt k u).W, WeilDeligneTheory.weilReciprocityMap _ w = b ∧ WeilDeligneTheory.IsDeg k u.ideal w.1 (-od b) := by
  obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (pt k u) b
  refine ⟨w, rfl, ?_⟩
  convert (open WeilDeligneTheory in isDeg_deg w.2)
  exact neg_eq_iff_eq_neg.2 (ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (pt k u) w)

theorem hasDeg_unique {u : QPlace} {a b : GQ} {n} : ArtinSoluble.Z.HasDeg u a n → ArtinSoluble.Z.HasDeg u b n → a⁻¹ * b ∈ u.I := fun ⟨φ, hφ, x⟩ ⟨ψ, hψ, y⟩ => by
  have dg {φ} (h : u.IsFrob φ) := open WeilDeligneTheory in isDeg_iff (k := ⊥) (P := u.ideal) (φ := φ⁻¹) (g := b) (n := -n) (ArtinSoluble.QPlace.isFrob_iff_isFrob_ideal_inv.1 h)
  have z : _ ∈ u.I := ((dg hφ).1 ((dg hψ).2 ⟨show _ ∈ u.I by simpa using y, IntermediateField.fixingSubgroup_bot.ge trivial⟩)).1
  simpa [mul_assoc] using mul_mem (inv_mem x) z

theorem exists_artinSymbol_lift (y : (FiniteAdeles₆ k)ˣ) : ∃ g : k.fixingSubgroup, WeilDeligneTheory.globalArtinMap₂ k (1, y) = WeilDeligneTheory.toAb g := toAb_surj _

theorem continuous_atF (v : FinitePlaceType k) : Continuous (atF v) := by
  have c : Continuous fun b => (atF v b).2.1 := by
    refine (RestrictedProduct.continuous_inclusion (R := fun w : FinitePlaceType k => w.adicCompletion k) (A := fun w => w.adicCompletionIntegers k)
      (Filter.le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite)).comp
      (f := fun b => ⟨fun w => (atF v b).2.1 w, fun w n => show (atF v b).2.1 w ∈ w.adicCompletionIntegers k by rw [(localIdele_spec v b).2.2 w n]; exact one_mem _⟩)
      (RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun w => ?_))
    obtain rfl | n := eq_or_ne w v
    exacts [Units.continuous_val.congr fun b => (localIdele_spec w b).2.1.symm, continuous_const.congr fun b => ((localIdele_spec v b).2.2 w n).symm]
  exact continuous_prodMk.2 ⟨continuous_const.congr fun b => (localIdele_spec v b).1.symm, Continuous.of_coeHom_comp (f := (MonoidHom.snd _ _).comp (atF v)) c⟩

theorem mem_all (fin : S.Finite) {Z : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)} (o : IsOpen (Z : Set (WeilDeligneTheory.IdeleGroup₄ k))) (inf : ∀ a, (a, 1) ∈ Z) (pr : ∀ a, WeilDeligneTheory.principalIdele₄ k a ∈ Z)
    (h : ∀ v ∉ S, ∀ b, atF v b ∈ Z) (x) : x ∈ Z := by
  obtain rfl | ⟨v, m⟩ := S.eq_empty_or_nonempty; exact mem_of_loc (Z.isClosed_of_isOpen o) (inf _) fun v => h v id _
  obtain ⟨a, ha⟩ := (ArtinSoluble.Z.K.Ad.denseRange_algebraMap (k := k)).exists_mem_open
    (s := ⋂ v ∈ S, (fun z : FiniteAdeles₆ k => z v) ⁻¹' (Units.val '' {b | atF v ((WeilDeligneTheory.evI v x)⁻¹ * b) ∈ Z}))
    (fin.isOpen_biInter fun v _ => (Units.isOpenEmbedding_val.isOpenMap _ (o.preimage ((continuous_atF v).comp (continuous_const_mul _)))).preimage (ArtinSoluble.Z.K.Ad.continuous_ev v))
    ⟨x.2.1, Set.mem_iInter₂.2 fun v _ => ⟨WeilDeligneTheory.evI v x, by rw [Set.mem_setOf_eq, inv_mul_cancel, MonoidHom.map_one]; exact Z.one_mem, rfl⟩⟩
  rw [Set.mem_iInter₂] at ha
  obtain ⟨a, rfl⟩ : IsUnit a := Ne.isUnit fun e => by obtain ⟨b, -, z⟩ := ha v m; rw [e, RingHom.map_zero] at z; exact b.ne_zero z
  refine Z.inv_mem_iff.1 ((Z.mul_mem_cancel_right (pr a)).1 (mem_of_loc (Z.isClosed_of_isOpen o) (inf _) fun v => ?_))
  by_cases m : v ∈ S; swap; exact h v m _
  obtain ⟨b, z, e⟩ := ha v m
  obtain rfl : b = WeilDeligneTheory.evI v (WeilDeligneTheory.principalIdele₄ k a) := Units.ext e
  rwa [MonoidHom.map_mul, MonoidHom.map_inv]

theorem eq_one (fin : S.Finite) {f : ArtinAllFieldsProofs.Z.Gal k S →* ArtinAllFieldsProofs.Z.Gal k S} (c : Continuous f) (h : ∀ v ∉ S, ∀ b, od b = 1 → f (mu S (atF v b)) = 1) (y) : f (cls k S y) = 1 := by
  obtain ⟨_, _, _⟩ := ArtinAllFieldsProofs.Z.U.headProfinite_holds k S
  by_contra ne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := f (cls k S y))) (Ne.symm ne)
  have m {a} (e : f (mu S a) = 1) : a ∈ U.toSubgroup.comap (f.comp (mu S)) := by rw [Subgroup.mem_comap, MonoidHom.comp_apply, e]; exact Subgroup.one_mem _
  refine hU (mem_all fin (Z := U.toSubgroup.comap (f.comp (mu S))) (U.isOpen'.preimage (c.comp continuous_mu)) (fun _ => m f.map_one)
    (fun a => m (by rw [mu_principal₂, f.map_one])) (fun v n b => m ?_) (1, y)) rfl
  obtain ⟨a, e⟩ := ArtinSoluble.C.Zeta.HeckeSeries₂.ord_surj v 1
  obtain ⟨π, e⟩ : ∃ π : (v.adicCompletion k)ˣ, od π = 1 := ⟨_, (ArtinSoluble.C.Zeta.ArtinReciprocity.od_inc_eq_ord v a).trans e⟩
  have z := congrArg f (mu_unit n (b := b * π ^ (-od b)) (by rw [completion_ord_mul, completion_ord_zpow, e]; ring))
  simpa only [MonoidHom.map_mul, MonoidHom.map_zpow, h v n π e, one_zpow, mul_one, MonoidHom.map_one] using z

variable [IsTotallyComplex k]

theorem noReal (w : {w : InfinitePlace k // w.IsReal}) : False := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2

theorem phi_fin (a : WeilDeligneTheory.IdeleGroup₄ k) : WeilDeligneTheory.globalArtinMap₂ k a = WeilDeligneTheory.globalArtinMap₂ k (1, a.2) := by
  obtain ⟨⟨a, b⟩, x⟩ := a
  obtain rfl : a = 1 := funext fun w => (noReal w).elim
  exact (congrArg _ (Prod.fst_mul_snd _).symm).trans ((MonoidHom.map_mul ..).trans (mul_eq_right.2 ((globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2.2 _)))

variable (S) in
theorem exists_hom : ∃ r : ArtinAllFieldsProofs.Z.Gal k S →* k.fixingSubgroup ⧸ galKer k S, Continuous r ∧
    (∀ a (g : k.fixingSubgroup), WeilDeligneTheory.globalArtinMap₂ k a = WeilDeligneTheory.toAb g → r (mu S a) = (QuotientGroup.mk g)⁻¹) ∧
    ∀ u b a, WeilDeligneTheory.IsLocalIdeleAtFinitePlace (pl k u) b a → ∃ g : k.fixingSubgroup, WeilDeligneTheory.IsDeg k u.ideal g.1 (-od b) ∧ r (mu S a) = QuotientGroup.mk g := by
  let _ : CommGroup (k.fixingSubgroup ⧸ galKer k S) := { mul_comm := quot_comm }
  have c : Continuous (QuotientGroup.mk' (galKer k S)) := QuotientGroup.continuous_mk
  obtain ⟨Φ, cΦ, -, e⟩ := hecke_lift (k := k) c
  have sp := hecke_spec (k := k) c
  have lo := hecke_loc (k := k) ClassFieldsTheory.classFieldTheory_of_reciprocity c
  generalize WeilDeligneTheory.hecke k (QuotientGroup.mk' (galKer k S)) = H at e sp lo
  have cH : Continuous H := (cΦ.comp (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1).inv.congr fun a => (e a).symm
  have fin (a : WeilDeligneTheory.IdeleGroup₄ k) : H (1, a.2) = H a := by rw [e, e, ← phi_fin]
  have loc u b a (h : WeilDeligneTheory.IsLocalIdeleAtFinitePlace (pl k u) b a) : ∃ g : k.fixingSubgroup, WeilDeligneTheory.IsDeg k u.ideal g.1 (-od b) ∧ H a = QuotientGroup.mk g := by
    obtain ⟨w, rfl, dg⟩ := exists_sym u b
    exact ⟨⟨w, dg.1⟩, dg, lo (pl k u) u.ideal u.isMaximal rfl w _ a rfl h⟩
  have c' : Continuous (H.comp (.inr _ _)) := cH.comp (.prodMk_right 1)
  refine ⟨QuotientGroup.lift _ (H.comp (.inr _ _)) (Subgroup.topologicalClosure_minimal _ (sup_le ?_ ((Subgroup.closure_le _).2 fun y h => ?_))
    (isClosed_eq c' continuous_const)), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c', fun a g h => (fin a).trans (sp a g h),
    fun u b a h => (loc u b a h).imp fun _ h => ⟨h.1, (fin a).trans h.2⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact (fin (WeilDeligneTheory.principalIdele₄ k a)).trans (by rw [e, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1, Φ.map_one, inv_one])
  refine mem_of_loc (Z := H.ker) (a := (1, y)) (isClosed_eq cH continuous_const) (Subgroup.one_mem _) ((place_surjective₂ k).forall.2 fun u => ?_)
  by_cases m : pl k u ∈ S
  · rw [show WeilDeligneTheory.evI (pl k u) (1, y) = 1 from Units.ext ((h _).1 m), MonoidHom.map_one]; exact Subgroup.one_mem _
  obtain ⟨g, dg, z⟩ := loc u _ _ (localIdele_spec _ (WeilDeligneTheory.evI (pl k u) (1, y)))
  rw [show od (WeilDeligneTheory.evI (pl k u) (1, y)) = 0 from congrArg (-WithZero.log ·) ((h _).2 m)] at dg
  exact z.trans (mk_inertia m ((open WeilDeligneTheory in isDeg_zero).1 dg).1)

theorem exists_equiv {A G : Type} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G] {N : Subgroup G} [N.Normal] {r : A →* G ⧸ N} {θ : G →* A}
    (le : N ≤ θ.ker) (l : LeftInverse (QuotientGroup.lift _ θ le) r) (s : Surjective r) (c : Continuous r) (cθ : Continuous θ) :
    ∃ e : A ≃* G ⧸ N, Continuous e ∧ Continuous e.symm ∧ ∀ x, e x = r x :=
  ⟨⟨⟨r, _, l, l.rightInverse_of_surjective s⟩, r.map_mul⟩, c, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 cθ, fun _ => rfl⟩

omit [IsTotallyComplex k] in
theorem cls_eq (y) : cls k S y = mu S (1, y) := rfl

omit [IsTotallyComplex k] in
theorem unif_spec {v y} (h : IsUnif k v y) : ∃ b, WeilDeligneTheory.IsLocalIdeleAtFinitePlace v b (1, y) ∧ od b = 1 := by
  obtain ⟨b, e⟩ : ∃ b : (v.adicCompletion k)ˣ, y.1 v = b := ⟨WeilDeligneTheory.evI v (1, y), rfl⟩
  exact ⟨b, ⟨rfl, e, h.2⟩, by rw [od, ← e, h.1]; rfl⟩

omit [IsTotallyComplex k] in
theorem frob_eq {u} (n : pl k u ∉ S) {g φ : k.fixingSubgroup} (dg : WeilDeligneTheory.IsDeg k u.ideal g.1 (-1)) (fr : ArtinSoluble.Z.IsFrob k.fixingSubgroup u φ.1) :
    (QuotientGroup.mk g : _ ⧸ galKer k S) = QuotientGroup.mk φ := by
  have h := hasDeg_unique (ArtinSoluble.C.Zeta.ArtinReciprocity.isFrob (F := k) dg).2 fr.2
  rw [← inv_mul_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  exact mk_inertia n (by rwa [Subgroup.coe_mul, Subgroup.coe_inv])

variable (S) in
theorem exists_rec : ∃ r, IsRec k S r ∧ ∀ y (g : k.fixingSubgroup), WeilDeligneTheory.globalArtinMap₂ k (1, y) = WeilDeligneTheory.toAb g → r (cls k S y) = (QuotientGroup.mk g)⁻¹ := by
  obtain ⟨_, _, _⟩ := ArtinAllFieldsProofs.Z.U.headProfinite_holds k S
  obtain ⟨r, c, sp, loc⟩ := exists_hom S
  obtain ⟨θ, cθ, e⟩ : ∃ θ : k.fixingSubgroup →* ArtinAllFieldsProofs.Z.Gal k S, Continuous θ ∧ WeilDeligneTheory.hecke k θ = mu S := ArtinSoluble.CFT.exists_hecke (mu S) continuous_mu mu_principal₂
  have le : galKer k S ≤ θ.ker := galKer_le mul_comm cθ fun u n g i =>
    (ArtinSoluble.CFT.hecke_inertiaReciprocity (k := k) cθ (pl k u) u.ideal u.isMaximal rfl g i).symm.trans (by rw [e]; exact mu_unit n (ArtinSoluble.CFT.recI ..).2)
  have l : LeftInverse (QuotientGroup.lift _ θ le) r := QuotientGroup.mk_surjective.forall.2 fun y => by
    obtain ⟨g, h⟩ := exists_artinSymbol_lift y
    change QuotientGroup.lift _ θ le (r (mu S (1, y))) = mu S (1, y)
    rw [sp _ _ h, ← e, MonoidHom.map_inv]; exact (hecke_spec (k := k) cθ _ _ h).symm
  have s : Surjective r := QuotientGroup.mk_surjective.forall.2 fun g => by
    obtain ⟨a, h⟩ := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.phi_onto (k := k) (g⁻¹ : k.fixingSubgroup)
    exact ⟨mu S a, by rw [sp a g⁻¹ h, QuotientGroup.mk_inv, inv_inv]⟩
  obtain ⟨E, c₁, c₂, hE⟩ := exists_equiv le l s c cθ
  refine ⟨E, ⟨c₁, c₂, fun w n y h u φ fr o => ?_⟩, fun y g h => by rw [hE, cls_eq, sp _ _ h]⟩
  obtain rfl : pl k u = w := IsDedekindDomain.HeightOneSpectrum.ext o
  obtain ⟨b, a, o⟩ := unif_spec h
  obtain ⟨g, dg, z⟩ := loc u b (1, y) a
  rw [o] at dg
  rw [hE, cls_eq, z, frob_eq n (φ := ⟨φ, fr.1⟩) dg fr]

theorem rec_eq (fin : S.Finite) {r} (h : IsRec k S r) {y} {g : k.fixingSubgroup} (e : WeilDeligneTheory.globalArtinMap₂ k (1, y) = WeilDeligneTheory.toAb g) : r (cls k S y) = (QuotientGroup.mk g)⁻¹ := by
  obtain ⟨r', h', sp⟩ := exists_rec S
  obtain ⟨f, c, z⟩ : ∃ f : ArtinAllFieldsProofs.Z.Gal k S →* ArtinAllFieldsProofs.Z.Gal k S, Continuous f ∧ ∀ x, f x = 1 ↔ r x = r' x :=
    ⟨(r.trans r'.symm).toMonoidHom / .id _, (h'.2.1.comp h.1).div' continuous_id, fun x => (div_eq_one (a := r'.symm (r x)) (b := x)).trans r'.symm_apply_eq⟩
  rw [← sp y g e, ← z]
  refine eq_one fin c ((place_surjective₂ k).forall.2 fun u n b o => (z _).2 ?_) y
  obtain ⟨w, -, dg⟩ := exists_sym u b
  rw [o] at dg
  have un : IsUnif k (pl k u) (atF _ b).2 := ⟨by rw [(localIdele_spec _ b).2.1, valuation_eq_exp_neg_order₄, o]; rfl, (localIdele_spec _ b).2.2⟩
  have fr := ArtinSoluble.C.Zeta.ArtinReciprocity.isFrob dg
  exact (h.2.2 _ n _ un u _ fr rfl).trans (h'.2.2 _ n _ un u _ fr rfl).symm

omit [IsTotallyComplex k] in
theorem exists_res (h : k ≤ L) {T : Set (FinitePlaceType L)} (le : ∀ u, pl k u ∈ S → pl L u ∈ T) :
    ∃ ρ : L.fixingSubgroup ⧸ galKer L T →* k.fixingSubgroup ⧸ galKer k S, Continuous ρ ∧
      ∀ g, ρ (QuotientGroup.mk g) = QuotientGroup.mk ⟨g.1, IntermediateField.fixingSubgroup_antitone h g.2⟩ :=
  have c : Continuous ((QuotientGroup.mk' (galKer k S)).comp (Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone h))) :=
    QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)
  ⟨QuotientGroup.lift _ _ (galKer_le quot_comm c fun u n _ m => mk_inertia (mt (le u) n) m), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c, fun _ => rfl⟩

theorem norm (h : k ≤ L) : letI : Algebra k L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ S : Set (FinitePlaceType k), S.Finite → ∀ r r₁, IsRec k S r → IsRec L (ArtinAllFieldsProofs.Z.above k L S) r₁ →
      ∃ N, ArtinAllFieldsProofs.Z.IsNorm k L S N ∧ ∀ g (x : GQ) (hx₁ : x ∈ L.fixingSubgroup) (hx : x ∈ k.fixingSubgroup),
        r₁ g = QuotientGroup.mk ⟨x, hx₁⟩ → r (N g) = QuotientGroup.mk ⟨x, hx⟩ := by
  let _ : Algebra k L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro S fin r r₁ hr hr₁
  have := isTotallyComplex_of_algebra k L
  have ov {v Q} : Q ∈ WeilDeligneTheory.placesOver₅ h v ↔ ArtinAllFieldsProofs.Z.Over k L Q v := WeilDeligneTheory.F.mem_placesOverHom
  have fin₁ : (ArtinAllFieldsProofs.Z.above k L S).Finite := (fin.biUnion fun v _ => (WeilDeligneTheory.placesOver₅ h v).finite_toSet).subset fun Q ⟨v, m, e⟩ => Set.mem_biUnion m (ov.2 e)
  obtain ⟨ρ, c, hρ⟩ := exists_res (S := S) (T := ArtinAllFieldsProofs.Z.above k L S) h fun u m => ⟨_, m, WeilDeligneTheory.F.liesOver_inclusion_of_le (x := pt k u) (y := pt L u) ⟨h, rfl⟩⟩
  obtain ⟨N, hN⟩ : ∃ N : ArtinAllFieldsProofs.Z.Gal L (ArtinAllFieldsProofs.Z.above k L S) →ₜ* ArtinAllFieldsProofs.Z.Gal k S, ∀ g, r (N g) = ρ (r₁ g) :=
    ⟨⟨r.symm.toMonoidHom.comp (ρ.comp r₁.toMonoidHom), hr.2.1.comp (c.comp hr₁.1)⟩, fun _ => r.apply_symm_apply _⟩
  refine ⟨N, fun w b y₁ y a₁ a₂ b₁ b₂ => r.injective ?_, fun g x _ _ e => by rw [hN, e, hρ]⟩
  have nm : WeilDeligneTheory.IsIdeleNorm₂ h (1, y₁) (1, y) := by
    refine ⟨fun v => ?_, fun w => (noReal w).elim⟩
    obtain rfl | ne := eq_or_ne v w
    · exact b₁.trans ((WeilDeligneTheory.norm_eq_prod_localNorm₂ h v b).trans (Finset.prod_congr rfl fun Q m => congrArg _ (a₁ Q (ov.1 m)).symm))
    · exact (b₂ v ne).trans (Finset.prod_eq_one fun Q m => (congrArg _ (a₂ Q fun o => ne (IsDedekindDomain.HeightOneSpectrum.ext ((ov.1 m).symm.trans o)))).trans
        ((WeilDeligneTheory.F.localNorm_eq₂ (x := WeilDeligneTheory.ptV k v) (y := WeilDeligneTheory.ptV L Q) h (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨Q, m⟩) 1).trans (MonoidHom.map_one _))).symm
  obtain ⟨g, e⟩ := exists_artinSymbol_lift y₁
  rw [hN, rec_eq fin₁ hr₁ e, ρ.map_inv, hρ]
  exact (rec_eq fin hr (WeilDeligneTheory.globalArtinMap_norm ClassFieldsTheory.classFieldTheory_of_reciprocity h nm g _ rfl e)).symm

theorem _root_.ArtinAllFields.RankOneForms.classFieldTheory_holds₃ : ArtinAllFieldsProofs.Z.G.GlobalClassFieldTheory := by
  refine ⟨fun k _ _ S _ => (exists_rec S).imp fun _ h => h.1, fun k L _ _ h _ => norm h, fun k _ _ S T le fin r r' h h' y x z => ?_⟩
  obtain ⟨ρ, -, hρ⟩ := exists_res (S := S) (T := T) le_rfl fun _ m => le m
  obtain ⟨g, e⟩ := exists_artinSymbol_lift y
  refine .trans ?_ (hρ x)
  rw [← z, rec_eq fin h' e, rec_eq (fin.subset le) h e, ρ.map_inv, hρ]

end ArtinAllFields.RankOneForms.ClassFieldTheory₄
