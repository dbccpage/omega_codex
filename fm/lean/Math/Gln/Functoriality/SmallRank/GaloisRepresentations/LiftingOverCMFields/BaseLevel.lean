import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.PowerSeriesFramings
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)}

theorem mem_primaryPart_iff₃ {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] {𝔪 : Ideal T} {x : M} :
    x ∈ PrimaryPart 𝔪 M ↔ ∀ f ∈ 𝔪, ∃ n : ℕ, f ^ n • x = 0 := by
  simp only [PrimaryPart, Submodule.mem_iInf]
  refine forall₂_congr fun f _ => ?_
  rw [Submodule.mem_iSup_of_directed]
  · simp [Submodule.mem_torsionBy_iff]
  · refine Monotone.directed_le (monotone_nat_of_le_succ fun n x hx => ?_)
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [pow_succ', mul_smul, hx, smul_zero]

theorem nat_smul (g : G) (P : Ideal Zb) (p : ℕ) : (p : Zb) ∈ g • P ↔ (p : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rw [show g⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p]

theorem cmp_smul (hd : Fd F) (hv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) {P : Ideal Zb} (h : ModularityOverCMFields.Cmp l F B U P) {g : G}
    (hg : g ∈ Gal (kp F)) : ModularityOverCMFields.Cmp l F B U (g • P) :=
  ⟨fun p hp pr hq => h.1 p hp pr ((nat_smul g P p).1 hq),
    fun hu => h.2.1 (by simpa using hv.inv _ hu g⁻¹ (inv_mem hg)),
    fun hq => h.2.2.1 (by exact_mod_cast (nat_smul g P l).1 hq), kb.split_smul_of_mem_gal_maximalReal hd hg h.2.2.2⟩

variable {D : Finset (TameTaylorWilesSystems.Pl F)} {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ : Ideal Zb → G}
  {ζ : (OE E)ˣ} {cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {a₀ : HeckePolynomialComparisonPlaces l F B U → OE E}

theorem mem_heckePolynomialComparisonPlaces (hd : Fd F) (hv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P)
    (h : ModularityOverCMFields.Cmp l F B U P) : w ∈ HeckePolynomialComparisonPlaces l F B U := fun P' o' => by
  obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o o'
  exact cmp_smul hd hv h (Gal_anti (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self F) hg)

theorem tr_ind {ρb : Rep 2 (kl l)} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsTaylorWilesLift F T ρb emptyPrimeFamily 0 A r) {w : TameTaylorWilesSystems.Pl F}
    {P P' : Ideal Zb} {φ φ' : G} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hφ : IsFrob F P φ) (hφ' : IsFrob F P' φ')
    (hO : GreenbergWilesCohomology.Out F T P') : (r φ⁻¹).val.trace = (r φ'⁻¹).val.trace := by
  obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o o'
  have hψ := WeilDeligneTheory.IsFrob.conj hφ hg
  have ho := h.lift.hom
  have h1 : φ' * (g * φ * g⁻¹)⁻¹ ∈ Ine (g • P) ⊓ Gal F := ⟨mem_Ine.2 fun x => by
    have := (g • P).sub_mem (hφ'.2 ((g * φ * g⁻¹)⁻¹ • x)) (hψ.2 ((g * φ * g⁻¹)⁻¹ • x))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this,
    (Gal F).mul_mem hφ'.1 ((Gal F).inv_mem hψ.1)⟩
  have e1 : r φ' = r (g * φ * g⁻¹) := by
    have := ho _ h1.2 _ hψ.1
    rwa [inv_mul_cancel_right, h.unr _ o'.1 hO (fun i => i.elim0) _ h1, one_mul] at this
  have e2 : r φ'⁻¹ = r g * r φ⁻¹ * (r g)⁻¹ := by
    have hm := (Gal F).mul_mem hg hφ.1
    rw [ho.inv hφ'.1, e1, ho _ hm _ ((Gal F).inv_mem hg), ho _ hg _ hφ.1, ho.inv hg, ho.inv hφ.1]
    group
  rw [e2, trace_conj_generalLinear_two₂]

theorem dn_mono {A : CompleteNoetherianLocalAlgebra E} {s s' : Set A.R} (h : IsTopologicallyGeneratedBy A s) (hs : s ⊆ s') : IsTopologicallyGeneratedBy A s' := fun x n =>
  (h x n).imp fun _ hb => ⟨Algebra.adjoin_mono hs hb.1, hb.2⟩

theorem dn_t (hU : G.Univ) (hD : G.Dens) (hS : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (hn : UnG F T (red R) emptyPrimeFamily 0 R₀ r₀) {t : HeckePolynomialComparisonPlaces l F B U → R₀.R}
    (ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace) : IsTopologicallyGeneratedBy R₀ (Set.range t) := by
  obtain ⟨B₁, hB₁⟩ := hS.lv.fin
  have h1 := (hU l E F T (red R) 0 0 emptyPrimeFamily hS.residualCondition (fun i => i.elim0) (fun i => i.elim0)).2 R₀ r₀ hn
  have h2 := hD l E F (insert l (B ∪ B₁)) (red R) R₀ r₀ hS.residualCondition.cm hn.1.lift h1
  refine dn_mono h2 ?_
  rintro _ ⟨P, φ, hP, hO, hs, hφ, rfl⟩
  have hl : (l : Zb) ∉ P := hO l (by simp) Fact.out
  have hc : ModularityOverCMFields.Cmp l F B U P := ⟨fun p hp => hO p (by simp [hp]), fun hu => hB₁ P hu fun p hp => hO p (by simp [hp]),
    hl, hs⟩
  obtain ⟨w, o⟩ : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP⟩
  obtain ⟨P', φ', o', hφ', e⟩ := ht ⟨w, mem_heckePolynomialComparisonPlaces hS.bs.1 hS.lv o hc⟩
  exact ⟨_, e.trans (tr_ind hn.1 o' o hφ' hφ ((hS.cov P hP).2 ⟨hc.2.1, hl⟩))⟩

def emptyTaylorWilesData (F : Fld) (E : Cf l) : TaylorWilesData F E 0 :=
  ⟨emptyPrimeFamily, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

omit [NumberField F] in
theorem nil_lev (D : Finset (TameTaylorWilesSystems.Pl F)) : (emptyTaylorWilesData F E).lev D = D := by
  simp [TaylorWilesData.lev, emptyTaylorWilesData]

omit [NumberField F] in
theorem emptyTaylorWilesData_admissible (I : Set (TameTaylorWilesSystems.Pl F)) (ρb : Rep 2 (kl l)) : (emptyTaylorWilesData F E).Ok I ρb 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => by rcases a with a | a <;> exact a.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem emptyTaylorWilesData_characters {I : Set (TameTaylorWilesSystems.Pl F)} {ρb : Rep 2 (kl l)} {a : I → OE E} (h : ∀ w : I, Trc ρb w.1 (a w)) :
    (emptyTaylorWilesData F E).Ch 0 D I ρb 1 1 a :=
  ⟨fun _ _ _ => (map_one _).symm, fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ => one_pow _,
    Or.inl fun _ _ _ _ => rfl, fun w _ => h w, fun _ i => i.elim0⟩

theorem aug_alg (o : OE E) : aug E 0 0 (algebraMap _ _ o) = o := (aug E 0 0).commutes o

theorem alg_aug (s : DiamondGroupRing E 0 0) : algebraMap (OE E) _ (aug E 0 0 s) = s :=
  AlgHom.congr_fun (gr_ext (α := (Algebra.ofId (OE E) (DiamondGroupRing E 0 0)).comp (aug E 0 0)) (β := AlgHom.id _ _)
    fun i => i.elim0) s

def trivialGroupRingEquiv : DiamondGroupRing E 0 0 ≃+* OE E :=
  RingEquiv.ofBijective (aug E 0 0 : DiamondGroupRing E 0 0 →+* OE E)
    ⟨fun a b h => by rw [← alg_aug a, ← alg_aug b]; exact congrArg _ h, fun o => ⟨_, aug_alg o⟩⟩

theorem lam_aug (r : ℕ) : maximalIdealExtension₂ E (OE E) ^ r = (maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ r).map ((trivialGroupRingEquiv : DiamondGroupRing E 0 0 ≃+* OE E) : DiamondGroupRing E 0 0 →+* OE E) := by
  rw [Ideal.map_pow, maximalIdealExtension₂, maximalIdealExtension₂, Ideal.map_span]
  congr 2
  ext x
  constructor
  · rintro ⟨o, ho, e⟩
    exact ⟨_, ⟨o, ho, rfl⟩, (aug_alg o).trans e.symm⟩
  · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    exact ⟨o, ho, (aug_alg o)⟩

def trivialGroupRingQuotEquiv (r : ℕ) : (DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ r) ≃+ (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) :=
  (Ideal.quotientEquiv _ _ trivialGroupRingEquiv (lam_aug r)).toAddEquiv

theorem trivialGroupRingQuotEquiv_mk (r : ℕ) (y : DiamondGroupRing E 0 0) : trivialGroupRingQuotEquiv r (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (aug E 0 0 y) :=
  Ideal.quotientEquiv_mk _ _ _ (lam_aug r) _

theorem trivialGroupRingQuotEquiv_smul (r : ℕ) (s : DiamondGroupRing E 0 0) (x : DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ r) :
    trivialGroupRingQuotEquiv r (s • x) = aug E 0 0 s • trivialGroupRingQuotEquiv r x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show s • Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ (s * y) from rfl, trivialGroupRingQuotEquiv_mk, trivialGroupRingQuotEquiv_mk, map_mul]
  rfl

theorem map_augmentation_mem_residualSystemMaximalIdeal {I : Type} (a : I → OE E) {f : MvPolynomial I (DiamondGroupRing E 0 0)} (h : f ∈ residualSystemMaximalIdeal (aug E 0 0).toRingHom a) :
    map (aug E 0 0).toRingHom f ∈ residualSystemMaximalIdeal (RingHom.id (OE E)) a := by
  simp only [residualSystemMaximalIdeal, RingHom.mem_ker, RingHom.comp_apply, coe_eval₂Hom] at h ⊢
  rwa [eval₂_map, RingHom.id_comp]

theorem tame_characters_one {S : Type} [CommRing S] (D : Finset (TameTaylorWilesSystems.Pl F)) {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) : Tm D (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → S) ϖ :=
  ⟨fun _ _ => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩, hu⟩

theorem trans_e (hB : DerivedPatching.B.BCh) {I : Set (TameTaylorWilesSystems.Pl F)} {D' : Finset (TameTaylorWilesSystems.Pl F)} (h : D' = D) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w))
    (a : I → OE E) (Y : PGL2IwahoriSystem (DiamondGroupRing E 0 0) D' 1 I ϖ) (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (r j : ℕ) {z}
    (hz : z ∈ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j)) :
    ∃ y ∈ PrimaryPart (residualSystemMaximalIdeal (aug E 0 0).toRingHom a) (Y.H (DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ r) j),
      ∀ f : MvPolynomial I (DiamondGroupRing E 0 0), f • y = 0 → map (aug E 0 0).toRingHom f • z = 0 := by
  subst h
  obtain ⟨e, he⟩ := hB F (DiamondGroupRing E 0 0) (OE E) (aug E 0 0).toRingHom D' 1 1 I I subset_rfl ϖ Y Y₀ _ _ (trivialGroupRingQuotEquiv r) j
    (tame_characters_one _ hu) (tame_characters_one _ hu) (fun _ _ _ _ => map_one _) (trivialGroupRingQuotEquiv_smul r)
  have he' : ∀ f x, e (f • x) = map (aug E 0 0).toRingHom f • e x := fun f x => by
    rw [he, show Set.inclusion (subset_rfl : I ⊆ I) = id from rfl, rename_id_apply]
  refine ⟨e.symm z, mem_primaryPart_iff₃.2 fun f hf => ?_, fun f h0 => ?_⟩
  · obtain ⟨n, hn⟩ := mem_primaryPart_iff₃.1 hz _ (map_augmentation_mem_residualSystemMaximalIdeal a hf)
    refine ⟨n, e.injective ?_⟩
    rw [he', map_zero, map_pow, e.apply_symm_apply, hn]
  · rw [← e.apply_symm_apply z, ← he', h0, map_zero]

theorem map_aug {I : Type} (x : MvPolynomial I (OE E)) :
    map (aug E 0 0).toRingHom (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) x) = x := by
  rw [MvPolynomial.map_map, show (aug E 0 0).toRingHom.comp (algebraMap (OE E) (DiamondGroupRing E 0 0)) = RingHom.id _ from
    RingHom.ext aug_alg, MvPolynomial.map_id]

def placeOffEmptyData (I : Set (TameTaylorWilesSystems.Pl F)) (w : I) : (emptyTaylorWilesData F E).off I := ⟨w.1, w.2, fun i => i.elim0⟩

theorem rename_inclusion_rename_placeOffEmptyData {I : Set (TameTaylorWilesSystems.Pl F)} {S : Type} [CommRing S] (p : MvPolynomial I S) :
    rename (Set.inclusion fun _ h => h.1) (rename (placeOffEmptyData (E := E) I) p) = p := by
  rw [rename_rename, show (Set.inclusion fun _ h => h.1) ∘ placeOffEmptyData (E := E) I = id from rfl, rename_id_apply]

theorem ev_off {I : Set (TameTaylorWilesSystems.Pl F)} {A : CompleteNoetherianLocalAlgebra E} (ev : MvPolynomial ((emptyTaylorWilesData F E).off I) (DiamondGroupRing E 0 0) →ₐ[OE E] A.R)
    (x : MvPolynomial I (OE E)) : ev (rename (placeOffEmptyData I) (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) x)) =
      aeval (fun w => ev (X (placeOffEmptyData I w))) x := by
  induction x using MvPolynomial.induction_on with
  | C o => rw [map_C, rename_C, aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact ev.commutes o
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp => simp only [map_mul, hp, map_X, rename_X, aeval_X]

theorem bas_two (hSy : PGLTwoSystemExists) (hB : DerivedPatching.B.BCh) (hS : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) {δ : ℕ} (hT2 : T2 F B U D R δ E)
    {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R} (hn : UnG F T (red R) emptyPrimeFamily 0 R₀ r₀) {t : HeckePolynomialComparisonPlaces l F B U → R₀.R}
    (ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace)
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (j r : ℕ) : ∃ 𝔧 : Ideal R₀.R, Finite (R₀.R ⧸ 𝔧) ∧ ∀ x, aeval t x ∈ 𝔧 →
      x ^ (δ + 1) ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j := by
  have tm : Tm ((emptyTaylorWilesData F E).lev D) (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E 0 0) ϖ := tame_characters_one _ hS.tame.2
  obtain ⟨Y⟩ := hSy F (DiamondGroupRing E 0 0) _ 1 (HeckePolynomialComparisonPlaces l F B U) ϖ tm
  by_cases hne : ∃ j', PrimaryPart (residualSystemMaximalIdeal (aug E 0 0).toRingHom a₀) (Y.H (DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ r) j') ≠ ⊥
  · obtain ⟨A, ev, ρ, hf, hT, hX, hK⟩ := hT2 0 0 r (emptyTaylorWilesData F E) 1 1 ϖ a₀ Y (emptyTaylorWilesData_admissible _ _) tm (emptyTaylorWilesData_characters hS.trc) hne
    have g : IsTaylorWilesLift F T (red R) emptyPrimeFamily 0 A ρ := ⟨hT.lift, hT.det, fun P hP hO _ =>
      hT.unr P hP ((hS.cov P hP).1 hO).1 ((hS.cov P hP).1 hO).2 (fun i => i.elim0), fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨b, ⟨β, -, hb⟩, -⟩ := hn.2 A ρ g
    refine ⟨RingHom.ker (b : R₀.R →+* A.R), Finite.of_injective _ (RingHom.kerLift_injective _), fun x hx z hz => ?_⟩
    obtain ⟨y, hy, hf'⟩ := trans_e hB (nil_lev D) hS.tame.2 a₀ Y Y₀ r j hz
    have e0 : ∀ w, ev (X (placeOffEmptyData _ w)) = b (t w) := fun w => by
      obtain ⟨P, φ, o, hφ, e⟩ := ht w
      rw [e, hX (placeOffEmptyData _ w) P φ o hφ, b_tr (hb _ (inv_mem hφ.1))]
    have e1 : rename (placeOffEmptyData _) (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) x) ∈ RingHom.ker ev := by
      rw [RingHom.mem_ker, ev_off]
      simp only [e0]
      rw [← comp_aeval_apply]
      exact hx
    have h2 := hf' _ (hK j _ (Ideal.pow_mem_pow e1 δ) y hy)
    rw [map_pow, rename_inclusion_rename_placeOffEmptyData, map_pow, map_aug] at h2
    show x ^ (δ + 1) • z = 0
    rw [pow_succ', mul_smul, h2, smul_zero]
  · push Not at hne
    have : Subsingleton (R₀.R ⧸ (⊤ : Ideal R₀.R)) := Ideal.Quotient.subsingleton_iff.2 rfl
    refine ⟨⊤, Finite.of_subsingleton, fun x _ z hz => ?_⟩
    obtain ⟨y, hy, hf⟩ := trans_e hB (nil_lev D) hS.tame.2 a₀ Y Y₀ r j hz
    rw [hne j] at hy
    have h2 := hf (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) (x ^ (δ + 1))) (by rw [(Submodule.mem_bot _).1 hy, smul_zero])
    rwa [map_aug] at h2

theorem bas (hU : G.Univ) (hD : G.Dens) (hB : DerivedPatching.B.BCh) (hSy : PGLTwoSystemExists) : A.Bas := by
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ δ R₀ r₀ Y₀ t hS hT2 hn ht
  exact ⟨dn_t hU hD hS hn ht, fun j r => bas_two hSy hB hS hT2 hn ht Y₀ j r⟩

end DerivedPatching.PowerSeriesFramings
end
end
section

theorem DerivedPatching.A.liftGivesLevelQuotient_of_hypotheses (hDi : DerivedPatching.G.DiamondCharactersExist) (hC : DerivedPatching.G.DiscreteLogarithmsExist) : DerivedPatching.A.TypedLiftGivesQuotient := DerivedPatching.PowerSeriesFramings.lg2 hDi hC

theorem DerivedPatching.A.base_level_lifting_holds (hU : DerivedPatching.G.Univ) (hD : DerivedPatching.G.Dens) (hB : DerivedPatching.B.BCh) (hS : DerivedPatching.PGLTwoSystemExists) : DerivedPatching.A.Bas :=
  DerivedPatching.PowerSeriesFramings.bas hU hD hB hS

end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}

theorem nat_smul (g : G) (P : Ideal Zb) (p : ℕ) : (p : Zb) ∈ g • P ↔ (p : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rw [show g⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p]

section
variable {F : Fld} [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)}

theorem cmp_smul (hd : Fd F) (hv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) {P : Ideal Zb} (h : ModularityOverCMFields.Cmp l F B U P) {g : G}
    (hg : g ∈ Gal (kp F)) : ModularityOverCMFields.Cmp l F B U (g • P) :=
  ⟨fun p hp pr hq => h.1 p hp pr ((nat_smul g P p).1 hq),
    fun hu => h.2.1 (by simpa using hv.inv _ hu g⁻¹ (inv_mem hg)),
    fun hq => h.2.2.1 (by exact_mod_cast (nat_smul g P l).1 hq), kb.split_smul_of_mem_gal_maximalReal hd hg h.2.2.2⟩

theorem mem_heckePolynomialComparisonPlaces (hd : Fd F) (hv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P)
    (h : ModularityOverCMFields.Cmp l F B U P) : w ∈ HeckePolynomialComparisonPlaces l F B U := fun P' o' => by
  obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o o'
  exact cmp_smul hd hv h (Gal_anti (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self F) hg)

theorem not_D {D : Finset (TameTaylorWilesSystems.Pl F)} (hu : IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ HeckePolynomialComparisonPlaces l F B U) : w ∉ D := fun h => by
  obtain ⟨P, hP, o⟩ := (hu w).1 h
  exact (hw P o).2.1 hP

theorem taylorWiles_admissible_comparison_places {ρb : Rep 2 (kl l)} {Q : TaylorWilesData F E q} (hd : Fd F) (hv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hs : ∃ s, ModularityOverCMFields.InducesComplexConjugation F s)
    (hok : Q.Ok Set.univ ρb N) (hc : ∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i)) : Q.Ok (HeckePolynomialComparisonPlaces l F B U) ρb N where
  ov := hok.ov
  ov' := hok.ov'
  inj := hok.inj
  cyc := hok.cyc
  reg := hok.reg
  reg' := hok.reg'
  mem i := ⟨mem_heckePolynomialComparisonPlaces hd hv (hok.ov i) (hc i), let ⟨s, h⟩ := hs
    mem_heckePolynomialComparisonPlaces hd hv (hok.ov' i s h) (cmp_smul hd hv (hc i) h.1)⟩

def c0 (Q : TaylorWilesData F E q) (lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)) (w : TameTaylorWilesSystems.Pl F) (y : TameTaylorWilesSystems.Fv w) : DiamondGroupRing E q N :=
  if h : ∃ i, Q.w i = w then AddMonoidAlgebra.single (Pi.single h.choose (lg h.choose (h.choose_spec.symm ▸ y))) 1
  else 1

variable {Q : TaylorWilesData F E q} {lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)}

theorem c0_at (hi : Function.Injective Q.w) (i) (y : TameTaylorWilesSystems.Fv (Q.w i)) :
    c0 Q lg (Q.w i) y = AddMonoidAlgebra.single (Pi.single i (lg i y)) 1 := by
  have h : ∃ j, Q.w j = Q.w i := ⟨i, rfl⟩
  have key : ∀ j (e : Q.w j = Q.w i), (AddMonoidAlgebra.single (Pi.single j (lg j (e.symm ▸ y))) 1 : DiamondGroupRing E q N) =
      AddMonoidAlgebra.single (Pi.single i (lg i y)) 1 := by
    intro j e; obtain rfl := hi e; rfl
  rw [c0, dif_pos h]
  exact key _ h.choose_spec

theorem c0_off {w : TameTaylorWilesSystems.Pl F} (h : ∀ i, Q.w i ≠ w) (y : TameTaylorWilesSystems.Fv w) : c0 Q lg w y = 1 := by
  rw [c0, dif_neg (by simpa using h)]

def cc (D : Finset (TameTaylorWilesSystems.Pl F)) (u : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E) (Q : TaylorWilesData F E q)
    (lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)) (w : TameTaylorWilesSystems.Pl F) (y : TameTaylorWilesSystems.Fv w) : DiamondGroupRing E q N :=
  if w ∈ D then algebraMap (OE E) (DiamondGroupRing E q N) (u w y) else c0 Q lg w y

variable {D : Finset (TameTaylorWilesSystems.Pl F)} {u : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E}

theorem isTameChar_single {w : TameTaylorWilesSystems.Pl F} {i : Fin q} {f : TameTaylorWilesSystems.Fv w → ZMod (l ^ N)}
    (h1 : ∀ x y, Valued.v x = 1 → Valued.v y = 1 → f (x * y) = f x + f y)
    (h2 : ∀ x, Valued.v (x - 1) < 1 → f x = 0) :
    TameTaylorWilesSystems.IsTameChar w (fun y => (AddMonoidAlgebra.single (Pi.single i (f y)) 1 : DiamondGroupRing E q N)) := by
  have e : ∀ x, Valued.v (x - 1) < 1 → (AddMonoidAlgebra.single (Pi.single i (f x)) 1 : DiamondGroupRing E q N) = 1 := fun x hx => by
    rw [h2 x hx, Pi.single_zero]; rfl
  refine ⟨e 1 (by simp), fun x y hx hy => ?_, e⟩
  beta_reduce
  rw [h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]

theorem tame_alg {w : TameTaylorWilesSystems.Pl F} {f : TameTaylorWilesSystems.Fv w → OE E} (h : TameTaylorWilesSystems.IsTameChar w f) :
    TameTaylorWilesSystems.IsTameChar w (fun y => algebraMap (OE E) (DiamondGroupRing E q N) (f y)) :=
  ⟨by beta_reduce; rw [h.1, map_one], fun x y hx hy => by beta_reduce; rw [h.2.1 x y hx hy, map_mul],
    fun x hx => by beta_reduce; rw [h.2.2 x hx, map_one]⟩

theorem tame_characters_taylorWiles_level {ϖ} (hi : Function.Injective (Sum.elim Q.w Q.w'))
    (hu : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (u w)) (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w))
    (h1 : ∀ i x y, Valued.v x = 1 → Valued.v y = 1 → lg i (x * y) = lg i x + lg i y)
    (h2 : ∀ i x, Valued.v (x - 1) < 1 → lg i x = 0) : Tm (Q.lev D) (cc D u Q lg) ϖ := by
  refine ⟨fun w hw => ?_, hϖ⟩
  have hq : Function.Injective Q.w := hi.comp Sum.inl_injective
  simp only [TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
  by_cases hwD : w ∈ D
  · have : cc D u Q lg w = fun y => algebraMap (OE E) (DiamondGroupRing E q N) (u w y) := by
      funext y; rw [cc, if_pos hwD]
    rw [this]; exact tame_alg (hu w hwD)
  · rcases hw with (hw | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact absurd hw hwD
    · have : cc D u Q lg (Q.w i) = fun y => AddMonoidAlgebra.single (Pi.single i (lg i y)) 1 := by
        funext y; rw [cc, if_neg hwD, c0_at hq]
      rw [this]; exact isTameChar_single (h1 i) (h2 i)
    · have : cc D u Q lg (Q.w' i) = fun y => 1 := by
        funext y
        rw [cc, if_neg hwD, c0_off fun j e => ?_]
        exact Sum.inl_ne_inr (hi (a₁ := Sum.inl j) (a₂ := Sum.inr i) e)
      rw [this]; exact ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩

def aa (Q : TaylorWilesData F E q) {I : Set (TameTaylorWilesSystems.Pl F)} (a₀ : I → OE E) (w : I) : OE E :=
  if h : ∃ i, w.1 = Q.w i then Q.α h.choose else if h' : ∃ i, w.1 = Q.w' i then Q.α' h'.choose else a₀ w

theorem aa_eq_of_mem_off {I : Set (TameTaylorWilesSystems.Pl F)} {a₀ : I → OE E} {w : I} (h : w.1 ∈ Q.off I) : aa Q a₀ w = a₀ w := by
  rw [aa, dif_neg (by simpa using fun i => (h.2 i).1), dif_neg (by simpa using fun i => (h.2 i).2)]

theorem aa_eq_alpha_of_eq_w {I : Set (TameTaylorWilesSystems.Pl F)} {a₀ : I → OE E} (hi : Function.Injective (Sum.elim Q.w Q.w')) (w : I) (i) :
    (w.1 = Q.w i → aa Q a₀ w = Q.α i) ∧ (w.1 = Q.w' i → aa Q a₀ w = Q.α' i) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h : ∃ i, w.1 = Q.w i := ⟨i, e⟩
    rw [aa, dif_pos h]
    simpa using congrArg Q.α (Sum.inl_injective (hi (a₁ := Sum.inl h.choose) (a₂ := Sum.inl i) (h.choose_spec.symm.trans e)))
  · have h0 : ¬ ∃ i, w.1 = Q.w i := fun ⟨j, hj⟩ =>
      Sum.inl_ne_inr (hi (a₁ := Sum.inl j) (a₂ := Sum.inr i) (hj.symm.trans e))
    have h : ∃ i, w.1 = Q.w' i := ⟨i, e⟩
    rw [aa, dif_neg h0, dif_pos h]
    simpa using congrArg Q.α' (Sum.inr_injective (hi (a₁ := Sum.inr h.choose) (a₂ := Sum.inr i) (h.choose_spec.symm.trans e)))

theorem taylorWiles_level_characters {I : Set (TameTaylorWilesSystems.Pl F)} {ρb : Rep 2 (kl l)} {a₀ : I → OE E}
    (hi : Function.Injective (Sum.elim Q.w Q.w')) (hD : ∀ i, Q.w i ∉ D ∧ Q.w' i ∉ D)
    (ord : ∀ w ∈ D, ∀ y, Valued.v y = 1 → u w y ^ l = 1)
    (alt : (∀ w ∈ D, ∀ y, Valued.v y = 1 → u w y = 1) ∨ ∀ w ∈ D, ∃ y, Valued.v y = 1 ∧ u w y ≠ 1)
    (tr : ∀ w : I, Trc ρb w.1 (a₀ w)) : Q.Ch N D I ρb u (cc D u Q lg) (aa Q a₀) where
  atU w hw y := by rw [cc, if_pos hw]
  atQ i y := ⟨lg i y, by rw [cc, if_neg (hD i).1, c0_at (hi.comp Sum.inl_injective)]⟩
  atC i y := by
    rw [cc, if_neg (hD i).2, c0_off fun j e => ?_]
    exact Sum.inl_ne_inr (hi (a₁ := Sum.inl j) (a₂ := Sum.inr i) e)
  ord := ord
  alt := alt
  tr w hw := by rw [aa_eq_of_mem_off hw]; exact tr w
  eig w i := aa_eq_alpha_of_eq_w hi w i
end
end DerivedPatching.TaylorWilesLevel
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}

theorem lam_map {A B : Type} [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra (OE E) B]
    (φ : A →ₐ[OE E] B) : (maximalIdealExtension₂ E A).map (φ : A →+* B) = maximalIdealExtension₂ E B := by
  rw [maximalIdealExtension₂, maximalIdealExtension₂, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    exact ⟨o, ho, φ.commutes o⟩
  · rintro ⟨o, ho, rfl⟩
    exact ⟨_, ⟨o, ho, rfl⟩, φ.commutes o⟩

theorem fin_lam (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) : Finite (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) := by
  have h : maximalIdeal (OE E) ^ r ≤ maximalIdealExtension₂ E (OE E) ^ r :=
    Ideal.pow_right_mono (show maximalIdeal (OE E) ≤ maximalIdealExtension₂ E (OE E) from
      fun o ho => Ideal.subset_span ⟨o, mem_lam.1 ho, rfl⟩) r
  have : Finite (OE E ⧸ maximalIdeal (OE E) ^ r) := ca2.fin_pow fd (integersCompleteLocal E fd) r
  exact .of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

theorem noeth_gr (fd : FiniteDimensional ℚ_[l] E) : IsNoetherianRing (DiamondGroupRing E q N) :=
  have := noethO fd
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  .of_finite (OE E) _

theorem fin_gr (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) : Finite (DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r) := by
  have := noethO fd
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have := fin_lam fd r
  have h : Finite (DiamondGroupRing E q N ⧸ ((maximalIdealExtension₂ E (OE E) ^ r) • ⊤ : Submodule (OE E) (DiamondGroupRing E q N))) :=
    Submodule.finite_quotient_smul (N := (⊤ : Submodule (OE E) (DiamondGroupRing E q N))) _ Module.Finite.fg_top
  refine Finite.of_surjective (β := DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r) (Submodule.liftQ ((maximalIdealExtension₂ E (OE E) ^ r) • ⊤ : Submodule (OE E) (DiamondGroupRing E q N))
    (Ideal.Quotient.mkₐ (OE E) (maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)).toLinearMap fun x hx => ?_) fun y => ?_
  · refine Submodule.smul_induction_on hx (fun o ho y _ => ?_) fun a b ha hb => add_mem ha hb
    have h1 : algebraMap (OE E) (DiamondGroupRing E q N) o ∈ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r := by
      have := Ideal.mem_map_of_mem (Algebra.ofId (OE E) (DiamondGroupRing E q N) : OE E →+* DiamondGroupRing E q N) ho
      rw [Ideal.map_pow, lam_map] at this
      exact this
    rw [LinearMap.mem_ker, Algebra.smul_def]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ h1)
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Submodule.Quotient.mk y, rfl⟩

theorem residualSystemMaximalIdeal_isMaximal {S I : Type} [CommRing S] (e : S →+* OE E) (he : Function.Surjective e) (a : I → OE E) :
    (residualSystemMaximalIdeal e a).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  have h0 : ∀ x, x ∈ residualSystemMaximalIdeal e a ↔ rs E (eval₂Hom e a x) = 0 := fun x => Iff.rfl
  refine ⟨by simp [h0], fun J x hJ hx hxJ => ?_⟩
  have hu : IsUnit (eval₂Hom e a x) := unit_iff.2 fun h => hx ((h0 x).2 (residue_eq_zero_iff_norm_lt_one₃.2 h))
  obtain ⟨o, ho⟩ := hu.exists_right_inv
  obtain ⟨s, rfl⟩ := he o
  have : 1 - x * C s ∈ residualSystemMaximalIdeal e a := by
    rw [h0, map_sub, map_mul, map_one, eval₂Hom_C, ho, sub_self, map_zero]
  simpa using J.add_mem (hJ this) (J.mul_mem_right (C s) hxJ)

theorem sub_aug (K : Ideal (DiamondGroupRing E q N)) (hK : ∀ i, gn E q N i - 1 ∈ K) (a) :
    a - algebraMap (OE E) _ (aug E q N a) ∈ K := by
  have e : Ideal.Quotient.mkₐ (OE E) K = ((Ideal.Quotient.mkₐ (OE E) K).comp
      (Algebra.ofId (OE E) (DiamondGroupRing E q N))).comp (aug E q N) := gr_ext (B := DiamondGroupRing E q N ⧸ K) fun i => by
    rw [AlgHom.comp_apply, show aug E q N (gn E q N i) = 1 by simp [aug, gn], map_one]
    exact Ideal.Quotient.eq.2 (hK i)
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun e a)

theorem exists_residue_eval_augmentation {W : Type} {A : CompleteNoetherianLocalAlgebra E} (κ : MvPolynomial W (DiamondGroupRing E q N) →ₐ[OE E] A.R) (b : W → OE E)
    (h1 : ∀ i, κ (C (gn E q N i)) - 1 ∈ maximalIdeal A.R)
    (h2 : ∀ w, ∃ o, κ (X w) - algebraMap _ _ o ∈ maximalIdeal A.R ∧ rs E o = rs E (b w)) (f) :
    ∃ o, κ f - algebraMap (OE E) A.R o ∈ maximalIdeal A.R ∧
      rs E o = rs E (eval₂Hom (aug E q N).toRingHom b f) := by
  induction f using MvPolynomial.induction_on with
  | C g =>
    have hC : ∀ o, κ (C (algebraMap (OE E) _ o)) = algebraMap _ _ o := fun o => κ.commutes o
    have := sub_aug ((maximalIdeal A.R).comap ((κ : MvPolynomial W (DiamondGroupRing E q N) →+* A.R).comp C))
      (fun i => by
        show κ (C (gn E q N i - 1)) ∈ maximalIdeal A.R
        rw [map_sub C, map_one, map_sub, map_one]; exact h1 i) g
    refine ⟨aug E q N g, ?_, by simp⟩
    have h3 : κ (C (g - algebraMap (OE E) _ (aug E q N g))) ∈ maximalIdeal A.R := this
    rwa [map_sub C, map_sub, hC] at h3
  | add f g hf hg =>
    obtain ⟨o, ho, e⟩ := hf
    obtain ⟨o', ho', e'⟩ := hg
    refine ⟨o + o', ?_, by rw [map_add, map_add, map_add, e, e']⟩
    have := add_mem ho ho'
    rwa [show κ f - algebraMap _ _ o + (κ g - algebraMap _ _ o') = κ (f + g) - algebraMap _ _ (o + o') by
      rw [map_add, map_add]; ring] at this
  | mul_X f w hf =>
    obtain ⟨o, ho, e⟩ := hf
    obtain ⟨o', ho', e'⟩ := h2 w
    refine ⟨o * o', ?_, by rw [map_mul, map_mul, map_mul, e, e', eval₂Hom_X']⟩
    have := add_mem (Ideal.mul_mem_right (κ (X w)) _ ho) (Ideal.mul_mem_left _ (algebraMap _ A.R o) ho')
    rwa [show (κ f - algebraMap _ _ o) * κ (X w) + algebraMap _ A.R o * (κ (X w) - algebraMap _ _ o') =
      κ (f * X w) - algebraMap _ _ (o * o') by rw [map_mul, map_mul]; ring] at this

theorem rename_mem_residualSystemMaximalIdeal_iff {W I : Type} {A : CompleteNoetherianLocalAlgebra E} (κ : MvPolynomial W (DiamondGroupRing E q N) →ₐ[OE E] A.R) (a : I → OE E) (t : W → I)
    (h1 : ∀ i, κ (C (gn E q N i)) - 1 ∈ maximalIdeal A.R)
    (h2 : ∀ w, ∃ o, κ (X w) - algebraMap _ _ o ∈ maximalIdeal A.R ∧ rs E o = rs E (a (t w))) (f) :
    rename t f ∈ residualSystemMaximalIdeal (aug E q N).toRingHom a ↔ κ f ∈ maximalIdeal A.R := by
  obtain ⟨o, ho, e⟩ := exists_residue_eval_augmentation κ (a ∘ t) h1 h2 f
  have h3 : rename t f ∈ residualSystemMaximalIdeal (aug E q N).toRingHom a ↔ rs E o = 0 := by
    rw [e]
    show rs E (eval₂ _ _ (rename t f)) = 0 ↔ rs E (eval₂ _ _ f) = 0
    rw [eval₂_rename]
  rw [h3, residue_eq_zero_iff_norm_lt_one₃]
  constructor
  · intro h
    simpa using add_mem ho (A.lam o h)
  · intro h
    by_contra hn
    have hu := (unit_iff.2 hn).map (algebraMap (OE E) A.R)
    have := sub_mem h ho
    rw [sub_sub_cancel] at this
    exact (mem_maximalIdeal _).1 this hu
end DerivedPatching.TaylorWilesLevel
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} {F : Fld} [NumberField F]

def iot {I W : Set (TameTaylorWilesSystems.Pl F)} (h : W ⊆ I) : MvPolynomial W (DiamondGroupRing E q N) →ₐ[OE E] MvPolynomial I (DiamondGroupRing E q N) :=
  (rename (Set.inclusion h)).restrictScalars (OE E)
def sc (W : Type) : DiamondGroupRing E q N →ₐ[OE E] MvPolynomial W (DiamondGroupRing E q N) := IsScalarTower.toAlgHom (OE E) _ _
def eta (W : Set (TameTaylorWilesSystems.Pl F)) {I : Set (TameTaylorWilesSystems.Pl F)} (w : I) : MvPolynomial W (DiamondGroupRing E q N) :=
  if h : w.1 ∈ W then X ⟨w.1, h⟩ else 0

theorem iot_sc_eq_C {I W : Set (TameTaylorWilesSystems.Pl F)} (h : W ⊆ I) (x : DiamondGroupRing E q N) : iot h (sc _ x) = C x :=
  rename_C _ _

theorem lam_C (I : Type) : (maximalIdealExtension₂ E (DiamondGroupRing E q N)).map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N)) =
    maximalIdealExtension₂ E (MvPolynomial I (DiamondGroupRing E q N)) := by
  unfold maximalIdealExtension₂
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    exact ⟨o, ho, (MvPolynomial.algebraMap_apply o).symm⟩
  · rintro ⟨o, ho, rfl⟩
    exact ⟨_, ⟨o, ho, rfl⟩, (MvPolynomial.algebraMap_apply o).symm⟩

theorem map_augmentation_ideal_eq_span_sup {I W : Set (TameTaylorWilesSystems.Pl F)} (h : W ⊆ I) (r : ℕ) :
    (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r).map
        (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N)) =
      Ideal.span (Set.range fun i => iot h (sc _ (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E (MvPolynomial I (DiamondGroupRing E q N)) ^ r := by
  rw [Ideal.map_sup, Ideal.map_pow, lam_C, Ideal.map_span, ← Set.range_comp]
  congr 3
  funext i
  simp [iot_sc_eq_C]

theorem annihilator_eq_primaryPart_annihilator (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation) (hf : A1f) (fd : FiniteDimensional ℚ_[l] E) (hb : ModularityOverCMFields.IsAdmissibleCMField F) (hL : Lrg 5 l F)
    {D : Finset (TameTaylorWilesSystems.Pl F)} {c} {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) D c I ϖ)
    (a : I → OE E) [(residualSystemMaximalIdeal (aug E q N).toRingHom a).IsMaximal] {K : Ideal (DiamondGroupRing E q N)} {r : ℕ}
    (hK : maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r ≤ K) (j : ℕ) :
    Finite (Y.cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom a) (K.map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N))) j) ∧
    Nat.card (Y.cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom a) (K.map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N))) j) =
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ K) j)) ∧
    Y.cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom a) (K.map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N))) j =
      {f | ∀ x ∈ PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ K) j), f • x = 0} := by
  have := noeth_gr (q := q) (N := N) fd
  have h1 : Finite (DiamondGroupRing E q N ⧸ K) := by
    have := fin_gr (q := q) (N := N) fd r
    exact .of_surjective (Ideal.Quotient.factor hK) (Ideal.Quotient.factor_surjective hK)
  have h2 : ∃ r, ∀ x : DiamondGroupRing E q N ⧸ K, l ^ r • x = 0 := ⟨r, fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h3 : (l : DiamondGroupRing E q N) ∈ maximalIdealExtension₂ E _ := Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, by simp⟩
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
    push_cast
    exact Ideal.mul_mem_right _ _ (hK (Ideal.pow_mem_pow h3 r))⟩
  exact hp _ Y.cx (residualSystemMaximalIdeal (aug E q N).toRingHom a) _ j _ (hf l F _ D c I ϖ Y _ j Fact.out hb hL h1 h2).1 ((hx F _ D c I ϖ Y).2.1 K j)

theorem iot_aeval_eta {I W : Set (TameTaylorWilesSystems.Pl F)} (h : W ⊆ I) {x : MvPolynomial I (OE E)}
    (hx : x ∈ supported (OE E) {w : I | w.1 ∈ W}) :
    iot h (aeval (eta (E := E) (q := q) (N := N) W) x) = map (algebraMap (OE E) (DiamondGroupRing E q N)) x := by
  have key : Set.EqOn ((iot h).comp (aeval (eta (E := E) (q := q) (N := N) W)))
      (mapAlgHom (Algebra.ofId (OE E) (DiamondGroupRing E q N)))
      ((Algebra.adjoin (OE E) (X '' {w : I | w.1 ∈ W}) : Subalgebra (OE E) (MvPolynomial I (OE E))) : Set _) := by
    refine AlgHom.eqOn_adjoin_iff.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w.1 ∈ W := hw
    simp [iot, eta, hw', rename_X, Set.inclusion]
  exact key hx

theorem ann_low {D : Finset (TameTaylorWilesSystems.Pl F)} {c} {I W : Set (TameTaylorWilesSystems.Pl F)} {ϖ} {Y : PGL2IwahoriSystem (DiamondGroupRing E q N) D c I ϖ}
    {D₀ : Finset (TameTaylorWilesSystems.Pl F)} {Y₀ : PGL2IwahoriSystem (OE E) D₀ 1 I ϖ} {a a₀ : I → OE E} {K : Type} [AddCommGroup K] [Module (DiamondGroupRing E q N) K]
    {K₀ : Type} [AddCommGroup K₀] [Module (OE E) K₀] {j : ℕ}
    (e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H K j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H K₀ j))
    (he : ∀ f ∈ supported (OE E) {w : I | w.1 ∈ W}, ∀ x, e (map (algebraMap (OE E) (DiamondGroupRing E q N)) f • x) = f • e x)
    {x : MvPolynomial I (OE E)} (hx : x ∈ supported (OE E) {w : I | w.1 ∈ W}) :
    (∀ y ∈ PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H K j), map (algebraMap (OE E) (DiamondGroupRing E q N)) x • y = 0) ↔
      x ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) K₀ j := by
  constructor
  · intro h y hy
    obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
    have h1 := he x hx z
    have h0 : map (algebraMap (OE E) (DiamondGroupRing E q N)) x • z = 0 := Subtype.ext (h z.1 z.2)
    rw [h0, map_zero, hz] at h1
    exact congrArg Subtype.val h1.symm
  · intro h y hy
    have h1 := he x hx ⟨y, hy⟩
    have h2 : x • e ⟨y, hy⟩ = 0 := Subtype.ext (h _ (e _).2)
    rw [h2] at h1
    exact congrArg Subtype.val (e.injective (h1.trans (map_zero e).symm))

theorem gal_k (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation) (hf : A1f) (h2 : A.TypedLiftGivesQuotient) {B : Finset ℕ} {U : Set (Ideal Zb)}
    {D : Finset (TameTaylorWilesSystems.Pl F)} {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ ζ cU ϖ a₀ δ}
    (hsu : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) (hT2 : T2 F B U D R δ E) (hL : Lrg 5 l F) {Q : TaylorWilesData F E q}
    {lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv} {Ri : CompleteNoetherianLocalAlgebra E} {f} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀}
    {J : Bool → ∀ P, Ideal (Rv P).R}
    (L0 : LG F (red R) (HeckePolynomialComparisonPlaces l F B U) Q N (cc D 1 Q lg) ρv Ri f R₀ r₀) (k : Bool)
    (hok : Q.Ok (HeckePolynomialComparisonPlaces l F B U) (red R) N) (hIn : Q.In T (red R) N) (hDg : Dgn Q N (cc D 1 Q lg))
    (hat : ∀ i y, ∃ n : ZMod (l ^ N), cc D 1 Q lg (Q.w i) y = AddMonoidAlgebra.single (Pi.single i n) 1)
    (hLo : AreUniversalLocalLifts F (red R) Rv ρv) (hCut : Cut F (red R) τ ζ ρv J) {a : HeckePolynomialComparisonPlaces l F B U → OE E}
    [(residualSystemMaximalIdeal (aug E q N).toRingHom a).IsMaximal]
    (hD : ∀ i, Q.w i ∉ D) (tm : Tm (Q.lev D) (cc D (if k then 1 else cU) Q lg) ϖ)
    (ch : Q.Ch N D _ (red R) (if k then 1 else cU) (cc D (if k then 1 else cU) Q lg) a)
    (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) (cc D (if k then 1 else cU) Q lg) (HeckePolynomialComparisonPlaces l F B U) ϖ) :
    ∃ 𝔧 : Ideal L0.RN.R, Finite (L0.RN.R ⧸ 𝔧) ∧ (loI f (J k)).map L0.p ≤ 𝔧.map (constPowerSeriesAlgHom L0.RN (4 * T.card)) ∧
      ∀ j, ∀ g ∈ 𝔧.comap L0.κ ^ δ, iot (fun _ h => h.1) g ∈
        Y.cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom a) (maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) ^ N) j := by
  have hA : ∀ j, Y.cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom a) (maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) ^ N) j =
      {f | ∀ x ∈ PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ N) j), f • x = 0} := fun j => by
    have := (annihilator_eq_primaryPart_annihilator hx hp hf hsu.residualCondition.fd hsu.bs hL Y a (le_refl (maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ N)) j).2.2
    rwa [Ideal.map_pow, lam_C] at this
  by_cases hne : ∃ j, PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ N) j) ≠ ⊥
  · obtain ⟨A, ev, ρ, hfin, ty, htr, hann⟩ := hT2 q N N Q _ _ ϖ a Y hok tm ch hne
    have ee : (fun i y => ev (C (cc D (if k then 1 else cU) Q lg (Q.w i) y))) =
        fun i y => ev (C (cc D 1 Q lg (Q.w i) y)) := by
      funext i y; rw [cc, cc, if_neg (hD i), if_neg (hD i)]
    rw [ee] at ty
    obtain ⟨b, hb, hle⟩ := h2 l E F B U D T R τ ζ cU ϖ a₀ q N Q _ Rv ρv Ri f R₀ r₀ J L0 k A ev ρ hsu hIn hDg hat hLo hCut ty htr
    have hfq : Finite (L0.RN.R ⧸ RingHom.ker (b : L0.RN.R →+* A.R)) :=
      Finite.of_injective _ (RingHom.kerLift_injective _)
    have hke : RingHom.ker b = RingHom.ker (b : L0.RN.R →+* A.R) := rfl
    refine ⟨RingHom.ker b, by rw [hke]; exact hfq, hle, fun j g hg => ?_⟩
    have hk : (RingHom.ker b).comap L0.κ = RingHom.ker ev := by
      ext t
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← hb]
      rfl
    rw [hk] at hg
    rw [hA]
    exact fun x hx' => hann j g hg x hx'
  · simp only [not_exists, not_not] at hne
    refine ⟨⊤, ?_, by rw [Ideal.map_top]; exact le_top, fun j g _ => ?_⟩
    · have : Subsingleton (L0.RN.R ⧸ (⊤ : Ideal L0.RN.R)) := Ideal.Quotient.subsingleton_iff.2 rfl
      exact Finite.of_subsingleton
    · rw [hA]
      intro x hx'
      rw [hne j] at hx'
      rw [(Submodule.mem_bot _).1 hx', smul_zero]
end DerivedPatching.TaylorWilesLevel
end
end
