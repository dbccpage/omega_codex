import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartSpecialFibre.ChambersAtVertex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartModuleAtZeroLattices
open CategoryTheory Polynomial _root_.ArtinAllFields _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
attribute [local irreducible] _root_.ArtinAllFields.EF.Sh.depth
open AdelicSymplecticBasics (Fv)
open _root_.ArtinAllFields.Top.PrincipalSeries₂ (cu unitComponent_val₂ cmp_val cmp_ext cmp_part unitComponent_part unitComponent_ext cmp_loc_self cmp_loc_ne cmp_diag)

section group
variable {R : Type} [CommRing R] {G : Type} [Group G] {J : Subgroup G}

theorem coe_lin_hecke_hom (J : Subgroup G) (g : G) : ⇑(lin (perm R J) (perm R J) (Loc.hk R J J g)).hom = Loc.hk R J J g := by
  have ex : ∃ φ : perm R J ⟶ perm R J, ⇑φ.hom = Loc.hk R J J g :=
    ⟨Rep.ofHom ⟨Loc.hk R J J g, fun x => LinearMap.ext fun f => Loc.hecke_mapDomain_smul J J g x f⟩, rfl⟩
  rw [lin, dif_pos ex]
  exact ex.choose_spec

variable {H : Type} [Group H] {J₀ : Subgroup H} (e : H →* G) (q : H ⧸ J₀ → G ⧸ J)

theorem hecke_lmapDomain (he : ∀ h, e h ∈ J ↔ h ∈ J₀) (hq : ∀ h : H, q h = ((e h : G) : G ⧸ J))
    (split : ∀ a ∈ J, ∃ b ∈ J₀, ∃ r ∈ J, (∀ h, r * e h = e h * r) ∧ a = e b * r) (h : H) (f : H ⧸ J₀ →₀ R) :
    Loc.hk R J J (e h) (Finsupp.lmapDomain R R q f) = Finsupp.lmapDomain R R q (Loc.hk R J₀ J₀ h f) := by
  suffices k : Loc.hk R J J (e h) ∘ₗ Finsupp.lmapDomain R R q = Finsupp.lmapDomain R R q ∘ₗ Loc.hk R J₀ J₀ h from
    LinearMap.congr_fun k f
  have inj : Function.Injective q := by
    rintro ⟨a⟩ ⟨b⟩ k
    refine QuotientGroup.eq.2 ((he _).1 ?_)
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.1 ((hq a).symm.trans (k.trans (hq b)))
  have orb : MulAction.orbit J (e h : G ⧸ J) = q '' MulAction.orbit J₀ (h : H ⧸ J₀) := by
    ext y
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨b, hb, r, hr, cm, rfl⟩ := split a ha
      refine ⟨_, ⟨⟨b, hb⟩, rfl⟩, ?_⟩
      change q ((b * h : H) : H ⧸ J₀) = ((e b * r * e h : G) : G ⧸ J)
      rw [hq, map_mul, mul_assoc (e b), cm, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hr]
    · rintro ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
      refine ⟨⟨e b, (he b).2 hb⟩, ?_⟩
      change ((e b * e h : G) : G ⧸ J) = q ((b * h : H) : H ⧸ J₀)
      rw [hq, map_mul]
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  induction x using QuotientGroup.induction_on with | H x =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hq]
  rw [Loc.hecke_single₂, Loc.hecke_single₂, orb, finsum_mem_image inj.injOn]
  have inj' := Finsupp.mapDomain_injective (M := R) inj
  rw [show ∀ f, Finsupp.mapDomain q f = Finsupp.mapDomain.addMonoidHom q f from fun _ => rfl]
  rw [AddMonoidHom.map_finsum_of_injective (Finsupp.mapDomain.addMonoidHom q) inj']
  refine finsum_congr fun y => ?_
  rw [AddMonoidHom.map_finsum_of_injective (Finsupp.mapDomain.addMonoidHom q) inj']
  refine finsum_congr fun _ => ?_
  induction y using QuotientGroup.induction_on with | H y =>
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, MulAction.Quotient.smul_mk, smul_eq_mul, hq, map_mul]
end group

section place
open _root_.ArtinAllFields.Loc
variable {R : Type} [CommRing R] {G : Type} [Group G] {J S : Subgroup G} {N : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F]
  [ProperSpace F] {U : Subgroup Fˣ} (e : GL (Fin N) F →* G)

variable (R) in
def rho (J : Subgroup G) (x : G) : (G ⧸ J →₀ R) →ₗ[R] G ⧸ J →₀ R := Finsupp.lmapDomain R R (x • ·)

def proj (le : J ≤ S) : (G ⧸ J →₀ R) →ₗ[R] G ⧸ S →₀ R := Finsupp.lmapDomain R R (Subgroup.quotientMapOfLE le)

theorem proj_single (le : J ≤ S) (x : G) : proj (R := R) le (Finsupp.single (x : G ⧸ J) 1) = Finsupp.single (x : G ⧸ S) 1 := by
  simp only [proj, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Subgroup.quotientMapOfLE_apply_mk]

theorem rho_single (x y : G) : rho R J x (Finsupp.single (y : G ⧸ J) 1) = Finsupp.single ((x * y : G) : G ⧸ J) 1 := by
  rw [rho, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem proj_rho (le : J ≤ S) (x : G) (f : G ⧸ J →₀ R) : proj le (rho R J x f) = rho R S x (proj le f) := by
  suffices k : proj le ∘ₗ rho R J x = rho R S x ∘ₗ proj le from LinearMap.congr_fun k f
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  induction y using QuotientGroup.induction_on with | H y =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, rho_single, proj_single]

theorem hecke_rho_comm (t x : G) (f : G ⧸ J →₀ R) : Loc.hk R J J t (rho R J x f) = rho R J x (Loc.hk R J J t f) :=
  Loc.hecke_mapDomain_smul J J t x f

variable (R J) in
def emb (J₀ : Subgroup (GL (Fin N) F)) : (GL (Fin N) F ⧸ J₀ →₀ R) →ₗ[R] G ⧸ J →₀ R :=
  Finsupp.lmapDomain R R fun y => ((e y.out : G) : G ⧸ J)

theorem cosetMap {J₀ : Subgroup (GL (Fin N) F)} (he : ∀ b, e b ∈ J ↔ b ∈ J₀) (b : GL (Fin N) F) :
    ((e (b : GL (Fin N) F ⧸ J₀).out : G) : G ⧸ J) = (e b : G) := by
  obtain ⟨c, k⟩ := QuotientGroup.mk_out_eq_mul J₀ b
  rw [k, map_mul]
  exact QuotientGroup.mk_mul_of_mem _ ((he _).2 c.2)

theorem emb_single {J₀ : Subgroup (GL (Fin N) F)} (he : ∀ b, e b ∈ J ↔ b ∈ J₀) (b : GL (Fin N) F) :
    emb R J e J₀ (Finsupp.single (b : GL (Fin N) F ⧸ J₀) 1) = Finsupp.single ((e b : G) : G ⧸ J) 1 := by
  simp only [emb, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cosetMap e he]

theorem hecke_emb₂ {J₀ : Subgroup (GL (Fin N) F)} (he : ∀ b, e b ∈ J ↔ b ∈ J₀)
    (split : ∀ a ∈ J, ∃ b ∈ J₀, ∃ r ∈ J, (∀ h, r * e h = e h * r) ∧ a = e b * r) (h : GL (Fin N) F) (f) :
    Loc.hk R J J (e h) (emb R J e J₀ f) = emb R J e J₀ (Loc.hk R J₀ J₀ h f) :=
  hecke_lmapDomain e _ he (cosetMap e he) split h f

variable (le : J ≤ S) (he : ∀ b, e b ∈ J ↔ b ∈ iwahoriSubgroupWithDiagonal (Fin N) U)
  (split : ∀ a ∈ J, ∃ b ∈ iwahoriSubgroupWithDiagonal (Fin N) U, ∃ r ∈ J, (∀ h, r * e h = e h * r) ∧ a = e b * r)
  (he' : ∀ b, e b ∈ S ↔ b ∈ maxCompact (Fin N) F)

include he he' in
theorem proj_emb (hU : IsTame U) (f) : proj le (emb R J e (iwahoriSubgroupWithDiagonal (Fin N) U) f) = emb R S e (maxCompact (Fin N) F) (down R U f) := by
  suffices k : proj le ∘ₗ emb R J e (iwahoriSubgroupWithDiagonal (Fin N) U) = emb R S e (maxCompact (Fin N) F) ∘ₗ down R U from LinearMap.congr_fun k f
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  induction y using QuotientGroup.induction_on with | H y =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [emb_single e he, proj_single, down_single hU, emb_single e he']

include he he' split in
theorem kills (hU : IsTame U) {t : GL (Fin N) F} (ht : down R U ∘ₗ Loc.hk R _ _ t = down R U) (f : G ⧸ J →₀ R) :
    proj le (Loc.hk R J J (e t) f) = proj le f := by
  suffices k : proj le ∘ₗ Loc.hk R J J (e t) = proj le from LinearMap.congr_fun k f
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  induction y using QuotientGroup.induction_on with | H y =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have h1 : Finsupp.single (y : G ⧸ J) (1 : R) = rho R J y (emb R J e (iwahoriSubgroupWithDiagonal (Fin N) U) (Finsupp.single ((1 : GL (Fin N) F) : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1)) := by
    rw [emb_single e he, rho_single, map_one, mul_one]
  rw [h1, hecke_rho_comm, proj_rho, proj_rho, hecke_emb₂ e he split, proj_emb e le he he' hU, proj_emb e le he he' hU, ← LinearMap.comp_apply (down R U), ht]

include he he' split in
theorem sym (hU : IsDeep R U) (split' : ∀ a ∈ S, ∃ b ∈ maxCompact (Fin N) F, ∃ r ∈ S, (∀ h, r * e h = e h * r) ∧ a = e b * r)
    {ϖ u : Fˣ} (hϖ : IsUniformizer ϖ) (hu : ϖ / u ∈ units F) (I : Finset (Fin N)) (f : G ⧸ J →₀ R) :
    ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard I.card, proj le (Loc.hk R J J (e (Loc.diag (onSet ϖ s))) f) =
      Loc.hk R S S (e (Loc.diag (onSet u I))) (proj le f) := by
  suffices k : ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard I.card, proj le ∘ₗ Loc.hk R J J (e (Loc.diag (onSet ϖ s))) =
      Loc.hk R S S (e (Loc.diag (onSet u I))) ∘ₗ proj le by
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.congr_fun k f
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  induction y using QuotientGroup.induction_on with | H y =>
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.lsingle_apply]
  have h1 : Finsupp.single (y : G ⧸ J) (1 : R) = rho R J y (emb R J e (iwahoriSubgroupWithDiagonal (Fin N) U) (Finsupp.single ((1 : GL (Fin N) F) : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1)) := by
    rw [emb_single e he, rho_single, map_one, mul_one]
  simp only [h1, hecke_rho_comm, proj_rho, hecke_emb₂ e he split, proj_emb e le he he' hU.toIsTame]
  rw [hecke_emb₂ e he' split', ← map_sum, ← map_sum]
  congr 2
  have := down_sym (Λ := R) hU hϖ I
  rw [LinearMap.sum_apply, map_sum] at this
  simp only [tor] at this
  rw [down_single hU.toIsTame]
  refine this.trans ?_
  have same : ((Loc.diag (onSet ϖ I) : GL (Fin N) F) : GL (Fin N) F ⧸ maxCompact (Fin N) F) = (Loc.diag (onSet u I) : GL (Fin N) F) := by
    refine QuotientGroup.eq.2 ?_
    rw [← map_inv, ← map_mul]
    refine Top.PrincipalSeries₂.diag_mem fun k => ?_
    show ((onSet ϖ I)⁻¹ * onSet u I) k ∈ units F
    simp only [Pi.mul_apply, Pi.inv_apply, onSet]
    split_ifs
    · rw [inv_mul_eq_div, ← inv_div]; exact inv_mem hu
    · simp
  rw [Loc.hecke_single₂, Loc.hecke_single₂, same]

include he split in
theorem place (hU : IsDeep R U) (two : IsUnit (2 : R)) (M : Submodule R (G ⧸ J →₀ R)) (τ : Fˣ)
    (gen : ∀ T : Subgroup Fˣ, τ ∈ T → U ≤ T → units F ≤ T)
    (relT : ∀ i f, Loc.hk R J J (e (Loc.diag (Pi.mulSingle i τ))) f - f ∈ M)
    (relW : ∀ (w : Equiv.Perm (Fin N)) f, Loc.hk R J J (e (Loc.perm w⁻¹)) f - f ∈ M)
    {k : GL (Fin N) F} (hk' : k ∈ maxCompact (Fin N) F) (x : G) :
    M.mkQ (Finsupp.single ((x * e k : G) : G ⧸ J) 1) = M.mkQ (Finsupp.single (x : G ⧸ J) 1) := by
  let ψ : (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ R) →ₗ[R] (G ⧸ J →₀ R) ⧸ M := M.mkQ ∘ₗ rho R J x ∘ₗ emb R J e (iwahoriSubgroupWithDiagonal (Fin N) U)
  have inv (t : GL (Fin N) F) (ht : ∀ f, Loc.hk R J J (e t) f - f ∈ M) : ψ ∘ₗ Loc.hk R _ _ t = ψ := LinearMap.ext fun f => by
    simp only [ψ, LinearMap.comp_apply]
    rw [← hecke_emb₂ e he split, ← hecke_rho_comm]
    exact (Submodule.Quotient.eq M).2 (ht _)
  let T : Subgroup (Fin N → Fˣ) :=
    { carrier := {t | ψ ∘ₗ tor R U t = ψ}
      one_mem' := by
        show ψ ∘ₗ _ = ψ
        rw [tor_eq_one (t := (1 : Fin N → Fˣ)) hU.toIsTame fun _ => one_mem _]; exact LinearMap.comp_id _
      mul_mem' := fun {a b} ha hb => by
        show ψ ∘ₗ _ = ψ
        rw [tor_mul hU, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, show ψ ∘ₗ _ = ψ from ha]; exact hb
      inv_mem' := fun {a} ha => by
        show ψ ∘ₗ _ = ψ
        conv_lhs => rw [← show ψ ∘ₗ _ = ψ from ha]
        rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← tor_mul hU, mul_inv_cancel,
          tor_eq_one (t := (1 : Fin N → Fˣ)) hU.toIsTame fun _ => one_mem _]
        exact LinearMap.comp_id _ }
  have memT (t : Fin N → Fˣ) : t ∈ T ↔ ψ ∘ₗ tor R U t = ψ := Iff.rfl
  have hT' (i : Fin N) : ψ ∘ₗ tor R U (Pi.mulSingle i τ) = ψ := inv (Loc.diag (Pi.mulSingle i τ)) (relT i)
  have hU' (i : Fin N) (u : Fˣ) (hu : u ∈ U) : ψ ∘ₗ tor R U (Pi.mulSingle i u) = ψ := by
    rw [tor_eq_one hU.toIsTame fun k => by rw [Pi.mulSingle_apply]; split_ifs; exacts [hu, one_mem _]]
    exact LinearMap.comp_id _
  clear_value T
  have hunits (t : Fin N → Fˣ) (ht : ∀ i, t i ∈ units F) : ψ ∘ₗ tor R U t = ψ := by
    refine (memT t).1 ?_
    rw [← Finset.univ_prod_mulSingle t]
    refine prod_mem fun i _ => ?_
    let f : Fˣ →* (Fin N → Fˣ) := MonoidHom.mulSingle (fun _ : Fin N => Fˣ) i
    have fx (u : Fˣ) : f u = Pi.mulSingle i u := MonoidHom.mulSingle_apply _ _
    have m (u : Fˣ) : u ∈ T.comap f ↔ ψ ∘ₗ tor R U (Pi.mulSingle i u) = ψ := by rw [Subgroup.mem_comap, fx, memT]
    exact (memT _).2 ((m _).1 (gen (T.comap f) ((m τ).2 (hT' i)) (fun u hu => (m u).2 (hU' i u hu)) (ht i)))
  have hw (w : Equiv.Perm (Fin N)) : ψ ∘ₗ weyl R U w = ψ := inv (Loc.perm w⁻¹) (relW w)
  have := vertex hU two ψ hunits hw hk'
  simpa only [ψ, LinearMap.comp_apply, emb_single e he, rho_single, map_one, mul_one] using this

end place

variable {p N : ℕ} {K R ι : Type} [Field K] [NumberField K] [CommRing R] {g : ι → Gen K}

variable (p) in
abbrev lev (v : Pl K) : Subgroup (Fv K v)ˣ := (Loc.units (Fv K v)).map (powMonoidHom (p ^ depth p v))

theorem mem_iwahoriLevel_iff_atPlace {x : GA K N} : x ∈ iwQ p N g ↔ ∀ j, atPlace₂ (g j).w x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (lev p (g j).w) := by
  simp only [iwQ, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem mem_sph {x : GA K N} : x ∈ sph N (Set.range fun j => (g j).w) ↔ ∀ j, atPlace₂ (g j).w x ∈ Loc.maxCompact _ _ := by
  simp [sph, Subgroup.mem_iInf]

theorem loc_mem {J : Subgroup (GA K N)} {P : ∀ v : Pl K, Subgroup (GL (Fin N) (Fv K v))}
    (hJ : ∀ x, x ∈ J ↔ ∀ j, atPlace₂ (g j).w x ∈ P (g j).w) (j : ι) (h : GL (Fin N) (Fv K (g j).w)) :
    ArithmeticGroupCohomology.localToAdelicGL (g j).w h ∈ J ↔ h ∈ P (g j).w := by
  refine (hJ _).trans ⟨fun k => cmp_loc_self h ▸ k j, fun k i => ?_⟩
  by_cases e : (g i).w = (g j).w
  · have m : ∀ w, w = (g j).w → atPlace₂ w (ArithmeticGroupCohomology.localToAdelicGL (g j).w h) ∈ P w := by rintro w rfl; exact (cmp_loc_self h).symm ▸ k
    exact m _ e
  · exact (cmp_loc_ne e h).symm ▸ one_mem _

theorem loc_split {J : Subgroup (GA K N)} {P : ∀ v : Pl K, Subgroup (GL (Fin N) (Fv K v))}
    (hJ : ∀ x, x ∈ J ↔ ∀ j, atPlace₂ (g j).w x ∈ P (g j).w) (j : ι) (a : GA K N) (ha : a ∈ J) :
    ∃ b ∈ P (g j).w, ∃ r ∈ J, (∀ h, r * ArithmeticGroupCohomology.localToAdelicGL (g j).w h = ArithmeticGroupCohomology.localToAdelicGL (g j).w h * r) ∧ a = ArithmeticGroupCohomology.localToAdelicGL (g j).w b * r := by
  let b : GL (Fin N) (Fv K (g j).w) := ArithmeticGroupCohomology.localComponentGL (g j).w a
  have hb : b ∈ P (g j).w := (hJ a).1 ha j
  refine ⟨b, hb, (ArithmeticGroupCohomology.localToAdelicGL (g j).w b)⁻¹ * a, mul_mem (inv_mem ((loc_mem hJ j b).2 hb)) ha, fun h => cmp_ext fun v => ?_, by group⟩
  simp only [map_mul, map_inv]
  rcases eq_or_ne v (g j).w with rfl | c
  · simp [cmp_loc_self, b]
  · simp [cmp_loc_ne c]

theorem exists_idele (w : Pl K) (u : (Fv K w)ˣ) : ∃ a : (Af K)ˣ, cu w a = u ∧ ∀ v ≠ w, cu v a = 1 := by
  have key (v : Pl K) (x : GA K 1) : cu v (Matrix.GeneralLinearGroup.det x) = Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localComponentGL v x) :=
    Units.ext ((ArtinSoluble.Z.K.Ad.ev v).map_det x.val)
  refine ⟨Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localToAdelicGL w (Loc.diag fun _ : Fin 1 => u)), ?_, fun v hv => ?_⟩
  · rw [key, cmp_loc_self]; exact Units.ext (by simp [Loc.IwahoriSchwartzHecke.diag_val])
  · rw [key, cmp_loc_ne hv, map_one]

theorem unitComponent_mem_units {a : (Af K)ˣ} (h : IsSUnit ∅ a) (v : Pl K) : cu v a ∈ Loc.units (Fv K v) := by
  have k : Valued.v (ev v a.val) = 1 := h v (Set.notMem_empty v)
  show ‖ev v a.val‖ = 1
  exact ((Loc.IwahoriCompletions.norm_le_one v).2 k.le).eq_of_not_lt (mt (Loc.IwahoriCompletions.norm_lt_one v).1 (by simp [k]))

theorem isSUnit_of {a : (Af K)ˣ} (h : ∀ v, cu v a ∈ Loc.units (Fv K v)) : IsSUnit ∅ a := fun v _ => by
  have k : ‖ev v a.val‖ = 1 := h v
  exact ((Loc.IwahoriCompletions.norm_le_one v).1 k.le).eq_of_not_lt (mt (Loc.IwahoriCompletions.norm_lt_one v).2 (by simp [k]))

theorem isUniformizer_unif (v : Pl K) : Loc.IsUniformizer (cu v (unif v)) := by
  have ex : ∃ x : Kˣ, v.valuation K x = WithZero.exp (-1 : ℤ) := by
    obtain ⟨x, hx⟩ := v.valuation_exists_uniformizer K
    exact ⟨Units.mk0 x (fun h => WithZero.exp_ne_zero (hx.symm.trans (by rw [h, map_zero]))), hx⟩
  refine Loc.isUniformizer_of_valued v ?_
  rw [unif, unitComponent_part, if_pos (Set.mem_singleton v)]
  refine Eq.trans ?_ (Classical.epsilon_spec ex)
  exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _

theorem uniformizer_mul {F : Type} [NormedField F] {a b : Fˣ} (h : Loc.IsUniformizer b) (k : a / b ∈ Loc.units F) : Loc.IsUniformizer a := by
  have e : ‖(a : F)‖ = ‖(b : F)‖ := by
    have : ‖((a / b : Fˣ) : F)‖ = 1 := k
    rw [Units.val_div_eq_div_val, norm_div] at this
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.2 b.ne_zero)).1 this
  exact ⟨e ▸ h.1, fun x hx => e ▸ h.2 x hx⟩

variable [Fact p.Prime]

theorem units_le {g : Gen K} (hv : g.Valid p) (T : Subgroup (Fv K g.w)ˣ) (hτ : cu g.w g.τ ∈ T) (d : ℕ)
    (hd : (Loc.units (Fv K g.w)).map (powMonoidHom (p ^ d)) ≤ T) : Loc.units (Fv K g.w) ≤ T := by
  have key : ∀ u ∈ Loc.units (Fv K g.w), ∀ e, ∃ k : ℕ, ∃ y ∈ Loc.units (Fv K g.w), u = cu g.w g.τ ^ k * y ^ p ^ e := by
    have one : ∀ u ∈ Loc.units (Fv K g.w), ∃ k : ℕ, ∃ y ∈ Loc.units (Fv K g.w), u = cu g.w g.τ ^ k * y ^ p := by
      intro u hu
      obtain ⟨a, ha, ha'⟩ := exists_idele g.w u
      obtain ⟨k, y, e⟩ := hv.τ_gen a (isSUnit_of fun v => by
        rcases eq_or_ne v g.w with rfl | c
        · rwa [ha]
        · rw [ha' v c]; exact one_mem _)
      have := congrArg (cu g.w) e
      rw [unitComponent_part, if_pos (Set.mem_singleton _), ha, map_mul, map_pow, map_pow] at this
      refine ⟨k, _, ?_, this⟩
      have n : ‖((cu g.w g.τ ^ k * cu g.w y ^ p : (Fv K g.w)ˣ) : Fv K g.w)‖ = 1 := this ▸ hu
      have t : ‖(cu g.w g.τ : Fv K g.w)‖ = 1 := unitComponent_mem_units hv.τ_unit g.w
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_mul, norm_pow, norm_pow, t, one_pow, one_mul] at n
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 n
    intro u hu e
    induction e with
    | zero => exact ⟨0, u, hu, by simp⟩
    | succ e ih =>
      obtain ⟨k, y, hy, rfl⟩ := ih
      obtain ⟨k', y', hy', rfl⟩ := one y hy
      exact ⟨k + k' * p ^ e, y', hy', by rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_assoc, pow_succ' p]⟩
  intro u hu
  obtain ⟨k, y, hy, rfl⟩ := key u hu d
  exact mul_mem (pow_mem hτ k) (hd ⟨y, hy, rfl⟩)

set_option maxHeartbeats 1000000 in
theorem zero' [Fintype ι] (valid : ∀ j, (g j).Valid p) (deep : ∀ j, Loc.IsDeep R (lev p (g j).w)) (two : IsUnit (2 : R))
    (η : ι → R[X]) (z : η = 0)
    (hT : ∀ j (i : Fin N) (x : perm R (iwQ p N g)), (chartT p N g η j i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (ArtinAllFields.EF.Sh.hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)).hom x)) :
    ∃ e : chart p N g η ≅ lat N R (Set.range fun j => (g j).w),
      ∀ j i, chartT p N g η j i ≫ e.hom = e.hom ≫ latticeHecke N R _ (g j).w i := by
  subst z
  let J := iwQ (K := K) p N g
  let S := sph (K := K) N (Set.range fun j => (g j).w)
  let M := gen (perm R J) (chartRel p N g (0 : ι → R[X]) ∪ weylRel p N g)
  have le : J ≤ S := fun x hx => mem_sph.2 fun j => Loc.iwahori_le_maxCompact (deep j).toIsTame (mem_iwahoriLevel_iff_atPlace.1 hx j)
  let π : (GA K N ⧸ J →₀ R) →ₗ[R] GA K N ⧸ S →₀ R := proj le
  let E (j : ι) := ArithmeticGroupCohomology.localToAdelicGL (ι := Fin N) (g j).w
  have memJ (j : ι) (b : GL (Fin N) (Fv K (g j).w)) : E j b ∈ J ↔ b ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (lev p (g j).w) :=
    @loc_mem N K ι _ _ g J (fun v => Loc.iwahoriSubgroupWithDiagonal (Fin N) (lev p v)) (fun x => mem_iwahoriLevel_iff_atPlace (p := p) (g := g)) j b
  have memS (j : ι) (b : GL (Fin N) (Fv K (g j).w)) : E j b ∈ S ↔ b ∈ Loc.maxCompact _ _ :=
    @loc_mem N K ι _ _ g S (fun v => Loc.maxCompact (Fin N) (Fv K v)) (fun x => mem_sph (g := g)) j b
  have spJ (j : ι) : ∀ a ∈ J, ∃ b ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (lev p (g j).w), ∃ r ∈ J, (∀ h, r * E j h = E j h * r) ∧ a = E j b * r :=
    @loc_split N K ι _ _ g J (fun v => Loc.iwahoriSubgroupWithDiagonal (Fin N) (lev p v)) (fun x => mem_iwahoriLevel_iff_atPlace (p := p) (g := g)) j
  have spS (j : ι) : ∀ a ∈ S, ∃ b ∈ Loc.maxCompact (Fin N) (Fv K (g j).w), ∃ r ∈ S, (∀ h, r * E j h = E j h * r) ∧ a = E j b * r :=
    @loc_split N K ι _ _ g S (fun v => Loc.maxCompact (Fin N) (Fv K v)) (fun x => mem_sph (g := g)) j
  have part_eq (j : ι) (a : GA K N) (b : GL (Fin N) (Fv K (g j).w)) (h1 : ArithmeticGroupCohomology.localComponentGL (g j).w a = b)
      (h2 : ∀ v ≠ (g j).w, ArithmeticGroupCohomology.localComponentGL v a = 1) : a = E j b := cmp_ext fun v => by
    rcases eq_or_ne v (g j).w with rfl | c
    · rw [h1, cmp_loc_self]
    · rw [h2 v c, cmp_loc_ne c]
  have diag_eq (j : ι) (a : Fin N → (Af K)ˣ) (h : ∀ k, part {(g j).w} (a k) = a k) : diag a = E j (Loc.diag fun k => cu (g j).w (a k)) := by
    refine part_eq j _ _ (cmp_diag a) fun v hv => ?_
    rw [cmp_diag, show (fun k => cu v (a k)) = 1 from funext fun k => by rw [← h k, unitComponent_part, if_neg (by simpa using hv)]; rfl, map_one]
  have memM {a : perm R J} (h : a ∈ chartRel p N g (0 : ι → R[X]) ∪ weylRel p N g) : a ∈ M :=
    Submodule.subset_span (Set.mem_iUnion.2 ⟨1, a, h, by rw [map_one]; rfl⟩)
  have relT (j : ι) (i : Fin N) (f : GA K N ⧸ J →₀ R) :
      Loc.hk R J J (E j (Loc.diag (Pi.mulSingle i (cu (g j).w (g j).τ)))) f - f ∈ M := by
    have e : diag (Pi.mulSingle i (g j).τ) = E j (Loc.diag (Pi.mulSingle i (cu (g j).w (g j).τ))) := by
      rw [diag_eq j _ fun k => by rw [Pi.mulSingle_apply]; split_ifs; exacts [(valid j).τ_at, map_one _]]
      congr 2; funext k; simp only [Pi.mulSingle_apply]; split_ifs <;> simp
    refine memM (Or.inl (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨i, f, ?_⟩⟩))
    rw [Pi.zero_apply, map_zero, sub_zero, ← e, ← coe_lin_hecke_hom J]
    rfl
  have permGA (j : ι) (w : Equiv.Perm (Fin N)) : ∃ s : GA K N, (∃ σ : Equiv.Perm (Fin N), s.val = σ.permMatrix _) ∧
      part {(g j).w} s = E j (Loc.perm w⁻¹) := by
    refine ⟨⟨w.permMatrix _, w⁻¹.permMatrix _, ?_, ?_⟩, ⟨w, rfl⟩, ?_⟩
    · rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    · rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    refine part_eq j _ _ ?_ fun v hv => by rw [cmp_part, if_neg (by simpa using hv)]
    rw [cmp_part, if_pos (Set.mem_singleton _)]
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [cmp_val, Loc.IwahoriSchwartzHecke.perm_val]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm, apply_ite (ev (g j).w)]
  have relW (j : ι) (w : Equiv.Perm (Fin N)) (f : GA K N ⧸ J →₀ R) : Loc.hk R J J (E j (Loc.perm w⁻¹)) f - f ∈ M := by
    obtain ⟨s, hs, e⟩ := permGA j w
    refine memM (Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, f, ?_⟩⟩⟩))
    rw [← e, ← coe_lin_hecke_hom J]
    rfl
  have πhk (t : GA K N) (ht : t ∈ S) (h1 : ∀ f, π (Loc.hk R J J t f) = π f) (f : perm R J) :
      π ((ArtinAllFields.EF.Sh.hk N R J t - 1).hom f) = 0 := by
    rw [show (ArtinAllFields.EF.Sh.hk N R J t - 1).hom f = (lin (perm R J) (perm R J) (Loc.hk R J J t)).hom f - f from rfl, coe_lin_hecke_hom J, map_sub, h1]
    exact sub_self _
  have gl (j : ι) (t : GL (Fin N) (Fv K (g j).w)) (ht : Loc.down R (lev p (g j).w) ∘ₗ Loc.hk R _ _ t = Loc.down R (lev p (g j).w))
      (f : GA K N ⧸ J →₀ R) : π (Loc.hk R J J (E j t) f) = π f :=
    kills (E j) le (memJ j) (spJ j) (memS j) (deep j).toIsTame ht f
  have MleK : M ≤ LinearMap.ker π := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨x, rfl⟩, a, ha, rfl⟩
    refine LinearMap.mem_ker.2 ((proj_rho le x a).trans (Eq.trans (congrArg _ ?_) (map_zero _)))
    rcases ha with ha | ha
    · simp only [chartRel, Set.mem_iUnion] at ha
      obtain ⟨j, i, f, rfl⟩ := ha
      have ht (k) : (Pi.mulSingle i (cu (g j).w (g j).τ) : Fin N → (Fv K (g j).w)ˣ) k ∈ Loc.units (Fv K (g j).w) := by
        rw [Pi.mulSingle_apply]; split_ifs; exacts [unitComponent_mem_units (valid j).τ_unit _, one_mem _]
      rw [Pi.zero_apply, map_zero, sub_zero]
      refine πhk _ (mem_sph.2 fun k => ?_) (fun f => ?_) f
      · rw [show atPlace₂ (g k).w (diag (Pi.mulSingle i (g j).τ)) = _ from cmp_diag _]
        refine Top.PrincipalSeries₂.diag_mem fun l => ?_
        simp only [Pi.mulSingle_apply]
        split_ifs
        exacts [unitComponent_mem_units (valid j).τ_unit _, by simp]
      · rw [diag_eq j _ fun k => by rw [Pi.mulSingle_apply]; split_ifs; exacts [(valid j).τ_at, map_one _]]
        refine gl j _ (Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_) f
        induction y using QuotientGroup.induction_on with | H y =>
        have u (k) : cu (g j).w ((Pi.mulSingle i (g j).τ : Fin N → (Af K)ˣ) k) ∈ Loc.units (Fv K (g j).w) := by
          rw [Pi.mulSingle_apply]; split_ifs; exacts [unitComponent_mem_units (valid j).τ_unit _, by rw [map_one]; exact one_mem _]
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
        rw [show Loc.hk R _ _ _ _ = _ from tor_single (Λ := R) (deep j).toIsTame u y, Loc.down_single (deep j).toIsTame,
          Loc.down_single (deep j).toIsTame, QuotientGroup.mk_mul_of_mem y (Top.PrincipalSeries₂.diag_mem u)]
    · simp only [weylRel, Set.mem_iUnion] at ha
      obtain ⟨j, s, ⟨σ, hs⟩, f, rfl⟩ := ha
      obtain ⟨s', -, e⟩ := permGA j σ
      have e' : part {(g j).w} s = E j (Loc.perm σ⁻¹) := by
        refine part_eq j _ _ ?_ fun v hv => by rw [cmp_part, if_neg (by simpa using hv)]
        rw [cmp_part, if_pos (Set.mem_singleton _)]
        refine Units.ext (Matrix.ext fun a b => ?_)
        rw [cmp_val, Loc.IwahoriSchwartzHecke.perm_val, hs]
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm, apply_ite (ev (g j).w)]
      refine πhk _ ?_ (fun f => ?_) f
      · rw [e', memS, ]
        exact Subgroup.subset_closure fun a b => by rw [← map_inv, Loc.IwahoriSchwartzHecke.perm_val, Loc.IwahoriSchwartzHecke.perm_val]; split_ifs <;> simp
      · rw [e']
        exact gl j _ (down_weyl_lev (deep j) σ) f
  let mk : (GA K N ⧸ J →₀ R) →ₗ[R] (GA K N ⧸ J →₀ R) ⧸ M := M.mkQ
  let H : Subgroup (GA K N) :=
    { carrier := {k | ∀ x : GA K N, mk (Finsupp.single ((x * k : GA K N) : GA K N ⧸ J) 1) = mk (Finsupp.single (x : GA K N ⧸ J) 1)}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun a b x => by rw [← mul_assoc, b, a]
      inv_mem' := fun {k} h x => by rw [← h (x * k⁻¹), inv_mul_cancel_right] }
  have HJ : J ≤ H := fun k hk x => by rw [QuotientGroup.mk_mul_of_mem x hk]
  have HE (j : ι) (k : GL (Fin N) (Fv K (g j).w)) (hk : k ∈ Loc.maxCompact _ _) : E j k ∈ H := fun x =>
    place (E j) (memJ j) (spJ j) (deep j) two M (cu (g j).w (g j).τ)
      (fun T h1 h2 => units_le (valid j) T h1 (depth p (g j).w) h2) (relT j) (relW j) hk x
  have HS : S ≤ H := by
    suffices ∀ (s : Finset ι), ∀ k ∈ S, (∀ j ∉ s, atPlace₂ (g j).w k ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (lev p (g j).w)) → k ∈ H from
      fun k hk => this Finset.univ k hk (fun j hj => absurd (Finset.mem_univ j) hj)
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun k _ h => HJ (mem_iwahoriLevel_iff_atPlace.2 fun j => h j (Finset.notMem_empty j))
    | insert a s _ ih =>
      intro k hk h
      let b : GL (Fin N) (Fv K (g a).w) := ArithmeticGroupCohomology.localComponentGL (g a).w k
      have hb : b ∈ Loc.maxCompact _ _ := mem_sph.1 hk a
      rw [show k = E a b * ((E a b)⁻¹ * k) by group]
      refine mul_mem (HE a b hb) (ih _ (mul_mem (inv_mem ((memS a b).2 hb)) hk) fun j hj => ?_)
      show ArithmeticGroupCohomology.localComponentGL (g j).w ((E a b)⁻¹ * k) ∈ _
      rw [map_mul, map_inv]
      by_cases e : (g j).w = (g a).w
      · have : ∀ w, w = (g a).w → (ArithmeticGroupCohomology.localComponentGL w (E a b))⁻¹ * ArithmeticGroupCohomology.localComponentGL w k = 1 := by
          rintro w rfl; rw [cmp_loc_self]; exact inv_mul_cancel _
        rw [this _ e]; exact one_mem _
      · rw [cmp_loc_ne e, inv_one, one_mul]
        refine h j fun m => ?_
        rcases Finset.mem_insert.1 m with rfl | m
        exacts [e rfl, hj m]
  let back : (GA K N ⧸ S →₀ R) →ₗ[R] (GA K N ⧸ J →₀ R) ⧸ M :=
    Finsupp.linearCombination R fun y => mk (Finsupp.single ((y.out : GA K N) : GA K N ⧸ J) 1)
  have back1 (x : GA K N) : back (Finsupp.single (x : GA K N ⧸ S) 1) = mk (Finsupp.single (x : GA K N ⧸ J) 1) := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul S x
    simp only [back, Finsupp.linearCombination_single, one_smul]
    rw [e]; exact HS k.2 x
  have bπ : back ∘ₗ π = mk := by
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    induction y using QuotientGroup.induction_on with | H y =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, π, proj_single, back1]
  let le' : ((GA K N ⧸ J →₀ R) ⧸ M) ≃ₗ[R] (GA K N ⧸ S →₀ R) :=
    LinearEquiv.ofLinearMap (M.liftQ π MleK) back (by
      refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
      induction y using QuotientGroup.induction_on with | H y =>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, back1, LinearMap.id_apply]
      exact proj_single le y) (Submodule.linearMap_qext _ (by rw [LinearMap.comp_assoc, Submodule.liftQ_mkQ, bπ]; rfl))
  let eqv : (chart p N g (0 : ι → R[X])).ρ.Equiv (lat N R (Set.range fun j => (g j).w)).ρ :=
    .mk le' (fun x => Submodule.linearMap_qext _ (LinearMap.ext fun f => proj_rho le x f))
  refine ⟨Rep.mkIso eqv, fun j i => ?_⟩
  refine Rep.hom_ext (DFunLike.ext _ _ fun c => ?_)
  induction c using Submodule.Quotient.induction_on with | H f =>
  show (Rep.mkIso eqv).hom.hom ((chartT p N g 0 j i).hom (Submodule.Quotient.mk f)) =
    (lin (perm R S) (perm R S) (Loc.hk R S S (diag fun k => if k ≤ i then unif (g j).w else 1))).hom (π f)
  rw [hT, coe_lin_hecke_hom S]
  show π (∑ s ∈ _, (lin (perm R J) (perm R J) (Loc.hk R J J _)).hom f) = _
  simp only [coe_lin_hecke_hom J]
  rw [map_sum]
  have pu : part {(g j).w} (unif (g j).w) = unif (g j).w := unitComponent_ext fun v => by
    simp only [unif, unitComponent_part]; split_ifs <;> rfl
  have d1 (s : Finset (Fin N)) : diag (fun k => if k ∈ s then (g j).ϖ else 1) = E j (Loc.diag (Loc.onSet (cu (g j).w (g j).ϖ) s)) := by
    rw [diag_eq j _ fun k => by split_ifs; exacts [(valid j).ϖ_at, map_one _]]
    congr 2; funext k; simp only [Loc.onSet]; split_ifs <;> simp
  have d2 : diag (fun k => if k ≤ i then unif (g j).w else 1) = E j (Loc.diag (Loc.onSet (cu (g j).w (unif (g j).w)) (Finset.Iic i))) := by
    rw [diag_eq j _ fun k => by split_ifs; exacts [pu, map_one _]]
    congr 2; funext k; simp only [Loc.onSet, Finset.mem_Iic]; split_ifs <;> simp
  have hϖu : cu (g j).w (g j).ϖ / cu (g j).w (unif (g j).w) ∈ Loc.units _ := by
    rw [← _root_.map_div]; exact unitComponent_mem_units (valid j).ϖ_unif _
  simp only [d1, d2]
  rw [← Fin.card_Iic i]
  exact sym (E j) le (memJ j) (spJ j) (memS j) (deep j) (spS j) (uniformizer_mul (isUniformizer_unif _) hϖu) hϖu (Finset.Iic i) f

end ArtinAllFieldsProofs.ChartModuleAtZeroLattices
