import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.FinitenessStatement
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct Topology
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.ShapiroFiniteGeneration
open ArtinAllFieldsProofs.P3_11

theorem map_add' {k Γ : Type} [CommRing k] [Group Γ] {A B : Rep k Γ} (f g : A ⟶ B) (n : ℕ) :
    groupHomology.map (MonoidHom.id Γ) (f + g) n =
      groupHomology.map (MonoidHom.id Γ) f n + groupHomology.map (MonoidHom.id Γ) g n := by
  have h : groupHomology.chainsMap (MonoidHom.id Γ) (f + g) =
      groupHomology.chainsMap (MonoidHom.id Γ) f + groupHomology.chainsMap (MonoidHom.id Γ) g := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext ?_
    simp only [HomologicalComplex.add_f_apply, ModuleCat.hom_add,
      groupHomology.chainsMap_id_f_hom_eq_mapRange, Rep.add_hom]
    ext : 2
    simp
  rw [groupHomology.map, h, HomologicalComplex.homologyMap_add]
  rfl

theorem map_sum' {k Γ : Type} [CommRing k] [Group Γ] {A B : Rep k Γ} {ι : Type*} (s : Finset ι)
    (f : ι → (A ⟶ B)) (n : ℕ) :
    groupHomology.map (MonoidHom.id Γ) (∑ i ∈ s, f i) n =
      ∑ i ∈ s, groupHomology.map (MonoidHom.id Γ) (f i) n := by
  let T : (A ⟶ B) →+ (groupHomology A n ⟶ groupHomology B n) :=
    AddMonoidHom.mk' (fun f => groupHomology.map (MonoidHom.id Γ) f n) (fun f g => map_add' f g n)
  exact map_sum T f s

theorem finite_of_id_sum {k Γ : Type} [CommRing k] [Group Γ] {A : Rep k Γ} {ι : Type*} (s : Finset ι)
    (B : ι → Rep k Γ) (i : ∀ x, B x ⟶ A) (q : ∀ x, A ⟶ B x) (h : ∑ x ∈ s, q x ≫ i x = 𝟙 A) (n : ℕ)
    (hB : ∀ x ∈ s, Module.Finite k (groupHomology (B x) n)) : Module.Finite k (groupHomology A n) := by
  let F : ι → Submodule k (groupHomology A n) :=
    fun x => LinearMap.range (groupHomology.map (MonoidHom.id Γ) (i x) n).hom
  have htop : (⊤ : Submodule k (groupHomology A n)) = s.sup F := by
    refine le_antisymm (fun y _ => ?_) le_top
    have e := congr(groupHomology.map (MonoidHom.id Γ) $h n)
    rw [map_sum', groupHomology.map_id] at e
    simp only [groupHomology.map_id_comp] at e
    have e2 := congr(($e).hom y)
    simp only [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq] at e2
    rw [← e2]
    exact Submodule.sum_mem _ fun x hx => Finset.le_sup (f := F) hx ⟨_, rfl⟩
  refine ⟨?_⟩
  rw [htop]
  refine Finset.sup_induction Submodule.fg_bot (fun a ha b hb => ha.sup hb) fun x hx => ?_
  have := hB x hx
  exact Module.Finite.iff_fg.mp inferInstance

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]
  (J : Subgroup G) (σ : Representation O J V) {Γ : Type} [Group Γ] (ι : Γ →* G) (g : G)

variable (M) in
def tensorLevelRepresentation : Representation O J (V ⊗[O] M) where
  toFun := SchwartzLifting.tensorCoeffAction J σ
  map_one' := by ext v m; simp [SchwartzLifting.tensorCoeffAction]
  map_mul' a b := by ext v m; simp [SchwartzLifting.tensorCoeffAction]

theorem mem_Gam {γ : Γ} (h : γ ∈ IntegralWeightHeckeData.Gam ι J g) : g⁻¹ * ι γ * g ∈ J := by
  obtain ⟨a, ha, he⟩ := h
  rw [← he]
  simpa [MulAut.conj_apply, mul_assoc] using ha

def cj : IntegralWeightHeckeData.Gam ι J g →* J where
  toFun γ := ⟨g⁻¹ * ι γ * g, mem_Gam J ι g γ.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

variable (M) in
def w0 : Representation O (IntegralWeightHeckeData.Gam ι J g) (V ⊗[O] M) := (tensorLevelRepresentation M J σ).comp (cj J ι g)

variable (M) in
abbrev W : Rep O (IntegralWeightHeckeData.Gam ι J g) := Rep.of (w0 M J σ ι g)

open Classical in
def bump (w : V ⊗[O] M) : G → V ⊗[O] M :=
  fun x => if h : g⁻¹ * x ∈ J then tensorLevelRepresentation M J σ (⟨_, h⟩ : J)⁻¹ w else 0

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem bump_mul (w : V ⊗[O] M) (x : G) (j : J) :
    bump J σ g w (x * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (bump J σ g w x) := by
  unfold bump
  by_cases h : g⁻¹ * x ∈ J
  · have h' : g⁻¹ * (x * j) ∈ J := by rw [← mul_assoc]; exact J.mul_mem h j.2
    rw [dif_pos h, dif_pos h']
    have e : (⟨_, h'⟩ : J)⁻¹ = j⁻¹ * (⟨_, h⟩ : J)⁻¹ := by
      rw [← mul_inv_rev]; congr 1; exact Subtype.ext (mul_assoc _ _ _).symm
    rw [e, map_mul]
    rfl
  · have h' : g⁻¹ * (x * j) ∉ J := by
      rw [← mul_assoc]; exact fun hh => h (by simpa using J.mul_mem hh (J.inv_mem j.2))
    rw [dif_neg h, dif_neg h', map_zero]

theorem bump_mem (hK : IsCompact (J : Set G)) (w : V ⊗[O] M) : bump J σ g w ∈ SchwartzLifting.A M J σ := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact (hK.smul g) fun x hx => ?_,
    bump_mul J σ g w⟩
  by_contra h
  refine hx ?_
  have : g⁻¹ * x ∉ J := fun hh => h ⟨g⁻¹ * x, hh, by simp⟩
  simp [bump, this]

variable (M) in
def bumpLinearMap (hK : IsCompact (J : Set G)) : V ⊗[O] M →ₗ[O] SchwartzLifting.A M J σ where
  toFun w := ⟨bump J σ g w, bump_mem J σ g hK w⟩
  map_add' a b := Subtype.ext (funext fun x => by
    by_cases h : g⁻¹ * x ∈ J <;> simp [bump, h])
  map_smul' c a := Subtype.ext (funext fun x => by
    by_cases h : g⁻¹ * x ∈ J <;> simp [bump, h])

theorem bumpLinearMap_comm (hK : IsCompact (J : Set G)) (γ : IntegralWeightHeckeData.Gam ι J g) (w : V ⊗[O] M) :
    bumpLinearMap M J σ g hK (tensorLevelRepresentation M J σ (cj J ι g γ) w) = SchwartzLifting.leftTranslationRep₄ M J σ ι γ (bumpLinearMap M J σ g hK w) := by
  refine Subtype.ext (funext fun x => ?_)
  change bump J σ g _ x = bump J σ g w ((ι γ)⁻¹ * x)
  have ha := mem_Gam J ι g γ.2
  have e : g⁻¹ * ((ι γ)⁻¹ * x) = (g⁻¹ * ι γ * g)⁻¹ * (g⁻¹ * x) := by group
  unfold bump
  by_cases h : g⁻¹ * x ∈ J
  · have h' : g⁻¹ * ((ι γ)⁻¹ * x) ∈ J := by rw [e]; exact J.mul_mem (J.inv_mem ha) h
    rw [dif_pos h, dif_pos h', ← Module.End.mul_apply, ← map_mul]
    congr 2
    refine inv_injective ?_
    rw [mul_inv_rev, inv_inv, inv_inv]
    exact Subtype.ext e.symm
  · have h' : g⁻¹ * ((ι γ)⁻¹ * x) ∉ J := by
      rw [e]; exact fun hh => h (by simpa only [mul_inv_cancel_left] using J.mul_mem ha hh)
    rw [dif_neg h, dif_neg h']

variable (M) in
def incl (hK : IsCompact (J : Set G)) :
    Rep.ind (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) :=
  (Rep.indResHomEquiv (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g) (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))).symm
    (Rep.ofHom ⟨bumpLinearMap M J σ g hK, fun γ => LinearMap.ext (bumpLinearMap_comm J σ ι g hK γ)⟩)

theorem incl_mk (hK : IsCompact (J : Set G)) (δ : Γ) (w : V ⊗[O] M) :
    (incl M J σ ι g hK).hom (Representation.IndV.mk _ _ δ w) =
      SchwartzLifting.leftTranslationRep₄ M J σ ι δ⁻¹ (bumpLinearMap M J σ g hK w) := by
  change ((Rep.indResHomEquiv (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g) (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))).symm
    _).hom (Representation.IndV.mk (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) δ w) = _
  simp [Rep.indResHomEquiv_symm_apply]

variable (M) in
def term (δ : Γ) : SchwartzLifting.A M J σ →ₗ[O] Rep.ind (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g) :=
  Representation.IndV.mk (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) δ⁻¹ ∘ₗ
    (LinearMap.proj (ι δ * g)) ∘ₗ (SchwartzLifting.A M J σ).subtype

theorem term_mul (δ : Γ) (s : IntegralWeightHeckeData.Gam ι J g) (F : SchwartzLifting.A M J σ) :
    term M J σ ι g (δ * s) F = term M J σ ι g δ F := by
  have e : ι (δ * (s : Γ)) * g = (ι δ * g) * (cj J ι g s : J) := by simp [cj, mul_assoc]
  have hF : F.1 (ι (δ * (s : Γ)) * g) = w0 M J σ ι g s⁻¹ (F.1 (ι δ * g)) := by
    rw [e, F.2.2, w0, MonoidHom.comp_apply, map_inv (cj J ι g)]
    rfl
  change Representation.IndV.mk (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) (δ * s)⁻¹ (F.1 (ι (δ * (s : Γ)) * g)) =
    Representation.IndV.mk (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) δ⁻¹ (F.1 (ι δ * g))
  rw [hF, mul_inv_rev]
  have key := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular O Γ).comp (IntegralWeightHeckeData.Gam ι J g).subtype) (w0 M J σ ι g))
    s⁻¹ (MonoidAlgebra.single δ⁻¹ (1 : O) ⊗ₜ[O] F.1 (ι δ * g))
  simpa using key

theorem term_out (δ : Γ) (F : SchwartzLifting.A M J σ) :
    term M J σ ι g (Quotient.out (δ : Γ ⧸ IntegralWeightHeckeData.Gam ι J g)) F = term M J σ ι g δ F := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (IntegralWeightHeckeData.Gam ι J g) δ
  rw [hs, term_mul]

theorem term_supp (hJ : IsOpen (J : Set G)) (F : SchwartzLifting.A M J σ) :
    (Function.support fun c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g => term M J σ ι g c.out F).Finite := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have hinj : Function.Injective (fun c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g => ((ι c.out * g : G) : G ⧸ J)) := by
    intro a b h
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    have h' := QuotientGroup.eq.mp h
    refine ⟨_, h', ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  refine ((((F.2.1 : IsCompact (tsupport F.1)).image continuous_quotient_mk').finite_of_discrete).preimage
    hinj.injOn).subset fun c hc => ?_
  refine ⟨_, subset_tsupport _ (?_ : F.1 (ι c.out * g) ≠ 0), rfl⟩
  intro h0
  exact hc (by simp [term, h0])

variable (M) in
def inducedProjection (hJ : IsOpen (J : Set G)) : SchwartzLifting.A M J σ →ₗ[O] Rep.ind (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g) where
  toFun F := ∑ᶠ c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g, term M J σ ι g c.out F
  map_add' a b := by
    rw [← finsum_add_distrib (term_supp J σ ι g hJ a) (term_supp J σ ι g hJ b)]
    exact finsum_congr fun c => map_add _ a b
  map_smul' r a := by
    rw [RingHom.id_apply, smul_finsum' r (term_supp J σ ι g hJ a)]
    exact finsum_congr fun c => map_smul _ r a

theorem term_rho (γ δ : Γ) (F : SchwartzLifting.A M J σ) :
    term M J σ ι g δ (SchwartzLifting.leftTranslationRep₄ M J σ ι γ F) =
      (Rep.ind (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g)).ρ γ (term M J σ ι g (γ⁻¹ * δ) F) := by
  change Representation.IndV.mk (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) δ⁻¹ (F.1 ((ι γ)⁻¹ * (ι δ * g))) =
    Representation.ind (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) γ
      (Representation.IndV.mk (IntegralWeightHeckeData.Gam ι J g).subtype (w0 M J σ ι g) (γ⁻¹ * δ)⁻¹ (F.1 (ι (γ⁻¹ * δ) * g)))
  rw [Representation.ind_mk]
  simp [mul_assoc]

variable (M) in
def proj (hJ : IsOpen (J : Set G)) :
    Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.ind (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g) :=
  Rep.ofHom ⟨inducedProjection M J σ ι g hJ, fun γ => LinearMap.ext fun F => by
    change (∑ᶠ c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g, term M J σ ι g c.out (SchwartzLifting.leftTranslationRep₄ M J σ ι γ F)) =
      (Rep.ind (IntegralWeightHeckeData.Gam ι J g).subtype (W M J σ ι g)).ρ γ (∑ᶠ c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g, term M J σ ι g c.out F)
    rw [map_finsum _ (term_supp J σ ι g hJ F)]
    refine finsum_eq_of_bijective (fun c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g => γ⁻¹ • c) (MulAction.bijective _) fun c => ?_
    rw [term_rho, ← term_out J σ ι g (γ⁻¹ * c.out) F]
    congr 3
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl⟩

theorem comp_apply_at (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) (F : SchwartzLifting.A M J σ) (x : G) :
    ((proj M J σ ι g hJ ≫ incl M J σ ι g hK).hom F).1 x =
      ∑ᶠ c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g, bump J σ g (F.1 (ι c.out * g)) ((ι c.out)⁻¹ * x) := by
  let E : SchwartzLifting.A M J σ →ₗ[O] V ⊗[O] M := LinearMap.proj x ∘ₗ (SchwartzLifting.A M J σ).subtype
  change (E ∘ₗ (incl M J σ ι g hK).hom.toLinearMap) (∑ᶠ c : Γ ⧸ IntegralWeightHeckeData.Gam ι J g, term M J σ ι g c.out F) = _
  rw [map_finsum _ (term_supp J σ ι g hJ F)]
  refine finsum_congr fun c => ?_
  change E ((incl M J σ ι g hK).hom (Representation.IndV.mk _ _ _ _)) = _
  rw [incl_mk, inv_inv]
  rfl

open Classical in
theorem comp_apply_eq (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) (F : SchwartzLifting.A M J σ) (x : G) :
    ((proj M J σ ι g hJ ≫ incl M J σ ι g hK).hom F).1 x =
      if ∃ γ : Γ, g⁻¹ * ((ι γ)⁻¹ * x) ∈ J then F.1 x else 0 := by
  rw [comp_apply_at]
  split_ifs with h
  · obtain ⟨γ, hγ⟩ := h
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (IntegralWeightHeckeData.Gam ι J g) γ
    have hm : g⁻¹ * ((ι (Quotient.out (γ : Γ ⧸ IntegralWeightHeckeData.Gam ι J g)))⁻¹ * x) ∈ J := by
      have := J.mul_mem (J.inv_mem (mem_Gam J ι g s.2)) hγ
      simpa [hs, mul_assoc] using this
    rw [finsum_eq_single _ (γ : Γ ⧸ IntegralWeightHeckeData.Gam ι J g)]
    · unfold bump
      rw [dif_pos hm]
      have := F.2.2 (ι (Quotient.out (γ : Γ ⧸ IntegralWeightHeckeData.Gam ι J g)) * g) ⟨_, hm⟩
      simpa [tensorLevelRepresentation, mul_assoc] using this.symm
    · intro c hc
      unfold bump
      rw [dif_neg]
      intro hc'
      apply hc
      rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]
      refine ⟨_, J.mul_mem hc' (J.inv_mem hγ), ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
  · refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
    unfold bump
    rw [dif_neg]
    exact fun hc => h ⟨_, hc⟩

theorem exists_reps (S : Finset G) (hS : ∀ x, ∃ γ : Γ, ∃ f ∈ S, ∃ j ∈ J, x = ι γ * f * j) :
    ∃ R : Finset G, ∀ x, ∃! f, f ∈ R ∧ ∃ γ : Γ, f⁻¹ * ((ι γ)⁻¹ * x) ∈ J := by
  classical
  refine ⟨S.image fun f => Quotient.out (DoubleCoset.mk ι.range J f), fun x => ?_⟩
  have key : ∀ f : G, (∃ γ : Γ, f⁻¹ * ((ι γ)⁻¹ * x) ∈ J) ↔
      DoubleCoset.mk ι.range J f = DoubleCoset.mk ι.range J x := by
    intro f
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨γ, h⟩
      exact ⟨ι γ, ⟨γ, rfl⟩, _, h, by group⟩
    · rintro ⟨_, ⟨γ, rfl⟩, j, hj, rfl⟩
      exact ⟨γ, by simpa [mul_assoc] using hj⟩
  have hout : ∀ q : DoubleCoset.Quotient (ι.range : Set G) (J : Set G),
      DoubleCoset.mk ι.range J q.out = q := fun q => Quotient.out_eq q
  refine ⟨Quotient.out (DoubleCoset.mk ι.range J x), ⟨?_, (key _).mpr (hout _)⟩, ?_⟩
  · obtain ⟨γ, f, hf, j, hj, e⟩ := hS x
    refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
    exact congrArg Quotient.out ((key f).mp ⟨γ, by simpa [e, mul_assoc] using hj⟩)
  · rintro f ⟨hf, hf'⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf
    exact congrArg Quotient.out ((hout _).symm.trans ((key _).mp hf'))

theorem sum_eq_id (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) (R : Finset G)
    (hR : ∀ x, ∃! f, f ∈ R ∧ ∃ γ : Γ, f⁻¹ * ((ι γ)⁻¹ * x) ∈ J) :
    ∑ g ∈ R, proj M J σ ι g hJ ≫ incl M J σ ι g hK = 𝟙 (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F => ?_))
  refine Subtype.ext (funext fun x => ?_)
  let T : (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) →+ V ⊗[O] M :=
    AddMonoidHom.mk' (fun f => (f.hom F).1 x) (fun _ _ => rfl)
  change T (∑ g ∈ R, proj M J σ ι g hJ ≫ incl M J σ ι g hK) = F.1 x
  rw [map_sum]
  change ∑ g ∈ R, ((proj M J σ ι g hJ ≫ incl M J σ ι g hK).hom F).1 x = F.1 x
  rw [Finset.sum_congr rfl (fun g _ => comp_apply_eq J σ ι g hK hJ F x)]
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := hR x
  rw [Finset.sum_eq_single f (fun b hb hne => if_neg fun hb' => hne (hu b ⟨hb, hb'⟩))
    (fun h => absurd hf h), if_pos hf']

end ArtinAllFieldsLemmas.ShapiroFiniteGeneration

open ArtinAllFieldsProofs.P3_11 in
theorem ArtinAllFieldsProofs.P3_11.shapiroHomologyFinitelyGenerated_holds : ArtinAllFieldsProofs.P3_11.ShapiroHomologyFinitelyGenerated := by
  classical
  intro G _ _ _ _ p _ O V M _ _ _ _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell H _ Γ _ ι hF hW k
  obtain ⟨S, hS⟩ := hF
  obtain ⟨R, hR⟩ := ArtinAllFieldsLemmas.ShapiroFiniteGeneration.exists_reps J ι S hS
  refine ArtinAllFieldsLemmas.ShapiroFiniteGeneration.finite_of_id_sum R _ _ _
    (ArtinAllFieldsLemmas.ShapiroFiniteGeneration.sum_eq_id (M := M) J σ ι H.compactJ H.openJ R hR) k fun g _ => ?_
  have : Module.Finite O (ArtinAllFieldsLemmas.ShapiroFiniteGeneration.W M J σ ι g) :=
    inferInstanceAs (Module.Finite O (V ⊗[O] M))
  have := hW g (ArtinAllFieldsLemmas.ShapiroFiniteGeneration.W M J σ ι g) this k
  exact Module.Finite.equiv (groupHomology.indIso (IntegralWeightHeckeData.Gam ι J g) _ k).toLinearEquiv.symm
