import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BasicModuleResolution.GraphInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.NeatLevelAdelicPowers
open CategoryTheory Topology Filter ArtinAllFields.EF.Sh

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def mkHom {H : Type} [Group H] {A B : Rep.{0} R H} (f : A →ₗ[R] B) (h : ∀ g v, f (A.ρ g v) = B.ρ g (f v)) : A ⟶ B :=
  Rep.ofHom ⟨f, fun g => LinearMap.ext (h g)⟩

@[simp] theorem mkHom_apply {H : Type} [Group H] {A B : Rep.{0} R H} (f : A →ₗ[R] B) (h : ∀ g v, f (A.ρ g v) = B.ρ g (f v)) (v : A) :
    (mkHom f h).hom v = f v := rfl

def kerRep {H : Type} [Group H] {A B : Rep.{0} R H} (f : A ⟶ B) : Rep.{0} R H :=
  Rep.of (X := LinearMap.ker f.hom.toLinearMap)
    { toFun := fun g => (A.ρ g).restrict (p := LinearMap.ker f.hom.toLinearMap) (q := LinearMap.ker f.hom.toLinearMap)
        fun x hx => by simp only [LinearMap.mem_ker] at hx ⊢; erw [Rep.hom_comm_apply, hx, map_zero]
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp }

def kerι {H : Type} [Group H] {A B : Rep.{0} R H} (f : A ⟶ B) : kerRep f ⟶ A :=
  mkHom (LinearMap.ker f.hom.toLinearMap).subtype fun _ _ => rfl

variable (P : Subgroup G)

def gP : Set (G × P × R) := {b | b.1 = b.2.1 ∧ b.2.2 = 1}

def φP : G → P := fun g => if hg : g ∈ P then ⟨g, hg⟩ else 1

theorem φP_of {g : G} (hg : g ∈ P) : φP P g = ⟨g, hg⟩ := dif_pos hg

theorem isGraph_of_isOpen_subgroup (o : IsOpen (P : Set G)) : IsGraph (gP (R := R) P) P (φP P) where
  isOpen := o
  mem b hb := by
    obtain ⟨e1, e2⟩ := hb
    refine ⟨e1 ▸ b.2.1.2, ?_, e2⟩
    rw [φP_of P (e1 ▸ b.2.1.2)]; exact Subtype.ext e1.symm
  gr l hl := ⟨by rw [φP_of P hl], rfl⟩
  mul l hl l' hl' := by rw [φP_of P hl, φP_of P hl', φP_of P (P.mul_mem hl hl')]; rfl

abbrev indP (U : Rep.{0} R P) : Rep.{0} R G := (ind (gP (R := R) P)).obj U

theorem isSmoothAlong_of_isSmooth {U : Rep.{0} R P} (sm : IsSmoothRep U) : IsSmoothAlong P (φP P) U := fun v => by
  have e := sm v
  rw [nhds_subtype, Filter.eventually_comap, Subgroup.coe_one] at e
  filter_upwards [e] with l hl m
  rw [φP_of P m]
  exact hl ⟨l, m⟩ rfl

structure IsSmoothTrivialFreeModQuotient (I : Ideal R) (H : Subgroup G) (U : Rep.{0} R P) : Prop where
  sm : IsSmoothRep U
  triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1
  free : ∃ ι : Type, Nonempty (U ≃ₗ[R] ι →₀ R ⧸ I)

section cover
variable {P} (I : Ideal R) (H : Subgroup G) (ι : Type)

def covRep : Representation R P (P ⧸ H.subgroupOf P →₀ (ι →₀ R ⧸ I)) where
  toFun l := Finsupp.lmapDomain (ι →₀ R ⧸ I) R (fun x : P ⧸ H.subgroupOf P => l • x)
  map_one' := by
    refine LinearMap.ext fun c => ?_
    change Finsupp.mapDomain (fun x : P ⧸ H.subgroupOf P => (1 : P) • x) c = c
    simp only [one_smul]
    exact Finsupp.mapDomain_id
  map_mul' l l' := by
    refine LinearMap.ext fun c => ?_
    change Finsupp.mapDomain _ c = Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext x
    exact mul_smul l l' x

abbrev freeCoverRep : Rep.{0} R P := Rep.of (covRep I H ι)

theorem covRep_apply (l : P) (c : P ⧸ H.subgroupOf P →₀ (ι →₀ R ⧸ I)) :
    covRep I H ι l c = Finsupp.mapDomain (fun x => l • x) c := rfl

variable {I H ι}

theorem rho_out_smul {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (l : P) (x : P ⧸ H.subgroupOf P) :
    U.ρ (l • x).out = U.ρ l * U.ρ x.out := by
  have e : ((l * x.out : P) : P ⧸ H.subgroupOf P) = l • x := by
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl
  have k : ((l • x).out)⁻¹ * (l * x.out) ∈ H.subgroupOf P := QuotientGroup.eq.1 (by rw [e, QuotientGroup.out_eq'])
  rw [← map_mul, show l * x.out = (l • x).out * (((l • x).out)⁻¹ * (l * x.out)) by group, map_mul, triv _ (Subgroup.mem_subgroupOf.1 k), mul_one]

def covB {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (e : U ≃ₗ[R] ι →₀ R ⧸ I) : freeCoverRep I H ι ⟶ U :=
  mkHom (Finsupp.lsum R fun x : P ⧸ H.subgroupOf P => U.ρ x.out ∘ₗ e.symm.toLinearMap) fun l c => by
    change (Finsupp.lsum R _) (Finsupp.mapDomain _ c) = _
    simp only [Finsupp.lsum_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp), map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [rho_out_smul triv]; rfl

theorem freeCoverMap_apply {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (e : U ≃ₗ[R] ι →₀ R ⧸ I) (c) :
    (covB triv e).hom c = c.sum fun x m => U.ρ x.out (e.symm m) := rfl

theorem freeCoverMap_single_one {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (e : U ≃ₗ[R] ι →₀ R ⧸ I) (m) :
    (covB triv e).hom (Finsupp.single ((1 : P) : P ⧸ H.subgroupOf P) m) = e.symm m := by
  rw [freeCoverMap_apply, Finsupp.sum_single_index (by simp)]
  have : ((((1 : P) : P ⧸ H.subgroupOf P)).out : P) ∈ H.subgroupOf P := by
    have := QuotientGroup.out_eq' ((1 : P) : P ⧸ H.subgroupOf P)
    rw [QuotientGroup.eq] at this
    simpa using this
  rw [triv _ (Subgroup.mem_subgroupOf.1 this), Module.End.one_apply]

def freeCoverSection {U : Rep.{0} R P} (e : U ≃ₗ[R] ι →₀ R ⧸ I) : U →ₗ[R] (P ⧸ H.subgroupOf P →₀ (ι →₀ R ⧸ I)) :=
  (Finsupp.lsingle ((1 : P) : P ⧸ H.subgroupOf P)) ∘ₗ e.toLinearMap

theorem freeCoverMap_freeCoverSection {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (e : U ≃ₗ[R] ι →₀ R ⧸ I) (u : U) :
    (covB triv e).hom (freeCoverSection e u) = u := by
  change (covB triv e).hom (Finsupp.single ((1 : P) : P ⧸ H.subgroupOf P) (e u)) = u
  rw [freeCoverMap_single_one, LinearEquiv.symm_apply_apply]

variable (P H) in
def Nrm : Prop := ∀ l ∈ P, ∀ h ∈ H, l * h * l⁻¹ ∈ H

theorem smul_eq_of_mem (nrm : Nrm P H) {l : P} (hl : (l : G) ∈ H) (x : P ⧸ H.subgroupOf P) : l • x = x := by
  induction x using QuotientGroup.induction_on with
  | H y =>
    change ((l * y : P) : P ⧸ H.subgroupOf P) = y
    refine mk_eq_of_mem ?_
    rw [Subgroup.mem_subgroupOf]
    have := nrm _ (y⁻¹).2 _ hl
    simpa [mul_assoc] using this

theorem covRep_triv (nrm : Nrm P H) {l : P} (hl : (l : G) ∈ H) : covRep I H ι l = 1 := by
  refine LinearMap.ext fun c => ?_
  rw [covRep_apply]
  simp only [smul_eq_of_mem nrm hl]
  exact Finsupp.mapDomain_id

theorem isSmoothTrivialFreeModQuotient_freeCoverRep (o : IsOpen (H : Set G)) (nrm : Nrm P H) : IsSmoothTrivialFreeModQuotient P I H (freeCoverRep I H ι) where
  sm c := by
    have : IsOpen ((H.subgroupOf P : Subgroup P) : Set P) := o.preimage continuous_subtype_val
    filter_upwards [this.mem_nhds (Subgroup.one_mem _)] with l hl
    rw [covRep_triv nrm (Subgroup.mem_subgroupOf.1 hl)]; rfl
  triv l hl := covRep_triv nrm hl
  free := ⟨_ × ι, ⟨(Finsupp.curryLinearEquiv R).symm⟩⟩

abbrev o₁ : P ⧸ H.subgroupOf P := ((1 : P) : P ⧸ H.subgroupOf P)

def kerEquiv {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (e : U ≃ₗ[R] ι →₀ R ⧸ I) :
    LinearMap.ker (covB triv e).hom.toLinearMap ≃ₗ[R] Finsupp.supported (ι →₀ R ⧸ I) R {x | x ≠ o₁ (P := P) (H := H)} where
  toFun c := ⟨c.1 - Finsupp.single o₁ (c.1 o₁), (Finsupp.mem_supported' _ _).2 fun x hx => by
    simp only [Set.mem_ofPred_eq, not_not] at hx; subst hx; simp⟩
  map_add' c c' := by ext; simp; abel
  map_smul' r c := by ext; simp [smul_sub]
  invFun d := ⟨d.1 - freeCoverSection e ((covB triv e).hom d.1), by
    simp only [LinearMap.mem_ker]; erw [map_sub, freeCoverMap_freeCoverSection, sub_self]⟩
  left_inv c := by
    have hc : (covB triv e).hom c.1 = 0 := c.2
    ext x : 2
    simp only [freeCoverSection, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    erw [map_sub, hc, freeCoverMap_single_one]
    simp
  right_inv d := by
    have hd : d.1 o₁ = 0 := (Finsupp.mem_supported' _ _).1 d.2 _ (by simp)
    ext x : 2
    simp only [freeCoverSection, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    simp [hd]

theorem isSmoothTrivialFreeModQuotient_ker (o : IsOpen (H : Set G)) (nrm : Nrm P H) {U : Rep.{0} R P} (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1)
    (e : U ≃ₗ[R] ι →₀ R ⧸ I) : IsSmoothTrivialFreeModQuotient P I H (kerRep (covB triv e)) where
  sm c := by
    filter_upwards [(isSmoothTrivialFreeModQuotient_freeCoverRep o nrm).sm c.1] with l hl
    exact Subtype.ext hl
  triv l hl := by
    refine LinearMap.ext fun c => Subtype.ext ?_
    change covRep I H ι l c.1 = c.1
    rw [covRep_triv nrm hl]; rfl
  free := ⟨_ × ι, ⟨(kerEquiv triv e).trans ((Finsupp.supportedEquivFinsupp _).trans (Finsupp.curryLinearEquiv R).symm)⟩⟩

end cover

section induce
variable {H : Type} [Group H]

theorem isSmooth_ind_obj₂ (𝔅 : Set (G × H × R)) (V : Rep.{0} R H) : IsSmoothRep ((ind 𝔅).obj V) := fun f => by
  obtain ⟨-, c, -⟩ := f.2
  have t : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by simpa using (continuous_inv.tendsto (1 : G))
  filter_upwards [t.eventually c] with g hg
  refine Subtype.ext (funext fun x => ?_)
  exact hg x

theorem rho_idem {𝔅 : Set (G × H × R)} {V : Rep.{0} R H} (κ : G →* G) (idem : ∀ x, κ (κ x) = κ x)
    (hinv : ∀ f ∈ indSub 𝔅 V, ∀ g k, κ k = 1 → f (g * k) = f g) (a : G) :
    ((ind 𝔅).obj V).ρ (κ a) = ((ind 𝔅).obj V).ρ a := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  change f.1 ((κ a)⁻¹ * x) = f.1 (a⁻¹ * x)
  have : a⁻¹ * x = (κ a)⁻¹ * x * (x⁻¹ * κ a * a⁻¹ * x) := by group
  rw [this, hinv f.1 f.2 ((κ a)⁻¹ * x) (x⁻¹ * κ a * a⁻¹ * x) (by simp only [map_mul, map_inv, idem]; group)]

theorem sumEquiv_map {𝔅 : Set (G × H × R)} {P : Subgroup G} {φ : G → H} (h : IsGraph 𝔅 P φ) {V V' : Rep.{0} R H}
    (sm : IsSmoothAlong P φ V) (sm' : IsSmoothAlong P φ V') (α : V ⟶ V') (f : (ind 𝔅).obj V) :
    h.sumEquiv V' sm' (((ind 𝔅).map α).hom f) = Finsupp.mapRange α.hom (map_zero _) (h.sumEquiv V sm f) := by
  ext x
  rw [IsGraph.sumEquiv_apply, Finsupp.mapRange_apply, IsGraph.sumEquiv_apply]
  rfl

theorem ind_map_injective (𝔅 : Set (G × H × R)) {V V' : Rep.{0} R H} (α : V ⟶ V') (hα : Function.Injective α.hom) :
    Function.Injective ((ind 𝔅).map α).hom := fun f f' e => by
  have e' := congrArg Subtype.val e
  exact Subtype.ext (funext fun x => hα (congrFun e' x))

theorem ind_exact_ker (𝔅 : Set (G × H × R)) {V V' : Rep.{0} R H} (β : V ⟶ V') :
    Function.Exact ((ind 𝔅).map (kerι β)).hom ((ind 𝔅).map β).hom := by
  intro f
  constructor
  · intro hf
    have hf' : ∀ x, β.hom (f.1 x) = 0 := fun x => congrFun (congrArg Subtype.val hf) x
    obtain ⟨a, c, C, k, e⟩ := f.2
    refine ⟨⟨fun x => ⟨f.1 x, hf' x⟩, fun b hb g => Subtype.ext (a b hb g), c.mono fun x hx g => Subtype.ext (hx g),
      C, k, fun g hg => Subtype.ext (e g hg)⟩, rfl⟩
  · rintro ⟨f', rfl⟩
    refine Subtype.ext (funext fun x => ?_)
    exact (f'.1 x).2

def indSec {𝔅 : Set (G × H × R)} {P : Subgroup G} {φ : G → H} (h : IsGraph 𝔅 P φ) {V V' : Rep.{0} R H}
    (sm : IsSmoothAlong P φ V) (sm' : IsSmoothAlong P φ V') (s : V' →ₗ[R] V) : (ind 𝔅).obj V' →ₗ[R] (ind 𝔅).obj V :=
  (h.sumEquiv V sm).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap s ∘ₗ (h.sumEquiv V' sm').toLinearMap

theorem indSec_spec {𝔅 : Set (G × H × R)} {P : Subgroup G} {φ : G → H} (h : IsGraph 𝔅 P φ) {V V' : Rep.{0} R H}
    (sm : IsSmoothAlong P φ V) (sm' : IsSmoothAlong P φ V') (β : V ⟶ V') (s : V' →ₗ[R] V) (hs : Function.LeftInverse β.hom s) :
    Function.LeftInverse ((ind 𝔅).map β).hom (indSec h sm sm' s) := fun f => by
  apply (h.sumEquiv V' sm').injective
  rw [sumEquiv_map h sm sm', indSec]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply]
  ext x
  simp [hs _]

end induce

end ArtinAllFieldsProofs.NeatLevelAdelicPowers
