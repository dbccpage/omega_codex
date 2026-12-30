import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Statement
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.PermutationModules
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology

def GroupRingModuleOfAction {Γ A : Type} [Group Γ] [CommGroup A] (_act : Γ →* MulAut A) : Type := Additive A
section
variable {Γ A : Type} [Group Γ] [CommGroup A] (act : Γ →* MulAut A)
instance : AddCommGroup (GroupRingModuleOfAction act) := inferInstanceAs (AddCommGroup (Additive A))
def GroupRingModuleOfAction.rep : Γ →* Module.End ℤ (Additive A) where
  toFun g := (MonoidHom.toAdditive (act g).toMonoidHom).toIntLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp
instance : Module (IntegralGroupRing₂ Γ) (GroupRingModuleOfAction act) :=
  Module.compHom (Additive A) (MonoidAlgebra.lift ℤ (Module.End ℤ (Additive A)) Γ (GroupRingModuleOfAction.rep act)).toRingHom
def GroupRingModuleOfAction.mk (a : A) : GroupRingModuleOfAction act := Additive.ofMul a
variable {act}
def GroupRingModuleOfAction.val (x : GroupRingModuleOfAction act) : A := Additive.toMul (α := A) x
theorem GroupRingModuleOfAction.val_smul (g : Γ) (x : GroupRingModuleOfAction act) : (o g • x).val = act g x.val := by
  change Additive.toMul (MonoidAlgebra.lift ℤ (Module.End ℤ (Additive A)) Γ (GroupRingModuleOfAction.rep act) (MonoidAlgebra.of ℤ Γ g) x) = _
  rw [MonoidAlgebra.lift_of]; rfl
theorem GroupRingModuleOfAction.val_add (x y : GroupRingModuleOfAction act) : (x + y).val = x.val * y.val := rfl
theorem GroupRingModuleOfAction.val_zero : (0 : GroupRingModuleOfAction act).val = 1 := rfl
theorem GroupRingModuleOfAction.val_neg (x : GroupRingModuleOfAction act) : (-x).val = x.val⁻¹ := rfl
theorem GroupRingModuleOfAction.val_nsmul (n : ℕ) (x : GroupRingModuleOfAction act) : (n • x).val = x.val ^ n := rfl
theorem GroupRingModuleOfAction.val_mk (a : A) : (GroupRingModuleOfAction.mk act a).val = a := rfl
theorem GroupRingModuleOfAction.ext {x y : GroupRingModuleOfAction act} (h : x.val = y.val) : x = y := h
end
def mkLin {Γ A B : Type} [Group Γ] [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] [AddCommGroup B] [Module (IntegralGroupRing₂ Γ) B]
    (f : A →+ B) (h : ∀ (g : Γ) a, f (o g • a) = o g • f a) : A →ₗ[IntegralGroupRing₂ Γ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' x a := by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact h g a
    | add x y hx hy => simp only [add_smul, map_add, RingHom.id_apply] at *; rw [hx, hy]
    | smul n x hx => simp only [smul_assoc, map_zsmul, RingHom.id_apply] at *; rw [hx]
def mkSub {Γ A : Type} [Group Γ] [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (S : AddSubgroup A)
    (h : ∀ (g : Γ), ∀ a ∈ S, o g • a ∈ S) : Submodule (IntegralGroupRing₂ Γ) A where
  toAddSubmonoid := S.toAddSubmonoid
  smul_mem' x a ha := by
    change x • a ∈ S
    induction x using MonoidAlgebra.induction_on with
    | of g => exact h g a ha
    | add x y hx hy => rw [add_smul]; exact S.add_mem hx hy
    | smul n x hx => rw [smul_assoc]; exact S.zsmul_mem hx n

structure Dat (l : ℕ) where
  F : Fld
  K : Fld
  T : Finset (Ideal Zb)
  prime : l.Prime
  tr : TR F
  fd : FiniteDimensional ℚ K
  gal : GalOver F K
  mu : ClassFieldsTheory.ContainsRootsOfUnity₂ K (l ^ 2)
  reps : Reps F T
  ell : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → (l : Zb) ∉ P
  unr : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → LocalInertiaGroup F P ≤ Gal K
  c : InfinitePlace F → Gal F
  hc : ∀ v, IsConjAt F v (c v)

namespace Dat
variable {l : ℕ} (E : Dat l)
instance : NumberField E.K := { to_finiteDimensional := E.fd }
instance : NumberField E.F := { to_finiteDimensional := E.tr.1 }
theorem mem (g : Gal E.F) (x : E.K) : (g : G) x ∈ E.K := ClassFieldsTheory.I.map_mem E.gal g x
def res : Gal E.F →* RingAut E.K where
  toFun g :=
    { toFun := fun x => ⟨(g : G) x, E.mem g x⟩
      invFun := fun x => ⟨((g⁻¹ : Gal E.F) : G) x, E.mem g⁻¹ x⟩
      left_inv := fun x => Subtype.ext ((g : G).symm_apply_apply x)
      right_inv := fun x => Subtype.ext ((g : G).apply_symm_apply x)
      map_mul' := fun _ _ => Subtype.ext (map_mul (g : G) _ _)
      map_add' := fun _ _ => Subtype.ext (map_add (g : G) _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev Γ : Type := E.res.range
def p : Gal E.F →* E.Γ := E.res.rangeRestrict
theorem p_surj : Function.Surjective E.p := E.res.rangeRestrict_surjective
theorem p_val (g : Gal E.F) (x : E.K) : (((E.p g).1 x : E.K) : Qb) = (g : G) x := rfl
theorem p_one {g : Gal E.F} : E.p g = 1 ↔ (g : G) ∈ Gal E.K :=
  ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      rw [← E.p_val g ⟨x, hx⟩, h]; rfl,
    fun h => Subtype.ext (RingEquiv.ext fun x => Subtype.ext
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2))⟩
instance : Finite (RingAut E.K) :=
  Finite.of_injective (fun σ : RingAut E.K => (σ.toRingHom.toRatAlgHom : E.K →ₐ[ℚ] E.K))
    fun _ _ h => RingEquiv.ext fun x => AlgHom.congr_fun h x
instance : Fintype E.Γ := Fintype.ofFinite _
instance : MulAction E.Γ (ClassFieldsTheory.Pl E.K) where
  smul σ w := ClassFieldsTheory.I.cmp (σ⁻¹).1 w
  one_smul w := ClassFieldsTheory.I.finitePlace_ext_valuation fun a => (ClassFieldsTheory.I.val_cmp _ w a).trans (by rw [inv_one]; rfl)
  mul_smul σ τ w := ClassFieldsTheory.I.finitePlace_ext_valuation fun a => (ClassFieldsTheory.I.val_cmp _ w a).trans
    (((ClassFieldsTheory.I.val_cmp _ _ a).trans (ClassFieldsTheory.I.val_cmp _ w _)).trans (by rw [mul_inv_rev]; rfl)).symm
theorem val_smul (σ : E.Γ) (w : ClassFieldsTheory.Pl E.K) (a : E.K) :
    (σ • w).valuation E.K a = w.valuation E.K ((σ⁻¹).1 a) := ClassFieldsTheory.I.val_cmp _ w a
def aK : E.Γ →* MulAut E.Kˣ where
  toFun σ := Units.mapEquiv σ.1.toMulEquiv
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev FiniteIdeles₂ : Type := (FiniteAdeleRing (𝓞 E.K) E.K)ˣ
def x (P : E.T) : Pt := ptP E.K E.fd P.1 (E.reps.1 P.1 P.2)
def y (P : E.T) : ClassFieldsTheory.Pl E.K := (E.x P).v
def D (P : E.T) : Subgroup (Gal E.F) := (WW E.F P.1).subgroupOf (Gal E.F)
end Dat

structure Obj {l : ℕ} (E : Dat l) where
  aJ : E.Γ →* MulAut E.FiniteIdeles₂
  haJ : ∀ σ a, ((1, aJ σ a) : IdeleGroup₄ E.K) = io σ.1.toRingHom (1, a)
  aX : E.Γ →* MulAut (Ab (Gal E.K))
  haX : ∀ (h : Gal E.F) (n n' : Gal E.K), (n' : G) = h * n * h⁻¹ → aX (E.p h) (toAb n) = toAb n'
  Φ : GroupRingModuleOfAction aJ →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction aX
  hΦ : ∀ a, (Φ a).val = globalArtinMap₂ E.K (1, a.val)
  κ : GroupRingModuleOfAction E.aK →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction aJ
  hκ : ∀ a, (κ a).val = (principalIdele₄ E.K a.val).2
  pr : ClassFieldsTheory.Pl E.K → GroupRingModuleOfAction aJ →+ GroupRingModuleOfAction aJ
  hpr : ∀ w a, (pr w a).val = (atI w (evI w (1, a.val))).2
  U : Submodule (IntegralGroupRing₂ E.Γ) (GroupRingModuleOfAction aJ)
  hU : ∀ a, a ∈ U ↔ ∀ w, (∀ P (γ : E.Γ), γ • E.y P ≠ w) → evI w (1, a.val) ∈ CompletionUnits w

namespace Obj
variable {l : ℕ} {E : Dat l} (O : Obj E)
def r (g : Gal E.F) : GroupRingModuleOfAction O.aX := if h : (g : G) ∈ Gal E.K then GroupRingModuleOfAction.mk _ (toAb ⟨g, h⟩) else 0
def ρ (P : E.T) (g : Gal E.F) : GroupRingModuleOfAction O.aJ :=
  if h : (g : G) ∈ (E.x P).W then GroupRingModuleOfAction.mk _ (atI (E.y P) (weilReciprocityMap (E.x P) ⟨g, h⟩)⁻¹).2 else 0
abbrev IsClassFieldData : Prop := Form l E.p O.r O.Φ O.κ O.pr O.U E.D E.y O.ρ E.c
end Obj

namespace T
def ObjEx : Prop := ∀ (l : ℕ) (E : Dat l), Nonempty (Obj E)
def FormAll : Prop := ∀ (l : ℕ) (E : Dat l) (O : Obj E), O.IsClassFieldData
end T
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
section
variable {k : Fld} [NumberField k]

lemma ker_mem {Z : Subgroup (IdeleGroup₄ k)} (hZ : IsOpen (Z : Set (IdeleGroup₄ k))) {a : IdeleGroup₄ k} (ha : globalArtinMap₂ k a = 1) :
    ∃ u, ∃ z ∈ Z, a = principalIdele₄ k u * z := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have ho : IsOpen ((Z ⊔ (principalIdele₄ k).range : Subgroup (IdeleGroup₄ k)) : Set (IdeleGroup₄ k)) :=
    Subgroup.isOpen_mono le_sup_left hZ
  have hf : (Z ⊔ (principalIdele₄ k).range).FiniteIndex := (ClassFieldsTheory.openSub _ _ ho).2.2.1 le_sup_right
  obtain ⟨L, hL, e⟩ := hc.ge k _ ho hf le_sup_right
  obtain ⟨u, b, hb, h⟩ := (((hc.gr k).2.2 L hL).1 a 1 (by rw [ha]; rfl)).1 (one_mem _)
  obtain ⟨z, hz, _, ⟨w, rfl⟩, e2⟩ := Subgroup.mem_sup.1 ((e a).2 ⟨u, b, hb, h⟩)
  exact ⟨w, z, hz, by rw [← e2, mul_comm]⟩

def fp : IdeleGroup₄ k →* IdeleGroup₄ k := (MonoidHom.inr _ _).comp (MonoidHom.snd _ _)
lemma fp_apply (a : IdeleGroup₄ k) : fp a = (1, a.2) := rfl
lemma fp_fst (a : IdeleGroup₄ k) : (fp a).1 = 1 := rfl
lemma evI_fp (v) (a : IdeleGroup₄ k) : evI v (fp a) = evI v a := rfl
lemma fp_fp (a : IdeleGroup₄ k) : fp (fp a) = fp a := rfl
lemma fp_of {a : IdeleGroup₄ k} (h : a.1 = 1) : fp a = a := Prod.ext h.symm rfl
def ContainsInfiniteIdeles₂ (Z : Subgroup (IdeleGroup₄ k)) : Prop := ∀ x, ((x, 1) : IdeleGroup₄ k) ∈ Z
lemma fp_mul_inf (a : IdeleGroup₄ k) : a = (a.1, 1) * fp a := Prod.ext (by simp [fp_apply]) (by simp [fp_apply])
lemma fp_mem {Z : Subgroup (IdeleGroup₄ k)} (h : ContainsInfiniteIdeles₂ Z) {a : IdeleGroup₄ k} : fp a ∈ Z ↔ a ∈ Z := by
  constructor
  · intro e
    rw [fp_mul_inf a]
    exact Z.mul_mem (h _) e
  · intro e
    have : fp a = ((a.1, 1) : IdeleGroup₄ k)⁻¹ * a := by
      rw [eq_inv_mul_iff_mul_eq, ← fp_mul_inf]
    rw [this]
    exact Z.mul_mem (Z.inv_mem (h _)) e
lemma containsInfiniteIdeles_unitIdeles (S : Set (HeightOneSpectrum (𝓞 k))) : ContainsInfiniteIdeles₂ (IdelesUnitOutside₂ S) := fun x => mem_idelesUnitOutside₂.2 fun v _ => by
  rw [show evI v ((x, 1) : IdeleGroup₄ k) = 1 from rfl]; simp
lemma containsInfiniteIdeles_comap (v : HeightOneSpectrum (𝓞 k)) (V : Subgroup (FinitePlaceCompletion v)ˣ) : ContainsInfiniteIdeles₂ (V.comap (evI v)) := fun x => by
  rw [Subgroup.mem_comap, show evI v ((x, 1) : IdeleGroup₄ k) = 1 from rfl]; exact one_mem _
lemma open_comap {v : HeightOneSpectrum (𝓞 k)} {V : Subgroup (FinitePlaceCompletion v)ˣ} (h : IsOpen (V : Set (FinitePlaceCompletion v)ˣ)) :
    IsOpen (V.comap (evI v) : Set (IdeleGroup₄ k)) := h.preimage (continuous_ideleComponent₄ v)
lemma valued_evI_prin (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) :
    Valued.v (evI v (principalIdele₄ k u) : FinitePlaceCompletion v) = v.valuation k (u : k) := by
  rw [ideleComponent_principalIdele₂]; exact val_alg v _

lemma chevalley_units_open_subgroup {n : ℕ} (hn : 0 < n) : ∃ Z : Subgroup (IdeleGroup₄ k), IsOpen (Z : Set (IdeleGroup₄ k)) ∧ ContainsInfiniteIdeles₂ Z ∧ Z ≤ IdelesUnitOutside₂ ∅ ∧
    ∀ u, principalIdele₄ k u ∈ Z → ∃ b, principalIdele₄ k b ∈ IdelesUnitOutside₂ ∅ ∧ u = b ^ n := by
  obtain ⟨T, -, hT⟩ := chevalley' ClassFieldsTheory.chebotarev_holds₂ k ∅ ∅ n hn
  refine ⟨IdelesUnitOutside₂ ∅ ⊓ ⨅ t : T, (PrincipalUnits₅ t.1 (-1)).comap (evI t.1), ?_, ?_, inf_le_left, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_idelesUnitOutside _).inter (isOpen_iInter_of_finite fun t => open_comap (isOpen_principalUnits₃ _ _))
  · exact fun x => ⟨containsInfiniteIdeles_unitIdeles _ x, Subgroup.mem_iInf.2 fun t => by
      rw [Subgroup.mem_comap, show evI t.1 ((x, 1) : IdeleGroup₄ k) = 1 from rfl]; exact one_mem _⟩
  · intro u hu
    obtain ⟨b, h1, h2⟩ := hT u (fun v _ => by
        rw [← valued_evI_prin]; exact mem_idelesUnitOutside₂.1 hu.1 v (by simp)) fun t ht => by
      have := (Subgroup.mem_iInf.1 hu.2 ⟨t, ht⟩).2
      refine lt_of_le_of_lt ?_ (show WithZero.exp (-1 : ℤ) < 1 by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
      rw [ideleComponent_principalIdele₂] at this
      rwa [← val_alg t ((u : k) - 1), map_sub, map_one]
    exact ⟨b, mem_idelesUnitOutside₂.2 fun v _ => by rw [valued_evI_prin]; exact h1 v (by simp), h2⟩

def RR (k : Fld) [NumberField k] : Set (IdeleGroup₄ k) := {a | a.1 = 1 ∧ a ∈ IdelesUnitOutside₂ ∅}
lemma isCompact_RR : IsCompact (RR k) := by
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have h : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
  refine (h.image (f := fun c => ((1, c) : IdeleGroup₄ k)) (by fun_prop)).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter (Subgroup.isClosed_of_isOpen _ (isOpen_idelesUnitOutside _))
  · rintro a ⟨h1, h2⟩
    refine ⟨a.2, ⟨fun v => (mem_idelesUnitOutside₂.1 h2 v (by simp)).le, fun v => ?_⟩, Prod.ext h1.symm rfl⟩
    have := mem_idelesUnitOutside₂.1 (inv_mem h2) v (by simp)
    exact this.le
lemma eq_one_of_mem_open_subgroups_le {y : IdeleGroup₄ k} (h1 : y.1 = 1) {Z₀ : Subgroup (IdeleGroup₄ k)} (o : IsOpen (Z₀ : Set (IdeleGroup₄ k))) (i : ContainsInfiniteIdeles₂ Z₀)
    (h : ∀ Z : Subgroup (IdeleGroup₄ k), IsOpen (Z : Set (IdeleGroup₄ k)) → ContainsInfiniteIdeles₂ Z → Z ≤ Z₀ → y ∈ Z) : y = 1 := by
  refine idele_ext₃ h1 fun v => ?_
  by_contra hn
  obtain ⟨m, hm⟩ := exists_principalUnits_subset (v := v) (s := {evI v y}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => hn (by
    rw [map_one]; exact e.symm))
  have := h (Z₀ ⊓ (PrincipalUnits₅ v m).comap (evI v)) (o.inter (open_comap (isOpen_principalUnits₃ v m)))
    (fun x => ⟨i x, containsInfiniteIdeles_comap v _ x⟩) inf_le_left
  exact hm this.2 rfl
lemma eq_one_of_mem_open_finiteIndex {y : IdeleGroup₄ k} (h1 : y.1 = 1) (hU : y ∈ IdelesUnitOutside₂ ∅)
    (h : ∀ Z : Subgroup (IdeleGroup₄ k), IsOpen (Z : Set (IdeleGroup₄ k)) → ContainsInfiniteIdeles₂ Z → Z.FiniteIndex → y ∈ Z) : y = 1 := by
  refine idele_ext₃ h1 fun v => ?_
  by_contra hn
  obtain ⟨m, hm⟩ := exists_principalUnits_subset (v := v) (s := {evI v y}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => hn (by
    rw [map_one]; exact e.symm))
  obtain ⟨U, u1, u2, u3⟩ := exists_isOpen_finiteIndex_inf_units_le (isOpen_principalUnits₃ v m)
  have := h (U.comap (evI v)) (open_comap u1) (containsInfiniteIdeles_comap v _)
    ⟨by rw [Subgroup.index_comap]; exact (inferInstance : (U.subgroupOf _).FiniteIndex).index_ne_zero⟩
  exact hm (u3 _ this (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 hU v (by simp)))) rfl
lemma mem_US_empty_of_pow_eq_one {y : IdeleGroup₄ k} {l : ℕ} (hl : l ≠ 0) (h : y ^ l = 1) : y ∈ IdelesUnitOutside₂ ∅ := mem_idelesUnitOutside₂.2 fun v _ => by
  have : Valued.v (evI v y : FinitePlaceCompletion v) ^ l = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, h]; simp
  exact (pow_eq_one_iff_of_nonneg zero_le' hl).1 this

variable (hk : IsEmpty {w : InfinitePlace k // w.IsReal})
include hk
lemma phi_inf' (x) : globalArtinMap₂ k (x, 1) = 1 := by
  obtain ⟨x, z⟩ := x
  rw [Subsingleton.elim x 1]
  exact (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2.2 z
lemma phi_fp (a : IdeleGroup₄ k) : globalArtinMap₂ k (fp a) = globalArtinMap₂ k a := by
  conv_rhs => rw [fp_mul_inf a, map_mul, phi_inf' hk, one_mul]
lemma artinMap_finitePart_principal (u : kˣ) : globalArtinMap₂ k (fp (principalIdele₄ k u)) = 1 := by
  rw [phi_fp hk]; exact (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 u

theorem exists_fp_eq_prin_mul_pow {n : ℕ} (hn : 0 < n) {b : IdeleGroup₄ k} (hb : globalArtinMap₂ k b = 1) : ∃ u, ∃ e : IdeleGroup₄ k, e ∈ RR k ∧
    globalArtinMap₂ k e = 1 ∧ fp b = fp (principalIdele₄ k u) * e ^ n := by
  obtain ⟨Z₀, o0, i0, -, c0⟩ := chevalley_units_open_subgroup (k := k) hn
  obtain ⟨u, z, hz, rfl⟩ := ker_mem o0 hb
  have hu : globalArtinMap₂ k (fp z) = 1 := by
    rw [map_mul, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1, one_mul] at hb
    rw [phi_fp hk, hb]
  have hz' : fp z ∈ Z₀ := (fp_mem i0).2 hz
  let ι := {Z : Subgroup (IdeleGroup₄ k) // IsOpen (Z : Set (IdeleGroup₄ k)) ∧ ContainsInfiniteIdeles₂ Z ∧ Z ≤ Z₀}
  let A : ι → Set (IdeleGroup₄ k) := fun Z => RR k ∩ ({x | globalArtinMap₂ k x = 1} ∩ {x | x ^ n * (fp z)⁻¹ ∈ Z.1})
  have hcl : ∀ Z : ι, IsClosed ({x | globalArtinMap₂ k x = 1} ∩ {x | x ^ n * (fp z)⁻¹ ∈ Z.1}) := fun Z =>
    (isClosed_eq (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1 continuous_const).inter
      ((Subgroup.isClosed_of_isOpen _ Z.2.1).preimage (by fun_prop))
  have hne : ∀ Z, (A Z).Nonempty := fun Z => by
    obtain ⟨a, z', hz1, e⟩ := ker_mem Z.2.1 hu
    have e2 : fp (principalIdele₄ k a) = fp z * (fp z')⁻¹ := by
      rw [show fp z = fp (principalIdele₄ k a) * fp z' by rw [← fp_fp z, e, map_mul], mul_inv_cancel_right]
    have m : principalIdele₄ k a ∈ Z₀ := (fp_mem i0).1 (by
      rw [e2]; exact Z₀.mul_mem hz' (Z₀.inv_mem ((fp_mem i0).2 (Z.2.2.2 hz1))))
    obtain ⟨c, hc, rfl⟩ := c0 a m
    refine ⟨fp (principalIdele₄ k c), ⟨rfl, (fp_mem (containsInfiniteIdeles_unitIdeles _)).2 hc⟩, artinMap_finitePart_principal hk c, ?_⟩
    change fp (principalIdele₄ k c) ^ n * (fp z)⁻¹ ∈ Z.1
    rw [← map_pow, ← map_pow, e2, mul_comm, inv_mul_cancel_left]
    exact Z.1.inv_mem ((fp_mem Z.2.2.1).2 hz1)
  have hd : Directed (· ⊇ ·) A := fun Z Z' =>
    ⟨⟨Z.1 ⊓ Z'.1, Z.2.1.inter Z'.2.1, fun x => ⟨Z.2.2.1 x, Z'.2.2.1 x⟩, inf_le_left.trans Z.2.2.2⟩,
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩, fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩⟩
  have : Nonempty ι := ⟨⟨Z₀, o0, i0, le_rfl⟩⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hd hne
    (fun Z => isCompact_RR.inter_right (hcl Z)) (fun Z => isCompact_RR.isClosed.inter (hcl Z))
  have he' := Set.mem_iInter.1 he
  obtain ⟨r, p, -⟩ := he' ⟨Z₀, o0, i0, le_rfl⟩
  refine ⟨u, e, r, p, ?_⟩
  have : e ^ n * (fp z)⁻¹ = 1 := eq_one_of_mem_open_subgroups_le (by simp [r.1, fp_apply]) o0 i0 fun Z a b c => (he' ⟨Z, a, b, c⟩).2.2
  rw [map_mul, ← mul_inv_eq_one.1 this]

theorem exists_fp_eq_prin_of_pow_eq {l : ℕ} (hl : 0 < l) {b : IdeleGroup₄ k} (hb : globalArtinMap₂ k b = 1) {a : kˣ} (ea : fp b ^ l = fp (principalIdele₄ k a)) :
    ∃ u, fp b = fp (principalIdele₄ k u) := by
  obtain ⟨Z₀, o0, i0, -, c0⟩ := chevalley_units_open_subgroup (k := k) hl
  obtain ⟨u, z, hz, rfl⟩ := ker_mem o0 hb
  have hz' : fp z ∈ Z₀ := (fp_mem i0).2 hz
  have hu : globalArtinMap₂ k (fp z) = 1 := by
    rw [map_mul, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1, one_mul] at hb
    rw [phi_fp hk, hb]
  have e1 : fp (principalIdele₄ k (a * (u⁻¹) ^ l)) = fp z ^ l := by
    rw [map_mul, map_mul, map_pow, map_pow, ← ea, map_mul, mul_pow, map_inv, map_inv, inv_pow,
      mul_comm (fp (principalIdele₄ k u) ^ l), mul_inv_cancel_right]
  obtain ⟨e, -, he⟩ := c0 _ ((fp_mem i0).1 (by rw [e1]; exact Z₀.pow_mem hz' l))
  let z₁ : IdeleGroup₄ k := fp z * (fp (principalIdele₄ k e))⁻¹
  have f1 : fp z₁ = z₁ := fp_of (by simp [z₁, fp_apply])
  have p1 : globalArtinMap₂ k z₁ = 1 := by simp [z₁, hu, artinMap_finitePart_principal hk]
  have q1 : z₁ ^ l = 1 := by
    rw [mul_pow, inv_pow, ← e1, he, map_pow, map_pow, mul_inv_cancel]
  have : NeZero l := ⟨hl.ne'⟩
  have claim : ∀ B : Subgroup (IdeleGroup₄ k), IsOpen (B : Set (IdeleGroup₄ k)) → ContainsInfiniteIdeles₂ B → B.FiniteIndex →
      ∃ ζ : rootsOfUnity l k, z₁ * (fp (principalIdele₄ k (ζ : kˣ)))⁻¹ ∈ B := fun B ob ib fb => by
    obtain ⟨Z₁, o1, i1, -, c1⟩ := chevalley_units_open_subgroup (k := k) (n := B.index * l)
      (Nat.mul_pos (Nat.pos_of_ne_zero fb.index_ne_zero) hl)
    obtain ⟨c, z', hz1, e⟩ := ker_mem (Z := B ⊓ Z₁) (by rw [Subgroup.coe_inf]; exact ob.inter o1) p1
    have e2 : z₁ = fp (principalIdele₄ k c) * fp z' := by rw [← f1, e, map_mul]
    have e3 : fp (principalIdele₄ k (c ^ l)) = (fp z' ^ l)⁻¹ := by
      rw [map_pow, map_pow, eq_inv_iff_mul_eq_one, ← mul_pow, ← e2, q1]
    obtain ⟨f, -, hf⟩ := c1 _ ((fp_mem i1).1 (by
      rw [e3]; exact Z₁.inv_mem (Z₁.pow_mem ((fp_mem i1).2 hz1.2) l)))
    have hz : (c * (f ^ B.index)⁻¹) ^ l = 1 := by
      rw [mul_pow, hf, inv_pow, ← pow_mul, mul_inv_cancel]
    refine ⟨⟨_, (mem_rootsOfUnity _ _).2 hz⟩, ?_⟩
    have : z₁ * (fp (principalIdele₄ k (c * (f ^ B.index)⁻¹)))⁻¹ = fp z' * (fp (principalIdele₄ k f)) ^ B.index := by
      rw [e2, map_mul, map_mul, map_inv, map_inv, map_pow, map_pow]
      have : ∀ A W F : IdeleGroup₄ k, A * W * (A * F⁻¹)⁻¹ = W * F := fun A W F => by
        rw [mul_inv, inv_inv, mul_comm A W, mul_assoc, mul_inv_cancel_left]
      exact this _ _ _
    change _ * (fp (principalIdele₄ k (c * (f ^ B.index)⁻¹)))⁻¹ ∈ B
    rw [this]
    exact B.mul_mem ((fp_mem ib).2 hz1.1) (Subgroup.pow_index_mem _ _)
  have : ∃ ζ : rootsOfUnity l k, ∀ B : Subgroup (IdeleGroup₄ k), IsOpen (B : Set (IdeleGroup₄ k)) → ContainsInfiniteIdeles₂ B → B.FiniteIndex →
      z₁ * (fp (principalIdele₄ k (ζ : kˣ)))⁻¹ ∈ B := by
    by_contra hno
    push Not at hno
    choose B ob ib fb hB using hno
    have : ∀ ζ, (B ζ).FiniteIndex := fb
    obtain ⟨ζ, h⟩ := claim (⨅ ζ, B ζ) (by
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite ob)
      (fun x => Subgroup.mem_iInf.2 fun ζ => ib ζ x) ⟨Subgroup.index_iInf_ne_zero fun ζ => (fb ζ).index_ne_zero⟩
    exact hB ζ (Subgroup.mem_iInf.1 h ζ)
  obtain ⟨ζ, hζ⟩ := this
  have hz1 : (ζ : kˣ) ^ l = 1 := (mem_rootsOfUnity _ _).1 ζ.2
  have y1 : z₁ * (fp (principalIdele₄ k (ζ : kˣ)))⁻¹ = 1 := eq_one_of_mem_open_finiteIndex (by simp [z₁, fp_apply]) (mem_US_empty_of_pow_eq_one hl.ne' (by
    rw [mul_pow, q1, inv_pow, ← map_pow, ← map_pow, hz1]; simp)) hζ
  refine ⟨u * ζ * e, ?_⟩
  have y2 : fp z = fp (principalIdele₄ k ζ) * fp (principalIdele₄ k e) := by
    rw [← mul_inv_eq_one.1 y1]; simp [z₁]
  simp only [map_mul, y2, mul_assoc]
end
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
section
variable {k : Fld} [NumberField k]
theorem cpt_cov' : ∃ C : Set (IdeleGroup₄ k), IsCompact C ∧
    ∀ a, ∃ c ∈ C, ∃ u x, a = c * (principalIdele₄ k u * (x, 1)) := by
  obtain ⟨X, hX⟩ := ClassFieldsTheory.B.idele_fin' (E := k)
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have h : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
  refine ⟨_, (h.prod X.finite_toSet.isCompact).image (f := fun p => ((1, p.1 * p.2) : IdeleGroup₄ k)) (by fun_prop),
    fun a => ?_⟩
  obtain ⟨z, hz, u, e⟩ := hX a.2
  refine ⟨_, ⟨(_, z), ⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, rfl⟩, u, (principalIdele₄ k u).1⁻¹ * a.1, Prod.ext (by simp) ?_⟩
  · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
  · change a.2 = _ * z * (FiniteAdeleRing.unitEmbedding (𝓞 k) k u * 1)
    simp [mul_comm, mul_left_comm]
theorem phi_surj' (hk : IsEmpty {w : InfinitePlace k // w.IsReal}) (g : Gal k) : ∃ a, globalArtinMap₂ k a = toAb g := by
  obtain ⟨C, c1, c2⟩ := cpt_cov' (k := k)
  obtain ⟨a, -, e⟩ := dense_phi ClassFieldsTheory.classFieldTheory_of_reciprocity (c1.image (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1).isClosed (fun a => by
    obtain ⟨c, hc', u, x, rfl⟩ := c2 a
    exact ⟨c, hc', by rw [map_mul, map_mul, phi_inf' hk, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1, mul_one, mul_one]⟩) g
  exact ⟨a, e⟩
end
variable {l : ℕ} (E : Dat l) (O : Obj E)
theorem noReal : IsEmpty {w : InfinitePlace E.K // w.IsReal} := ⟨fun w => by
  have hl := E.prime.two_le
  obtain ⟨ζ, hζ⟩ := ClassFieldsTheory.K.ex_prim (by positivity) E.mu
  let φ := InfinitePlace.embedding_of_isReal w.2
  have h1 : (φ ζ) ^ (l ^ 2) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : (φ ζ) ^ 2 = 1 := by
    have : |φ ζ| = 1 := by
      have := congrArg abs h1
      rwa [abs_pow, abs_one, pow_eq_one_iff_of_nonneg (abs_nonneg _) (by positivity)] at this
    rw [← sq_abs, this, one_pow]
  have h3 : ζ ^ 2 = 1 := φ.injective (by rw [map_pow, h2, map_one])
  have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one _ h3)
  nlinarith⟩

abbrev jm (a : IdeleGroup₄ E.K) : GroupRingModuleOfAction O.aJ := GroupRingModuleOfAction.mk _ a.2
variable {E}
lemma val_Φ (a : IdeleGroup₄ E.K) : (O.Φ (jm E O a)).val = globalArtinMap₂ E.K a := by
  rw [O.hΦ]; exact phi_fp (noReal E) a
theorem f_Φ_surj : Function.Surjective O.Φ := fun x => by
  obtain ⟨g, hg⟩ := toAb_surj x.val
  obtain ⟨a, ha⟩ := phi_surj' (noReal E) g
  exact ⟨jm E O a, GroupRingModuleOfAction.ext (by rw [val_Φ, ha, hg])⟩
lemma mem_U {e : IdeleGroup₄ E.K} (h : e ∈ IdelesUnitOutside₂ ∅) : jm E O e ∈ O.U :=
  (O.hU _).2 fun w _ => mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 h w (by simp))
lemma ideleModuleMap_mul₂ (a b : IdeleGroup₄ E.K) : jm E O (a * b) = jm E O a + jm E O b := rfl
lemma Phi_jm_prin (u : E.Kˣ) : O.Φ (jm E O (principalIdele₄ E.K u)) = 0 :=
  GroupRingModuleOfAction.ext (by rw [val_Φ]; exact (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 u)
theorem f_fin : Finite (GroupRingModuleOfAction O.aX ⧸ O.U.map O.Φ) := by
  let Z : Subgroup (IdeleGroup₄ E.K) := IdelesUnitOutside₂ ∅ ⊔ (principalIdele₄ E.K).range
  have ho : IsOpen (Z : Set (IdeleGroup₄ E.K)) := Subgroup.isOpen_mono le_sup_left (isOpen_idelesUnitOutside _)
  have : Z.FiniteIndex := (ClassFieldsTheory.openSub _ Z ho).2.2.1 le_sup_right
  let f : IdeleGroup₄ E.K → GroupRingModuleOfAction O.aX ⧸ O.U.map O.Φ := fun a => Submodule.Quotient.mk (O.Φ (jm E O a))
  have hZ : ∀ a ∈ Z, f a = 0 := fun a ha => by
    obtain ⟨z, hz, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [ideleModuleMap_mul₂, map_add, Phi_jm_prin, add_zero]
    exact ⟨_, mem_U O hz, rfl⟩
  have hf : ∀ a b, f (a * b) = f a + f b := fun a b => by
    simp only [f, ideleModuleMap_mul₂, map_add]; rfl
  refine Finite.of_surjective (fun q : IdeleGroup₄ E.K ⧸ Z => f q.out) fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b, rfl⟩ := f_Φ_surj O x
  let a : IdeleGroup₄ E.K := (1, b.val)
  refine ⟨(a : IdeleGroup₄ E.K ⧸ Z), ?_⟩
  have h : (a : IdeleGroup₄ E.K ⧸ Z).out⁻¹ * a ∈ Z := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have e : f a = f (a : IdeleGroup₄ E.K ⧸ Z).out := by
    conv_lhs => rw [← mul_inv_cancel_left (a : IdeleGroup₄ E.K ⧸ Z).out a, hf, hZ _ h, add_zero]
  exact e.symm
lemma dv (b : GroupRingModuleOfAction O.aJ) (h : O.Φ b = 0) : ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' := by
  have h1 : globalArtinMap₂ E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  obtain ⟨u, e, ⟨e1, e2⟩, e3, e4⟩ := exists_fp_eq_prin_mul_pow (noReal E) E.prime.pos h1
  refine ⟨GroupRingModuleOfAction.mk _ u, jm E O e, mem_U O e2, GroupRingModuleOfAction.ext (by rw [val_Φ, e3]; rfl), GroupRingModuleOfAction.ext ?_⟩
  rw [GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_nsmul, O.hκ]
  exact congrArg Prod.snd e4
theorem exists_eq_kappa_add_smul : ∀ b ∈ O.U, O.Φ b = 0 → ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' :=
  fun b _ h => dv O b h
theorem f_div : ∀ b, O.Φ b = 0 → ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + l • b' := fun b h => by
  obtain ⟨a, b', -, h1, h2⟩ := dv O b h
  exact ⟨a, b', h1, h2⟩
theorem mem_range_kappa_of_smul_eq : ∀ b a, O.Φ b = 0 → l • b = O.κ a → b ∈ LinearMap.range O.κ := fun b a h e => by
  have h1 : globalArtinMap₂ E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  have e2 : (l • b).val = (O.κ a).val := congrArg GroupRingModuleOfAction.val e
  rw [GroupRingModuleOfAction.val_nsmul, O.hκ] at e2
  obtain ⟨u, hu⟩ := exists_fp_eq_prin_of_pow_eq (noReal E) (l := l) E.prime.pos h1 (a := a.val) (Prod.ext (by simp [fp_apply]) (by
    simpa [fp_apply] using e2))
  exact ⟨GroupRingModuleOfAction.mk _ u, GroupRingModuleOfAction.ext (by rw [O.hκ]; exact (congrArg Prod.snd hu).symm)⟩
example (h : O.IsClassFieldData) : Function.Surjective O.Φ := h.Φ_surj
example (h : O.IsClassFieldData) : Finite (GroupRingModuleOfAction O.aX ⧸ O.U.map O.Φ) := h.fin
example (h : O.IsClassFieldData) : ∀ b ∈ O.U, O.Φ b = 0 → ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' := h.divE
example (h : O.IsClassFieldData) : ∀ b, O.Φ b = 0 → ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + l • b' := h.div
example (h : O.IsClassFieldData) : ∀ b a, O.Φ b = 0 → l • b = O.κ a → b ∈ LinearMap.range O.κ := h.tf
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
namespace PolarisedDeformation.GreenbergWilesCohomology
variable {l : ℕ} (E : Dat l) (O : Obj E)
theorem f_Φ_surj : Function.Surjective O.Φ := ArithmeticModuleLemmas.f_Φ_surj O
theorem f_fin : Finite (GroupRingModuleOfAction O.aX ⧸ O.U.map O.Φ) := ArithmeticModuleLemmas.f_fin O
theorem exists_eq_kappa_add_smul_of_mem : ∀ b ∈ O.U, O.Φ b = 0 → ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' := ArithmeticModuleLemmas.exists_eq_kappa_add_smul O
theorem f_div : ∀ b, O.Φ b = 0 → ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + l • b' := ArithmeticModuleLemmas.f_div O
theorem mem_range_kappa_of_nsmul_eq : ∀ b a, O.Φ b = 0 → l • b = O.κ a → b ∈ LinearMap.range O.κ := ArithmeticModuleLemmas.mem_range_kappa_of_smul_eq O
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
section
variable {k : Fld} [NumberField k]
lemma prin_real_component (u : kˣ) (w : {w : InfinitePlace k // w.IsReal}) :
    (((principalIdele₄ k u).1.1 w : ℝˣ) : ℝ) = InfinitePlace.embedding_of_isReal w.2 (u : k) := rfl
theorem exists_unit_neg_at_one_real_place (w₀ : {w : InfinitePlace k // w.IsReal}) : ∃ u : kˣ,
    InfinitePlace.embedding_of_isReal w₀.2 (u : k) < 0 ∧
      ∀ w ≠ w₀, 0 < InfinitePlace.embedding_of_isReal w.2 (u : k) := by
  let Z : Subgroup (IdeleGroup₄ k) :=
    { carrier := {a | ∃ u : kˣ, ∀ w, 0 < ((a.1.1 w : ℝˣ) : ℝ) * (((principalIdele₄ k u).1.1 w : ℝˣ) : ℝ)}
      one_mem' := ⟨1, fun w => by simp⟩
      mul_mem' := fun {a b} ⟨u, hu⟩ ⟨u', hu'⟩ => ⟨u * u', fun w => by
        have := mul_pos (hu w) (hu' w)
        simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, map_mul] at this ⊢
        nlinarith⟩
      inv_mem' := fun {a} ⟨u, hu⟩ => ⟨u⁻¹, fun w => by
        have := hu w
        simp only [Prod.fst_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv] at this ⊢
        rw [← mul_inv]; exact inv_pos.2 this⟩ }
  have ho : IsOpen (Z : Set (IdeleGroup₄ k)) := by
    have : (Z : Set (IdeleGroup₄ k)) = ⋃ u : kˣ, ⋂ w, {a : IdeleGroup₄ k | 0 < ((a.1.1 w : ℝˣ) : ℝ) * (((principalIdele₄ k u).1.1 w : ℝˣ) : ℝ)} := by
      ext a; simp [Z]
    rw [this]
    exact isOpen_iUnion fun u => isOpen_iInter_of_finite fun w => isOpen_lt continuous_const
      ((Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))).mul
        continuous_const)
  have hZ := ClassFieldsTheory.wa k Z ∅ ho (by rintro _ ⟨u, rfl⟩; exact ⟨u, fun w => mul_self_pos.2 (Units.ne_zero _)⟩)
    fun v _ b => ⟨1, fun w => by simp [(isLocalIdeleAtFinitePlace_localIdele v b).1]⟩
  let t : IdeleGroup₄ k := ((fun w => if w = w₀ then -1 else 1, 1), 1)
  obtain ⟨u, hu⟩ := (hZ ▸ Subgroup.mem_top t : t ∈ Z)
  refine ⟨u, ?_, fun w hw => ?_⟩
  · have := hu w₀; simp [t, prin_real_component] at this; linarith
  · have := hu w; simpa [t, hw, prin_real_component] using this
end
lemma sq_real {z : ℂ} (hz : z ≠ 0) {r : ℝ} (h : z ^ 2 = r) : (starRingEnd ℂ z = z ↔ 0 < r) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  rw [Complex.conj_eq_iff_im]
  constructor
  · intro e
    rw [e] at h1
    have : z.re ≠ 0 := fun e' => hz (Complex.ext e' e)
    have := mul_self_pos.2 this
    linarith
  · intro hr
    by_contra e
    have : z.re = 0 := by
      rcases mul_eq_zero.1 (show z.re * z.im * 2 = 0 by linarith) with h | h
      · exact (mul_eq_zero.1 h).resolve_right e
      · norm_num at h
    rw [this] at h1
    nlinarith [mul_self_nonneg z.im]
lemma eq_one_or_eq_of_mem_zpowers₂ {A : Type} [Group A] {γ x : A} (h : γ * γ = 1) (hx : x ∈ Subgroup.zpowers γ) : x = 1 ∨ x = γ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left; rw [zpow_mul, zpow_two, h, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, h, one_zpow, one_mul, zpow_one]
lemma pm {β : Qb} {g : G} (h : g (β ^ 2) = β ^ 2) : g β = β ∨ g β = -β := by
  rw [map_pow] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l} (O : Obj E)
lemma gal_top_le_gal_base : Gal E.K ≤ Gal E.F := Gal_anti E.gal.1
def sqrtSignCharacter₂ (E' : Fld) (β : Qb) (hβ : β ≠ 0) (h : ∀ g ∈ Gal E', g (β ^ 2) = β ^ 2) : Gal E' →* ℤˣ where
  toFun g := if (g : G) β = β then 1 else -1
  map_one' := by simp
  map_mul' g g' := by
    have ne : -β ≠ β := fun e => hβ (by linear_combination -e / 2)
    have h1 := pm (h g g.2)
    have h2 := pm (h g' g'.2)
    simp only [Subgroup.coe_mul, AlgEquiv.mul_apply]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, map_neg, ne]
lemma sqrtSignCharacter_eq_one_iff₂ {E' : Fld} {β : Qb} {hβ h} (g : Gal E') : sqrtSignCharacter₂ E' β hβ h g = 1 ↔ (g : G) β = β := by
  simp only [sqrtSignCharacter₂, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with e <;> simp [e]
lemma fix_iff {a b : G} {z : Qb} : a⁻¹ z = b⁻¹ z ↔ (b * a⁻¹) z = z := by
  constructor
  · intro e; rw [AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  · intro e
    have := congrArg (⇑(b⁻¹ : G)) e
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, inv_mul_cancel, one_mul] at this
variable (E) in
def emb (φ : InfinitePlace E.F → Qb →+* ℂ) (E' : Fld) (j : InfinitePlace E.F) (h : Gal E.F) : E' →+* ℂ :=
  ((φ j).comp ((h : G)⁻¹ : G).toAlgHom.toRingHom).comp (algebraMap E' Qb)
lemma emb_apply (φ : InfinitePlace E.F → Qb →+* ℂ) (E' : Fld) (j h) (z : E') :
    emb E φ E' j h z = φ j (((h : G)⁻¹ : G) (z : Qb)) := rfl
theorem f_ind : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (E.p (h₀ * E.c j₀ * h₀⁻¹))).comap E.p →* ℤˣ,
    (∀ n, E.p n.1 = 1 → O.r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * E.c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀)))) := by
  intro j₀ h₀
  set γ := E.p (h₀ * E.c j₀ * h₀⁻¹) with hγ
  set S := (Subgroup.zpowers γ).comap E.p with hS
  have hc2 : ∀ j, E.c j * E.c j = 1 := fun j => Subtype.ext (F.conj_sq (E.hc j))
  have γ2 : γ * γ = 1 := by
    rw [hγ, ← map_mul, show h₀ * E.c j₀ * h₀⁻¹ * (h₀ * E.c j₀ * h₀⁻¹) = h₀ * (E.c j₀ * E.c j₀) * h₀⁻¹ by group,
      hc2, mul_one, mul_inv_cancel, map_one]
  let S' : Subgroup G := S.map (Gal E.F).subtype
  have hKS : Gal E.K ≤ S' := fun g hg => ⟨⟨g, gal_top_le_gal_base hg⟩, by
    show E.p _ ∈ Subgroup.zpowers γ
    rw [E.p_one.2 hg]; exact one_mem _, rfl⟩
  obtain ⟨E', fd', hE'⟩ := fld_of_sub S' E.fd hKS
  have : NumberField E' := CharactersWithLocalConditions.nf E'
  have memS : ∀ g : Gal E.F, (g : G) ∈ Gal E' ↔ g ∈ S := fun g => by
    rw [hE']
    exact ⟨fun ⟨g', h1, h2⟩ => (Subtype.ext h2 : g' = g) ▸ h1, fun h => ⟨g, h, rfl⟩⟩
  have hF : E.F ≤ E' := fun z hz => mem_of_fixed fun g hg => by
    rw [hE'] at hg
    obtain ⟨g', -, rfl⟩ := hg
    exact mem_Gal.1 g'.2 z hz
  choose φ hφ1 hφ2 using E.hc
  have real : ∀ j (h : Gal E.F), h * E.c j * h⁻¹ ∈ S → ComplexEmbedding.IsReal (emb E φ E' j h) := by
    intro j h hx
    rw [ComplexEmbedding.isReal_iff]
    ext z
    rw [ComplexEmbedding.conjugate_coe_eq, emb_apply, ← hφ2]
    have fix : ((h * E.c j * h⁻¹ : Gal E.F) : G) z = z := mem_Gal.1 ((memS _).2 hx) z z.2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply] at fix
    have := congrArg (⇑((h : G)⁻¹)) fix
    rw [← AlgEquiv.mul_apply ((h : G)⁻¹) (h : G), inv_mul_cancel, AlgEquiv.one_apply] at this
    rw [this]
  let W : ∀ j h, h * E.c j * h⁻¹ ∈ S → {w : InfinitePlace E' // w.IsReal} := fun j h hx =>
    ⟨InfinitePlace.mk (emb E φ E' j h), InfinitePlace.isReal_mk_iff.2 (real j h hx)⟩
  have hx₀ : h₀ * E.c j₀ * h₀⁻¹ ∈ S := Subgroup.mem_zpowers _
  obtain ⟨u, hu0, hu1⟩ := exists_unit_neg_at_one_real_place (W j₀ h₀ hx₀)
  have hWv : ∀ j h hx, ((InfinitePlace.embedding_of_isReal (W j h hx).2 (u : E') : ℝ) : ℂ) =
      φ j (((h : G)⁻¹ : G) ((u : E') : Qb)) := fun j h hx => by
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal (real j h hx)]; rfl
  have hWe : ∀ j h hx, W j h hx = W j₀ h₀ hx₀ ↔ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀))) := by
    intro j h hx
    rw [Subtype.ext_iff]
    change InfinitePlace.mk _ = InfinitePlace.mk _ ↔ _
    rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (real j h hx), or_self]
    constructor
    · intro e
      have ej : j = j₀ := by
        rw [← hφ1 j, ← hφ1 j₀]
        congr 1
        ext z
        have := RingHom.congr_fun e ⟨z, hF z.2⟩
        rw [emb_apply, emb_apply] at this
        simpa [mem_Gal.1 (inv_mem h.2) z z.2, mem_Gal.1 (inv_mem h₀.2) z z.2] using this
      subst ej
      refine ⟨rfl, ?_⟩
      have hm : h₀ * h⁻¹ ∈ S := (memS _).1 (mem_Gal.2 fun z hz => by
        have := RingHom.congr_fun e ⟨z, hz⟩
        rw [emb_apply, emb_apply] at this
        have := fix_iff.1 ((φ j).injective this)
        simpa using this)
      rcases eq_one_or_eq_of_mem_zpowers₂ γ2 hm with h1 | h1
      · left
        rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1.symm
      · right
        rw [hγ, map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc] at h1
        have h2 := mul_left_cancel h1
        have h3 : (E.p (E.c j))⁻¹ = E.p (E.c j) :=
          inv_eq_of_mul_eq_one_right (by rw [← map_mul, hc2, map_one])
        rw [map_mul, ← inv_inv (E.p h), h2, mul_inv_rev, inv_inv, h3]
    · rintro ⟨rfl, hor⟩
      have hm : h₀ * h⁻¹ ∈ S := by
        show E.p (h₀ * h⁻¹) ∈ Subgroup.zpowers γ
        rcases hor with e | e
        · rw [map_mul, map_inv, e, mul_inv_cancel]; exact one_mem _
        · have : E.p (h₀ * h⁻¹) = γ⁻¹ := by
            rw [hγ, map_mul, map_inv, e]; simp [map_mul, map_inv, mul_inv_rev, mul_assoc]
          rw [this]; exact inv_mem (Subgroup.mem_zpowers γ)
      ext z
      rw [emb_apply, emb_apply]
      congr 1
      exact fix_iff.2 (by simpa using mem_Gal.1 ((memS _).2 hm) z z.2)
  let a : Qb := ((u : E') : Qb)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have ha0 : a ≠ 0 := by simp [a]
  have hβ0 : β ≠ 0 := fun e => ha0 (by rw [← hβ, e]; simp)
  have hfix : ∀ g ∈ Gal E', g (β ^ 2) = β ^ 2 := fun g hg => by rw [hβ]; exact mem_Gal.1 hg a (u : E').2
  let χ0 := sqrtSignCharacter₂ E' β hβ0 hfix
  let ι : S →* Gal E' :=
    { toFun := fun x => ⟨x.1.1, (memS x.1).2 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨χ0.comp ι, fun n hn hr => ?_, fun x j h hx => ?_⟩
  · have hK : (n.1 : G) ∈ Gal E.K := E.p_one.1 hn
    have hab : toAb (⟨(n.1 : G), hK⟩ : Gal E.K) = 1 := by
      have := congrArg GroupRingModuleOfAction.val hr
      simpa [Obj.r, hK, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_zero] using this
    have hle : Gal E.K ≤ Gal E' := hE' ▸ hKS
    let χK : Gal E.K →* ℤˣ := χ0.comp (Subgroup.inclusion hle)
    let N : Fld := IntermediateField.adjoin ℚ {β}
    have : FiniteDimensional ℚ N :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
    have ho : IsOpen (χK.ker : Set (Gal E.K)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal E.K))
      (fun g hg => (sqrtSignCharacter_eq_one_iff₂ (E' := E') (hβ := hβ0) (h := hfix) (Subgroup.inclusion hle g)).2
        (mem_Gal.1 hg β (IntermediateField.mem_adjoin_simple_self ℚ β)))
      ((isOpen_Gal N).preimage continuous_subtype_val)
    have hc : (commutator (Gal E.K)).topologicalClosure ≤ χK.ker :=
      Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χK)
        (Subgroup.isClosed_of_isOpen _ ho)
    have h2 := hc ((toAb_eq (a := (⟨(n.1 : G), hK⟩ : Gal E.K)) (b := 1)).1
      (hab.trans (toAb_one (H := Gal E.K)).symm))
    rw [MonoidHom.mem_ker, mul_one, map_inv, inv_eq_one] at h2
    exact h2
  · have hxS : h * E.c j * h⁻¹ ∈ S := hx ▸ x.2
    change χ0 (ι x) = 1 ↔ _
    rw [sqrtSignCharacter_eq_one_iff₂, ← hWe j h hxS]
    change ((x.1 : Gal E.F) : G) β = β ↔ _
    rw [hx]
    have e1 : ∀ y : Qb, (h : G) y = β ↔ y = ((h : G)⁻¹ : G) β := fun y =>
      ⟨fun e => by rw [← e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply],
        fun e => by rw [e, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
    rw [e1, ← (φ j).injective.eq_iff, hφ2]
    set z := φ j (((h : G)⁻¹ : G) β)
    have hz : z ≠ 0 := by simpa [z] using hβ0
    have hz2 : z ^ 2 = ((InfinitePlace.embedding_of_isReal (W j h hxS).2 (u : E') : ℝ) : ℂ) := by
      rw [hWv j h hxS]; simp only [z]; rw [← map_pow, ← map_pow, hβ]
    rw [sq_real hz hz2]
    have cw : ∀ w w' : {w : InfinitePlace E' // w.IsReal}, w = w' →
        InfinitePlace.embedding_of_isReal w.2 (u : E') = InfinitePlace.embedding_of_isReal w'.2 (u : E') := by
      rintro _ _ rfl; rfl
    constructor
    · intro hr e
      have := cw _ _ e
      linarith
    · intro e
      exact hu1 _ e
example (h : O.IsClassFieldData) : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (E.p (h₀ * E.c j₀ * h₀⁻¹))).comap E.p →* ℤˣ,
    (∀ n, E.p n.1 = 1 → O.r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * E.c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀)))) := h.ind
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
namespace PolarisedDeformation.GreenbergWilesCohomology
theorem f_ind {l} (E : Dat l) (O : Obj E) : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (E.p (h₀ * E.c j₀ * h₀⁻¹))).comap E.p →* ℤˣ,
    (∀ n, E.p n.1 = 1 → O.r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * E.c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀)))) := ArithmeticModuleLemmas.f_ind O
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
section
variable {A C : Type} [Group A] [CommGroup C] {H : Subgroup A} [H.FiniteIndex]
lemma sec_mem (f : A ⧸ H → A) (hf : ∀ q, (f q : A ⧸ H) = q) (g : A) (q : A ⧸ H) :
    (f q)⁻¹ * (g * f (g⁻¹ • q)) ∈ H := by
  apply QuotientGroup.eq.1
  rw [show ((g * f (g⁻¹ • q) : A) : A ⧸ H) = g • ((f (g⁻¹ • q) : A) : A ⧸ H) from rfl, hf, hf, smul_inv_smul]
lemma transfer_sec (φ : H →* C) (f : A ⧸ H → A) (hf : ∀ q, (f q : A ⧸ H) = q) (g : A) :
    letI := H.fintypeQuotientOfFiniteIndex
    φ.transfer g = ∏ q, φ ⟨(f q)⁻¹ * (g * f (g⁻¹ • q)), sec_mem f hf g q⟩ := by
  let Tr : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have key : ∀ q, (Tr.2.leftQuotientEquiv q : A) = f q :=
    fun q => Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  rw [MonoidHom.transfer_def φ Tr g]
  refine Finset.prod_congr rfl fun q _ => congrArg φ (Subtype.ext ?_)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, key, smul_eq_mul]
end
lemma transfer_equiv {A B C : Type} [Group A] [Group B] [CommGroup C] (e : A ≃* B) {HA : Subgroup A}
    {HB : Subgroup B} (hH : ∀ a, a ∈ HA ↔ e a ∈ HB) [HA.FiniteIndex] [HB.FiniteIndex] (φ : HA →* C)
    (ψ : HB →* C) (hφ : ∀ a (ha : a ∈ HA), ψ ⟨e a, (hH a).1 ha⟩ = φ ⟨a, ha⟩) (g : A) :
    ψ.transfer (e g) = φ.transfer g := by
  letI := HA.fintypeQuotientOfFiniteIndex
  letI := HB.fintypeQuotientOfFiniteIndex
  let fA : A ⧸ HA → A := fun q => q.out
  have hfA : ∀ q, (fA q : A ⧸ HA) = q := fun q => q.out_eq
  let m : A ⧸ HA → B ⧸ HB := fun q => (e (fA q) : B ⧸ HB)
  have hm : ∀ a : A, m (QuotientGroup.mk a) = QuotientGroup.mk (e a) := fun a => by
    show ((e (fA (QuotientGroup.mk a)) : B) : B ⧸ HB) = _
    apply QuotientGroup.eq.2
    rw [← map_inv, ← map_mul, ← hH]
    exact QuotientGroup.eq.1 (hfA _)
  have mi : Function.Injective m := fun q q' h => by
    rw [← hfA q, ← hfA q', QuotientGroup.eq, hH, map_mul, map_inv]
    exact QuotientGroup.eq.1 h
  have ms : Function.Surjective m := fun qb => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
    exact ⟨QuotientGroup.mk (e.symm b), by rw [hm, e.apply_symm_apply]⟩
  let fB : B ⧸ HB → B := fun qb => e (fA (Function.invFun m qb))
  have hfB : ∀ qb, (fB qb : B ⧸ HB) = qb := fun qb => Function.invFun_eq (ms qb)
  have fBm : ∀ q, fB (m q) = e (fA q) := fun q => by
    simp only [fB, Function.leftInverse_invFun mi q]
  have sm : ∀ q, (e g)⁻¹ • m q = m (g⁻¹ • q) := fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hm, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, hm, smul_eq_mul, smul_eq_mul, map_mul, map_inv]
  rw [transfer_sec ψ fB hfB, transfer_sec φ fA hfA]
  refine (Fintype.prod_bijective m ⟨mi, ms⟩ _ _ fun q => ?_).symm
  have : (fB (m q))⁻¹ * (e g * fB ((e g)⁻¹ • m q)) = e ((fA q)⁻¹ * (g * fA (g⁻¹ • q))) := by
    rw [sm, fBm, fBm]; simp only [map_mul, map_inv]
  rw [← hφ _ (sec_mem fA hfA g q)]
  exact congrArg ψ (Subtype.ext this.symm)
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
theorem ab_sep {L : Fld} {y y' : Ab (Gal L)} (h : ∀ χ : Gal L →* ℂˣ, HasFiniteLevel₄ χ → ∀ F : Ab (Gal L) →* ℂˣ,
    (∀ g, F (toAb g) = χ g) → F y = F y') : y = y' := by
  by_contra hne
  obtain ⟨g, hg⟩ := toAb_surj (y⁻¹ * y')
  have hg1 : toAb g ≠ 1 := fun e => hne (inv_mul_eq_one.1 (hg.trans e))
  obtain ⟨V, N, hN, h1, h2, h3, h4⟩ := sep hg1
  let V' := V.subgroupOf (Gal L)
  have : V'.Normal := ⟨fun b hb a => by
    have := h3 a a.2 b b.2
    change (a : G) * b * (a : G)⁻¹ ∈ V
    simpa [mul_assoc] using V.mul_mem this hb⟩
  have : (Gal N).FiniteIndex := ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal L))
    fun a ha => h2 ⟨a.2, ha⟩
  letI : CommGroup (Gal L ⧸ V') :=
    { (inferInstance : Group (Gal L ⧸ V')) with
      mul_comm := fun x z => by
        induction x using QuotientGroup.induction_on with | _ a =>
        induction z using QuotientGroup.induction_on with | _ b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := h3 b⁻¹ (inv_mem b.2) a⁻¹ (inv_mem a.2)
        change ((a * b : Gal L) : G)⁻¹ * (b * a : Gal L) ∈ V
        simpa [mul_assoc] using this }
  have hne1 : (QuotientGroup.mk g : Gal L ⧸ V') ≠ 1 := fun e => h4 ((QuotientGroup.eq_one_iff (N := V') g).1 e)
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Gal L ⧸ V') ℂ hne1
  let χ : Gal L →* ℂˣ := ψ.comp (QuotientGroup.mk' V')
  have hχ : HasFiniteLevel₄ χ := ⟨N, hN, fun a ha => by
    show ψ (QuotientGroup.mk a) = 1
    rw [(QuotientGroup.eq_one_iff (N := V') a).2 (h2 ⟨a.2, ha⟩)]; exact map_one ψ⟩
  obtain ⟨F, -, hF⟩ := ab_lift χ hχ.cont
  have := h χ hχ F hF
  apply hψ
  have e2 : F (toAb g) = 1 := by rw [← hg, map_mul, map_inv, this, inv_mul_cancel]
  rw [hF] at e2
  exact e2
theorem transfer_involution_eq_one {k L : Fld} {C : Type} [CommGroup C] (hn : ∀ g ∈ Gal k, ∀ n ∈ Gal L, g * n * g⁻¹ ∈ Gal L)
    [((Gal L).subgroupOf (Gal k)).FiniteIndex] (χ' : (Gal L).subgroupOf (Gal k) →* C) (c : Gal k)
    (hc : c * c = 1) (hcL : (c : G) ∉ Gal L) : χ'.transfer c = 1 := by
  let := ((Gal L).subgroupOf (Gal k)).fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  refine Finset.prod_eq_one fun q _ => ?_
  have hp : Function.IsPeriodicPt (fun x => c • x) 2 q.out := by
    change (fun x => c • x)^[2] q.out = q.out
    simp [← mul_smul, hc]
  have hm2 : Function.minimalPeriod (fun x => c • x) q.out ∣ 2 := hp.minimalPeriod_dvd
  have hm0 : 0 < Function.minimalPeriod (fun x => c • x) q.out := hp.minimalPeriod_pos two_pos
  rcases (Nat.dvd_prime Nat.prime_two).1 hm2 with e | e
  · exfalso
    have hf : Function.IsFixedPt (fun x => c • x) q.out := Function.minimalPeriod_eq_one_iff_isFixedPt.1 e
    have h1 : c • (q.out.out : Gal k ⧸ (Gal L).subgroupOf (Gal k)) = q.out.out := by
      rw [QuotientGroup.out_eq']; exact hf
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
    apply hcL
    set y : Gal k := q.out.out
    have h2 := hn (y : G) y.2 _ h1
    have h3 : (y : G) * ((c * y)⁻¹ * y : Gal k) * (y : G)⁻¹ = (c : G)⁻¹ := by simp [mul_assoc]
    rw [h3] at h2
    simpa using inv_mem h2
  · convert map_one χ'
    ext
    simp [e, pow_two, hc]
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
lemma ioR_infinite_eq_one (hL : IsEmpty {w : InfinitePlace L // w.IsReal}) (x) : ioR h ((x, 1) : IdeleGroup₄ k) = 1 :=
  idele_ext₃ (Prod.ext (funext fun w => hL.elim w) rfl) fun u => by
    rw [finiteComponent_ideleInclusion₂, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ _ u) (liesOver_placeBelow₂ _ u).ex.choose_spec, ideleComponent_infinite_eq_one₂, map_one, map_one]
lemma conj_not (hL : IsEmpty {w : InfinitePlace L // w.IsReal}) {v : InfinitePlace k} {c : G}
    (hc : IsConjAt k v c) : c ∉ Gal L := fun hcL => by
  obtain ⟨φ, -, hφ⟩ := hc
  have : ComplexEmbedding.IsReal (φ.comp (algebraMap L Qb)) := by
    rw [ComplexEmbedding.isReal_iff]
    ext z
    rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, ← hφ]
    exact congrArg φ (mem_Gal.1 hcL z z.2)
  exact hL.elim ⟨_, InfinitePlace.isReal_mk_iff.2 this⟩
omit [NumberField k] [NumberField L] in
lemma ex_conj (w : InfinitePlace k) : ∃ c, IsConjAt k w c := by
  obtain ⟨φ, h⟩ := CharactersWithLocalConditions.exists_ext k w.embedding
  obtain ⟨σ, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨σ.symm, φ, by rw [show φ.comp (algebraMap k Qb) = w.embedding from RingHom.ext h, w.mk_embedding],
    fun x => RingHom.congr_fun hc x⟩
omit [NumberField k] [NumberField L] in
lemma conj_mem {w : InfinitePlace k} (hw : w.IsReal) {c} (h : IsConjAt k w c) : c ∈ Gal k := by
  obtain ⟨φ, rfl, h⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ((h x).trans ?_)
  exact RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hw) ⟨x, hx⟩
theorem hecke_transfer (hL : IsEmpty {w : InfinitePlace L // w.IsReal}) (hn : ∀ g ∈ Gal k, ∀ n ∈ Gal L, g * n * g⁻¹ ∈ Gal L)
    [((Gal L).subgroupOf (Gal k)).FiniteIndex] {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ)
    (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ)
    (e' : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g') (a : IdeleGroup₄ k) :
    hecke k (MonoidHom.transfer χ') a = hecke L χ (ioR h a) := by
  have hc' := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨N₀, fd0, h1⟩ := hχ
  have fdL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨N, _, _, n1, n2⟩ := exists_normal_gal_le_gal fd0 fdL
  have t1 := transfer_eq_one_of_trivial_on_normal₂ (M := Gal N) (χ' := χ') fun g hg => (e' g ⟨_, g.2⟩ rfl).trans (h1 _ (n1 hg))
  have hV : HasFiniteLevel₄ (MonoidHom.transfer χ') := ⟨N, inferInstance, t1⟩
  have hχ : HasFiniteLevel₄ χ := ⟨N₀, fd0, h1⟩
  let Z := (hecke k (MonoidHom.transfer χ') / (hecke L χ).comp (ioR h)).ker
  have ho : IsOpen (Z : Set (IdeleGroup₄ k)) := by
    refine Subgroup.isOpen_mono (H₁ := _ ⊓ _) (fun a ha => ?_) ((hV.hk hc').1.inter (isOpen_ker_comp_ideleInclusion₂ h ClassFieldsTheory.openSub
      (hχ.hk hc').1 fun w => Subgroup.isOpen_mono inf_le_left (open_ker (lc_cont hc' (ptV L w) hχ))))
    exact div_eq_one.2 (Eq.trans ha.1 (Eq.symm ha.2))
  have hZ := (ClassFieldsTheory.openSub k Z ho).2.2.2 a (fun v => ?_) (fun v => ?_)
  · exact div_eq_one.1 (MonoidHom.mem_ker.1 hZ)
  · obtain ⟨b, hb⟩ := ex_up h v (evI v a)
    refine div_eq_one.2 ?_
    rw [MonoidHom.comp_apply, ideleInclusion_localIdele h v _ b hb, map_prod]
    exact ClassFieldsTheory.globVer hc' ClassFieldsTheory.wa ClassFieldsTheory.openSub k L h N₀ fd0 χ χ' h1 e' v _ b hb
  · refine div_eq_one.2 ?_
    rw [MonoidHom.comp_apply, show atR v (a.1.1 v) = ((Pi.mulSingle v (a.1.1 v), 1), 1) from rfl,
      ioR_infinite_eq_one h hL, map_one]
    obtain ⟨c0, hc0⟩ := ex_conj v.1
    let c : Gal k := ⟨c0, conj_mem v.2 hc0⟩
    have hc : IsConjAt k v.1 c := hc0
    rcases lt_or_gt_of_ne (Units.ne_zero (a.1.1 v)) with hneg | hpos
    · rw [((hecke_inf hc'.gr k hV.cont).1 v _).2 hneg c hc]
      exact transfer_involution_eq_one hn χ' c (Subtype.ext (F.conj_sq hc)) (conj_not hL hc)
    · exact ((hecke_inf hc'.gr k hV.cont).1 v _).1 hpos
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l} (O : Obj E) (S : Subgroup (Gal E.F))
lemma ex_fld (hS : E.p.ker ≤ S) : ∃ E' : Fld, FiniteDimensional ℚ E' ∧ Gal E' = S.map (Gal E.F).subtype :=
  fld_of_sub _ E.fd fun g hg => ⟨⟨g, gal_top_le_gal_base hg⟩, hS (E.p_one.2 hg), rfl⟩
variable {S} {E' : Fld} (hE' : Gal E' = S.map (Gal E.F).subtype)
include hE'
lemma mem_gal_iff_mem_subgroup (g : Gal E.F) : (g : G) ∈ Gal E' ↔ g ∈ S := by
  rw [hE']
  exact ⟨fun ⟨g', h1, h2⟩ => (Subtype.ext h2 : g' = g) ▸ h1, fun h => ⟨g, h, rfl⟩⟩
lemma gal_intermediate_le_gal_base : Gal E' ≤ Gal E.F := by rw [hE']; exact Subgroup.map_subtype_le _
lemma gal_top_le_gal_of_ker_le (hS : E.p.ker ≤ S) : Gal E.K ≤ Gal E' := fun g hg =>
  (mem_gal_iff_mem_subgroup hE' ⟨g, gal_top_le_gal_base hg⟩).2 (hS (E.p_one.2 hg))
lemma le_K (hS : E.p.ker ≤ S) : E' ≤ E.K := fun z hz =>
  mem_of_fixed fun g hg => mem_Gal.1 (gal_top_le_gal_of_ker_le hE' hS hg) z hz
lemma nrm (g) (hg : g ∈ Gal E') (n) (hn : n ∈ Gal E.K) : g * n * g⁻¹ ∈ Gal E.K :=
  E.gal.2 g (gal_intermediate_le_gal_base hE' hg) n hn
def eS : S ≃* Gal E' where
  toFun x := ⟨x.1.1, (mem_gal_iff_mem_subgroup hE' x.1).2 x.2⟩
  invFun y := ⟨⟨y.1, gal_intermediate_le_gal_base hE' y.2⟩, (mem_gal_iff_mem_subgroup hE' _).1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
lemma subgroupGalEquiv_val (x : S) : ((eS hE' x : Gal E') : G) = x.1.1 := rfl
omit hE' in
lemma fi1 : (E.p.ker.subgroupOf S).FiniteIndex := inferInstance
lemma fi2 (hS : E.p.ker ≤ S) : ((Gal E.K).subgroupOf (Gal E')).FiniteIndex := by
  have : (Gal E.K).FiniteIndex := ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
  infer_instance
omit hE' in
lemma fl_transfer {k L : Fld} (hL : FiniteDimensional ℚ L) [((Gal L).subgroupOf (Gal k)).FiniteIndex] {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ)
    (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ)
    (e' : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g') :
    HasFiniteLevel₄ (MonoidHom.transfer χ') := by
  obtain ⟨N₀, fd0, h1⟩ := hχ
  obtain ⟨N, _, _, n1, n2⟩ := exists_normal_gal_le_gal fd0 hL
  exact ⟨N, inferInstance, transfer_eq_one_of_trivial_on_normal₂ (M := Gal N) (χ' := χ') fun g hg => (e' g ⟨_, g.2⟩ rfl).trans (h1 _ (n1 hg))⟩
theorem key [NumberField E'] (hS : E.p.ker ≤ S) (g : S) (x : GroupRingModuleOfAction O.aX) (hv : IsTransferImage E.p O.r S g x) (a : IdeleGroup₄ E')
    (ha : globalArtinMap₂ E' a = toAb (eS hE' g)) : x.val = globalArtinMap₂ E.K (ioR (le_K hE' hS) a) := by
  have := fi2 hE' hS
  apply ab_sep
  intro χ hχ F hF
  let χJ : Multiplicative (GroupRingModuleOfAction O.aX) →* ℂˣ :=
    { toFun := fun m => F (GroupRingModuleOfAction.val (Multiplicative.toAdd m))
      map_one' := by simp [GroupRingModuleOfAction.val_zero]
      map_mul' := fun m n => by simp [GroupRingModuleOfAction.val_add] }
  let χ' : E.p.ker.subgroupOf S →* ℂˣ := χ.comp
    { toFun := fun n => ⟨n.1.1, E.p_one.1 n.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ'' : (Gal E.K).subgroupOf (Gal E') →* ℂˣ := χ.comp
    { toFun := fun n => ⟨n.1.1, n.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h1 : χJ (Multiplicative.ofAdd x) = MonoidHom.transfer χ' g := by
    refine verLem _ _ E.p _ _ O.r S χJ χ' (fun n => ?_) g x hv
    have hK : ((n.1.1 : Gal E.F) : G) ∈ Gal E.K := E.p_one.1 n.2
    change χ _ = F (GroupRingModuleOfAction.val (O.r n.1.1))
    simp only [Obj.r, dif_pos hK, GroupRingModuleOfAction.val_mk, hF]
    rfl
  have h2 : MonoidHom.transfer χ'' (eS hE' g) = MonoidHom.transfer χ' g :=
    transfer_equiv (eS hE') (fun a => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, E.p_one]; rfl) χ' χ''
      (fun _ _ => rfl) g
  have e'' : ∀ (g : (Gal E.K).subgroupOf (Gal E')) (g' : Gal E.K), ((g : Gal E') : G) = g' → χ'' g = χ g' :=
    fun g g' e => congrArg χ (Subtype.ext e)
  have hV := fl_transfer E.fd hχ χ'' e''
  have h3 := hecke_spec hV.cont a _ ha
  rw [hecke_transfer (le_K hE' hS) (noReal E) (nrm hE') hχ χ'' e'' a] at h3
  obtain ⟨F', -, hF', h4⟩ := hecke_lift hχ.cont
  have hFF : F = F' := MonoidHom.ext fun y => by
    obtain ⟨g, rfl⟩ := toAb_surj y; rw [hF, hF']
  rw [h4, ← hFF, h2, ← h1, inv_inj] at h3
  exact h3.symm
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} (E : Dat l)

section abs
variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

theorem placeOver_comp {c : K →+* L} {d : L →+* M} {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} {u : HeightOneSpectrum (𝓞 M)} (h : PlaceLiesOverAlong₂ c v w) (h' : PlaceLiesOverAlong₂ d w u) :
    PlaceLiesOverAlong₂ (d.comp c) v u := by
  rw [WeilDeligneTheory.F.PlaceLiesOverAlong₂, ← h, ← h', Ideal.comap_comap]
  rfl

theorem ideleMap_comp (c : K →+* L) (d : L →+* M) (a : IdeleGroup₄ K) : io (d.comp c) a = io d (io c a) := by
  refine idele_ext₃ (by rw [ideleInclusion_fst₂, ideleInclusion_fst₂]) fun u => ?_
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c (und d u)).ex
  obtain ⟨f', hf'⟩ := (liesOver_placeBelow₂ d u).ex
  rw [ideleComponent_ideleInclusion₂ (placeOver_comp (liesOver_placeBelow₂ c (und d u)) (liesOver_placeBelow₂ d u)) (hf'.comp hf), ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ d u) hf',
    ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c _) hf]
  rfl

theorem ideleMap_id (a : IdeleGroup₄ K) : io (RingHom.id K) a = (1, a.2) := by
  refine idele_ext₃ (ideleInclusion_fst₂ _) fun u => ?_
  have o : PlaceLiesOverAlong₂ (RingHom.id K) u u := by
    exact Ideal.comap_id _
  rw [ideleComponent_ideleInclusion₂ o (f := RingHom.id _) ⟨continuous_id, fun _ => rfl⟩]
  rfl

theorem ideleMap_snd (c : K →+* L) (a : IdeleGroup₄ K) : io c (1, a.2) = io c a := by
  refine idele_ext₃ (by rw [ideleInclusion_fst₂, ideleInclusion_fst₂]) fun u => ?_
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c u).ex
  rw [ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c u) hf, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c u) hf]
  rfl

theorem un_mem_OU {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) (h : PlaceLiesOverAlong₂ c v w) {a : (FinitePlaceCompletion v)ˣ} (ha : a ∈ CompletionUnits v) :
    un f a ∈ CompletionUnits w := by
  obtain ⟨e, -, he⟩ := hf.val h
  rw [mem_completionUnits_iff_valued] at ha ⊢
  change Valued.v (f a) = 1
  rw [he, ha, one_pow]
end abs

theorem ovS (σ : E.Γ) (w : ClassFieldsTheory.Pl E.K) : PlaceLiesOverAlong₂ σ.1.toRingHom w (σ • w) := by
  change ((w.asIdeal.comap (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom)).comap
    (RingOfIntegers.mapRingHom σ.1.toRingHom)) = _
  rw [Ideal.comap_comap]
  have : (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom).comp
      (RingOfIntegers.mapRingHom σ.1.toRingHom) = RingHom.id _ := by
    have : (σ⁻¹ * σ).1 = 1 := by simp
    exact RingHom.ext fun x => RingOfIntegers.ext (congrArg (fun τ : RingAut E.K => τ (x : E.K)) this)
  rw [this, Ideal.comap_id]

def finiteIdeleAction (σ : E.Γ) (a : E.FiniteIdeles₂) : E.FiniteIdeles₂ := (io σ.1.toRingHom (1, a)).2

theorem tJ_eq_io (σ : E.Γ) (a : E.FiniteIdeles₂) : ((1, finiteIdeleAction E σ a) : IdeleGroup₄ E.K) = io σ.1.toRingHom (1, a) :=
  Prod.ext (ideleInclusion_fst₂ _).symm rfl

theorem finiteIdeleAction_mul (σ τ : E.Γ) (a : E.FiniteIdeles₂) : finiteIdeleAction E (σ * τ) a = finiteIdeleAction E σ (finiteIdeleAction E τ a) := by
  rw [finiteIdeleAction, finiteIdeleAction, tJ_eq_io, ← ideleMap_comp]
  rfl

theorem finiteIdeleAction_one (a : E.FiniteIdeles₂) : finiteIdeleAction E 1 a = a := by
  rw [finiteIdeleAction]
  exact congrArg Prod.snd (ideleMap_id (1, a))

def aJ : E.Γ →* MulAut E.FiniteIdeles₂ := MonoidHom.mk' (fun σ =>
  { toFun := finiteIdeleAction E σ
    invFun := finiteIdeleAction E σ⁻¹
    left_inv := fun a => by rw [← finiteIdeleAction_mul, inv_mul_cancel, finiteIdeleAction_one]
    right_inv := fun a => by rw [← finiteIdeleAction_mul, mul_inv_cancel, finiteIdeleAction_one]
    map_mul' := fun a b => by
      have : ((1, a * b) : IdeleGroup₄ E.K) = (1, a) * (1, b) := by simp
      rw [finiteIdeleAction, this, map_mul]; rfl }) fun σ τ => MulEquiv.ext fun a => finiteIdeleAction_mul E σ τ a

theorem ideleComponent_finiteIdeleAction (σ : E.Γ) (w : ClassFieldsTheory.Pl E.K) {f : FinitePlaceCompletion w →+* FinitePlaceCompletion (σ • w)} (hf : Ex σ.1.toRingHom f)
    (a : E.FiniteIdeles₂) : evI (σ • w) (1, finiteIdeleAction E σ a) = un f (evI w (1, a)) := by
  rw [tJ_eq_io]
  exact ideleComponent_ideleInclusion₂ (ovS E σ w) hf _

theorem exists_continuous_conj_abelianization (h : Gal E.F) : ∃ C : Ab (Gal E.K) →* Ab (Gal E.K), Continuous C ∧
    ∀ (g g' : Gal E.K), (g' : G) = h * g * (h : G)⁻¹ → C (toAb g) = toAb g' :=
  exists_galoisAbelianization_conj (h : G) fun g hg => E.gal.2 h h.2 g hg

def cj (h : Gal E.F) : Ab (Gal E.K) →* Ab (Gal E.K) := (exists_continuous_conj_abelianization E h).choose
theorem continuous_cj₄ (h : Gal E.F) : Continuous (cj E h) := (exists_continuous_conj_abelianization E h).choose_spec.1
theorem cj_toAb (h : Gal E.F) (g g' : Gal E.K) (e : (g' : G) = h * g * (h : G)⁻¹) :
    cj E h (toAb g) = toAb g' := (exists_continuous_conj_abelianization E h).choose_spec.2 g g' e

theorem abelianizationConj_mul₂ (h h' : Gal E.F) : cj E (h * h') = (cj E h).comp (cj E h') := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := toAb_surj x
  let g₁ : Gal E.K := ⟨h' * g * (h' : G)⁻¹, E.gal.2 h' h'.2 g g.2⟩
  let g₂ : Gal E.K := ⟨h * g₁ * (h : G)⁻¹, E.gal.2 h h.2 g₁ g₁.2⟩
  rw [MonoidHom.comp_apply, cj_toAb E h' g g₁ rfl, cj_toAb E h g₁ g₂ rfl,
    cj_toAb E (h * h') g g₂ (by simp [g₁, g₂, mul_assoc])]

theorem cj_eq_id_of_mem_ker {m : Gal E.F} (hm : E.p m = 1) : cj E m = MonoidHom.id _ := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := toAb_surj x
  have hm' := E.p_one.1 hm
  let M : Gal E.K := ⟨m, hm'⟩
  let g' : Gal E.K := ⟨m * g * (m : G)⁻¹, E.gal.2 m m.2 g g.2⟩
  rw [cj_toAb E m g g' rfl]
  have : g' = M * g * M⁻¹ := rfl
  change (QuotientGroup.mk g' : Ab (Gal E.K)) = QuotientGroup.mk g
  rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_comm, inv_mul_cancel_left]

theorem cj_eq_of_p_eq {h h' : Gal E.F} (e : E.p h = E.p h') : cj E h = cj E h' := by
  have : E.p (h⁻¹ * h') = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h2 : h' = h * (h⁻¹ * h') := by group
  rw [h2, abelianizationConj_mul₂, cj_eq_id_of_mem_ker E this]
  rfl

def sec (γ : E.Γ) : Gal E.F := (E.p_surj γ).choose
theorem p_sec (γ : E.Γ) : E.p (sec E γ) = γ := (E.p_surj γ).choose_spec

theorem abelianizationConj_one : cj E 1 = MonoidHom.id _ := cj_eq_id_of_mem_ker E (map_one _)

def aX : E.Γ →* MulAut (Ab (Gal E.K)) := MonoidHom.mk' (fun γ =>
  { toFun := cj E (sec E γ)
    invFun := cj E (sec E γ⁻¹)
    left_inv := fun a => by
      have : cj E (sec E γ⁻¹ * sec E γ) = MonoidHom.id _ :=
        cj_eq_id_of_mem_ker E (by rw [map_mul, p_sec, p_sec, inv_mul_cancel])
      rw [abelianizationConj_mul₂] at this
      exact DFunLike.congr_fun this a
    right_inv := fun a => by
      have : cj E (sec E γ * sec E γ⁻¹) = MonoidHom.id _ :=
        cj_eq_id_of_mem_ker E (by rw [map_mul, p_sec, p_sec, mul_inv_cancel])
      rw [abelianizationConj_mul₂] at this
      exact DFunLike.congr_fun this a
    map_mul' := map_mul _ }) fun γ δ => MulEquiv.ext fun a => by
  have : cj E (sec E (γ * δ)) = cj E (sec E γ * sec E δ) :=
    cj_eq_of_p_eq E (by rw [map_mul, p_sec, p_sec, p_sec])
  rw [abelianizationConj_mul₂] at this
  exact DFunLike.congr_fun this a

theorem aX_apply (h : Gal E.F) (x) : aX E (E.p h) x = cj E h x :=
  DFunLike.congr_fun (cj_eq_of_p_eq E (p_sec E (E.p h))) x

end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} (E : Dat l)

theorem phi_loc (h : Gal E.F) (w : ClassFieldsTheory.Pl E.K) {f : FinitePlaceCompletion w →+* FinitePlaceCompletion (E.p h • w)}
    (hf : Ex (E.p h).1.toRingHom f) (b : (FinitePlaceCompletion w)ˣ) :
    globalArtinMap₂ E.K (atI (E.p h • w) (un f b)) = cj E h (globalArtinMap₂ E.K (atI w b)) := by
  let y : Pt := ptV E.K (E.p h • w)
  let P' : Ideal Zb := ((h : G)⁻¹) • y.P
  have hm : P'.IsMaximal := WeilDeligneTheory.A.max_smul y.max _
  let z : Pt := ptP E.K E.fd P' hm
  have hP : y.P = (h : G) • z.P := (smul_inv_smul (h : G) y.P).symm
  have hres : ∀ a : z.k, (((E.p h).1 a : E.K) : Qb) = (h : G) a := fun a => E.p_val h a
  have o1 : PlaceLiesOverAlong₂ (E.p h).1.toRingHom z.v y.v := liesOver_of_smul_eq _ (h : G) hres hP
  have hv : z.v = w := (placeUnder_eq_of_liesOver₂ o1).symm.trans (placeUnder_eq_of_liesOver₂ (ovS E (E.p h) w))
  let x : Pt := ⟨E.K, E.fd, w, P', hm, by rw [← hv]; rfl⟩
  obtain ⟨F, t⟩ := exists_localTransport (x := x) (x' := y) (σ := (E.p h).1) (s := (h : G)) hres hP
  obtain ⟨g, hg⟩ := toAb_surj (localArtinMap₂ x b)
  have hD : (h : G) * g * (h : G)⁻¹ ∈ y.D := t.D.2 (by simpa [mul_assoc] using g.2)
  have h2 := t.phi ClassFieldsTheory.classFieldTheory_of_reciprocity.lr b g ⟨_, hD⟩ rfl hg
  have e3 : un f b = un F.toRingHom b := congrArg (fun φ => un φ b) (hf.uniq t.ex)
  have e1 := (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 w P' hm x.ov b _ g (isLocalIdeleAtFinitePlace_localIdele w b) hg
  have e2 := (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 (E.p h • w) y.P y.max y.ov _ _ ⟨_, hD⟩ (isLocalIdeleAtFinitePlace_localIdele _ _) h2
  calc globalArtinMap₂ E.K (atI (E.p h • w) (un f b)) = toAb _ :=
        (congrArg (fun q => globalArtinMap₂ E.K (atI (E.p h • w) q)) e3).trans e2
    _ = cj E h (toAb ⟨g, g.2.2⟩) := (cj_toAb E h _ _ rfl).symm
    _ = _ := by rw [e1]

theorem phi_eq (h : Gal E.F) (a : E.FiniteIdeles₂) :
    globalArtinMap₂ E.K (1, finiteIdeleAction E (E.p h) a) = cj E h (globalArtinMap₂ E.K (1, a)) := by
  have c0 := (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).1
  have A : Tendsto (fun S : Finset (ClassFieldsTheory.Pl E.K) => cj E h (globalArtinMap₂ E.K (∏ v ∈ S, atI v (evI v (1, a)))))
      atTop (𝓝 (cj E h (globalArtinMap₂ E.K (1, a)))) :=
    ((continuous_cj₄ E h).tendsto _).comp ((c0.tendsto _).comp (tends_prod (1, a)))
  have I : Tendsto (fun S : Finset (ClassFieldsTheory.Pl E.K) => S.image (fun v => E.p h • v)) atTop atTop :=
    tendsto_finset_image_atTop_atTop (i := fun v => (E.p h)⁻¹ • v) fun v => smul_inv_smul _ v
  have B : Tendsto (fun S : Finset (ClassFieldsTheory.Pl E.K) => globalArtinMap₂ E.K (∏ w ∈ S.image (fun v => E.p h • v),
      atI w (evI w (1, finiteIdeleAction E (E.p h) a)))) atTop (𝓝 (globalArtinMap₂ E.K (1, finiteIdeleAction E (E.p h) a))) :=
    ((c0.tendsto _).comp (tends_prod (1, finiteIdeleAction E (E.p h) a))).comp I
  refine tendsto_nhds_unique B (A.congr fun S => ?_)
  rw [map_prod, map_prod, Finset.prod_image fun _ _ _ _ e => MulAction.injective _ e, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨f, hf⟩ := (ovS E (E.p h) v).ex
  rw [ideleComponent_finiteIdeleAction E _ v hf a, phi_loc E h v hf]

theorem tJ_prin (σ : E.Γ) (a : E.Kˣ) : finiteIdeleAction E σ (principalIdele₄ E.K a).2 = (principalIdele₄ E.K (E.aK σ a)).2 := by
  have : ((1, finiteIdeleAction E σ (principalIdele₄ E.K a).2) : IdeleGroup₄ E.K) = (1, (principalIdele₄ E.K (E.aK σ a)).2) := by
    rw [tJ_eq_io, ideleMap_snd]
    refine idele_ext₃ (by rw [ideleInclusion_fst₂]) fun w => ?_
    exact ideleInclusion_principalIdele₂ a w
  exact (Prod.mk.inj this).2

def Φ : GroupRingModuleOfAction (aJ E) →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction (aX E) :=
  mkLin (AddMonoidHom.mk' (fun a => GroupRingModuleOfAction.mk _ (globalArtinMap₂ E.K (1, a.val))) fun a b => GroupRingModuleOfAction.ext (by
    have : ((1, (a + b).val) : IdeleGroup₄ E.K) = (1, a.val) * (1, b.val) := by
      simp [GroupRingModuleOfAction.val_add]
    rw [GroupRingModuleOfAction.val_mk, this, map_mul]; rfl)) fun g a => GroupRingModuleOfAction.ext (by
    obtain ⟨h, rfl⟩ := E.p_surj g
    show globalArtinMap₂ E.K (1, (o (E.p h) • a).val) = _
    rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_smul]
    exact (phi_eq E h a.val).trans (aX_apply E h _).symm)

def κ : GroupRingModuleOfAction E.aK →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction (aJ E) :=
  mkLin (AddMonoidHom.mk' (fun a => GroupRingModuleOfAction.mk _ (principalIdele₄ E.K a.val).2) fun a b => GroupRingModuleOfAction.ext (by
    rw [GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_add, map_mul]; rfl)) fun g a => GroupRingModuleOfAction.ext (by
    show (principalIdele₄ E.K (o g • a).val).2 = _
    rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_smul]
    exact (tJ_prin E g a.val).symm)

def pr (w : ClassFieldsTheory.Pl E.K) : GroupRingModuleOfAction (aJ E) →+ GroupRingModuleOfAction (aJ E) :=
  AddMonoidHom.mk' (fun a => GroupRingModuleOfAction.mk _ (atI w (evI w (1, a.val))).2) fun a b => GroupRingModuleOfAction.ext (by
    have : ((1, (a + b).val) : IdeleGroup₄ E.K) = (1, a.val) * (1, b.val) := by
      simp [GroupRingModuleOfAction.val_add]
    rw [GroupRingModuleOfAction.val_mk, this, map_mul, map_mul]; rfl)

def U : Submodule (IntegralGroupRing₂ E.Γ) (GroupRingModuleOfAction (aJ E)) := mkSub
  { carrier := {a | ∀ w, (∀ P (γ : E.Γ), γ • E.y P ≠ w) → evI w (1, a.val) ∈ CompletionUnits w}
    add_mem' := fun {a b} ha hb w hw => by
      have : ((1, (a + b).val) : IdeleGroup₄ E.K) = (1, a.val) * (1, b.val) := by
        simp [GroupRingModuleOfAction.val_add]
      rw [this, map_mul]
      exact mul_mem (ha w hw) (hb w hw)
    zero_mem' := fun w _ => by
      have : ((1, (0 : GroupRingModuleOfAction (aJ E)).val) : IdeleGroup₄ E.K) = 1 := rfl
      rw [this, map_one]
      exact one_mem _
    neg_mem' := fun {a} ha w hw => by
      have : ((1, (-a).val) : IdeleGroup₄ E.K) = (1, a.val)⁻¹ := by
        simp [GroupRingModuleOfAction.val_neg]
      rw [this, map_inv]
      exact inv_mem (ha w hw) } fun g a ha w hw => by
  obtain ⟨f, hf⟩ := (ovS E g (g⁻¹ • w)).ex
  have e : g • g⁻¹ • w = w := smul_inv_smul g w
  rw [GroupRingModuleOfAction.val_smul]
  have h1 := ideleComponent_finiteIdeleAction E g (g⁻¹ • w) hf a.val
  have h2 := un_mem_OU hf (ovS E g (g⁻¹ • w)) (ha (g⁻¹ • w) fun P γ e' => hw P (g * γ) (by
    rw [mul_smul, e', e]))
  rw [← h1] at h2
  revert h2
  generalize g • g⁻¹ • w = w' at e
  subst e
  exact id

end IsPerfectModEll

theorem objEx : T.ObjEx := fun _ E =>
  ⟨{  aJ := IsPerfectModEll.aJ E
      haJ := fun σ a => IsPerfectModEll.tJ_eq_io E σ a
      aX := IsPerfectModEll.aX E
      haX := fun h n n' e => (IsPerfectModEll.aX_apply E h _).trans (IsPerfectModEll.cj_toAb E h n n' e)
      Φ := IsPerfectModEll.Φ E
      hΦ := fun _ => rfl
      κ := IsPerfectModEll.κ E
      hκ := fun _ => rfl
      pr := IsPerfectModEll.pr E
      hpr := fun _ _ => rfl
      U := IsPerfectModEll.U E
      hU := fun _ => Iff.rfl }⟩

namespace IsPerfectModEll

theorem ideleComponent_smul {E : Dat l} (O : Obj E) (σ : E.Γ) (w : ClassFieldsTheory.Pl E.K) {f : FinitePlaceCompletion w →+* FinitePlaceCompletion (σ • w)} (hf : Ex σ.1.toRingHom f)
    (a : E.FiniteIdeles₂) : evI (σ • w) (1, O.aJ σ a) = un f (evI w (1, a)) := by
  rw [O.haJ]
  exact ideleComponent_ideleInclusion₂ (ovS E σ w) hf _

end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l} (O : Obj E)

theorem idele_ext₅ {a b : GroupRingModuleOfAction O.aJ} (h : ∀ w, evI w (1, a.val) = evI w (1, b.val)) : a = b :=
  GroupRingModuleOfAction.ext (congrArg Prod.snd (idele_ext₃ (K := E.K) (a := (1, a.val)) (b := (1, b.val)) rfl h))

theorem one_at (w : ClassFieldsTheory.Pl E.K) (b) : ((1, (atI w b).2) : IdeleGroup₄ E.K) = atI w b :=
  Prod.ext (isLocalIdeleAtFinitePlace_localIdele w b).1.symm rfl

theorem ideleComponent_proj (w : ClassFieldsTheory.Pl E.K) (a : GroupRingModuleOfAction O.aJ) : evI w (1, (O.pr w a).val) = evI w (1, a.val) := by
  rw [O.hpr, one_at]; exact (isLocalIdeleAtFinitePlace_localIdele _ _).self

theorem ideleComponent_proj_of_ne {w u : ClassFieldsTheory.Pl E.K} (h : u ≠ w) (a : GroupRingModuleOfAction O.aJ) : evI u (1, (O.pr w a).val) = 1 := by
  rw [O.hpr, one_at]; exact (isLocalIdeleAtFinitePlace_localIdele _ _).ne h

theorem evI_zero (u : ClassFieldsTheory.Pl E.K) : evI u (1, (0 : GroupRingModuleOfAction O.aJ).val) = 1 := map_one _

theorem r_of (n : Gal E.F) (h : (n : G) ∈ Gal E.K) : O.r n = GroupRingModuleOfAction.mk _ (toAb ⟨n, h⟩) := dif_pos h

theorem gal_le : Gal E.K ≤ Gal E.F := fun g hg => mem_Gal.2 fun a ha => mem_Gal.1 hg a (E.gal.1 ha)

variable (E) in
theorem tc : IsTotallyComplex E.K := by
  have hl := E.prime.two_le
  obtain ⟨ζ, hζ⟩ := ClassFieldsTheory.K.ex_prim (k := E.K) (n := l ^ 2) (by positivity) E.mu
  refine ⟨fun v => ?_⟩
  by_contra hv
  rw [InfinitePlace.not_isComplex_iff_isReal] at hv
  have hr : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.1 hv
  have h1 := hζ.map_of_injective v.embedding.injective
  have hc : starRingEnd ℂ (v.embedding ζ) = v.embedding ζ := by
    have := RingHom.congr_fun hr ζ
    rwa [ComplexEmbedding.conjugate_coe_eq] at this
  have hn : ‖v.embedding ζ‖ = 1 := h1.norm'_eq_one (by positivity)
  have h2 : v.embedding ζ ^ 2 = 1 := by
    have := Complex.mul_conj (v.embedding ζ)
    rw [hc, Complex.normSq_eq_norm_sq, hn] at this
    simpa [sq] using this
  have := Nat.le_of_dvd two_pos (h1.dvd_of_pow_eq_one 2 h2)
  nlinarith
end IsPerfectModEll

open IsPerfectModEll
variable {l : ℕ}

theorem f_eqv (E : Dat l) (O : Obj E) : Eqv E.p ⊤ O.r := by
  refine ⟨fun n _ n' _ hn hn' => ?_, fun g _ n _ hn => ?_⟩
  · have h1 := E.p_one.1 hn
    have h2 := E.p_one.1 hn'
    rw [r_of O n h1, r_of O n' h2, r_of O (n * n') (mul_mem h1 h2)]
    rfl
  · have h1 := E.p_one.1 hn
    have h2 : ((g * n * g⁻¹ : Gal E.F) : G) ∈ Gal E.K := E.gal.2 g g.2 n h1
    rw [r_of O n h1, r_of O _ h2]
    refine GroupRingModuleOfAction.ext ?_
    rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk]
    exact (O.haX g ⟨n, h1⟩ ⟨_, h2⟩ rfl).symm

theorem f_r_surj (E : Dat l) (O : Obj E) : ∀ x, ∃ n, E.p n = 1 ∧ O.r n = x := fun x => by
  obtain ⟨g, hg⟩ := toAb_surj x.val
  refine ⟨⟨g, gal_le g.2⟩, E.p_one.2 g.2, ?_⟩
  rw [r_of O _ g.2]
  exact GroupRingModuleOfAction.ext hg.symm

theorem smul_idele_pr (E : Dat l) (O : Obj E) :
    ∀ (g : E.Γ) w a, o g • O.pr w a = O.pr (g • w) (o g • a) := fun g w a => idele_ext₅ O fun u => by
  obtain ⟨u', rfl⟩ : ∃ u', u = g • u' := ⟨g⁻¹ • u, (smul_inv_smul g u).symm⟩
  obtain ⟨f, hf⟩ := (ovS E g u').ex
  rw [GroupRingModuleOfAction.val_smul, ideleComponent_smul O g u' hf]
  by_cases h : u' = w
  · subst h
    rw [ideleComponent_proj, ideleComponent_proj, GroupRingModuleOfAction.val_smul, ideleComponent_smul O g u' hf]
  · rw [ideleComponent_proj_of_ne O h, ideleComponent_proj_of_ne O fun e => h (MulAction.injective g e), map_one]

theorem idele_pr_idem (E : Dat l) (O : Obj E) : ∀ w a, O.pr w (O.pr w a) = O.pr w a := fun w a =>
  idele_ext₅ O fun u => by
    by_cases h : u = w
    · subst h; rw [ideleComponent_proj, ideleComponent_proj]
    · rw [ideleComponent_proj_of_ne O h, ideleComponent_proj_of_ne O h]

theorem idele_pr_pr_of_ne (E : Dat l) (O : Obj E) : ∀ w w' a, w ≠ w' → O.pr w (O.pr w' a) = 0 :=
  fun w w' a hw => idele_ext₅ O fun u => by
    rw [evI_zero]
    by_cases h : u = w
    · subst h; rw [ideleComponent_proj, ideleComponent_proj_of_ne O hw]
    · rw [ideleComponent_proj_of_ne O h]

theorem f_sep (E : Dat l) (O : Obj E) : ∀ a, (∀ w, O.pr w a = 0) → a = 0 := fun a h =>
  idele_ext₅ O fun w => by
    have := ideleComponent_proj O w a
    rw [h w, evI_zero] at this
    rw [← this, evI_zero]

theorem idele_pr_mem_U (E : Dat l) (O : Obj E) : ∀ w, ∀ a ∈ O.U, O.pr w a ∈ O.U := fun w a ha => by
  rw [O.hU] at ha ⊢
  intro u hu
  by_cases h : u = w
  · subst h; rw [ideleComponent_proj]; exact ha u hu
  · rw [ideleComponent_proj_of_ne O h]; exact one_mem _

theorem f_full (E : Dat l) (O : Obj E) : ∀ i (γ : E.Γ) a, O.pr (γ • E.y i) a ∈ O.U := fun i γ a => by
  rw [O.hU]
  intro u hu
  rw [ideleComponent_proj_of_ne O fun e => hu i γ e.symm]
  exact one_mem _

theorem f_glue (E : Dat l) (O : Obj E) : ∀ f : ClassFieldsTheory.Pl E.K → GroupRingModuleOfAction O.aJ,
    (∀ w, O.pr w (f w) = f w ∧ f w ∈ O.U) → ∃ a ∈ O.U, ∀ w, O.pr w a = f w := fun f hf => by
  let S : Finset (ClassFieldsTheory.Pl E.K) := (Finset.univ : Finset (E.T × E.Γ)).image fun q => q.2 • E.y q.1
  have hS : ∀ w, w ∉ S → evI w (1, (f w).val) ∈ CompletionUnits w := fun w hw =>
    (O.hU _).1 (hf w).2 w fun P γ e => hw (Finset.mem_image.2 ⟨(P, γ), Finset.mem_univ _, e⟩)
  obtain ⟨y, hy⟩ := exists_unit (E := E.K) (fun w => (evI w (1, (f w).val) : FinitePlaceCompletion w))
    (fun w => Units.ne_zero _) (S.finite_toSet.subset fun w hw => by
      by_contra hn
      exact hw (mem_completionUnits_iff_valued.1 (hS w hn)))
  have ey : ∀ w, evI w (1, (GroupRingModuleOfAction.mk O.aJ y).val) = evI w (1, (f w).val) := fun w => Units.ext (hy w)
  refine ⟨GroupRingModuleOfAction.mk O.aJ y, (O.hU _).2 fun w hw => ?_, fun w => idele_ext₅ O fun u => ?_⟩
  · rw [ey]
    by_cases h : w ∈ S
    · obtain ⟨⟨P, γ⟩, -, e⟩ := Finset.mem_image.1 h
      exact absurd e (hw P γ)
    · exact hS w h
  · rw [← (hf w).1]
    by_cases h : u = w
    · subst h; rw [ideleComponent_proj, ideleComponent_proj, ey]
    · rw [ideleComponent_proj_of_ne O h, ideleComponent_proj_of_ne O h]

theorem f_c_sq (E : Dat l) (_O : Obj E) : ∀ j, E.c j * E.c j = 1 := fun j => Subtype.ext (WeilDeligneTheory.F.conj_sq (E.hc j))

theorem f_c_ne (E : Dat l) (_O : Obj E) : ∀ j, E.p (E.c j) ≠ 1 := fun j h => by
  have := tc E
  have m := E.p_one.1 h
  obtain ⟨φ, -, hφ⟩ := E.hc j
  exact IsTotallyComplex.complexEmbedding_not_isReal (φ.comp E.K.val.toRingHom) (RingHom.ext fun x =>
    (hφ x).symm.trans (congrArg φ (mem_Gal.1 m _ x.2)))

theorem mem_U_of_nsmul_mem (E : Dat l) (O : Obj E) : ∀ a, l • a ∈ O.U → a ∈ O.U := fun a ha => by
  rw [O.hU] at ha ⊢
  intro w hw
  have h := ha w hw
  have e : ((1, (l • a).val) : IdeleGroup₄ E.K) = (1, a.val) ^ l :=
    Prod.ext (one_pow l).symm (by rw [GroupRingModuleOfAction.val_nsmul]; rfl)
  rw [e, map_pow, mem_completionUnits_iff_ord, ← zpow_natCast, completion_ord_zpow] at h
  rw [mem_completionUnits_iff_ord]
  have := E.prime.ne_zero
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by exact_mod_cast h) this
  · exact h

theorem f_inj (E : Dat l) (O : Obj E) : Function.Injective O.κ := fun a b h => by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  let w : ClassFieldsTheory.Pl E.K := (ptP E.K E.fd P hP).v
  have h1 : evI w (1, (O.κ a).val) = evI w (1, (O.κ b).val) := by rw [h]
  rw [O.hκ, O.hκ] at h1
  have h2 : evI w (principalIdele₄ E.K a.val) = evI w (principalIdele₄ E.K b.val) := h1
  rw [ideleComponent_principalIdele₂, ideleComponent_principalIdele₂] at h2
  exact GroupRingModuleOfAction.ext (Units.ext ((algebraMap E.K (FinitePlaceCompletion w)).injective (congrArg Units.val h2)))

theorem f_ker (E : Dat l) (O : Obj E) : ∀ a, O.Φ (O.κ a) = 0 := fun a => by
  have := tc E
  refine GroupRingModuleOfAction.ext ?_
  rw [O.hΦ, O.hκ]
  change globalArtinMap₂ E.K (1, (principalIdele₄ E.K a.val).2) = 1
  have split : ((1, (principalIdele₄ E.K a.val).2) : IdeleGroup₄ E.K) = principalIdele₄ E.K a.val * (((principalIdele₄ E.K a.val).1)⁻¹, 1) :=
    Prod.ext (mul_inv_cancel _).symm (mul_one _).symm
  rw [split, map_mul, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 a.val, one_mul]
  have e : ((principalIdele₄ E.K a.val).1)⁻¹ = (1, ((principalIdele₄ E.K a.val).1)⁻¹.2) :=
    Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2
      (IsTotallyComplex.isComplex _))) rfl
  rw [e]
  exact (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.2.2 _

section test
variable (E : Dat l) (O : Obj E) (h : O.IsClassFieldData)
example : Eqv E.p ⊤ O.r := h.eqv
example : ∀ x, ∃ n, E.p n = 1 ∧ O.r n = x := h.r_surj
example : ∀ (g : E.Γ) w a, o g • O.pr w a = O.pr (g • w) (o g • a) := h.projectionSmul₂
example : ∀ w a, O.pr w (O.pr w a) = O.pr w a := h.pr_idem
example : ∀ w w' a, w ≠ w' → O.pr w (O.pr w' a) = 0 := h.projectionOrthogonal₂
example : ∀ a, (∀ w, O.pr w a = 0) → a = 0 := h.sep
example : ∀ w, ∀ a ∈ O.U, O.pr w a ∈ O.U := h.projection_on_subgroup
example : ∀ f : ClassFieldsTheory.Pl E.K → GroupRingModuleOfAction O.aJ, (∀ w, O.pr w (f w) = f w ∧ f w ∈ O.U) →
    ∃ a ∈ O.U, ∀ w, O.pr w a = f w := h.glue
example : ∀ i (γ : E.Γ) a, O.pr (γ • E.y i) a ∈ O.U := h.full
example : ∀ j, E.c j * E.c j = 1 := h.c_sq
example : ∀ j, E.p (E.c j) ≠ 1 := h.c_ne
example : ∀ a, l • a ∈ O.U → a ∈ O.U := h.tfU
example : Function.Injective O.κ := h.inj
example : ∀ a, O.Φ (O.κ a) = 0 := h.ker
end test
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l}

theorem eq_smul_of_ov {σ : E.Γ} {v w : ClassFieldsTheory.Pl E.K} (h : PlaceLiesOverAlong₂ σ.1.toRingHom v w) : w = σ • v := by
  refine HeightOneSpectrum.ext ?_
  change _ = (v.asIdeal.comap (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom))
  rw [← h, Ideal.comap_comap]
  have : (RingOfIntegers.mapRingHom σ.1.toRingHom).comp
      (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom) = RingHom.id _ := by
    have : (σ * σ⁻¹).1 = 1 := by simp
    exact RingHom.ext fun x => RingOfIntegers.ext (congrArg (fun τ : RingAut E.K => τ (x : E.K)) this)
  rw [this, Ideal.comap_id]

variable (E) in
def ptK (Q : Ideal Zb) (hQ : Q.IsMaximal) : ClassFieldsTheory.Pl E.K := (ptP E.K E.fd Q hQ).v

variable (E) in
theorem smul_pt (h : Gal E.F) (Q : Ideal Zb) (hQ : Q.IsMaximal) :
    E.p h • ptK E Q hQ = ptK E ((h : G) • Q) (WeilDeligneTheory.A.max_smul hQ _) :=
  (eq_smul_of_ov (liesOver_of_smul_eq (x := ptP E.K E.fd Q hQ) (y := ptP E.K E.fd ((h : G) • Q) (WeilDeligneTheory.A.max_smul hQ _))
    (E.p h).1.toRingHom (h : G) (fun a => E.p_val h a) rfl)).symm

variable (E) in
theorem pt_same {Q Q' : Ideal Zb} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (e : ptK E Q hQ = ptK E Q' hQ') : ∃ k ∈ Gal E.K, Q' = k • Q :=
  trans_primes E.K Q Q' (congrArg HeightOneSpectrum.asIdeal e)

variable (E) in
theorem pt_congr {Q Q' : Ideal Zb} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal) (e : Q = Q') :
    ptK E Q hQ = ptK E Q' hQ' := by subst e; rfl

theorem y_eq (P : E.T) : E.y P = ptK E P.1 (E.reps.1 P.1 P.2) := rfl

variable (E) in
def xF (P : E.T) : Pt := ptP E.F E.tr.1 P.1 (E.reps.1 P.1 P.2)

theorem basePoint_le_extensionPoint (P : E.T) : (xF E P).IsLocalExtension (E.x P) := ⟨E.gal.1, rfl⟩

theorem memD {P : E.T} {n : Gal E.F} : n ∈ E.D P ↔ (n : G) ∈ WW E.F P.1 := Iff.rfl

theorem mem_weil_of_mem_decomposition {P : E.T} {n : Gal E.F} (h1 : n ∈ E.D P) (h2 : E.p n = 1) : (n : G) ∈ (E.x P).W := by
  rw [(weil.sub _ _ (basePoint_le_extensionPoint P)).1]
  exact ⟨h1, E.p_one.1 h2⟩

theorem weilGroup_le_gal (P : E.T) : (E.x P).W ≤ Gal E.K := (weil.le _).2.trans loc_le

theorem mem_WW_of_mem_weilGroup (P : E.T) (g : G) (h : g ∈ (E.x P).W) : g ∈ WW E.F P.1 :=
  ((weil.sub _ _ (basePoint_le_extensionPoint P)).1 ▸ h).1

theorem D_dec {P : E.T} {n : Gal E.F} (h : n ∈ E.D P) : (n : G) • P.1 = P.1 :=
  ((weil.le (xF E P)).2 (memD.1 h)).1

variable (O : Obj E)

theorem ρ_of (P : E.T) (n : Gal E.F) (h : (n : G) ∈ (E.x P).W) :
    O.ρ P n = GroupRingModuleOfAction.mk _ (atI (E.y P) (weilReciprocityMap (E.x P) ⟨n, h⟩)⁻¹).2 := dif_pos h

theorem aJ_atI (σ : E.Γ) {w w' : ClassFieldsTheory.Pl E.K} (ho : PlaceLiesOverAlong₂ σ.1.toRingHom w w') {f : FinitePlaceCompletion w →+* FinitePlaceCompletion w'}
    (hf : Ex σ.1.toRingHom f) (b : (FinitePlaceCompletion w)ˣ) : O.aJ σ (atI w b).2 = (atI w' (un f b)).2 := by
  obtain rfl := eq_smul_of_ov ho
  have : ((1, O.aJ σ (atI w b).2) : IdeleGroup₄ E.K) = atI (σ • w) (un f b) := by
    refine idele_ext₃ (isLocalIdeleAtFinitePlace_localIdele _ _).1.symm fun u => ?_
    obtain ⟨u', rfl⟩ : ∃ u', u = σ • u' := ⟨σ⁻¹ • u, (smul_inv_smul σ u).symm⟩
    obtain ⟨f', hf'⟩ := (ovS E σ u').ex
    rw [ideleComponent_smul O σ u' hf', one_at]
    by_cases e : u' = w
    · subst e
      rw [(isLocalIdeleAtFinitePlace_localIdele _ _).self, (isLocalIdeleAtFinitePlace_localIdele _ _).self, hf'.uniq hf]
    · rw [(isLocalIdeleAtFinitePlace_localIdele _ _).ne e, (isLocalIdeleAtFinitePlace_localIdele _ _).ne fun e' => e (MulAction.injective σ e'), map_one]
  exact congrArg Prod.snd this

theorem aJ_atI_inv (σ : E.Γ) {w w' : ClassFieldsTheory.Pl E.K} (ho : PlaceLiesOverAlong₂ σ.1.toRingHom w w') {f : FinitePlaceCompletion w →+* FinitePlaceCompletion w'}
    (hf : Ex σ.1.toRingHom f) (b : (FinitePlaceCompletion w)ˣ) : O.aJ σ (atI w b⁻¹).2 = (atI w' (un f b)⁻¹).2 := by
  rw [aJ_atI O σ ho hf, map_inv]
end IsPerfectModEll

open IsPerfectModEll
variable {l : ℕ}

theorem f_y_inj (E : Dat l) (_O : Obj E) : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i' := fun i i' γ e => by
  obtain ⟨h, rfl⟩ := E.p_surj γ
  rw [y_eq, y_eq, smul_pt] at e
  obtain ⟨k, hk, e2⟩ := pt_same E _ _ e
  exact Subtype.ext (E.reps.2 _ i.2 _ i'.2 ⟨k * h, mul_mem (gal_le hk) h.2, by rw [e2, mul_smul]⟩)

theorem f_stab (E : Dat l) (_O : Obj E) : ∀ i, MulAction.stabilizer E.Γ (E.y i) = (E.D i).map E.p := fun i => by
  ext γ
  obtain ⟨h, rfl⟩ := E.p_surj γ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
  constructor
  · intro e
    rw [y_eq, smul_pt] at e
    obtain ⟨k, hk, e2⟩ := pt_same E _ _ e
    have hm : k * (h : G) ∈ (xF E i).D := ⟨by
        change (k * (h : G)) • (xF E i).P = (xF E i).P; rw [mul_smul]; exact e2.symm,
      mul_mem (gal_le hk) h.2⟩
    obtain ⟨w, hw, hw2⟩ := weil.dense (xF E i) E.K inferInstance _ hm
    have wF : w ∈ Gal E.F := ((weil.le _).2.trans loc_le) hw
    refine ⟨⟨w, wF⟩, hw, ?_⟩
    have : E.p (⟨w, wF⟩⁻¹ * (⟨k, gal_le hk⟩ * h)) = 1 := E.p_one.2 hw2
    rw [map_mul, map_mul, (E.p_one (g := ⟨k, gal_le hk⟩)).2 hk, one_mul, map_inv, inv_mul_eq_one] at this
    exact this
  · rintro ⟨n, hn, e⟩
    rw [← e, y_eq, smul_pt]
    exact pt_congr E _ _ (D_dec hn)

theorem f_ρ_eqv (E : Dat l) (O : Obj E) : ∀ i, Eqv E.p (E.D i) (O.ρ i) := fun i => by
  refine ⟨fun n hn n' hn' h1 h2 => ?_, fun g hg n hn h1 => ?_⟩
  · have m1 := mem_weil_of_mem_decomposition hn h1
    have m2 := mem_weil_of_mem_decomposition hn' h2
    rw [ρ_of O i n m1, ρ_of O i n' m2, ρ_of O i _ (mul_mem m1 m2)]
    refine GroupRingModuleOfAction.ext ?_
    have e : weilReciprocityMap (E.x i) ⟨((n * n' : Gal E.F) : G), mul_mem m1 m2⟩ =
        weilReciprocityMap (E.x i) ⟨n, m1⟩ * weilReciprocityMap (E.x i) ⟨n', m2⟩ := map_mul (weilReciprocityMap (E.x i)) ⟨n, m1⟩ ⟨n', m2⟩
    have key : ∀ a b : (FinitePlaceCompletion (E.y i))ˣ, (atI (E.y i) (a * b)⁻¹).2 =
        (atI (E.y i) a⁻¹).2 * (atI (E.y i) b⁻¹).2 := fun a b => by rw [mul_inv, map_mul]; rfl
    rw [GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, e]
    exact key _ _
  · have m1 := mem_weil_of_mem_decomposition hn h1
    have m2 : ((g * n * g⁻¹ : Gal E.F) : G) ∈ (E.x i).W :=
      mem_weil_of_mem_decomposition (mul_mem (mul_mem hg hn) (inv_mem hg)) (by simp [h1])
    rw [ρ_of O i n m1, ρ_of O i _ m2]
    refine GroupRingModuleOfAction.ext ?_
    rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk]
    obtain ⟨F, t⟩ := exists_localTransport (x := E.x i) (x' := E.x i) (σ := (E.p g).1) (s := (g : G))
      (fun a => E.p_val g a) (D_dec hg).symm
    obtain ⟨w', e1, e2⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨n, m1⟩
    have e3 : w' = ⟨_, m2⟩ := Subtype.ext (by rw [e1]; rfl)
    have := aJ_atI_inv O (E.p g) t.ov t.ex (weilReciprocityMap (E.x i) ⟨n, m1⟩)
    rw [← e3, e2]
    exact this.symm

theorem f_ρ_range (E : Dat l) (O : Obj E) :
    ∀ i a, O.pr (E.y i) a = a ↔ ∃ n ∈ E.D i, E.p n = 1 ∧ O.ρ i n = a := fun i a => by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (E.x i) (evI (E.y i) (1, a.val))⁻¹
    have wK := weilGroup_le_gal i w.2
    refine ⟨⟨w, gal_le wK⟩, mem_WW_of_mem_weilGroup i w w.2, E.p_one.2 wK, ?_⟩
    rw [ρ_of O i _ w.2]
    refine GroupRingModuleOfAction.ext ?_
    rw [GroupRingModuleOfAction.val_mk, ← h, O.hpr]
    exact congrArg (fun b => (atI (E.y i) b).2) ((congrArg (·⁻¹) hw).trans (inv_inv _))
  · rintro ⟨n, hn, h1, rfl⟩
    rw [ρ_of O i n (mem_weil_of_mem_decomposition hn h1)]
    refine GroupRingModuleOfAction.ext ?_
    rw [O.hpr, GroupRingModuleOfAction.val_mk, one_at, (isLocalIdeleAtFinitePlace_localIdele _ _).self]

theorem f_ρ_Φ (E : Dat l) (O : Obj E) : ∀ i, ∀ n ∈ E.D i, E.p n = 1 → O.Φ (O.ρ i n) = O.r n :=
  fun i n hn h1 => by
    have m := mem_weil_of_mem_decomposition hn h1
    rw [ρ_of O i n m, r_of O n (E.p_one.1 h1)]
    refine GroupRingModuleOfAction.ext ?_
    rw [O.hΦ, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, one_at]
    have e : localArtinMap₂ (E.x i) (weilReciprocityMap (E.x i) ⟨n, m⟩)⁻¹ = toAb (weilGroupInclusion (E.x i) ⟨n, m⟩) := by
      rw [map_inv, localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, toAb_inv, inv_inv]
    exact (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 _ _ _ (E.x i).ov _ _ _ (isLocalIdeleAtFinitePlace_localIdele _ _) e

section test
variable (E : Dat l) (O : Obj E) (h : O.IsClassFieldData)
example : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i' := h.y_inj
example : ∀ i, MulAction.stabilizer E.Γ (E.y i) = (E.D i).map E.p := h.stab
example : ∀ i, Eqv E.p (E.D i) (O.ρ i) := h.ρ_eqv
example : ∀ i a, O.pr (E.y i) a = a ↔ ∃ n ∈ E.D i, E.p n = 1 ∧ O.ρ i n = a := h.ρ_range
example : ∀ i, ∀ n ∈ E.D i, E.p n = 1 → O.Φ (O.ρ i n) = O.r n := h.ρ_Φ
end test
end PolarisedDeformation.GreenbergWilesCohomology
end
end
