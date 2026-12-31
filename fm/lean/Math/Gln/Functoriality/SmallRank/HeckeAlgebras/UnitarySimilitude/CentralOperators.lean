import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
section
open scoped Classical NumberField TensorProduct Matrix
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace LocalHeckeLift
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k}

theorem localSubgroup_ext {w : Pl k} {g g' : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) (hg' : g' ∈ LocalUnitarySubgroup₂ B C w)
    (h : pr B w g.1.1 = pr B w g'.1.1) : g = g' := by
  refine G_ext C fun u => ?_
  by_cases h1 : u = w
  · rw [h1, h]
  by_cases h' : u = conjPlace k w
  · have a := (G_loc C h'.symm g).1
    rw [h] at a
    rw [← one_mul (pr B u g.1.1), ← (G_loc C h'.symm g').2, mul_assoc, a, mul_one]
  · rw [(mem_localUnitarySubgroup_iff₂ C).1 hg u h1 h', (mem_localUnitarySubgroup_iff₂ C).1 hg' u h1 h']

theorem splitComponentGL_val {w : Pl k} (ψ : Spl B N w) (δ : UnitarySimilitudeGroupType B C) : (cwG ψ δ).val = cw ψ δ := rfl

theorem isLocalAtPlace_ext {w : Pl k} (ψ : Spl B N w) {x y : UnitarySimilitudeGroupType B C} (hx : AtW w x) (hy : AtW w y)
    (h : cwG ψ x = cwG ψ y) : x = y := by
  obtain ⟨g, hg, e⟩ := hx
  obtain ⟨g', hg', e'⟩ := hy
  have h1 : ψ (pr B w (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = ψ (pr B w (y.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) := congrArg Units.val h
  have h2 := ψ.injective h1
  rw [← e, ← e'] at h2
  have := localSubgroup_ext (C := C) hg hg' h2
  exact Subtype.ext (by rw [← e, ← e', this])

theorem splitting_of_goodAt₂ {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hc : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) :
    Sp (cwG ψ) a K (KOs w N) where
  pa g := (hI g).2
  comm := hc
  aK g hg := by
    have hg' := (mem_kos g).1 hg
    refine hG.2.1 _ (hI g).1 ?_ ?_
    · rw [← splitComponentGL_val, (hI g).2]; exact hg'.1
    · rw [← splitComponentGL_val, map_inv, (hI g).2]; exact hg'.2
  pK δ hδ := (mem_kos _).2 ⟨hG.1 δ hδ, by
    rw [← map_inv, splitComponentGL_val]; exact hG.1 _ (inv_mem hδ)⟩

theorem localLift_eq_lift {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hI : IsInc ψ a) (D : GLw w N → ℤ) : upW K ψ D = up (cwG ψ) a K D := by
  funext δ
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx, e⟩
    refine ⟨cwG ψ x, ?_⟩
    rwa [isLocalAtPlace_ext ψ (hI _).1 hx (hI _).2]
  · rintro ⟨h, e⟩
    exact ⟨a h, (hI h).1, e⟩

end LocalHeckeLift
namespace D
theorem sphericalHeckeActionAtPlace_holds : SphericalHeckeActionAtPlace := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C K w ψ a V _ _ ρ _ _ hG hI hc
  have S := LocalHeckeLift.splitting_of_goodAt₂ hG hI hc
  refine ⟨LocalHeckeLift.heckeFunction_heckeIndicator, fun D hD => ?_, fun j φ hφ x hx => ?_⟩
  · rw [LocalHeckeLift.localLift_eq_lift hI]
    exact ⟨S.heckeFunction_lift hD, fun x hx => S.heckeOperator_lift_eq hD hx⟩
  · rw [LocalHeckeLift.localLift_eq_lift hI]
    exact S.heckeOperator_lift_comm (LocalHeckeLift.heckeFunction_heckeIndicator j) hφ (fun D hD => LocalHeckeLift.conv_comm (LocalHeckeLift.heckeFunction_heckeIndicator j) hD) hx
end D
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {R V : Type} [Field R] [AddCommGroup V] [Module R V]
  {ρ : Γ →* Module.End R V}

def heckeAlgebraUnit (K : Subgroup Γ) (g : Γ) : ℤ := if g ∈ K then 1 else 0

theorem heckeFunction_heckeAlgebraUnit : HFn K (heckeAlgebraUnit K) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · simp only [heckeAlgebraUnit, K.mul_mem_cancel_left ha]
  · simp only [heckeAlgebraUnit, K.mul_mem_cancel_right ha]
  · refine (Set.finite_singleton ((1 : Γ) : Γ ⧸ K)).subset fun δ hδ => ?_
    simp only [Set.mem_ofPred_eq, heckeAlgebraUnit, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hδ
    rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' δ]
    exact QuotientGroup.eq.2 (by simpa using inv_mem hδ)

theorem heckeOperator_heckeAlgebraUnit {x : V} (hx : x ∈ subgroupFixedVectors K ρ) : hk K ρ (heckeAlgebraUnit K) x = x := by
  rw [hk_apply_eq_sum_of_support_subset (heckeAlgebraUnit K) {((1 : Γ) : Γ ⧸ K)} fun δ hδ => by
    simp only [heckeAlgebraUnit, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h; apply hδ; rw [Finset.mem_singleton, ← QuotientGroup.out_eq' δ]
    exact QuotientGroup.eq.2 (by simpa using inv_mem h)]
  have h1 : (((1 : Γ) : Γ ⧸ K).out) ∈ K := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (1 : Γ)
    rw [hk, one_mul]; exact k.2
  simp [heckeAlgebraUnit, h1, mem_subgroupFixedVectors₂.1 hx _ h1]

theorem hk_mem {φ : Γ → ℤ} (hφ : HFn K φ) {Y : Submodule R V} (hY : ∀ g, ∀ y ∈ Y, ρ g y ∈ Y) {x : V}
    (hx : x ∈ Y) : hk K ρ φ x ∈ Y := by
  rw [hk_eq hφ, LinearMap.sum_apply]
  exact Y.sum_mem fun δ _ => by
    rw [LinearMap.smul_apply]; exact Y.smul_of_tower_mem _ (hY _ _ hx)

section top
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem heckeFunction_comp_inv₃ (ho : IsOpen (K : Set Γ)) (hc : IsCompact (K : Set Γ)) {φ : Γ → ℤ} (hφ : HFn K φ) :
    HFn K (fun g => φ g⁻¹) := by
  haveI := QuotientGroup.discreteTopology ho
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · simp only [mul_inv_rev]; exact (hφ.1 a⁻¹ (inv_mem ha) _).2
  · simp only [mul_inv_rev]; exact (hφ.1 a⁻¹ (inv_mem ha) _).1
  · let img : Γ → Set (Γ ⧸ K) := fun g => (fun κ : Γ => ((κ * g⁻¹ : Γ) : Γ ⧸ K)) '' (K : Set Γ)
    have hfin : ∀ g, (img g).Finite := fun g =>
      (hc.image ((QuotientGroup.continuous_mk).comp (continuous_id.mul continuous_const))).finite_of_discrete
    refine ((hφ.2.toFinset.finite_toSet.biUnion fun δ _ => hfin δ.out)).subset fun δ hδ => ?_
    simp only [Set.mem_ofPred_eq] at hδ
    let ε : Γ ⧸ K := ((δ.out⁻¹ : Γ) : Γ ⧸ K)
    have hε : φ ε.out ≠ 0 := by
      rw [← one_mul ε.out, phi_out hφ, one_mul]; exact hδ
    refine Set.mem_biUnion (x := ε) (by simpa using hε) ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (δ.out⁻¹)
    refine ⟨k, k.2, ?_⟩
    simp only [ε]
    rw [hk, mul_inv_rev, inv_inv, mul_inv_cancel_left, QuotientGroup.out_eq']

end top
end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

section grp
variable {Γ : Type} [Group Γ] {K : Subgroup Γ}

theorem conv_inv {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) (g : Γ) :
    conv K φ ψ g⁻¹ = conv K (fun x => ψ x⁻¹) (fun x => φ x⁻¹) g := by
  unfold conv
  symm
  rw [← finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm (Γ ⧸ K))]
  refine finsum_congr fun δ => ?_
  simp only [MulAction.toPerm_apply]
  rw [smul_out]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (g * δ.out)
  rw [hk]
  have e1 : (g * δ.out * k)⁻¹ = (k : Γ)⁻¹ * (δ.out⁻¹ * g⁻¹) := by group
  have e2 : ((k : Γ)⁻¹ * (δ.out⁻¹ * g⁻¹) * g)⁻¹ = δ.out * k := by group
  rw [e1, e2, (hψ.1 _ (inv_mem k.2) _).1, (hφ.1 _ k.2 _).2, mul_comm]

end grp

section up
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K : Subgroup Γ} {K₀ : Subgroup H}

theorem up_inv (S : LocalHeckeLift.Sp p a K K₀) (D : H → ℤ) (δ : Γ) :
    LocalHeckeLift.up p a K D δ⁻¹ = LocalHeckeLift.up p a K (fun h => D h⁻¹) δ := by
  obtain ⟨l, hl, e⟩ := S.split δ
  have hl' : p l⁻¹ = 1 := by rw [map_inv, hl, inv_one]
  have e' : δ⁻¹ = a (p δ)⁻¹ * l⁻¹ := by
    have h1 : δ⁻¹ = (a (p δ) * l)⁻¹ := congrArg (·⁻¹) e
    rw [h1, mul_inv_rev, map_inv]
    have c := (S.comm (p δ)⁻¹ l⁻¹ hl').eq
    rw [map_inv] at c
    exact c.symm
  unfold LocalHeckeLift.up
  have c1 : (∃ h, (a h)⁻¹ * δ⁻¹ ∈ K) ↔ (∃ h, (a h)⁻¹ * δ ∈ K) := by
    conv_lhs => rw [e']
    conv_rhs => rw [e]
    rw [S.ex_iff hl', S.ex_iff hl, inv_mem_iff]
  simp only [c1, map_inv]

end up

section tr
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

theorem trOn_eq {U : Submodule R V} {f : Module.End R V} (h : ∀ x ∈ U, f x ∈ U) :
    trOn U f = LinearMap.trace R U (f.restrict h) := dif_pos h

theorem trOn_zero' {U : Submodule R V} {f : Module.End R V} (h : ∀ x ∈ U, f x = 0) : trOn U f = 0 := by
  have h' : ∀ x ∈ U, f x ∈ U := fun x hx => by rw [h x hx]; exact U.zero_mem
  rw [trOn_eq h']
  have : f.restrict h' = 0 := LinearMap.ext fun x => Subtype.ext (h x x.2)
  rw [this, map_zero]

theorem trOn_sum {ι : Type} (s : Finset ι) {U : Submodule R V} (c : ι → R) (f : ι → Module.End R V)
    (h : ∀ i, ∀ x ∈ U, f i x ∈ U) : trOn U (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * trOn U (f i) := by
  have h' : ∀ x ∈ U, (∑ i ∈ s, c i • f i) x ∈ U := fun x hx => by
    rw [LinearMap.sum_apply]; exact U.sum_mem fun i _ => U.smul_mem _ (h i x hx)
  rw [trOn_eq h']
  simp_rw [trOn_eq (h _)]
  have : (∑ i ∈ s, c i • f i).restrict h' = ∑ i ∈ s, c i • (f i).restrict (h i) :=
    LinearMap.ext fun x => Subtype.ext (by simp)
  rw [this, map_sum]; simp

theorem trOn_mul_scalar {U : Submodule R V} {f g : Module.End R V} (hf : ∀ x ∈ U, f x ∈ U) {z : R}
    (hg : ∀ x ∈ U, g x = z • x) : trOn U (f * g) = z * trOn U f := by
  have h' : ∀ x ∈ U, (f * g) x ∈ U := fun x hx => by
    rw [Module.End.mul_apply, hg x hx, map_smul]; exact U.smul_mem _ (hf x hx)
  rw [trOn_eq h', trOn_eq hf]
  have : (f * g).restrict h' = z • f.restrict hf :=
    LinearMap.ext fun x => Subtype.ext (by simp [hg x x.2])
  rw [this, map_smul, smul_eq_mul]

theorem trOn_iSup {n : ℕ} (U : Fin n → Submodule R V) (hind : iSupIndep U)
    [∀ j, FiniteDimensional R (U j)] {f : Module.End R V} (hf : ∀ j, ∀ x ∈ U j, f x ∈ U j) :
    trOn (⨆ j, U j) f = ∑ j, trOn (U j) f := by
  have hS : ∀ x ∈ ⨆ j, U j, f x ∈ ⨆ j, U j := fun x hx => by
    refine Submodule.iSup_induction U (motive := fun x => f x ∈ ⨆ j, U j) hx (fun j y hy => ?_) ?_ ?_
    · exact Submodule.mem_iSup_of_mem j (hf j y hy)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro y z hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz
  rw [trOn_eq hS]
  simp_rw [trOn_eq (hf _)]
  have hi : iSupIndep fun i : (Finset.univ : Finset (Fin n)) => U i :=
    hind.comp Subtype.val_injective
  exact LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup (N := U) Finset.univ hi
    (fun j x hx => hf j x hx) _ (by simp) hS

end tr
end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

variable {Γ : Type} [Group Γ] (K : Subgroup Γ) (L : Type) [Field L]

abbrev LevelHeckeFunctions : Type := {φ : Γ → ℤ // HFn K φ}
abbrev RR : Type := FreeAlgebra L (LevelHeckeFunctions K)

variable {K L}
def LevelHeckeFunctions.mul (g₁ g₂ : LevelHeckeFunctions K) : LevelHeckeFunctions K := ⟨conv K g₁.1 g₂.1, conv_heckeFunction g₁.2 g₂.2⟩
def LevelHeckeFunctions.one : LevelHeckeFunctions K := ⟨heckeAlgebraUnit K, heckeFunction_heckeAlgebraUnit⟩

def HeckeModuleOf (K : Subgroup Γ) (L : Type) [Field L] (M : Type) [AddCommGroup M] [Module L M]
    (_gen : LevelHeckeFunctions K → Module.End L M) : Type := M

section
variable {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M)
instance : AddCommGroup (HeckeModuleOf K L M gen) := ‹AddCommGroup M›
instance : Module L (HeckeModuleOf K L M gen) := ‹Module L M›
instance module_heckeAlgebra_span : Module (RR K L) (HeckeModuleOf K L M gen) :=
  Module.compHom M (FreeAlgebra.lift L gen : RR K L →ₐ[L] Module.End L M).toRingHom
theorem heckeModuleOf_smul_eq_lift (z : RR K L) (x : HeckeModuleOf K L M gen) :
    z • x = (FreeAlgebra.lift L gen z : Module.End L M) x := rfl
instance : IsScalarTower L (RR K L) (HeckeModuleOf K L M gen) where
  smul_assoc c z x := by
    rw [heckeModuleOf_smul_eq_lift, heckeModuleOf_smul_eq_lift, map_smul]; rfl
instance [FiniteDimensional L M] : FiniteDimensional L (HeckeModuleOf K L M gen) := ‹FiniteDimensional L M›
theorem heckeModuleOf_generator_smul (g : LevelHeckeFunctions K) (x : HeckeModuleOf K L M gen) : (FreeAlgebra.ι L g : RR K L) • x = gen g x := by
  rw [heckeModuleOf_smul_eq_lift, FreeAlgebra.lift_ι_apply]
end

def ev {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (f : LevelHeckeFunctions K →₀ L) (x : M) : M :=
  f.sum fun g c => c • gen g x

structure Good {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (S : Submodule L M) :
    Prop where
  st : ∀ g, ∀ x ∈ S, gen g x ∈ S
  one : ∀ x ∈ S, gen LevelHeckeFunctions.one x = x
  mul : ∀ g₁ g₂, ∀ x ∈ S, gen (LevelHeckeFunctions.mul g₁ g₂) x = gen g₁ (gen g₂ x)

theorem ev_mem {M : Type} [AddCommGroup M] [Module L M] {gen : LevelHeckeFunctions K → Module.End L M} {S : Submodule L M}
    (hS : Good gen S) (f : LevelHeckeFunctions K →₀ L) {x : M} (hx : x ∈ S) : ev gen f x ∈ S :=
  Submodule.finsuppSum_mem _ _ _ _ fun g _ => S.smul_mem _ (hS.st g x hx)

theorem ev_single {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (g : LevelHeckeFunctions K) (c : L)
    (x : M) : ev gen (Finsupp.single g c) x = c • gen g x := by
  simp [ev, Finsupp.sum_single_index]

theorem ev_add {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (f f' : LevelHeckeFunctions K →₀ L)
    (x : M) : ev gen (f + f') x = ev gen f x + ev gen f' x := by
  simp only [ev]
  exact Finsupp.sum_add_index' (fun g => zero_smul L (gen g x)) (fun g c c' => add_smul c c' (gen g x))

theorem ev_sum {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) {α : Type}
    (s : Finset α) (F : α → LevelHeckeFunctions K →₀ L) (x : M) : ev gen (∑ a ∈ s, F a) x = ∑ a ∈ s, ev gen (F a) x := by
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add, ih]

def act {M : Type} [AddCommGroup M] [Module L M] (gen : LevelHeckeFunctions K → Module.End L M) (z : RR K L) : Module.End L M :=
  FreeAlgebra.lift L gen z

theorem repr {M₁ M₂ : Type} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    {gen₁ : LevelHeckeFunctions K → Module.End L M₁} {gen₂ : LevelHeckeFunctions K → Module.End L M₂} {S₁ : Submodule L M₁}
    {S₂ : Submodule L M₂} (h₁ : Good gen₁ S₁) (h₂ : Good gen₂ S₂) (z : RR K L) :
    ∃ f : LevelHeckeFunctions K →₀ L, (∀ x ∈ S₁, act gen₁ z x = ev gen₁ f x) ∧ ∀ x ∈ S₂, act gen₂ z x = ev gen₂ f x := by
  induction z using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨Finsupp.single LevelHeckeFunctions.one c, fun x hx => ?_, fun x hx => ?_⟩
    · rw [ev_single, h₁.one x hx, act, AlgHom.commutes]; rfl
    · rw [ev_single, h₂.one x hx, act, AlgHom.commutes]; rfl
  | grade1 g =>
    refine ⟨Finsupp.single g 1, fun x _ => ?_, fun x _ => ?_⟩ <;>
      rw [ev_single, one_smul, act, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb =>
    obtain ⟨fa, a1, a2⟩ := ha
    obtain ⟨fb, b1, b2⟩ := hb
    let f : LevelHeckeFunctions K →₀ L := ∑ g₁ ∈ fa.support, ∑ g₂ ∈ fb.support,
      Finsupp.single (LevelHeckeFunctions.mul g₁ g₂) (fa g₁ * fb g₂)
    have key : ∀ {M : Type} [AddCommGroup M] [Module L M] {gen : LevelHeckeFunctions K → Module.End L M}
        {S : Submodule L M}, Good gen S → (∀ x ∈ S, act gen a x = ev gen fa x) →
        (∀ x ∈ S, act gen b x = ev gen fb x) → ∀ x ∈ S, act gen (a * b) x = ev gen f x := by
      intro M _ _ gen S hS ea eb x hx
      rw [act, map_mul, Module.End.mul_apply, ← act, ← act, eb x hx, ea _ (ev_mem hS fb hx)]
      simp only [f, ev_sum, ev_single]
      simp only [ev, Finsupp.sum, map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
      rw [hS.mul g₁ g₂ x hx]
    exact ⟨f, key h₁ a1 b1, key h₂ a2 b2⟩
  | add a b ha hb =>
    obtain ⟨fa, a1, a2⟩ := ha
    obtain ⟨fb, b1, b2⟩ := hb
    refine ⟨fa + fb, fun x hx => ?_, fun x hx => ?_⟩
    · rw [ev_add, act, map_add, LinearMap.add_apply, ← act, ← act, a1 x hx, b1 x hx]
    · rw [ev_add, act, map_add, LinearMap.add_apply, ← act, ← act, a2 x hx, b2 x hx]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

variable {Γ : Type} [Group Γ] (K : Subgroup Γ) {L : Type} [Field L] (ι : L ≃+* ℂ)

def FunctionsModuleViaRingEquiv (_ι : L ≃+* ℂ) (Γ : Type) : Type := Γ → ℂ
instance : AddCommGroup (FunctionsModuleViaRingEquiv ι Γ) := inferInstanceAs (AddCommGroup (Γ → ℂ))
instance : Module L (FunctionsModuleViaRingEquiv ι Γ) := Module.compHom (Γ → ℂ) ι.toRingHom
def FunctionsModuleViaRingEquiv.un {ι : L ≃+* ℂ} (x : FunctionsModuleViaRingEquiv ι Γ) : Γ → ℂ := x
theorem cl_smul (c : L) (x : FunctionsModuleViaRingEquiv ι Γ) : (c • x).un = ι c • x.un := rfl
theorem cl_add (x y : FunctionsModuleViaRingEquiv ι Γ) : (x + y).un = x.un + y.un := rfl

def heckeOperatorOnFunctions : LevelHeckeFunctions K → Module.End L (FunctionsModuleViaRingEquiv ι Γ) := fun g =>
  { toFun := fun x => hk K (rt Γ) g.1 x.un
    map_add' := fun x y => map_add (hk K (rt Γ) g.1) x.un y.un
    map_smul' := fun c x => map_smul (hk K (rt Γ) g.1) (ι c) x.un }
theorem heckeOperatorOnFunctions_toFun (g : LevelHeckeFunctions K) (x : FunctionsModuleViaRingEquiv ι Γ) : (heckeOperatorOnFunctions K ι g x).un = hk K (rt Γ) g.1 x.un := rfl

def fixedFunctionSubmodule : Submodule L (FunctionsModuleViaRingEquiv ι Γ) where
  carrier := {x | x.un ∈ subgroupFixedVectors K (rt Γ)}
  add_mem' := fun ha hb => (subgroupFixedVectors K (rt Γ)).add_mem ha hb
  zero_mem' := (subgroupFixedVectors K (rt Γ)).zero_mem
  smul_mem' := fun c _ hx => (subgroupFixedVectors K (rt Γ)).smul_mem (ι c) hx

theorem good_heckeOperatorOnFunctions : Good (heckeOperatorOnFunctions K ι) (fixedFunctionSubmodule K ι) where
  st g x hx := heckeOperator_mem_fixedVectors₃ (ρ := rt Γ) (x := FunctionsModuleViaRingEquiv.un x) g.2 hx
  one x hx := heckeOperator_heckeAlgebraUnit (ρ := rt Γ) (x := FunctionsModuleViaRingEquiv.un x) hx
  mul g₁ g₂ x hx := heckeOperator_conv (ρ := rt Γ) (x := FunctionsModuleViaRingEquiv.un x) g₁.2 g₂.2 hx

abbrev Big : Type := HeckeModuleOf K L (FunctionsModuleViaRingEquiv ι Γ) (heckeOperatorOnFunctions K ι)
def un {K : Subgroup Γ} {ι : L ≃+* ℂ} (x : Big K ι) : Γ → ℂ := x
def mkB (f : Γ → ℂ) : Big K ι := f
@[simp] theorem un_mkB_eq_self (f : Γ → ℂ) : un (mkB K ι f) = f := rfl
theorem underlyingFunction_injective : Function.Injective (un : Big K ι → Γ → ℂ) := fun _ _ h => h
theorem underlyingFunction_add (x y : Big K ι) : un (x + y) = un x + un y := rfl
theorem underlyingFunction_zero : un (0 : Big K ι) = 0 := rfl

theorem big_gen (g : LevelHeckeFunctions K) (x : Big K ι) :
    un ((FreeAlgebra.ι L g : RR K L) • x) = hk K (rt Γ) g.1 (un x) := by
  rw [heckeModuleOf_generator_smul]; rfl

theorem big_alg (c : L) (x : Big K ι) :
    un ((algebraMap L (RR K L) c) • x) = ι c • un x := by
  rw [algebraMap_smul]; rfl

theorem big_act (z : RR K L) (x : Big K ι) : un (z • x) = (act (heckeOperatorOnFunctions K ι) z x : FunctionsModuleViaRingEquiv ι Γ).un := rfl

def heckeStableSubmodule (Y : Submodule ℂ (Γ → ℂ)) (hY : ∀ g : LevelHeckeFunctions K, ∀ x ∈ Y, hk K (rt Γ) g.1 x ∈ Y) :
    Submodule (RR K L) (Big K ι) where
  carrier := {x | un x ∈ Y}
  add_mem' := fun ha hb => Y.add_mem ha hb
  zero_mem' := Y.zero_mem
  smul_mem' := fun z x hx => by
    induction z using FreeAlgebra.induction generalizing x with
    | grade0 c => rw [Set.mem_ofPred_eq, big_alg]; exact Y.smul_mem _ hx
    | grade1 g => rw [Set.mem_ofPred_eq, big_gen]; exact hY g _ hx
    | mul a b ha hb => rw [mul_smul]; exact ha _ (hb _ hx)
    | add a b ha hb => rw [add_smul]; exact Y.add_mem (ha _ hx) (hb _ hx)

variable {K ι}
theorem mem_heckeStableSubmodule {Y : Submodule ℂ (Γ → ℂ)} {hY} {x : Big K ι} : x ∈ heckeStableSubmodule K ι Y hY ↔ un x ∈ Y :=
  Iff.rfl

theorem isSimpleModule_heckeStableSubmodule {Y : Submodule ℂ (Γ → ℂ)} (hY : ∀ g : LevelHeckeFunctions K, ∀ x ∈ Y, hk K (rt Γ) g.1 x ∈ Y)
    (hne : Y ≠ ⊥) (hs : ∀ W ≤ Y, (∀ φ, HFn K φ → ∀ x ∈ W, hk K (rt Γ) φ x ∈ W) → W = ⊥ ∨ W = Y) :
    IsSimpleModule (RR K L) (heckeStableSubmodule K ι Y hY) := by
  have hnt : Nontrivial (heckeStableSubmodule K ι Y hY) := by
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨⟨⟨mkB K ι x, hx⟩, 0, fun h => h0 ?_⟩⟩
    exact congrArg (fun y : heckeStableSubmodule K ι Y hY => un (y : Big K ι)) h
  haveI : Nontrivial (Submodule (RR K L) (heckeStableSubmodule K ι Y hY)) := Submodule.nontrivial_iff _ |>.2 hnt
  refine { eq_bot_or_eq_top := fun N => ?_ }
  let W : Submodule ℂ (Γ → ℂ) :=
    { carrier := {x | ∃ y ∈ N, un (y : Big K ι) = x}
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩; exact ⟨y + y', N.add_mem hy hy', rfl⟩
      zero_mem' := ⟨0, N.zero_mem, rfl⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, rfl⟩
        refine ⟨algebraMap L (RR K L) (ι.symm c) • y, N.smul_mem _ hy, ?_⟩
        change un (algebraMap L (RR K L) (ι.symm c) • (y : Big K ι)) = _
        rw [big_alg, RingEquiv.apply_symm_apply] }
  have hW : W ≤ Y := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hWs : ∀ φ, HFn K φ → ∀ x ∈ W, hk K (rt Γ) φ x ∈ W := by
    rintro φ hφ _ ⟨y, hy, rfl⟩
    refine ⟨(FreeAlgebra.ι L ⟨φ, hφ⟩ : RR K L) • y, N.smul_mem _ hy, ?_⟩
    change un ((FreeAlgebra.ι L ⟨φ, hφ⟩ : RR K L) • (y : Big K ι)) = _
    rw [big_gen]
  rcases hs W hW hWs with h | h
  · left
    refine (Submodule.eq_bot_iff _).2 fun y hy => Subtype.ext (underlyingFunction_injective K ι ?_)
    have : un (y : Big K ι) ∈ W := ⟨y, hy, rfl⟩
    rw [h] at this
    have h2 : un (y : Big K ι) = 0 := (Submodule.mem_bot ℂ).1 this
    exact h2
  · right
    refine (Submodule.eq_top_iff' ).2 fun y => ?_
    have : un (y : Big K ι) ∈ W := by rw [h]; exact y.2
    obtain ⟨y', hy', e⟩ := this
    have : y' = y := Subtype.ext (underlyingFunction_injective K ι e)
    rwa [← this]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {L : Type} [Field L] {ι : L ≃+* ℂ}

theorem un_smul_eq_map_smul (c : L) (x : Big K ι) : un (c • x) = ι c • un x := rfl

def underlyingFunAddHom₂ : Big K ι →+ (Γ → ℂ) where
  toFun := un
  map_zero' := rfl
  map_add' _ _ := rfl

theorem underlyingFunction_sum {α : Type} (s : Finset α) (f : α → Big K ι) : un (∑ a ∈ s, f a) = ∑ a ∈ s, un (f a) :=
  map_sum (underlyingFunAddHom₂ (K := K) (ι := ι)) f s

theorem finiteDimensional_heckeStableSubmodule {Y : Submodule ℂ (Γ → ℂ)} (hY : ∀ g : LevelHeckeFunctions K, ∀ x ∈ Y, hk K (rt Γ) g.1 x ∈ Y)
    [FiniteDimensional ℂ Y] : FiniteDimensional L (heckeStableSubmodule K ι Y hY) := by
  let b := Module.finBasis ℂ Y
  let s : Fin (Module.finrank ℂ Y) → heckeStableSubmodule K ι Y hY := fun i => ⟨mkB K ι (b i : Γ → ℂ), (b i).2⟩
  refine ⟨⟨Finset.univ.image s, top_le_iff.1 fun x _ => ?_⟩⟩
  let x' : Y := ⟨un (x : Big K ι), x.2⟩
  have e : x = ∑ i, ι.symm (b.repr x' i) • s i := by
    apply Subtype.ext
    apply underlyingFunction_injective K ι
    rw [Submodule.coe_sum, underlyingFunction_sum]
    simp only [Submodule.coe_smul_of_tower, un_smul_eq_map_smul, RingEquiv.apply_symm_apply]
    have := congrArg (Subtype.val) (b.sum_repr x')
    rw [Submodule.coe_sum] at this
    simpa [s, x'] using this.symm
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem s (Finset.mem_univ i))))

theorem iso_of {Y Y' : Submodule ℂ (Γ → ℂ)} {hY : ∀ g : LevelHeckeFunctions K, ∀ x ∈ Y, hk K (rt Γ) g.1 x ∈ Y}
    {hY' : ∀ g : LevelHeckeFunctions K, ∀ x ∈ Y', hk K (rt Γ) g.1 x ∈ Y'}
    (e : heckeStableSubmodule K ι Y hY ≃ₗ[RR K L] heckeStableSubmodule K ι Y' hY') :
    ∃ T : ↥Y ≃ₗ[ℂ] ↥Y', ∀ φ, HFn K φ → ∀ x y : ↥Y, (y : Γ → ℂ) = hk K (rt Γ) φ x →
      (T y : Γ → ℂ) = hk K (rt Γ) φ (T x) := by
  let to1 : ↥Y → heckeStableSubmodule K ι Y hY := fun x => ⟨mkB K ι x, x.2⟩
  let to2 : ↥Y' → heckeStableSubmodule K ι Y' hY' := fun x => ⟨mkB K ι x, x.2⟩
  let fr1 : heckeStableSubmodule K ι Y hY → ↥Y := fun y => ⟨un (y : Big K ι), y.2⟩
  let fr2 : heckeStableSubmodule K ι Y' hY' → ↥Y' := fun y => ⟨un (y : Big K ι), y.2⟩
  have sm1 : ∀ (c : ℂ) x, to1 (c • x) = algebraMap L (RR K L) (ι.symm c) • to1 x := fun c x => by
    apply Subtype.ext; apply underlyingFunction_injective K ι
    change c • (x : Γ → ℂ) = un (algebraMap L (RR K L) (ι.symm c) • (to1 x : Big K ι))
    rw [big_alg, RingEquiv.apply_symm_apply]; rfl
  have sm2 : ∀ (c : ℂ) x, to2 (c • x) = algebraMap L (RR K L) (ι.symm c) • to2 x := fun c x => by
    apply Subtype.ext; apply underlyingFunction_injective K ι
    change c • (x : Γ → ℂ) = un (algebraMap L (RR K L) (ι.symm c) • (to2 x : Big K ι))
    rw [big_alg, RingEquiv.apply_symm_apply]; rfl
  have fs1 : ∀ (c : ℂ) y, fr1 (algebraMap L (RR K L) (ι.symm c) • y) = c • fr1 y := fun c y => by
    apply Subtype.ext
    change un (algebraMap L (RR K L) (ι.symm c) • (y : Big K ι)) = c • un (y : Big K ι)
    rw [big_alg, RingEquiv.apply_symm_apply]
  have fs2 : ∀ (c : ℂ) y, fr2 (algebraMap L (RR K L) (ι.symm c) • y) = c • fr2 y := fun c y => by
    apply Subtype.ext
    change un (algebraMap L (RR K L) (ι.symm c) • (y : Big K ι)) = c • un (y : Big K ι)
    rw [big_alg, RingEquiv.apply_symm_apply]
  have r1 : ∀ x, to1 (fr1 x) = x := fun x => rfl
  have r2 : ∀ x, to2 (fr2 x) = x := fun x => rfl
  have l1 : ∀ x, fr1 (to1 x) = x := fun x => rfl
  have l2 : ∀ x, fr2 (to2 x) = x := fun x => rfl
  let T : ↥Y ≃ₗ[ℂ] ↥Y' :=
    { toFun := fun x => fr2 (e (to1 x))
      invFun := fun y => fr1 (e.symm (to2 y))
      map_add' := fun x y => by
        have : to1 (x + y) = to1 x + to1 y := rfl
        rw [this, map_add]; rfl
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [sm1, map_smul, fs2]
      left_inv := fun x => by
        simp only [r2, LinearEquiv.symm_apply_apply, l1]
      right_inv := fun y => by
        simp only [r1, LinearEquiv.apply_symm_apply, l2] }
  refine ⟨T, fun φ hφ x y h => ?_⟩
  have e1 : to1 y = (FreeAlgebra.ι L ⟨φ, hφ⟩ : RR K L) • to1 x := by
    apply Subtype.ext; apply underlyingFunction_injective K ι
    change (y : Γ → ℂ) = un ((FreeAlgebra.ι L ⟨φ, hφ⟩ : RR K L) • (to1 x : Big K ι))
    rw [big_gen]; exact h
  change un ((e (to1 y) : heckeStableSubmodule K ι Y' hY') : Big K ι) = _
  rw [e1, map_smul]
  change un ((FreeAlgebra.ι L ⟨φ, hφ⟩ : RR K L) • ((e (to1 x) : heckeStableSubmodule K ι Y' hY') : Big K ι)) = _
  rw [big_gen]; rfl

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {F L V₀ : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup V₀] [Module F V₀] (R₀ : Γ →* Module.End F V₀)

def heckeOperatorOnFixedVectors (g : LevelHeckeFunctions K) : Module.End F (subgroupFixedVectors K R₀) :=
  (hk K R₀ g.1).restrict fun _ hx => heckeOperator_mem_fixedVectors₃ g.2 hx
@[simp] theorem coe_heckeOperatorOnFixedVectors (g : LevelHeckeFunctions K) (x : subgroupFixedVectors K R₀) : (heckeOperatorOnFixedVectors R₀ g x : V₀) = hk K R₀ g.1 x := rfl

variable (L) in
def genV (g : LevelHeckeFunctions K) : Module.End L (L ⊗[F] subgroupFixedVectors K R₀) := (heckeOperatorOnFixedVectors R₀ g).baseChange L

theorem good_heckeOperator_baseChange : Good (genV (L := L) R₀) (⊤ : Submodule L (L ⊗[F] subgroupFixedVectors K R₀)) where
  st _ _ _ := trivial
  one x _ := by
    have : heckeOperatorOnFixedVectors (K := K) R₀ LevelHeckeFunctions.one = LinearMap.id :=
      LinearMap.ext fun y => Subtype.ext (heckeOperator_heckeAlgebraUnit (ρ := R₀) y.2)
    rw [genV, this, LinearMap.baseChange_id]; rfl
  mul g₁ g₂ x _ := by
    have : heckeOperatorOnFixedVectors (K := K) R₀ (LevelHeckeFunctions.mul g₁ g₂) = heckeOperatorOnFixedVectors R₀ g₁ ∘ₗ heckeOperatorOnFixedVectors R₀ g₂ :=
      LinearMap.ext fun y => Subtype.ext (heckeOperator_conv (ρ := R₀) g₁.2 g₂.2 y.2)
    rw [genV, this, LinearMap.baseChange_comp]; rfl

def CommutesWithGroup (f : Module.End F V₀) : Prop := ∀ a, f * R₀ a = R₀ a * f

variable {R₀}
theorem CommutesWithGroup.fix {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) {x : V₀} (hx : x ∈ subgroupFixedVectors K R₀) : f x ∈ subgroupFixedVectors K R₀ :=
  mem_subgroupFixedVectors₂.2 fun a ha => by
    have := LinearMap.congr_fun (hf a) x
    simp only [Module.End.mul_apply] at this
    rw [← this, mem_subgroupFixedVectors₂.1 hx a ha]

theorem CommutesWithGroup.hk {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) {φ : Γ → ℤ} (hφ : HFn K φ) :
    f * UnitarySimilitudeShimura.hk K R₀ φ = UnitarySimilitudeShimura.hk K R₀ φ * f := by
  rw [hk_eq hφ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hf]

theorem CommutesWithGroup.mul {f f' : Module.End F V₀} (hf : CommutesWithGroup R₀ f) (hf' : CommutesWithGroup R₀ f') : CommutesWithGroup R₀ (f * f') := fun a => by
  rw [mul_assoc, hf', ← mul_assoc, hf, mul_assoc]

theorem CommutesWithGroup.one : CommutesWithGroup R₀ 1 := fun a => by rw [one_mul, mul_one]

theorem CommutesWithGroup.pow {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) (r : ℕ) : CommutesWithGroup R₀ (f ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact CommutesWithGroup.one
  | succ r ih => rw [pow_succ]; exact ih.mul hf

def galoisRestrictFixedVectors (K : Subgroup Γ) {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) : Module.End F (subgroupFixedVectors K R₀) :=
  f.restrict fun _ hx => hf.fix hx
@[simp] theorem coe_galoisRestrictFixedVectors {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) (x : subgroupFixedVectors K R₀) :
    (galoisRestrictFixedVectors K hf x : V₀) = f x := rfl

variable (L) in
def galoisRestrictFixedVectorsBaseChange (K : Subgroup Γ) {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) : Module.End L (L ⊗[F] subgroupFixedVectors K R₀) :=
  (galoisRestrictFixedVectors K hf).baseChange L

theorem galoisRestrictFixedVectorsBaseChange_pow {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) (r : ℕ) :
    galoisRestrictFixedVectorsBaseChange L K hf ^ r = galoisRestrictFixedVectorsBaseChange L K (hf.pow r) := by
  induction r with
  | zero =>
    have : galoisRestrictFixedVectors K (hf.pow 0) = LinearMap.id := LinearMap.ext fun y => Subtype.ext (by simp)
    rw [pow_zero, galoisRestrictFixedVectorsBaseChange, this, LinearMap.baseChange_id]; rfl
  | succ r ih =>
    have : galoisRestrictFixedVectors K (hf.pow (r + 1)) = galoisRestrictFixedVectors K (hf.pow r) ∘ₗ galoisRestrictFixedVectors K hf :=
      LinearMap.ext fun y => Subtype.ext (by simp [pow_succ])
    rw [pow_succ, ih, galoisRestrictFixedVectorsBaseChange, galoisRestrictFixedVectorsBaseChange, galoisRestrictFixedVectorsBaseChange, this, LinearMap.baseChange_comp]; rfl

theorem gen_gal_comm {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) (g : LevelHeckeFunctions K) :
    genV L R₀ g * galoisRestrictFixedVectorsBaseChange L K hf = galoisRestrictFixedVectorsBaseChange L K hf * genV L R₀ g := by
  have : heckeOperatorOnFixedVectors R₀ g ∘ₗ galoisRestrictFixedVectors K hf = galoisRestrictFixedVectors K hf ∘ₗ heckeOperatorOnFixedVectors R₀ g :=
    LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun (hf.hk g.2) y.1).symm
  have h2 := congrArg (LinearMap.baseChange L) this
  rwa [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2

theorem act_comm {M : Type} [AddCommGroup M] [Module L M] {gen : LevelHeckeFunctions K → Module.End L M} {G : Module.End L M}
    (h : ∀ g, gen g * G = G * gen g) (z : RR K L) : act gen z * G = G * act gen z := by
  induction z using FreeAlgebra.induction with
  | grade0 c => simp only [act, AlgHom.commutes]; exact Algebra.commutes c G
  | grade1 g => simp only [act, FreeAlgebra.lift_ι_apply]; exact h g
  | mul a b ha hb =>
    simp only [act, map_mul] at ha hb ⊢
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb =>
    simp only [act, map_add] at ha hb ⊢
    rw [add_mul, mul_add, ha, hb]

theorem trV {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) (g : LevelHeckeFunctions K) [FiniteDimensional F (subgroupFixedVectors K R₀)] :
    LinearMap.trace L _ (genV L R₀ g * galoisRestrictFixedVectorsBaseChange L K hf) =
      algebraMap F L (trOn (subgroupFixedVectors K R₀) (UnitarySimilitudeShimura.hk K R₀ g.1 * f)) := by
  have h : ∀ x ∈ subgroupFixedVectors K R₀, (UnitarySimilitudeShimura.hk K R₀ g.1 * f) x ∈ subgroupFixedVectors K R₀ := fun x hx => heckeOperator_mem_fixedVectors₃ g.2 (hf.fix hx)
  have e : (UnitarySimilitudeShimura.hk K R₀ g.1 * f).restrict h = heckeOperatorOnFixedVectors R₀ g ∘ₗ galoisRestrictFixedVectors K hf :=
    LinearMap.ext fun y => rfl
  rw [trOn_eq h, e, ← LinearMap.trace_baseChange, LinearMap.baseChange_comp]; rfl

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

theorem scalar_of_comm {Γ : Type} [Group Γ] {K : Subgroup Γ} {Y : Submodule ℂ (Γ → ℂ)} [FiniteDimensional ℂ Y]
    (hne : Y ≠ ⊥) (hY : ∀ φ, HFn K φ → ∀ x ∈ Y, hk K (rt Γ) φ x ∈ Y)
    (hs : ∀ W ≤ Y, (∀ φ, HFn K φ → ∀ x ∈ W, hk K (rt Γ) φ x ∈ W) → W = ⊥ ∨ W = Y)
    (T : Module.End ℂ (Γ → ℂ)) (hT : ∀ x ∈ Y, T x ∈ Y)
    (hc : ∀ φ, HFn K φ → ∀ x ∈ Y, T (hk K (rt Γ) φ x) = hk K (rt Γ) φ (T x)) :
    ∃ t : ℂ, ∀ x ∈ Y, T x = t • x := by
  haveI : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue (T.restrict hT)
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  refine ⟨t, ?_⟩
  let W : Submodule ℂ (Γ → ℂ) := Y ⊓ LinearMap.ker (T - t • 1)
  have hW : W ≤ Y := inf_le_left
  have hmem : ∀ x, x ∈ W ↔ x ∈ Y ∧ T x = t • x := fun x => by
    simp [W, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
  have hWs : ∀ φ, HFn K φ → ∀ x ∈ W, hk K (rt Γ) φ x ∈ W := fun φ hφ x hx => by
    rw [hmem] at hx ⊢
    exact ⟨hY φ hφ x hx.1, by rw [hc φ hφ x hx.1, hx.2, map_smul]⟩
  rcases hs W hW hWs with h | h
  · exfalso
    have hvW : (v : Γ → ℂ) ∈ W := (hmem _).2 ⟨v.2, by
      have := congrArg Subtype.val hv.apply_eq_smul
      simpa using this⟩
    rw [h] at hvW
    exact hv.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 hvW))
  · intro x hx
    rw [← h] at hx
    exact ((hmem x).1 hx).2

theorem exists_roots (p : ℂ[X]) (hp : p.Monic) {N : ℕ} (hd : p.natDegree = N) :
    ∃ α : Fin N → ℂ, p = ∏ i, (X - C (α i)) := by
  have h1 : p = (p.roots.map fun a => X - C a).prod := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  have hc : p.roots.card = N := by
    rw [← hd]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨p.roots.toList, by simp⟩
  have hll : l.length = N := by rw [← hc, ← hl]; simp
  subst hll
  refine ⟨fun i => l.get i, ?_⟩
  conv_lhs => rw [h1, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]
  have : ∏ i : Fin l.length, (X - C (l.get i)) = (List.ofFn fun i => X - C (l.get i)).prod :=
    (List.prod_ofFn).symm
  rw [this]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

theorem hpoly_monic {N q : ℕ} {t : ℕ → ℂ} (h0 : t 0 = 1) :
    (hpoly N q t).Monic ∧ (hpoly N q t).natDegree = N := by
  have e : hpoly N q t = X ^ N + ∑ j ∈ Finset.range N,
      monomial (N - (j + 1)) ((-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1) * (j + 1 - 1) / 2) * t (j + 1)) := by
    rw [hpoly, Finset.sum_range_succ', add_comm]
    simp [h0, X_pow_eq_monomial]
  have hdeg : (∑ j ∈ Finset.range N, monomial (N - (j + 1))
      ((-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1) * (j + 1 - 1) / 2) * t (j + 1))).degree < (N : WithBot ℕ) := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_monomial, if_neg]
    have := Finset.mem_range.1 hj; omega
  rw [e]
  refine ⟨monic_X_pow_add hdeg, natDegree_eq_of_degree_eq_some ?_⟩
  rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open Module

section tr
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem trOn_congr {U : Submodule ℂ V} {f g : End ℂ V} (h : ∀ x ∈ U, f x = g x) : trOn U f = trOn U g := by
  unfold trOn
  by_cases hf : ∀ x ∈ U, f x ∈ U
  · have hg : ∀ x ∈ U, g x ∈ U := fun x hx => h x hx ▸ hf x hx
    rw [dif_pos hf, dif_pos hg]
    congr 1
    exact LinearMap.ext fun x => Subtype.ext (h x x.2)
  · have hg : ¬ ∀ x ∈ U, g x ∈ U := fun hg => hf fun x hx => (h x hx).symm ▸ hg x hx
    rw [dif_neg hf, dif_neg hg]

theorem trOn_smul {U : Submodule ℂ V} {f : End ℂ V} (hf : ∀ x ∈ U, f x ∈ U) (t : ℂ) :
    trOn U (t • f) = t * trOn U f := by
  have h := D.trOn_sum (R := ℂ) {()} (U := U) (fun _ => t) (fun _ => f) (fun _ => hf)
  simpa using h

theorem trOn_map (ι : V →ₗ[ℂ] W) (hι : Function.Injective ι) (S : Submodule ℂ V) {f : End ℂ V}
    {g : End ℂ W} (hf : ∀ x ∈ S, f x ∈ S) (hg : ∀ x ∈ S, g (ι x) = ι (f x)) :
    trOn (S.map ι) g = trOn S f := by
  have h' : ∀ x ∈ S.map ι, g x ∈ S.map ι := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f y, hf y hy, (hg y hy).symm⟩
  rw [D.trOn_eq h', D.trOn_eq hf]
  set e := Submodule.equivMapOfInjective ι hι S
  have : g.restrict h' = e.conj (f.restrict hf) := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := e.surjective z
    refine Subtype.ext ?_
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.restrict_apply]
    simp only [e, Submodule.coe_equivMapOfInjective_apply]
    exact hg y y.2
  rw [this, LinearMap.trace_conj']

theorem trOn_top (f : End ℂ V) : trOn (⊤ : Submodule ℂ V) f = LinearMap.trace ℂ V f := by
  have h : ∀ x ∈ (⊤ : Submodule ℂ V), f x ∈ (⊤ : Submodule ℂ V) := fun _ _ => trivial
  rw [D.trOn_eq h]
  have e := LinearMap.trace_conj' (f.restrict h) (LinearEquiv.ofTop (⊤ : Submodule ℂ V) rfl)
  rw [← e]
  congr 1
end tr

section fit
variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

theorem range_st {u g : End ℂ M} (h : Commute g u) (k : ℕ) {x : M} (hx : x ∈ LinearMap.range (u ^ k)) :
    g x ∈ LinearMap.range (u ^ k) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨g y, by show (u ^ k * g) y = (g * u ^ k) y; rw [(h.pow_right k).eq]⟩

theorem ker_st {u g : End ℂ M} (h : Commute g u) (k : ℕ) {x : M} (hx : x ∈ LinearMap.ker (u ^ k)) :
    g x ∈ LinearMap.ker (u ^ k) := by
  rw [LinearMap.mem_ker] at hx ⊢
  show (u ^ k * g) x = 0
  rw [← (h.pow_right k).eq, Module.End.mul_apply, hx, map_zero]

theorem fitting_trace_eq_trace_on_invertible_part (u f b : End ℂ M) (t : ℂ) (r : ℕ) (hfu : Commute f u) (hbu : Commute b u) (hbf : Commute b f)
    (hnil : ∀ x (k : ℕ), (u ^ k) x = 0 → (f ^ k) x = 0)
    (heq : ∀ z, ∃ s : ℕ, (u ^ s) (f z - t • (u ^ r) z) = 0) :
    LinearMap.trace ℂ M (f * b) = t * trOn (⨅ k : ℕ, LinearMap.range (u ^ k)) (b * u ^ r) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (u.eventually_isCompl_ker_pow_range_pow.and
    (u.eventually_iInf_range_pow_eq.and u.eventually_iSup_ker_pow_eq))
  obtain ⟨hc, hR, hZ⟩ := hn n le_rfl
  rw [hR]
  set Z := LinearMap.ker (u ^ n)
  set R := LinearMap.range (u ^ n)
  have hfb : Commute (f * b) u := hfu.mul_left hbu
  have sZ : ∀ x ∈ Z, (f * b) x ∈ Z := fun x hx => ker_st hfb n hx
  have sR : ∀ x ∈ R, (f * b) x ∈ R := fun x hx => range_st hfb n hx
  have tZ : trOn Z (f * b) = 0 := by
    rw [D.trOn_eq sZ]
    refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, LinearMap.ext fun x => Subtype.ext ?_⟩).eq_zero
    have hp : ∀ j (y : Z), (((f * b).restrict sZ ^ j) y : M) = ((f * b) ^ j) y := by
      intro j; induction j with
      | zero => intro y; rfl
      | succ j ih => intro y; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]; rfl
    rw [hp, (hbf.symm.mul_pow n), Module.End.mul_apply]
    have hb : (b ^ n) x ∈ Z := ker_st (hbu.pow_left n) n x.2
    exact hnil _ n hb
  have hRe : ∀ z ∈ R, f z = t • (u ^ r) z := by
    intro z hz
    obtain ⟨s, hs⟩ := heq z
    have h1 : f z - t • (u ^ r) z ∈ R :=
      R.sub_mem (range_st hfu n hz) (R.smul_mem t (range_st (Commute.pow_left (Commute.refl u) r) n hz))
    have h2 : f z - t • (u ^ r) z ∈ Z := by
      rw [← hZ]; exact Submodule.mem_iSup_of_mem s hs
    have := hc.disjoint.le_bot ⟨h2, h1⟩
    rw [Submodule.mem_bot, sub_eq_zero] at this
    exact this
  have tR : trOn R (f * b) = t * trOn R (b * u ^ r) := by
    rw [← trOn_smul (fun x hx => range_st (hbu.mul_left (Commute.pow_left (Commute.refl u) r).symm.symm) n hx)]
    refine trOn_congr fun x hx => ?_
    rw [Module.End.mul_apply, hRe _ (range_st hbu n hx), LinearMap.smul_apply]
    congr 1
    show (u ^ r * b) x = (b * u ^ r) x
    rw [← (hbu.pow_right r).eq]
  have hind : iSupIndep ![Z, R] := (iSupIndep_pair (by decide : (0 : Fin 2) ≠ 1)
    (fun k => by fin_cases k <;> simp)).2 hc.disjoint
  have hs := D.trOn_iSup (R := ℂ) ![Z, R] hind (f := f * b) (fun j x hx => by
    fin_cases j
    · exact sZ x hx
    · exact sR x hx)
  have htop : (⨆ j, ![Z, R] j) = ⊤ := by
    exact eq_top_iff.2 (hc.sup_eq_top ▸ sup_le (le_iSup (fun j => ![Z, R] j) 0) (le_iSup (fun j => ![Z, R] j) 1))
  rw [htop, trOn_top, Fin.sum_univ_two] at hs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  rw [hs, tZ, tR, zero_add]
end fit
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem coe_restrict_pow_apply {Y : Submodule ℂ V} {U : End ℂ V} (sU : ∀ x ∈ Y, U x ∈ Y) (k : ℕ) (y : Y) :
    (((U.restrict sU) ^ k) y : V) = (U ^ k) y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem map_iInf_range {Y : Submodule ℂ V} {U : End ℂ V} (sU : ∀ x ∈ Y, U x ∈ Y) :
    (⨅ k : ℕ, LinearMap.range ((U.restrict sU) ^ k)).map Y.subtype = ⨅ k : ℕ, Y.map (U ^ k) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_iInf, LinearMap.mem_range, Submodule.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    obtain ⟨z, hz⟩ := hy k
    exact ⟨z, z.2, by rw [← hz, coe_restrict_pow_apply]⟩
  · intro h
    obtain ⟨z0, hz0, e0⟩ := h 0
    have hx : x ∈ Y := by rw [← e0]; simpa using hz0
    refine ⟨⟨x, hx⟩, fun k => ?_, rfl⟩
    obtain ⟨z, hz, e⟩ := h k
    exact ⟨⟨z, hz⟩, Subtype.ext (by rw [coe_restrict_pow_apply]; exact e)⟩

theorem trace_eq_fitting_part (Y : Submodule ℂ V) [FiniteDimensional ℂ Y] (U f b : End ℂ V) (t : ℂ) (r : ℕ)
    (sU : ∀ x ∈ Y, U x ∈ Y) (sf : ∀ x ∈ Y, f x ∈ Y) (sb : ∀ x ∈ Y, b x ∈ Y)
    (cfu : ∀ x ∈ Y, f (U x) = U (f x)) (cbu : ∀ x ∈ Y, b (U x) = U (b x)) (cbf : ∀ x ∈ Y, b (f x) = f (b x))
    (hnil : ∀ x ∈ Y, ∀ k : ℕ, (U ^ k) x = 0 → (f ^ k) x = 0)
    (heq : ∀ z ∈ Y, ∃ s : ℕ, (U ^ s) (f z - t • (U ^ r) z) = 0) :
    trOn Y (f * b) = t * trOn (⨅ k : ℕ, Y.map (U ^ k)) (b * U ^ r) := by
  set u := U.restrict sU
  set f' := f.restrict sf
  set b' := b.restrict sb
  have cb : Commute b' u := LinearMap.ext fun x => Subtype.ext (cbu x x.2)
  have h1 := fitting_trace_eq_trace_on_invertible_part u f' b' t r (LinearMap.ext fun x => Subtype.ext (cfu x x.2)) cb (LinearMap.ext fun x => Subtype.ext (cbf x x.2))
    (fun x k hx => Subtype.ext (by
      rw [coe_restrict_pow_apply]
      have := hnil x x.2 k (by have := congrArg Subtype.val hx; rwa [coe_restrict_pow_apply] at this)
      exact this))
    (fun z => by
      obtain ⟨s, hs⟩ := heq z z.2
      refine ⟨s, Subtype.ext ?_⟩
      rw [coe_restrict_pow_apply]
      simp only [Submodule.coe_sub, Submodule.coe_smul, LinearMap.restrict_apply, coe_restrict_pow_apply, u, f']
      exact hs)
  have sfb : ∀ x ∈ Y, (f * b) x ∈ Y := fun x hx => sf _ (sb x hx)
  rw [D.trOn_eq sfb]
  have e1 : (f * b).restrict sfb = f' * b' := LinearMap.ext fun x => rfl
  rw [e1, h1, ← map_iInf_range sU]
  congr 1
  have sS : ∀ x ∈ (⨅ k : ℕ, LinearMap.range (u ^ k)), (b' * u ^ r) x ∈ (⨅ k : ℕ, LinearMap.range (u ^ k)) :=
    fun x hx => (Submodule.mem_iInf _).2 fun k =>
      range_st (cb.mul_left (Commute.pow_left (Commute.refl u) r)) k ((Submodule.mem_iInf _).1 hx k)
  refine (trOn_map Y.subtype Y.injective_subtype _ sS (fun x _ => ?_)).symm
  show b ((U ^ r) x) = b ((u ^ r) x : V)
  rw [coe_restrict_pow_apply]
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

theorem rightTranslation_apply₇ {Γ : Type} [Group Γ] (a : Γ) (f : Γ → ℂ) (x : Γ) : rt Γ a f x = f (x * a) := rfl

theorem automorphicForm_fd {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} (X : Finset Γ)
    (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) : FiniteDimensional ℂ (DoubleCosetFunctions K Δ) := by
  let φ : (DoubleCosetFunctions K Δ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f a => (f : Γ → ℂ) a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective φ fun f f' h => Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX x
  have key : ∀ f : DoubleCosetFunctions K Δ, (f : Γ → ℂ) (γ * a * b) = (f : Γ → ℂ) a := fun f => by
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 f.2
    have e1 := congrFun (mem_subgroupFixedVectors₂.1 h1 b hb) (γ * a)
    rw [rightTranslation_apply₇] at e1
    rw [e1, h2 γ hγ a]
  rw [key, key]
  exact congrFun h ⟨a, ha⟩

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem heckeIndicator_zero_eq_heckeAlgebraUnit : HeckeIndicator₂ w N 0 = heckeAlgebraUnit (KOs w N) := by
  funext g
  obtain ⟨u, hu⟩ := w.valuation_exists_uniformizer E
  have hv : Valued.v (u : Ew E w) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    simpa using hu
  have hd : Matrix.diagonal (fun i : Fin N => if i.val < 0 then (u : Ew E w) else 1) = 1 := by
    simp
  have h1 : g ∈ HeckeDoubleCoset₂ w N 0 ↔ g ∈ KOs w N := by
    constructor
    · rintro ⟨a, ha, b, hb, ϖ, _, e⟩
      have hd' : Matrix.diagonal (fun i : Fin N => if i.val < 0 then ϖ else 1) = 1 := by simp
      rw [hd', Matrix.mul_one] at e
      have : g = a * b := Units.ext (by rw [e]; rfl)
      rw [this]
      exact mul_mem ((LocalHeckeLift.mem_kos _).2 ha) ((LocalHeckeLift.mem_kos _).2 hb)
    · intro h
      refine ⟨g, (LocalHeckeLift.mem_kos _).1 h, 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), u, hv, ?_⟩
      rw [hd]; simp
  simp only [HeckeIndicator₂, heckeAlgebraUnit, Set.indicator, h1]
  rfl

theorem hk_Tj_zero_apply_of_fixed {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V} {y : V}
    (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) : hk (KOs w N) ρ (HeckeIndicator₂ w N 0) y = y := by
  rw [heckeIndicator_zero_eq_heckeAlgebraUnit, heckeOperator_heckeAlgebraUnit hy]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}

theorem const_irr {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (h : ConstU P) : IsIrreducibleSmoothSubrep (UnitarySimilitudeGroupType B C) P :=
  ⟨fun f hf => by
    obtain ⟨K', ho, hm⟩ := h.1 f hf
    exact ⟨K', ho, (Submodule.mem_inf.1 hm).1⟩, h.2.1, h.2.2.1, h.2.2.2⟩

theorem inf_fixK_le_AF {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (h : ConstU P) (K : Subgroup (UnitarySimilitudeGroupType B C)) :
    P ⊓ subgroupFixedVectors K (rt _) ≤ DoubleCosetFunctions K (Del B C) := fun y hy => by
  obtain ⟨K', _, hm⟩ := h.1 y hy.1
  exact Submodule.mem_inf.2 ⟨hy.2, (Submodule.mem_inf.1 hm).2⟩

theorem heckeOperator_mem_inf_fixedVectors {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (h : ConstU P) (K : Subgroup (UnitarySimilitudeGroupType B C)) :
    ∀ φ, HFn K φ → ∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) φ x ∈ P ⊓ subgroupFixedVectors K (rt _) := fun _ hφ _ hx =>
  ⟨hk_mem hφ h.2.2.1 hx.1, heckeOperator_mem_fixedVectors₃ hφ hx.2⟩

theorem eig_const [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
    {a : GLw w N →* UnitarySimilitudeGroupType B C} (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥)
    (hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C))) :
    ∃ α : Fin N → ℂ, ∀ y ∈ P ⊓ subgroupFixedVectors K (rt _), EigV w N ((rt _).comp a) y α := by
  haveI : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K (rt _)) := Submodule.finiteDimensional_of_le (inf_fixK_le_AF hP K)
  obtain ⟨h1, h2, h3⟩ := sphericalHeckeActionAtPlace_holds k E₀ B N C K w ψ a (UnitarySimilitudeGroupType B C → ℂ) (rt _) ho hc hG hI hcm
  have hs := (stSimple (UnitarySimilitudeGroupType B C) K P P ho hc (const_irr hP) (const_irr hP)).1
  have hY := heckeOperator_mem_inf_fixedVectors hP K
  have hT : ∀ j, ∃ t : ℂ, ∀ x ∈ P ⊓ subgroupFixedVectors K (rt _),
      hk K (rt _) (upW K ψ (HeckeIndicator₂ w N j)) x = t • x := fun j =>
    scalar_of_comm hne hY hs _ (hY _ (h2 _ (h1 j)).1) (fun φ hφ x hx => h3 j φ hφ x hx.2)
  choose t ht using hT
  have aK := (LocalHeckeLift.splitting_of_goodAt₂ hG hI hcm).aK
  obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfix : ∀ y ∈ P ⊓ subgroupFixedVectors K (rt _), y ∈ subgroupFixedVectors (KOs w N) ((rt _).comp a) := fun y hy =>
    mem_subgroupFixedVectors₂.2 fun g hg => mem_subgroupFixedVectors₂.1 hy.2 _ (aK g hg)
  have hrel : ∀ j, ∀ y ∈ P ⊓ subgroupFixedVectors K (rt _), hk (KOs w N) ((rt _).comp a) (HeckeIndicator₂ w N j) y = t j • y :=
    fun j y hy => by rw [← (h2 _ (h1 j)).2 y hy.2, ht j y hy]
  have t0 : t 0 = 1 := by
    have e := hrel 0 y₀ hy₀
    rw [hk_Tj_zero_apply_of_fixed (hfix y₀ hy₀)] at e
    have e2 : (t 0 - 1) • y₀ = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    rcases smul_eq_zero.1 e2 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy₀0
  obtain ⟨hm, hd⟩ := hpoly_monic (q := qw w) (N := N) t0
  obtain ⟨α, hα⟩ := exists_roots _ hm hd
  exact ⟨α, fun y hy => ⟨hfix y hy, t, fun j _ => hrel j y hy, hα⟩⟩

theorem D_scalar [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
    {a : GLw w N →* UnitarySimilitudeGroupType B C} (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥)
    (hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C))) (hgen : HasGenericSplitParameters N P) (hw : conjPlace k w ≠ w)
    {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ y ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) (upW K ψ D) y = lam • y := by
  obtain ⟨α, hα⟩ := eig_const ho hc hG hI hcm hP hne hfd
  obtain ⟨h1, h2, h3⟩ := sphericalHeckeActionAtPlace_holds k E₀ B N C K w ψ a (UnitarySimilitudeGroupType B C → ℂ) (rt _) ho hc hG hI hcm
  obtain ⟨c, c0, hce⟩ := hD.eig
  obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hg := hgen w ψ a y₀ α hw hI hy₀.1 hy₀0 (hα y₀ hy₀)
  refine ⟨c * ∏ i, ∏ j, ((qw w : ℂ) * α i - α j), mul_ne_zero c0
    (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_), fun y hy => ?_⟩
  · exact sub_ne_zero.2 (hg i j).symm
  · rw [(h2 D hD.hf).2 y hy.2]
    exact hce _ _ y α (hα y hy)

theorem central_scalar {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) {c : UnitarySimilitudeGroupType B C}
    (hc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {y : UnitarySimilitudeGroupType B C → ℂ} (hy : y ∈ P) (h0 : y ≠ 0) {z : ℂ}
    (h : rt _ c y = z • y) : ∀ f ∈ P, rt _ c f = z • f := by
  let W : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ) := P ⊓ LinearMap.ker (rt _ c - z • 1)
  have hmem : ∀ x, x ∈ W ↔ x ∈ P ∧ rt _ c x = z • x := fun x => by
    simp [W, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
  have hinv : ∀ g, ∀ f ∈ W, rt _ g f ∈ W := fun g f hf => by
    rw [hmem] at hf ⊢
    refine ⟨hP.2.2.1 g f hf.1, ?_⟩
    have e : rt (UnitarySimilitudeGroupType B C) c * rt _ g = rt _ g * rt _ c := by
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hc g).symm]
    have := LinearMap.congr_fun e f
    simp only [Module.End.mul_apply] at this
    rw [this, hf.2, map_smul]
  rcases hP.2.2.2 W inf_le_left hinv with e | e
  · exfalso
    have : y ∈ W := (hmem y).2 ⟨hy, h⟩
    rw [e] at this
    exact h0 ((Submodule.mem_bot ℂ).1 this)
  · intro f hf
    rw [← e] at hf
    exact ((hmem f).1 hf).2

theorem isOppositeCentral_pow {E₀ : Fld} {w : Pl k} {a : ℚ} {c : UnitarySimilitudeGroupType B C} (h : IsOppositeCentral E₀ w a c) (r : ℕ) :
    IsOppositeCentral E₀ w (a ^ r) (c ^ r) := by
  obtain ⟨z, e, hz⟩ := h
  refine ⟨z ^ r, ?_, fun u => ?_⟩
  · have : ((c ^ r).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val ^ r := by simp
    rw [this, e, Algebra.TensorProduct.tmul_pow, one_pow]
  · have : (z ^ r) u = (z u) ^ r := map_pow (DefiniteUnitaryGroup.ev (E := k) u) z r
    rw [this, hz u]
    split_ifs <;> simp

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem pack_cg (X : Pack T E₀ l) (i : ℕ) {g : G} (hg : g ∈ Gal k) : CommutesWithGroup (X.R i) (X.ρ i g) :=
  X.comm i g hg

theorem ti (hB1 : FixedPointsReduceToOrdinary) (hB2 : OrdinaryFixedPointsDefiniteComparison) (hCN : ParahoricToSphericalLevelPos) (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    (hyp : Hyp k E₀ B N C S) (hsm : T.sm K) {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ)
    (v : Over k w) (hsp : SplitE E₀ w) (hG : GoodAt E₀ K ψ) (hl : (l : Zb) ∉ v.P) {σ : G}
    (hσ : IsFrob k v.P σ) {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) {Ψ : UnitarySimilitudeGroupType B C → ℤ} (hΨ : HFn K Ψ)
    (hvan : ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i), hk K (X.R i) Ψ x = 0)
    {n : ℕ} (Pj : Fin n → Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (hPj : ∀ j, ConstU (Pj j))
    (hind : iSupIndep fun j => Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _))
    (hAF : DoubleCosetFunctions (LineStabiliser K ψ) (Del B C) = ⨆ j, Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _))
    [∀ j, FiniteDimensional ℂ ↥(Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _))]
    (a : GLw w N →* UnitarySimilitudeGroupType B C) (hI : IsInc ψ a) (Sj : Fin n → ℕ → ℂ)
    (hS : ∀ j, Pj j ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ∃ y α, y ∈ Pj j ∧ y ≠ 0 ∧ EigV w N ((rt _).comp a) y α ∧
      ∀ r, Sj j r = ∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r) :
    ∀ᶠ r in atTop, ∀ u c, IsUOperatorElement ψ E₀ r u c → ∃ n₀ : ℤ,
      trOn (subgroupFixedVectors K (X.R (N - 1))) (hk K (X.R (N - 1)) (conv K Ψ (upW K ψ D)) * X.ρ (N - 1) (σ⁻¹ ^ r)) =
        (n₀ : ℚ_[l]) ∧
      (n₀ : ℂ) = ∑ j, if Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥ then 0 else
        Sj j r * trOn (Pj j ⊓ subgroupFixedVectors K (rt _)) (hk K (rt _) (conv K Ψ (upW K ψ D)) * rt _ c) := by
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  obtain ⟨b1, b2, b3, b4⟩ := hB1 k E₀ B N C S I T K w ψ M v hyp hsm hsp hG
  obtain ⟨hU, hKill⟩ := b1 D hD.hf
  have hΦ := (b2 Ψ _ hΨ hU).1
  have hKΦ := (b2 Ψ _ hΨ hU).2 (hKill hD.kill)
  have hlef := X.towerLefschetz K w ψ M v _ σ hsm hl hΦ hσ
  have hgr : ∀ r, σ⁻¹ ^ r ∈ Gal k := fun r => pow_mem (inv_mem hσ.1) r
  filter_upwards [hlef, (b4 _ hΦ).2, eventually_gt_atTop 0] with r h1 h2 h3 u c hu
  obtain ⟨F, hF⟩ := h2 u c hu
  refine ⟨M.ordinaryFixedPointCount v fun m => ct K ψ (conv K Ψ (upW K ψ D)) (m * u⁻¹), ?_, ?_⟩
  · rw [← (b4 _ hΦ).1 hKΦ r u c hu, ← h1]
    rw [Finset.sum_eq_single (N - 1)]
    · have : Even (N - 1) := by
        obtain ⟨m, hm⟩ := hyp.odd
        exact ⟨m, by omega⟩
      rw [this.neg_one_pow, one_mul]
    · intro i _ hi
      rw [trOn_zero' fun x hx => ?_, mul_zero]
      have hx' := (pack_cg X i (hgr r)).fix hx
      rw [Module.End.mul_apply, heckeOperator_conv hΨ hU hx']
      exact hvan i hi _ (heckeOperator_mem_fixedVectors₃ hU hx')
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [hB2 k E₀ B N C S I T K w ψ M v hyp hsm hsp hG _ F hF, hAF,
      trOn_iSup _ hind fun j x hx => ⟨hk_mem hF.hF (hPj j).2.2.1 hx.1, heckeOperator_mem_fixedVectors₃ hF.hF hx.2⟩]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hCN k E₀ B N C S K w ψ (Pj j) D Ψ r u c F hyp ho hc hsp hG (hPj j) hD hΨ h3 hu hF
    by_cases h0 : Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥
    · rw [if_pos h0]; exact h.1 h0
    · rw [if_neg h0]
      obtain ⟨y, α, hy, hy0, hE, hs⟩ := hS j h0
      rw [hs r]
      exact h.2 a y α hI hy hy0 hE

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem kos_inv {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} {D : GLw w N → ℤ}
    (h : HFn (KOs w N) D) : HFn (KOs w N) fun g => D g⁻¹ :=
  heckeFunction_comp_inv₃ (by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open) (by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact) h

theorem localLift_comp_inv {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) (D : GLw w N → ℤ) :
    (fun δ => upW K ψ D δ⁻¹) = upW K ψ fun g => D g⁻¹ := by
  funext δ
  rw [LocalHeckeLift.localLift_eq_lift hI, LocalHeckeLift.localLift_eq_lift hI]
  exact up_inv (LocalHeckeLift.splitting_of_goodAt₂ hG hI hcm) D δ

theorem heckeOperator_conv_localLift_conv_eq_zero [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] (hB1 : FixedPointsReduceToOrdinary) (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    (hyp : Hyp k E₀ B N C S) (hsm : T.sm K) {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ)
    (v : Over k w) (hsp : SplitE E₀ w) (hG : GoodAt E₀ K ψ) (hl : (l : Zb) ∉ v.P) (hA : M.Aff)
    {a : GLw w N →* UnitarySimilitudeGroupType B C} (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) {g : UnitarySimilitudeGroupType B C → ℤ} (hg : HFn K g) :
    ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i),
      hk K (X.R i) (conv K (upW K ψ D) (conv K g (upW K ψ D))) x = 0 := by
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  obtain ⟨b1, b2, -, -⟩ := hB1 k E₀ B N C S I T K w ψ M v hyp hsm hsp hG
  obtain ⟨hU, hKill⟩ := b1 D hD.hf
  obtain ⟨hU', hKill'⟩ := b1 _ (kos_inv hD.hf)
  have h1 := (b2 g _ hg hU)
  have h2 := (b2 _ _ hU h1.1)
  have e : (fun x => conv K (upW K ψ D) (conv K g (upW K ψ D)) x⁻¹) =
      conv K (fun x => conv K g (upW K ψ D) x⁻¹) (fun x => upW K ψ D x⁻¹) := by
    funext x; exact conv_inv hU h1.1 x
  have hk' : M.Kills v fun x => conv K (upW K ψ D) (conv K g (upW K ψ D)) x⁻¹ := by
    rw [e, localLift_comp_inv hG hI hcm D]
    exact (b2 _ _ (heckeFunction_comp_inv₃ ho hc h1.1) hU').2 (hKill' hD.kill')
  exact X.conc K w ψ M v _ hsm hl hA h2.1 (h2.2 (h1.2 (hKill hD.kill))) hk'

end UnitarySimilitudeShimura.D
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {E : Type} [Field E] [NumberField E]
  {w : Pl E} {N : ℕ} [NeZero N] {p : Γ →* GLw w N} {a : GLw w N →* Γ}

def KernelLevelFixedVectors (p : Γ →* GLw w N) (K : Subgroup Γ) (P : Submodule ℂ (Γ → ℂ)) : Submodule ℂ (Γ → ℂ) :=
  P ⊓ subgroupFixedVectors (K ⊓ p.ker) (rt Γ)

theorem rt_comp_mem_Qs (S : IsCommutingSplitting p a) {K : Subgroup Γ} {P : Submodule ℂ (Γ → ℂ)} (hP : ∀ g, ∀ f ∈ P, rt Γ g f ∈ P) :
    ∀ g, ∀ x ∈ KernelLevelFixedVectors p K P, ((rt Γ).comp a) g x ∈ KernelLevelFixedVectors p K P := by
  rintro g x ⟨hx1, hx2⟩
  refine ⟨hP _ _ hx1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => ?_⟩
  simp only [MonoidHom.comp_apply]
  rw [← Module.End.mul_apply, ← map_mul, ← (S.comm g l hl.2).eq, map_mul, Module.End.mul_apply,
    Hk.mem_subgroupFixedVectors₂.1 hx2 l hl]

def kernelFixedVectorsRep (S : IsCommutingSplitting p a) (K : Subgroup Γ) {P : Submodule ℂ (Γ → ℂ)} (hP : ∀ g, ∀ f ∈ P, rt Γ g f ∈ P) :
    GLw w N →* Module.End ℂ (KernelLevelFixedVectors p K P) :=
  resRep ((rt Γ).comp a) (KernelLevelFixedVectors p K P) (rt_comp_mem_Qs S hP)

theorem mem_fixedVectors_kernelLevel_iff (S : IsCommutingSplitting p a) {K : Subgroup Γ} {P : Submodule ℂ (Γ → ℂ)} (hP : ∀ g, ∀ f ∈ P, rt Γ g f ∈ P)
    {J : Subgroup (GLw w N)} (x : KernelLevelFixedVectors p K P) : x ∈ subgroupFixedVectors J (kernelFixedVectorsRep S K hP) ↔ (x : Γ → ℂ) ∈ subgroupFixedVectors (SplitProductSubgroup S J K) (rt Γ) := by
  rw [kernelFixedVectorsRep, mem_fix_res, mem_fixedVectors_splitProductSubgroup]
  exact ⟨fun h => ⟨h, x.2.2⟩, fun h => h.1⟩

theorem map_fixedVectors_kernelLevel (S : IsCommutingSplitting p a) {K : Subgroup Γ} {P : Submodule ℂ (Γ → ℂ)} (hP : ∀ g, ∀ f ∈ P, rt Γ g f ∈ P)
    (J : Subgroup (GLw w N)) : (subgroupFixedVectors J (kernelFixedVectorsRep S K hP)).map (KernelLevelFixedVectors p K P).subtype = P ⊓ subgroupFixedVectors (SplitProductSubgroup S J K) (rt Γ) := by
  ext f
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2.1, (mem_fixedVectors_kernelLevel_iff S hP x).1 hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨f, h1, (mem_fixedVectors_splitProductSubgroup S).1 h2 |>.2⟩, (mem_fixedVectors_kernelLevel_iff S hP _).2 h2, rfl⟩

def stabV {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  mul_mem' := fun {g h} hg hh => by
    show ρ (g * h) x = x
    rw [map_mul, Module.End.mul_apply, show ρ h x = x from hh, show ρ g x = x from hg]
  one_mem' := by show ρ 1 x = x; rw [map_one]; rfl
  inv_mem' := fun {g} hg => by
    show ρ g⁻¹ x = x
    conv_lhs => rw [← show ρ g x = x from hg]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem kos_open : IsOpen (KOs w N : Set (GLw w N)) := by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open

theorem isCompact_splitProductSubgroup (S : IsCommutingSplitting p a) (hp : Continuous p) (ha : Continuous a) {K : Subgroup Γ} (hKc : IsCompact (K : Set Γ))
    (SK : LocalHeckeLift.Sp p a K (KOs w N)) {J : Subgroup (GLw w N)} (hJ : IsOpen (J : Set (GLw w N))) (hJK : J ≤ KOs w N)
    {M : Subgroup Γ} (hM : IsOpen (M : Set Γ)) (hMK : M ≤ K) : IsCompact (SplitProductSubgroup S J M : Set Γ) :=
  hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_splitProductSubgroup S hp ha hJ hM)) (splitProductSubgroup_le S SK hJK hMK)

theorem adm (S : IsCommutingSplitting p a) (hp : Continuous p) (ha : Continuous a) {K : Subgroup Γ} (hKo : IsOpen (K : Set Γ))
    (hKc : IsCompact (K : Set Γ)) (SK : LocalHeckeLift.Sp p a K (KOs w N)) {P : Submodule ℂ (Γ → ℂ)} (hP : D.IsIrreducibleSmoothSubrep Γ P)
    (hfd : ∀ K' : Subgroup Γ, IsOpen (K' : Set Γ) → IsCompact (K' : Set Γ) →
      FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K' (rt Γ))) : Adm w N (kernelFixedVectorsRep S K hP.2.2.1) := by
  refine ⟨fun x => ?_, fun J hJo hJc => ?_⟩
  · obtain ⟨K₁, hK₁, hx⟩ := hP.1 _ x.2.1
    have hle : K₁.comap a ≤ stabV (kernelFixedVectorsRep S K hP.2.2.1) x := fun g hg => by
      show kernelFixedVectorsRep S K hP.2.2.1 g x = x
      exact Subtype.ext (Hk.mem_subgroupFixedVectors₂.1 hx _ hg)
    exact Subgroup.isOpen_mono hle (hK₁.preimage ha)
  · set K' := SplitProductSubgroup S (J ⊓ KOs w N) K
    have ho : IsOpen (K' : Set Γ) := isOpen_splitProductSubgroup S hp ha (hJo.inter kos_open) hKo
    have hc : IsCompact (K' : Set Γ) := isCompact_splitProductSubgroup S hp ha hKc SK (hJo.inter kos_open) inf_le_right hKo le_rfl
    have := hfd K' ho hc
    let f : subgroupFixedVectors J (kernelFixedVectorsRep S K hP.2.2.1) →ₗ[ℂ] ↥(P ⊓ subgroupFixedVectors K' (rt Γ)) :=
      LinearMap.codRestrict _ ((KernelLevelFixedVectors p K P).subtype ∘ₗ (subgroupFixedVectors J (kernelFixedVectorsRep S K hP.2.2.1)).subtype) fun x =>
        ⟨x.1.2.1, (mem_fixedVectors_kernelLevel_iff S hP.2.2.1 x.1).1 (Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 x.2 g hg.1)⟩
    exact Module.Finite.of_injective f fun x y e => by
      have := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext this)
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {E : Type} [Field E] [NumberField E]
  {w : Pl E} {N : ℕ} [NeZero N] {p : Γ →* GLw w N} {a : GLw w N →* Γ}

theorem schur {K' : Subgroup Γ} (hKo : IsOpen (K' : Set Γ)) (hKc : IsCompact (K' : Set Γ))
    (SK : LocalHeckeLift.Sp p a K' (KOs w N)) {P : Submodule ℂ (Γ → ℂ)} (hP : D.IsIrreducibleSmoothSubrep Γ P)
    (hfd : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K' (rt Γ))) {T : GLw w N → ℤ} (hT : HFn (KOs w N) T) :
    ∃ s : ℂ, ∀ x ∈ P ⊓ subgroupFixedVectors K' (rt Γ), hk (KOs w N) ((rt Γ).comp a) T x = s • x := by
  set M := P ⊓ subgroupFixedVectors K' (rt Γ)
  by_cases hM : M = ⊥
  · refine ⟨0, fun x hx => ?_⟩
    rw [hM, Submodule.mem_bot] at hx
    rw [hx, map_zero, smul_zero]
  set f := hk K' (rt Γ) (LocalHeckeLift.up p a K' T)
  have hup : ∀ x ∈ M, f x = hk (KOs w N) ((rt Γ).comp a) T x := fun x hx => SK.heckeOperator_lift_eq hT hx.2
  have hstP : HS.IsStableSubmodule₁₂ (rt Γ) P := hP.2.2.1
  have sM : ∀ x ∈ M, f x ∈ M := fun x hx =>
    ⟨HS.hk_mem hstP (SK.heckeFunction_lift hT) hx.1, Hk.heckeOperator_mem_fixedVectors₃ (SK.heckeFunction_lift hT) hx.2⟩
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hM
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue (f.restrict sM)
  obtain ⟨v, hv⟩ := hs.exists_hasEigenvector
  set W : Submodule ℂ (Γ → ℂ) := M ⊓ LinearMap.ker (f - s • 1)
  have hW : ∀ x, x ∈ W ↔ x ∈ M ∧ f x = s • x := fun x => by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hst : ∀ φ, HFn K' φ → ∀ x ∈ W, hk K' (rt Γ) φ x ∈ W := by
    intro φ hφ x hx
    obtain ⟨hxM, hfx⟩ := (hW x).1 hx
    refine (hW _).2 ⟨⟨HS.hk_mem hstP hφ hxM.1, Hk.heckeOperator_mem_fixedVectors₃ hφ hxM.2⟩, ?_⟩
    rw [SK.heckeOperator_lift_comm hT hφ (fun D hD => LocalHeckeLift.conv_comm hT hD) hxM.2, hfx, map_smul]
  have hne : W ≠ ⊥ := by
    intro h
    have hv1 : (v : Γ → ℂ) ∈ W := (hW _).2 ⟨v.2, by
      have := Module.End.mem_eigenspace_iff.1 hv.1
      exact congrArg Subtype.val this⟩
    rw [h, Submodule.mem_bot] at hv1
    exact hv.2 (Subtype.ext hv1)
  have hWM := ((D.stSimple Γ K' P P hKo hKc hP hP).1 W inf_le_left hst).resolve_left hne
  refine ⟨s, fun x hx => ?_⟩
  rw [← hup x hx]
  exact ((hW x).1 (hWM ▸ hx)).2

theorem eig_move {K K' : Subgroup Γ} (hKo : IsOpen (K' : Set Γ)) (hKc : IsCompact (K' : Set Γ))
    (SK : LocalHeckeLift.Sp p a K' (KOs w N)) (hKK : K' ≤ K) {P : Submodule ℂ (Γ → ℂ)} (hP : D.IsIrreducibleSmoothSubrep Γ P)
    (hfd : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K' (rt Γ))) {y y' : Γ → ℂ} {α : Fin N → ℂ} (hy : y ∈ P ⊓ subgroupFixedVectors K' (rt Γ))
    (hy0 : y ≠ 0) (hE : EigV w N ((rt Γ).comp a) y α) (hy' : y' ∈ P ⊓ subgroupFixedVectors K (rt Γ)) :
    ∃ t : ℕ → ℂ, (∀ j ≤ N, hk (KOs w N) ((rt Γ).comp a) (HeckeIndicator₂ w N j) y' = t j • y') ∧
      hpoly N (qw w) t = ∏ i, (Polynomial.X - Polynomial.C (α i)) := by
  obtain ⟨_, t, ht, polarization_condition⟩ := hE
  refine ⟨t, fun j hj => ?_, polarization_condition⟩
  obtain ⟨s, hs⟩ := schur hKo hKc SK hP hfd (LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := N) j)
  have e1 := (ht j hj).symm.trans (hs y hy)
  have e2 : t j = s := smul_left_injective ℂ hy0 e1
  rw [e2]
  exact hs y' ⟨hy'.1, Hk.mem_subgroupFixedVectors₂.2 fun k hk => Hk.mem_subgroupFixedVectors₂.1 hy'.2 k (hKK hk)⟩
end Cg
end UnitarySimilitudeShimura
end
end
