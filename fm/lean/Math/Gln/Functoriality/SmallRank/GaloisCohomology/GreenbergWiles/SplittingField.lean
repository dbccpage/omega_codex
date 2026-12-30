import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CoinducedModule
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ReciprocityAtMinusOne
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation

theorem a_one {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M} {F : Fld}
    (h : IsHom (Gal F) a) : a 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact left_eq_mul.1 this

theorem a_inv {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M} {F : Fld}
    (h : IsHom (Gal F) a) {g : G} (hg : g ∈ Gal F) : a g⁻¹ = (a g)⁻¹ := by
  have := h g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, a_one h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem exDat {l : ℕ} {F : Fld} {k M M' : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'}
    {B : M →ₗ[k] M' →ₗ[k] k} {T : Finset (Ideal Zb)} (hS : Setup l F k M M' a a' B T) (N₀ : Fld)
    (h0 : FiniteDimensional ℚ N₀) (h1 : ∀ g ∈ Gal F, ∀ h ∈ Gal F, h ∈ Gal N₀ → g * h * g⁻¹ ∈ Gal N₀)
    (h2 : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → LocalInertiaGroup F P ≤ Gal N₀) :
    ∃ E : Dat l, E.F = F ∧ E.T = T ∧
      ∀ g ∈ Gal F, (g ∈ Gal E.K ↔ g ∈ Gal N₀ ∧ a g = 1 ∧ g ∈ Gal (cyc (l ^ 2))) := by
  have hl := hS.prime
  have : NeZero (l ^ 2) := ⟨pow_ne_zero _ hl.ne_zero⟩
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal F ∧ g ∈ Gal N₀ ∧ a g = 1 ∧ g ∈ Gal (cyc (l ^ 2))}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, mul_mem hx.2.1 hy.2.1,
        by rw [hS.hom x hx.1 y hy.1, hx.2.2.1, hy.2.2.1, one_mul], mul_mem hx.2.2.2 hy.2.2.2⟩
      one_mem' := ⟨one_mem _, one_mem _, a_one hS.hom, one_mem _⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, inv_mem hx.2.1, by rw [a_inv hS.hom hx.1, hx.2.2.1, inv_one],
        inv_mem hx.2.2.2⟩ }
  obtain ⟨N, hN, hNa⟩ := hS.sm
  have := hS.tr.1
  let L : Fld := F ⊔ N₀ ⊔ N ⊔ cyc (l ^ 2)
  have hL : Gal L ≤ H := fun g hg => by
    simp only [L, Gal_sup, Subgroup.mem_inf] at hg
    exact ⟨hg.1.1.1, hg.1.1.2, hNa g hg.1.1.1 hg.1.2, hg.2⟩
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono hL (isOpen_Gal L)
  let K : Fld := IntermediateField.fixedField H
  have e : Gal K = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have fd : FiniteDimensional ℚ K :=
    (InfiniteGalois.isOpen_iff_finite K).1 (by change IsOpen (Gal K : Set G); rwa [e])
  have mK : ∀ x, x ∈ K ↔ ∀ g ∈ H, g x = x := fun x => by
    rw [IntermediateField.mem_fixedField_iff]
  have hcx : ∀ v : InfinitePlace F, ∃ c : Gal F, IsConjAt F v c := fun v =>
    ⟨⟨_, AutomorphicRepresentationsGL.conjAt_mem (hS.tr.2.isReal v) (AutomorphicRepresentationsGL.exists_conjAt F v).choose_spec⟩,
      (AutomorphicRepresentationsGL.exists_conjAt F v).choose_spec⟩
  have hgal : GalOver F K := ⟨fun x hx => (mK x).2 fun g hg => mem_Gal.1 hg.1 x hx, fun g hg h hh => by
    rw [e] at hh ⊢
    refine ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), h1 g hg h hh.1 hh.2.1, ?_, ?_⟩
    · rw [hS.hom _ (mul_mem hg hh.1) _ (inv_mem hg), hS.hom _ hg _ hh.1, hh.2.2.1, mul_one,
        a_inv hS.hom hg, mul_inv_cancel]
    · refine mem_Gal_cyc.2 fun z hz => ?_
      have h3 : g⁻¹ z ^ (l ^ 2) = 1 := by rw [← map_pow, hz, map_one]
      simp only [AlgEquiv.mul_apply]
      rw [mem_Gal_cyc.1 hh.2.2.2 _ h3]
      exact g.apply_symm_apply z⟩
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → LocalInertiaGroup F P ≤ Gal K := fun P hP hO g hg => by
    rw [e]
    have : P.IsMaximal := hP
    refine ⟨hg.2, h2 P hP hO hg, hS.unr P hP hO g ⟨hg.1, hg.2⟩, mem_Gal_cyc.2 fun z hz => ?_⟩
    refine WeilDeligneTheory.inertia_fixes_rootOfUnity₄ (P := P) ?_ hz hg.1
    intro hm
    rw [Nat.cast_pow] at hm
    exact hS.ell P hP hO (this.isPrime.mem_of_pow_mem 2 hm)
  have hmu : ClassFieldsTheory.ContainsRootsOfUnity₂ K (l ^ 2) := fun z hz => (mK z).2 fun g hg => mem_Gal_cyc.1 hg.2.2.2 z hz
  let E : Dat l := ⟨F, K, T, hl, hS.tr, fd, hgal, hmu, hS.reps, hS.ell, hunr, fun v => (hcx v).choose,
    fun v => (hcx v).choose_spec⟩
  refine ⟨E, rfl, rfl, fun g hg => ?_⟩
  change g ∈ Gal K ↔ _
  rw [e]
  exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} (E : Dat l) {k M : Type} [Field k] [AddCommGroup M] [Module k M] (a : G → M ≃ₗ[k] M)

structure Adm : Prop where
  hom : IsHom (Gal E.F) a
  triv : ∀ g ∈ Gal E.K, a g = 1

def sec (γ : E.Γ) : Gal E.F := (E.p_surj γ).choose
theorem p_sec (γ : E.Γ) : E.p (sec E γ) = γ := (E.p_surj γ).choose_spec

variable {E a}
theorem Adm.eq (h : Adm E a) {g g' : Gal E.F} (e : E.p g = E.p g') : a g = a g' := by
  have : E.p (g'⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h1 := h.triv _ (E.p_one.1 this)
  have h2 := h.hom (g' : G) g'.2 ((g'⁻¹ * g : Gal E.F) : G) (g'⁻¹ * g).2
  rw [h1, mul_one] at h2
  rw [← h2]; congr 1; simp

theorem Adm.one (h : Adm E a) : a 1 = 1 := a_one h.hom

variable (E a)
def GroupRingModule (_h : Adm E a) : Type := M
variable {E a} (h : Adm E a)
instance : AddCommGroup (GroupRingModule E a h) := inferInstanceAs (AddCommGroup M)
instance : Module k (GroupRingModule E a h) := inferInstanceAs (Module k M)
def GroupRingModule.rep : E.Γ →* Module.End ℤ M where
  toFun γ := (a (sec E γ)).toLinearMap.toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext m
    have : a (sec E 1) = a 1 := (h.eq (g' := 1) (by rw [p_sec, map_one])).trans rfl
    simp [this, h.one]
  map_mul' γ δ := by
    ext m
    have : a (sec E (γ * δ)) = a ((sec E γ * sec E δ : Gal E.F) : G) := h.eq (by rw [map_mul, p_sec, p_sec, p_sec])
    rw [this, Subgroup.coe_mul, h.hom _ (sec E γ).2 _ (sec E δ).2]
    rfl
instance : Module (IntegralGroupRing₂ E.Γ) (GroupRingModule E a h) :=
  Module.compHom M (MonoidAlgebra.lift ℤ (Module.End ℤ M) E.Γ (GroupRingModule.rep h)).toRingHom
theorem GroupRingModule.smul (γ : E.Γ) (m : GroupRingModule E a h) : o γ • m = a (sec E γ) m := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ M) E.Γ (GroupRingModule.rep h) (MonoidAlgebra.of ℤ E.Γ γ)) m = _
  rw [MonoidAlgebra.lift_of]; rfl
theorem GroupRingModule.smul_p (g : Gal E.F) (m : GroupRingModule E a h) : o (E.p g) • m = a g m := by
  rw [GroupRingModule.smul, h.eq (p_sec E _)]
instance : SMulCommClass (IntegralGroupRing₂ E.Γ) k (GroupRingModule E a h) where
  smul_comm x c m := by
    induction x using MonoidAlgebra.induction_on with
    | of γ => change o γ • c • m = c • o γ • m; rw [GroupRingModule.smul, GroupRingModule.smul]; exact map_smul _ c m
    | add x y hx hy => rw [add_smul, add_smul, hx, hy, smul_add]
    | smul n x hx => rw [smul_assoc, smul_assoc, hx, smul_comm]
instance [Finite k] [Module.Finite k M] : Finite (GroupRingModule E a h) := Module.finite_of_finite k (M := M)

theorem sub1 {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (x : R) (m : N) :
    (x - 1) • m = x • m - m := by rw [sub_smul, one_smul]

theorem cocycle_sub_coboundary_mul₂ {Γ Y : Type} [Group Γ] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] (x y w : Y) (u v : Γ) :
    x + o u • y - (o u * o v - 1) • w = (x - (o u - 1) • w) + o u • (y - (o v - 1) • w) := by
  simp only [smul_sub, sub_smul, mul_smul, one_smul]; abel

section d
variable {E : Dat l} (O : Obj E) (hF : O.IsClassFieldData)
abbrev LocalPresentationModule : Type := Sp E.p E.D O.ρ
abbrev GlobalPresentationModule : Type := BB E.p O.r E.c E.T
def dm : LocalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GlobalPresentationModule O :=
  Sp.lift (bX E.p O.r E.c E.T ∘ₗ O.Φ)
    (fun i g => bd E.p O.r E.c E.T g - (o (E.p g) - 1) • bb E.p O.r E.c E.T (Sum.inl i))
    (fun i g h => by
      rw [Subgroup.coe_mul, bd_mul, map_mul, map_mul]
      exact cocycle_sub_coboundary_mul₂ _ _ _ _ _)
    (fun i n hn => by
      have e1 : o (E.p (n : Gal E.F)) = 1 := by rw [hn, map_one]
      rw [e1, sub_self, zero_smul, sub_zero, bd_ker _ hn]
      exact congrArg _ (hF.ρ_Φ i n.1 n.2 hn).symm)
theorem localToPresentation_inclusion (u) : dm O hF (inJ E.p E.D O.ρ u) = bX E.p O.r E.c E.T (O.Φ u) := Sp.lift_inJ _ _ _ _ _
theorem localToPresentation_localCocycle (i g) : dm O hF (dd E.p E.D O.ρ i g) =
    bd E.p O.r E.c E.T g - (o (E.p g) - 1) • bb E.p O.r E.c E.T (Sum.inl i) := Sp.lift_universalCocycle _ _ _ _ _ _
abbrev PresentationQuotient₂ : Type := GlobalPresentationModule O ⧸ (SpU E.p E.D O.ρ O.U).map (dm O hF)
abbrev mkB (z : GlobalPresentationModule O) : PresentationQuotient₂ O hF := Submodule.Quotient.mk z
end d

variable (E a) in
def Fr : Set ((Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M)) :=
  {z | z.1 ∈ Z1 E.F a ∧
    (∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → z.1 g = a g (z.2 (Sum.inl P)) - z.2 (Sum.inl P)) ∧
    (∀ v, z.1 (E.c v) = a (E.c v) (z.2 (Sum.inr v)) - z.2 (Sum.inr v)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → Out E.F E.T P → ∀ g : Gal E.F, (g : G) ∈ Ine P → z.1 g = 0}

section data
variable {O : Obj E} {hF : O.IsClassFieldData}
def dat (f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) : (Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M) :=
  (fun g => f (bd E.p O.r E.c E.T g), fun s => f (bb E.p O.r E.c E.T s))
theorem dat_cocycle (f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (g g' : Gal E.F) :
    (dat h f).1 (g * g') = (dat h f).1 g + a g ((dat h f).1 g') := by
  simp only [dat]; rw [bd_mul, map_add, map_smul, GroupRingModule.smul_p]; rfl
theorem dat_c (f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (v : InfinitePlace E.F) :
    (dat h f).1 (E.c v) = a (E.c v) ((dat h f).2 (Sum.inr v)) - (dat h f).2 (Sum.inr v) := by
  simp only [dat]; rw [bd_c, map_smul, sub_smul, one_smul, GroupRingModule.smul_p]; rfl
theorem dat_ker (f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (n : Gal E.F) (hn : E.p n = 1) :
    (dat h f).1 n = f (bX E.p O.r E.c E.T (O.r n)) := by
  simp only [dat]; rw [bd_ker _ hn]
theorem dat_inj (hF : O.IsClassFieldData) {f f' : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h} (e : dat h f = dat h f') : f = f' := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  refine BB.ext (fun x => ?_) (fun g => congrFun e1 g) (fun s => congrFun e2 s)
  obtain ⟨n, hn, rfl⟩ := hF.r_surj x
  rw [← bd_ker _ hn]; exact congrFun e1 n
theorem dat_D (f : PresentationQuotient₂ O hF →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (P : E.T) (g : E.D P) :
    f (mkB O hF (bd E.p O.r E.c E.T g)) = o (E.p g) • f (mkB O hF (bb E.p O.r E.c E.T (Sum.inl P))) -
      f (mkB O hF (bb E.p O.r E.c E.T (Sum.inl P))) := by
  have : mkB O hF (dm O hF (dd E.p E.D O.ρ P g)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem (mem_SpU.2 (Submodule.mem_sup_right
      (Submodule.subset_span ⟨P, g, rfl⟩))))
  simp only [mkB, localToPresentation_localCocycle, Submodule.Quotient.mk_sub, sub_eq_zero] at this
  have e := congrArg f this
  rw [Submodule.Quotient.mk_smul, map_smul, sub1] at e
  exact e
theorem dat_U (f : PresentationQuotient₂ O hF →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (u) (hu : u ∈ O.U) :
    f (mkB O hF (bX E.p O.r E.c E.T (O.Φ u))) = 0 := by
  rw [← localToPresentation_inclusion O hF]
  simp only [mkB]
  rw [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem (mem_SpU.2 (Submodule.mem_sup_left
    ⟨u, hu, rfl⟩))), map_zero]
end data

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
open SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M M' : Type} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}

theorem conj_c (v : InfinitePlace E.F) : Conj (E.c v : G) := let ⟨φ, _, h⟩ := E.hc v; ⟨φ, h⟩

theorem card_Fr (hS : Setup l E.F k M M' a a' B E.T) (hl : l ≠ 2) {ρ : ℕ}
    (hρ : ∀ c ∈ Gal E.F, Conj c → rk a c ≤ ρ)
    (hf : Module.Finite k (Submodule.span k (FramedCocycles E.F a E.T ∅ fun _ => 0))) : Finite (Fr E a) ∧
    Nat.card (Fr E a) ≤ Nat.card k ^
      (finrank k (Submodule.span k (FramedCocycles E.F a E.T ∅ fun _ => 0)) + finrank ℚ E.F * ρ) := by
  have := hS.fin
  have := hS.fd
  have h2 : (2 : k) ≠ 0 := fun h => by
    have : CharP k l := (CharP.charP_iff_prime_eq_zero hS.prime).2 hS.char
    exact hl ((Nat.prime_dvd_prime_iff_eq hS.prime Nat.prime_two).1 ((CharP.cast_eq_zero_iff k l 2).1 h))
  let A : InfinitePlace E.F → M →ₗ[k] M := fun v => LinearMap.id + (a (E.c v) : M →ₗ[k] M)
  let j : Fr E a → Submodule.span k (FramedCocycles E.F a E.T ∅ fun _ => 0) × ∀ v, LinearMap.range (A v) := fun z =>
    (⟨(z.1.1, fun P => z.1.2 (Sum.inl P)), Submodule.subset_span ⟨z.2.1, z.2.2.1,
      fun P hP h _ => z.2.2.2.2 P hP h, by simp⟩⟩, fun v => ⟨_, z.1.2 (Sum.inr v), rfl⟩)
  have hj : Function.Injective j := fun z z' e => by
    have e1 := congrArg (fun w => w.1.1) e
    have e2 := fun v => congrArg (fun w => (w.2 v).1) e
    simp only [j, Prod.mk.injEq] at e1 e2
    refine Subtype.ext (Prod.ext e1.1 (funext fun s => ?_))
    rcases s with P | v
    · exact congrFun e1.2 P
    · have b := (z.2.2.2.1 v).symm.trans ((congrFun e1.1 _).trans (z'.2.2.2.1 v))
      have c := e2 v
      simp only [A, LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at c
      refine smul_right_injective M h2 ?_
      simp only [two_smul]
      have := congrArg₂ (· - ·) c b
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; abel
  have : Finite (Submodule.span k (FramedCocycles E.F a E.T ∅ fun _ => 0)) := Module.finite_of_finite k
  have : Finite M := Module.finite_of_finite k
  refine ⟨Finite.of_injective j hj, (Nat.card_le_card_of_injective j hj).trans ?_⟩
  rw [Nat.card_prod, Nat.card_pi, pow_add, Module.natCard_eq_pow_finrank (K := k)]
  refine Nat.mul_le_mul_left _ ?_
  have : NumberField.IsTotallyReal E.F := E.tr.2
  have hc : Fintype.card (InfinitePlace E.F) = finrank ℚ E.F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero, IsTotallyReal.finrank]
  rw [← hc, mul_comm, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun v _ => ?_
  rw [Module.natCard_eq_pow_finrank (K := k)]
  exact Nat.pow_le_pow_right Nat.card_pos (hρ _ (E.c v).2 (conj_c v))

theorem card_H0 (hD : GreenbergWilesCohomology.T.EquivariantHomEqDualInvariants) (hS : Setup l E.F k M M' a a' B E.T) (h : Adm E a) :
    Nat.card (GroupRingModule E a h →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction E.aK) ≤ Nat.card k ^ finrank k (Submodule.span k (H0 E.F a')) := by
  have := hS.fin
  have := hS.fd'
  have : Finite M' := Module.finite_of_finite k
  obtain ⟨Θ, t1, t2⟩ := hD l E.F k M M' a a' B E.T hS
  let c : E.Kˣ →* Qbˣ := Units.map (algebraMap E.K Qb).toMonoidHom
  let F : (GroupRingModule E a h →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction E.aK) → M →+ Additive Qbˣ := fun μ =>
    AddMonoidHom.mk' (fun m => Additive.ofMul (c (μ m).val)) fun x y => by
      rw [← ofMul_mul, ← map_mul, ← GroupRingModuleOfAction.val_add]
      exact congrArg (fun z => Additive.ofMul (c (GroupRingModuleOfAction.val z))) (μ.map_add x y)
  have hF : Function.Injective F := fun μ μ' e => LinearMap.ext fun m => GroupRingModuleOfAction.ext
    (Units.map_injective (algebraMap E.K Qb).injective (congrArg Additive.toMul (DFunLike.congr_fun e m)))
  rw [← Module.natCard_eq_pow_finrank (K := k)]
  refine Nat.card_le_card_of_injective (fun μ => (⟨Θ (F μ), Submodule.subset_span (t2 _ fun g hg m => ?_)⟩ :
    Submodule.span k (H0 E.F a'))) fun μ μ' e => hF (t1 (congrArg Subtype.val e))
  have := congrArg GroupRingModuleOfAction.val (μ.map_smul (o (E.p ⟨g, hg⟩)) m)
  rw [GroupRingModuleOfAction.val_smul] at this
  have e := congrArg (fun z => (μ z).val) (GroupRingModule.smul_p h ⟨g, hg⟩ m)
  exact congrArg (fun u : E.Kˣ => ((u : E.K) : Qb)) (e.symm.trans this)
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  (h : Adm E a) {O : Obj E} (hF : O.IsClassFieldData)

abbrev quotientFramedCocycle (f : PresentationQuotient₂ O hF →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) := dat h (f ∘ₗ Submodule.mkQ _)

theorem quotientFramedCocycle_injective : Function.Injective (quotientFramedCocycle h hF) := fun f f' e =>
  LinearMap.ext fun z => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact LinearMap.congr_fun (dat_inj h hF e) z

theorem quotientFramedCocycle_mem (f : PresentationQuotient₂ O hF →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) : quotientFramedCocycle h hF f ∈ Fr E a := by
  set x := (quotientFramedCocycle h hF f).1 with hx
  have hK : ∀ g : Gal E.F, (g : G) ∈ Gal E.K → ∀ a' ∈ O.U, O.r g = O.Φ a' → x g = 0 := fun g hg a' ha e => by
    rw [hx, dat_ker h _ g (E.p_one.2 hg), e]; exact dat_U h f a' ha
  obtain ⟨N, hN, hN'⟩ := U.exists_open_kernel_of_vanishing O (0 : GroupRingModuleOfAction O.aJ →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModuleOfAction O.aJ) (fun _ _ => rfl)
    (fun i => ⟨Set.univ, Filter.univ_mem, fun _ _ => rfl⟩)
  have : FiniteDimensional ℚ E.K := E.fd
  have hN2 : ∀ g : Gal E.F, (g : G) ∈ Gal (N ⊔ E.K) → x g = 0 ∧ a g = 1 := fun g hg => by
    rw [Gal_sup] at hg
    obtain ⟨a', ha, e, -⟩ := hN' g hg.2 hg.1
    exact ⟨hK g hg.2 a' ha e, h.triv g hg.2⟩
  have hcoc : ∀ g g' : Gal E.F, x (g * g') = x g + a g (x g') := dat_cocycle h _
  refine ⟨⟨hcoc, N ⊔ E.K, inferInstance, fun g hg => (hN2 g hg).1⟩, fun P g hg => ?_, dat_c h _,
    fun P hP hO g hg => ?_⟩
  ·
    have hPm : P.1.IsMaximal := E.reps.1 P.1 P.2
    have : FiniteDimensional ℚ E.F := E.tr.1
    let y : Pt := ptP E.F E.tr.1 P.1 hPm
    obtain ⟨w, hw, hw'⟩ := WeilDeligneTheory.weil.dense y (N ⊔ E.K) inferInstance g ⟨hg, g.2⟩
    have wF : w ∈ Gal E.F := ((WeilDeligneTheory.weil.le y).2 hw).2
    let w' : Gal E.F := ⟨w, wF⟩
    have e : g = w' * (w'⁻¹ * g) := by group
    have h2 := hN2 (w'⁻¹ * g) hw'
    have h3 := dat_D h f P ⟨w', hw⟩
    rw [GroupRingModule.smul_p] at h3
    change x _ = _
    rw [e, hcoc, h2.1, map_zero, add_zero, Subgroup.coe_mul, h.hom _ wF _ (w'⁻¹ * g).2, h2.2, mul_one]
    exact h3
  · obtain ⟨-, a', ha, e, -⟩ := U.inertia_from_local_units O hP hO g hg
    exact hK g (E.p_one.1 (U.inertia_from_local_units O hP hO g hg).1) a' ha e

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  (O : Obj E)

def Coc (E : Dat l) (a : G → M ≃ₗ[k] M) (x : Gal E.F → M) : Prop :=
  (∀ g g' : Gal E.F, x (g * g') = x g + a g (x g')) ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal E.F, (g : G) ∈ Gal N → x g = 0

theorem Coc.one (h : Adm E a) {x : Gal E.F → M} (hx : Coc E a x) : x 1 = 0 := by
  have := hx.1 1 1
  rw [mul_one, Subgroup.coe_one, h.one] at this
  simpa using this

theorem Coc.conj (h : Adm E a) {x : Gal E.F → M} (hx : Coc E a x) (g n : Gal E.F) (hn : (n : G) ∈ Gal E.K) :
    x (g * n * g⁻¹) = a g (x n) := by
  have h1 := hx.1 g g⁻¹
  rw [mul_inv_cancel, hx.one h] at h1
  rw [hx.1, hx.1, Subgroup.coe_mul, h.hom _ g.2 _ n.2, h.triv _ hn, mul_one, add_comm (x g),
    add_assoc, ← h1, add_zero]

theorem Coc.lift (h : Adm E a) {x : Gal E.F → M} (hx : Coc E a x) :
    ∃ f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h, ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n) := by
  have hle : Gal E.K ≤ Gal E.F := IsPerfectModEll.gal_le (E := E)
  let χ : Gal E.K →* Multiplicative M :=
    { toFun := fun n => Multiplicative.ofAdd (x ⟨n, hle n.2⟩)
      map_one' := by show Multiplicative.ofAdd (x 1) = 1; rw [hx.one h]; rfl
      map_mul' := fun n n' => by
        rw [← ofAdd_add]; congr 1
        rw [show (⟨((n * n' : Gal E.K) : G), hle (n * n').2⟩ : Gal E.F) = ⟨n, hle n.2⟩ * ⟨n', hle n'.2⟩
          from rfl, hx.1]
        rw [h.triv _ n.2]; rfl }
  obtain ⟨N, hN, hxN⟩ := hx.2
  have ho : IsOpen (χ.ker : Set (Gal E.K)) := by
    refine Subgroup.isOpen_mono (H₁ := (Gal N).comap (Gal E.K).subtype) (fun n hn => ?_)
      ((isOpen_Gal N).preimage continuous_subtype_val)
    change Multiplicative.ofAdd _ = 1
    rw [hxN ⟨n, hle n.2⟩ hn]; rfl
  let F0 : Ab (Gal E.K) →* Multiplicative M := QuotientGroup.lift _ χ
    (Subgroup.topologicalClosure_minimal (t := χ.ker) _ (Abelianization.commutator_subset_ker χ)
      (χ.ker.isClosed_of_isOpen ho))
  have hF0 : ∀ n, F0 (toAb n) = χ n := fun n => rfl
  let f : GroupRingModuleOfAction O.aX →+ GroupRingModule E a h :=
    { toFun := fun z => Multiplicative.toAdd (F0 z.val)
      map_zero' := by rw [GroupRingModuleOfAction.val_zero, map_one]; rfl
      map_add' := fun z z' => by rw [GroupRingModuleOfAction.val_add, map_mul]; rfl }
  have hf : ∀ (n : Gal E.F) (hn : (n : G) ∈ Gal E.K), f (GroupRingModuleOfAction.mk _ (toAb ⟨n, hn⟩)) = x n := fun n hn => rfl
  refine ⟨mkLin f fun γ z => ?_, fun n hn => ?_⟩
  · obtain ⟨g, rfl⟩ := E.p_surj γ
    obtain ⟨n, e⟩ := QuotientGroup.mk_surjective z.val
    have e2 : z = GroupRingModuleOfAction.mk _ (toAb n) := GroupRingModuleOfAction.ext e.symm
    subst e2
    have hn' : ((g * ⟨n, hle n.2⟩ * g⁻¹ : Gal E.F) : G) ∈ Gal E.K := E.gal.2 g g.2 n n.2
    have e3 := O.haX g n ⟨_, hn'⟩ rfl
    have e4 : o (E.p g) • GroupRingModuleOfAction.mk O.aX (toAb n) = GroupRingModuleOfAction.mk _ (toAb (⟨_, hn'⟩ : Gal E.K)) := GroupRingModuleOfAction.ext (by
      rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, e3])
    rw [e4, GroupRingModule.smul_p]
    exact (hf _ hn').trans (hx.conj h g ⟨n, hle n.2⟩ n.2)
  · have hn' := E.p_one.1 hn
    rw [IsPerfectModEll.r_of O n hn']; exact (hf n hn').symm

theorem ofPair (h : Adm E a) (hF : O.IsClassFieldData) {x : Gal E.F → M} (hx : Coc E a x) (α : E.T ⊕ InfinitePlace E.F → M)
    (hD : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → x g = a g (α (Sum.inl P)) - α (Sum.inl P))
    (hc : ∀ v, x (E.c v) = a (E.c v) (α (Sum.inr v)) - α (Sum.inr v)) :
    ∃ (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h), dat h f = (x, α) ∧
      (∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n)) ∧
      (∀ u, f (dm O hF (inJ E.p E.D O.ρ u)) = f₀ (O.Φ u)) ∧
      ∀ i g, f (dm O hF (dd E.p E.D O.ρ i g)) = 0 := by
  obtain ⟨f₀, hf₀⟩ := hx.lift O h
  let x' : Gal E.F → GroupRingModule E a h := x
  let α' : E.T ⊕ InfinitePlace E.F → GroupRingModule E a h := α
  have h1 : ∀ g g', x' (g * g') = x' g + o (E.p g) • x' g' := fun g g' => by
    rw [GroupRingModule.smul_p]; exact hx.1 g g'
  have h3 : ∀ j, x' (E.c j) = (o (E.p (E.c j)) - 1) • α' (Sum.inr j) := fun j => by
    rw [sub1, GroupRingModule.smul_p]; exact hc j
  have h2 : ∀ n : Gal E.F, E.p n = 1 → x' n = f₀ (O.r n) := fun n hn => hf₀ n hn
  have e1 : ∀ g, BB.lift f₀ x' α' h1 h2 h3 (bd E.p O.r E.c E.T g) = x' g := BB.lift_bd _ _ _ _ _ _
  have e2 : ∀ s, BB.lift f₀ x' α' h1 h2 h3 (bb E.p O.r E.c E.T s) = α' s := BB.lift_apply_framingGenerator _ _ _ _ _ _
  refine ⟨f₀, BB.lift f₀ x' α' h1 h2 h3, Prod.ext (funext e1) (funext e2), hf₀, fun u => ?_, fun i g => ?_⟩
  · rw [localToPresentation_inclusion, BB.lift_apply_moduleInclusion]
  · rw [localToPresentation_localCocycle, map_sub, map_smul, BB.lift_bd, BB.lift_apply_framingGenerator, sub1, GroupRingModule.smul_p, sub_eq_zero]
    exact hD i g (IsPerfectModEll.D_dec g.2)

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem exists_unit_natCast_order_zero {l : ℕ} (hl : l ≠ 0) (hlv : (l : 𝓞 K) ∉ v.asIdeal) :
    ∃ m : (FinitePlaceCompletion v)ˣ, (m : FinitePlaceCompletion v) = l ∧ od m = 0 := by
  have h1 : Valued.v (algebraMap K (FinitePlaceCompletion v) (algebraMap (𝓞 K) K (l : 𝓞 K))) = 1 := by
    rw [val_alg, HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (v.intValuation_le_one _) (not_lt.1 fun h => hlv ((v.intValuation_lt_one_iff_mem _).1 h))
  rw [map_natCast, map_natCast] at h1
  have h0 : (l : FinitePlaceCompletion v) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  refine ⟨Units.mk0 _ h0, rfl, completion_ord_eq_iff.2 ?_⟩
  rw [Units.val_mk0, h1]; rfl

def valuationModEll (l : ℕ) : (FinitePlaceCompletion v)ˣ →* Multiplicative (ZMod l) where
  toFun a := Multiplicative.ofAdd ((od a : ℤ) : ZMod l)
  map_one' := by simp [od]
  map_mul' a b := by rw [completion_ord_mul, Int.cast_add, ofAdd_add]

theorem exChi {l : ℕ} (hl : l.Prime) (hμ : Nat.card {z : FinitePlaceCompletion v // z ^ l = 1} = l)
    (hlv : (l : 𝓞 K) ∉ v.asIdeal) :
    ∃ χ : CompletionUnits v →* Multiplicative (ZMod l), Function.Surjective χ ∧
      ∀ u, χ u = 1 ↔ ∃ z : (FinitePlaceCompletion v)ˣ, (u : (FinitePlaceCompletion v)ˣ) = z ^ l := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨m, hm, hm0⟩ := exists_unit_natCast_order_zero v hl.ne_zero hlv
  have hP := ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds K v l m hm
  rw [hμ, hm0] at hP
  simp only [Int.toNat_zero, pow_zero, mul_one] at hP
  set P : Subgroup (FinitePlaceCompletion v)ˣ := (powMonoidHom l : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range
  obtain ⟨π, hπ⟩ := ex_pi v
  have hs : Function.Surjective (valuationModEll v l) := fun t => by
    refine ⟨π ^ (Multiplicative.toAdd t).val, ?_⟩
    simp [valuationModEll, completion_ord_zpow, ← zpow_natCast, hπ]
  have hker : (valuationModEll v l).ker = CompletionUnits v ⊔ P := by
    ext a
    constructor
    · intro ha
      change Multiplicative.ofAdd _ = 1 at ha
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      obtain ⟨j, hj⟩ := ha
      refine Subgroup.mem_sup.2 ⟨a * π ^ (-od a), split hπ a, (π ^ j) ^ l, ⟨π ^ j, rfl⟩, ?_⟩
      rw [hj, ← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add, show -((l : ℤ) * j) + j * l = 0 by ring,
        zpow_zero, mul_one]
    · intro ha
      obtain ⟨u, hu, y, ⟨z, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
      change Multiplicative.ofAdd _ = 1
      rw [completion_ord_mul, mem_completionUnits_iff_ord.1 hu, zero_add, powMonoidHom_apply, ← zpow_natCast, completion_ord_zpow]
      simp
  have h1 : (CompletionUnits v ⊔ P).index = l := by
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l)
  have h2 := Subgroup.relIndex_mul_index (le_sup_right : P ≤ CompletionUnits v ⊔ P)
  rw [h1, hP, Subgroup.relIndex_sup_right] at h2
  have h3 : P.relIndex (CompletionUnits v) = l := Nat.eq_of_mul_eq_mul_right hl.pos h2
  have h4 : Nat.card (CompletionUnits v ⧸ P.subgroupOf (CompletionUnits v)) = l := by
    rw [← Subgroup.index_eq_card]; exact h3
  let e := mulEquivOfPrimeCardEq (p := l) h4 ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l))
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' _), e.surjective.comp (QuotientGroup.mk'_surjective _),
    fun u => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.map_eq_one_iff, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
open SplittingFieldTranslation U

set_option maxHeartbeats 800000 in
theorem ob (h1 : T.AlgebraicObstructionBound) (h2 : T.Build) (h3 : T.FormAll) (h4 : T.ObjEx) (h5 : T.SplittingQuotientExistence) (hD : T.EquivariantHomEqDualInvariants)
    (hG : GreenbergWilesInequality) : LiftingObstructions := by
  intro l F k M M' _ _ _ _ _ a a' B T ρ r Γ₁ Γ₂ _ _ _ π ι σ τ hS hl hρ πs ιi ιa ιk ιc σh ⟨N₁, fd₁, σs⟩ σu hτ hc
  have := hS.tr.1
  have := hS.fin
  have := hS.fd
  let σ' : Gal F →* Γ₁ := MonoidHom.mk' (fun g => σ g) fun x y => σh x x.2 y y.2
  obtain ⟨N₀, fd₀, e₀⟩ := fld_of_sub (σ'.ker.map (Gal F).subtype) (N := F ⊔ N₁) inferInstance
    fun g hg => by
      rw [Gal_sup] at hg
      exact ⟨⟨g, hg.1⟩, σs g hg.1 hg.2, rfl⟩
  have m₀ : ∀ g ∈ Gal F, g ∈ Gal N₀ ↔ σ g = 1 := fun g hg => by
    rw [e₀]; exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun h => ⟨⟨g, hg⟩, h, rfl⟩⟩
  obtain ⟨E, rfl, rfl, hK⟩ := exDat hS N₀ fd₀ (fun g hg n hn h => (m₀ _ (mul_mem (mul_mem hg hn)
    (inv_mem hg))).2 (by
      have := (MonoidHom.normal_ker σ').conj_mem ⟨n, hn⟩ ((m₀ n hn).1 h) ⟨g, hg⟩
      exact this)) fun P hP hO g hg => (m₀ g hg.2).2 (σu P hP hO g hg)
  have hK' : ∀ g ∈ Gal E.K, σ g = 1 ∧ a g = 1 := fun g hg =>
    have h := IsPerfectModEll.gal_le hg; ⟨(m₀ g h).1 ((hK g h).1 hg).1, ((hK g h).1 hg).2.1⟩
  have h : Adm E a := ⟨hS.hom, fun g hg => (hK' g hg).2⟩
  obtain ⟨O⟩ := h4 l E
  have hF := h3 l E O
  let sb : E.Γ →* Γ₁ := E.p.liftOfSurjective E.p_surj ⟨σ', fun g hg => (hK' g (E.p_one.1 hg)).1⟩
  have hsb : ∀ g, sb (E.p g) = σ g := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  let ι' : (Fin r → GroupRingModule E a h) → Γ₂ := ι
  have e : Ext sb π ι' := ⟨πs, ιi, ιa, ιk, fun γ x hx v => by
    obtain ⟨g, rfl⟩ := E.p_surj γ
    exact (ιc g g.2 x (hx.trans (hsb g)) v).trans (congrArg ι (funext fun i => (GroupRingModule.smul_p h g (v i)).symm))⟩
  have DL : ∀ (i : E.T) (g : G), g ∈ WW E.F i.1 → g ∈ AutomorphyLiftingStatement.loc E.F i.1 := fun i g hg =>
    (weil.le (IsPerfectModEll.xF E i)).2 hg
  have hι : ∀ (i : E.T), ∀ g ∈ (E.x i).W, ι' (Function.invFun ι' (τ i g)) = τ i g := fun i g hg =>
    Function.invFun_eq ((ιk _).1 (by
      rw [(hτ i i.2).2.2 g (DL i g (IsPerfectModEll.mem_WW_of_mem_weilGroup i g hg)), (hK' g (IsPerfectModEll.weilGroup_le_gal i hg)).1]))
  have loc : ∀ i : E.T, ∃ s ∈ 𝓝 (1 : (FinitePlaceCompletion (E.y i))ˣ), ∀ g : Gal E.F, g ∈ E.D i → E.p g = 1 → ∀ b ∈ s,
      O.ρ i g = GroupRingModuleOfAction.mk _ (atI (E.y i) b).2 → τ i g = 1 := fun i => by
    obtain ⟨N, fd, hN⟩ := (hτ i i.2).2.1
    obtain ⟨s, hs, H⟩ := smooth_weilGroup_hom_eq_one O i (fun g => Multiplicative.ofAdd (Function.invFun ι' (τ i g))) N
      (fun x hx y hy => congrArg Multiplicative.ofAdd (e.inj (by
        rw [hι i _ (mul_mem hx hy), (hτ i i.2).1 x (DL i x (IsPerfectModEll.mem_WW_of_mem_weilGroup i x hx)) y (DL i y (IsPerfectModEll.mem_WW_of_mem_weilGroup i y hy))]
        exact (congrArg₂ (· * ·) (hι i x hx) (hι i y hy)).symm.trans (e.add _ _).symm)))
      fun x hx hx' => congrArg Multiplicative.ofAdd (e.inj (by
        rw [hι i x hx, hN x (DL i x (IsPerfectModEll.mem_WW_of_mem_weilGroup i x hx)) hx']; exact e.zero.symm))
    refine ⟨s, hs, fun g hg x b hb y => ?_⟩
    rw [← hι i g (IsPerfectModEll.mem_weil_of_mem_decomposition hg x), show Function.invFun ι' (τ i g) = 0 from H g hg x b hb y, e.zero]
  obtain ⟨fF, cF⟩ := card_Fr hS hl hρ (hG l E.F k M M' a a' B E.T ∅ (fun _ => 0) 0 0 hS
    ⟨by simp, by simp⟩ (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl rfl)).1
  have c1 : Nat.card (PresentationQuotient₂ O hF →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) ≤ Nat.card (Fr E a) :=
    Nat.card_le_card_of_injective (fun f => (⟨_, quotientFramedCocycle_mem h hF f⟩ : Fr E a)) fun f f' x =>
      quotientFramedCocycle_injective h hF (congrArg Subtype.val x)
  obtain ⟨u, hu, s, β, f, f1, f2, s1, s2, s3, s4⟩ := abstract_obstruction_bound (k := k) h1 h2 h5 hF hl hS.char e
    (fun i g => τ i g) (fun i g hg g' hg' => (hτ i i.2).1 g (DL i g hg) g' (DL i g' hg'))
    (fun i g hg => ((hτ i i.2).2.2 g (DL i g hg)).trans (hsb g).symm)
    (fun i g hg x y => let ⟨s, hs, H⟩ := loc i
      H g hg x 1 (mem_of_mem_nhds hs) (y.trans (GroupRingModuleOfAction.ext (by rw [map_one]; rfl))))
    (dm O hF) (localToPresentation_inclusion O hF) (localToPresentation_localCocycle O hF) (by
      refine (Nat.mul_le_mul (c1.trans cF) (card_H0 hD hS h)).trans_lt ?_
      rw [show Nat.card (GroupRingModule E a h) = Nat.card M from rfl, Module.natCard_eq_pow_finrank (K := k) (V := M),
        ← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right Finite.one_lt_card (by omega))
  obtain ⟨N, fd, hN⟩ := exists_open_kernel_of_vanishing O f f2 fun i => by
    obtain ⟨s, hs, H⟩ := loc i
    refine ⟨s, hs, fun b hb => ?_⟩
    obtain ⟨g, hg, x, y⟩ := (hF.ρ_range i (GroupRingModuleOfAction.mk _ (atI (E.y i) b).2)).1 (GroupRingModuleOfAction.ext (by
      rw [O.hpr, GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, (isLocalIdeleAtFinitePlace_localIdele _ _).self]))
    rw [← y]; exact e.inj (by rw [f1 i g hg x, H g hg x b hb y, e.zero])
  replace s2 : ∀ g g', ∃ v : Fin r → M, ∑ i, u i • v i = 0 ∧ s (g * g') = ι v * s g * s g' := s2
  replace s3 : ∀ g, ∀ b ∈ O.U, E.p g = 1 → O.r g = O.Φ b → f b = 0 →
      ∃ v : Fin r → M, ∑ i, u i • v i = 0 ∧ s g = ι v := fun g b hb x y z => by
    obtain ⟨v, hv, w⟩ := s3 g b hb x y
    exact ⟨v, hv, by rw [w, z, e.zero, mul_one]⟩
  obtain ⟨β, s4⟩ : ∃ β : E.T → Fin r → M, ∀ i, ∀ g ∈ E.D i, ∃ v : Fin r → M, ∑ i, u i • v i = 0 ∧
    s g = ι v * (ι (β i) * τ i g * (ι (β i))⁻¹) := ⟨β, s4⟩
  let Vu : AddSubgroup (Fin r → M) :=
    { carrier := {v | ∑ i, u i • v i = 0}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, smul_add, Finset.sum_add_distrib] at *
        rw [hv, hw, add_zero]
      neg_mem' := fun {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib] at *
        rw [hv, neg_zero] }
  have Va : ∀ g, ∀ v ∈ Vu, (fun i => a g (v i)) ∈ Vu := fun g v hv => by
    change ∑ i, u i • a g (v i) = 0
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, u i • v i = 0 from hv, map_zero]
  have z0 : ι 0 = 1 := e.zero
  have ng : ∀ v, ι (-v) = (ι v)⁻¹ := e.neg
  let s' : G → Γ₂ := fun g => if hg : g ∈ Gal E.F then (if g ∈ Gal (N ⊔ E.K) then 1 else s ⟨g, hg⟩) else 1
  have k0 : ∀ g ∈ Gal (N ⊔ E.K), s' g = 1 := fun g hg => by simp only [s', if_pos hg, dite_eq_ite, ite_self]
  have k1 : ∀ g : Gal E.F, ∃ v ∈ Vu, s' g = ι v * s g := fun g => by
    by_cases x : (g : G) ∈ Gal (N ⊔ E.K)
    · rw [k0 _ x]
      rw [Gal_sup] at x
      obtain ⟨b, hb, y, z⟩ := hN g x.2 x.1
      obtain ⟨v, hv, w⟩ := s3 g b hb (E.p_one.2 x.2) y z
      refine ⟨-v, Vu.neg_mem hv, ?_⟩
      rw [w, ng]; exact (inv_mul_cancel _).symm
    · exact ⟨0, Vu.zero_mem, by simp only [s', dif_pos g.2, if_neg x, z0, one_mul]⟩
  have k2 : ∀ g ∈ Gal E.F, π (s' g) = σ g := fun g hg => by
    obtain ⟨v, -, x⟩ := k1 ⟨g, hg⟩
    rw [show s' g = _ from x, map_mul, (ιk _).2 ⟨v, rfl⟩, one_mul, s1, hsb]
  have k3 : ∀ g ∈ Gal E.F, ∀ g' ∈ Gal E.F, ∃ v ∈ Vu, s' (g * g') = ι v * s' g * s' g' := by
    intro g hg g' hg'
    obtain ⟨v₁, a₁, x₁⟩ := k1 (⟨g, hg⟩ * ⟨g', hg'⟩)
    obtain ⟨v₂, a₂, x₂⟩ := k1 ⟨g, hg⟩
    obtain ⟨v₃, a₃, x₃⟩ := k1 ⟨g', hg'⟩
    obtain ⟨v₄, a₄, x₄⟩ := s2 ⟨g, hg⟩ ⟨g', hg'⟩
    refine ⟨v₁ + v₄ + -v₂ + fun i => a g ((-v₃) i), Vu.add_mem (Vu.add_mem (Vu.add_mem a₁ a₄) (Vu.neg_mem a₂))
      (Va g _ (Vu.neg_mem a₃)), ?_⟩
    rw [ιa, ιa, ιa, ← ιc g hg _ (k2 g hg), ng, ng, show s' (g * g') = _ from x₁, x₄, show s' g = _ from x₂,
      show s' g' = _ from x₃]
    group
  refine ⟨u, hu, s', fun P => if x : P ∈ E.T then β ⟨P, x⟩ else 0, k2,
    ⟨N ⊔ E.K, inferInstance, fun g _ => k0 g⟩, k3, fun P hP hO g hg => ?_, fun P hP g hg => ?_⟩
  · obtain ⟨x, b, hb, y, z⟩ := inertia_from_local_units O hP hO ⟨g, hg.2⟩ hg.1
    obtain ⟨v, hv, w⟩ := s3 _ b hb x y (f2 b z)
    obtain ⟨v', hv', w'⟩ := k1 ⟨g, hg.2⟩
    refine ⟨v' + v, Vu.add_mem hv' hv, ?_⟩
    rw [show s' g = _ from w', w, ιa]
  · obtain ⟨N', fd', hN'⟩ := (hτ P hP).2.1
    obtain ⟨w, hw, hn⟩ := weil.dense (IsPerfectModEll.xF E ⟨P, hP⟩) (N ⊔ E.K ⊔ N') inferInstance g hg
    rw [Gal_sup] at hn
    have hw' := DL ⟨P, hP⟩ w hw
    have m := mul_mem (inv_mem hw') hg
    obtain ⟨v₁, a₁, x₁⟩ := k3 w hw'.2 _ m.2
    obtain ⟨v₂, a₂, x₂⟩ := k1 ⟨w, hw'.2⟩
    obtain ⟨v₃, a₃, x₃⟩ := s4 ⟨P, hP⟩ ⟨w, hw'.2⟩ hw
    have x₄ := (hτ P hP).1 w hw' _ m
    rw [mul_inv_cancel_left] at x₁ x₄
    refine ⟨v₁ + v₂ + v₃, Vu.add_mem (Vu.add_mem a₁ a₂) a₃, ?_⟩
    rw [x₁, k0 _ hn.1, x₄, hN' _ m hn.2, show s' w = _ from x₂, x₃, ιa, ιa]
    simp only [dif_pos hP, mul_assoc, mul_one]
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
open SplittingFieldTranslation
variable {l : ℕ} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}

def Z1S (F : Fld) (a : G → M ≃ₗ[k] M) : Submodule k (Gal F → M) where
  carrier := Z1 F a
  zero_mem' := ⟨fun _ _ => by simp, ⊥, inferInstance, fun _ _ => rfl⟩
  add_mem' := fun {x y} ⟨a1, N, fd, a2⟩ ⟨b1, N', fd', b2⟩ =>
    ⟨fun g h => by simp only [Pi.add_apply, a1, b1, map_add]; abel, N ⊔ N', inferInstance, fun g hg => by
      rw [Gal_sup] at hg
      rw [Pi.add_apply, a2 g hg.1, b2 g hg.2, add_zero]⟩
  smul_mem' := fun t x ⟨a1, N, fd, a2⟩ => ⟨fun g h => by simp only [Pi.smul_apply, a1, map_smul, smul_add],
    N, fd, fun g hg => by rw [Pi.smul_apply, a2 g hg, smul_zero]⟩
def ZcS (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal Zb)) (e : Ideal Zb → M) :
    Submodule k ((Gal F → M) × (T → M)) where
  carrier := FramedCocycles F a T Q e
  zero_mem' := ⟨(Z1S F a).zero_mem, by simp, by simp, fun _ _ _ _ => ⟨0, by simp⟩⟩
  add_mem' := fun {x y} ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => ⟨(Z1S F a).add_mem a1 b1, fun P g h => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, a2 P g h, b2 P g h, map_add]; abel,
    fun P h1 h2 h3 g h => by simp [a3 P h1 h2 h3 g h, b3 P h1 h2 h3 g h], fun P hP g h => by
      obtain ⟨t, ht⟩ := a4 P hP g h
      obtain ⟨t', ht'⟩ := b4 P hP g h
      exact ⟨t + t', by simp [ht, ht', add_smul]⟩⟩
  smul_mem' := fun s x ⟨a1, a2, a3, a4⟩ => ⟨(Z1S F a).smul_mem s a1, fun P g h => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, a2 P g h, map_smul, smul_sub],
    fun P h1 h2 h3 g h => by simp [a3 P h1 h2 h3 g h], fun P hP g h => by
      obtain ⟨t, ht⟩ := a4 P hP g h
      exact ⟨s * t, by simp [ht, mul_smul]⟩⟩
def ConstrainedCocycleSubmodule (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal Zb)) (u : Ideal Zb → M →ₗ[k] k) :
    Submodule k (Gal F → M) where
  carrier := DualSelmerCocycles₃ F a T Q u
  zero_mem' := ⟨(Z1S F a).zero_mem, by simp, by simp⟩
  add_mem' := fun {x y} ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨(Z1S F a).add_mem a1 b1,
    fun P h1 h2 g h => by simp [a2 P h1 h2 g h, b2 P h1 h2 g h],
    fun P hP g h => by simp [a3 P hP g h, b3 P hP g h]⟩
  smul_mem' := fun s x ⟨a1, a2, a3⟩ => ⟨(Z1S F a).smul_mem s a1,
    fun P h1 h2 g h => by simp [a2 P h1 h2 g h], fun P hP g h => by simp [a3 P hP g h]⟩
theorem span_framedCocycles (F : Fld) (a : G → M ≃ₗ[k] M) (T Q e) : Submodule.span k (FramedCocycles F a T Q e) = ZcS F a T Q e :=
  Submodule.span_eq (ZcS F a T Q e)
theorem span_dualSelmerCocycles₂ (F : Fld) (a : G → M ≃ₗ[k] M) (T Q u) : Submodule.span k (DualSelmerCocycles₃ F a T Q u) = ConstrainedCocycleSubmodule F a T Q u :=
  Submodule.span_eq (ConstrainedCocycleSubmodule F a T Q u)

theorem ex_B (F : Fld) (S : Finset (Ideal Zb)) (hS : ∀ P ∈ S, P.IsMaximal) : ∃ B : Finset ℕ,
    ∀ P : Ideal Zb, Off B P → Out F S P := by
  have : ∀ P ∈ S, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := fun P hP => by
    have := hS P hP
    have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
      (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
    refine ⟨p, hp, ?_⟩
    have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  choose! p hp using this
  refine ⟨S.image p, fun P h P' hP' ⟨g, _, e⟩ => h (p P') (Finset.mem_image_of_mem _ hP') (hp P' hP').1 ?_⟩
  rw [e]
  have := Ideal.smul_mem_pointwise_smul g _ _ (hp P' hP').2
  rwa [show g • ((p P' : ℕ) : Zb) = p P' from map_natCast (MulSemiringAction.toRingHom G Zb g) _] at this

theorem fin_Z {F : Fld} (hF : FiniteDimensional ℚ F) [Finite M] (hs : LocalLiftingRing.Sm (Gal F) a)
    (S : Finset (Ideal Zb)) (hS : ∀ P ∈ S, P.IsMaximal) : {c ∈ Z1 F a | ∀ P : Ideal Zb, P.IsMaximal →
      Out F S P → ∀ g : Gal F, (g : G) ∈ Ine P → c g = 0}.Finite := by
  obtain ⟨N, fd, hN⟩ := hs
  obtain ⟨B, hB⟩ := ex_B F S hS
  let K := F ⊔ N
  have le : Gal K ≤ Gal F := Gal_anti le_sup_left
  have : (Gal K).FiniteIndex := ⟨by
    rw [show (Gal K).index = _ from (IntermediateField.finrank_eq_fixingSubgroup_index Qb K).symm]
    exact Module.finrank_pos.ne'⟩
  have h1 := finHom K B M inferInstance
  let j : (Gal F → M) → (Gal K → M) × (Gal F ⧸ (Gal K).subgroupOf (Gal F) → M) := fun c =>
    (fun g => c ⟨g, le g.2⟩, fun q => c q.out⁻¹)
  refine Set.Finite.of_finite_image (f := j) ((h1.prod Set.finite_univ).subset ?_) fun c hc c' hc' e => ?_
  · rintro _ ⟨c, ⟨⟨c1, N', fd', c2⟩, c3⟩, rfl⟩
    refine ⟨⟨fun g h => (c1 ⟨g, le g.2⟩ ⟨h, le h.2⟩).trans ?_, ⟨N', fd', fun g hg => c2 _ hg⟩,
      fun P hP hO g hg => c3 P hP (hB P hO) _ hg⟩, trivial⟩
    rw [hN g (le g.2) (Gal_anti le_sup_right g.2)]; rfl
  · funext g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) g⁻¹
    have e1 : c n = c' n := congrFun (congrArg Prod.fst e) ⟨n, n.2⟩
    have e2 := congrFun (congrArg Prod.snd e) ((g⁻¹ : Gal F) : Gal F ⧸ (Gal K).subgroupOf (Gal F))
    simp only [j] at e2
    have : g = n * ((g⁻¹ : Gal F) : Gal F ⧸ (Gal K).subgroupOf (Gal F)).out⁻¹ := by rw [hn]; group
    rw [this, hc.1.1, hc'.1.1, e1, e2]

variable {E : Dat l} {M' : Type} [AddCommGroup M'] [Module k M'] {a' : G → M' ≃ₗ[k] M'}
  {B : M →ₗ[k] M' →ₗ[k] k} {Q : Finset (Ideal Zb)}
theorem finite_span_framedCocycles (hS : Setup l E.F k M M' a a' B E.T) (hQ : Reps E.F Q) (e : Ideal Zb → M) :
    Module.Finite k (Submodule.span k (FramedCocycles E.F a E.T Q e)) := by
  have := hS.fin
  have := hS.fd
  have : Finite M := Module.finite_of_finite k
  have h := fin_Z hS.tr.1 hS.sm (E.T ∪ Q) fun P hP => (Finset.mem_union.1 hP).elim (E.reps.1 P) (hQ.1 P)
  have : (FramedCocycles E.F a E.T Q e).Finite := (h.prod Set.finite_univ).subset fun z hz =>
    ⟨⟨hz.1, fun P hP hO => hz.2.2.1 P hP (fun P' h => hO P' (Finset.mem_union_left _ h))
      fun P' h => hO P' (Finset.mem_union_right _ h)⟩, trivial⟩
  exact Module.Finite.span_of_finite k this
theorem sm' (hS : Setup l E.F k M M' a a' B E.T) : LocalLiftingRing.Sm (Gal E.F) a' := by
  obtain ⟨N, fd, hN⟩ := hS.sm
  have : NeZero l := ⟨hS.prime.ne_zero⟩
  refine ⟨N ⊔ cyc l, inferInstance, fun g hg h => LinearEquiv.ext fun m' => ?_⟩
  rw [Gal_sup] at h
  refine sub_eq_zero.1 (hS.right _ fun m => ?_)
  have := hS.tw g hg 1 (fun ζ hζ => by rw [mem_Gal_cyc.1 h.2 ζ hζ, pow_one]) m m'
  rw [hN g hg h.1] at this
  simpa [sub_eq_zero] using this
theorem dualSelmerCocycles_finite₂ (hS : Setup l E.F k M M' a a' B E.T) (u) : (DualSelmerCocycles₃ E.F a' E.T Q u).Finite := by
  have := hS.fin
  have := hS.fd'
  have : Finite M' := Module.finite_of_finite k
  exact (fin_Z hS.tr.1 (sm' hS) E.T E.reps.1).subset fun z hz => ⟨hz.1, hz.2.1⟩
theorem finite_span_dualSelmerCocycles₂ (hS : Setup l E.F k M M' a a' B E.T) (u) :
    Module.Finite k (Submodule.span k (DualSelmerCocycles₃ E.F a' E.T Q u)) := Module.Finite.span_of_finite k (dualSelmerCocycles_finite₂ hS u)
theorem card_dualSelmerCocycles₂ (hS : Setup l E.F k M M' a a' B E.T) (u) : Nat.card (DualSelmerCocycles₃ E.F a' E.T Q u) =
    Nat.card k ^ finrank k (Submodule.span k (DualSelmerCocycles₃ E.F a' E.T Q u)) := by
  have := finite_span_dualSelmerCocycles₂ (Q := Q) hS u
  rw [← Module.natCard_eq_pow_finrank (K := k), span_dualSelmerCocycles₂]; rfl
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
open SplittingFieldTranslation
variable {l : ℕ} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  {E : Dat l} {M' : Type} [AddCommGroup M'] [Module k M'] {a' : G → M' ≃ₗ[k] M'}
  {B : M →ₗ[k] M' →ₗ[k] k} {Q : Finset (Ideal Zb)}

def FrQ (E : Dat l) (a : G → M ≃ₗ[k] M) (Q : Finset (Ideal Zb)) (e : Ideal Zb → M) : Set ((Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M)) :=
  {z | (z.1, fun P => z.2 (.inl P)) ∈ FramedCocycles E.F a E.T Q e ∧
    ∀ v, z.1 (E.c v) = a (E.c v) (z.2 (.inr v)) - z.2 (.inr v)}

theorem conj_same {c : G} (h : Conj c) : ∃ v, ∃ g ∈ Gal E.F, c = g * E.c v * g⁻¹ := by
  obtain ⟨φ, hφ⟩ := h
  let v := InfinitePlace.mk (φ.comp (algebraMap E.F Qb))
  obtain ⟨ψ, hv, hψ⟩ := E.hc v
  have : IsTotallyReal E.F := E.tr.2
  have e : ψ.comp (algebraMap E.F Qb) = φ.comp (algebraMap E.F Qb) := by
    rcases InfinitePlace.mk_eq_iff.1 hv with x | x
    · exact x
    · rw [← x]; exact (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _)).symm
  let _ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let s : G := (ψ.toRatAlgHom.restrictNormal' Qb)
  have hs : ∀ x, φ (s x) = ψ x := fun x => ψ.toRatAlgHom.restrictNormal_commutes Qb x
  refine ⟨v, s, mem_Gal.2 fun x hx => φ.injective ((hs x).trans (RingHom.congr_fun e ⟨x, hx⟩)), ?_⟩
  refine AlgEquiv.ext fun x => φ.injective ?_
  rw [hφ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, hψ, ← hs]
  exact congrArg _ (congrArg φ (s.apply_symm_apply x).symm)

set_option maxHeartbeats 800000 in
theorem pow_finrank_framedCocycles_le_card (hS : Setup l E.F k M M' a a' B E.T) (hQ : Reps E.F Q) (e : Ideal Zb → M) {ρ t : ℕ}
    (h4 : ∀ P ∈ Q, AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc (l ^ 2))) (hρ : ∀ c ∈ Gal E.F, Conj c → ρ ≤ rk a c)
    (ht : t = 0 ∨ t = 1 ∧ ∃ τ : M →ₗ[k] k, (∀ g ∈ Gal E.F, ∀ m, τ (a g m) = τ m) ∧
      ∃ c ∈ Gal E.F, Conj c ∧ ∃ m, m + a c m = 0 ∧ τ m ≠ 0) :
    Nat.card k ^ (finrank k (Submodule.span k (FramedCocycles E.F a E.T Q e)) + finrank ℚ E.F * ρ + t) ≤
      Nat.card (FrQ E a Q e) := by
  have := hS.fin
  have := hS.fd
  have hf := finite_span_framedCocycles hS hQ e
  rw [span_framedCocycles] at hf ⊢
  let A : InfinitePlace E.F → M →ₗ[k] M := fun v => LinearMap.id + (a (E.c v) : M →ₗ[k] M)
  have cc : ∀ v m, a (E.c v) (a (E.c v) m) = m := fun v m => by
    rw [← LinearEquiv.mul_apply, ← hS.hom _ (E.c v).2 _ (E.c v).2, WeilDeligneTheory.F.conj_sq (E.hc v), a_one hS.hom]; rfl
  have z1 : ∀ x ∈ Z1 E.F a, x 1 = 0 := fun x hx => by
    have := hx.1 1 1
    rw [mul_one, Subgroup.coe_one, a_one hS.hom] at this
    exact left_eq_add.1 this
  let Ψ : (ZcS E.F a E.T Q e × (InfinitePlace E.F → M)) →ₗ[k] ∀ v, LinearMap.ker (A v) :=
    { toFun := fun z v => ⟨z.1.1.1 (E.c v) - (a (E.c v) (z.2 v) - z.2 v), by
        have := z.1.2.1.1 (E.c v) (E.c v)
        rw [show E.c v * E.c v = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq (E.hc v)), z1 _ z.1.2.1] at this
        simp only [A, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          map_sub, cc]
        rw [eq_neg_of_add_eq_zero_right this.symm]; abel⟩
      map_add' := fun x y => funext fun v => Subtype.ext (by simp; abel)
      map_smul' := fun s x => funext fun v => Subtype.ext (by simp [smul_sub]) }
  have : Finite M := Module.finite_of_finite k
  have : Finite (ZcS E.F a E.T Q e) := Module.finite_of_finite k
  have fq : Finite (FrQ E a Q e) := Finite.of_injective (fun z : FrQ E a Q e =>
    ((⟨_, z.2.1⟩ : ZcS E.F a E.T Q e), z.1.2)) fun z z' h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Subtype.ext (Prod.ext (Prod.ext_iff.1 (Subtype.ext_iff.1 h1)).1 h2)
  have k1 : Nat.card (LinearMap.ker Ψ) ≤ Nat.card (FrQ E a Q e) :=
    Nat.card_le_card_of_injective (fun z => ⟨(z.1.1.1.1, Sum.elim z.1.1.1.2 z.1.2), z.1.1.2, fun v =>
      sub_eq_zero.1 (congrArg Subtype.val (congrFun z.2 v))⟩) fun z z' h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1 (funext fun P => congrFun h2 (Sum.inl P))))
        (funext fun v => congrFun h2 (Sum.inr v)))
  refine le_trans ?_ k1
  rw [Module.natCard_eq_pow_finrank (K := k) (V := LinearMap.ker Ψ)]
  refine Nat.pow_le_pow_right Nat.card_pos ?_
  have : IsTotallyReal E.F := E.tr.2
  have hc : Fintype.card (InfinitePlace E.F) = finrank ℚ E.F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero, IsTotallyReal.finrank]
  have r1 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at r1
  have r2 : finrank k (∀ v, LinearMap.ker (A v)) + Fintype.card (InfinitePlace E.F) * ρ ≤
      Fintype.card (InfinitePlace E.F) * finrank k M := by
    rw [finrank_pi_fintype, ← Finset.card_univ, ← smul_eq_mul, ← smul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have x := LinearMap.finrank_range_add_finrank_ker (A v)
    have y : ρ ≤ finrank k (LinearMap.range (A v)) := hρ _ (E.c v).2 (conj_c v)
    omega
  have r3 : finrank k (LinearMap.range Ψ) + t ≤ finrank k (∀ v, LinearMap.ker (A v)) := by
    rcases ht with rfl | ⟨rfl, τ, t1, c, hc, hc', m, m1, m2⟩
    · exact Submodule.finrank_le _
    refine Submodule.finrank_lt fun top => ?_
    have h2 : (2 : k) = 0 := by
      have := congrArg τ m1
      rw [map_add, t1 c hc, map_zero, ← two_mul] at this
      exact (mul_eq_zero.1 this).resolve_right m2
    have : CharP k l := (CharP.charP_iff_prime_eq_zero hS.prime).2 hS.char
    obtain rfl : l = 2 :=
      (Nat.prime_dvd_prime_iff_eq hS.prime Nat.prime_two).1 ((CharP.cast_eq_zero_iff k l 2).1 h2)
    obtain ⟨v, g, hg, rfl⟩ := conj_same (E := E) hc'
    have m3 : a g⁻¹ m ∈ LinearMap.ker (A v) := by
      have := congrArg (a g⁻¹) m1
      rwa [map_add, map_zero, ← LinearEquiv.mul_apply, ← hS.hom _ (inv_mem hg) _ hc,
        show g⁻¹ * (g * E.c v * g⁻¹) = E.c v * g⁻¹ by group, hS.hom _ (E.c v).2 _ (inv_mem hg)] at this
    obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 top (Pi.single v ⟨_, m3⟩)
    have R := recipNeg E.F E.c k (fun g => τ (z.1.1.1 g)) E.tr E.hc (fun x => by
      rw [two_smul, ← two_mul, h2, zero_mul]) (fun x y => by rw [z.1.2.1.1, map_add, t1 _ x.2])
      (let ⟨N, fd, h⟩ := z.1.2.1.2; ⟨N, fd, fun g hg => by rw [h g hg, map_zero]⟩) fun P hP => by
        by_cases hT : Out E.F E.T P
        · by_cases hQ' : Out E.F Q P
          · exact Or.inr (Or.inl fun g hg => by rw [z.1.2.2.2.1 P hP hT hQ' g hg, map_zero])
          · simp only [Out, not_forall, not_not] at hQ'
            obtain ⟨P', hP', s, hs, rfl⟩ := hQ'
            refine Or.inr (Or.inr fun g hg => mem_Gal_cyc.2 fun ζ hζ => ?_)
            have m : s⁻¹ * g * s ∈ AutomorphyLiftingStatement.loc E.F P' := Subgroup.mem_inf.2 ⟨by
              change (s⁻¹ * g * s) • P' = P'
              rw [mul_smul, mul_smul, show g • s • P' = s • P' from hg.1, inv_smul_smul],
              mul_mem (mul_mem (inv_mem hs) (Subgroup.mem_inf.1 hg).2) hs⟩
            have := mem_Gal_cyc.1 (h4 P' hP' m) (s⁻¹ ζ) (by rw [← map_pow, show ζ ^ 2 ^ 2 = 1 from hζ, map_one])
            simpa using this
        · simp only [Out, not_forall, not_not] at hT
          obtain ⟨P', hP', s, hs, rfl⟩ := hT
          refine Or.inl fun g hg => ?_
          let f : Gal E.F → k := fun g => τ (z.1.1.1 g)
          have fm : ∀ x y, f (x * y) = f x + f y := fun x y => by
            simp only [f]; rw [z.1.2.1.1, map_add, t1 _ x.2]
          have m : (((⟨s, hs⟩⁻¹ * g * ⟨s, hs⟩ : Gal E.F)) : G) ∈ Dec P' := by
            change s⁻¹ * g * s ∈ MulAction.stabilizer G P'
            rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, show (g : G) • s • P' = s • P' from hg,
              inv_smul_smul]
          have x : f (⟨s, hs⟩⁻¹ * g * ⟨s, hs⟩) = 0 := by
            simp only [f]; rw [z.1.2.2.1 ⟨P', hP'⟩ _ m, map_sub, t1 _ (Subtype.property _), sub_self]
          have y := fm ⟨s, hs⟩ (⟨s, hs⟩⁻¹ * g * ⟨s, hs⟩)
          rw [x, add_zero, ← mul_assoc, mul_inv_cancel_left, fm] at y
          exact add_eq_right.1 y
    have S : ∑ w, τ (Ψ z w).1 = 0 := by
      rw [← R]
      exact Finset.sum_congr rfl fun w _ => by simp [Ψ, t1 _ (E.c w).2]
    rw [hz, Finset.sum_eq_single v (fun w _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
      Pi.single_eq_same] at S
    exact m2 ((t1 _ (inv_mem hg) m).symm.trans S)
  rw [← hc]; omega
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
