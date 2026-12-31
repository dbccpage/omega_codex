import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part19
import Gln.ForMathlib.Compatibility.MemLp
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace U
variable {l : ℕ} {E : Dat l} (O : Obj E)
theorem off {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (h : Out E.F E.T P) (i : E.T) (γ : E.Γ) :
    γ • E.y i ≠ ProjectiveDimensionLeOneAt.ptK E P hP := fun e => by
  obtain ⟨g, rfl⟩ := E.p_surj γ
  rw [ProjectiveDimensionLeOneAt.y_eq, ProjectiveDimensionLeOneAt.smul_pt] at e
  obtain ⟨n, hn, e⟩ := ProjectiveDimensionLeOneAt.pt_same E _ _ e
  exact h i.1 i.2 ⟨n * g, mul_mem (ProjectiveDimensionLeOneAt.gal_le hn) g.2, by rw [e, mul_smul]⟩
end U
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F NumberField IsDedekindDomain
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace CharacterInjectivity₂
theorem localOrder_principalIdele_eq_ord {K : Fld} [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    od (evI v (principalIdele₃ K u)) = ord v u := by
  rw [ideleComponent_principalIdele]
  show -WithZero.log (Valued.v (algebraMap K (AdicCompletionAt v) (u : K))) = _
  rw [val_alg]; rfl
end CharacterInjectivity₂
end GaloisCohomology
end GaloisLiftingCohomology
namespace GaloisLiftingCohomology
namespace GaloisCohomology
open CharacterInjectivity₂
theorem dualZ : T.DualZ := by
  intro l E k M M' _ _ _ _ _ a a' B Q e w hS _ hQ hcyc hfix hpow
  have := Fact.mk hS.prime
  obtain ⟨ζ, hζ, lam, hlam, hb⟩ := exists_psi hS
  let th := (Equiv.ofBijective _ hb).symm
  have pt : ∀ μ, psi ζ hζ lam B (th μ) = μ := (Equiv.ofBijective _ hb).apply_symm_apply
  have ps0 : psi ζ hζ lam B 0 = 0 := AddMonoidHom.ext fun m => by
    rw [psi_apply, map_zero, map_zero, map_zero]; rfl
  have th0 : th 0 = 0 := by
    rw [← ps0]; exact (Equiv.ofBijective _ hb).symm_apply_apply 0
  refine ⟨fun φ g => th (φ g), ?_⟩
  intro S
  refine ⟨fun φ _ ψ _ h => funext fun g => (Equiv.ofBijective _ hb).symm.injective (congrFun h g),
    fun φ hφ => ?_⟩
  obtain ⟨hcoc, htor, hkum⟩ := hφ
  choose α b hαb hgal hord hloc using hkum
  have tor : ∀ g m, ((Additive.toMul (φ g m) : Qbˣ) : Qb) ^ l = 1 := fun g m => by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, htor g m]; rfl
  have kill : ∀ (g : Gal E.F) m, (g : G) ∈ Gal E.K → (g : G) (α m : Qb) = α m → φ g m = 0 := by
    intro g m hgK hf
    have h1 := hgal m g hgK
    rw [hf] at h1
    have h2 : ((Additive.toMul (φ g m) : Qbˣ) : Qb) = 1 :=
      mul_right_cancel₀ (α m).ne_zero (h1.trans (one_mul _).symm)
    apply Additive.toMul.injective
    exact Units.ext h2
  have kill' : ∀ g : Gal E.F, (∀ m, φ g m = 0) → th (φ g) = 0 := fun g h => by
    rw [show φ g = 0 from AddMonoidHom.ext h, th0]
  refine ⟨⟨fun g h => ?_, ?_⟩, fun P hP hout g hg => ?_, fun P hPQ g hfr => ?_⟩
  · 
    apply (Equiv.ofBijective _ hb).injective
    change psi ζ hζ lam B (th _) = psi ζ hζ lam B (_ + _)
    rw [pt, psi_add, pt]
    refine AddMonoidHom.ext fun m => ?_
    apply Additive.toMul.injective
    apply Units.ext
    rw [AddMonoidHom.add_apply, toMul_add, Units.val_mul, psi_tw ζ hζ hS lam g.2, pt, hcoc]
  · 
    have := hS.fin
    have := hS.fd
    have : Finite M := Module.finite_of_finite k
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range fun m => (α m : Qb))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    refine ⟨E.K ⊔ IntermediateField.adjoin ℚ (Set.range fun m => (α m : Qb)), inferInstance, fun g hg => ?_⟩
    have hgK : (g : G) ∈ Gal E.K := Gal_anti le_sup_left hg
    exact kill' g fun m => kill g m hgK (mem_Gal.1 (Gal_anti le_sup_right hg) _
      (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩))
  · 
    have := hP
    have hgK : (g : G) ∈ Gal E.K := E.unr P hP hout ⟨hg, g.2⟩
    refine kill' g fun m => kill g m hgK ?_
    refine inertia_fixes_root_of_dvd_ord₂ (hS.ell P hP hout) (b m) ?_ (hαb m) hgK hg
    have hv := hord m (placeUnderMaximalIdeal₂ E.K P) (fun i γ => U.off hP hout i γ)
    rwa [localOrder_principalIdele_eq_ord] at hv
  · 
    obtain ⟨hPmax, hPout, hPw⟩ := hQ P hPQ
    have := hPmax
    have hloc' : (g : G) ∈ TC9.loc E.F P := WeilGroupLocal.frob_loc hfr
    have hcg : (g : G) ∈ Gal (TC9.cyc l) := hcyc P hPQ hloc'
    have hμ : ∀ z : Qb, z ^ l = 1 → (g : G) z = z := fun z hz =>
      mem_Gal.1 hcg z (IntermediateField.subset_adjoin _ _ hz)
    obtain ⟨n, hn, hgn⟩ := hpow P hPQ g hloc'
    show B (e P) (th (φ g)) = 0
    refine B_zero ζ hζ lam B hlam _ _ fun t => ?_
    rw [pt]
    have hm : a g (t • e P) = t • e P := by rw [map_smul, hfix P hPQ g hloc']
    have hinv : (a g)⁻¹ (t • e P) = t • e P := by
      nth_rewrite 1 [← hm]; exact (a g).symm_apply_apply _
    have hpw : ∀ j, 1 ≤ j → φ (g ^ j) (t • e P) = j • φ g (t • e P) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [pow_succ', succ_nsmul']
        apply Additive.toMul.injective
        apply Units.ext
        rw [hcoc, hinv, hμ _ (tor _ _), ih, toMul_add, Units.val_mul]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero l)
    obtain ⟨z, hz⟩ := hloc (t • e P) P hPQ ⟨t, rfl⟩
    rw [ideleComponent_principalIdele] at hz
    obtain ⟨c, hc⟩ := TB9.approx (w P) (b (t • e P)) z hz
    have hw : placeUnderMaximalIdeal₂ E.K P = w P := HeightOneSpectrum.ext hPw
    rw [← hw] at hc
    have hgnK : ((g ^ n : Gal E.F) : G) ∈ Gal E.K := by rw [Subgroup.coe_pow]; exact hgn
    have hfixα : ((g ^ n : Gal E.F) : G) (α (t • e P) : Qb) = α (t • e P) := by
      refine WeilGroupLocal.B.root_fixed_of_approximation (hS.ell P hPmax hPout) (b (t • e P)) hc (hαb _) hgnK ?_ fun x hx => ?_
      · rw [Subgroup.coe_pow]; exact pow_mem hloc'.1 n
      · apply NumberField.RingOfIntegers.ext
        rw [Subgroup.coe_pow]
        exact mem_Gal.1 (pow_mem hcg n) _ (IntermediateField.subset_adjoin _ _
          (show (x : Qb) ^ l = 1 by exact_mod_cast congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) hx))
    have h0 := kill (g ^ n) (t • e P) hgnK hfixα
    rw [hpw n hn1] at h0
    have d1 := addOrderOf_dvd_of_nsmul_eq_zero h0
    have d2 := addOrderOf_dvd_of_nsmul_eq_zero (htor g (t • e P))
    have cop : Nat.Coprime n l :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hS.prime).2 hn)
    have d3 := Nat.dvd_gcd d1 d2
    rw [Nat.Coprime.gcd_eq_one cop] at d3
    simpa using addOrderOf_dvd_iff_nsmul_eq_zero.1 d3
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicPlaces
open TB9 TC9 WeilGroupLocal
theorem exists_conjAt (k : Fld) (w : InfinitePlace k) : ∃ c, IsConjAt k w c := by
  obtain ⟨φ, h⟩ := exists_ext k w.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  exact ⟨c, φ, by rw [show φ.comp (algebraMap k Qb) = w.embedding from RingHom.ext h, w.mk_embedding], hc⟩
theorem conjAt_mem {k : Fld} {w : InfinitePlace k} (hw : w.IsReal) {c} (h : IsConjAt k w c) : c ∈ Gal k := by
  obtain ⟨φ, rfl, h⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ((h x).trans ?_)
  exact RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hw) ⟨x, hx⟩
end AdelicPlaces
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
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
    {B : M →ₗ[k] M' →ₗ[k] k} {T : Finset (Ideal AlgebraicIntegers₂)} (hS : Setup l F k M M' a a' B T) (N₀ : Fld)
    (h0 : FiniteDimensional ℚ N₀) (h1 : ∀ g ∈ Gal F, ∀ h ∈ Gal F, h ∈ Gal N₀ → g * h * g⁻¹ ∈ Gal N₀)
    (h2 : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → InertiaSubgroupOver F P ≤ Gal N₀) :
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
    ⟨⟨_, AdelicPlaces.conjAt_mem (hS.tr.2.isReal v) (AdelicPlaces.exists_conjAt F v).choose_spec⟩,
      (AdelicPlaces.exists_conjAt F v).choose_spec⟩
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
  have hunr : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → InertiaSubgroupOver F P ≤ Gal K := fun P hP hO g hg => by
    rw [e]
    have : P.IsMaximal := hP
    refine ⟨hg.2, h2 P hP hO hg, hS.unr P hP hO g ⟨hg.1, hg.2⟩, mem_Gal_cyc.2 fun z hz => ?_⟩
    refine WeilGroupLocal.inertia_fixes_rootOfUnity₂ (P := P) ?_ hz hg.1
    intro hm
    rw [Nat.cast_pow] at hm
    exact hS.ell P hP hO (this.isPrime.mem_of_pow_mem 2 hm)
  have hmu : IdelicClassFields.ContainsRootsOfUnity K (l ^ 2) := fun z hz => (mK z).2 fun g hg => mem_Gal_cyc.1 hg.2.2.2 z hz
  let E : Dat l := ⟨F, K, T, hl, hS.tr, fd, hgal, hmu, hS.reps, hS.ell, hunr, fun v => (hcx v).choose,
    fun v => (hcx v).choose_spec⟩
  refine ⟨E, rfl, rfl, fun g hg => ?_⟩
  change g ∈ Gal K ↔ _
  rw [e]
  exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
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
def AdmissibleModule (_h : Adm E a) : Type := M
variable {E a} (h : Adm E a)
local instance addCommGroup_admissibleModule : AddCommGroup (AdmissibleModule E a h) := inferInstanceAs (AddCommGroup M)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule.addCommGroup_admissibleModule
local instance module_admissibleModule : Module k (AdmissibleModule E a h) := inferInstanceAs (Module k M)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule.module_admissibleModule
def AdmissibleModule.rep : E.Γ →* Module.End ℤ M where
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
local instance groupRingModule_admissibleModule : Module (IntGroupRing E.Γ) (AdmissibleModule E a h) :=
  Module.compHom M (MonoidAlgebra.lift ℤ (Module.End ℤ M) E.Γ (AdmissibleModule.rep h)).toRingHom
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule.groupRingModule_admissibleModule
theorem AdmissibleModule.smul (γ : E.Γ) (m : AdmissibleModule E a h) : o γ • m = a (sec E γ) m := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ M) E.Γ (AdmissibleModule.rep h) (MonoidAlgebra.of ℤ E.Γ γ)) m = _
  rw [MonoidAlgebra.lift_of]; rfl
theorem AdmissibleModule.smul_p (g : Gal E.F) (m : AdmissibleModule E a h) : o (E.p g) • m = a g m := by
  rw [AdmissibleModule.smul, h.eq (p_sec E _)]
local instance smulCommClass_admissibleModule : SMulCommClass (IntGroupRing E.Γ) k (AdmissibleModule E a h) where
  smul_comm x c m := by
    induction x using MonoidAlgebra.induction_on with
    | of γ => change o γ • c • m = c • o γ • m; rw [AdmissibleModule.smul, AdmissibleModule.smul]; exact map_smul _ c m
    | add x y hx hy => rw [add_smul, add_smul, hx, hy, smul_add]
    | smul n x hx => rw [smul_assoc, smul_assoc, hx, smul_comm]
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule.smulCommClass_admissibleModule
local instance finite_admissibleModule [Finite k] [Module.Finite k M] : Finite (AdmissibleModule E a h) := Module.finite_of_finite k (M := M)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule.finite_admissibleModule
theorem sub1 {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (x : R) (m : N) :
    (x - 1) • m = x • m - m := by rw [sub_smul, one_smul]
theorem cocycle_add_smul_sub_eq {Γ Y : Type} [Group Γ] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] (x y w : Y) (u v : Γ) :
    x + o u • y - (o u * o v - 1) • w = (x - (o u - 1) • w) + o u • (y - (o v - 1) • w) := by
  simp only [smul_sub, sub_smul, mul_smul, one_smul]; abel
section d
variable {E : Dat l} (O : Obj E) (hF : O.IsClassFormationData)
abbrev SplittingModule : Type := Sp E.p E.D O.ρ
abbrev BoundaryModule : Type := BB E.p O.r E.c E.T
def dm : SplittingModule O →ₗ[IntGroupRing E.Γ] BoundaryModule O :=
  Sp.lift (bX E.p O.r E.c E.T ∘ₗ O.Φ)
    (fun i g => bd E.p O.r E.c E.T g - (o (E.p g) - 1) • bb E.p O.r E.c E.T (Sum.inl i))
    (fun i g h => by
      rw [Subgroup.coe_mul, bd_mul, map_mul, map_mul]
      exact cocycle_add_smul_sub_eq _ _ _ _ _)
    (fun i n hn => by
      have e1 : o (E.p (n : Gal E.F)) = 1 := by rw [hn, map_one]
      rw [e1, sub_self, zero_smul, sub_zero, bd_ker _ hn]
      exact congrArg _ (hF.ρ_Φ i n.1 n.2 hn).symm)
theorem boundaryDifferential_inclusion (u) : dm O hF (inJ E.p E.D O.ρ u) = bX E.p O.r E.c E.T (O.Φ u) := Sp.splittingLift_inclusion _ _ _ _ _
theorem boundaryDifferential_localCocycle (i g) : dm O hF (dd E.p E.D O.ρ i g) =
    bd E.p O.r E.c E.T g - (o (E.p g) - 1) • bb E.p O.r E.c E.T (Sum.inl i) := Sp.splittingLift_localCocycle _ _ _ _ _ _
end d
section data
variable {O : Obj E} {hF : O.IsClassFormationData}
def dat (f : BoundaryModule O →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h) : (Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M) :=
  (fun g => f (bd E.p O.r E.c E.T g), fun s => f (bb E.p O.r E.c E.T s))
end data
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace U
open AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} {k M M' : Type} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
theorem conj_c (v : InfinitePlace E.F) : Conj (E.c v : G) := let ⟨φ, _, h⟩ := E.hc v; ⟨φ, h⟩
end U
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Matrix
open TB9 TC9
namespace GaloisHomRestriction
variable {m l : ℕ} [Fact l.Prime] {P : Ideal AlgebraicIntegers₂}
noncomputable def galHom {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : H →* M :=
  MonoidHom.mk' (fun g => r g) fun a b => h a a.2 b b.2
lemma gal_cut {k N : Fld} (fd : FiniteDimensional ℚ N) {A : Type} [Group A] [Finite A] {σ : G → A}
    (h : IsHom (Gal k) σ) (hN : ∀ g ∈ Gal N, g ∈ Gal k ∧ σ g = 1) :
    ∃ Ω : Fld, FiniteDimensional ℚ Ω ∧ k ≤ Ω ∧ k.relfinrank Ω ≤ Nat.card A ∧
      ∀ g ∈ Gal k, g ∈ Gal Ω ↔ σ g = 1 := by
  let ξ := galHom h
  let H : Subgroup G := ξ.ker.map (Gal k).subtype
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal N)
    (fun g hg => ⟨⟨g, (hN g hg).1⟩, (hN g hg).2, rfl⟩) (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have hm : ∀ g : Gal k, (g : G) ∈ Gal k' ↔ ξ g = 1 := fun g => by
    rw [e]; simp [H]
  have hs : (Gal k').subgroupOf (Gal k) = ξ.ker := by
    ext g; exact hm g
  have hle : k ≤ k' := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, -, rfl⟩; exact mem_Gal.1 g.2 x hx
  have fd' : FiniteDimensional ℚ k' :=
    (InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e])
  refine ⟨k', fd', hle, ?_, fun g hg => hm ⟨g, hg⟩⟩
  rw [(relfinrank_eq hle).1, Subgroup.relIndex, hs, Subgroup.index_ker]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective
end GaloisHomRestriction
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
lemma van {K : Fld} (hK : FiniteDimensional ℚ K) (B : Finset ℕ) {A : Type} [AddCommGroup A]
    [Finite A] {NB : Fld}
    (hNB : ∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ Nat.card A →
      (∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Off B P → Ine P ⊓ Gal K ≤ Gal Ω) → Ω ≤ NB)
    (f : Gal K → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0)
    (hI : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0) :
    ∀ g : Gal K, (g : G) ∈ Gal NB → f g = 0 := by
  obtain ⟨N, fN, hN⟩ := hN
  let σ : G → Multiplicative A := fun g =>
    if h : g ∈ Gal K then Multiplicative.ofAdd (f ⟨g, h⟩) else 1
  have hσ : ∀ g : Gal K, σ g = Multiplicative.ofAdd (f g) := fun g => by simp [σ]
  have hom : IsHom (Gal K) σ := fun a ha b hb => by
    rw [hσ ⟨a * b, mul_mem ha hb⟩, hσ ⟨a, ha⟩, hσ ⟨b, hb⟩, ← ofAdd_add]
    exact congrArg _ (hf ⟨a, ha⟩ ⟨b, hb⟩)
  have fd : FiniteDimensional ℚ ((N ⊔ K : Fld)) := inferInstance
  obtain ⟨Ω, fΩ, hle, hr, hΩ⟩ := GaloisHomRestriction.gal_cut fd hom fun g hg => by
    rw [Gal_sup] at hg
    have hg := Subgroup.mem_inf.1 hg
    refine ⟨hg.2, ?_⟩
    rw [hσ ⟨g, hg.2⟩, hN ⟨g, hg.2⟩ hg.1]; rfl
  have hle' := hNB Ω fΩ hle (by rwa [Nat.card_congr (Multiplicative.toAdd (α := A))] at hr) fun P hP hB g hg => by
    refine (hΩ g hg.2).2 ?_
    rw [hσ ⟨g, hg.2⟩, hI P hP hB ⟨g, hg.2⟩ hg.1]; rfl
  intro g hg
  have h1 := (hΩ g g.2).1 (Gal_anti hle' hg)
  rw [hσ g] at h1
  exact h1
end GroupRingRepresentationModule
theorem finHom : T.FinHom := by
  intro K B A _ _ hK
  obtain ⟨NB, fNB, hNB⟩ := WeilGroupLocal.hermite K B (Nat.card A) hK
  let M : Fld := NB ⊔ K
  have fM : FiniteDimensional ℚ M := inferInstance
  have hKM : K ≤ M := le_sup_right
  obtain ⟨hn, hn0⟩ := relfinrank_eq hKM
  let Q := Gal K ⧸ (Gal M).subgroupOf (Gal K)
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hn] at hn0; exact hn0)
  let Φ : (Gal K → A) → (Q → A) := fun f q => f q.out
  refine Set.Finite.of_finite_image (f := Φ) (Set.toFinite _) ?_
  rintro f₁ ⟨h₁, n₁, i₁⟩ f₂ ⟨h₂, n₂, i₂⟩ e
  have v₁ := GroupRingRepresentationModule.van hK B hNB f₁ h₁ n₁ i₁
  have v₂ := GroupRingRepresentationModule.van hK B hNB f₂ h₂ n₂ i₂
  funext g
  have hq : (QuotientGroup.mk g : Q).out⁻¹ * g ∈ (Gal M).subgroupOf (Gal K) :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hq' : ((((QuotientGroup.mk g : Q).out⁻¹ * g : Gal K)) : G) ∈ Gal NB := by
    exact Gal_anti (le_sup_left : NB ≤ M) (Subgroup.mem_subgroupOf.1 hq)
  have e' := congrFun e (QuotientGroup.mk g)
  have k₁ := h₁ (QuotientGroup.mk g : Q).out ((QuotientGroup.mk g : Q).out⁻¹ * g)
  have k₂ := h₂ (QuotientGroup.mk g : Q).out ((QuotientGroup.mk g : Q).out⁻¹ * g)
  rw [mul_inv_cancel_left] at k₁ k₂
  rw [k₁, k₂, v₁ _ hq', v₂ _ hq']
  exact congrArg (· + 0) e'
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
variable {k : Fld} [NumberField k] {A : Type} [AddCommGroup A]
def chi (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h) : Gal k →* Multiplicative A :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) fun a b => by rw [hf]; rfl
lemma chi_apply (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h) (g : Gal k) :
    chi f hf g = Multiplicative.ofAdd (f g) := rfl
lemma chi_cont [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → f g = 0) :
    Continuous (chi f hf) := by
  obtain ⟨N, fN, hN⟩ := hN
  refine continuous_of_continuousAt_one (chi f hf) ?_
  rw [ContinuousAt, map_one, nhds_discrete (Multiplicative A), tendsto_pure]
  exact Filter.mem_of_superset (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds
    (show ((1 : Gal k) : G) ∈ Gal N from one_mem _)) fun g hg => by
      simp [chi_apply, hN g hg]
lemma cut (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → f g = 0) :
    ∃ Ω : Fld, FiniteDimensional ℚ Ω ∧ k ≤ Ω ∧ ∀ g : Gal k, ((g : G) ∈ Gal Ω ↔ f g = 0) := by
  obtain ⟨N, fN, hN⟩ := hN
  let ξ := chi f hf
  let H : Subgroup G := ξ.ker.map (Gal k).subtype
  have fd : FiniteDimensional ℚ ((N ⊔ k : Fld)) := inferInstance
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal (N ⊔ k))
    (fun g hg => by
      rw [Gal_sup] at hg
      have hg := Subgroup.mem_inf.1 hg
      exact ⟨⟨g, hg.2⟩, by simp [ξ, chi_apply, hN ⟨g, hg.2⟩ hg.1], rfl⟩) (isOpen_Gal _)
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have hle : k ≤ k' := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, -, rfl⟩; exact mem_Gal.1 g.2 x hx
  have fd' : FiniteDimensional ℚ k' :=
    (InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e])
  refine ⟨k', fd', hle, fun g => ?_⟩
  rw [e]
  simp [H, ξ, chi_apply]
lemma loc_one [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (hA : ∀ a : A, 2 • a = 0) (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → f g = 0)
    (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) (hb : (b : v.adicCompletion k) = -1)
    (P : Ideal AlgebraicIntegers₂) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (h : (∀ g : Gal k, (g : G) ∈ Dec P → f g = 0) ∨ (∀ g : Gal k, (g : G) ∈ Ine P → f g = 0) ∨
      TC9.loc k P ≤ Gal (cyc 4)) :
    hecke k (chi f hf) (atI v b) = 1 := by
  have hχ := chi_cont f hf hN
  let x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨g, hg⟩ := WeilGroupLocal.F.toAb_surj (localArtinMap x b)
  have e1 : hecke k (chi f hf) (atI v b) = (chi f hf ⟨g, g.2.2⟩)⁻¹ :=
    WeilGroupLocal.F.hecke_spec hχ _ _ ((WeilGroupLocal.F.globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1 v P hP ho b _ g (isLocalIdeleAt_localIdele v b) hg)
  rw [e1, inv_eq_one, chi_apply, ofAdd_eq_one]
  rcases h with h | h | h
  · exact h _ g.2.1
  · obtain ⟨Ω, fΩ, hle, hΩ⟩ := cut f hf hN
    let y : Pt := ptP Ω fΩ P hP
    have hxy : x.FieldWithPlaceLe y := ⟨hle, rfl⟩
    have hAb : x.IsAbelianLocalExtension y := ⟨hxy, fun a ha c hc => by
      replace ha := Subgroup.mem_inf.1 ha
      replace hc := Subgroup.mem_inf.1 hc
      exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (mul_mem ha.1 hc.1) (inv_mem ha.1))
      (inv_mem hc.1), (hΩ ⟨_, mul_mem (mul_mem (mul_mem ha.2 hc.2) (inv_mem ha.2)) (inv_mem hc.2)⟩).2
      (by
        rw [← ofAdd_eq_one, ← chi_apply f hf]
        change chi f hf (⟨a, ha.2⟩ * ⟨c, hc.2⟩ * (⟨a, ha.2⟩ : Gal k)⁻¹ * (⟨c, hc.2⟩ : Gal k)⁻¹) = 1
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])⟩⟩
    have hII : InertiaSubgroupOver x.k x.P ≤ y.D := fun t ht =>
      Subgroup.mem_inf.2 ⟨Ine_le_Dec P ht.1, (hΩ ⟨t, ht.2⟩).2 (h ⟨t, ht.2⟩ ht.1)⟩
    have hu : b ∈ WeilGroupLocal.F.LocalUnitGroup x.v := by
      show WeilGroupLocal.F.od b = 0
      simp [WeilGroupLocal.F.od, hb]
    have hnm := IdelicClassFields.locUnr IdelicClassFields.herbrand_holds x y hxy hII b hu
    have := ((WeilGroupLocal.F.phi_spec IdelicClassFields.classFieldTheoryStatements_holds.lr x).2 y hAb).1 b g hg
    exact (hΩ ⟨g, g.2.2⟩).1 (this.2 hnm).2
  · have fdy : FiniteDimensional ℚ ((k ⊔ cyc 4 : Fld)) := by
      have := TC9.fd_cyc (n := 4) (by norm_num); infer_instance
    let y : Pt := ptP (k ⊔ cyc 4) fdy P hP
    have hxy : x.FieldWithPlaceLe y := ⟨le_sup_left, rfl⟩
    have e : y.D = x.D := Subgroup.ext fun t => by
      change t ∈ Dec P ⊓ Gal (k ⊔ cyc 4) ↔ t ∈ Dec P ⊓ Gal k
      rw [Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf]
      exact ⟨fun ht => ⟨ht.1, ht.2.1⟩, fun ht => ⟨ht.1, ht.2, h (Subgroup.mem_inf.2 ht)⟩⟩
    obtain ⟨Φ, -⟩ := IdelicClassFields.D.deg1 IdelicClassFields.classFieldTheoryStatements_holds hxy e
    obtain ⟨i, hi⟩ : ∃ i : Qb, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
    have hi4 : i ∈ (k ⊔ cyc 4 : Fld) := (le_sup_right : cyc 4 ≤ k ⊔ cyc 4)
      (IntermediateField.subset_adjoin ℚ _ (show i ^ 4 = 1 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; norm_num))
    let ι : y.K := algebraMap y.k y.K ⟨i, hi4⟩
    have hι : ι ^ 2 = -1 := by
      rw [← map_pow, show (⟨i, hi4⟩ : y.k) ^ 2 = -1 from Subtype.ext hi, map_neg, map_one]
    have hs : (Φ.symm ι) ^ 2 = -1 := by rw [← map_pow, hι, map_neg, map_one]
    have hs0 : Φ.symm ι ≠ 0 := fun h0 => by
      rw [h0] at hs; norm_num at hs
    have hbs : b = Units.mk0 _ hs0 ^ 2 := Units.ext (by simp [hb, hs])
    let χD : x.D →* Multiplicative A := (chi f hf).comp (Subgroup.inclusion inf_le_right)
    have hχD : Continuous χD := hχ.comp (continuous_subtype_val.subtype_mk _)
    obtain ⟨Ψ, -, hΨ⟩ := ab_lift χD hχD
    have h1 : χD g = 1 := by
      rw [← hΨ, ← hg, hbs, map_pow, map_pow]
      rw [← toAdd_eq_zero, toAdd_pow, hA]
    exact ofAdd_eq_one.1 h1
end GroupRingRepresentationModule
theorem recipNeg : T.RecipNeg := by
  intro k _ c A _ f hTR hc hA hf hN hloc
  let _ : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  have hχ := GroupRingRepresentationModule.chi_cont f hf hN
  obtain ⟨Φ, h1, -, h3⟩ := WeilGroupLocal.F.hecke_lift hχ
  have hμc : Continuous (hecke k (GroupRingRepresentationModule.chi f hf)) :=
    (continuous_of_discreteTopology.comp (h1.comp (WeilGroupLocal.F.globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).1)).congr
      fun a => (h3 a).symm
  have hμp : ∀ u, hecke k (GroupRingRepresentationModule.chi f hf) (principalIdele₃ k u) = 1 := fun u => by
    simpa using WeilGroupLocal.F.hecke_spec hχ _ 1 ((IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1 u)
  obtain ⟨hR, hC⟩ := WeilGroupLocal.hecke_inf IdelicClassFields.classFieldTheoryStatements_holds.gr k hχ
  have hv : ∀ v, hecke k (GroupRingRepresentationModule.chi f hf) (atI v (evI v (principalIdele₃ k (-1)))) = 1 := fun v => by
    obtain ⟨P, hP, ho⟩ := WeilGroupLocal.exists_over k v
    exact GroupRingRepresentationModule.loc_one hA f hf hN v _ (by rw [ideleComponent_principalIdele]; simp) P hP ho (hloc P hP)
  have hfin : hecke k (GroupRingRepresentationModule.chi f hf) ((1, (principalIdele₃ k (-1)).2)) = 1 := by
    have t := (hμc.tendsto _).comp (tends_prod (principalIdele₃ k (-1)))
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun S => ?_)
    simp only [Function.comp, map_prod, hv, Finset.prod_const_one]
  have hre : ∀ w : {w : InfinitePlace k // w.IsReal},
      hecke k (GroupRingRepresentationModule.chi f hf) (atR w ((principalIdele₃ k (-1)).1.1 w)) = GroupRingRepresentationModule.chi f hf (c w.1) := fun w =>
    (hR w _).2 (by simp [principalIdele₃]) (c w.1) (hc w.1)
  have key := hμp (-1)
  rw [idele_eq_real_mul_complex_mul_finite (principalIdele₃ k (-1)), map_mul, map_mul, map_prod, hfin, hC, mul_one, mul_one] at key
  simp only [hre, GroupRingRepresentationModule.chi_apply] at key
  have hs : ∑ w : {w : InfinitePlace k // w.IsReal}, f (c w.1) = 0 := by
    rw [← ofAdd_eq_one, ofAdd_sum]; exact key
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun v => hTR.2.isReal v) _ _ fun _ => rfl).symm.trans hs
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace U
open AdmissibleGaloisModule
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
def ZcS (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal AlgebraicIntegers₂)) (e : Ideal AlgebraicIntegers₂ → M) :
    Submodule k ((Gal F → M) × (T → M)) where
  carrier := SelmerCocyclePairs₂ F a T Q e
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
def DualSelmerCocycles₂ (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal AlgebraicIntegers₂)) (u : Ideal AlgebraicIntegers₂ → M →ₗ[k] k) :
    Submodule k (Gal F → M) where
  carrier := DualSelmerCocycles F a T Q u
  zero_mem' := ⟨(Z1S F a).zero_mem, by simp, by simp⟩
  add_mem' := fun {x y} ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨(Z1S F a).add_mem a1 b1,
    fun P h1 h2 g h => by simp [a2 P h1 h2 g h, b2 P h1 h2 g h],
    fun P hP g h => by simp [a3 P hP g h, b3 P hP g h]⟩
  smul_mem' := fun s x ⟨a1, a2, a3⟩ => ⟨(Z1S F a).smul_mem s a1,
    fun P h1 h2 g h => by simp [a2 P h1 h2 g h], fun P hP g h => by simp [a3 P hP g h]⟩
theorem span_selmerCocyclePairs (F : Fld) (a : G → M ≃ₗ[k] M) (T Q e) : Submodule.span k (SelmerCocyclePairs₂ F a T Q e) = ZcS F a T Q e :=
  Submodule.span_eq (ZcS F a T Q e)
theorem span_dualSelmerCocycles (F : Fld) (a : G → M ≃ₗ[k] M) (T Q u) : Submodule.span k (DualSelmerCocycles F a T Q u) = DualSelmerCocycles₂ F a T Q u :=
  Submodule.span_eq (DualSelmerCocycles₂ F a T Q u)
theorem ex_B (F : Fld) (S : Finset (Ideal AlgebraicIntegers₂)) (hS : ∀ P ∈ S, P.IsMaximal) : ∃ B : Finset ℕ,
    ∀ P : Ideal AlgebraicIntegers₂, Off B P → Out F S P := by
  have : ∀ P ∈ S, ∃ p : ℕ, p.Prime ∧ (p : AlgebraicIntegers₂) ∈ P := fun P hP => by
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
  rwa [show g • ((p P' : ℕ) : AlgebraicIntegers₂) = p P' from map_natCast (MulSemiringAction.toRingHom G AlgebraicIntegers₂ g) _] at this
theorem fin_Z {F : Fld} (hF : FiniteDimensional ℚ F) [Finite M] (hs : InducedEmbeddings.IsFiniteLevelOn (Gal F) a)
    (S : Finset (Ideal AlgebraicIntegers₂)) (hS : ∀ P ∈ S, P.IsMaximal) : {c ∈ Z1 F a | ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal →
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
  {B : M →ₗ[k] M' →ₗ[k] k} {Q : Finset (Ideal AlgebraicIntegers₂)}
theorem finite_span_selmerCocyclePairs (hS : Setup l E.F k M M' a a' B E.T) (hQ : Reps E.F Q) (e : Ideal AlgebraicIntegers₂ → M) :
    Module.Finite k (Submodule.span k (SelmerCocyclePairs₂ E.F a E.T Q e)) := by
  have := hS.fin
  have := hS.fd
  have : Finite M := Module.finite_of_finite k
  have h := fin_Z hS.tr.1 hS.sm (E.T ∪ Q) fun P hP => (Finset.mem_union.1 hP).elim (E.reps.1 P) (hQ.1 P)
  have : (SelmerCocyclePairs₂ E.F a E.T Q e).Finite := (h.prod Set.finite_univ).subset fun z hz =>
    ⟨⟨hz.1, fun P hP hO => hz.2.2.1 P hP (fun P' h => hO P' (Finset.mem_union_left _ h))
      fun P' h => hO P' (Finset.mem_union_right _ h)⟩, trivial⟩
  exact Module.Finite.span_of_finite k this
theorem sm' (hS : Setup l E.F k M M' a a' B E.T) : InducedEmbeddings.IsFiniteLevelOn (Gal E.F) a' := by
  obtain ⟨N, fd, hN⟩ := hS.sm
  have : NeZero l := ⟨hS.prime.ne_zero⟩
  refine ⟨N ⊔ cyc l, inferInstance, fun g hg h => LinearEquiv.ext fun m' => ?_⟩
  rw [Gal_sup] at h
  refine sub_eq_zero.1 (hS.right _ fun m => ?_)
  have := hS.tw g hg 1 (fun ζ hζ => by rw [mem_Gal_cyc.1 h.2 ζ hζ, pow_one]) m m'
  rw [hN g hg h.1] at this
  simpa [sub_eq_zero] using this
theorem dualSelmerCocycles_finite (hS : Setup l E.F k M M' a a' B E.T) (u) : (DualSelmerCocycles E.F a' E.T Q u).Finite := by
  have := hS.fin
  have := hS.fd'
  have : Finite M' := Module.finite_of_finite k
  exact (fin_Z hS.tr.1 (sm' hS) E.T E.reps.1).subset fun z hz => ⟨hz.1, hz.2.1⟩
theorem finite_span_dualSelmerCocycles (hS : Setup l E.F k M M' a a' B E.T) (u) :
    Module.Finite k (Submodule.span k (DualSelmerCocycles E.F a' E.T Q u)) := Module.Finite.span_of_finite k (dualSelmerCocycles_finite hS u)
theorem card_dualSelmerCocycles (hS : Setup l E.F k M M' a a' B E.T) (u) : Nat.card (DualSelmerCocycles E.F a' E.T Q u) =
    Nat.card k ^ finrank k (Submodule.span k (DualSelmerCocycles E.F a' E.T Q u)) := by
  have := finite_span_dualSelmerCocycles (Q := Q) hS u
  rw [← Module.natCard_eq_pow_finrank (K := k), span_dualSelmerCocycles]; rfl
end U
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal NumberField Module
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace U
open AdmissibleGaloisModule
variable {l : ℕ} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  {E : Dat l} {M' : Type} [AddCommGroup M'] [Module k M'] {a' : G → M' ≃ₗ[k] M'}
  {B : M →ₗ[k] M' →ₗ[k] k} {Q : Finset (Ideal AlgebraicIntegers₂)}
def FrQ (E : Dat l) (a : G → M ≃ₗ[k] M) (Q : Finset (Ideal AlgebraicIntegers₂)) (e : Ideal AlgebraicIntegers₂ → M) : Set ((Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M)) :=
  {z | (z.1, fun P => z.2 (.inl P)) ∈ SelmerCocyclePairs₂ E.F a E.T Q e ∧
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
theorem card_pow_finrank_selmerCocyclePairs_add_le (hS : Setup l E.F k M M' a a' B E.T) (hQ : Reps E.F Q) (e : Ideal AlgebraicIntegers₂ → M) {ρ t : ℕ}
    (h4 : ∀ P ∈ Q, TC9.loc E.F P ≤ Gal (cyc (l ^ 2))) (hρ : ∀ c ∈ Gal E.F, Conj c → ρ ≤ rk a c)
    (ht : t = 0 ∨ t = 1 ∧ ∃ τ : M →ₗ[k] k, (∀ g ∈ Gal E.F, ∀ m, τ (a g m) = τ m) ∧
      ∃ c ∈ Gal E.F, Conj c ∧ ∃ m, m + a c m = 0 ∧ τ m ≠ 0) :
    Nat.card k ^ (finrank k (Submodule.span k (SelmerCocyclePairs₂ E.F a E.T Q e)) + finrank ℚ E.F * ρ + t) ≤
      Nat.card (FrQ E a Q e) := by
  have := hS.fin
  have := hS.fd
  have hf := finite_span_selmerCocyclePairs hS hQ e
  rw [span_selmerCocyclePairs] at hf ⊢
  let A : InfinitePlace E.F → M →ₗ[k] M := fun v => LinearMap.id + (a (E.c v) : M →ₗ[k] M)
  have cc : ∀ v m, a (E.c v) (a (E.c v) m) = m := fun v m => by
    rw [← LinearEquiv.mul_apply, ← hS.hom _ (E.c v).2 _ (E.c v).2, WeilGroupLocal.F.conj_sq (E.hc v), a_one hS.hom]; rfl
  have z1 : ∀ x ∈ Z1 E.F a, x 1 = 0 := fun x hx => by
    have := hx.1 1 1
    rw [mul_one, Subgroup.coe_one, a_one hS.hom] at this
    exact left_eq_add.1 this
  let Ψ : (ZcS E.F a E.T Q e × (InfinitePlace E.F → M)) →ₗ[k] ∀ v, LinearMap.ker (A v) :=
    { toFun := fun z v => ⟨z.1.1.1 (E.c v) - (a (E.c v) (z.2 v) - z.2 v), by
        have := z.1.2.1.1 (E.c v) (E.c v)
        rw [show E.c v * E.c v = 1 from Subtype.ext (WeilGroupLocal.F.conj_sq (E.hc v)), z1 _ z.1.2.1] at this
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
            have m : s⁻¹ * g * s ∈ TC9.loc E.F P' := Subgroup.mem_inf.2 ⟨by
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
end U
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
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
    ∃ f₀ : ActionModule O.aX →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h, ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n) := by
  have hle : Gal E.K ≤ Gal E.F := ProjectiveDimensionLeOneAt.gal_le (E := E)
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
  let f : ActionModule O.aX →+ AdmissibleModule E a h :=
    { toFun := fun z => Multiplicative.toAdd (F0 z.val)
      map_zero' := by rw [ActionModule.val_zero, map_one]; rfl
      map_add' := fun z z' => by rw [ActionModule.val_add, map_mul]; rfl }
  have hf : ∀ (n : Gal E.F) (hn : (n : G) ∈ Gal E.K), f (ActionModule.mk _ (toAb ⟨n, hn⟩)) = x n := fun n hn => rfl
  refine ⟨mkLin f fun γ z => ?_, fun n hn => ?_⟩
  · obtain ⟨g, rfl⟩ := E.p_surj γ
    obtain ⟨n, e⟩ := QuotientGroup.mk_surjective z.val
    have e2 : z = ActionModule.mk _ (toAb n) := ActionModule.ext e.symm
    subst e2
    have hn' : ((g * ⟨n, hle n.2⟩ * g⁻¹ : Gal E.F) : G) ∈ Gal E.K := E.gal.2 g g.2 n n.2
    have e3 := O.haX g n ⟨_, hn'⟩ rfl
    have e4 : o (E.p g) • ActionModule.mk O.aX (toAb n) = ActionModule.mk _ (toAb (⟨_, hn'⟩ : Gal E.K)) := ActionModule.ext (by
      rw [ActionModule.val_smul, ActionModule.val_mk, ActionModule.val_mk, e3])
    rw [e4, AdmissibleModule.smul_p]
    exact (hf _ hn').trans (hx.conj h g ⟨n, hle n.2⟩ n.2)
  · have hn' := E.p_one.1 hn
    rw [ProjectiveDimensionLeOneAt.r_of O n hn']; exact (hf n hn').symm
theorem ofPair (h : Adm E a) (hF : O.IsClassFormationData) {x : Gal E.F → M} (hx : Coc E a x) (α : E.T ⊕ InfinitePlace E.F → M)
    (hD : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → x g = a g (α (Sum.inl P)) - α (Sum.inl P))
    (hc : ∀ v, x (E.c v) = a (E.c v) (α (Sum.inr v)) - α (Sum.inr v)) :
    ∃ (f₀ : ActionModule O.aX →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h) (f : BoundaryModule O →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h), dat h f = (x, α) ∧
      (∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n)) ∧
      (∀ u, f (dm O hF (inJ E.p E.D O.ρ u)) = f₀ (O.Φ u)) ∧
      ∀ i g, f (dm O hF (dd E.p E.D O.ρ i g)) = 0 := by
  obtain ⟨f₀, hf₀⟩ := hx.lift O h
  let x' : Gal E.F → AdmissibleModule E a h := x
  let α' : E.T ⊕ InfinitePlace E.F → AdmissibleModule E a h := α
  have h1 : ∀ g g', x' (g * g') = x' g + o (E.p g) • x' g' := fun g g' => by
    rw [AdmissibleModule.smul_p]; exact hx.1 g g'
  have h3 : ∀ j, x' (E.c j) = (o (E.p (E.c j)) - 1) • α' (Sum.inr j) := fun j => by
    rw [sub1, AdmissibleModule.smul_p]; exact hc j
  have h2 : ∀ n : Gal E.F, E.p n = 1 → x' n = f₀ (O.r n) := fun n hn => hf₀ n hn
  have e1 : ∀ g, BB.lift f₀ x' α' h1 h2 h3 (bd E.p O.r E.c E.T g) = x' g := BB.lift_bd _ _ _ _ _ _
  have e2 : ∀ s, BB.lift f₀ x' α' h1 h2 h3 (bb E.p O.r E.c E.T s) = α' s := BB.boundaryLift_generator _ _ _ _ _ _
  refine ⟨f₀, BB.lift f₀ x' α' h1 h2 h3, Prod.ext (funext e1) (funext e2), hf₀, fun u => ?_, fun i g => ?_⟩
  · rw [boundaryDifferential_inclusion, BB.boundaryLift_inclusion]
  · rw [boundaryDifferential_localCocycle, map_sub, map_smul, BB.lift_bd, BB.boundaryLift_generator, sub1, AdmissibleModule.smul_p, sub_eq_zero]
    exact hD i g (ProjectiveDimensionLeOneAt.D_dec g.2)
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
theorem exists_unit_eq_natCast_localOrder_zero {l : ℕ} (hl : l ≠ 0) (hlv : (l : 𝓞 K) ∉ v.asIdeal) :
    ∃ m : (AdicCompletionAt v)ˣ, (m : AdicCompletionAt v) = l ∧ od m = 0 := by
  have h1 : Valued.v (algebraMap K (AdicCompletionAt v) (algebraMap (𝓞 K) K (l : 𝓞 K))) = 1 := by
    rw [val_alg, HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (v.intValuation_le_one _) (not_lt.1 fun h => hlv ((v.intValuation_lt_one_iff_mem _).1 h))
  rw [map_natCast, map_natCast] at h1
  have h0 : (l : AdicCompletionAt v) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  refine ⟨Units.mk0 _ h0, rfl, localOrd_eq_iff.2 ?_⟩
  rw [Units.val_mk0, h1]; rfl
def valuationModHom (l : ℕ) : (AdicCompletionAt v)ˣ →* Multiplicative (ZMod l) where
  toFun a := Multiplicative.ofAdd ((od a : ℤ) : ZMod l)
  map_one' := by simp [od]
  map_mul' a b := by rw [localOrd_mul, Int.cast_add, ofAdd_add]
theorem exChi {l : ℕ} (hl : l.Prime) (hμ : Nat.card {z : AdicCompletionAt v // z ^ l = 1} = l)
    (hlv : (l : 𝓞 K) ∉ v.asIdeal) :
    ∃ χ : LocalUnitGroup v →* Multiplicative (ZMod l), Function.Surjective χ ∧
      ∀ u, χ u = 1 ↔ ∃ z : (AdicCompletionAt v)ˣ, (u : (AdicCompletionAt v)ˣ) = z ^ l := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨m, hm, hm0⟩ := exists_unit_eq_natCast_localOrder_zero v hl.ne_zero hlv
  have hP := IdelicClassFields.locPow IdelicClassFields.herbrand_holds K v l m hm
  rw [hμ, hm0] at hP
  simp only [Int.toNat_zero, pow_zero, mul_one] at hP
  set P : Subgroup (AdicCompletionAt v)ˣ := (powMonoidHom l : (AdicCompletionAt v)ˣ →* (AdicCompletionAt v)ˣ).range
  obtain ⟨π, hπ⟩ := ex_pi v
  have hs : Function.Surjective (valuationModHom v l) := fun t => by
    refine ⟨π ^ (Multiplicative.toAdd t).val, ?_⟩
    simp [valuationModHom, localOrd_zpow, ← zpow_natCast, hπ]
  have hker : (valuationModHom v l).ker = LocalUnitGroup v ⊔ P := by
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
      rw [localOrd_mul, mem_localUnitGroup_iff_ord.1 hu, zero_add, powMonoidHom_apply, ← zpow_natCast, localOrd_zpow]
      simp
  have h1 : (LocalUnitGroup v ⊔ P).index = l := by
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l)
  have h2 := Subgroup.relIndex_mul_index (le_sup_right : P ≤ LocalUnitGroup v ⊔ P)
  rw [h1, hP, Subgroup.relIndex_sup_right] at h2
  have h3 : P.relIndex (LocalUnitGroup v) = l := Nat.eq_of_mul_eq_mul_right hl.pos h2
  have h4 : Nat.card (LocalUnitGroup v ⧸ P.subgroupOf (LocalUnitGroup v)) = l := by
    rw [← Subgroup.index_eq_card]; exact h3
  let e := mulEquivOfPrimeCardEq (p := l) h4 ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l))
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' _), e.surjective.comp (QuotientGroup.mk'_surjective _),
    fun u => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.map_eq_one_iff, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  (O : Obj E)
theorem phiLoc (v : IdelicClassFields.Pl E.K) {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (ov : P.under (𝓞 E.K) = v.asIdeal)
    (b : (AdicCompletionAt v)ˣ) : ∃ g : Gal E.K, (g : G) ∈ Dec P ∧ (od b = 0 → (g : G) ∈ Ine P) ∧
      globalArtinMap E.K (atI v b) = toAb g := by
  let x : Pt := ⟨E.K, E.fd, v, P, hP, ov⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (localArtinMap x b)
  have hσ' : localArtinMap x b = toAb σ := hσ.symm
  have e := (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.1 x.v P hP x.ov b _ σ (isLocalIdeleAt_localIdele _ _) hσ'
  refine ⟨⟨σ, σ.2.2⟩, σ.2.1, fun h0 => ?_, e⟩
  have hd := phi_deg (phi_spec IdelicClassFields.classFieldTheoryStatements_holds.lr x) hσ'
  rw [h0] at hd
  have hW : (σ : G) ∈ x.W := (weil.mem x σ).2 ⟨0, hd⟩
  exact ((weil.ker x σ hW).1.1 (weil.uniq x σ 0 hd)).1
theorem decomp (h : Adm E a) {x : Gal E.F → M} (hx : Coc E a x) (f₀ : ActionModule O.aX →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h)
    (hf₀ : ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n))
    (hD : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0) (W : Finset (IdelicClassFields.Pl E.K))
    (hW : ∀ v : IdelicClassFields.Pl E.K, v ∉ W → (∀ i (γ : E.Γ), γ • E.y i ≠ v) →
      ∀ g : Gal E.F, (g : G) ∈ Ine (ptV E.K v).P → x g = 0)
    (u : ActionModule O.aJ) (hu : u ∈ O.U) (hu0 : ∀ w ∈ W, O.pr w u = 0) : f₀ (O.Φ u) = 0 := by
  have hle : Gal E.K ≤ Gal E.F := ProjectiveDimensionLeOneAt.gal_le (E := E)
  have key : ∀ g : Gal E.K, f₀ (ActionModule.mk _ (toAb g)) = x ⟨g, hle g.2⟩ := fun g => by
    rw [hf₀ _ (E.p_one.2 g.2), ProjectiveDimensionLeOneAt.r_of O _ g.2]
  let Y : Subgroup (Ab (Gal E.K)) :=
    { carrier := {z | f₀ (ActionModule.mk _ z) = 0}
      one_mem' := by
        show f₀ (ActionModule.mk _ 1) = 0
        exact (congrArg f₀ (ActionModule.ext rfl : ActionModule.mk O.aX 1 = 0)).trans (map_zero f₀)
      mul_mem' := fun {z z'} hz hz' => by
        show f₀ (ActionModule.mk _ (z * z')) = 0
        rw [show ActionModule.mk O.aX (z * z') = ActionModule.mk _ z + ActionModule.mk _ z' from rfl, map_add, hz, hz', add_zero]
      inv_mem' := fun {z} hz => by
        show f₀ (ActionModule.mk _ z⁻¹) = 0
        rw [show ActionModule.mk O.aX z⁻¹ = -ActionModule.mk _ z from rfl, map_neg, hz, neg_zero] }
  have hY : IsOpen (Y : Set (Ab (Gal E.K))) := by
    obtain ⟨N, hN, hxN⟩ := hx.2
    have h1 : IsOpen ((QuotientGroup.mk : Gal E.K → Ab (Gal E.K)) ⁻¹' Y) := by
      refine Subgroup.isOpen_mono (H₁ := (Gal N).comap (Gal E.K).subtype)
        (H₂ := Y.comap (QuotientGroup.mk' _)) (fun n hn => ?_) ((isOpen_Gal N).preimage continuous_subtype_val)
      change f₀ (ActionModule.mk _ (toAb n)) = 0
      rw [key]; exact hxN _ hn
    have := QuotientGroup.isOpenMap_coe (N := (commutator (Gal E.K)).topologicalClosure) _ h1
    rwa [Set.image_preimage_eq _ (QuotientGroup.mk_surjective)] at this
  let Z : Subgroup (IdeleGroup₂ E.K) := Y.comap (globalArtinMap E.K)
  have hZ : IsClosed (Z : Set (IdeleGroup₂ E.K)) :=
    Z.isClosed_of_isOpen (hY.preimage (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).1)
  have e0 : O.Φ u = ActionModule.mk _ (globalArtinMap E.K (1, u.val)) := ActionModule.ext (O.hΦ u)
  rw [e0]
  change ((1, u.val) : IdeleGroup₂ E.K) ∈ Z
  refine hZ.mem_of_tendsto (tends_prod (1, u.val)) (Eventually.of_forall fun S => Z.prod_mem fun v _ => ?_)
  change f₀ (ActionModule.mk _ (globalArtinMap E.K (atI v (evI v (1, u.val))))) = 0
  by_cases hv : v ∈ W
  · have e1 := ProjectiveDimensionLeOneAt.finiteComponent_placeProjection_self O v u
    rw [hu0 v hv, ProjectiveDimensionLeOneAt.finiteComponent_actionModule_zero] at e1
    rw [← e1, map_one, map_one]; exact Y.one_mem
  obtain ⟨g, hgD, hgI, hg⟩ := phiLoc v (ptV E.K v).max (ptV E.K v).ov (evI v (1, u.val))
  rw [hg, key]
  by_cases hT : ∃ i, ∃ γ : E.Γ, γ • E.y i = v
  · obtain ⟨i, γ, hγ⟩ := hT
    obtain ⟨s, rfl⟩ := E.p_surj γ
    have e2 : ProjectiveDimensionLeOneAt.ptK E (ptV E.K v).P (ptV E.K v).max =
        ProjectiveDimensionLeOneAt.ptK E ((s : G) • i.1) (WeilGroupLocal.A.max_smul (E.reps.1 i.1 i.2) _) := by
      rw [ProjectiveDimensionLeOneAt.placeOfPrime_localPoint, ← ProjectiveDimensionLeOneAt.smul_pt, ← ProjectiveDimensionLeOneAt.y_eq, hγ]
      exact E.reps.1 i.1 i.2
    obtain ⟨n, hn, e3⟩ := ProjectiveDimensionLeOneAt.pt_same E _ _ e2
    let t : Gal E.F := s⁻¹ * ⟨n, hle hn⟩
    have ht : (t : G) • (ptV E.K v).P = i.1 := by
      simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← e3, inv_smul_smul]
    have hD' : ((t * ⟨g, hle g.2⟩ * t⁻¹ : Gal E.F) : G) ∈ Dec i.1 := by
      change ((t * ⟨g, hle g.2⟩ * t⁻¹ : Gal E.F) : G) • i.1 = i.1
      rw [← ht]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
      rw [show (g : G) • (ptV E.K v).P = (ptV E.K v).P from hgD]
    have h4 := hD i _ hD' (E.p_one.2 (E.gal.2 t t.2 g g.2))
    rw [hx.conj h t _ g.2] at h4
    exact (a t).map_eq_zero_iff.1 h4
  · push Not at hT
    exact hW v hv hT _ (hgI (mem_localUnitGroup_iff_ord.1 ((O.hU u).1 hu v hT)))
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} (O : Obj E) {w : IdelicClassFields.Pl E.K}
def extendUnitCharacter (χ : LocalUnitGroup w →* Multiplicative (ZMod l)) : (AdicCompletionAt w)ˣ →* Multiplicative (ZMod l) where
  toFun b := χ ⟨b * (ex_pi w).choose ^ (-od b), split (ex_pi w).choose_spec b⟩
  map_one' := by
    rw [← map_one χ]; congr 1; apply Subtype.ext
    simp [od]
  map_mul' b c := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    simp only [Subgroup.coe_mul, localOrd_mul, neg_add, zpow_add]
    rw [mul_mul_mul_comm, ← mul_assoc]
theorem extendUnitCharacter_unit₂ (χ : LocalUnitGroup w →* Multiplicative (ZMod l)) (b : LocalUnitGroup w) : extendUnitCharacter χ b = χ b := by
  change χ _ = χ b; congr 1; apply Subtype.ext
  simp [mem_localUnitGroup_iff_ord.1 b.2]
def idelePlaceCharacter (χ : LocalUnitGroup w →* Multiplicative (ZMod l)) : ActionModule O.aJ →+ ZMod l where
  toFun a := Multiplicative.toAdd (extendUnitCharacter χ (evI w (1, a.val)))
  map_zero' := by rw [ProjectiveDimensionLeOneAt.finiteComponent_actionModule_zero, map_one]; rfl
  map_add' a b := by
    rw [← toAdd_mul, ← map_mul, ← map_mul]; congr 3
variable {O} (hF : O.IsClassFormationData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ : LocalUnitGroup w →* Multiplicative (ZMod l))
include hF hw in
theorem exPsi : ∃ F : SplittingModule O →+ ZMod l, (∀ a, F (inJ E.p E.D O.ρ a) = idelePlaceCharacter O χ a) ∧
    ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
  Sp.exists_addHom_from_splittingModule (idelePlaceCharacter O χ) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
    have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
    rw [← e1, hF.projectionSmul]
    change (0 : ZMod l) = Multiplicative.toAdd (extendUnitCharacter χ (evI w (1, (O.pr _ _).val)))
    rw [ProjectiveDimensionLeOneAt.finiteComponent_placeProjection_of_ne O (hw i γ).symm, map_one]; rfl
def splittingModuleCharacter : SplittingModule O →+ ZMod l := (exPsi hF hw χ).choose
theorem splittingModuleCharacter_inclusion (a) : splittingModuleCharacter hF hw χ (inJ E.p E.D O.ρ a) = idelePlaceCharacter O χ a := (exPsi hF hw χ).choose_spec.1 a
theorem splittingModuleCharacter_smul_localCocycle (γ : E.Γ) (i g) : splittingModuleCharacter hF hw χ (o γ • dd E.p E.D O.ρ i g) = 0 :=
  (exPsi hF hw χ).choose_spec.2 γ i g
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace U
open AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} {O : Obj E} {w : IdelicClassFields.Pl E.K}
def odJ (O : Obj E) (w : IdelicClassFields.Pl E.K) : ActionModule O.aJ →+ ZMod l where
  toFun a := (od (evI w (1, a.val)) : ℤ)
  map_zero' := by rw [ProjectiveDimensionLeOneAt.finiteComponent_actionModule_zero]; simp [od]
  map_add' a b := by
    rw [← Int.cast_add, ← localOrd_mul, ← map_mul, Prod.mk_mul_mk, one_mul]; rfl
theorem exists_pow_of_kummer_character (hF : O.IsClassFormationData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (b : ActionModule E.aK) (c : SpU E.p E.D O.ρ O.U)
    (y : SplittingModule O) (e : inJ E.p E.D O.ρ (O.κ b) = c - l • y) :
    (l : ℤ) ∣ od (evI w (principalIdele₃ E.K b.val)) ∧ ∀ χ : LocalUnitGroup w →* Multiplicative (ZMod l),
      (∀ u, χ u = 1 ↔ ∃ z : (AdicCompletionAt w)ˣ, (u : (AdicCompletionAt w)ˣ) = z ^ l) → splittingModuleCharacter hF hw χ c = 0 →
      ∃ z, evI w (principalIdele₃ E.K b.val) = z ^ l := by
  have ev : evI w (1, (O.κ b).val) = evI w (principalIdele₃ E.K b.val) := by rw [O.hκ]; rfl
  have lz : ∀ x : ZMod l, l • x = 0 := fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨F, F1, F2⟩ : ∃ F : SplittingModule O →+ ZMod l, (∀ a, F (inJ E.p E.D O.ρ a) = odJ O w a) ∧
      ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
    Sp.exists_addHom_from_splittingModule (odJ O w) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
      have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
      rw [← e1, hF.projectionSmul]
      change (0 : ZMod l) = (od (evI w (1, (O.pr _ _).val)) : ℤ)
      rw [ProjectiveDimensionLeOneAt.finiteComponent_placeProjection_of_ne O (hw i γ).symm]; simp [od]
  have Fc : F c = 0 := by
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, h⟩ := Submodule.mem_sup.1 (mem_unitSplittingSubmodule_iff.1 c.2)
    have h1 : ∀ γ : E.Γ, F (o γ • z) = 0 := by
      clear h
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨i, g, rfl⟩ := hx; exact fun γ => F2 γ i g
      | zero => intro γ; rw [smul_zero, map_zero]
      | add x y _ _ hx hy => intro γ; rw [smul_add, map_add, hx, hy, add_zero]
      | smul t x _ hx =>
        intro γ
        refine IntGroupRing.ind (q := fun t => F (o γ • t • x) = 0) t (fun g => by rw [o_smul_smul, hx])
          (fun s t hs ht => by rw [add_smul, smul_add, map_add, hs, ht, add_zero]) fun n s hs => ?_
        rw [smul_assoc, smul_comm, map_zsmul, hs, smul_zero]
    have h2 := h1 1
    rw [o_one_smul] at h2
    rw [← h, map_add, h2, F1, add_zero]
    change ((od (evI w (1, a.val)) : ℤ) : ZMod l) = 0
    rw [show od (evI w (1, a.val)) = 0 from (O.hU a).1 ha w hw, Int.cast_zero]
  have d : (l : ℤ) ∣ od (evI w (principalIdele₃ E.K b.val)) := by
    have := congrArg F e
    rw [F1, map_sub, Fc, map_nsmul, lz, sub_zero] at this
    rw [← ev]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  refine ⟨d, fun χ hχ h => ?_⟩
  have := congrArg (splittingModuleCharacter hF hw χ) e
  rw [splittingModuleCharacter_inclusion, map_sub, h, map_nsmul, lz, sub_zero] at this
  change Multiplicative.toAdd (extendUnitCharacter χ (evI w (1, (O.κ b).val))) = 0 at this
  rw [ev] at this
  obtain ⟨z, hz⟩ := (hχ _).1 this
  obtain ⟨j, hj⟩ := d
  refine ⟨z * (ex_pi w).choose ^ j, ?_⟩
  rw [mul_pow, ← hz, ← zpow_natCast, ← zpow_mul, mul_comm j, ← hj]
  simp
end U
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
