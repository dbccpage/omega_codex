import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {T G H K L : Type} [CommRing T] [Group G] [Group H] [Group K] [Group L]
structure EquivariantRepMap (f : G →* H) (A : Rep T H) (B : Rep T G) where
  l : A.V →ₗ[T] B.V
  h : ∀ g x, l (A.ρ (f g) x) = B.ρ g (l x)
def EquivariantRepMap.hom {f : G →* H} {A : Rep T H} {B : Rep T G} (φ : EquivariantRepMap f A B) : Rep.res f A ⟶ B :=
  Rep.ofHom (ρ := A.ρ.comp f) (σ := B.ρ) ⟨φ.l, fun g => LinearMap.ext fun x => φ.h g x⟩
def EquivariantRepMap.coh {f : G →* H} {A : Rep T H} {B : Rep T G} (φ : EquivariantRepMap f A B) (n : ℕ) :
    groupCohomology A n →ₗ[T] groupCohomology B n := (groupCohomology.map f φ.hom n).hom
theorem coh_comp {f : H →* K} {g : G →* H} {h : G →* K} {A : Rep T K} {B : Rep T H} {C : Rep T G}
    (φ : EquivariantRepMap f A B) (ψ : EquivariantRepMap g B C) (χ : EquivariantRepMap h A C) (e : ∀ x, f (g x) = h x) (e' : ∀ x, ψ.l (φ.l x) = χ.l x)
    (n : ℕ) (x : groupCohomology A n) : ψ.coh n (φ.coh n x) = χ.coh n x := by
  have h1 : cochainsMap f φ.hom ≫ cochainsMap g ψ.hom = cochainsMap h χ.hom := by
    obtain rfl : h = f.comp g := MonoidHom.ext fun x => (e x).symm
    ext i y z
    exact e' _
  have h2 := HomologicalComplex.homologyMap_comp (cochainsMap f φ.hom) (cochainsMap g ψ.hom) n
  rw [h1] at h2
  exact (congr($(h2).hom x)).symm
def EquivariantRepMap.comp {f : H →* K} {g : G →* H} {A : Rep T K} {B : Rep T H} {C : Rep T G}
    (φ : EquivariantRepMap f A B) (ψ : EquivariantRepMap g B C) : EquivariantRepMap (f.comp g) A C :=
  ⟨ψ.l ∘ₗ φ.l, fun a x => by simp [φ.h, ψ.h]⟩
theorem coh_sq {f : H →* K} {g : G →* H} {f' : L →* K} {g' : G →* L} {A : Rep T K} {B : Rep T H}
    {B' : Rep T L} {C : Rep T G} (φ : EquivariantRepMap f A B) (ψ : EquivariantRepMap g B C) (φ' : EquivariantRepMap f' A B') (ψ' : EquivariantRepMap g' B' C)
    (e : ∀ x, f (g x) = f' (g' x)) (e' : ∀ x, ψ.l (φ.l x) = ψ'.l (φ'.l x))
    (n : ℕ) (x : groupCohomology A n) : ψ.coh n (φ.coh n x) = ψ'.coh n (φ'.coh n x) :=
  (coh_comp φ ψ (φ.comp ψ) (fun _ => rfl) (fun _ => rfl) n x).trans
    (coh_comp φ' ψ' (φ.comp ψ) (fun x => (e x).symm) (fun x => (e' x).symm) n x).symm
theorem coh_id {f : G →* G} {A : Rep T G} (φ : EquivariantRepMap f A A) (e : ∀ x, f x = x) (e' : ∀ x, φ.l x = x)
    (n : ℕ) (x : groupCohomology A n) : φ.coh n x = x := by
  have h1 : cochainsMap f φ.hom = 𝟙 _ := by
    obtain rfl : f = MonoidHom.id G := MonoidHom.ext e
    ext i y z
    exact e' _
  have h2 : HomologicalComplex.homologyMap (cochainsMap f φ.hom) n = 𝟙 _ := by
    rw [h1, HomologicalComplex.homologyMap_id]
  exact congr($(h2).hom x)
theorem coh_pi {f : G →* H} {A : Rep T H} {B : Rep T G} (φ : EquivariantRepMap f A B) (n : ℕ) (z : cocycles A n)
    (z' : cocycles B n) (h : ∀ x : Fin n → G, (iCocycles B n z' : (Fin n → G) → B.V) x =
      φ.l ((iCocycles A n z : (Fin n → H) → A.V) fun i => f (x i))) : φ.coh n (π A n z) = π B n z' := by
  have h1 := π_map_apply f φ.hom n z
  have h2 : cocyclesMap f φ.hom n z = z' := by
    apply (ModuleCat.mono_iff_injective (iCocycles B n)).1 inferInstance
    have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap f φ.hom) n).hom z)
    refine Eq.trans this ?_
    funext x
    exact (h x).symm
  rw [h2] at h1
  exact h1
structure RepShortExact (A B C : Rep T G) where
  i : EquivariantRepMap (MonoidHom.id G) A B
  p : EquivariantRepMap (MonoidHom.id G) B C
  inj : Function.Injective i.l
  ex : Function.Exact i.l p.l
  surj : Function.Surjective p.l
variable {A B C : Rep T G}
def RepShortExact.sc (E : RepShortExact A B C) : ShortComplex (Rep T G) :=
  ShortComplex.mk (X₁ := A) (X₂ := B) (X₃ := C) E.i.hom E.p.hom (by
    ext x
    exact E.ex.apply_apply_eq_zero x)
theorem RepShortExact.se (E : RepShortExact A B C) : E.sc.ShortExact where
  exact := by
    apply (forget₂ (Rep T G) (ModuleCat T)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact (E.ex x).1 hx
  mono_f := (Rep.mono_iff_injective _).2 E.inj
  epi_g := (Rep.epi_iff_surjective _).2 E.surj
def RepShortExact.dl (E : RepShortExact A B C) (n : ℕ) : groupCohomology C n →ₗ[T] groupCohomology A (n + 1) :=
  (δ E.se n (n + 1) rfl).hom
theorem RepShortExact.ex1 (E : RepShortExact A B C) (n : ℕ) : Function.Exact (E.dl n) (E.i.coh (n + 1)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₁_exact E.se (i := n) rfl)
theorem RepShortExact.ex2 (E : RepShortExact A B C) (n : ℕ) : Function.Exact (E.i.coh n) (E.p.coh n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₂_exact E.se n)
theorem RepShortExact.ex3 (E : RepShortExact A B C) (n : ℕ) : Function.Exact (E.p.coh n) (E.dl n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₃_exact E.se (i := n) rfl)
theorem RepShortExact.nat {f : G →* H} {A' B' C' : Rep T H} (E' : RepShortExact A' B' C') (E : RepShortExact A B C) (a : EquivariantRepMap f A' A)
    (b : EquivariantRepMap f B' B) (c : EquivariantRepMap f C' C) (h1 : ∀ x, E.i.l (a.l x) = b.l (E'.i.l x))
    (h2 : ∀ x, E.p.l (b.l x) = c.l (E'.p.l x)) (n : ℕ) (x : groupCohomology C' n) :
    a.coh (n + 1) (E'.dl n x) = E.dl n (c.coh n x) := by
  let F : E'.sc.map (cochainsFunctor T H) ⟶ E.sc.map (cochainsFunctor T G) :=
    { τ₁ := cochainsMap f a.hom
      τ₂ := cochainsMap f b.hom
      τ₃ := cochainsMap f c.hom
      comm₁₂ := by
        ext i y
        funext z
        exact h1 _
      comm₂₃ := by
        ext i y
        funext z
        exact h2 _ }
  have := HomologicalComplex.HomologySequence.δ_naturality F (map_cochainsFunctor_shortExact E'.se)
    (map_cochainsFunctor_shortExact E.se) n (n + 1) rfl
  exact congr($(this).hom x)
def cohomologyZeroIncl (A : Rep T G) : groupCohomology A 0 →ₗ[T] A.V := ((H0Iso A).hom ≫ (shortComplexH0 A).f).hom
theorem cohomologyZeroIncl_injective (A : Rep T G) : Function.Injective (cohomologyZeroIncl A) :=
  Subtype.val_injective.comp (H0Iso A).toLinearEquiv.injective
theorem rho_cohomologyZeroIncl (A : Rep T G) (x) (g : G) : A.ρ g (cohomologyZeroIncl A x) = cohomologyZeroIncl A x := ((H0Iso A).hom x).2 g
theorem exists_cohomologyZeroIncl_eq_of_invariant (A : Rep T G) (x : A.V) (h : ∀ g, A.ρ g x = x) : ∃ y, cohomologyZeroIncl A y = x := by
  obtain ⟨y, hy⟩ := (H0Iso A).toLinearEquiv.surjective ⟨x, h⟩
  exact ⟨y, congrArg Subtype.val hy⟩
theorem cohomologyZeroIncl_coh {f : G →* H} {A : Rep T H} {B : Rep T G} (φ : EquivariantRepMap f A B) (x) :
    cohomologyZeroIncl B (φ.coh 0 x) = φ.l (cohomologyZeroIncl A x) := congr($(map_H0Iso_hom_f f φ.hom).hom x)
def EquivariantRepMap.res (f : H →* G) (φ : EquivariantRepMap (MonoidHom.id G) A B) : EquivariantRepMap (MonoidHom.id H) (Rep.res f A) (Rep.res f B) :=
  ⟨φ.l, fun g x => φ.h (f g) x⟩
def RepShortExact.res (f : H →* G) (E : RepShortExact A B C) : RepShortExact (Rep.res f A) (Rep.res f B) (Rep.res f C) :=
  ⟨E.i.res f, E.p.res f, E.inj, E.ex, E.surj⟩
end ArithmeticGroupCohomology.HochschildSerrePairMaps
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {T G Γ : Type} [CommRing T] [Group G] [Group Γ]
def coinducedRightTranslation (M : Rep T Γ) : Representation T Γ (Γ → M.V) where
  toFun γ := LinearMap.funLeft T M.V (· * γ)
  map_one' := by ext f g; simp
  map_mul' a b := by ext f g; simp [LinearMap.funLeft, mul_assoc]
def coind1 (M : Rep T Γ) : Rep T Γ := Rep.of (coinducedRightTranslation M)
theorem contract_zero {n : ℕ} (a : G) (g : Fin (n + 1) → G) :
    Fin.contractNth (0 : Fin (n + 2)) (· * ·) (Fin.cons a g : Fin (n + 2) → G) =
      Fin.cons (a * g 0) (fun i => g i.succ) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.contractNth]
theorem contract_succ {n : ℕ} (a : G) (g : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons a g : Fin (n + 2) → G) =
      Fin.cons a (Fin.contractNth j (· * ·) g) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Fin.contractNth]
  · simp only [Fin.contractNth, Fin.val_succ, Fin.cons_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
      ← Fin.succ_castSucc]
theorem pi_zero (A : Rep T G) (n : ℕ) (z : cocycles A (n + 1)) (b : (Fin n → G) → A.V)
    (h : inhomogeneousCochains.d A n b = iCocycles A (n + 1) z) : π A (n + 1) z = 0 := by
  have h1 : toCocycles A n (n + 1) b = z := by
    apply (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
    have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).hom b)
    rw [inhomogeneousCochains.d_def] at this
    exact Eq.trans this h
  rw [← h1]
  exact congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)).hom b)
theorem d_iCocycles_eq_zero₃ (A : Rep T G) (n : ℕ) (z : cocycles A n) :
    inhomogeneousCochains.d A n (iCocycles A n z) = 0 := by
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains A) n (n + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this
theorem acyc (M : Rep T Γ) (f : G →* Γ) (ν : Γ → G) (r : Γ → Γ) (h1 : ∀ x, r x * f (ν x) = x)
    (h2 : ∀ x g, ν (x * f g) = ν x * g) (h3 : ∀ x g, r (x * f g) = r x) (n : ℕ)
    (y : groupCohomology (Rep.res f (coind1 M)) (n + 1)) : y = 0 := by
  induction y using groupCohomology_induction_on with
  | h z =>
    have hz := d_iCocycles_eq_zero₃ _ _ z
    obtain ⟨c, hc⟩ : ∃ c : (Fin (n + 1) → G) → Γ → M.V, c = iCocycles _ (n + 1) z := ⟨_, rfl⟩
    refine pi_zero _ n z (fun g x => c (Fin.cons (ν x) g) (r x)) ?_
    rw [← hc] at hz ⊢
    funext g x
    have h4 : c (fun i => g i) (r x * f (ν x)) + (∑ j : Fin (n + 2), (-1 : T) ^ ((j : ℕ) + 1) •
        c (Fin.contractNth j (· * ·) (Fin.cons (ν x) g : Fin (n + 2) → G))) (r x) = 0 :=
      congrFun (congrFun hz (Fin.cons (ν x) g)) (r x)
    show c (Fin.cons (ν (x * f (g 0))) fun i => g i.succ) (r (x * f (g 0))) +
      (∑ j : Fin (n + 1), (-1 : T) ^ ((j : ℕ) + 1) •
        fun x => c (Fin.cons (ν x) (Fin.contractNth j (· * ·) g)) (r x)) x = c g x
    rw [h1, Fin.sum_univ_succ, contract_zero] at h4
    simp only [contract_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.val_succ, Fin.val_zero, zero_add,
      pow_one, neg_one_smul, pow_succ _ ((_ : ℕ) + 1), mul_neg_one, neg_smul, Pi.neg_apply,
      Finset.sum_neg_distrib, one_smul] at h4
    simp only [h2, h3, Finset.sum_apply, Pi.smul_apply]
    rw [← neg_add, add_neg_eq_zero] at h4
    exact h4.symm
theorem groupCohomology_coind_succ_eq_zero (M : Rep T Γ) (n : ℕ) (y : groupCohomology (coind1 M) (n + 1)) : y = 0 :=
  acyc M (MonoidHom.id Γ) id (fun _ => 1) (by simp) (by simp) (by simp) n y
theorem groupCohomology_res_coind_succ_eq_zero (M : Rep T Γ) (N : Subgroup Γ) (n : ℕ)
    (y : groupCohomology (Rep.res N.subtype (coind1 M)) (n + 1)) : y = 0 := by
  have h (x : Γ) (g : N) : ((x * g : Γ) : Γ ⧸ N) = x := QuotientGroup.mk_mul_of_mem x g.2
  refine acyc M N.subtype (fun x => ⟨(x : Γ ⧸ N).out⁻¹ * x, QuotientGroup.eq.1 (Quotient.out_eq _)⟩)
    (fun x => (x : Γ ⧸ N).out) (by simp) (fun x g => Subtype.ext ?_) (fun x g => ?_) n y
  · simp [h, mul_assoc]
  · simp [h]
def toCo (M : Rep T Γ) : EquivariantRepMap (MonoidHom.id Γ) M (coind1 M) where
  l := LinearMap.pi fun x => M.ρ x
  h g m := funext fun x => by
    show M.ρ x (M.ρ g m) = M.ρ (x * g) m
    simp
def cokernelRep₂ {A B : Rep T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) : Rep T G :=
  Rep.of (B.ρ.quotient (LinearMap.range φ.l) fun g => by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, φ.h g x⟩)
def shift (M : Rep T Γ) : Rep T Γ := cokernelRep₂ (toCo M)
def dimensionShiftShortExact (M : Rep T Γ) : RepShortExact M (coind1 M) (shift M) where
  i := toCo M
  p := ⟨(LinearMap.range (toCo M).l).mkQ, fun _ _ => rfl⟩
  inj x y h := by
    have : M.ρ 1 x = M.ρ 1 y := congrFun h 1
    simpa using this
  ex := LinearMap.exact_map_mkQ_range _
  surj := Submodule.mkQ_surjective _
def kernelRep₃ {A B : Rep T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) : Rep T G :=
  Rep.of (A.ρ.subrepresentation (LinearMap.ker φ.l) fun g x hx => by
    have hx' : φ.l x = 0 := hx
    show φ.l (A.ρ g x) = 0
    exact (φ.h g x).trans (by rw [hx', map_zero]))
def kerShortExact {A B : Rep T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) (h : Function.Surjective φ.l) : RepShortExact (kernelRep₃ φ) A B where
  i := ⟨(LinearMap.ker φ.l).subtype, fun _ _ => rfl⟩
  p := φ
  inj := Subtype.val_injective
  ex := LinearMap.exact_subtype_ker_map _
  surj := h
def toKerShortExact {A B C D : Rep T G} (a : EquivariantRepMap (MonoidHom.id G) A B) (b : EquivariantRepMap (MonoidHom.id G) B C)
    (c : EquivariantRepMap (MonoidHom.id G) C D) (h0 : Function.Injective a.l) (h1 : Function.Exact a.l b.l)
    (h2 : Function.Exact b.l c.l) : RepShortExact A B (kernelRep₃ c) where
  i := a
  p := ⟨b.l.codRestrict (LinearMap.ker c.l) fun x => h2.apply_apply_eq_zero x, fun g x => Subtype.ext (b.h g x)⟩
  inj := h0
  ex x := Iff.trans Subtype.ext_iff (h1 x)
  surj y := by
    obtain ⟨x, hx⟩ := (h2 y.1).1 y.2
    exact ⟨x, Subtype.ext hx⟩
section
variable {X A : Type} [AddCommGroup X] [Module T X] [AddCommGroup A] [Module T A]
def IsQuotientBoundedBy (U V : Submodule T X) (A : Type) [AddCommGroup A] [Module T A] : Prop :=
  ∃ R : Submodule T (A × X), (∀ v ∈ V, ∃ a, (a, v) ∈ R) ∧ ∀ v, (0, v) ∈ R → v ∈ U
theorem IsQuotientBoundedBy.subquotient_of_isQuotientBoundedBy {U V U' V' : Submodule T X} (h : IsQuotientBoundedBy U V A) (h1 : U ≤ U') (h2 : V' ≤ V ⊔ U') :
    SubQ T (V' ⧸ U'.submoduleOf V') A := by
  obtain ⟨R, hR, hR'⟩ := h
  let R' : Submodule T (A × V') := (R ⊔ (⊥ : Submodule T A).prod U').comap (LinearMap.prodMap LinearMap.id V'.subtype)
  let p : R' →ₗ[T] A := LinearMap.fst T A V' ∘ₗ R'.subtype
  let q : R' →ₗ[T] V' ⧸ U'.submoduleOf V' := (U'.submoduleOf V').mkQ ∘ₗ LinearMap.snd T A V' ∘ₗ R'.subtype
  have hk : LinearMap.ker p ≤ LinearMap.ker q := by
    rintro ⟨⟨a, v⟩, hv⟩ ha
    obtain rfl : a = 0 := ha
    obtain ⟨⟨a1, v1⟩, m1, ⟨a2, v2⟩, ⟨m2, m3⟩, e⟩ := Submodule.mem_sup.1 hv
    obtain rfl : a2 = 0 := m2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : a1 = 0 := by simpa using e1
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show (v : X) ∈ U'
    have e3 : v1 + v2 = v := e2
    rw [← e3]
    exact add_mem (h1 (hR' _ m1)) m3
  refine ⟨LinearMap.range p, (LinearMap.ker p).liftQ q hk ∘ₗ p.quotKerEquivRange.symm.toLinearMap, fun y => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨v1, m1, v2, m2, e⟩ := Submodule.mem_sup.1 (h2 v.2)
  obtain ⟨a, ha⟩ := hR v1 m1
  have hm : (a, v) ∈ R' := Submodule.mem_sup.2 ⟨(a, v1), ha, (0, v2), ⟨rfl, m2⟩, Prod.ext (by simp) e⟩
  refine ⟨p.quotKerEquivRange (Submodule.Quotient.mk ⟨_, hm⟩), ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  rfl
end
end ArithmeticGroupCohomology.HochschildSerrePairMaps
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal]
theorem coh_inj {A B : Rep T Γ} (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : Function.Bijective φ.l) (n : ℕ)
    (x : groupCohomology A n) (hx : φ.coh n x = 0) : x = 0 := by
  let e := LinearEquiv.ofBijective φ.l h
  let ψ : EquivariantRepMap (MonoidHom.id Γ) B A := ⟨e.symm, fun g y => h.1 (by
    have h1 := φ.h g (e.symm y)
    have h2 : ∀ y, φ.l (e.symm y) = y := e.apply_symm_apply
    rw [h2] at h1
    exact (h2 _).trans h1.symm)⟩
  let ι : EquivariantRepMap (MonoidHom.id Γ) A A := ⟨LinearMap.id, fun _ _ => rfl⟩
  have h1 := coh_comp φ ψ ι (fun _ => rfl) e.symm_apply_apply n x
  rw [hx, map_zero, coh_id ι (fun _ => rfl) (fun _ => rfl)] at h1
  exact h1.symm
def conjRepMap (M : Rep T Γ) (γ : Γ) :
    EquivariantRepMap (MulAut.conjNormal γ⁻¹ : MulAut N).toMonoidHom (Rep.res N.subtype M) (Rep.res N.subtype M) where
  l := M.ρ γ
  h g x := by
    show M.ρ γ (M.ρ ((MulAut.conjNormal γ⁻¹ g : N) : Γ) x) = M.ρ (g : Γ) (M.ρ γ x)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
def conjRho (M : Rep T Γ) (b : ℕ) : Representation T Γ (groupCohomology (Rep.res N.subtype M) b) where
  toFun γ := (conjRepMap N M γ).coh b
  map_one' := LinearMap.ext (coh_id _ (fun x => by simp) (fun x => by simp [conjRepMap]) b)
  map_mul' γ δ := LinearMap.ext fun x => (coh_comp (conjRepMap N M δ) (conjRepMap N M γ) (conjRepMap N M (γ * δ))
    (fun x => by simp) (fun x => by simp [conjRepMap]) b x).symm
theorem conjRho_connecting {A B C : Rep T Γ} (E : RepShortExact A B C) (γ : Γ) (b : ℕ) (x) :
    conjRho N A (b + 1) γ ((E.res N.subtype).dl b x) = (E.res N.subtype).dl b (conjRho N C b γ x) :=
  RepShortExact.nat (E.res N.subtype) (E.res N.subtype) (conjRepMap N A γ) (conjRepMap N B γ) (conjRepMap N C γ)
    (fun x => E.i.h γ x) (fun x => E.p.h γ x) b x
theorem dimensionShift_res_connecting_surjective (M : Rep T Γ) (b : ℕ) : Function.Surjective (((dimensionShiftShortExact M).res N.subtype).dl b) := fun y =>
  (((dimensionShiftShortExact M).res N.subtype).ex1 b y).1 (groupCohomology_res_coind_succ_eq_zero M N b _)
theorem dimensionShift_res_connecting_injective (M : Rep T Γ) (b : ℕ) : Function.Injective (((dimensionShiftShortExact M).res N.subtype).dl (b + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (((dimensionShiftShortExact M).res N.subtype).ex3 (b + 1) x).1 hx
  rw [groupCohomology_res_coind_succ_eq_zero M N b y, map_zero]
theorem conj_triv (g : N) (b : ℕ) : ∀ (M : Rep T Γ) x, conjRho N M b g x = x := by
  induction b with
  | zero =>
    intro M x
    apply cohomologyZeroIncl_injective
    exact (cohomologyZeroIncl_coh (conjRepMap N M g) x).trans (rho_cohomologyZeroIncl (Rep.res N.subtype M) x g)
  | succ b ih =>
    intro M x
    obtain ⟨y, rfl⟩ := dimensionShift_res_connecting_surjective N M b x
    rw [conjRho_connecting, ih]
def cohomologyQuotientRep (M : Rep T Γ) (b : ℕ) : Rep T (Γ ⧸ N) :=
  Rep.of (X := groupCohomology (Rep.res N.subtype M) b)
    (QuotientGroup.lift N (conjRho N M b) fun g hg => LinearMap.ext (conj_triv N ⟨g, hg⟩ b M))
theorem cohomologyQuotientRep_rho (M : Rep T Γ) (b : ℕ) (γ : Γ) (x) : (cohomologyQuotientRep N M b).ρ (γ : Γ ⧸ N) x = conjRho N M b γ x := rfl
theorem cohomologyQuotientRep_isConjugationCohomology (M : Rep T Γ) (b : ℕ) : IsConjugationCohomology N M b (cohomologyQuotientRep N M b) (LinearEquiv.refl T _) :=
  ⟨fun γ z z' h => coh_pi (conjRepMap N M γ) b z z' h⟩
def cohomologyQuotientRepMap {A B : Rep T Γ} (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (b : ℕ) :
    EquivariantRepMap (MonoidHom.id _) (cohomologyQuotientRep N A b) (cohomologyQuotientRep N B b) where
  l := (φ.res N.subtype).coh b
  h g x := by
    induction g using QuotientGroup.induction_on with
    | H γ => exact coh_sq (conjRepMap N A γ) (φ.res N.subtype) (φ.res N.subtype) (conjRepMap N B γ) (fun _ => rfl)
              (fun x => φ.h γ x) b x
def cohomologyQuotientConnecting {A B C : Rep T Γ} (E : RepShortExact A B C) (b : ℕ) : EquivariantRepMap (MonoidHom.id _) (cohomologyQuotientRep N C b) (cohomologyQuotientRep N A (b + 1)) where
  l := (E.res N.subtype).dl b
  h g x := by
    induction g using QuotientGroup.induction_on with
    | H γ => exact (conjRho_connecting N E γ b x).symm
def inflationRepMap (M : Rep T Γ) : EquivariantRepMap (QuotientGroup.mk' N) (cohomologyQuotientRep N M 0) M where
  l := cohomologyZeroIncl (Rep.res N.subtype M)
  h γ x := cohomologyZeroIncl_coh (conjRepMap N M γ) x
theorem inf_surj (M : Rep T Γ) : Function.Surjective ((inflationRepMap N M).coh 0) := by
  intro y
  obtain ⟨x, hx⟩ := exists_cohomologyZeroIncl_eq_of_invariant (Rep.res N.subtype M) (cohomologyZeroIncl M y) fun g => rho_cohomologyZeroIncl M y g
  obtain ⟨z, hz⟩ := exists_cohomologyZeroIncl_eq_of_invariant (cohomologyQuotientRep N M 0) x fun g => by
    induction g using QuotientGroup.induction_on with
    | H γ =>
      apply cohomologyZeroIncl_injective (Rep.res N.subtype M)
      refine ((inflationRepMap N M).h γ x).trans ?_
      show M.ρ γ (cohomologyZeroIncl (Rep.res N.subtype M) x) = _
      rw [hx, rho_cohomologyZeroIncl]
  refine ⟨z, cohomologyZeroIncl_injective M ?_⟩
  rw [cohomologyZeroIncl_coh, hz]
  exact hx
theorem cohomologyQuotientRepMap_zero_injective {A B : Rep T Γ} (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : Function.Injective φ.l) :
    Function.Injective (cohomologyQuotientRepMap N φ 0).l := fun x y e => by
  apply cohomologyZeroIncl_injective (Rep.res N.subtype A)
  apply h
  exact (cohomologyZeroIncl_coh (φ.res N.subtype) x).symm.trans
    ((congrArg (cohomologyZeroIncl (Rep.res N.subtype B)) e).trans (cohomologyZeroIncl_coh (φ.res N.subtype) y))
theorem lowStep (M : Rep T Γ) (n : ℕ) (a : groupCohomology (cohomologyQuotientRep N (shift M) 0) n)
    (ha : (cohomologyQuotientConnecting N (dimensionShiftShortExact M) 0).coh n a = 0) :
    (dimensionShiftShortExact M).dl n ((inflationRepMap N (shift M)).coh n a) ∈ LinearMap.range ((inflationRepMap N M).coh (n + 1)) := by
  let E := dimensionShiftShortExact M
  let E2 := kerShortExact (cohomologyQuotientConnecting N E 0) (dimensionShift_res_connecting_surjective N M 0)
  let E1 := toKerShortExact (cohomologyQuotientRepMap N E.i 0) (cohomologyQuotientRepMap N E.p 0) (cohomologyQuotientConnecting N E 0) (cohomologyQuotientRepMap_zero_injective N E.i E.inj)
    ((E.res N.subtype).ex2 0) ((E.res N.subtype).ex3 0)
  let κ : EquivariantRepMap (QuotientGroup.mk' N) (kernelRep₃ (cohomologyQuotientConnecting N E 0)) (shift M) :=
    ⟨(inflationRepMap N (shift M)).l ∘ₗ E2.i.l, (E2.i.comp (inflationRepMap N (shift M))).h⟩
  obtain ⟨c, rfl⟩ := (E2.ex2 n a).1 ha
  rw [coh_comp E2.i (inflationRepMap N (shift M)) κ (fun _ => rfl) (fun _ => rfl)]
  exact ⟨E1.dl n c, RepShortExact.nat E1 E (inflationRepMap N M) (inflationRepMap N _) κ
    (fun x => (cohomologyZeroIncl_coh (E.i.res N.subtype) x).symm) (fun x => (cohomologyZeroIncl_coh (E.p.res N.subtype) x).symm) n c⟩
theorem filt (n : ℕ) : ∀ M : Rep T Γ, ∃ G : ℕ → Submodule T (groupCohomology M n),
    G 0 = LinearMap.range ((inflationRepMap N M).coh n) ∧ G n = ⊤ ∧
      ∀ b c, b + 1 + c = n → IsQuotientBoundedBy (G b) (G (b + 1)) (groupCohomology (cohomologyQuotientRep N M (b + 1)) c) := by
  induction n with
  | zero =>
    intro M
    exact ⟨fun _ => ⊤, (LinearMap.range_eq_top.2 (inf_surj N M)).symm, rfl, fun b c h => by omega⟩
  | succ n ih =>
    intro M
    obtain ⟨G, h0, hn, hG⟩ := ih (shift M)
    let E := dimensionShiftShortExact M
    refine ⟨fun b => Nat.casesOn b (LinearMap.range ((inflationRepMap N M).coh (n + 1))) fun b => (G b).map (E.dl n),
      rfl, ?_, fun b c h => ?_⟩
    · show (G n).map (E.dl n) = ⊤
      rw [hn, Submodule.map_top, LinearMap.range_eq_top]
      exact fun y => (E.ex1 n y).1 (groupCohomology_coind_succ_eq_zero M n _)
    · cases b with
      | zero =>
        obtain rfl : c = n := by omega
        refine ⟨LinearMap.range (((cohomologyQuotientConnecting N E 0).coh c).prod (E.dl c ∘ₗ (inflationRepMap N (shift M)).coh c)), ?_, ?_⟩
        · rintro _ ⟨v, hv, rfl⟩
          rw [h0] at hv
          obtain ⟨a, rfl⟩ := hv
          exact ⟨_, a, rfl⟩
        · rintro v ⟨a, ha⟩
          obtain ⟨e1, rfl⟩ := Prod.mk.inj ha
          exact lowStep N M c a e1
      | succ b =>
        obtain ⟨R, hR, hR'⟩ := hG b c (by omega)
        refine ⟨R.map (((cohomologyQuotientConnecting N E (b + 1)).coh c).prodMap (E.dl n)), ?_, ?_⟩
        · rintro _ ⟨v, hv, rfl⟩
          obtain ⟨a, ha⟩ := hR v hv
          exact ⟨_, (a, v), ha, rfl⟩
        · rintro v ⟨⟨a, w⟩, ha, e⟩
          obtain ⟨e1, rfl⟩ := Prod.mk.inj e
          obtain rfl : a = 0 := coh_inj (cohomologyQuotientConnecting N E (b + 1)) ⟨dimensionShift_res_connecting_injective N M b, dimensionShift_res_connecting_surjective N M (b + 1)⟩ c a e1
          exact ⟨w, hR' w ha, rfl⟩
end ArithmeticGroupCohomology.HochschildSerrePairMaps
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.HochschildSerreNaturality
open HochschildSerrePairMaps
theorem aeval_semi {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (l : X →ₗ[T] Y) (u : Module.End T X) (v : Module.End T Y) (h : ∀ x, l (u x) = v (l x)) (p : Polynomial T)
    (x : X) : l (Polynomial.aeval u p x) = Polynomial.aeval v p (l x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval v), Module.End.mul_apply, Module.End.mul_apply,
      ih, Polynomial.aeval_X, Polynomial.aeval_X, h]
theorem pow_semi {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (l : X →ₗ[T] Y) (u : Module.End T X) (v : Module.End T Y) (h : ∀ x, l (u x) = v (l x)) (p : Polynomial T)
    (k : ℕ) (x : X) : l ((Polynomial.aeval u p ^ k) x) = (Polynomial.aeval v p ^ k) (l x) := by
  rw [← map_pow, ← map_pow]
  exact aeval_semi l u v h _ x
variable {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] {φ : Γ →* Γ} (hφ : ∀ x ∈ N, φ x ∈ N)
def coPair {M : Rep T Γ} (f : EquivariantRepMap φ M M) : EquivariantRepMap φ (coind1 M) (coind1 M) where
  l := (LinearMap.compLeft f.l Γ) ∘ₗ LinearMap.funLeft T M.V φ
  h g F := funext fun x => by
    show f.l ((F : Γ → M.V) (φ x * φ g)) = f.l ((F : Γ → M.V) (φ (x * g)))
    rw [map_mul]
theorem coPair_i {M : Rep T Γ} (f : EquivariantRepMap φ M M) (x) : (toCo M).l (f.l x) = (coPair f).l ((toCo M).l x) :=
  funext fun g => (f.h g x).symm
def shPair {M : Rep T Γ} (f : EquivariantRepMap φ M M) : EquivariantRepMap φ (shift M) (shift M) where
  l := (LinearMap.range (toCo M).l).mapQ (LinearMap.range (toCo M).l) (coPair f).l (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, coPair_i f x⟩)
  h g x := by
    obtain ⟨y, rfl⟩ := (dimensionShiftShortExact M).surj x
    exact congrArg (dimensionShiftShortExact M).p.l ((coPair f).h g y)
theorem shPair_p {M : Rep T Γ} (f : EquivariantRepMap φ M M) (x) :
    (dimensionShiftShortExact M).p.l ((coPair f).l x) = (shPair f).l ((dimensionShiftShortExact M).p.l x) := rfl
def restrictPair {M : Rep T Γ} (f : EquivariantRepMap φ M M) :
    EquivariantRepMap (restrictTo N φ hφ) (Rep.res N.subtype M) (Rep.res N.subtype M) := ⟨f.l, fun g x => f.h g x⟩
def qPair {M : Rep T Γ} (f : EquivariantRepMap φ M M) (b : ℕ) :
    EquivariantRepMap (QuotientGroup.map N N φ hφ) (cohomologyQuotientRep N M b) (cohomologyQuotientRep N M b) where
  l := (restrictPair N hφ f).coh b
  h g x := by
    induction g using QuotientGroup.induction_on with
    | H γ => exact coh_sq (conjRepMap N M (φ γ)) (restrictPair N hφ f) (restrictPair N hφ f) (conjRepMap N M γ)
              (fun x => Subtype.ext (by simp [restrictTo])) (fun x => f.h γ x) b x
theorem dimensionShift_connecting_naturality {M : Rep T Γ} (f : EquivariantRepMap φ M M) (n : ℕ) (x) :
    (dimensionShiftShortExact M).dl n ((shPair f).coh n x) = f.coh (n + 1) ((dimensionShiftShortExact M).dl n x) :=
  (RepShortExact.nat (dimensionShiftShortExact M) (dimensionShiftShortExact M) f (coPair f) (shPair f) (coPair_i f) (shPair_p f) n x).symm
theorem cohomologyQuotientConnecting_naturality {M : Rep T Γ} (f : EquivariantRepMap φ M M) (b c : ℕ) (x) :
    (cohomologyQuotientConnecting N (dimensionShiftShortExact M) b).coh c ((qPair N hφ (shPair f) b).coh c x) =
      (qPair N hφ f (b + 1)).coh c ((cohomologyQuotientConnecting N (dimensionShiftShortExact M) b).coh c x) :=
  coh_sq (qPair N hφ (shPair f) b) (cohomologyQuotientConnecting N (dimensionShiftShortExact M) b) (cohomologyQuotientConnecting N (dimensionShiftShortExact M) b) (qPair N hφ f (b + 1))
    (fun _ => rfl) (fun y => (RepShortExact.nat ((dimensionShiftShortExact M).res N.subtype) ((dimensionShiftShortExact M).res N.subtype)
    (restrictPair N hφ f) (restrictPair N hφ (coPair f)) (restrictPair N hφ (shPair f)) (coPair_i f) (shPair_p f) b y).symm) c x
theorem inf_nat {M : Rep T Γ} (f : EquivariantRepMap φ M M) (n : ℕ) (x) :
    (inflationRepMap N M).coh n ((qPair N hφ f 0).coh n x) = f.coh n ((inflationRepMap N M).coh n x) :=
  coh_sq (qPair N hφ f 0) (inflationRepMap N M) (inflationRepMap N M) f (fun _ => rfl) (fun y => (cohomologyZeroIncl_coh (restrictPair N hφ f) y)) n x
theorem main (p : Polynomial T) (n : ℕ) : ∀ (M : Rep T Γ) (f : EquivariantRepMap φ M M),
    (∀ b c, b + 1 + c = n → ∀ x, Polynomial.aeval ((qPair N hφ f (b + 1)).coh c) p x = 0) →
    ∀ x, (Polynomial.aeval (f.coh n) p ^ n) x ∈ LinearMap.range ((inflationRepMap N M).coh n) := by
  induction n with
  | zero => exact fun M f _ x => inf_surj N M _
  | succ n ih =>
    intro M f h x
    obtain ⟨y, rfl⟩ := ((dimensionShiftShortExact M).ex1 n x).1 (groupCohomology_coind_succ_eq_zero M n _)
    obtain ⟨a, ha⟩ := ih (shift M) (shPair f) (fun b c e z =>
      coh_inj (cohomologyQuotientConnecting N (dimensionShiftShortExact M) (b + 1)) ⟨dimensionShift_res_connecting_injective N M b, dimensionShift_res_connecting_surjective N M (b + 1)⟩ c _ (by
        rw [aeval_semi _ _ _ (cohomologyQuotientConnecting_naturality N hφ f (b + 1) c)]
        exact h (b + 1) c (by omega) _)) y
    rw [← pow_semi _ _ _ (dimensionShift_connecting_naturality f n), pow_succ', Module.End.mul_apply, ← ha,
      ← aeval_semi _ _ _ (inf_nat N hφ (shPair f) n)]
    refine lowStep N M n _ ?_
    rw [aeval_semi _ _ _ (cohomologyQuotientConnecting_naturality N hφ f 0 n)]
    exact h 0 n (by omega) _
end ArithmeticGroupCohomology.HochschildSerreNaturality
namespace ArithmeticGroupCohomology
open HochschildSerrePairMaps HochschildSerreNaturality
theorem hsNat : HochschildSerreNatural := by
  intro T Γ _ _ N _ M φ hφ f
  let g : EquivariantRepMap φ M M := ⟨f.hom.toLinearMap, fun γ x => LinearMap.congr_fun (f.hom.isIntertwining' γ) x⟩
  refine ⟨cohomologyQuotientRep N M, fun b => LinearEquiv.refl T _, fun b => (qPair N hφ g b).hom, cohomologyQuotientRep_isConjugationCohomology N M,
    fun b x => rfl, fun n p h x => ?_⟩
  obtain ⟨a, ha⟩ := main N hφ p n M g (fun b c e z => by
    obtain rfl : c = n - (b + 1) := by omega
    exact h (b + 1) (by omega) z) x
  show (Polynomial.aeval (g.coh n) p ^ (n + 1)) x = 0
  rw [pow_succ', Module.End.mul_apply, ← ha, ← aeval_semi _ _ _ (inf_nat N hφ g n)]
  exact (congrArg _ (h 0 n.zero_le a)).trans (map_zero _)
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology Polynomial
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open HochschildSerrePairMaps HochschildSerreNaturality
variable {T Γ G H : Type} [CommRing T] [Group Γ] [Group G] [Group H]

theorem piSurj (M : Rep T G) (n : ℕ) (c : groupCohomology M n) : ∃ z, π M n z = c :=
  groupCohomology_induction_on (C := fun c => ∃ z, π M n z = c) c fun z => ⟨z, rfl⟩

theorem exists_cocycle_map {f : G →* H} {A : Rep T H} {B : Rep T G} (φ : EquivariantRepMap f A B) (n : ℕ) (z : cocycles A n) :
    ∃ z' : cocycles B n, ∀ x : Fin n → G, (iCocycles B n z' : (Fin n → G) → B.V) x =
      φ.l ((iCocycles A n z : (Fin n → H) → A.V) fun i => f (x i)) :=
  ⟨cocyclesMap f φ.hom n z, fun x => congrFun (CocyclesAsFunctions.map_pi f φ.hom n z) x⟩

theorem cohExt {f g : G →* H} {A : Rep T H} {B : Rep T G} (φ : EquivariantRepMap f A B) (ψ : EquivariantRepMap g A B)
    (e : ∀ x, f x = g x) (e' : ∀ x, φ.l x = ψ.l x) (n : ℕ) : φ.coh n = ψ.coh n := by
  obtain rfl : f = g := MonoidHom.ext e
  obtain ⟨l, h1⟩ := φ
  obtain ⟨l', h2⟩ := ψ
  obtain rfl : l = l' := LinearMap.ext e'
  rfl

theorem hsR (N : Subgroup Γ) [N.Normal] {φ : Γ →* Γ} (hφ : ∀ x ∈ N, φ x ∈ N) {M : Rep T Γ} (g : EquivariantRepMap φ M M)
    (n : ℕ) (p : T[X]) (h : ∀ b ≤ n, ∀ c x, aeval ((qPair N hφ g b).coh c) p x = 0) :
    aeval (g.coh n) p ^ (n + 1) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, ha⟩ := main N hφ p n M g (fun b c e z => h (b + 1) (by omega) c z) x
  rw [pow_succ', Module.End.mul_apply, ← ha, ← aeval_semi _ _ _ (inf_nat N hφ g n)]
  exact (congrArg _ (h 0 n.zero_le n a)).trans (map_zero _)

theorem innerTriv {M : Rep T Γ} (γ : Γ) {φ : Γ →* Γ} (hφ : ∀ x, φ x = γ⁻¹ * x * γ) (f : EquivariantRepMap φ M M)
    (hf : ∀ x, f.l x = M.ρ γ x) (n : ℕ) (x : groupCohomology M n) : f.coh n x = x := by
  let r : EquivariantRepMap (⊤ : Subgroup Γ).subtype M (Rep.res (⊤ : Subgroup Γ).subtype M) := ⟨LinearMap.id, fun _ _ => rfl⟩
  let s : EquivariantRepMap ((MonoidHom.id Γ).codRestrict ⊤ fun x => Subgroup.mem_top x) (Rep.res (⊤ : Subgroup Γ).subtype M) M :=
    ⟨LinearMap.id, fun _ _ => rfl⟩
  let i : EquivariantRepMap (MonoidHom.id Γ) M M := ⟨LinearMap.id, fun _ _ => rfl⟩
  have h1 : ∀ y, s.coh n (r.coh n y) = y := fun y =>
    (coh_comp r s i (fun _ => rfl) (fun _ => rfl) n y).trans (coh_id i (fun _ => rfl) (fun _ => rfl) n y)
  have h2 := coh_sq f r r (conjRepMap ⊤ M γ) (fun x => by simp [hφ]) (fun x => hf x) n x
  have h3 : (conjRepMap ⊤ M γ).coh n (r.coh n x) = r.coh n x := conj_triv ⊤ ⟨γ, trivial⟩ n M _
  rw [← h1 (f.coh n x), h2, h3, h1]

abbrev Cmt (M : Rep T Γ) : Subalgebra T (Module.End T M.V) := Subalgebra.centralizer T (Set.range M.ρ)

def toMor {M : Rep T Γ} (u : Cmt M) : EquivariantRepMap (MonoidHom.id Γ) M M :=
  ⟨u.1, fun g x => (LinearMap.congr_fun (u.2 (M.ρ g) ⟨g, rfl⟩) x).symm⟩

def ofComm {M : Rep T Γ} (u : Module.End T M.V) (h : ∀ g x, u (M.ρ g x) = M.ρ g (u x)) : Cmt M :=
  ⟨u, by rintro _ ⟨g, rfl⟩; exact LinearMap.ext fun x => (h g x).symm⟩

def cohAlg (M : Rep T Γ) (n : ℕ) : Cmt M →ₐ[T] Module.End T (groupCohomology M n) where
  toFun u := (toMor u).coh n
  map_one' := LinearMap.ext (coh_id _ (fun _ => rfl) (fun _ => rfl) n)
  map_mul' u v := LinearMap.ext fun x =>
    (coh_comp (toMor v) (toMor u) (toMor (u * v)) (fun _ => rfl) (fun _ => rfl) n x).symm
  map_zero' := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := piSurj M n x
    rw [coh_pi (toMor 0) n z 0 (fun x => by rw [map_zero]; rfl), map_zero]; rfl
  map_add' u v := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := piSurj M n x
    obtain ⟨a, ha⟩ := exists_cocycle_map (toMor u) n z
    obtain ⟨b, hb⟩ := exists_cocycle_map (toMor v) n z
    rw [LinearMap.add_apply, coh_pi _ n z a ha, coh_pi _ n z b hb, ← map_add]
    refine coh_pi _ n z _ fun x => ?_
    rw [map_add, Pi.add_apply, ha, hb]; rfl
  commutes' c := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := piSurj M n x
    rw [coh_pi (toMor _) n z (c • z) (fun x => by rw [map_smul]; rfl), map_smul]; rfl

theorem isNilpotent_of_mul_eq_mul_sub {A : Type} [Ring A] (t v b : A) (h1 : t * v = b * v - b) (h2 : v * b = b * v)
    (h3 : IsNilpotent (v - 1)) : IsNilpotent t := by
  have hu : IsUnit v := by simpa using h3.isUnit_add_one
  obtain ⟨u, rfl⟩ := hu
  have hc : Commute (u : A) b := h2
  have e : t = (u - 1) * (b * (u⁻¹ : Aˣ)) := by
    have : t = (t * u) * (u⁻¹ : Aˣ) := by simp
    rw [this, h1, ← h2, ← mul_assoc, sub_mul, sub_mul, sub_mul, one_mul]
  rw [e]
  refine Commute.isNilpotent_mul_right ?_ h3
  refine Commute.sub_left ?_ (Commute.one_left _)
  exact hc.mul_right (Commute.units_inv_right (Commute.refl _))

theorem aevalU {A : Type} [Ring A] [Algebra T A] (u : A) (e : ℕ) : aeval u ((X - 1 : T[X]) ^ e) = (u - 1) ^ e := by
  simp

theorem topUnip (N : Subgroup Γ) [N.Normal] {M : Rep T Γ} (V : Cmt M) (z : Γ)
    (hz : ∀ q : Γ ⧸ N, (z : Γ ⧸ N) * q = q * z)
    (h : ∀ b, IsNilpotent (((toMor V).res N.subtype).coh b * conjRho N M b z - 1)) (n : ℕ) :
    IsNilpotent (cohAlg M n V - 1) := by
  choose e he using h
  let E := (Finset.range (n + 1)).sup e
  have key := hsR N (φ := MonoidHom.id Γ) (fun _ h => h) (toMor V) n ((X - 1) ^ E) fun b hb c x => by
    let V' : Cmt (cohomologyQuotientRep N M b) := ofComm (cohomologyQuotientRepMap N (toMor V) b).l (cohomologyQuotientRepMap N (toMor V) b).h
    let Z' : Cmt (cohomologyQuotientRep N M b) := ofComm ((cohomologyQuotientRep N M b).ρ z) fun g x => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hz]
    have h1 : (qPair N (fun _ h => h) (toMor V) b).coh c = cohAlg _ c V' :=
      cohExt _ (toMor V') (fun q => by induction q using QuotientGroup.induction_on with | H q => rfl)
        (fun x => LinearMap.congr_fun (cohExt _ ((toMor V).res N.subtype) (fun _ => rfl) (fun _ => rfl) b) x) c
    have h2 : cohAlg _ c Z' = 1 := LinearMap.ext (innerTriv (z : Γ ⧸ N)
      (fun q => by rw [mul_assoc, ← hz, inv_mul_cancel_left]; rfl) (toMor Z') (fun _ => rfl) c)
    have h3 : (V' * Z' - 1) ^ E = 0 := by
      refine pow_eq_zero_of_le (Finset.le_sup (f := e) (Finset.mem_range.2 (Nat.lt_succ_of_le hb))) ?_
      exact Subtype.ext (he b)
    have h4 := congrArg (cohAlg _ c) h3
    rw [map_pow, map_sub, map_mul, h2, mul_one, map_one, map_zero] at h4
    rw [h1, aevalU, h4]; rfl
  rw [aevalU, ← pow_mul] at key
  exact ⟨_, key⟩

theorem coh_eq_self_of_trivial_action (hfix : MultiFix) {A : Type} [Group A] (M : Rep T A) (hM : ∀ g x, M.ρ g x = x) (d l : ℕ)
    (e : A ≃* Multiplicative (Fin d → ℤ)) (φ : A →* A) (hφ : ∀ a, ∃ c, φ a = a * c ^ l) (hl : ∀ v : M.V, l • v = 0)
    (f : EquivariantRepMap φ M M) (hf : ∀ x, f.l x = x) (b : ℕ) (x : groupCohomology M b) : f.coh b x = x := by
  let r : EquivariantRepMap (MonoidHom.id A) M (Rep.trivial T A M.V) := ⟨LinearMap.id, hM⟩
  let s : EquivariantRepMap (MonoidHom.id A) (Rep.trivial T A M.V) M := ⟨LinearMap.id, fun g x => (hM g x).symm⟩
  let i : EquivariantRepMap (MonoidHom.id A) M M := ⟨LinearMap.id, fun _ _ => rfl⟩
  let t : EquivariantRepMap φ (Rep.trivial T A M.V) (Rep.trivial T A M.V) := ⟨LinearMap.id, fun _ _ => rfl⟩
  have h1 : ∀ y, s.coh b (r.coh b y) = y := fun y =>
    (coh_comp r s i (fun _ => rfl) (fun _ => rfl) b y).trans (coh_id i (fun _ => rfl) (fun _ => rfl) b y)
  have h2 := coh_sq f r r t (fun x => rfl) (fun x => hf x) b x
  have h3 : t.coh b (r.coh b x) = r.coh b x := hfix T A M.V d l e φ hφ hl b _
  rw [← h1 (f.coh b x), h2, h3, h1]

theorem twoStep (hfix : MultiFix) (l : ℕ) (hl : (l : T) = 0) (M : Rep T H) (hM : ∀ g x, M.ρ g x = x)
    (Z : Subgroup H) [Z.Normal] (hZ : Z ≤ Subgroup.center H) (φ : H →* H) (hφ : ∀ x ∈ Z, φ x ∈ Z) (r s : ℕ)
    (e1 : Z ≃* Multiplicative (Fin r → ℤ)) (e2 : H ⧸ Z ≃* Multiplicative (Fin s → ℤ))
    (h1 : ∀ a : Z, ∃ c : Z, φ a = a * c ^ l) (h2 : ∀ a, ∃ c, ((φ a : H) : H ⧸ Z) = (a * c ^ l : H))
    (f : EquivariantRepMap φ M M) (hf : ∀ x, f.l x = x) (n : ℕ) : (f.coh n - 1) ^ (n + 1) = 0 := by
  have hk : ∀ (W : Type) [AddCommGroup W] [Module T W] (v : W), l • v = 0 := fun W _ _ v => by
    rw [← Nat.cast_smul_eq_nsmul T, hl, zero_smul]
  have key := hsR Z hφ f n ((X - 1) ^ 1) fun b hb c x => by
    rw [aevalU, pow_one, LinearMap.sub_apply, sub_eq_zero]
    refine coh_eq_self_of_trivial_action hfix _ (fun q y => ?_) s l e2 _ (fun q => ?_) (hk _) _ (fun y => ?_) c x
    · induction q using QuotientGroup.induction_on with
      | H q =>
        refine coh_id (conjRepMap Z M q) (fun a => Subtype.ext ?_) (hM q) b y
        have := Subgroup.mem_center_iff.1 (hZ a.2) q⁻¹
        simp [this]
    · induction q using QuotientGroup.induction_on with
      | H q =>
        obtain ⟨c, hc⟩ := h2 q
        exact ⟨c, hc⟩
    · refine coh_eq_self_of_trivial_action hfix (Rep.res Z.subtype M) (fun g x => hM _ _) r l e1 _ (fun a => ?_) (hk _)
        (restrictPair Z hφ f) hf b y
      obtain ⟨c, hc⟩ := h1 a
      exact ⟨c, Subtype.ext hc⟩
  rwa [aevalU, pow_one] at key

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
section
open CategoryTheory groupCohomology Polynomial NumberField
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open HochschildSerrePairMaps HochschildSerreNaturality
variable {E : Type} [Field E] [NumberField E] {H : Type} [Group H]

theorem latIso {m : ℕ} (ψ : H → Fin m → E) (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b) (hinj : Function.Injective ψ)
    (D : E) (hD : D ≠ 0) (hb : ∀ a i, ∃ o : 𝓞 E, (o : E) = D * ψ a i) :
    ∃ r, Nonempty (H ≃* Multiplicative (Fin r → ℤ)) := by
  choose o ho using hb
  have hoa : ∀ a b, o (a * b) = o a + o b := fun a b => funext fun i => by
    apply RingOfIntegers.ext
    rw [Pi.add_apply, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add]
    simp only [← RingOfIntegers.coe_eq_algebraMap]
    rw [ho, ho, ho, hadd, Pi.add_apply, mul_add]
  let f : H →* Multiplicative (Fin m → 𝓞 E) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (o a))
    fun a b => by rw [hoa]; rfl
  have hf : Function.Injective f := fun a b h => hinj (funext fun i => by
    have : o a = o b := h
    apply mul_left_cancel₀ hD
    rw [← ho, ← ho, this])
  let S : Submodule ℤ (Fin m → 𝓞 E) := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup' f.range)
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Module.finBasis ℤ (Fin m → 𝓞 E)) S
  let e1 : H ≃* f.range := MonoidHom.ofInjective hf
  let e2 : f.range ≃* Multiplicative S :=
    { toFun := fun x => Multiplicative.ofAdd ⟨x.1.toAdd, x.2⟩
      invFun := fun x => ⟨Multiplicative.ofAdd x.toAdd.1, x.toAdd.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨r, ⟨e1.trans (e2.trans (AddEquiv.toMultiplicative b.equivFun.toAddEquiv))⟩⟩

theorem powCong (l : ℕ) (hl : l.Prime) (μ w : E) (hw : IsIntegral ℤ w) (h : μ = 1 + l * w) :
    ∃ m0, ∀ m ≥ m0, ∃ s ∈ Subring.closure {μ}, μ ^ (l ^ m) = 1 + l * s := by
  set S := Subring.closure {μ}
  have hμ : μ ∈ S := Subring.subset_closure rfl
  have hβ : (l * w : E) ∈ S := by
    have := S.sub_mem hμ S.one_mem
    rwa [h, add_sub_cancel_left] at this
  obtain ⟨p, hp, hp0⟩ := hw
  have h1 : ∃ s ∈ S, (l * w : E) ^ p.natDegree = l * s := by
    have e : w ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, (p.coeff i : E) * w ^ i := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree] at hp0
      simp only [eq_intCast, Int.cast_one, one_mul] at hp0
      exact eq_neg_of_add_eq_zero_right hp0
    refine ⟨-∑ i ∈ Finset.range p.natDegree, (p.coeff i : E) * (l : E) ^ (p.natDegree - 1 - i) * (l * w) ^ i,
      S.neg_mem (S.sum_mem fun i _ => S.mul_mem (S.mul_mem (intCast_mem _ _) (S.pow_mem (natCast_mem _ _) _))
        (S.pow_mem hβ _)), ?_⟩
    rw [mul_pow, e, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hj, show i + j + 1 - 1 - i = j by omega]
    ring
  obtain ⟨s, hs, h1⟩ := h1
  refine ⟨p.natDegree, fun m hm => ?_⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hl (1 : S) ⟨_, hβ⟩ m
  have hr' := congrArg Subtype.val hr
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hm.trans (Nat.lt_pow_self hl.one_lt).le)
  refine ⟨s * (l * w) ^ j + (l * w) * r, S.add_mem (S.mul_mem hs (S.pow_mem hβ _)) (S.mul_mem hβ r.2), ?_⟩
  push_cast at hr'
  rw [h, hr', one_pow, hj, pow_add, h1]
  ring

theorem latCong {m : ℕ} (ψ : H → Fin m → E) (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b) (c : Monoid.End H) (μ : E)
    (hc : ∀ a, ψ (c a) = μ • ψ a) (l M : ℕ) (s : E) (hs : s ∈ Subring.closure {μ}) (h : μ ^ M = 1 + l * s) (a : H) :
    ∃ b, ψ ((c ^ M) a) = ψ (a * b ^ l) := by
  let f : H →* Multiplicative (Fin m → E) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (ψ a))
    fun a b => by rw [hadd]; rfl
  have hinv : ∀ a, ψ a⁻¹ = -ψ a := fun a => map_inv f a
  have hone : ψ 1 = 0 := map_one f
  have hpow : ∀ a, ψ (a ^ l) = l • ψ a := fun a => map_pow f a l
  have h1 : ∀ M a, ψ ((c ^ M) a) = μ ^ M • ψ a := fun M => by
    induction M with
    | zero => intro a; simp
    | succ M ih => intro a; rw [pow_succ, Monoid.End.coe_mul, Function.comp_apply, ih, hc, smul_smul, pow_succ]
  have h2 : ∀ a, ∃ b, ψ b = s • ψ a := by
    clear h
    induction hs using Subring.closure_induction with
    | mem x hx => obtain rfl : x = μ := hx; exact fun a => ⟨c a, hc a⟩
    | zero => exact fun a => ⟨1, by simp [hone]⟩
    | one => exact fun a => ⟨a, by simp⟩
    | add x y _ _ hx hy =>
      intro a
      obtain ⟨b, hb⟩ := hx a
      obtain ⟨b', hb'⟩ := hy a
      exact ⟨b * b', by rw [hadd, hb, hb', add_smul]⟩
    | neg x _ hx =>
      intro a
      obtain ⟨b, hb⟩ := hx a
      exact ⟨b⁻¹, by rw [hinv, hb, neg_smul]⟩
    | mul x y _ _ hx hy =>
      intro a
      obtain ⟨b, hb⟩ := hy a
      obtain ⟨b', hb'⟩ := hx b
      exact ⟨b', by rw [hb', hb, mul_smul]⟩
  obtain ⟨b, hb⟩ := h2 a
  exact ⟨b, by rw [h1, hadd, hpow, hb, h, add_smul, one_smul, mul_smul, Nat.cast_smul_eq_nsmul]⟩

structure Heis (E : Type) [Field E] [NumberField E] (H : Type) [Group H] (c : Monoid.End H) (μ ν : E) where
  al : H → Fin 2 → E
  th : H → E
  abelianCoordinateMul : ∀ a b, al (a * b) = al a + al b
  th_mul : ∀ a b, al a = 0 → th (a * b) = th a + th b
  cen : ∀ a b, al a = 0 → b * a = a * b
  inj : ∀ a, al a = 0 → th a = 0 → a = 1
  den : E
  den0 : den ≠ 0
  abelianCoordinateIntegral : ∀ a i, ∃ o : 𝓞 E, (o : E) = den * al a i
  th_int : ∀ a, ∃ o : 𝓞 E, (o : E) = den * th a
  eigenvector_property : ∀ a, al (c a) = μ • al a
  th_c : ∀ a, al a = 0 → th (c a) = ν * th a

theorem powCoh {T : Type} [CommRing T] (M : Rep T H) (hM : ∀ g x, M.ρ g x = x) (c : Monoid.End H)
    (f : EquivariantRepMap c M M) (hf : ∀ x, f.l x = x) (n e : ℕ) :
    ∃ f' : EquivariantRepMap (c ^ e : Monoid.End H) M M, (∀ x, f'.l x = x) ∧ f'.coh n = f.coh n ^ e := by
  induction e with
  | zero => exact ⟨⟨LinearMap.id, fun g x => by simp [hM]⟩, fun _ => rfl,
      LinearMap.ext (coh_id _ (fun _ => rfl) (fun _ => rfl) n)⟩
  | succ e ih =>
    obtain ⟨f', h1, h2⟩ := ih
    refine ⟨⟨LinearMap.id, fun g x => by simp [hM]⟩, fun _ => rfl, LinearMap.ext fun x => ?_⟩
    have : (f.coh n ^ (e + 1)) x = f.coh n (f'.coh n x) := by rw [h2, pow_succ']; rfl
    exact (coh_comp f' f _ (fun y => congrArg (fun u : Monoid.End H => u y) (pow_succ c e).symm)
      (fun x => by rw [h1, hf]; rfl) n x).symm.trans this.symm

theorem heisUnip (hfix : MultiFix) {k : Type} [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] (μ ν : E) (m : ℕ)
    (hμ : ∃ s ∈ Subring.closure {μ}, μ ^ (l ^ m) = 1 + l * s)
    (hν : ∃ s ∈ Subring.closure {ν}, ν ^ (l ^ m) = 1 + l * s)
    (c : Monoid.End H) (X : Heis E H c μ ν) (M : Rep k H) (hM : ∀ g x, M.ρ g x = x)
    (f : EquivariantRepMap c M M) (hf : ∀ x, f.l x = x) (n : ℕ) : (f.coh n - 1) ^ (l ^ m * (n + 1)) = 0 := by
  let A : H →* Multiplicative (Fin 2 → E) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (X.al a))
    fun a b => by rw [X.abelianCoordinateMul]; rfl
  have hZ : ∀ a, a ∈ A.ker ↔ X.al a = 0 := fun a => Iff.rfl
  have hc : ∀ a ∈ A.ker, c a ∈ A.ker := fun a ha => (hZ _).2 (by rw [X.eigenvector_property, (hZ a).1 ha, smul_zero])
  let c' : Monoid.End A.ker := restrictTo A.ker c hc
  have hc' : ∀ e (a : A.ker), ((c' ^ e) a : H) = (c ^ e) a := fun e => by
    induction e with
    | zero => intro a; rfl
    | succ e ih =>
      intro a
      rw [pow_succ, pow_succ, Monoid.End.coe_mul, Monoid.End.coe_mul, Function.comp_apply, ih]; rfl
  let ψ : A.ker → Fin 1 → E := fun a _ => X.th a
  have ψa : ∀ a b, ψ (a * b) = ψ a + ψ b := fun a b => funext fun _ => X.th_mul a b a.2
  have ψi : Function.Injective ψ := by
    let B : A.ker →* Multiplicative (Fin 1 → E) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (ψ a))
      fun a b => by rw [ψa]; rfl
    exact (injective_iff_map_eq_one B).2 fun a ha => Subtype.ext (X.inj a a.2 (congrFun (show ψ a = 0 from ha) 0))
  obtain ⟨r, ⟨e1⟩⟩ := latIso ψ ψa ψi X.den X.den0 fun a _ => X.th_int a
  obtain ⟨s, ⟨e2⟩⟩ := latIso (H := H ⧸ A.ker) (fun q => (QuotientGroup.kerLift A q).toAdd)
    (fun a b => by rw [map_mul]; rfl) (QuotientGroup.kerLift_injective A) X.den X.den0 fun q i => by
      induction q using QuotientGroup.induction_on with
      | H q => exact X.abelianCoordinateIntegral q i
  obtain ⟨f', h1, h2⟩ := powCoh M hM c f hf n (l ^ m)
  obtain ⟨sμ, s1, s2⟩ := hμ
  obtain ⟨sν, s3, s4⟩ := hν
  have key := twoStep hfix l (CharP.cast_eq_zero k l) M hM A.ker
    (fun a ha => Subgroup.mem_center_iff.2 fun b => X.cen a b ha) (c ^ l ^ m : Monoid.End H)
    (fun a ha => by rw [← hc' _ ⟨a, ha⟩]; exact Subtype.property _) r s e1 e2
    (fun a => by
      obtain ⟨b, hb⟩ := latCong ψ ψa c' ν (fun a => funext fun _ => X.th_c a a.2) l _ sν s3 s4 a
      exact ⟨b, (hc' _ a).symm.trans (congrArg Subtype.val (ψi hb))⟩)
    (fun a => by
      obtain ⟨b, hb⟩ := latCong X.al X.abelianCoordinateMul c μ X.eigenvector_property l _ sμ s1 s2 a
      exact ⟨b, QuotientGroup.kerLift_injective A hb⟩) f' h1 n
  have e : ((Polynomial.X - 1 : k[X]) ^ l ^ m) = Polynomial.X ^ l ^ m - 1 := by
    rw [sub_pow_char_pow, one_pow]
  have := congrArg (aeval (f.coh n)) e
  rw [aevalU, map_sub, map_pow, aeval_X, map_one] at this
  rw [pow_mul, this, ← h2, key]

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
section
open CategoryTheory groupCohomology Polynomial NumberField
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open HochschildSerrePairMaps HochschildSerreNaturality CocyclesAsFunctions
variable {E : Type} [Field E] [NumberField E] {k T R 𝒢 : Type} [Field k] [CommRing T] [Algebra k T] [Group R]
  [Group 𝒢] {K : Subgroup 𝒢} (a : (Level.triv k K).Act T) (ι : R →* 𝒢)

theorem val_eq_of_inv_mul_mem (f : Fn a k) {g g' : 𝒢} (h : g⁻¹ * g' ∈ K) : f.val g' = f.val g := by
  have := Fn.val_mul_level_eq_smul f ⟨_, h⟩ g
  simpa [Level.triv] using this

theorem compTriv (g : 𝒢) (γ) (x : k) : (compRep (Level.triv k K) ι g k).ρ γ x = x := by
  show (((((Level.triv k K).χ (toLev ι K g γ))⁻¹ : kˣ) : k) • LinearMap.id (R := k)) x = x
  simp [Level.triv]

def evM (g : 𝒢) : EquivariantRepMap (stabAt ι K g).subtype (coefficientRepOverBase a ι k) (compRep (Level.triv k K) ι g k) where
  l := { toFun := fun f => Fn.val (a := a) (N := k) f g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  h γ f := by
    refine Eq.trans ?_ (compTriv ι g γ _).symm
    show Fn.val (a := a) (N := k) f ((ι γ)⁻¹ * g) = Fn.val (a := a) (N := k) f g
    refine (val_eq_of_inv_mul_mem a f ?_).symm
    simpa [mul_assoc] using (mem_stabAt ι).1 γ.2

theorem evInj (n : ℕ) (x : groupCohomology (coefficientRepOverBase a ι k) n) (h : ∀ g, (evM a ι g).coh n x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := piSurj _ n x
  refine pi_of_cob _ n z (part1 (a := a) (ι := ι) (N := k) n _ Set.univ (fun g => ⟨1, g, trivial, by simp⟩) (CocyclesAsFunctions.d_hom_iCocycles_eq_zero _ n z)
    fun g _ => ?_)
  obtain ⟨z', hz'⟩ := exists_cocycle_map (evM a ι g) n z
  have h1 := cob_of_pi _ n z' ((coh_pi _ n z z' hz').symm.trans (h g))
  have e : (iCocycles _ n z' : (Fin n → _) → k) = _ := funext hz'
  rw [e] at h1
  exact h1

structure HeisenbergCoordinates (E : Type) [Field E] [NumberField E] (ι : R →* 𝒢) (K : Subgroup 𝒢) (N : Subgroup R) [N.Normal]
    (z : R) (μ ν : E) where
  al : R → Fin 2 → E
  th : R → E
  abelianCoordinateMulOfMem : ∀ a ∈ N, ∀ b ∈ N, al (a * b) = al a + al b
  th_mul : ∀ a ∈ N, ∀ b ∈ N, al a = 0 → th (a * b) = th a + th b
  cen : ∀ a ∈ N, ∀ b ∈ N, al a = 0 → b * a = a * b
  inj : ∀ a ∈ N, al a = 0 → th a = 0 → a = 1
  bd : ∀ g, ∃ D : E, D ≠ 0 ∧ ∀ a, g⁻¹ * ι a * g ∈ K →
    (∀ i, ∃ o : 𝓞 E, (o : E) = D * al a i) ∧ ∃ o : 𝓞 E, (o : E) = D * th a
  eigenvector_property : ∀ y : R, (y : R ⧸ N) = z → ∀ a ∈ N, al (y⁻¹ * a * y) = μ • al a
  th_c : ∀ y : R, (y : R ⧸ N) = z → ∀ a ∈ N, al a = 0 → th (y⁻¹ * a * y) = ν * th a

theorem unipV (hfix : MultiFix) (l : ℕ) [Fact l.Prime] [CharP k l] (N : Subgroup R) [N.Normal] (z : R) (μ ν : E)
    (hμ : ∃ w, IsIntegral ℤ w ∧ μ = 1 + l * w) (hν : ∃ w, IsIntegral ℤ w ∧ ν = 1 + l * w)
    (X : HeisenbergCoordinates E ι K N z μ ν) (hz : ∀ q : R ⧸ N, (z : R ⧸ N) * q = q * z)
    (vv : 𝒢 → 𝒢) (hv : ∀ (γ : R) g g', (ι γ * g)⁻¹ * g' ∈ K → (ι γ * vv g)⁻¹ * vv g' ∈ K)
    (hy : ∀ g, ∃ y : R, (y : R ⧸ N) = z ∧ (ι y * g)⁻¹ * vv g ∈ K)
    (V : Cmt (coefficientRepOverBase a ι k)) (hV : ∀ (f : Fn a k) g, Fn.val (a := a) (N := k) (V.1 f) g = f.val (vv g)) (n : ℕ) :
    IsNilpotent (cohAlg _ n V - 1) := by
  obtain ⟨w1, a1, a2⟩ := hμ
  obtain ⟨w2, b1, b2⟩ := hν
  obtain ⟨m1, hm1⟩ := powCong l Fact.out μ w1 a1 a2
  obtain ⟨m2, hm2⟩ := powCong l Fact.out ν w2 b1 b2
  refine topUnip N V z hz (fun b => ?_) n
  set U := ((toMor V).res N.subtype).coh b * conjRho N (coefficientRepOverBase a ι k) b z with hU
  refine ⟨l ^ (max m1 m2) * (b + 1), LinearMap.ext fun x => evInj a (ι.comp N.subtype) b _ fun g => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hy g
  have hN : ∀ γ : N, y⁻¹ * γ * y ∈ N := fun γ => by
    simpa using ‹N.Normal›.conj_mem _ γ.2 y⁻¹
  have hS : ∀ γ : stabAt (ι.comp N.subtype) K g, g⁻¹ * ι γ.1 * g ∈ K := fun γ => (mem_stabAt _).1 γ.2
  let c : Monoid.End (stabAt (ι.comp N.subtype) K g) := MonoidHom.mk'
    (fun γ => ⟨⟨_, hN γ.1⟩, (mem_stabAt _).2 (by
      have h1 := hv γ.1 g g (by simpa [mul_assoc] using K.inv_mem (hS γ))
      have := K.mul_mem (K.mul_mem hy2 (K.inv_mem h1)) (K.inv_mem hy2)
      simpa [mul_assoc] using this)⟩)
    fun a b => Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  obtain ⟨D, hD, hD'⟩ := X.bd g
  let Y : Heis E _ c μ ν :=
    { al := fun γ => X.al γ.1.1
      th := fun γ => X.th γ.1.1
      abelianCoordinateMul := fun a b => X.abelianCoordinateMulOfMem _ a.1.2 _ b.1.2
      th_mul := fun a b => X.th_mul _ a.1.2 _ b.1.2
      cen := fun a b h => Subtype.ext (Subtype.ext (X.cen _ a.1.2 _ b.1.2 h))
      inj := fun a h h' => Subtype.ext (Subtype.ext (X.inj _ a.1.2 h h'))
      den := D
      den0 := hD
      abelianCoordinateIntegral := fun a => (hD' _ (hS a)).1
      th_int := fun a => (hD' _ (hS a)).2
      eigenvector_property := fun a => X.eigenvector_property y hy1 _ a.1.2
      th_c := fun a => X.th_c y hy1 _ a.1.2 }
  let f : EquivariantRepMap c (compRep (Level.triv k K) (ι.comp N.subtype) g k) (compRep (Level.triv k K) (ι.comp N.subtype) g k) :=
    ⟨LinearMap.id, fun γ x => (compTriv (k := k) (K := K) _ g _ _).trans (compTriv (k := k) (K := K) _ g γ x).symm⟩
  have key := heisUnip hfix l μ ν (max m1 m2) (hm1 _ (le_max_left _ _)) (hm2 _ (le_max_right _ _)) c Y _
    (compTriv (k := k) (K := K) _ g) f (fun _ => rfl) b
  have hc : conjRho N (coefficientRepOverBase a ι k) b z = conjRho N (coefficientRepOverBase a ι k) b y :=
    congrArg (cohomologyQuotientRep N (coefficientRepOverBase a ι k) b).ρ hy1.symm
  have semi : ∀ x, (evM a (ι.comp N.subtype) g).coh b (U x) = f.coh b ((evM a (ι.comp N.subtype) g).coh b x) := by
    intro x
    rw [hU, hc]
    have e1 := coh_comp (conjRepMap N (coefficientRepOverBase a ι k) y) ((toMor V).res N.subtype) (EquivariantRepMap.comp _ _) (fun _ => rfl)
      (fun _ => rfl) b x
    refine (congrArg _ e1).trans (coh_sq _ (evM a (ι.comp N.subtype) g) (evM a (ι.comp N.subtype) g) f
      (fun γ => Subtype.ext (by
        show y⁻¹ * γ.1.1 * y⁻¹⁻¹ = y⁻¹ * γ.1.1 * y
        rw [inv_inv])) (fun φ => ?_) b x)
    refine (hV _ _).trans ?_
    show Fn.val (a := a) (N := k) φ ((ι y)⁻¹ * vv g) = Fn.val (a := a) (N := k) φ g
    exact val_eq_of_inv_mul_mem a φ (by simpa [mul_assoc] using hy2)
  have := aeval_semi _ U (f.coh b) semi ((Polynomial.X - 1) ^ (l ^ (max m1 m2) * (b + 1))) x
  rw [aevalU, aevalU, key] at this
  exact this

def mulScalarCommutant (t : T) : Cmt (coefficientRepOverBase a ι k) :=
  ofComm (a.toEnd k t) fun g x => ((Fn.rho a k ι g).map_smul t x).symm

theorem mulScalarCommutant_pow (t : T) (e : ℕ) (f : Fn a k) : (mulScalarCommutant a ι t ^ e).1 f = t ^ e • f := by
  have : (mulScalarCommutant a ι t ^ e).1 = a.toEnd k (t ^ e) := by rw [map_pow]; rfl
  rw [this]; rfl

theorem exists_pow_smul_groupCohomology_eq_zero (t : T) (V B : Cmt (coefficientRepOverBase a ι k)) (h1 : mulScalarCommutant a ι t * V = B * V - B) (h2 : V * B = B * V) (n : ℕ)
    (h3 : IsNilpotent (cohAlg _ n V - 1)) : ∃ e : ℕ, ∀ x : groupCohomology (coef a k ι) n, t ^ e • x = 0 := by
  obtain ⟨e, he⟩ := isNilpotent_of_mul_eq_mul_sub (cohAlg _ n (mulScalarCommutant a ι t)) (cohAlg _ n V) (cohAlg _ n B)
    (by rw [← map_mul, h1, map_sub, map_mul]) (by rw [← map_mul, h2, map_mul]) h3
  refine ⟨e, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := piSurj _ n x
  rw [← map_smul]
  refine pi_of_cob _ n _ ((cob_iff a ι k n _).2 ?_)
  have hc := (isCocycle_iff_isCocycle_overBase a ι k n _).1 (CocyclesAsFunctions.d_hom_iCocycles_eq_zero _ n z)
  have hz := iCocycles_mk (A := coefficientRepOverBase a ι k) _ hc
  obtain ⟨z', hz'⟩ := exists_cocycle_map (toMor (mulScalarCommutant a ι t ^ e)) n (cocyclesMk (A := coefficientRepOverBase a ι k) _ hc)
  have h4 := coh_pi _ n _ z' hz'
  rw [← map_pow] at he
  have h5 := cob_of_pi _ n z' (h4.symm.trans (LinearMap.congr_fun he _))
  have e1 : (iCocycles _ n z' : (Fin n → R) → Fn a k) = iCocycles (coef a k ι) n (t ^ e • z) := funext fun x => by
    rw [hz', map_smul]
    refine (mulScalarCommutant_pow a ι t e _).trans ?_
    exact congrArg (t ^ e • ·) (congrFun hz _)
  rwa [e1] at h5

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
section
open Polynomial NumberField
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open HochschildSerrePairMaps HochschildSerreNaturality CocyclesAsFunctions
structure Lcl {G 𝒢 : Type} [Group G] [Group 𝒢] (j : G →* 𝒢) (c : 𝒢 →* G) (Kw : Subgroup G) (K : Subgroup 𝒢) :
    Prop where
  cj : ∀ x, c (j x) = x
  cm : ∀ g x, c g = 1 → g * j x = j x * g
  jK : ∀ x ∈ Kw, j x ∈ K
  cK : ∀ g ∈ K, c g ∈ Kw
variable {k T R 𝒢 G : Type} [Field k] [CommRing T] [Algebra k T] [Group R] [Group G]
  [Group 𝒢] {K : Subgroup 𝒢} (a : (Level.triv k K).Act T) (ι : R →* 𝒢) {j : G →* 𝒢} {c : 𝒢 →* G} {Kw : Subgroup G}

variable (j c) in
def rpl (g : 𝒢) (z : G ⧸ Kw) : 𝒢 := g * j ((c g)⁻¹ * z.out)

theorem Lcl.inv_mul_rpl_mk_mem (D : Lcl j c Kw K) (g : 𝒢) (x : G) :
    (g * j ((c g)⁻¹ * x))⁻¹ * rpl j c g (x : G ⧸ Kw) ∈ K := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Kw x
  have := D.jK _ h.2
  rw [rpl, hh]
  simpa [mul_assoc] using this

theorem Lcl.c_replace (D : Lcl j c Kw K) (g : 𝒢) (z : G ⧸ Kw) : (c (rpl j c g z) : G ⧸ Kw) = z := by
  simp [rpl, D.cj]

theorem Lcl.replace_replace (D : Lcl j c Kw K) (g : 𝒢) (z z' : G ⧸ Kw) : rpl j c (rpl j c g z) z' = rpl j c g z' := by
  simp [rpl, D.cj, mul_assoc]

theorem Lcl.rpl_equivariant (D : Lcl j c Kw K) (γ g g' : 𝒢) (h : (γ * g)⁻¹ * g' ∈ K) (z : G ⧸ Kw) :
    (γ * rpl j c g z)⁻¹ * rpl j c g' (c γ • z) ∈ K := by
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ ∈ K, g' = γ * g * κ := ⟨_, h, by simp [mul_assoc]⟩
  have h1 := D.inv_mul_rpl_mk_mem (γ * g * κ) (c γ * z.out)
  have e : ((c γ * z.out : G) : G ⧸ Kw) = c γ • z := by
    conv_rhs => rw [← QuotientGroup.out_eq' z]
    rfl
  rw [e] at h1
  have h2 : κ * (j (c κ))⁻¹ ∈ K := K.mul_mem hκ (K.inv_mem (D.jK _ (D.cK _ hκ)))
  have h3 := D.cm (κ * (j (c κ))⁻¹) ((c g)⁻¹ * z.out) (by simp [D.cj])
  have h4 : γ * g * κ * j ((c (γ * g * κ))⁻¹ * (c γ * z.out)) = γ * rpl j c g z * (κ * (j (c κ))⁻¹) := by
    rw [rpl, mul_assoc γ (g * _), mul_assoc g, ← h3]
    simp [mul_assoc]
  rw [h4] at h1
  have := K.mul_mem h2 h1
  rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_left] at this
  exact this

theorem Lcl.c_eqv (D : Lcl j c Kw K) (γ g g' : 𝒢) (h : (γ * g)⁻¹ * g' ∈ K) :
    (c g' : G ⧸ Kw) = c γ • (c g : G ⧸ Kw) := by
  refine (QuotientGroup.eq.2 ?_).symm
  have := D.cK _ h
  simpa using this

def kerOp (D : Lcl j c Kw K) (β : G ⧸ Kw → (G ⧸ Kw) →₀ ℤ) (hβ : ∀ (γ : R) x y, β (c (ι γ) • x) (c (ι γ) • y) = β x y) :
    Cmt (coefficientRepOverBase a ι k) :=
  ofComm
    { toFun := fun f => ⟨fun g => (β (c g)).sum fun z n => n • Fn.val (a := a) (N := k) f (rpl j c g z),
        fun κ g => by
          have h : (1 * g)⁻¹ * (g * κ) ∈ K := by simp
          have e := D.c_eqv 1 g _ h
          rw [map_one, one_smul] at e
          show (β (c (g * κ))).sum _ = ((1 : kˣ) : k) • _
          rw [e, Units.val_one, one_smul]
          refine Finsupp.sum_congr fun z _ => congrArg _ (val_eq_of_inv_mul_mem a f ?_)
          simpa using D.rpl_equivariant 1 g _ h z⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => by
        show ((β (c g)).sum fun z n => n • (Fn.val (a := a) (N := k) f (rpl j c g z) +
          Fn.val (a := a) (N := k) f' (rpl j c g z))) =
          ((β (c g)).sum fun z n => n • Fn.val (a := a) (N := k) f (rpl j c g z)) +
          (β (c g)).sum fun z n => n • Fn.val (a := a) (N := k) f' (rpl j c g z)
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun z _ => smul_add _ _ _)
      map_smul' := fun s f => Subtype.ext (funext fun g => by
        show ((β (c g)).sum fun z n => n • (s • Fn.val (a := a) (N := k) f (rpl j c g z))) =
          s • (β (c g)).sum fun z n => n • Fn.val (a := a) (N := k) f (rpl j c g z)
        rw [Finsupp.smul_sum]
        exact Finsupp.sum_congr fun z _ => smul_comm _ _ _) }
    fun γ f => Subtype.ext (funext fun g => by
      show ((β (c g)).sum fun z n => n • Fn.val (a := a) (N := k) f ((ι γ)⁻¹ * rpl j c g z)) =
        (β (c ((ι γ)⁻¹ * g))).sum fun z n => n • Fn.val (a := a) (N := k) f (rpl j c ((ι γ)⁻¹ * g) z)
      have h : ((ι γ⁻¹) * g)⁻¹ * ((ι γ)⁻¹ * g) ∈ K := by simp
      have e : β (c ((ι γ)⁻¹ * g)) = Finsupp.equivMapDomain (MulAction.toPerm (c (ι γ⁻¹))) (β (c g)) := by
        ext z
        rw [Finsupp.equivMapDomain_apply, D.c_eqv _ g _ h, ← hβ γ⁻¹ (c g)]
        simp
      rw [e, Finsupp.sum_equivMapDomain]
      refine Finsupp.sum_congr fun z _ => congrArg _ (val_eq_of_inv_mul_mem a f ?_).symm
      have := D.rpl_equivariant _ g _ h z
      rwa [map_inv ι] at this ⊢)

theorem kerOp_val (D : Lcl j c Kw K) (β : G ⧸ Kw → (G ⧸ Kw) →₀ ℤ) (hβ) (f : Fn a k) (g : 𝒢) :
    Fn.val (a := a) (N := k) ((kerOp a ι D β hβ).1 f) g = (β (c g)).sum fun z n => n • f.val (rpl j c g z) := rfl

theorem transl_dbl (D : Lcl j c Kw K) (δ : G) (hf : (MulAction.orbit Kw (δ : G ⧸ Kw)).Finite) (f : Fn a k) (g : 𝒢) :
    transl k (dbl k j Kw δ) f.val g = ∑ᶠ z ∈ MulAction.orbit Kw (δ : G ⧸ Kw),
      f.val (rpl (Kw := Kw) j c g (QuotientGroup.mk (Quotient.out (c g : G ⧸ Kw) * Quotient.out z))) := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul Kw (c g)
  have e1 : transl k (dbl k j Kw δ) f.val g = ∑ᶠ z ∈ MulAction.orbit Kw (δ : G ⧸ Kw), f.val (rpl j c g (c g • z)) := by
    rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum,
      LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [transl_single, one_smul]
    refine (val_eq_of_inv_mul_mem a f ?_).symm
    have := D.inv_mul_rpl_mk_mem g (c g * z.out)
    rw [inv_mul_cancel_left] at this
    have e : ((c g * z.out : G) : G ⧸ Kw) = c g • z := by
      conv_rhs => rw [← QuotientGroup.out_eq' z]
      rfl
    rwa [e] at this
  rw [e1]
  refine (finsum_mem_eq_of_bijOn (fun z => κ • z) ⟨fun z hz => ?_, (MulAction.injective κ).injOn, fun z hz => ?_⟩
    fun z _ => ?_).symm
  · exact MulAction.mem_orbit_of_mem_orbit κ hz
  · exact ⟨κ⁻¹ • z, MulAction.mem_orbit_of_mem_orbit κ⁻¹ hz, smul_inv_smul κ z⟩
  · congr 2
    rw [hκ]
    conv_rhs => rw [← QuotientGroup.out_eq' z]
    show _ = QuotientGroup.mk (c g * (κ * _))
    rw [mul_assoc]

theorem transfer {F : Type} [Field F] {j : GL (Fin 4) F →* 𝒢} {c : 𝒢 →* GL (Fin 4) F} {Kw : Subgroup (GL (Fin 4) F)}
    (D : Lcl j c Kw K) (ϖ : Fˣ) (q : ℕ) (hq : (q : k) = 1) (t : T)
    (hf : ∀ δ : GL (Fin 4) F, (MulAction.orbit Kw (δ : GL (Fin 4) F ⧸ Kw)).Finite)
    (ht : a.op t - ∑ i ∈ Finset.range 5, MonoidAlgebra.single 1 ((-1 : k) ^ i * (q : k) ^ (i * (i - 1) / 2)) *
      dbl k j Kw (diagPrefix ϖ i) ∈ (Level.triv k K).ideal)
    (v : GL (Fin 4) F ⧸ Kw → GL (Fin 4) F ⧸ Kw) (β : GL (Fin 4) F ⧸ Kw → (GL (Fin 4) F ⧸ Kw) →₀ ℤ)
    (hv : ∀ (γ : R) x, v (c (ι γ) • x) = c (ι γ) • v x) (hβ : ∀ (γ : R) x y, β (c (ι γ) • x) (c (ι γ) • y) = β x y)
    (hid : ∀ (f : GL (Fin 4) F ⧸ Kw → k) (x : GL (Fin 4) F ⧸ Kw),
      ((β (v x)).sum fun z c => c • f z) = (β x).sum (fun z c => c • f (v z)) ∧
      ∑ i ∈ Finset.range 5, ((-1 : ℤ) ^ i * (q : ℤ) ^ (i * (i - 1) / 2)) • heckeI Kw ϖ i (f ∘ v) x =
        (β x).sum (fun z c => c • f (v z)) - (q : ℤ) ^ 3 • (β x).sum (fun z c => c • f z)) :
    ∃ V B : Cmt (coefficientRepOverBase a ι k), mulScalarCommutant a ι t * V = B * V - B ∧ V * B = B * V ∧
      ∀ (f : Fn a k) g, Fn.val (a := a) (N := k) (V.1 f) g = f.val (rpl j c g (v (c g))) := by
  classical
  let V := kerOp a ι D (fun x => Finsupp.single (v x) 1) fun γ x y => by
    simp only [hv, Finsupp.single_apply, smul_left_cancel_iff]
  let B := kerOp a ι D β hβ
  have hV : ∀ (f : Fn a k) g, Fn.val (a := a) (N := k) (V.1 f) g = f.val (rpl j c g (v (c g))) := fun f g => by
    rw [kerOp_val, Finsupp.sum_single_index (by simp), one_smul]
  have hV' : ∀ (f : Fn a k) g z, Fn.val (a := a) (N := k) (V.1 f) (rpl j c g z) = f.val (rpl j c g (v z)) :=
    fun f g z => by rw [hV, D.c_replace, D.replace_replace]
  have hBV : ∀ (f : Fn a k) g, Fn.val (a := a) (N := k) (B.1 (V.1 f)) g =
      (β (c g)).sum fun z n => n • f.val (rpl j c g (v z)) := fun f g => by
    rw [kerOp_val]; simp only [hV']
  refine ⟨V, B, Subtype.ext (LinearMap.ext fun f => Fn.ext (a := a) (N := k) fun g => ?_),
    Subtype.ext (LinearMap.ext fun f => Fn.ext (a := a) (N := k) fun g => ?_), hV⟩
  · have h1 := (hid (fun z => Fn.val (a := a) (N := k) f (rpl j c g z)) (c g)).2
    show transl k (a.op t) (Fn.val (a := a) (N := k) (V.1 f)) g =
      Fn.val (a := a) (N := k) (B.1 (V.1 f)) g - Fn.val (a := a) (N := k) (B.1 f) g
    rw [hBV, kerOp_val, Level.Act.congr k ht (f := Fn.val (a := a) (N := k) (V.1 f)) (Subtype.property _), map_sum, LinearMap.sum_apply, Finset.sum_apply]
    rw [← Int.cast_smul_eq_zsmul k ((q : ℤ) ^ 3)] at h1
    push_cast at h1
    rw [hq, one_pow, one_smul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Module.End.mul_apply, transl_single, mul_one, transl_dbl a D _ (hf _), ← Int.cast_smul_eq_zsmul k]
    push_cast
    simp only [hV']
    rfl
  · have h1 := (hid (fun z => Fn.val (a := a) (N := k) f (rpl j c g z)) (c g)).1
    show Fn.val (a := a) (N := k) (V.1 (B.1 f)) g = Fn.val (a := a) (N := k) (B.1 (V.1 f)) g
    rw [hBV, hV, kerOp_val, D.c_replace, ← h1]
    simp only [D.replace_replace]

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
