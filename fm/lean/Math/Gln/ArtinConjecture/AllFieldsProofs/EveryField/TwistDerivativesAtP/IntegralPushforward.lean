import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

theorem coord {Λ κ V : Type} [CommRing Λ] [IsDomain Λ] [Field κ] [Algebra Λ κ] [FaithfulSMul Λ κ] [AddCommGroup V]
    [Module κ V] [Module Λ V] [IsScalarTower Λ κ V] (P : Submodule Λ V) (hP : P.FG) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → P →ₗ[Λ] Λ) (r : ι → V), ∀ p : P, (p : V) = ∑ j, l j p • r j := by
  obtain ⟨S, hS⟩ := hP
  obtain ⟨I, hI, hmax⟩ := exists_maximal_linearIndepOn Λ (fun x : {x // x ∈ S} => (x : V))
  set v : {x // x ∈ S} → V := fun x => (x : V)
  set Q := Submodule.span Λ (v '' I)
  have hd : ∀ x : {x // x ∈ S}, ∃ d : Λ, d ≠ 0 ∧ d • (x : V) ∈ Q := by
    intro x
    by_cases hx : x ∈ I
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span (Set.mem_image_of_mem v hx)⟩
    · exact hmax x hx
  choose d hd0 hdQ using hd
  let Δ : Λ := ∏ x : {x // x ∈ S}, d x
  have hΔ : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => hd0 x)
  have hΔQ : ∀ p ∈ P, Δ • p ∈ Q := by
    intro p hp
    rw [← hS] at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he⟩ : d ⟨x, hx⟩ ∣ Δ := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      rw [he, mul_comm, mul_smul]
      exact Q.smul_mem _ (hdQ _)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact Q.smul_mem _ hx
  have li : LinearIndependent Λ (fun x : I => v x) := hI
  have hQ : Q = Submodule.span Λ (Set.range fun x : I => v x) := by
    simp only [Q, Set.image_eq_range]
  let b := Module.Basis.span li
  let T : P →ₗ[Λ] Submodule.span Λ (Set.range fun x : I => v x) :=
    LinearMap.codRestrict _ (Δ • P.subtype) (fun p => hQ ▸ hΔQ p p.2)
  haveI : Fintype I := Fintype.ofFinite _
  refine ⟨I, inferInstance, fun j => (Finsupp.lapply j).comp (b.repr.toLinearMap.comp T),
    fun j => (algebraMap Λ κ Δ)⁻¹ • v j, fun p => ?_⟩
  have hι : algebraMap Λ κ Δ ≠ 0 := fun h => hΔ ((FaithfulSMul.algebraMap_injective Λ κ) (by rw [h, map_zero]))
  have e1 : ((T p : Submodule.span Λ _) : V) = ∑ j, (b.repr (T p) j) • v j := by
    conv_lhs => rw [← b.sum_repr (T p)]
    simp [b, Module.Basis.span_apply]
  have e2 : ((T p : Submodule.span Λ _) : V) = Δ • (p : V) := rfl
  have comm : ∀ (c : Λ) (t : κ) (x : V), t • (c • x) = c • (t • x) := by
    intro c t x
    rw [← algebraMap_smul κ c x, ← algebraMap_smul κ c (t • x), smul_smul, smul_smul, mul_comm]
  calc (p : V) = (algebraMap Λ κ Δ)⁻¹ • (Δ • (p : V)) := by
        rw [← algebraMap_smul κ Δ (p : V), inv_smul_smul₀ hι]
    _ = _ := by
        rw [← e2, e1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
        exact comm _ _ _

section Inj
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem tmul_smul_eq (c : E.Λ) (r : R) (a : MC.𝕆 E.Λ) :
    ((c • r) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a) : R ⊗[E.κ] E.W) =
      r ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) (c • a)) := by
  rw [← algebraMap_smul E.κ c r, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul (R' := E.Λ)]
  congr 2
  rw [Algebra.smul_def c a, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

theorem hasCoeff_zero {v : R ⊗[E.κ] E.W} (h : HasCoeff v 0) : v = 0 := by
  classical
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  have hv : v = l.sum fun a r => r • ((1 : R) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a) : R ⊗[E.κ] E.W) := by
    have h1 := congrArg Prod.fst hl
    simpa [Finsupp.sum, Prod.fst_sum] using h1.symm
  have hc : ∀ k, ∑ a ∈ l.support, MC.𝕆.coeff k a • l a = 0 := by
    intro k
    have := congrFun (congrArg Prod.snd hl) k
    simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, mul_comm]
  let P : Submodule E.Λ R := Submodule.span E.Λ (l.support.image l : Set R)
  have hP : ∀ a, l a ∈ P := by
    intro a
    by_cases ha : a ∈ l.support
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem l ha))
    · rw [Finsupp.notMem_support_iff.1 ha]; exact P.zero_mem
  obtain ⟨ι, _, lam, r, hr⟩ := coord (κ := E.κ) P ⟨l.support.image l, rfl⟩
  have hz : ∀ j, ∑ a ∈ l.support, lam j ⟨l a, hP a⟩ • a = 0 := by
    intro j
    refine MC.𝕆.ext fun k => ?_
    let Lk := IsLinearMap.mk' _ (MC.𝕆.isLinear_coeff (R := E.Λ) k)
    show Lk _ = Lk _
    rw [map_sum, map_zero]
    have e0 : (∑ a ∈ l.support, MC.𝕆.coeff k a • (⟨l a, hP a⟩ : P)) = 0 := Subtype.ext (by simpa using hc k)
    have := congrArg (lam j) e0
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  rw [hv]
  calc (l.sum fun a r' => r' • ((1 : R) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a) : R ⊗[E.κ] E.W))
      = ∑ j, r j ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ))
          (∑ a ∈ l.support, lam j ⟨l a, hP a⟩ • a)) := by
        simp only [Finsupp.sum, map_sum, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        conv_lhs => rw [show l a = ((⟨l a, hP a⟩ : P) : R) from rfl, hr ⟨l a, hP a⟩, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tmul_smul_eq]
    _ = 0 := by simp [hz]

theorem hasCoeff_unique {v v' : R ⊗[E.κ] E.W} {c : ℤ → R} (h : HasCoeff v c) (h' : HasCoeff v' c) : v = v' := by
  have : HasCoeff (v - v') 0 := by
    have := Submodule.sub_mem _ h h'
    rw [Prod.mk_sub_mk, sub_self] at this
    exact this
  exact sub_eq_zero.1 (hasCoeff_zero this)
end Inj

section Krull
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem mem_iInf_smul {N : Submodule E.Λ R} (hN : N.FG) {x : R} (h : ∀ e : ℕ, x ∈ maximalIdeal E.Λ ^ e • N) : x = 0 := by
  have hxN : x ∈ N := by simpa using h 0
  haveI : Module.Finite E.Λ N := Module.Finite.iff_fg.2 hN
  have key := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := N) (maximalIdeal E.Λ) (maximalIdeal.isMaximal E.Λ).ne_top
  have : (⟨x, hxN⟩ : N) ∈ (⨅ i, maximalIdeal E.Λ ^ i • ⊤ : Submodule E.Λ N) := by
    refine Submodule.mem_iInf _ |>.2 fun e => ?_
    have hx := h e
    have hmap : maximalIdeal E.Λ ^ e • N = (maximalIdeal E.Λ ^ e • (⊤ : Submodule E.Λ N)).map N.subtype := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rw [hmap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = ⟨x, hxN⟩ := Subtype.ext hyx
    exact this ▸ hy
  rw [key] at this
  simpa using congrArg Subtype.val ((Submodule.mem_bot _).1 this)

theorem integ_eq_of {G : Type} [CommGroup G] [TopologicalSpace G] {θ : Meas R G} {F : G → R} {v : R ⊗[E.κ] E.W} {c : ℤ → R}
    (hv : HasCoeff v c) {M : Submodule E.Λ R} (hM : M.FG)
    (h : ∀ (e : ℕ) (k : ℤ), ∀ᶠ U : OpenSubgroup G in atBot,
      ∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k ∈ maximalIdeal E.Λ ^ e • M) : integ θ F = v := by
  have P : ∃ v, ∃ c, HasCoeff v c ∧ ∃ M : Submodule E.Λ R, M.FG ∧ ∀ (e : ℕ) (k : ℤ), ∀ᶠ U : OpenSubgroup G in atBot,
      ∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k ∈ maximalIdeal E.Λ ^ e • M := ⟨v, c, hv, M, hM, h⟩
  obtain ⟨c', hc', M', hM', h'⟩ := Classical.epsilon_spec P
  have hcc : c' = c := by
    funext k
    refine sub_eq_zero.1 (mem_iInf_smul (hM'.sup hM) fun e => ?_)
    obtain ⟨U, hU, hU'⟩ := ((h e k).and (h' e k)).exists
    have : c' k - c k = (∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k) -
        (∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c' k) := by ring
    rw [this, Submodule.smul_sup]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hU) (Submodule.mem_sup_left hU')
  rw [hcc] at hc'
  exact hasCoeff_unique hc' hv
end Krull

section Meas
variable {O : Type} [CommRing O] {E : Scal O} {G : Type} [CommGroup G] [TopologicalSpace G]

theorem algHom_algebraMap {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (x : E.Λ) : f (algebraMap E.Λ R x) = algebraMap E.Λ R' x :=
  f.commutes (algebraMap E.Λ E.κ x)

theorem isMeas_map {R R' : ArtinLocalAlgebra E.κ} {θ : Meas R G} (h : IsMeas θ) (f : R →ₐ[E.κ] R') : IsMeas (f ∘ θ) := by
  unfold IsMeas at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact Submodule.subset_span ⟨a, funext fun t => (algHom_algebraMap f _).symm⟩
  | zero =>
    convert Submodule.zero_mem _
    funext t; simp
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy
    funext t; simp
  | smul r x _ hx =>
    convert Submodule.smul_mem _ (f r) hx
    funext t; simp
end Meas

section Transport
variable {B Λ : Type} [CommRing B] [IsCNL B] [CommRing Λ] [IsCNL Λ]

theorem coeff_zero' (k : ℤ) : MC.𝕆.coeff k (0 : MC.𝕆 B) = 0 :=
  map_zero (IsLinearMap.mk' _ (MC.𝕆.isLinear_coeff (R := B) k))
theorem coeff_add' (k : ℤ) (x y : MC.𝕆 B) : MC.𝕆.coeff k (x + y) = MC.𝕆.coeff k x + MC.𝕆.coeff k y :=
  (MC.𝕆.isLinear_coeff (R := B) k).map_add x y
theorem coeff_smul' (k : ℤ) (c : B) (x : MC.𝕆 B) : MC.𝕆.coeff k (c • x) = c * MC.𝕆.coeff k x :=
  (MC.𝕆.isLinear_coeff (R := B) k).map_smul c x
theorem coeff_sum' {ι : Type} (s : Finset ι) (k : ℤ) (x : ι → MC.𝕆 B) :
    MC.𝕆.coeff k (∑ i ∈ s, x i) = ∑ i ∈ s, MC.𝕆.coeff k (x i) :=
  map_sum (IsLinearMap.mk' _ (MC.𝕆.isLinear_coeff (R := B) k)) x s
theorem coeff_sub' (k : ℤ) (x y : MC.𝕆 B) : MC.𝕆.coeff k (x - y) = MC.𝕆.coeff k x - MC.𝕆.coeff k y :=
  map_sub (IsLinearMap.mk' _ (MC.𝕆.isLinear_coeff (R := B) k)) x y

def IsAdicContinuousAdd (φ : B →+ Λ) : Prop := ∀ e : ℕ, ∃ N : ℕ, ∀ b ∈ maximalIdeal B ^ N, φ b ∈ maximalIdeal Λ ^ e

theorem exists_oMap {φ : B →+ Λ} (hφ : IsAdicContinuousAdd φ) (x : MC.𝕆 B) : ∃ y : MC.𝕆 Λ, ∀ k, MC.𝕆.coeff k y = φ (MC.𝕆.coeff k x) :=
  MC.𝕆.exists_iff.2 fun e => by
    obtain ⟨N, hN⟩ := hφ e
    exact (MC.𝕆.exists_iff.1 ⟨x, fun k => rfl⟩ N).mono fun k hk => hN _ hk

def oMap (φ : B →+ Λ) (hφ : IsAdicContinuousAdd φ) : MC.𝕆 B →+ MC.𝕆 Λ where
  toFun x := (exists_oMap hφ x).choose
  map_zero' := MC.𝕆.ext fun k => by rw [(exists_oMap hφ 0).choose_spec, coeff_zero', map_zero, coeff_zero']
  map_add' x y := MC.𝕆.ext fun k => by
    rw [(exists_oMap hφ _).choose_spec, coeff_add', map_add, coeff_add', (exists_oMap hφ x).choose_spec,
      (exists_oMap hφ y).choose_spec]

theorem coeff_oMap {φ : B →+ Λ} (hφ : IsAdicContinuousAdd φ) (k : ℤ) (x : MC.𝕆 B) : MC.𝕆.coeff k (oMap φ hφ x) = φ (MC.𝕆.coeff k x) :=
  (exists_oMap hφ x).choose_spec k

variable {G : Type} [CommGroup G] [TopologicalSpace G]

def lvlMap (ψ : MC.𝕆 B →+ MC.𝕆 Λ) (U : OpenSubgroup G) (x : Iwasawa.Level (MC.𝕆 B) U) : Iwasawa.Level (MC.𝕆 Λ) U :=
  MonoidAlgebra.ofCoeff (Finsupp.mapRange ψ ψ.map_zero x.coeff)

theorem lvlMap_transition (ψ : MC.𝕆 B →+ MC.𝕆 Λ) {U V : OpenSubgroup G} (h : U ≤ V) (x : Iwasawa.Level (MC.𝕆 B) U) :
    Iwasawa.transition _ h (lvlMap ψ U x) = lvlMap ψ V (Iwasawa.transition _ h x) := by
  simp only [Iwasawa.transition, MonoidAlgebra.mapDomainAlgHom_apply]
  apply MonoidAlgebra.coeff_injective
  simp only [lvlMap, MonoidAlgebra.coeff_mapDomain, MonoidAlgebra.coeff_ofCoeff]
  exact Finsupp.mapDomain_mapRange _ _ _ _ (map_add ψ)

theorem proj_transition {A : Type} [CommRing A] (θ : Iwasawa A G) {U V : OpenSubgroup G} (h : U ≤ V) :
    Iwasawa.transition A h (Iwasawa.proj U θ) = Iwasawa.proj V θ := θ.2 U V h

def aMap (ψ : MC.𝕆 B →+ MC.𝕆 Λ) (θ : MC.𝔸 B G) : MC.𝔸 Λ G :=
  Iwasawa.mk (fun U => lvlMap ψ U (Iwasawa.proj U θ)) (fun U V h => by rw [lvlMap_transition, proj_transition])

theorem co_aMap {φ : B →+ Λ} (hφ : IsAdicContinuousAdd φ) (θ : MC.𝔸 B G) (U : OpenSubgroup G) (g : G) (k : ℤ) :
    MC.co (aMap (oMap φ hφ) θ) U g k = φ (MC.co θ U g k) := by
  simp only [MC.co, aMap, Iwasawa.proj_mk, lvlMap, MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
  exact coeff_oMap hφ k _
end Transport

section Good
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem mem_smul_top_of {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] {M : Submodule Λ V} {I : Ideal Λ} {x : M}
    (h : (x : V) ∈ I • M) : x ∈ I • (⊤ : Submodule Λ M) := by
  have hmap : I • M = (I • (⊤ : Submodule Λ M)).map M.subtype := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [hmap] at h
  obtain ⟨y, hy, hyx⟩ := h
  exact (Subtype.ext hyx : y = x) ▸ hy

theorem linear_mem_of {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] {M : Submodule Λ V} {I : Ideal Λ}
    (l : M →ₗ[Λ] Λ) {x : M} (h : (x : V) ∈ I • M) : l x ∈ I := by
  have hx := mem_smul_top_of h
  exact Submodule.smul_induction_on (p := fun x => l x ∈ I) hx
    (fun a ha m _ => by rw [map_smul, smul_eq_mul]; exact I.mul_mem_right _ ha)
    (fun x y hx hy => by rw [map_add]; exact I.add_mem hx hy)

def Good {B : Type} [CommRing B] [IsCNL B] (φ : B →+* R) : Prop :=
  ∃ M : Submodule E.Λ R, M.FG ∧ (∀ b, φ b ∈ M) ∧ ∀ e : ℕ, ∃ N : ℕ, ∀ b ∈ maximalIdeal B ^ N, φ b ∈ maximalIdeal E.Λ ^ e • M

variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem Good.exists_rep {B : Type} [CommRing B] [IsCNL B] {φ : B →+* R} (hφ : Good φ) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → R) (ψ : ι → (B →+ E.Λ)) (hψ : ∀ j, IsAdicContinuousAdd (ψ j)),
      ∀ θ : MC.𝔸 B G, φ ∘ meas θ = ∑ j, r j • (algebraMap E.Λ R ∘ meas (aMap (oMap (ψ j) (hψ j)) θ)) := by
  obtain ⟨M, hM, hmem, hc⟩ := hφ
  obtain ⟨ι, _, l, r, hr⟩ := coord (κ := E.κ) M hM
  let φM : B →+ M := { toFun b := ⟨φ b, hmem b⟩, map_zero' := Subtype.ext (map_zero φ), map_add' x y := Subtype.ext (map_add φ x y) }
  have hcts : ∀ j, IsAdicContinuousAdd ((l j).toAddMonoidHom.comp φM) := by
    intro j e
    obtain ⟨N, hN⟩ := hc e
    exact ⟨N, fun b hb => linear_mem_of (l j) (x := φM b) (hN b hb)⟩
  refine ⟨ι, inferInstance, r, fun j => (l j).toAddMonoidHom.comp φM, hcts, fun θ => funext fun t => ?_⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, meas, co_aMap]
  rw [show φ (MC.co θ t.1 t.2.1 t.2.2) = ((φM (MC.co θ t.1 t.2.1 t.2.2) : M) : R) from rfl, hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]
  rfl

theorem isMeas_sum {ι : Type} [Fintype ι] (r : ι → R) (a : ι → MC.𝔸 E.Λ G) :
    IsMeas (∑ j, r j • (algebraMap E.Λ R ∘ meas (a j))) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a j, rfl⟩)

theorem Good.isMeas {B : Type} [CommRing B] [IsCNL B] {φ : B →+* R} (hφ : Good φ) (θ : MC.𝔸 B G) : IsMeas (φ ∘ meas θ) := by
  obtain ⟨ι, _, r, ψ, hψ, h⟩ := hφ.exists_rep (G := G)
  rw [h θ]
  exact isMeas_sum _ _
end Good

section TayGood
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]

theorem r_algebraMap (x : E.Λ) : R.r (algebraMap E.Λ R x) = algebraMap E.Λ E.κ x := R.r.commutes _

theorem mem_max_of_r {x : R} (h : R.r x = 0) : x ∈ maximalIdeal R :=
  (IsLocalRing.mem_maximalIdeal x).2 fun hu => by
    have := hu.map R.r
    rw [h] at this
    exact not_isUnit_zero this

theorem maximalIdeal_nilpotent : ∃ t : ℕ, maximalIdeal R ^ t = ⊥ := by
  haveI : IsArtinianRing R := IsArtinianRing.of_finite E.κ R
  obtain ⟨t, ht⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  refine ⟨t, ?_⟩
  rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact ht

theorem IntegralPushforward.good (y : Tay E B R) [IsLocalHom y.pt] : Good (y.f : B →+* R) := by
  obtain ⟨M0, hM0, hfin⟩ := y.fin
  refine ⟨M0, hM0, hfin, fun e => ?_⟩
  let Asub : Subalgebra E.Λ R := Algebra.adjoin E.Λ (Set.range y.f)
  have hAM : Subalgebra.toSubmodule Asub ≤ M0 := by
    have hcl : (Submonoid.closure (Set.range y.f) : Set R) = Set.range y.f := by
      have : Set.range y.f = (MonoidHom.mrange ((y.f : B →+* R) : B →* R) : Set R) := by rw [MonoidHom.coe_mrange]; rfl
      rw [this, Submonoid.closure_eq]
    rw [Algebra.adjoin_eq_span, hcl, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact hfin b
  obtain ⟨t, ht⟩ := maximalIdeal_nilpotent (R := R)
  let f' : B →+* Asub := RingHom.codRestrict (y.f : B →+* R) Asub (fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let J1 : Ideal Asub := (maximalIdeal E.Λ).map (algebraMap E.Λ Asub)
  let J2 : Ideal Asub := (maximalIdeal R).comap (Asub.val : Asub →+* R)
  have h1 : (maximalIdeal B).map f' ≤ J1 ⊔ J2 := by
    refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    rw [Ideal.mem_comap]
    have e1 : f' b = algebraMap E.Λ Asub (y.pt b) + (f' b - algebraMap E.Λ Asub (y.pt b)) := by ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal b).1 hb (isUnit_of_map_unit y.pt b hu)))) (Ideal.mem_sup_right ?_)
    rw [Ideal.mem_comap]
    apply mem_max_of_r
    show R.r (y.f b - algebraMap E.Λ R (y.pt b)) = 0
    rw [map_sub, r_algebraMap, y.res, sub_self]
  have h2 : J2 ^ t = ⊥ := by
    refine le_bot_iff.1 ((Ideal.le_comap_pow _ t).trans ?_)
    rw [ht, ← RingHom.ker_eq_comap_bot]
    exact le_of_eq ((RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective)
  refine ⟨e + t, fun b hb => ?_⟩
  have hb' : f' b ∈ J1 ^ e := by
    have := Ideal.mem_map_of_mem f' hb
    rw [Ideal.map_pow] at this
    have h3 := (Ideal.pow_right_mono h1 (e + t)).trans (Ideal.sup_pow_add_le_pow_sup_pow (I := J1) (J := J2) (n := e) (m := t))
    rw [h2, sup_bot_eq] at h3
    exact h3 this
  rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem E.Λ, ← Ideal.smul_top_eq_map] at hb'
  have hb'' := Submodule.mem_map_of_mem (f := Asub.val.toLinearMap) hb'
  rw [Submodule.map_smul'', Submodule.map_top] at hb''
  have e2 : ((y.f : B →+* R) b : R) = Asub.val.toLinearMap (f' b) := rfl
  have e3 : LinearMap.range Asub.val.toLinearMap = Subalgebra.toSubmodule Asub := by ext x; simp
  rw [e2]
  rw [e3] at hb''
  exact Submodule.smul_mono le_rfl hAM hb''
end TayGood

section Compact
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem exists_openSubgroup_le {p : ℕ} [IsFiniteZpModule p G] {W : Set G} (hW : W ∈ nhds (1 : G)) :
    ∃ U : OpenSubgroup G, (U : Set G) ⊆ W := by
  obtain ⟨t, htW, ht, h1⟩ := mem_nhds_iff.1 hW
  obtain ⟨V, hV, h1V, hVt⟩ := compact_exists_isClopen_in_isOpen ht h1
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hV h1V
  exact ⟨H, hH.trans (hVt.trans htW)⟩

theorem uniform {p : ℕ} [IsFiniteZpModule p G] {X : Type} [AddCommGroup X] (Z : AddSubgroup X) (h : G → X)
    (hh : ∀ t, ∀ᶠ t' in nhds t, h t' - h t ∈ Z) : ∃ U : OpenSubgroup G, ∀ x, ∀ u ∈ U, h (x * u) - h x ∈ Z := by
  have hW : ∀ t : G, {g : G | h (t * g) - h t ∈ Z} ∈ nhds (1 : G) := by
    intro t
    have hc : ContinuousAt (fun g : G => t * g) 1 := (continuous_const_mul t).continuousAt
    have := hc.preimage_mem_nhds (by rw [mul_one]; exact hh t)
    exact this
  choose V hV using fun t => exists_openSubgroup_le (p := p) (hW t)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t : G => (fun x => t⁻¹ * x) ⁻¹' (V t : Set G))
    (fun t => (V t).isOpen.preimage (continuous_const_mul t⁻¹)) (fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩)
  refine ⟨T.inf V, fun x u hu => ?_⟩
  obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  have hut : u ∈ V t := Finset.inf_le (f := V) ht hu
  have hx' : t⁻¹ * x ∈ V t := hx
  have e1 : h (t * (t⁻¹ * x)) - h t ∈ Z := hV t hx'
  have e2 : h (t * (t⁻¹ * x * u)) - h t ∈ Z := hV t ((V t).mul_mem hx' hut)
  rw [mul_inv_cancel_left] at e1
  rw [← mul_assoc, mul_inv_cancel_left] at e2
  have := Z.sub_mem e2 e1
  rwa [sub_sub_sub_cancel_right] at this
end Compact

section RS
variable {Λ : Type} [CommRing Λ] [IsCNL Λ] {G : Type} [CommGroup G] [TopologicalSpace G]

def rs (h : G → Λ) (a : Iwasawa (MC.𝕆 Λ) G) (U : OpenSubgroup G) : MC.𝕆 Λ :=
  (Iwasawa.proj U a).coeff.sum fun q x => h q.out • x

theorem riemannSum_sub_mem_map_of_le (h : G → Λ) (a : Iwasawa (MC.𝕆 Λ) G) {U V : OpenSubgroup G} (hUV : U ≤ V) (I : Ideal Λ)
    (hh : ∀ x, ∀ v ∈ V, h (x * v) - h x ∈ I) : rs h a U - rs h a V ∈ I.map (algebraMap Λ (MC.𝕆 Λ)) := by
  have eV : rs h a V = (Iwasawa.proj U a).coeff.sum fun q x =>
      h (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) hUV q).out • x := by
    rw [rs, ← proj_transition a hUV]
    simp only [Iwasawa.transition, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain]
    rw [Finsupp.sum_mapDomain_index (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)]
  rw [eV, rs, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun q _ => ?_
  rw [← sub_smul, Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  set q' := QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) hUV q
  have hq' : (q'.out : G ⧸ V.toSubgroup) = (q.out : G ⧸ V.toSubgroup) := by
    rw [QuotientGroup.out_eq']
    show QuotientGroup.map _ _ (MonoidHom.id G) hUV q = _
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hv : q.out⁻¹ * q'.out ∈ V := QuotientGroup.eq.1 hq'.symm
  have := hh q.out _ hv
  rw [mul_inv_cancel_left] at this
  have := I.neg_mem this
  rwa [neg_sub] at this

theorem exists_riemannSum_limit {p : ℕ} [IsFiniteZpModule p G] (a : Iwasawa (MC.𝕆 Λ) G) (h : G → Λ)
    (hh : ∀ (n : ℕ) (t : G), ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal Λ ^ n) :
    ∃ w : MC.𝕆 Λ, ∀ e : ℕ, ∃ U₁ : OpenSubgroup G, ∀ U ≤ U₁,
      rs h a U - w ∈ (maximalIdeal Λ ^ e).map (algebraMap Λ (MC.𝕆 Λ)) := by
  choose U0 hU0 using fun n : ℕ => uniform (p := p) (maximalIdeal Λ ^ n).toAddSubgroup h (hh n)
  let U : ℕ → OpenSubgroup G := fun n => (Finset.range (n + 1)).inf U0
  have hU0' : ∀ n, U n ≤ U0 n := fun n => Finset.inf_le (Finset.mem_range.2 (Nat.lt_succ_self n))
  have hmono : ∀ {m n : ℕ}, m ≤ n → U n ≤ U m := fun hmn =>
    Finset.inf_mono (Finset.range_subset_range.2 (Nat.succ_le_succ hmn))
  have hI : ∀ m : ℕ, (maximalIdeal (MC.𝕆 Λ) ^ m • ⊤ : Submodule (MC.𝕆 Λ) (MC.𝕆 Λ)) =
      (maximalIdeal Λ ^ m).map (algebraMap Λ (MC.𝕆 Λ)) := by
    intro m
    rw [smul_eq_mul, Ideal.mul_top, MC.𝕆.maximalIdeal_eq, Ideal.map_pow]
  have hstab : ∀ {m n : ℕ}, m ≤ n → rs h a (U n) - rs h a (U m) ∈ (maximalIdeal Λ ^ m).map (algebraMap Λ (MC.𝕆 Λ)) :=
    fun hmn => riemannSum_sub_mem_map_of_le h a (hmono hmn) _ fun x v hv => hU0 _ x v (hU0' _ hv)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal (MC.𝕆 Λ)) inferInstance (f := fun n => rs h a (U n))
    (fun {m n} hmn => by
      rw [SModEq.sub_mem, hI]
      have := (Ideal.neg_mem_iff _).2 (hstab hmn)
      rwa [neg_sub] at this)
  refine ⟨L, fun e => ⟨U e, fun V hV => ?_⟩⟩
  have h1 := riemannSum_sub_mem_map_of_le h a hV (maximalIdeal Λ ^ e) fun x v hv => hU0 e x v (hU0' e hv)
  have h2 := hL e
  rw [SModEq.sub_mem, hI] at h2
  have := Ideal.add_mem _ h1 h2
  rwa [sub_add_sub_cancel] at this
end RS

section Wit
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {G : Type} [CommGroup G] [TopologicalSpace G]

def IsConvergentIntegral (θ : Meas R G) (F : G → R) (v : R ⊗[E.κ] E.W) : Prop :=
  ∃ c, HasCoeff v c ∧ ∃ M : Submodule E.Λ R, M.FG ∧ ∀ (e : ℕ) (k : ℤ), ∀ᶠ U : OpenSubgroup G in atBot,
    ∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k ∈ maximalIdeal E.Λ ^ e • M

theorem IsConvergentIntegral.integ_eq {θ : Meas R G} {F : G → R} {v : R ⊗[E.κ] E.W} (h : IsConvergentIntegral θ F v) : integ θ F = v := by
  obtain ⟨c, hc, M, hM, h⟩ := h
  exact integ_eq_of hc hM h

theorem smul_sup_left' {M M' : Submodule E.Λ R} {I : Ideal E.Λ} {x : R} (h : x ∈ I • M) : x ∈ I • (M ⊔ M') :=
  Submodule.smul_mono le_rfl le_sup_left h
theorem smul_sup_right' {M M' : Submodule E.Λ R} {I : Ideal E.Λ} {x : R} (h : x ∈ I • M') : x ∈ I • (M ⊔ M') :=
  Submodule.smul_mono le_rfl le_sup_right h

theorem mul_mem_smul_map {M : Submodule E.Λ R} {I : Ideal E.Λ} {x : R} (ρ : R) (h : x ∈ I • M) :
    ρ * x ∈ I • M.map (LinearMap.mulLeft E.Λ ρ) := by
  rw [← Submodule.map_smul'']
  exact ⟨x, h, rfl⟩

variable {θ θ' : Meas R G} {F F' : G → R} {v v' : R ⊗[E.κ] E.W}

theorem hasCoeff_add {c c' : ℤ → R} (h : HasCoeff v c) (h' : HasCoeff v' c') : HasCoeff (v + v') (c + c') :=
  Submodule.add_mem _ h h'
theorem hasCoeff_smul {c : ℤ → R} (ρ : R) (h : HasCoeff v c) : HasCoeff (ρ • v) (ρ • c) :=
  Submodule.smul_mem _ ρ h
theorem hasCoeff_zero' : HasCoeff (0 : R ⊗[E.κ] E.W) 0 := Submodule.zero_mem _

theorem IsConvergentIntegral.add_θ {p : ℕ} [IsFiniteZpModule p G] (h : IsConvergentIntegral θ F v) (h' : IsConvergentIntegral θ' F v') : IsConvergentIntegral (θ + θ') F (v + v') := by
  obtain ⟨c, hc, M, hM, h⟩ := h
  obtain ⟨c', hc', M', hM', h'⟩ := h'
  refine ⟨c + c', hasCoeff_add hc hc', M ⊔ M', hM.sup hM', fun e k => ((h e k).and (h' e k)).mono ?_⟩
  rintro U ⟨hU, hU'⟩
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype] at hU hU' ⊢
  have : ∑ g : G ⧸ U.toSubgroup, F g.out * (θ + θ') (U, g.out, k) - (c + c') k =
      (∑ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k) + (∑ g : G ⧸ U.toSubgroup, F g.out * θ' (U, g.out, k) - c' k) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  rw [this]
  exact Submodule.add_mem _ (smul_sup_left' hU) (smul_sup_right' hU')

theorem IsConvergentIntegral.smul_θ {p : ℕ} [IsFiniteZpModule p G] (ρ : R) (h : IsConvergentIntegral θ F v) : IsConvergentIntegral (ρ • θ) F (ρ • v) := by
  obtain ⟨c, hc, M, hM, h⟩ := h
  refine ⟨ρ • c, hasCoeff_smul ρ hc, M.map (LinearMap.mulLeft E.Λ ρ), hM.map _,
    fun e k => (h e k).mono fun U hU => ?_⟩
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype] at hU ⊢
  have : ∑ g : G ⧸ U.toSubgroup, F g.out * (ρ • θ) (U, g.out, k) - (ρ • c) k =
      ρ * (∑ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [this]
  exact mul_mem_smul_map ρ hU

theorem IsConvergentIntegral.zero_θ (F : G → R) : IsConvergentIntegral (0 : Meas R G) F 0 := by
  refine ⟨0, hasCoeff_zero', ⊥, Submodule.fg_bot,
    fun e k => Filter.Eventually.of_forall fun U => ?_⟩
  simp

theorem IsConvergentIntegral.add_F {p : ℕ} [IsFiniteZpModule p G] (h : IsConvergentIntegral θ F v) (h' : IsConvergentIntegral θ F' v') : IsConvergentIntegral θ (F + F') (v + v') := by
  obtain ⟨c, hc, M, hM, h⟩ := h
  obtain ⟨c', hc', M', hM', h'⟩ := h'
  refine ⟨c + c', hasCoeff_add hc hc', M ⊔ M', hM.sup hM', fun e k => ((h e k).and (h' e k)).mono ?_⟩
  rintro U ⟨hU, hU'⟩
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype] at hU hU' ⊢
  have : ∑ g : G ⧸ U.toSubgroup, (F + F') g.out * θ (U, g.out, k) - (c + c') k =
      (∑ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k) + (∑ g : G ⧸ U.toSubgroup, F' g.out * θ (U, g.out, k) - c' k) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  rw [this]
  exact Submodule.add_mem _ (smul_sup_left' hU) (smul_sup_right' hU')

theorem IsConvergentIntegral.smul_F {p : ℕ} [IsFiniteZpModule p G] (ρ : R) (h : IsConvergentIntegral θ F v) : IsConvergentIntegral θ (ρ • F) (ρ • v) := by
  obtain ⟨c, hc, M, hM, h⟩ := h
  refine ⟨ρ • c, hasCoeff_smul ρ hc, M.map (LinearMap.mulLeft E.Λ ρ), hM.map _,
    fun e k => (h e k).mono fun U hU => ?_⟩
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype] at hU ⊢
  have : ∑ g : G ⧸ U.toSubgroup, (ρ • F) g.out * θ (U, g.out, k) - (ρ • c) k =
      ρ * (∑ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [this]
  exact mul_mem_smul_map ρ hU

theorem IsConvergentIntegral.zero_F (θ : Meas R G) : IsConvergentIntegral θ (0 : G → R) 0 := by
  refine ⟨0, hasCoeff_zero', ⊥, Submodule.fg_bot,
    fun e k => Filter.Eventually.of_forall fun U => ?_⟩
  simp

theorem IsConvergentIntegral.sum_F {p : ℕ} [IsFiniteZpModule p G] {ι : Type} (s : Finset ι) {Fs : ι → G → R} {vs : ι → R ⊗[E.κ] E.W} (h : ∀ i ∈ s, IsConvergentIntegral θ (Fs i) (vs i)) :
    IsConvergentIntegral θ (∑ i ∈ s, Fs i) (∑ i ∈ s, vs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsConvergentIntegral.zero_F θ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add_F (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Wit

section Exists
variable {O : Type} [CommRing O] {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {G : Type} [CommGroup G] [TopologicalSpace G]

theorem isConvergentIntegral_baseChange_smul {p : ℕ} [IsFiniteZpModule p G] (a : MC.𝔸 E.Λ G) (h : G → E.Λ)
    (hh : ∀ (n : ℕ) (t : G), ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal E.Λ ^ n) (s : R) :
    ∃ w : MC.𝕆 E.Λ, IsConvergentIntegral (algebraMap E.Λ R ∘ meas a) (fun x => h x • s)
      (s • ((1 : R) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) w))) := by
  obtain ⟨w, hw⟩ := exists_riemannSum_limit (p := p) a h hh
  refine ⟨w, s • fun k => algebraMap E.Λ R (MC.𝕆.coeff k w), hasCoeff_smul s (Submodule.subset_span ⟨w, rfl⟩),
    Submodule.span E.Λ {s}, Submodule.fg_span_singleton s, fun e k => ?_⟩
  obtain ⟨U₁, hU₁⟩ := hw e
  rw [Filter.eventually_atBot]
  refine ⟨U₁, fun U hU => ?_⟩
  have hk := MC.𝕆.mem_map_iff.1 (hU₁ U hU) k
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have e1 : MC.𝕆.coeff k (rs h a U) = ∑ q : G ⧸ U.toSubgroup, h q.out * MC.𝕆.coeff k ((Iwasawa.proj U a).coeff q) := by
    rw [rs, Finsupp.sum, coeff_sum']
    simp only [coeff_smul']
    exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by
      rw [Finsupp.notMem_support_iff.1 hq, coeff_zero', mul_zero]
  have e2 : ∑ᶠ g : G ⧸ U.toSubgroup, (fun x => h x • s) g.out * (algebraMap E.Λ R ∘ meas a) (U, g.out, k) =
      s * algebraMap E.Λ R (MC.𝕆.coeff k (rs h a U)) := by
    rw [finsum_eq_sum_of_fintype, e1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.comp_apply, meas, MC.co, QuotientGroup.out_eq', Algebra.smul_def, map_mul]
    ring
  rw [e2]
  have e3 : s * algebraMap E.Λ R (MC.𝕆.coeff k (rs h a U)) - (s • fun k => algebraMap E.Λ R (MC.𝕆.coeff k w)) k =
      MC.𝕆.coeff k (rs h a U - w) • s := by
    rw [coeff_sub', Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_sub]
    ring
  rw [e3]
  exact Submodule.smul_mem_smul hk (Submodule.mem_span_singleton_self s)

theorem rTensor_smul (f : R →ₐ[E.κ] R') (r : R) (v : R ⊗[E.κ] E.W) :
    f.toLinearMap.rTensor E.W (r • v) = f r • f.toLinearMap.rTensor E.W v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.smul_tmul', map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem hasCoeff_map_aux (f : R →ₐ[E.κ] R') (x : (R ⊗[E.κ] E.W) × (ℤ → R))
    (h : x ∈ Submodule.span R (Set.range fun a : MC.𝕆 E.Λ =>
      (((1 : R) ⊗ₜ ((1 : E.κ) ⊗ₜ algebraMap _ _ a) : R ⊗[E.κ] E.W), fun k => algebraMap E.Λ R (MC.𝕆.coeff k a)))) :
    (f.toLinearMap.rTensor E.W x.1, f ∘ x.2) ∈ Submodule.span R' (Set.range fun a : MC.𝕆 E.Λ =>
      (((1 : R') ⊗ₜ ((1 : E.κ) ⊗ₜ algebraMap _ _ a) : R' ⊗[E.κ] E.W), fun k => algebraMap E.Λ R' (MC.𝕆.coeff k a))) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine Submodule.subset_span ⟨a, ?_⟩
    ext1
    · simp
    · funext k; exact (algHom_algebraMap f _).symm
  | zero =>
    convert Submodule.zero_mem _ using 1
    ext1
    · simp
    · funext k; simp
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    ext1
    · simp
    · funext k; simp
  | smul r x _ hx =>
    convert Submodule.smul_mem _ (f r) hx using 1
    ext1
    · exact rTensor_smul f r x.1
    · funext k; simp

theorem hasCoeff_map (f : R →ₐ[E.κ] R') {v : R ⊗[E.κ] E.W} {c : ℤ → R} (h : HasCoeff v c) :
    HasCoeff (f.toLinearMap.rTensor E.W v) (f ∘ c) :=
  hasCoeff_map_aux f (v, c) h

theorem IsConvergentIntegral.map {p : ℕ} [IsFiniteZpModule p G] {θ : Meas R G} {F : G → R} {v : R ⊗[E.κ] E.W} (h : IsConvergentIntegral θ F v) (f : R →ₐ[E.κ] R') :
    IsConvergentIntegral (f ∘ θ) (f ∘ F) (f.toLinearMap.rTensor E.W v) := by
  obtain ⟨c, hc, M, hM, h⟩ := h
  let fΛ : R →ₗ[E.Λ] R' := (f.restrictScalars E.Λ).toLinearMap
  refine ⟨f ∘ c, hasCoeff_map f hc, M.map fΛ, hM.map _, fun e k => (h e k).mono fun U hU => ?_⟩
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype] at hU ⊢
  have : ∑ g : G ⧸ U.toSubgroup, (f ∘ F) g.out * (f ∘ θ) (U, g.out, k) - (f ∘ c) k =
      fΛ (∑ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k) := by
    simp [fΛ, map_sum, map_mul, map_sub]
  rw [this, ← Submodule.map_smul'']
  exact ⟨_, hU, rfl⟩

theorem exists_isConvergentIntegral {p : ℕ} [IsFiniteZpModule p G] {θ : Meas R G} (hθ : IsMeas θ) {F : G → R} (hF : IsCont E.Λ F) :
    ∃ v, IsConvergentIntegral θ F v := by
  obtain ⟨N, hN, hmem, hloc⟩ := hF
  obtain ⟨ι, _, μ, s, hr⟩ := coord (κ := E.κ) N hN
  let h : ι → G → E.Λ := fun j x => μ j ⟨F x, hmem x⟩
  have hF : F = ∑ j, fun x => h j x • s j := by
    funext x
    rw [Finset.sum_apply]
    exact hr ⟨F x, hmem x⟩
  have hh : ∀ j (n : ℕ) (t : G), ∀ᶠ t' in nhds t, h j t' - h j t ∈ maximalIdeal E.Λ ^ n := by
    intro j n t
    refine (hloc n t).mono fun t' ht' => ?_
    have : h j t' - h j t = μ j (⟨F t' - F t, N.sub_mem (hmem t') (hmem t)⟩ : N) := by
      rw [← map_sub]; rfl
    rw [this]
    exact Ideal.pow_right_mono (Ring.jacobson_le_of_isMaximal (maximalIdeal E.Λ)) n (linear_mem_of (μ j) ht')
  unfold IsMeas at hθ
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose w hw using fun j => isConvergentIntegral_baseChange_smul (p := p) a (h j) (hh j) (s j)
    rw [hF]
    exact ⟨_, IsConvergentIntegral.sum_F Finset.univ fun j _ => hw j⟩
  | zero => exact ⟨0, IsConvergentIntegral.zero_θ F⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    exact ⟨v + v', hv.add_θ hv'⟩
  | smul r x _ hx =>
    obtain ⟨v, hv⟩ := hx
    exact ⟨r • v, hv.smul_θ r⟩

variable {θ θ' : Meas R G} {F F' : G → R}

theorem integ_map' {p : ℕ} [IsFiniteZpModule p G] (h : IsMeas θ) (c : IsCont E.Λ F) (f : R →ₐ[E.κ] R') :
    integ (f ∘ θ) (f ∘ F) = f.toLinearMap.rTensor _ (integ θ F) := by
  obtain ⟨v, hv⟩ := exists_isConvergentIntegral h c
  rw [hv.integ_eq, (hv.map f).integ_eq]

theorem integ_add' {p : ℕ} [IsFiniteZpModule p G] (h : IsMeas θ) (c : IsCont E.Λ F) (c' : IsCont E.Λ F') (a : R) :
    integ θ (a • F + F') = a • integ θ F + integ θ F' := by
  obtain ⟨v, hv⟩ := exists_isConvergentIntegral h c
  obtain ⟨v', hv'⟩ := exists_isConvergentIntegral h c'
  rw [hv.integ_eq, hv'.integ_eq, ((hv.smul_F a).add_F hv').integ_eq]

theorem add_integ' {p : ℕ} [IsFiniteZpModule p G] (h : IsMeas θ) (h' : IsMeas θ') (c : IsCont E.Λ F) (a : R) :
    integ (a • θ + θ') F = a • integ θ F + integ θ' F := by
  obtain ⟨v, hv⟩ := exists_isConvergentIntegral h c
  obtain ⟨v', hv'⟩ := exists_isConvergentIntegral h' c
  rw [hv.integ_eq, hv'.integ_eq, ((hv.smul_θ a).add_θ hv').integ_eq]
end Exists

section Push
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B]

def L' (φ : B →+* R) {Q : Type} (Fq : Q → R) (k : ℤ) (x : MonoidAlgebra (MC.𝕆 B) Q) : R :=
  x.coeff.sum fun q r => Fq q * φ (MC.𝕆.coeff k r)

theorem L'_add (φ : B →+* R) {Q : Type} (Fq : Q → R) (k : ℤ) (x y : MonoidAlgebra (MC.𝕆 B) Q) :
    L' φ Fq k (x + y) = L' φ Fq k x + L' φ Fq k y := by
  unfold L'
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun q => by rw [coeff_zero', map_zero, mul_zero])
    (fun q r s => by rw [coeff_add', map_add, mul_add])

theorem L'_mapDomain (φ : B →+* R) {Q Q' : Type} (Fq : Q' → R) (k : ℤ) (f : Q → Q') (x : MonoidAlgebra (MC.𝕆 B) Q) :
    L' φ Fq k (MonoidAlgebra.mapDomain f x) = L' φ (Fq ∘ f) k x := by
  unfold L'
  rw [MonoidAlgebra.coeff_mapDomain, Finsupp.sum_mapDomain_index (fun q => by rw [coeff_zero', map_zero, mul_zero])
    (fun q r s => by rw [coeff_add', map_add, mul_add])]
  rfl

theorem single_one_mul_eq {Q : Type} [CommGroup Q] (a : Q) (x : MonoidAlgebra (MC.𝕆 B) Q) :
    MonoidAlgebra.single a 1 * x = MonoidAlgebra.mapDomain (fun q => a * q) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [mul_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single m r => rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.mapDomain_single]

theorem L'_sub_mem (φ : B →+* R) {Q : Type} (Fq Fq' : Q → R) (k : ℤ) (x : MonoidAlgebra (MC.𝕆 B) Q)
    {I : Ideal E.Λ} {N My : Submodule E.Λ R} (hφ : ∀ b, φ b ∈ My) (h : ∀ q, Fq q - Fq' q ∈ I • N) :
    L' φ Fq k x - L' φ Fq' k x ∈ I • (N * My) := by
  unfold L'
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [← sub_mul]
  have hx := h q
  generalize Fq q - Fq' q = z at hx
  have hm := hφ (MC.𝕆.coeff k (x.coeff q))
  generalize φ (MC.𝕆.coeff k (x.coeff q)) = m at hm
  exact Submodule.smul_induction_on (p := fun z => z * m ∈ I • (N * My)) hx
    (fun a ha n hn => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul ha (Submodule.mul_mem_mul hn hm))
    (fun z z' hz hz' => by rw [add_mul]; exact Submodule.add_mem _ hz hz')

theorem out_mk_eq {G : Type} [CommGroup G] (U : Subgroup G) (w : G) : ∃ u ∈ U, ((w : G ⧸ U).out) = w * u :=
  ⟨w⁻¹ * (w : G ⧸ U).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm, by rw [mul_inv_cancel_left]⟩

variable {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

theorem finsum_eq_L' {p : ℕ} [IsFiniteZpModule p G] (φ : B →+* R) (F : G → R) (θ : MC.𝔸 B G) (U : OpenSubgroup G) (k : ℤ) :
    ∑ᶠ g : G ⧸ U.toSubgroup, F g.out * (φ ∘ meas θ) (U, g.out, k) = L' φ (fun q : G ⧸ U.toSubgroup => F q.out) k (Iwasawa.proj U θ) := by
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype, L', Finsupp.sum]
  symm
  rw [Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by rw [Finsupp.notMem_support_iff.1 hq, coeff_zero', map_zero, mul_zero]]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Function.comp_apply, meas, MC.co, QuotientGroup.out_eq']

theorem L'_stab (φ : B →+* R) (Fh : H → R) (k : ℤ) (θ : MC.𝔸 B H) {V' V : OpenSubgroup H} (hV : V' ≤ V)
    {I : Ideal E.Λ} {N My : Submodule E.Λ R} (hφ : ∀ b, φ b ∈ My) (hh : ∀ x, ∀ v ∈ V, Fh (x * v) - Fh x ∈ I • N) :
    L' φ (fun q : H ⧸ V.toSubgroup => Fh q.out) k (Iwasawa.proj V θ) -
      L' φ (fun q : H ⧸ V'.toSubgroup => Fh q.out) k (Iwasawa.proj V' θ) ∈ I • (N * My) := by
  rw [← proj_transition θ hV]
  simp only [Iwasawa.transition, MonoidAlgebra.mapDomainAlgHom_apply]
  rw [L'_mapDomain]
  refine L'_sub_mem φ _ _ k _ hφ fun q => ?_
  simp only [Function.comp_apply]
  obtain ⟨v, hv, he⟩ := out_mk_eq V.toSubgroup q.out
  have e1 : (QuotientGroup.map V'.toSubgroup V.toSubgroup (MonoidHom.id H) hV q) = (q.out : H ⧸ V.toSubgroup) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [e1, he]
  exact hh _ _ hv

theorem L'_push (φ : B →+* R) (F : G → R) (k : ℤ) (π : H →ₜ* G) (θ : MC.𝔸 B H) (g : G) (U : OpenSubgroup G) :
    L' φ (fun q : G ⧸ U.toSubgroup => F q.out) k (Iwasawa.proj U (Iwasawa.of _ g * Iwasawa.push _ π θ)) =
      L' φ (fun z : H ⧸ (OpenSubgroup.comap π.toMonoidHom π.continuous U).toSubgroup =>
        F ((((g * π z.out : G)) : G ⧸ U.toSubgroup).out)) k
        (Iwasawa.proj (OpenSubgroup.comap π.toMonoidHom π.continuous U) θ) := by
  rw [map_mul]
  have e1 : Iwasawa.proj U (Iwasawa.of (MC.𝕆 B) g) = MonoidAlgebra.single (g : G ⧸ U.toSubgroup) 1 := rfl
  have e2 : Iwasawa.proj U (Iwasawa.push (MC.𝕆 B) π θ) = MonoidAlgebra.mapDomain
      (QuotientGroup.map (OpenSubgroup.comap π.toMonoidHom π.continuous U).toSubgroup U.toSubgroup π.toMonoidHom
        (fun _ h => h)) (Iwasawa.proj (OpenSubgroup.comap π.toMonoidHom π.continuous U) θ) := rfl
  rw [e1, e2, single_one_mul_eq, L'_mapDomain, L'_mapDomain]
  congr 1
  funext z
  simp only [Function.comp_apply]
  congr 3
  conv_lhs => rw [← QuotientGroup.out_eq' z]
  rfl
end Push

section Push2
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

theorem jac_smul_le (n : ℕ) (N : Submodule E.Λ R) : Ring.jacobson E.Λ ^ n • N ≤ maximalIdeal E.Λ ^ n • N :=
  Submodule.smul_mono (Ideal.pow_right_mono (Ring.jacobson_le_of_isMaximal (maximalIdeal E.Λ)) n) le_rfl

theorem IntegralPushforward.integ_push' {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p H] (y : Tay E B R) [IsLocalHom y.pt] {F : G → R}
    (c : IsCont E.Λ F) (π : H →ₜ* G) (θ : MC.𝔸 B H) (g : G) :
    integ (y.f ∘ meas (Iwasawa.of _ g * Iwasawa.push _ π θ)) F = integ (y.f ∘ meas θ) fun h => F (g * π h) := by
  obtain ⟨N, hN, hmem, hloc⟩ := c
  have cF' : IsCont E.Λ (fun h => F (g * π h)) := by
    refine ⟨N, hN, fun t => hmem _, fun n t => ?_⟩
    have hc : ContinuousAt (fun h => g * π h) t := ((continuous_const_mul g).comp π.continuous).continuousAt
    exact hc.eventually (hloc n (g * π t))
  obtain ⟨v, hv⟩ := exists_isConvergentIntegral ((IntegralPushforward.good y).isMeas θ) cF'
  rw [show integ (y.f ∘ meas θ) (fun h => F (g * π h)) = v from hv.integ_eq]
  show integ ((y.f : B →+* R) ∘ meas (Iwasawa.of _ g * Iwasawa.push _ π θ)) F = v
  apply IsConvergentIntegral.integ_eq
  obtain ⟨cc, hcc, M, hM, hlim⟩ := hv
  obtain ⟨My, hMy, hfin⟩ := y.fin
  have hφ : ∀ b, (y.f : B →+* R) b ∈ My := hfin
  choose U0 hU0 using fun n : ℕ => uniform (p := p) (maximalIdeal E.Λ ^ n • N).toAddSubgroup F
    (fun t => (hloc n t).mono fun t' ht' => jac_smul_le n N ht')
  refine ⟨cc, hcc, M ⊔ N * My, hM.sup (hN.mul hMy), fun e k => ?_⟩
  rw [Filter.eventually_atBot]
  refine ⟨U0 e, fun U hU => ?_⟩
  let V := OpenSubgroup.comap π.toMonoidHom π.continuous U
  obtain ⟨V₁, hV₁⟩ := Filter.eventually_atBot.1 (hlim e k)
  have h3 := hV₁ (V ⊓ V₁) inf_le_right
  rw [finsum_eq_L' (p := p) (y.f : B →+* R) (fun h => F (g * π h))] at h3
  rw [finsum_eq_L' (p := p) (y.f : B →+* R) F]
  erw [L'_push]
  have h1 := L'_sub_mem (y.f : B →+* R) (fun z : H ⧸ V.toSubgroup => F ((((g * π z.out : G)) : G ⧸ U.toSubgroup).out))
    (fun z : H ⧸ V.toSubgroup => F (g * π z.out)) k (Iwasawa.proj V θ) (I := maximalIdeal E.Λ ^ e) hφ (fun z => by
      obtain ⟨u, hu, he⟩ := out_mk_eq U.toSubgroup (g * π z.out)
      rw [he]
      exact hU0 e _ u (hU hu))
  have h2 := L'_stab (y.f : B →+* R) (fun h => F (g * π h)) k θ (inf_le_left : V ⊓ V₁ ≤ V) (I := maximalIdeal E.Λ ^ e) hφ
    (fun x w hw => by
      simp only [map_mul, ← mul_assoc]
      exact hU0 e _ _ (hU hw))
  have : L' (y.f : B →+* R) (fun z : H ⧸ V.toSubgroup => F ((((g * π z.out : G)) : G ⧸ U.toSubgroup).out)) k (Iwasawa.proj V θ) - cc k =
      (L' (y.f : B →+* R) (fun z : H ⧸ V.toSubgroup => F ((((g * π z.out : G)) : G ⧸ U.toSubgroup).out)) k (Iwasawa.proj V θ) -
        L' (y.f : B →+* R) (fun z : H ⧸ V.toSubgroup => F (g * π z.out)) k (Iwasawa.proj V θ)) +
      (L' (y.f : B →+* R) (fun z : H ⧸ V.toSubgroup => F (g * π z.out)) k (Iwasawa.proj V θ) -
        L' (y.f : B →+* R) (fun z : H ⧸ (V ⊓ V₁).toSubgroup => F (g * π z.out)) k (Iwasawa.proj (V ⊓ V₁) θ)) +
      (L' (y.f : B →+* R) (fun z : H ⧸ (V ⊓ V₁).toSubgroup => F (g * π z.out)) k (Iwasawa.proj (V ⊓ V₁) θ) - cc k) := by ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.add_mem _ (smul_sup_right' h1) (smul_sup_right' h2)) (smul_sup_left' h3)
end Push2

end ArtinAllFieldsProofs.KuranishiAtP
