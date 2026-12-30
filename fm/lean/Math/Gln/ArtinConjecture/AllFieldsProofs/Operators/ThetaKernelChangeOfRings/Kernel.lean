import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.KernelCochain
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalValuation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ThetaKernelChangeOfRings.Vector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Function IsLocalRing Filter
namespace ThetaMeasures
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Cx.Lc Ch
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)

section Zp
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem eq_appr {e : ℕ} (he : (p : R) ^ e = 0) (f : ℤ_[p] →+* R) (x : ℤ_[p]) : f x = (x.appr e : R) := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec e x)
  have hx : x = (x.appr e : ℤ_[p]) + y * (p : ℤ_[p]) ^ e := by rw [hy]; ring
  rw [show f x = f ((x.appr e : ℤ_[p]) + y * (p : ℤ_[p]) ^ e) from congrArg f hx, map_add, map_mul, map_pow, map_natCast, map_natCast,
    he, mul_zero, add_zero]

theorem ringHom_padicInt_unique_of_isNilpotent (nil : IsNilpotent (p : R)) (f g : ℤ_[p] →+* R) : f = g := by
  obtain ⟨e, he⟩ := nil
  ext x; rw [eq_appr he, eq_appr he]
end Zp

section Sites
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] A'] (φ : A →+* A')

theorem eps_map (hZ : φ.comp (algebraMap ℤ_[p] A) = algebraMap ℤ_[p] A') (T : Set (Pl K)) (x : (Af K)ˣ) :
    Units.map φ.toMonoidHom (eps p T A x) = eps p T A' x :=
  Units.ext (RingHom.congr_fun hZ _)

theorem map_kernelIntegrand (hZ : φ.comp (algebraMap ℤ_[p] A) = algebraMap ℤ_[p] A') (X : Side p K) {N : ℕ} (U : Set (Mat K N N)) (y : Mat K N N) :
    φ (KernelFaces.toKerIntegrand A X U y) = KernelFaces.toKerIntegrand A' X U y := by
  simp only [KernelFaces.toKerIntegrand]
  split_ifs with h
  · rw [← eps_map φ hZ, ← map_pow (Units.map φ.toMonoidHom)]; rfl
  · exact map_zero φ

variable {k : Type} [Field k] [Algebra k K] {j N : ℕ} {T : Set (Pl K)} {χ : Kˣ →* A} {χ' : Kˣ →* A'}
  (hχ : φ.toMonoidHom.comp χ = χ')
include hχ

theorem cochain_map {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (h : (site p j k N χ T).IsCochain c) :
    (site p j k N χ' T).IsCochain fun t V => φ (c t V) := by
  refine ⟨funext fun V => by rw [h.nil]; exact map_zero φ, fun s a => (h.dist s a).map φ.toAddMonoidHom,
    fun s U a t d => by rw [h.supp s U a t d, map_zero], ?_⟩
  rintro g ⟨γ, rfl⟩ s U a t
  have := h.sym _ ⟨γ, rfl⟩ s U a t
  simp only [symOf] at this ⊢
  rw [← this, map_mul, ← hχ]; rfl

theorem cocycle_map {n : ℕ} {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (h : (site p j k N χ T).IsCocycle n c) :
    (site p j k N χ' T).IsCocycle n fun t V => φ (c t V) :=
  ⟨cochain_map φ hχ h.1, fun s l => funext fun V => by rw [h.deg s l]; exact map_zero φ,
    fun s U a t => (ArtinSoluble.Z.K.map_cob φ (c · U) s).symm.trans (by rw [h.closed s U a t, map_zero])⟩

theorem exact_map {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (h : (site p j k N χ T).IsExact c) :
    (site p j k N χ' T).IsExact fun t V => φ (c t V) := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨fun t V => φ (b t V), cochain_map φ hχ hb, fun s U a t => by show φ (c s U) = _; rw [e s U a t, ArtinSoluble.Z.K.map_cob]⟩
end Sites

section ToKer
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] A'] (φ : A →+* A') {k : Type} [Field k] [Algebra k K] {j N : ℕ} [NeZero j]
  {S : Set (Pl K)} (X : Side p K)

theorem toKer_map (hZ : φ.comp (algebraMap ℤ_[p] A) = algebraMap ℤ_[p] A') (nil : IsNilpotent (p : A)) (lt : wild (p * j) K ⊂ S)
    {χ : Kˣ →* A} {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (hc : (site p j k N χ (wild p K)).IsCochain c)
    (s : List (Kx N N K)) {U : Set (Mat K N N)} (t : Kron.IsTest (invOn N S) U) :
    φ (toKer X c s U) = toKer X (fun t V => φ (c t V)) s U := by
  have d : Kron.IsDist (dom p j K N) (c (s.map (filteredMapsVertex k))) := hc.dist _ trivial
  have sch : IsSch (dom p j K N) (KernelFaces.toKerIntegrand A X U) := (KernelFaces.isKer_nat X nil).sch U (t.mono (KernelFaces.invOn_le lt))
  have := integ_mapₛₗ d sch φ.toSemilinearMap
  change φ (integ _ (KernelFaces.toKerIntegrand A X U)) = integ (fun V => φ (c (s.map (filteredMapsVertex k)) V)) (KernelFaces.toKerIntegrand A' X U)
  refine (this.symm.trans ?_)
  exact congrArg _ (funext fun y => map_kernelIntegrand φ hZ X U y)
end ToKer

section Twist
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  [NeZero N] [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]
  {Λ' A' : Type} [CommRing Λ'] [IsLocalRing Λ'] [Algebra (Witt p) Λ'] [CommRing A'] [Algebra Λ' A'] {𝔰 : Stage Q K F}

theorem wild_eq_range (𝔰 : Stage Q K F) : wild p K = Set.range 𝔰.X.pl := by
  rw [𝔰.X.range_place]; ext w; simp [wild, ArtinSoluble.L.Op.tame]

theorem inc_map_π (𝔰 : Stage Q K F) (v : P) (y : (Af K)ˣ) : 𝔰.X.inc v (Units.map (𝔰.X.π v).toMonoidHom y) = part {𝔰.X.pl v} y := by
  refine Units.ext (ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_)
  rw [𝔰.X.inc_eq, ev_part, Set.mem_singleton_iff]
  by_cases h : w = 𝔰.X.pl v
  · subst h
    rw [if_pos rfl]
    refine (ArtinSoluble.L.Op.AdelicRules.ev_idele _).trans ?_
    show (𝔰.X.iso v).symm (𝔰.X.π v y) = _
    rw [𝔰.X.π_eq, RingEquiv.symm_apply_apply]; rfl
  · rw [if_neg h]; exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne h _

theorem chi_map (τ : 𝔰.Twist Λ A) (τ' : 𝔰.Twist Λ' A') (φ : A →+* A') (e : ∀ v u, φ (τ.ψ (𝔰.X.inc v u)) = τ'.ψ (𝔰.X.inc v u)) :
    φ.toMonoidHom.comp τ.χ = τ'.χ := by
  have key (y : (Af K)ˣ) : Units.map φ.toMonoidHom (τ.ψ (part (wild p K) y)) = τ'.ψ (part (wild p K) y) := by
    rw [wild_eq_range 𝔰, An.BlockExistence.part_range, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← inc_map_π 𝔰 v y]
    exact Units.ext (e v _)
  refine MonoidHom.ext fun u => ?_
  change φ ((τ.ψ⁻¹ (part (wild p K) (princ u)) : Aˣ) : A) = ((τ'.ψ⁻¹ (part (wild p K) (princ u)) : A'ˣ) : A')
  rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ← key]
  exact (Units.coe_map_inv _ _).symm

variable [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ']
  (φ₀ : Λ →ₐ[Witt p] Λ') [IsLocalHom φ₀] (φ : A →+* A') (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x))

omit [NeZero N] [Fact (7 ≤ p)] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ'] in
include comm in
theorem formalSum_map_ringHom {ι : Type} {x : ι → A} {y : A} (h : FSum Λ x y) : FSum Λ' (fun i => φ (x i)) (φ y) := by
  have sm (r : Λ) (a : A) : φ (r • a) = φ₀ r • φ a := by rw [Algebra.smul_def, map_mul, comm, ← Algebra.smul_def]
  obtain ⟨B, ⟨S0, hS0⟩, hB⟩ := h
  refine ⟨Submodule.span Λ' (φ '' S0), Submodule.fg_span (S0.finite_toSet.image _), fun n => (hB n).mono fun s hs => ?_⟩
  have hI : Ideal.map φ₀ (maximalIdeal Λ ^ n) ≤ maximalIdeal Λ' ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (map_mem_maximalIdeal φ₀ hx)) n
  have hb (b : A) (m : b ∈ B) : φ b ∈ Submodule.span Λ' (φ '' S0) := by
    rw [← hS0] at m
    induction m using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [sm]; exact Submodule.smul_mem _ _ ha
  have key (z : A) (m : z ∈ maximalIdeal Λ ^ n • B) : φ z ∈ maximalIdeal Λ' ^ n • Submodule.span Λ' (φ '' S0) := by
    refine Submodule.smul_induction_on (p := fun z => φ z ∈ maximalIdeal Λ' ^ n • Submodule.span Λ' (φ '' S0)) m ?_ ?_
    · intro r hr b m
      rw [sm]; exact Submodule.smul_mem_smul (hI (Ideal.mem_map_of_mem φ₀ hr)) (hb b m)
    · intro a b ha hb
      rw [map_add]; exact add_mem ha hb
  simpa only [map_sub, map_sum] using key _ hs

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']
  (τ : 𝔰.Twist Λ A) (τ' : 𝔰.Twist Λ' A') (e : ∀ v u, φ (τ.ψ (𝔰.X.inc v u)) = τ'.ψ (𝔰.X.inc v u))
include comm e

theorem isPre_map {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (h : τ.IsPre c) : τ'.IsPre fun t V => φ (c t V) := by
  have hχ := chi_map τ τ' φ e
  refine ⟨cocycle_map φ hχ h.toIsCocycle, fun t Y U tY tU => ?_⟩
  have := formalSum_map_ringHom φ₀ φ comm (h.box t Y U tY tU)
  convert this using 2 with α
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, comm, map_prod, AlgHom.commutes]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  exact (mu_map φ₀ φ comm (τ.𝔟 v) (F v) τ.s (τ'.𝔟 v) (χ := τ.ψ.comp (𝔰.X.inc v).toMonoidHom)
    (χ' := τ'.ψ.comp (𝔰.X.inc v).toMonoidHom) (fun u hu => τ.unit v u hu) (fun u hu => τ'.unit v u hu) (fun x => e v x) (tU v) _).symm

theorem isLift_map {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (h : τ.IsLift c) : τ'.IsLift fun t V => φ (c t V) := by
  have hχ := chi_map τ τ' φ e
  refine ⟨cocycle_map φ hχ h.toIsCocycle, ?_⟩
  obtain ⟨c₀, hp, ex⟩ := h.pre
  refine ⟨fun t V => φ (c₀ t V), isPre_map φ₀ φ comm τ τ' e hp, ?_⟩
  have := exact_map φ hχ ex
  convert this using 1
  funext t V
  simp only [Pi.sub_apply, map_sub]
end Twist

end ThetaMeasures
