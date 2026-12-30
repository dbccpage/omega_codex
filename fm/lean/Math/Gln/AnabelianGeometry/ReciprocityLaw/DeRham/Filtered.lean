import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime]

namespace Filtered

open Submodule in
theorem mem_span_invariants {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : ι → K →+* K} (f : ∀ i, V →ₛₗ[σ i] V) (U : Submodule K V) (hU : ∀ i, ∀ x ∈ U, f i x ∈ U)
    {x : V} (hx : x ∈ U) (hs : x ∈ span K {x | ∀ i, f i x = x}) :
    x ∈ span K {x | x ∈ U ∧ ∀ i, f i x = x} := by
  classical
  obtain ⟨T, hT, hxT⟩ := mem_span_finite_of_mem_span hs
  clear hs
  induction T using Finset.induction generalizing U x with
  | empty => exact span_mono (by simp) hxT
  | insert s T _ ih =>
    rw [Finset.coe_insert] at hT hxT
    have hs : ∀ i, f i s = s := hT (Set.mem_insert _ _)
    have mem : ∀ (W : Submodule K V) (y : V), y ∈ (K ∙ s) ⊔ W ↔ ∃ c : K, ∃ u ∈ W, c • s + u = y :=
      fun W y => by simp [Submodule.mem_sup, mem_span_singleton]
    have hs' : s ∈ (K ∙ s) ⊔ U := mem_sup_left (mem_span_singleton_self s)
    have key : x ∈ span K {x | x ∈ (K ∙ s) ⊔ U ∧ ∀ i, f i x = x} := by
      obtain ⟨a, ha⟩ := mem_span_insert'.1 hxT
      refine (Submodule.add_mem_iff_left _ (smul_mem _ a (subset_span (by exact ⟨hs', hs⟩)))).1
        (ih ((K ∙ s) ⊔ U) (fun i y hy => ?_) (add_mem (mem_sup_right hx) (smul_mem _ a hs'))
          ((Set.subset_insert _ _).trans hT) ha)
      obtain ⟨c, u, hu, rfl⟩ := (mem _ _).1 hy
      exact (mem _ _).2 ⟨σ i c, _, hU i u hu, by simp [hs]⟩
    by_cases hsU : s ∈ U
    · rwa [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hsU)] at key
    have zero : ∀ c : K, c • s ∈ U → c = 0 := fun c h =>
      by_contra fun hc => hsU ((U.smul_mem_iff hc).1 h)
    have : x ∈ (K ∙ s) ⊔ span K {x | x ∈ U ∧ ∀ i, f i x = x} := by
      refine span_le.2 ?_ key
      rintro y ⟨hy, hf⟩
      obtain ⟨c, u, hu, rfl⟩ := (mem _ _).1 hy
      refine (mem _ _).2 ⟨c, u, subset_span ⟨hu, fun i => ?_⟩, rfl⟩
      have h : σ i c • s + f i u = c • s + u := by simpa [hs] using hf i
      have h' : (c - σ i c) • s = f i u - u := by linear_combination (norm := module) -h
      rw [← sub_eq_zero, ← h', zero (c - σ i c) (h' ▸ sub_mem (hU i u hu) hu), zero_smul]
    obtain ⟨c, u, hu, rfl⟩ := (mem _ _).1 this
    rwa [zero c ((U.add_mem_iff_left (span_le.2 (fun _ h => h.1) hu)).1 hx), zero_smul, zero_add]

section BaseChange
variable {l m n : ℕ} {R R' : Type} [CommRing R] [Algebra ℚ_[p] R] [CommRing R'] [Algebra ℚ_[p] R']
  (A : Matrix (Fin m) (Fin n) ℚ_[p])

variable (R) in
def baseChange : Matrix (Fin m) (Fin n) ℚ_[p] →ₗ[ℚ_[p]] (Fin n → R) →ₗ[R] Fin m → R where
  toFun A := (A.map (algebraMap _ R)).mulVecLin
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp [Algebra.smul_def]

theorem baseChange_apply (x : Fin n → R) (i : Fin m) : baseChange R A x i = ∑ j, A i j • x j := by
  simp [baseChange, mulVec, dotProduct, Algebra.smul_def]

@[simp] theorem baseChange_one (x : Fin n → R) :
    baseChange R (1 : Matrix (Fin n) (Fin n) ℚ_[p]) x = x := by
  simp [baseChange]

theorem baseChange_mul (B : Matrix (Fin n) (Fin l) ℚ_[p]) (x : Fin l → R) :
    baseChange R (A * B) x = baseChange R A (baseChange R B x) := by
  simp [baseChange]

theorem baseChange_comp {F : Type} [FunLike F R R'] [AddMonoidHomClass F R R'] (f : F)
    (hf : ∀ (c : ℚ_[p]) x, f (c • x) = c • f x) (x : Fin n → R) :
    baseChange R' A (f ∘ x) = f ∘ baseChange R A x := by
  ext i
  simp [baseChange_apply, hf]

end BaseChange

variable {N r : ℕ} {n : Fin r → ℕ} {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N}
  {τ' : ∀ i, LocalRep p (n i)} {g : LocalGroup p} {P : DeRhamRing p}

theorem action_eq (x : Fin N → ℂ_[p]) : action τ g x = baseChange ℂ_[p] (τ g) (act g ∘ x) :=
  funext fun _ => (baseChange_apply _ (act g ∘ x) _).symm

theorem ringAction_eq (x : Fin N → P.B) : P.action τ g x = baseChange P.B (τ g) (P.gal g ∘ x) :=
  funext fun _ => (baseChange_apply _ (P.gal g ∘ x) _).symm

variable (G τ τ') in
structure Splitting where
  top : Matrix (Fin N) (Fin N) ℚ_[p]
  bottom : Matrix (Fin N) (Fin N) ℚ_[p]
  proj : ∀ i, Matrix (Fin (n i)) (Fin N) ℚ_[p]
  incl : ∀ i, Matrix (Fin N) (Fin (n i)) ℚ_[p]
  bottom_eq : bottom = (1 - ∑ i, incl i * proj i) * (1 - top)
  top_bottom : top * bottom = 0
  top_incl : ∀ i, top * incl i = 0
  proj_bottom : ∀ i, proj i * bottom = 0
  proj_incl : ∀ i, proj i * incl i = 1
  proj_incl_of_ne : ∀ i j, i ≠ j → proj i * incl j = 0
  top_rep : ∀ g ∈ G, top * τ g = top
  proj_rep : ∀ g ∈ G, ∀ i, proj i * τ g * (1 - top) = τ' i g * proj i * (1 - top)
  rep_bottom : ∀ g ∈ G, τ g * bottom = cyclotomic g • bottom

theorem nonempty_splitting (V₁ : Submodule ℚ_[p] (Fin N → ℚ_[p]))
    (q : ∀ i, Matrix (Fin (n i)) (Fin N) ℚ_[p])
    (hq : ∀ y : ∀ i, Fin (n i) → ℚ_[p], ∃ x ∈ V₁, ∀ i, q i *ᵥ x = y i)
    (h : ∀ g ∈ G, (∀ x, τ g *ᵥ x - x ∈ V₁) ∧
      (∀ i, ∀ x ∈ V₁, q i *ᵥ (τ g *ᵥ x) = τ' i g *ᵥ (q i *ᵥ x)) ∧
      ∀ x ∈ V₁, (∀ i, q i *ᵥ x = 0) → τ g *ᵥ x = cyclotomic g • x) :
    Nonempty (Splitting G τ τ') := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : Matrix (Fin N) (Fin N) ℚ_[p],
      (∀ x ∈ V₁, f *ᵥ x = 0) ∧ ∀ x, (1 - f) *ᵥ x ∈ V₁ := by
    obtain ⟨e, he⟩ := V₁.subtype.exists_leftInverse_of_injective V₁.ker_subtype
    refine ⟨1 - (V₁.subtype ∘ₗ e).toMatrix', fun x hx => ?_, by simp⟩
    simp [sub_mulVec, show e x = ⟨x, hx⟩ from LinearMap.congr_fun he ⟨x, hx⟩]
  obtain ⟨s, hs, hqs⟩ : ∃ s : ∀ i, Matrix (Fin N) (Fin (n i)) ℚ_[p], (∀ i y, s i *ᵥ y ∈ V₁) ∧
      ∀ i j y, q i *ᵥ (s j *ᵥ y) = (Pi.single j y : ∀ i, Fin (n i) → ℚ_[p]) i := by
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
      (LinearMap.pi fun i => (q i).mulVecLin ∘ₗ V₁.subtype) (LinearMap.range_eq_top.2 fun y =>
        let ⟨x, hx, h⟩ := hq y; ⟨⟨x, hx⟩, funext h⟩)
    refine ⟨fun i => (V₁.subtype ∘ₗ s ∘ₗ LinearMap.single _ _ i).toMatrix', by simp, fun i j y => ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact congrFun (LinearMap.congr_fun hs (Pi.single j y)) i
  have hk : ∀ x ∈ V₁, (1 - ∑ i, s i * q i) *ᵥ x ∈ V₁ := fun x hx => by
    simp only [sub_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec]
    exact sub_mem hx (sum_mem fun i _ => hs i _)
  have hqk : ∀ x i, q i *ᵥ ((1 - ∑ i, s i * q i) *ᵥ x) = 0 := fun x i => by
    simp only [sub_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sum, hqs]
    simp
  refine ⟨f, _, q, s, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ext_iff_mulVec, ← mulVec_mulVec, zero_mulVec, one_mulVec, smul_mulVec, hqs]
  · exact fun x => hf _ (hk _ (hf' x))
  · exact fun i y => hf _ (hs i y)
  · exact fun i x => hqk _ i
  · simp
  · exact fun i j hij y => Pi.single_eq_of_ne hij _
  · exact fun g hg x => by rw [← sub_eq_zero, ← mulVec_sub, hf _ ((h g hg).1 x)]
  · exact fun g hg i x => (h g hg).2.1 i _ (hf' x)
  · exact fun g hg x => (h g hg).2.2 _ (hk _ (hf' x)) (hqk _)

namespace Splitting
variable (S : Splitting G τ τ')

section
variable {R F : Type} [CommRing R] [Algebra ℚ_[p] R] [FunLike F R R] [AddMonoidHomClass F R R]
  {x : Fin N → R}

theorem bottom_add_sum (hx : baseChange R S.top x = 0) :
    baseChange R S.bottom x + ∑ i, baseChange R (S.incl i) (baseChange R (S.proj i) x) = x := by
  simp [S.bottom_eq, baseChange_mul, hx]

variable (hg : g ∈ G) (f : F) (hf : ∀ (c : ℚ_[p]) x, f (c • x) = c • f x)
include hg hf

theorem top_action : baseChange R S.top (baseChange R (τ g) (f ∘ x)) = f ∘ baseChange R S.top x := by
  rw [← baseChange_mul, S.top_rep g hg, baseChange_comp _ f hf]

theorem proj_action (hx : baseChange R S.top x = 0) (i : Fin r) :
    baseChange R (S.proj i) (baseChange R (τ g) (f ∘ x)) =
      baseChange R (τ' i g) (f ∘ baseChange R (S.proj i) x) := by
  have : baseChange R (1 - S.top) (f ∘ x) = f ∘ x := by rw [baseChange_comp _ f hf]; simp [hx]
  simpa only [baseChange_mul, this, baseChange_comp (S.proj i) f hf] using
    congrArg (baseChange R · (f ∘ x)) (S.proj_rep g hg i)

theorem action_bottom : baseChange R (τ g) (f ∘ baseChange R S.bottom x) =
    cyclotomic g • (f ∘ baseChange R S.bottom x) := by
  rw [← baseChange_comp _ f hf, ← baseChange_mul, S.rep_bottom g hg, map_smul, LinearMap.smul_apply]

end

theorem top_eq_zero (hA : AxSenTate p) {z : Fin N → ℂ_[p]}
    (hz : ∀ g ∈ G, action τ g z = cyclotomic g • z) : baseChange ℂ_[p] S.top z = 0 :=
  funext fun j => hA.twisted G (-1) _ (by simp) fun g hg => by
    have := congrFun (S.top_action (x := z) hg (act g) (act_smul g)) j
    rw [← action_eq, hz g hg, Function.comp_apply] at this
    simp [← this]

theorem action_proj (hg : g ∈ G) {z : Fin N → ℂ_[p]} (hz : baseChange ℂ_[p] S.top z = 0) {c : ℚ_[p]}
    (hc : action τ g z = c • z) (i : Fin r) :
    action (τ' i) g (baseChange ℂ_[p] (S.proj i) z) = c • baseChange ℂ_[p] (S.proj i) z := by
  rw [action_eq, ← S.proj_action hg _ (act_smul g) hz, ← action_eq, hc, LinearMap.map_smul_of_tower]

include S in
theorem isHodgeTate (hA : AxSenTate p) (hW : WeightDescent p) (hτ : IsRep G τ) (h : IsHodgeTate τ)
    (i : Fin r) : IsHodgeTate (τ' i) := by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨x₀, h₀, x₁, h₁, hx⟩ :=
    Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 h (baseChange ℂ_[p] (S.incl i) y))
  rw [hW N G τ _ hτ] at h₀ h₁
  let U := LinearMap.ker (baseChange ℂ_[p] S.top)
  have hU : ∀ z, (∀ g ∈ G, action τ g z = cyclotomic g ^ 1 • z) → z ∈ U := fun z hz =>
    S.top_eq_zero hA (by simpa using hz)
  have hx₀ : x₀ ∈ U := (U.add_mem_iff_left (Submodule.span_le.2 hU h₁)).1 <| by
    simp [U, hx, ← baseChange_mul, S.top_incl]
  have key : ∀ w, ∀ z ∈ U, (∀ g ∈ G, action τ g z = cyclotomic g ^ w • z) →
      z ∈ (weightPart (τ' i) w).comap (baseChange ℂ_[p] (S.proj i)) := fun w z hz h =>
    Submodule.subset_span (eventually_nhds_one_iff.2 ⟨G, fun g hg => S.action_proj hg hz (h g hg) i⟩)
  let f (g : G) : (Fin N → ℂ_[p]) →ₛₗ[act g.1] Fin N → ℂ_[p] :=
    { toFun := action τ g, map_add' := action_add τ g, map_smul' := by simp }
  have h₀' := mem_span_invariants f U (fun g x (hx : _ = _) => by
    change baseChange ℂ_[p] S.top (action τ g x) = 0
    rw [action_eq, S.top_action g.2 _ (act_smul g.1), hx]
    ext; simp) hx₀ (by simpa [f] using h₀)
  have m₀ := Submodule.span_le.2 (fun z hz => key 0 z hz.1 (by simpa [f] using hz.2)) h₀'
  have m₁ := Submodule.span_le.2 (fun z hz => key 1 z (hU z hz) hz) h₁
  exact Submodule.mem_sup.2 ⟨_, m₀, _, m₁, by
    rw [← map_add, hx, ← baseChange_mul, S.proj_incl, baseChange_one]⟩

end Splitting

theorem exists_coboundary (hA : AxSenTate p) (E : LocalGroup p → P.B) (hθ : ∀ g ∈ G, P.θ (E g) = 0)
    (hE : ∀ g ∈ G, ∀ h ∈ G, E (g * h) = E g + P.gal g (E h)) (hc : ContinuousOn E G) :
    ∃ b, P.θ b = 0 ∧ ∀ g ∈ G, P.t ^ 2 ∣ E g - (P.gal g b - b) := by
  choose! d hd using fun g hg => (P.θ_eq_zero _).1 (hθ g hg)
  have cont : ContinuousOn (fun g => P.θ (d g)) G :=
    P.continuousOn_θ (n := 1) (f := d) (hc.congr fun g hg => by simp [hd g hg])
  obtain ⟨z, hz⟩ := hA.cocycle G 1 _ one_ne_zero cont fun g hg h hh => by
    have : P.t * d (g * h) = P.t * (d g + cyclotomic g • P.gal g (d h)) := by
      rw [← hd _ (mul_mem hg hh), hE g hg h hh, hd g hg, hd h hh]
      simp [P.gal_t, mul_add]
    simp [mul_left_cancel₀ P.t_ne_zero this, P.θ_gal]
  obtain ⟨b, rfl⟩ := P.θ_surjective z
  refine ⟨P.t * b, (P.θ_eq_zero _).2 (dvd_mul_right _ _), fun g hg => ?_⟩
  have : P.t ∣ d g - (cyclotomic g • P.gal g b - b) :=
    (P.θ_eq_zero _).1 (by simp [hz g hg, P.θ_gal])
  simpa [sq, mul_sub, hd g hg, P.gal_t] using mul_dvd_mul_left P.t this

variable (P τ) in
def error (x : Fin N → P.B) (g : LocalGroup p) : Fin N → P.B :=
  (cyclotomic g)⁻¹ • P.action τ g x - x

theorem action_eq_error (x : Fin N → P.B) : P.action τ g x = cyclotomic g • (x + error τ P x g) := by
  simp [error]

theorem error_mul (hτ : IsRep G τ) (x : Fin N → P.B) (hg : g ∈ G) {h : LocalGroup p} (hh : h ∈ G) :
    error τ P x (g * h) = error τ P x g + (cyclotomic g)⁻¹ • P.action τ g (error τ P x h) := by
  simp only [error, P.action_mul hτ hg hh, P.action_sub, P.action_padic_smul, cyclotomic_mul, mul_inv]
  module

theorem continuousOn_error (hτ : IsRep G τ) (x : Fin N → P.B) : ContinuousOn (error τ P x) G :=
  ((continuous_cyclotomic.inv₀ cyclotomic_ne_zero).continuousOn.smul
    (P.continuousOn_action hτ x)).sub continuousOn_const

namespace Splitting
variable (S : Splitting G τ τ') {z : Fin N → ℂ_[p]}

theorem exists_lift_mod_bottom (hA : AxSenTate p) (hL : Lifting P) (hτ' : ∀ i, IsRep G (τ' i))
    (hD : ∀ i, P.IsDeRham (τ' i)) (hz : ∀ g ∈ G, action τ g z = cyclotomic g • z) :
    ∃ x, P.θ ∘ x = z ∧ ∀ g ∈ G, baseChange P.B S.bottom (error τ P x g) = error τ P x g := by
  have hz₁ := S.top_eq_zero hA hz
  have (i : Fin r) : ∃ y, P.θ ∘ y = baseChange ℂ_[p] (S.proj i) z ∧
      ∀ g ∈ G, P.action (τ' i) g y = cyclotomic g • y := by
    obtain ⟨hH, h⟩ := (hL.criterion _ G _ (hτ' i)).1 (hD i)
    obtain ⟨x, hx, h⟩ := h _ fun g hg => S.action_proj hg hz₁ (hz g hg) i
    obtain ⟨y, hy, h⟩ := hL.lift _ G _ 1 x (hτ' i) hH (by simpa using h)
    refine ⟨y, .trans (funext fun j => ?_) hx, by simpa using h⟩
    simpa [sub_eq_zero] using (P.θ_eq_zero _).2 ((dvd_pow_self _ (by simp)).trans (hy j))
  choose y hθ hy using this
  choose x₀ hx₀ using fun j => P.θ_surjective (z j)
  let x := baseChange P.B S.bottom x₀ + ∑ i, baseChange P.B (S.incl i) (y i)
  have top : baseChange P.B S.top x = 0 := by simp [x, ← baseChange_mul, S.top_bottom, S.top_incl]
  have proj (i : Fin r) : baseChange P.B (S.proj i) x = y i := by
    simp only [x, map_add, map_sum, ← baseChange_mul]
    rw [Fintype.sum_eq_single i fun j hj => by simp [S.proj_incl_of_ne i j hj.symm]]
    simp [S.proj_bottom, S.proj_incl]
  refine ⟨x, ?_, fun g hg => ?_⟩
  · rw [← S.bottom_add_sum hz₁]
    simp only [← hθ]
    ext j
    simp [x, baseChange_apply, hx₀]
  have top' : baseChange P.B S.top (error τ P x g) = 0 := by
    rw [error, map_sub, LinearMap.map_smul_of_tower, ringAction_eq,
      S.top_action hg _ (map_smul _), top]
    ext; simp
  have proj' (i : Fin r) : baseChange P.B (S.proj i) (error τ P x g) = 0 := by
    rw [error, map_sub, LinearMap.map_smul_of_tower, ringAction_eq,
      S.proj_action hg _ (map_smul _) top, proj, ← ringAction_eq, hy i g hg]
    simp
  simpa [proj'] using S.bottom_add_sum top'

theorem exists_lift (hA : AxSenTate p) (hτ : IsRep G τ) (x : Fin N → P.B)
    (hz : ∀ g ∈ G, action τ g (P.θ ∘ x) = cyclotomic g • (P.θ ∘ x))
    (hx : ∀ g ∈ G, baseChange P.B S.bottom (error τ P x g) = error τ P x g) :
    ∃ y : Fin N → P.B, P.θ ∘ y = P.θ ∘ x ∧
      ∀ g ∈ G, ∀ i, P.t ^ 2 ∣ P.action τ g y i - cyclotomic g • y i := by
  have hθ (i : Fin N) : ∀ g ∈ G, P.θ (error τ P x g i) = 0 := fun g hg =>
    congrFun (show P.θ ∘ error τ P x g = 0 by simp [error, hz g hg]) i
  choose b hb hE using fun i => exists_coboundary hA (error τ P x · i) (hθ i) (fun g hg h hh => by
    rw [error_mul hτ x hg hh, ringAction_eq, ← hx h hh, S.action_bottom hg _ (map_smul _)]
    simp) (continuousOn_pi.1 (continuousOn_error hτ x) i)
  refine ⟨x - baseChange P.B S.bottom b, by ext; simp [baseChange_apply, hb], fun g hg i => ?_⟩
  have : P.action τ g (x - baseChange P.B S.bottom b) -
      cyclotomic g • (x - baseChange P.B S.bottom b) =
      cyclotomic g • baseChange P.B S.bottom (error τ P x g - (P.gal g ∘ b - b)) := by
    rw [ringAction_eq, map_comp_sub, map_sub, S.action_bottom hg _ (map_smul _), ← ringAction_eq,
      action_eq_error, map_sub, map_sub, hx g hg, baseChange_comp _ (P.gal g) (map_smul _)]
    module
  refine dvd_trans ?_ (congrFun this i).symm.dvd
  rw [Pi.smul_apply, baseChange_apply]
  exact dvd_smul_of_dvd _ (Finset.dvd_sum fun j _ => dvd_smul_of_dvd _ (hE j g hg))

end Splitting
end Filtered

theorem filteredIsDeRham {P : DeRhamRing p} (hA : AxSenTate p) (hW : WeightDescent p)
    (hL : Lifting P) : FilteredIsDeRham P := by
  rintro N G₀ τ hτ hH ⟨V₁, r, n, τ', q, hQ, hq, h⟩
  choose G' hG' using fun i => (hQ i).1
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 <| h.and <| (eventually_mem_set.2 G₀.mem_nhds_one).and <|
    eventually_all.2 fun i => eventually_mem_set.2 (G' i).mem_nhds_one
  obtain ⟨S⟩ := Filtered.nonempty_splitting V₁ q hq fun g hg => (hG g hg).1
  replace hτ : IsRep G τ := hτ.mono fun g hg => (hG g hg).2.1
  refine (hL.criterion N G τ hτ).2 ⟨hH, fun z hz => ?_⟩
  obtain ⟨x, rfl, hx⟩ := S.exists_lift_mod_bottom hA hL
    (fun i => (hG' i).mono fun g hg => (hG g hg).2.2 i)
    (fun i => (hQ i).2 (S.isHodgeTate hA hW hτ hH i)) hz
  exact S.exists_lift hA hτ x hz hx

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
