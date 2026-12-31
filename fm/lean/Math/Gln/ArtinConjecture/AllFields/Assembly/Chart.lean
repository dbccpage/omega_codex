import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
import Gln.ArtinConjecture.AllFields.Assembly.ChartLinearAlgebra
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ArtinAllFields.Top
open ChartAux
variable {Λ Γ B S Δ W : Type} [CommRing Λ] [Group Γ] [CommRing B] [Algebra Λ B] [AddCommGroup S] [Module Λ S] [Module B S]
  [IsScalarTower Λ B S] [Group Δ] [Fintype Δ] [Group W] [Fintype W] {δ e : Δ →* B} {I : Ideal Λ}

theorem ChartAux.smul_congr {b c : B} (h : b - c ∈ I.map (algebraMap Λ B)) {s t : S} (hs : s - t ∈ I • (⊤ : Submodule Λ S)) :
    b • s - c • t ∈ I • (⊤ : Submodule Λ S) := by
  have : ∀ a ∈ I.map (algebraMap Λ B), ∀ s : S, a • s ∈ I • (⊤ : Submodule Λ S) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; intro s; rw [algebraMap_smul]; exact Submodule.smul_mem_smul hi trivial
    | zero => simp
    | add x y _ _ hx hy => intro s; rw [add_smul]; exact add_mem (hx s) (hy s)
    | smul a x _ hx => intro s; rw [smul_eq_mul, mul_comm, mul_smul]; exact hx _
  rw [show b • s - c • t = (b - c) • s + c • (s - t) by module]
  exact add_mem (this _ h s) (map_mem (c • LinearMap.id) hs)

omit [Fintype Δ] in
theorem ChartAux.twist_sub (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) (x y : Δ) : δ x * e y - δ x ∈ I.map (algebraMap Λ B) := by
  rw [← mul_sub_one]; exact Ideal.mul_mem_left _ _ (he y)

def ChartAux.tw (δ e : Δ →* B) : Δ →* B where
  toFun x := δ x * e x⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [mul_inv_rev, map_mul]; ring

theorem Higman.twist (h : Higman Λ S δ) (hI : IsNilpotent I) (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) :
    Higman Λ S fun x => δ x * e x⁻¹ := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : Module.End Λ S, ∀ s, u s = ∑ x, tw δ e x • ψ (tw δ e x⁻¹ • s) :=
    ⟨∑ x, tw δ e x • ψ ∘ₗ (tw δ e x⁻¹ • LinearMap.id), fun s => by simp⟩
  have hc : ∀ y s, u (tw δ e y • s) = tw δ e y • u s := fun y s => by
    rw [hu, hu, ← Equiv.sum_comp (Equiv.mulLeft y), Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_mulLeft, smul_smul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  have hb := (Module.End.isUnit_iff u).1 (isUnit_of_sub hI u fun s => by
    rw [show u s - s = u s - ∑ x, δ x • ψ (δ x⁻¹ • s) by rw [hψ], hu, ← Finset.sum_sub_distrib]
    exact sum_mem fun x _ => smul_congr (twist_sub he _ _) (map_sub_mem ψ (smul_congr (twist_sub he _ _) (by simp))))
  refine ⟨ψ ∘ₗ (LinearEquiv.ofBijective u hb).symm.toLinearMap, fun s => ?_⟩
  obtain ⟨t, rfl⟩ := hb.2 s
  change ∑ x, tw δ e x • ψ ((LinearEquiv.ofBijective u hb).symm (tw δ e x⁻¹ • u t)) = u t
  simp only [← hc, LinearEquiv.ofBijective_symm_apply_apply]
  exact (hu t).symm

namespace ChartAux
omit [Fintype Δ] in
theorem mem_tw {s : S} : s ∈ eqOn S δ e ↔ ∀ x, tw δ e x • s = s := by
  refine mem_eqOn.trans (forall_congr' fun x => ?_)
  change _ ↔ (δ x * e x⁻¹) • s = s
  rw [mul_comm, mul_smul]
  refine ⟨fun h => by rw [h, smul_smul, ← map_mul]; simp, fun h => ?_⟩
  conv_rhs => rw [← h, smul_smul, ← map_mul]
  simp

omit [Fintype Δ] in
theorem mem_one {s : S} : s ∈ eqOn S δ (1 : Δ → B) ↔ ∀ x, δ x • s = s := by simp [mem_eqOn]

theorem smul_norm (δ : Δ →* B) (s : S) (y : Δ) : δ y • ∑ x, δ x • s = ∑ x, δ x • s := by
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft y) fun x => δ x • s]
  simp [mul_smul]

structure Close (I : Ideal Λ) (P Q : Submodule B S) : Prop where
  proj : ∃ π : S →ₗ[Λ] P, ∀ p : P, π p = p
  fwd : ∀ p : P, ∃ q : Q, (p - q : S) ∈ I • (⊤ : Submodule Λ S)
  bwd : ∀ q : Q, ∃ p : P, (p - q : S) ∈ I • (⊤ : Submodule Λ S)

theorem close (h : Higman Λ S δ) (hI : IsNilpotent I) (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) :
    Close I (eqOn S δ e) (eqOn S δ (1 : Δ → B)) := by
  obtain ⟨φ, hφ⟩ : Higman Λ S (tw δ e) := h.twist hI he
  obtain ⟨ψ, hψ⟩ := h
  have h1 : ∀ p : eqOn S δ e, ∑ x, tw δ e x • φ p = p := fun p => by simpa only [mem_tw.1 p.2] using hφ p
  have h2 : ∀ q : eqOn S δ (1 : Δ → B), ∑ x, δ x • ψ q = q := fun q => by simpa only [mem_one.1 q.2] using hψ q
  have h3 : ∀ s : S, ∑ x, tw δ e x • s - ∑ x, δ x • s ∈ I • (⊤ : Submodule Λ S) := fun s => by
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun x _ => smul_congr (twist_sub he _ _) (by simp)
  refine ⟨⟨⟨⟨fun s => ⟨∑ x, tw δ e x • φ s, mem_tw.2 (smul_norm _ _)⟩, fun s t => ?_⟩, fun c s => ?_⟩, fun p => Subtype.ext (h1 p)⟩,
    fun p => ⟨⟨_, mem_one.2 (smul_norm δ (φ p))⟩, by simpa only [h1] using h3 (φ p)⟩,
    fun q => ⟨⟨_, mem_tw.2 (smul_norm _ (ψ q))⟩, by simpa only [h2] using h3 (ψ q)⟩⟩
  · ext; simp [Finset.sum_add_distrib]
  · ext; simp [Finset.smul_sum, smul_comm c]

variable {ρ : Representation B Γ S} {P₀ : Rep.{0} Λ Γ} (σ : Symm W ρ δ P₀)

def nm : S →ₗ[Λ] S := ∑ w, σ.act w

theorem norm_eq_sum_act (s : S) : nm σ s = ∑ w, σ.act w s := by simp [nm]

theorem norm_act₃ (w : W) (s : S) : nm σ (σ.act w s) = nm σ s := by
  rw [norm_eq_sum_act, norm_eq_sum_act, ← Equiv.sum_comp (Equiv.mulRight w) fun v => σ.act v s]
  simp

theorem norm_equivariant (γ : Γ) (s : S) : nm σ (ρ γ s) = ρ γ (nm σ s) := by simp [norm_eq_sum_act, σ.act_rho]

theorem nm_smul {T : B} (hT : ∀ w, σ.actB w T = T) (s : S) : nm σ (T • s) = T • nm σ s := by
  simp [norm_eq_sum_act, σ.act_smul, hT, Finset.smul_sum]

theorem act_mem (stable : ∀ w x, ∃ y, σ.actB w (δ x) = δ y ∧ σ.actB w (e x) = e y) (w : W) {s : S} (hs : s ∈ eqOn S δ e) :
    σ.act w s ∈ eqOn S δ e := mem_eqOn.2 fun x => by
  obtain ⟨y, h1, h2⟩ := stable w⁻¹ x
  apply (σ.act.apply_bijective w⁻¹).1
  rw [σ.act_smul, σ.act_smul, h1, h2, Representation.inv_self_apply, mem_eqOn.1 hs]

variable (e) in
def chart : Submodule Λ S := ((eqOn S δ e).restrictScalars Λ).map (nm σ)

variable (e) in
def toChart : eqOn S δ e →ₗ[Λ] chart e σ where
  toFun p := ⟨nm σ p, p, p.2, rfl⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem toChart_surjective : Function.Surjective (toChart e σ) := fun ⟨_, p, hp, h⟩ => ⟨⟨p, hp⟩, Subtype.ext h⟩

variable (e) in
def chartRep : Representation Λ Γ (chart e σ) where
  toFun γ := ((ρ γ).restrictScalars Λ).restrict (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨ρ γ p, (eqRep Λ ρ δ e γ ⟨p, hp⟩).2, norm_equivariant σ γ p⟩)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

variable (e) in
def chartEnd {T : B} (hT : ∀ w, σ.actB w T = T) : End (Rep.of (chartRep e σ)) :=
  Rep.ofHom ⟨(T • LinearMap.id : S →ₗ[Λ] S).restrict (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨T • p, (eqOn S δ e).smul_mem T hp, nm_smul σ hT p⟩), fun γ => by ext x; exact ((ρ γ).map_smul T x).symm⟩

theorem aeval_chartEnd {T : B} (hT : ∀ w, σ.actB w T = T) (f : Polynomial Λ) (x : chart e σ) :
    ((Polynomial.aeval (chartEnd e σ hT) f).hom x : chart e σ) = Polynomial.aeval T f • (x : S) := by
  induction f using Polynomial.induction_on generalizing x with
  | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, algebraMap_smul]; rfl
  | add p q hp hq => rw [map_add, map_add, add_smul, ← hp, ← hq]; rfl
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X, mul_smul]
    exact ih ((chartEnd e σ hT).hom x)

theorem chart_pure (cl : Close I (eqOn S δ e) (eqOn S δ (1 : Δ → B))) (st : ∀ w, ∀ s ∈ eqOn S δ e, σ.act w s ∈ eqOn S δ e)
    {J : Ideal Λ} (hJ : I ≤ J) (x : chart e σ) (hx : (x : S) ∈ J • (⊤ : Submodule Λ S)) : x ∈ J • (⊤ : Submodule Λ (chart e σ)) := by
  have le : I • (⊤ : Submodule Λ S) ≤ J • ⊤ := Submodule.smul_mono_left hJ
  obtain ⟨p, rfl⟩ := toChart_surjective σ x
  obtain ⟨q, hq⟩ := cl.fwd p
  obtain ⟨r, hr⟩ := σ.up_split
  obtain ⟨π, hπ⟩ := cl.proj
  have h1 : σ.down.hom q ∈ (J • (⊤ : Submodule Λ (eqOn S δ (1 : Δ → B)))).map σ.down.hom.toLinearMap := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 σ.down_surjective, ← hr (σ.down.hom q), σ.up_down,
      ← norm_eq_sum_act]
    exact map_mem r ((Submodule.sub_mem_iff_right _ hx).1 (map_sub_mem (nm σ) (le hq)))
  obtain ⟨q', hq', h2⟩ := h1
  have h3 : ∀ y ∈ Submodule.span Λ {y | ∃ w, ∃ x ∈ eqOn S δ (1 : Δ → B), y = σ.act w x - x},
      ∃ z : eqOn S δ e, toChart e σ z = 0 ∧ z - y ∈ I • (⊤ : Submodule Λ S) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, x, hx, rfl⟩ := hy
      obtain ⟨z, hz⟩ := cl.bwd ⟨x, hx⟩
      refine ⟨⟨σ.act w z, st w z z.2⟩ - z, ?_, ?_⟩
      · rw [map_sub, sub_eq_zero]; exact Subtype.ext (norm_act₃ σ w z)
      · rw [Submodule.coe_sub, sub_sub_sub_comm]; exact sub_mem (map_sub_mem (σ.act w) hz) hz
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a + b, by simp [ha, hb], by rw [Submodule.coe_add, add_sub_add_comm]; exact add_mem ha' hb'⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      exact ⟨c • a, by simp [ha], by rw [Submodule.coe_smul_of_tower, ← smul_sub]; exact Submodule.smul_mem _ c ha'⟩
  obtain ⟨z, hz, hz'⟩ := h3 _ (σ.ker_down (q - q') (by rw [map_sub, ← h2]; exact sub_self _))
  have h4 : ((p - z : eqOn S δ e) : S) ∈ J • (⊤ : Submodule Λ S) := by
    rw [show ((p - z : eqOn S δ e) : S) = (p - q) - (z - (q - q' : eqOn S δ (1 : Δ → B))) + q' by push_cast; abel]
    exact add_mem (le (sub_mem hq hz')) (map_mem ((eqOn S δ (1 : Δ → B)).subtype.restrictScalars Λ) hq')
  have := map_mem (toChart e σ) (map_mem π h4)
  rwa [hπ, map_sub, hz, sub_zero] at this

theorem chart_small [IsLocalRing Λ] (hI : I ≠ ⊤) (hn : IsNilpotent I) (cl : Close I (eqOn S δ e) (eqOn S δ (1 : Δ → B)))
    (st : ∀ w, ∀ s ∈ eqOn S δ e, σ.act w s ∈ eqOn S δ e) {T : B} (hT : ∀ w, σ.actB w T = T) {T₀ : P₀ ⟶ P₀}
    (comm : eqEnd Λ ρ δ 1 T ≫ σ.down = σ.down ≫ T₀) {k g : ℕ} (small : Small I P₀ T₀ k g) :
    Small I (Rep.of (chartRep e σ)) (chartEnd e σ hT) k g := by
  obtain ⟨r, hr⟩ := σ.up_split
  have key : ∀ (p : S) (q : eqOn S δ (1 : Δ → B)), p - q ∈ I • (⊤ : Submodule Λ S) →
      r (nm σ p) - σ.down.hom q ∈ I • (⊤ : Submodule Λ P₀.V) := fun p q h => by
    rw [← hr (σ.down.hom q), σ.up_down, ← norm_eq_sum_act]
    exact map_sub_mem r (map_sub_mem _ h)
  have com : ∀ (A : S →ₗ[Λ] S) (A₀ : P₀.V →ₗ[Λ] P₀.V), (∀ s, nm σ (A s) = A (nm σ s)) →
      (∀ q : eqOn S δ (1 : Δ → B), ∃ q' : eqOn S δ (1 : Δ → B), q' = A q ∧ σ.down.hom q' = A₀ (σ.down.hom q)) →
      ∀ x : chart e σ, r (A x) - A₀ (r x) ∈ I • (⊤ : Submodule Λ P₀.V) := fun A A₀ hA hA₀ x => by
    obtain ⟨p, rfl⟩ := toChart_surjective σ x
    obtain ⟨q, hq⟩ := cl.fwd p
    obtain ⟨q', h1, h2⟩ := hA₀ q
    have := sub_mem (key (A p) q' (h1 ▸ map_sub_mem A hq)) (map_sub_mem A₀ (key p q hq))
    rwa [h2, sub_sub_sub_cancel_right, hA] at this
  refine small_of_congr hI small (r ∘ₗ (chart e σ).subtype) (LinearMap.range_eq_top.1 (nakayama hn _ fun y => ?_))
    (fun x hx => chart_pure σ cl st le_rfl x ?_)
    (fun γ => com ((ρ γ).restrictScalars Λ) (P₀.ρ γ) (norm_equivariant σ γ) fun q => ⟨eqRep Λ ρ δ 1 γ q, rfl, Rep.hom_comm_apply σ.down γ q⟩)
    (com (T • LinearMap.id) T₀.hom.toLinearMap (nm_smul σ hT) fun q => ⟨T • q, rfl, congr(($comm).hom q)⟩)
  · obtain ⟨q, rfl⟩ := σ.down_surjective y
    obtain ⟨p, hp⟩ := cl.bwd q
    exact ⟨_, ⟨toChart e σ p, rfl⟩, sub_mem_comm_iff.1 (key p q hp)⟩
  · obtain ⟨p, rfl⟩ := toChart_surjective σ x
    obtain ⟨q, hq⟩ := cl.fwd p
    have := map_sub_mem σ.up (key p q hq)
    rw [show r (nm σ p) = 0 from hx, σ.up_down, ← norm_eq_sum_act, map_zero, zero_sub, neg_mem_iff] at this
    exact (Submodule.sub_mem_iff_left _ this).1 (map_sub_mem (nm σ) hq)
end ChartAux

theorem Symm.exists_null [Finite Λ] [IsLocalRing Λ] {ρ : Representation B Γ S} {P₀ : Rep.{0} Λ Γ} (σ : Symm W ρ δ P₀) (hI : I ≠ ⊤)
    (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) (stable : ∀ w x, ∃ y, σ.actB w (δ x) = δ y ∧ σ.actB w (e x) = e y)
    {T : B} (hT : ∀ w, σ.actB w T = T) {T₀ : P₀ ⟶ P₀} (comm : eqEnd Λ ρ δ 1 T ≫ σ.down = σ.down ≫ T₀) {k g : ℕ}
    (small : Small I P₀ T₀ k g) {D : B} {L : Type} [Fintype L] {a b : L → B}
    (disc : ∀ w, ∑ l, a l * σ.actB w (b l) = if w = 1 then D else 0) :
    ∃ f, Distinguished I g f ∧ Null (eqEnd Λ ρ δ e (D * Polynomial.aeval T f)) k := by
  have hm : IsNilpotent (IsLocalRing.maximalIdeal Λ) := (isArtinianRing_iff_isNilpotent_maximalIdeal Λ).1 inferInstance
  have hle := IsLocalRing.le_maximalIdeal hI
  have hn : IsNilpotent I := hm.imp fun n h => le_bot_iff.1 ((Ideal.pow_right_mono hle n).trans h.le)
  have cl := close σ.free hn he
  have st := fun w s => act_mem σ stable w (s := s)
  have := σ.flat
  have : Module.Flat Λ (Rep.of (chartRep e σ)).V := flat_of_pure hm (chart e σ).subtype (chart_pure σ cl st hle)
  obtain ⟨f, hf, h⟩ := (chart_small σ hI hn cl st hT comm small).exists_null
  let n : Rep.of (eqRep Λ ρ δ e) ⟶ Rep.of (chartRep e σ) :=
    Rep.ofHom ⟨toChart e σ, fun γ => LinearMap.ext fun p => Subtype.ext (norm_equivariant σ γ p)⟩
  have sub : ∀ x ∈ chart e σ, x ∈ eqOn S δ e := by
    rintro _ ⟨p, hp, rfl⟩
    rw [norm_eq_sum_act]
    exact sum_mem fun w _ => st w p hp
  let i : Rep.of (chartRep e σ) ⟶ Rep.of (eqRep Λ ρ δ e) :=
    Rep.ofHom ⟨⟨⟨fun x => ⟨x, sub x x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  have sum : ∀ s : Finset L, ∃ φ : Rep.of (eqRep Λ ρ δ e) ⟶ Rep.of (eqRep Λ ρ δ e), Null φ k ∧
      ∀ p : eqOn S δ e, ((φ.hom p : eqOn S δ e) : S) = ∑ l ∈ s, a l • Polynomial.aeval T f • nm σ (b l • p) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Null.zero, fun _ => rfl⟩
    | insert l s hl ih =>
      obtain ⟨φ, h1, h2⟩ := ih
      refine ⟨_, ((h.comp_left (eqEnd Λ ρ δ e (b l) ≫ n)).comp_right (i ≫ eqEnd Λ ρ δ e (a l))).add h1, fun p => ?_⟩
      rw [Finset.sum_insert hl, ← h2]
      exact congr(a l • $(aeval_chartEnd σ hT f (toChart e σ (b l • p))) + ((φ.hom p : eqOn S δ e) : S))
  obtain ⟨φ, h1, h2⟩ := sum Finset.univ
  refine ⟨f, hf, ?_⟩
  suffices φ = eqEnd Λ ρ δ e (D * Polynomial.aeval T f) from this ▸ h1
  ext p
  refine (h2 p).trans (?_ : _ = (D * Polynomial.aeval T f) • (p : S))
  simp only [smul_comm (a _) (Polynomial.aeval T f)]
  rw [← Finset.smul_sum, mul_comm, mul_smul]
  congr 1
  simp only [norm_eq_sum_act, σ.act_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, disc]
end ArtinAllFields.Top
