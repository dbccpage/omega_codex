import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Equivariance
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec.CoefficientExtension₂
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G H Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  {E : Edge p G} {E' : Edge p H} {F : Model 𝔈 K} {𝒱 : Weight N} {S : Site K E} {S' : Site K E'} {u : Scalars K} {s : Bool}
  [CommRing Λ] [Algebra (Z2 p) Λ] {φ : G →ₜ* H}

variable (Λ) in
def gen (f : integralCoefficients₂ K 𝒱) : lat K Λ 𝒱 := ⟨algebraMap (Z2 p) Λ ∘ f.1, Submodule.subset_span ⟨f.1, f.2, rfl⟩⟩

theorem sum_gen {σ : Type} (t : Finset σ) (r : σ → Λ) (f : σ → integralCoefficients₂ K 𝒱) (k) :
    (∑ i ∈ t, r i • gen Λ (f i)).1 k = ∑ i ∈ t, r i * algebraMap _ Λ ((f i).1 k) := by simp [gen]

theorem gen_surj : Surjective (Finsupp.linearCombination Λ (gen (K := K) (𝒱 := 𝒱) Λ)) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  refine Submodule.map_injective_of_injective (lat K Λ 𝒱).injective_subtype ?_
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  exact congrArg (Submodule.span Λ) (Set.image_eq_range (algebraMap (Z2 p) Λ ∘ ·) (integralCoefficients₂ K 𝒱 : Set (GL (Fin N) K → Z2 p))).symm

theorem exists_gen (f : lat K Λ 𝒱) : ∃ (σ : Type) (t : Finset σ) (r : σ → Λ) (e : σ → integralCoefficients₂ K 𝒱), ∑ i ∈ t, r i • gen Λ (e i) = f :=
  (gen_surj f).elim fun c h => ⟨_, c.support, c, id, h⟩

theorem exists_cut (f : integralCoefficients₂ K 𝒱) (g h : GL (Fin N) K) : ∃ e e' : integralCoefficients₂ K 𝒱, ∀ k, e'.1 k = e.1 (g * k * h) ∧
    e'.1 k = (cpt K N).indicator (fun k => f.1 (g * k * h)) k := by
  obtain ⟨su, Φ, cc, e⟩ : IsCoef 𝒱 fun k => inc (f.1 k) := f.2
  let V := 𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ)
  let t := (Homeomorph.mulLeft g).trans (.mulRight h)
  refine ⟨⟨(t.symm ⁻¹' cpt K N).indicator f.1, ?_⟩, ⟨(cpt K N).indicator (f.1 ∘ t), ?_⟩, fun k => ⟨?_, rfl⟩⟩
  · have := RationalInterpolation.isCoef_indicator 𝒱 ((RationalInterpolation.isClopen_cpt.preimage t.symm.continuous).inter RationalInterpolation.isClopen_cpt) Set.inter_subset_right cc.1
    rw [← e, ← Set.indicator_indicator, Set.indicator_eq_self.2 su] at this
    show IsCoef 𝒱 (inc ∘ _)
    rwa [← Set.indicator_comp_of_zero (map_zero inc)]
  · have : inc ∘ f.1 ∘ t = coef 𝒱 fun k => V g⁻¹ * Φ (g * k * h) * V h⁻¹ := funext fun k => (congrFun e (g * k * h)).trans <| by
      symm; simp only [coef, V, mul_inv_rev, map_mul, mul_assoc]
      rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
    show IsCoef 𝒱 (inc ∘ _)
    rw [← Set.indicator_comp_of_zero (map_zero inc), this]
    exact RationalInterpolation.isCoef_indicator 𝒱 RationalInterpolation.isClopen_cpt le_rfl ((cc.1.comp_continuous t.continuous).comp (V g⁻¹ * · * V h⁻¹))
  · refine .trans ?_ (Set.indicator_comp_right t (x := k))
    rw [← Set.preimage_comp, t.symm_comp_self]; rfl

theorem relation {k X V σ τ : Type} [Field k] [AddCommGroup V] [Module k V] (L : (X → k) →ₗ[k] k) {s : Finset σ} {t : Finset τ}
    {f : σ → X → k} {g : τ → X → k} {a : σ → V} {b : τ → V} (h : ∀ x, ∑ i ∈ s, f i x • a i = ∑ i ∈ t, g i x • b i) :
    ∑ i ∈ s, L (f i) • a i = ∑ i ∈ t, L (g i) • b i := by
  refine Module.eval_apply_injective k (LinearMap.ext fun l => ?_)
  have : ∑ i ∈ s, l (a i) • f i = ∑ i ∈ t, l (b i) • g i := funext fun x => by simpa [mul_comm] using congrArg l (h x)
  simpa [mul_comm] using congrArg L this

variable [IsLocalRing Λ] [PComplete p Λ]

scoped instance : IsLocalHom (algebraMap (Z2 p) Λ) := ⟨fun z h => notMem_maximalIdeal.1 fun k => by
  rw [maximalIdeal_Z2, Ideal.mem_span_singleton] at k
  exact PComplete.mem_maximalIdeal p Λ (map_natCast (algebraMap (Z2 p) Λ) p ▸ isUnit_of_dvd_unit (map_dvd _ k) h)⟩

variable [IsNoetherianRing Λ] (B : Base F 𝒱 S u s) (hφ : E.IsHom E' φ)

def Ext (a : lat K Λ 𝒱 →ₗ[Λ] Pole p (F.Idx N) → E'.𝔸 Λ) : Prop := ∀ f, a (gen Λ f) = fun α => Edge.map hφ (algebraMap (Z2 p) Λ) (B.A f α)

variable (Λ) in
theorem exists_ext (hS : S.IsUniv) : ∃ a, Ext (Λ := Λ) B hφ a := by
  refine exists_linear _ _ gen_surj fun t r h => funext fun α => ?_
  obtain ⟨n, g, e, he, k⟩ := exists_interpolation 𝒱 (f := fun (i : t) k => inc (i.1.1 k)) fun i => i.1.2
  have this (i) (hi : i ∈ t) : B.A i α = ∑ j, i.1 (g j) • B.A ⟨e j, he j⟩ α := by
    rw [← B.lin hS]
    refine congrArg (B.A · α) (Subtype.ext (funext fun x => ?_))
    exact (show Injective (inc (p := p)) from (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) (by simpa using k ⟨i, hi⟩ x)
  replace h (x) := (sum_gen t r (fun i => i) x).symm.trans (congrArg (·.1 x) h)
  rw [Finset.sum_apply, Finset.sum_congr rfl fun i hi => by rw [Pi.smul_apply, this i hi, map_sum, Finset.smul_sum], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [map_smul' hφ, smul_smul, ← Finset.sum_smul, h]
  exact zero_smul Λ _

namespace Ext
variable {B hφ} {a : lat K Λ 𝒱 →ₗ[Λ] Pole p (F.Idx N) → E'.𝔸 Λ} (h : Ext B hφ a) (hS : S.IsUniv)
include h

theorem sum {σ : Type} (t : Finset σ) (r : σ → Λ) (e : σ → integralCoefficients₂ K 𝒱) (α) :
    a (∑ i ∈ t, r i • gen Λ (e i)) α = ∑ i ∈ t, r i • Edge.map hφ (algebraMap (Z2 p) Λ) (B.A (e i) α) := by
  simp only [map_sum, a.map_smul, h _, Finset.sum_apply, Pi.smul_apply]

theorem null (f) : a f ∈ nulls _ Λ E' := by
  obtain ⟨σ, t, r, e, rfl⟩ := exists_gen f
  simp only [map_sum, a.map_smul, h _]
  exact Submodule.sum_smul_mem _ _ fun i _ => Edge.null_map _ hφ (B.null _).choose_spec

theorem map {H' Λ' : Type} [CommGroup H'] [TopologicalSpace H'] [IsFiniteZpModule p H'] {E'' : Edge p H'} [CommRing Λ'] [IsLocalRing Λ']
    [IsNoetherianRing Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ' ψ} {hφ' : E.IsHom E'' φ'} {a'} (h' : Ext (Λ := Λ') B hφ' a')
    (hψ : E'.IsHom E'' ψ) (e : ψ.comp φ = φ') (j : Λ →+* Λ') [IsLocalHom j] (hj : j.comp (algebraMap (Z2 p) Λ) = algebraMap _ _)
    (f : lat K Λ 𝒱) (f' : lat K Λ' 𝒱) (k : ∀ k, j (f.1 k) = f'.1 k) (α) : Edge.map hψ j (a f α) = a' f' α := by
  subst e
  obtain ⟨σ, t, r, e, rfl⟩ := exists_gen f
  obtain rfl : f' = ∑ i ∈ t, j (r i) • gen Λ' (e i) := Subtype.ext (funext fun x => by rw [← k, sum_gen, sum_gen, ← hj]; simp)
  rw [h.sum, h'.sum, map_sum]
  simp only [map_smul' hψ, Edge.map_map _ hφ hψ j hφ', hj]

include hS

theorem unit (f : lat K Λ 𝒱) (k) (hk : IsUnit (f.1 k)) : ∃ α, IsUnit (a f α) := by
  obtain ⟨σ, t, r, e, rfl⟩ := exists_gen f
  rw [sum_gen] at hk
  obtain ⟨z, hz, H⟩ := exists_unit_form t r hS.D_eq hφ hk
  refine (B.unit (∑ i ∈ t, z i • e i) ⟨k, by simpa using hz⟩).imp fun α k => ?_
  rw [B.lin hS] at k
  rw [h.sum]; exact H _ k

variable (hπ : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z)
include hπ

theorem act (f f' : lat K Λ 𝒱) (g l : GL (Fin N) K) (eq : ∀ k, f'.1 k = f.1 (g * k * l)) : ∃ c, ∀ β,
    Sums c (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 l.1) α β) • a f α) (E'.univ Λ (S'.π (g * l).det)⁻¹ * a f' β) := by
  have su (f : lat K Λ 𝒱) (k) (hk : k ∉ cpt K N) : f.1 k = 0 := by
    obtain ⟨σ, t, r, e, rfl⟩ := exists_gen f
    have this (i) : (e i).1 k = 0 := Subtype.ext (norm_eq_zero.1 ((norm_inc _).symm.trans (norm_eq_zero.2 (support_subset_iff'.1 (e i).2.1 k hk))))
    rw [sum_gen]; simp [this]
  have ext {e : lat K Λ 𝒱} (k : ∀ k, f'.1 k = e.1 (g * k * l)) : f = e :=
    Subtype.ext (funext fun x => by simpa [eq, mul_assoc] using k (g⁻¹ * x * l⁻¹))
  by_cases! z : ∀ k, f'.1 k = 0
  · rw [@ext 0 z, show f' = 0 from Subtype.ext (funext z)]
    exact ⟨0, fun _ _ => by simp [Bdry.over_zero]⟩
  have d : ‖((g * l).det : K)‖ = 1 := by
    obtain ⟨k, z⟩ := z
    have m (x y : GL (Fin N) K) : ‖((x * y).det : K)‖ = ‖(x.det : K)‖ * ‖(y.det : K)‖ := by simp only [map_mul, Units.val_mul, norm_mul]
    have h1 : ‖(k.det : K)‖ = 1 := (not_imp_comm.1 (su f' k) z).2
    have h2 : ‖((g * k * l).det : K)‖ = 1 := (not_imp_comm.1 (su f _) (eq k ▸ z)).2
    rwa [m, m, h1, mul_one, ← m] at h2
  obtain ⟨σ, t, r, b, hb⟩ := exists_gen f
  choose e e' h1 h2 using fun i => exists_cut (b i) g l
  have k (x) : f'.1 x = (∑ i ∈ t, r i • gen Λ (e' i)).1 x := by
    by_cases m : x ∈ cpt K N
    · simp only [eq, ← hb, sum_gen, h2, Set.indicator_of_mem m]
    · rw [su _ _ m, su _ _ m]
  rw [@ext (∑ i ∈ t, r i • gen Λ (e i)) fun x => by simp only [k, sum_gen, h1], Subtype.ext (funext k)]
  choose c hc using fun i => B.act hS (h1 i) d
  obtain ⟨c', n, H⟩ := Edge.small_map (algebraMap (Z2 p) Λ) hφ (t.sup c)
  refine ⟨c', fun β j => (t.eventually_all.2 fun i _ => hc i β (n * j)).mono fun T hT => ?_⟩
  have := Bdry.Over.sum t fun i hi => over_smul (r i) (H j _ ((hT i hi).mono (t.le_sup hi) le_rfl))
  have un : Edge.map hφ (algebraMap (Z2 p) Λ) (E.univ (Z2 p) (S.π (g * l).det)⁻¹) = E'.univ Λ (S'.π (g * l).det)⁻¹ := by
    rw [Edge.coe_univ, Edge.coe_univ, Edge.map_algebraMap, Iwasawa.mapCoeff_of, Iwasawa.push_of, map_inv φ, hπ _ d]
  simp only [RingHom.map_sub, RingHom.map_mul, un, map_sum, map_smul' hφ] at this
  convert this using 1
  simp only [h.sum, mul_sub, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [smul_comm (r _) (algebraMap (Z2 p) Λ _)]

omit h in
theorem transfer (hφ : E.IsHom E' φ) (C : Type) [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] {P : Pt K × Chars G ℂ_[p] → Prop}
    (k : ∀ᶠ y in S.far 𝔈 ℂ_[p], P y) :
    ∀ᶠ y in S'.far 𝔈 C, ∃ δ, Chars.map (algebraMap ℂ_[p] C) (norm_algebraMap' C) δ = y.2.comp φ ∧ P (y.1, δ) := by
  filter_upwards [S'.of_far (hS.eventually_far.1 k), S'.ev_lifts] with y k l
  replace l (z : Kˣ) (hz : ‖(z : K)‖ = 1) : y.2.comp φ (S.π z) = algebraMap ℂ_[p] C (y.1.χ z) := by rw [← l z hz, ← hπ z hz]; rfl
  obtain ⟨δ, e⟩ := Chars.exists_map_eq (algebraMap ℂ_[p] C) (norm_algebraMap' C) (χ := y.2.comp φ) fun g => by
    obtain ⟨z, hz, rfl⟩ := hS.exists_unit g
    exact ⟨_, (l z hz).symm⟩
  rw [← e] at l
  exact ⟨δ, e, k δ fun z hz => (algebraMap ℂ_[p] C).injective (l z hz)⟩

theorem value (hu : IsScalars F 𝒱 u) (f : lat K Λ 𝒱) (C : Type) [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] (ι : Λ →+* C)
    (hι : IsPoint ι) (hz : ∀ z : Z2 p, ι (algebraMap _ Λ z) = algebraMap ℂ_[p] C (inc z))
    (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) (I : Type) [Fintype I] (c : I → C) (Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p])
    (cc : ∀ i, IsCc (Φ i)) (neb : ∀ i z k, (ϰ z : ℂ_[p]) • Φ i (cen N F z * k) = Φ i k) (eq : ∀ k, ι (f.1 k) = ∑ i, coef 𝒱 (Φ i) k • c i) :
    ∀ᶠ y in S'.far 𝔈 C, F.PosOn s 𝒱 y.1.χ → ∀ α,
      ∑ i, dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ (Φ i)) α • c i = u s ϰ y.1.n y.1.χ • E'.val ι (a f α) y.2 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨σ, t, r, e, rfl⟩ := exists_gen f
  choose d hd using B.null
  filter_upwards [transfer hS hπ hφ C (eventually_inf_principal.1 ((t.eventually_all.2 fun i _ => B.val (e i)).and
      (eventually_all.2 fun i => B.eventually_dilate_boundaryVector_eq hu ⟨ϰ, Φ i, cc i, neb i⟩))), S'.of_near (val_lin hι t r fun i => h.null (gen Λ (e i))),
    t.eventually_all.2 fun i _ => S'.of_near (E.val_map_uniform hι hφ (algebraMap (Z2 p) Λ) (d (e i)))] with y ⟨δ, eδ, k⟩ v1 v2 o α
  obtain ⟨k1, k2⟩ := k o
  simp only [k2, mul_smul, ← Finset.smul_sum, map_sum, a.map_smul, v1]
  refine congrArg _ ((relation (.proj α ∘ₗ .proj y.1 ∘ₗ B.T) (t := t) (g := fun i k => inc ((e i).1 k)) (b := fun i => ι (r i))
    fun x => ?_).trans (Finset.sum_congr rfl fun i hi => ?_))
  · rw [← eq, sum_gen]; simp only [map_sum, map_mul, hz, Algebra.smul_def, mul_comm]
  rw [h, v2 i hi _ _ ((hd _).1.choose_spec α), ← eδ, show ι.comp (algebraMap (Z2 p) Λ) = (algebraMap ℂ_[p] C).comp inc from RingHom.ext hz,
    val_field isPoint_inc, k1 i hi, Algebra.smul_def, mul_comm]
  rfl

end Ext

def vectors (hS : S.IsUniv) (hu : IsScalars F 𝒱 u) (B : ∀ s, Base F 𝒱 S u s) : Vectors F 𝒱 where
  u := u
  isScalars := hu
  a S' Λ _ _ _ _ _ s := (exists_ext Λ (B s) (hS.exists_hom S').choose_spec.1 hS).choose
  isVectors S' Λ _ _ _ _ _ _ :=
    have k := (hS.exists_hom S').choose_spec
    have h s := (exists_ext Λ (B s) k.1 hS).choose_spec
    ⟨fun s => (h s).null, fun s => (h s).act hS k.2, fun s => (h s).unit hS, fun s => (h s).value hS k.2 hu⟩
  map S₁ S₂ φ hφ e Λ Λ' _ _ _ _ _ _ _ _ _ _ j _ hj s := by
    have k := (hS.exists_hom S₁).choose_spec
    have l := (hS.exists_hom S₂).choose_spec
    refine (exists_ext Λ (B s) k.1 hS).choose_spec.map (exists_ext Λ' (B s) l.1 hS).choose_spec hφ (DFunLike.ext _ _ fun g => ?_) j (RingHom.ext hj)
    obtain ⟨z, hz, rfl⟩ := hS.exists_unit g
    rw [l.2 z hz, ← e z hz, ← k.2 z hz]; rfl

end ArtinSoluble.L.Vec.CoefficientExtension₂
