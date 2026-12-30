import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspCharacter
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Determinant
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Set Function Polynomial
open scoped Pointwise

namespace Cusp

theorem exists_hasDeterminant_of_hyperplane {k V S : Type} [Field k] [AddCommGroup V] [Module k V]
    {W : Submodule k V} {F : V → V} (hF : MapsTo F W W) {res : V → S → k} (hres : IsLinearMap k res)
    {σ : S → S} {q : k} (hq : q ≠ 0) (hc : ∀ x ∈ W, res (F x) = q • fun s => res x (σ s))
    (l : (S → k) →ₗ[k] k) (hl : l 1 ≠ 0) (him : ∀ u, u ∈ res '' W ↔ l u = 0) {P C : k[X]}
    (hP : HasDeterminant {x | x ∈ W ∧ res x = 0} F P)
    (hC : HasDeterminant univ (fun (u : S → k) s => u (σ s)) C) :
    ∃ Q, HasDeterminant (W : Set V) F Q ∧ Q * (1 - q • X) = P * C.comp (q • X) := by
  have hinv (u : S → k) : (l fun s => u (σ s)) = l u := by
    obtain ⟨x, hx, hu⟩ := (him (u - (l u / l 1) • 1)).2 (by simp [hl])
    have : l (q • ((fun s => u (σ s)) - (l u / l 1) • 1)) = 0 :=
      (him _).1 ⟨F x, hF hx, by rw [hc x hx, hu]; rfl⟩
    simpa [hq, hl, sub_eq_zero] using this
  have hmul : IsLinearMap k fun x : k => q * x := (LinearMap.mulLeft k q).isLinear
  obtain ⟨Q₁, Q₂, h₁, h₂, he⟩ := (hC.smul q).exists_ker_image
    (q • LinearMap.funLeft k k σ).isLinear hmul l.isLinear fun u _ => by simp [hinv]
  rw [image_univ_of_surjective fun x => ⟨(x / l 1) • 1, by simp [hl]⟩] at h₂
  rw [show {u | u ∈ univ ∧ l u = 0} = res '' W from Set.ext fun u => by rw [him]; simp] at h₁
  exact ⟨_, .of_ker_of_image W hF hres hc hP h₁,
    by rw [he, h₂.unique (.scalar q) hmul, mul_assoc]⟩

variable {K : Type} [Field K] {X : Extension K} (p : Presentation X) (Y : X.Level) {ℓ : ℕ}
  [Fact ℓ.Prime] {ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ} {x y : X.Δ}

def cover : OpenSubgroup X.Δ := Y.R.comap X.Δ.subtype continuous_subtype_val

def cusp (x : X.Δ) : Set (Subgroup X.E) :=
  {J | ∃ d ∈ Y.R, d ∈ X.Δ ∧ J = MulAut.conj d • procyclicClosure x}

theorem cusps_eq : Y.cusps = cusp Y '' loops p.c := by
  rw [Extension.Level.cusps, cuspGroups_eq p, image_image]
  rfl

theorem procyclicClosure_conjNormal (e : X.E) (x : X.Δ) :
    procyclicClosure (MulAut.conjNormal e x) = MulAut.conj e • procyclicClosure x := by
  refine SetLike.coe_injective (Eq.trans ?_
    (((Homeomorph.mulLeft e).trans (.mulRight e⁻¹)).image_closure (Subgroup.zpowers x.1)).symm)
  exact congrArg (fun H : Subgroup X.E => closure (H : Set X.E))
    ((MulAut.conj e).toMonoidHom.map_zpowers x).symm

theorem cusp_conjNormal (r : Y.R) (x : X.Δ) :
    cusp Y (MulAut.conjNormal r.1 x) = MulAut.conj r.1 • cusp Y x := by
  rw [cusp, procyclicClosure_conjNormal]
  refine Set.ext fun J => ⟨?_, ?_⟩
  · rintro ⟨d, hd, hΔ, rfl⟩
    exact ⟨_, ⟨r.1⁻¹ * d * r, mul_mem (mul_mem (inv_mem r.2) hd) r.2,
      X.proj.normal_ker.conj_mem' d hΔ r, rfl⟩, by simp [mul_smul]⟩
  · rintro ⟨_, ⟨d, hd, hΔ, rfl⟩, rfl⟩
    exact ⟨r * d * r.1⁻¹, mul_mem (mul_mem r.2 hd) (inv_mem r.2),
      X.proj.normal_ker.conj_mem d hΔ r, by simp [mul_smul]⟩

theorem cusp_conj {u : X.Δ} (hu : u.1 ∈ Y.R) (x : X.Δ) : cusp Y (u * x * u⁻¹) = cusp Y x := by
  rw [cusp, show procyclicClosure (u * x * u⁻¹) = _ from procyclicClosure_conjNormal u.1 x]
  refine Set.ext fun J => ⟨?_, ?_⟩ <;> rintro ⟨d, hd, hΔ, rfl⟩
  · exact ⟨d * u, mul_mem hd hu, mul_mem hΔ u.2, by simp [mul_smul]⟩
  · exact ⟨d * u.1⁻¹, mul_mem hd (inv_mem hu), mul_mem hΔ (inv_mem u.2), by simp [mul_smul]⟩

def cuspAt (i : Fin p.n) (s : X.Δ ⧸ (cover Y).toSubgroup) : Y.cusps :=
  ⟨cusp Y (s.out⁻¹ * p.c i * s.out), (cusps_eq p Y).ge ⟨_, ⟨_, _, rfl⟩, rfl⟩⟩

theorem cuspAt_mk (i : Fin p.n) (d : X.Δ) : (cuspAt p Y i d).1 = cusp Y (d⁻¹ * p.c i * d) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (cover Y).toSubgroup d
  refine (cusp_conj Y u.2 _).symm.trans (congrArg _ ?_)
  rw [hu]
  group

theorem cuspAt_smul (i : Fin p.n) (s : X.Δ ⧸ (cover Y).toSubgroup) :
    cuspAt p Y i (p.c i • s) = cuspAt p Y i s := by
  induction s using QuotientGroup.induction_on
  exact Subtype.ext (by simp [cuspAt_mk, mul_assoc])

theorem exists_cuspAt (C : Y.cusps) : ∃ (i : Fin p.n) (d : X.Δ), cuspAt p Y i d = C := by
  obtain ⟨_, ⟨i, d, rfl⟩, h⟩ := (cusps_eq p Y).le C.2
  exact ⟨i, d, Subtype.ext ((cuspAt_mk p Y i d).trans h)⟩

include p in
theorem finite_cusps : Finite Y.cusps :=
  .of_surjective (uncurry (cuspAt p Y)) fun C =>
    let ⟨i, d, h⟩ := exists_cuspAt p Y C
    ⟨(i, d), h⟩

variable {p Y} in
theorem IsAdditiveOn.eq_of_cusp_eq {ψ : X.Δ → ℚ_[ℓ]} (hψ : IsAdditiveOn (cover Y).toSubgroup ψ)
    (hx : x ∈ loops p.c) (hy : y ∈ loops p.c) (h : cusp Y x = cusp Y y) : ψ x = ψ y := by
  obtain ⟨u, hu, hΔ, he⟩ : procyclicClosure x ∈ cusp Y y := h.le ⟨1, one_mem _, one_mem _, by simp⟩
  rw [← procyclicClosure_conjNormal] at he
  obtain ⟨t, ht⟩ := (mem_procyclicClosure ℓ).1 (he.le (Layers.Cusps.mem_closure_zpowers _))
  obtain rfl := (ht.hasExponent (conj_mem_loops hy ⟨u, hΔ⟩)).unique p.isPresentation p.hyperbolic
    (hasExponent_one hx)
  rw [ht.apply hψ.1, PadicInt.coe_one, one_mul]
  exact hψ.map_conj (u := ⟨u, hΔ⟩) hu y

variable {p Y} in
theorem exists_isPower_conjNormal (hX : X.IsHyperbolic) (hε : p.ActsOnCusps ℓ ε) (r : Y.R)
    (hx : x ∈ loops p.c) : ∃ y ∈ loops p.c, cusp Y y = MulAut.conj r.1 • cusp Y x ∧
      IsPower (MulAut.conjNormal r.1 x) y (ε (X.proj r)).val := by
  obtain ⟨y, hy, h⟩ : ∃ y ∈ loops p.c, IsPower (MulAut.conjNormal r.1 x) y (ε (X.proj r)).val := by
    obtain ⟨i, d, rfl⟩ := hx
    obtain ⟨j, e, h⟩ := hε r i
    refine ⟨_, conj_mem_loops (conj_mem_loops (mem_loops j) e) (MulAut.conjNormal r.1 d)⁻¹, ?_⟩
    simpa only [map_mul, map_inv, inv_inv] using
      ((isPower_coe (z := MulAut.conjNormal r.1 (p.c i))).1 h).conj (MulAut.conjNormal r.1 d)⁻¹
  have : procyclicClosure (MulAut.conjNormal r.1 x) = procyclicClosure y := by
    refine Layers.Cusps.cuspGroup_eq_of_le hX ?_ ((cuspGroups_eq p).ge ⟨y, hy, rfl⟩)
      (Layers.Cusps.closure_zpowers_le isClosed_closure ((mem_procyclicClosure ℓ).2 ⟨_, h⟩))
    rw [procyclicClosure_conjNormal]
    exact hX.conj_mem_cuspGroups ((cuspGroups_eq p).ge ⟨x, hx, rfl⟩) r
  exact ⟨y, hy, by rw [← cusp_conjNormal, cusp, cusp, this], h⟩

theorem cuspFactor_eq [Finite Y.cusps] (r : Y.R) {σ : Y.cusps → Y.cusps}
    (hσ : ∀ C, (σ C).1 = MulAut.conj r.1 • C.1) (T : Polynomial ℚ_[ℓ]) : Y.cuspFactor r T =
      Polynomial.comp (∏ᶠ O ∈ range fun C => range fun i : ℕ => σ^[i] C, (1 - .X ^ O.ncard)) T := by
  have hi (i : ℕ) (C) : (σ^[i] C).1 = MulAut.conj (r.1 ^ i) • C.1 := by
    rw [Semiconj.iterate_right (gb := (MulAut.conj r.1 • ·)) hσ i C, smul_iterate, map_pow]
  have : (fun C => range fun i : ℕ => MulAut.conj (r.1 ^ i) • C) '' Y.cusps =
      image Subtype.val '' range fun C => range fun i : ℕ => σ^[i] C := by
    rw [image_eq_range]
    simp only [← range_comp, comp_def, hi]
  rw [Extension.Level.cuspFactor, this,
    finprod_mem_image Subtype.val_injective.image_injective.injOn]
  refine Eq.trans ?_ ((compRingHom T).toMonoidHom.map_finprod_mem _ (toFinite _)).symm
  exact finprod_mem_congr rfl fun O _ => by simp [ncard_image_of_injective _ Subtype.val_injective]

variable (ℓ) in
def cohomology : Submodule ℚ_[ℓ] (Y.proj.ker → ℚ_[ℓ]) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x y => by simp [hf.2, hg.2, add_add_add_comm]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x y => by simp [hf.2, mul_add]⟩

variable {Y}

def inclusion (x : Y.proj.ker) : X.Δ := ⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩

section extend
variable {m : ℤ} (hm : ∀ x : X.Δ, x ^ m ∈ (cover Y).toSubgroup) {f : Y.proj.ker → ℚ_[ℓ]}

def extension (f : Y.proj.ker → ℚ_[ℓ]) (x : X.Δ) : ℚ_[ℓ] :=
  f ⟨⟨(x ^ m).1, hm x⟩, (Y.mem_ker_proj _).2 (x ^ m).2⟩ / m

theorem isAdditiveOn_extension (hf : f ∈ cohomology Y ℓ) :
    IsAdditiveOn (cover Y).toSubgroup (extension hm f) :=
  isAdditiveOn_extend hm (φ := fun u => f ⟨⟨u.1.1, u.2⟩, (Y.mem_ker_proj _).2 u.1.2⟩)
    (hf.1.comp (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _))
    fun _ _ => by rw [← hf.2]; rfl

theorem extension_conjNormal (r : Y.R) (x : X.Δ) : extension hm (fun y => f (MulAut.conjNormal r y)) x =
    extension hm f (MulAut.conjNormal r.1 x) :=
  congrArg (f · / (m : ℚ_[ℓ])) (Subtype.ext (Subtype.ext (conj_zpow (a := r.1) (b := x.1)).symm))

variable (h0 : (m : ℚ_[ℓ]) ≠ 0)
include h0

theorem exists_extension_eq {ψ : X.Δ → ℚ_[ℓ]} (hψ : IsAdditiveOn (cover Y).toSubgroup ψ) :
    ∃ f ∈ cohomology Y ℓ, extension hm f = ψ :=
  ⟨fun x => ψ (inclusion x),
    ⟨hψ.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
      fun x y => hψ.map_mul (inclusion x) x.1.2 (inclusion y) y.1.2⟩,
    funext fun x => (div_eq_iff h0).2 ((hψ.map_zpow x m).trans (mul_comm _ _))⟩

theorem mem_H1_iff : f ∈ Y.H1 ℓ ↔ f ∈ cohomology Y ℓ ∧ ∀ x ∈ loops p.c, extension hm f x = 0 := by
  refine ⟨fun hf => ⟨⟨hf.1, hf.2.1⟩, fun x hx => ?_⟩, fun ⟨hf, h⟩ => ⟨hf.1, hf.2, fun x hx => ?_⟩⟩
  · rw [extension, hf.2.2 _ ((mem_cuspidal ℓ p).2 ⟨x, hx, m, subset_closure ⟨m, rfl⟩⟩), zero_div]
  · obtain ⟨y, hy, t, ht⟩ := (mem_cuspidal ℓ p (z := inclusion x)).1 hx
    have : f (x ^ m) / m = _ := ht.apply (isAdditiveOn_extension hm hf).1
    rwa [h y hy, mul_zero, map_zpow_of_map_mul hf.2, mul_div_cancel_left₀ _ h0] at this

end extend

theorem hasDeterminant_H1 (V : Y.Layer ℓ) (r : Y.R) :
    HasDeterminant (Y.H1 ℓ : Set (Y.proj.ker → ℚ_[ℓ])) (fun f x => f (MulAut.conjNormal r x))
      (V.ρ (Y.proj r)).val.charpolyRev := by
  refine ⟨V.N, (Y.H1 ℓ).subtype ∘ V.basis, (V.ρ (Y.proj r)).val.transpose,
    V.basis.linearIndependent.map' _ (Y.H1 ℓ).ker_subtype, ?_, fun j => funext fun x => ?_,
    HasDeterminant.charpolyRev_transpose _⟩
  · rw [range_comp, Submodule.span_image, V.basis.span_eq, Submodule.map_subtype_top]
  · simpa [Matrix.mulVec, dotProduct] using congrFun (V.conj r x) j

end Cusp

open Cusp in
theorem cuspSequence : CuspSequence := by
  intro K _ _ X hX p ℓ _ ε hn hε Y V r
  have hfin := finite_cusps p Y
  let _ := Fintype.ofFinite (X.Δ ⧸ (cover Y).toSubgroup)
  obtain ⟨m, h0, hm⟩ := exists_forall_zpow_mem (ℓ := ℓ) (cover Y).toSubgroup
  choose loop hloop hcusp using fun C : Y.cusps => (cusps_eq p Y).le C.2
  choose y hy hyC hpow using fun C => exists_isPower_conjNormal hX hε r (hloop C)
  let σ (C : Y.cusps) : Y.cusps := ⟨cusp Y (y C), (cusps_eq p Y).ge ⟨_, hy C, rfl⟩⟩
  have hσ (C) : (σ C).1 = MulAut.conj r.1 • C.1 := (hyC C).trans (by rw [hcusp])
  have hinj : Injective σ := fun C D h =>
    Subtype.ext (smul_left_cancel (MulAut.conj r.1) (by rw [← hσ, h, hσ]))
  let res (f : Y.proj.ker → ℚ_[ℓ]) (C : Y.cusps) := extension hm f (loop C)
  have hres {f} (hf : f ∈ cohomology Y ℓ) {x} (hx : x ∈ loops p.c) (C : Y.cusps)
      (h : C.1 = cusp Y x) : res f C = extension hm f x :=
    (isAdditiveOn_extension hm hf).eq_of_cusp_eq (hloop C) hx ((hcusp C).trans h)
  obtain ⟨l, hl⟩ : ∃ l : (Y.cusps → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ u, l u = ∑ i, ∑ s, u (cuspAt p Y i s) :=
    ⟨∑ i, ∑ s, .proj (cuspAt p Y i s), by simp⟩
  have hker : {f | f ∈ cohomology Y ℓ ∧ res f = 0} = Y.H1 ℓ := Set.ext fun f => by
    refine (and_congr_right fun hf => ⟨fun h x hx => ?_, fun h => ?_⟩).trans (mem_H1_iff p hm h0).symm
    · exact (hres hf hx ⟨_, (cusps_eq p Y).ge ⟨x, hx, rfl⟩⟩ rfl).symm.trans (congrFun h _)
    · exact funext fun C => h _ (hloop C)
  have him (u) : u ∈ res '' cohomology Y ℓ ↔ l u = 0 := by
    rw [hl]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨f, hf, rfl⟩
      simp only [fun i s => hres hf ⟨_, _, rfl⟩ (cuspAt p Y i s) rfl]
      exact (isAdditiveOn_extension hm hf).sum_loops p.isPresentation.1
    · obtain ⟨ψ, hψ, hv⟩ := exists_isAdditiveOn p.isPresentation (U := (cover Y).toSubgroup)
        (cover Y).isOpen (fun i s => u (cuspAt p Y i s)) (fun i s => by rw [cuspAt_smul]) h
      obtain ⟨f, hf, rfl⟩ := exists_extension_eq hm h0 hψ
      refine ⟨f, hf, funext fun C => ?_⟩
      obtain ⟨i, d, rfl⟩ := exists_cuspAt p Y C
      exact (hres hf ⟨i, d, rfl⟩ _ (cuspAt_mk p Y i d)).trans (hv i d)
  rw [cuspFactor_eq Y r hσ]
  refine ⟨hfin, exists_hasDeterminant_of_hyperplane (W := cohomology Y ℓ) (res := res)
    (fun f hf => ⟨?_, fun x y => by simp only [map_mul, hf.2]⟩)
    ⟨fun _ _ => funext fun _ => add_div _ _ _, fun _ _ => funext fun _ => mul_div_assoc _ _ _⟩
    (by simp) (fun f hf => funext fun C => ?_) l (by simp [hl, hn]) him
    (hker ▸ hasDeterminant_H1 V r) (.perm σ hinj)⟩
  · exact hf.1.comp ((Layers.Existence.continuous_conjNormal Y).comp (.prodMk_right r))
  · rw [Pi.smul_apply, hres hf (hy C) (σ C) rfl]
    exact (extension_conjNormal hm r _).trans ((hpow C).apply (isAdditiveOn_extension hm hf).1)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
