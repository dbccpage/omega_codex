import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

open Matrix Topology Function

namespace ArtinSoluble.Selmer
open DiscreteCohomology Dual

variable {p : ℕ} {K : LimitField p} {S Q : Set (Place p)} {A R P ι σ : Type}

theorem uniform_right {H : Subgroup (𝔾 p)} [CompactSpace H] {T : Type} [TopologicalSpace T] [CompactSpace T] {f : H × T → P}
    (hf : IsLocallyConstant f) : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ u : H, ↑u ∈ U → ∀ a t, f (a * u, t) = f (a, t) := by
  have h := (hf.comp_continuous (f := fun x : H × H × T => (x.2.1 * x.1, x.2.2)) (by fun_prop)).prodMk
    (hf.comp_continuous continuous_snd) {x | x.1 = x.2}
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : H))
    (P := fun u (x : H × T) => f (x.1 * u, x.2) = f x) fun x _ => h.mem_nhds (by simp)
  obtain ⟨s, hs, hs'⟩ := (mem_nhds_subtype _ _ _).1 this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hs)
  exact ⟨U, fun u hu a t => hs' (interior_subset (s := s) (hU hu)) (a, t) trivial⟩

theorem smoothOn_of {f : K.toSubgroup → P} (hf : IsLocallyConstant f) (H : Subgroup (𝔾 p)) : SmoothOn H f :=
  (uniform_right (T := Unit) (hf.comp_continuous continuous_fst)).imp fun _ h a u _ _ hu => h u hu a ()

theorem smoothOn₂_of {f : K.toSubgroup → K.toSubgroup → P} (hf : IsLocallyConstant (uncurry f)) (H : Subgroup (𝔾 p)) :
    SmoothOn₂ H f := by
  obtain ⟨U, hU⟩ := uniform_right hf
  obtain ⟨V, hV⟩ := uniform_right (hf.comp_continuous continuous_swap)
  exact ⟨U ⊓ V, fun a b u v _ _ _ _ hu hv => (hU u hu.1 a _).trans (hV v hv.2 b a)⟩

variable [Fact p.Prime] [CommRing A] [CA.IsCNL A] [Fintype σ] {w : σ → Place p} {τ φ : σ → K.toSubgroup}

theorem sum_commutator [AddCommGroup P] [Module A P] [Module.Finite A P] (hK : TotallyComplex K.toSubgroup)
    (hp : (p : A) ∈ nonunits A) (hQ : IsPrimeSet K Q) (hw : IsReps K Q w) (hq : ∀ i, Marked.IsDeep ⟨w i, τ i, φ i⟩ K)
    (hu : ∀ i, (w i).I ≤ K) (ψ : ℤ_[p] →+* A) (c : σ → ℤ_[p]) (C : ℤ_[p]) (hc : ∀ i, c i * (w i).tame (τ i) = C)
    (f : K.toSubgroup → K.toSubgroup → P) (hf : IsCont A (uncurry f))
    (h2 : ∀ a b d : K.toSubgroup, f (a * b) d + f a b = ψ (eps p a) • f b d + f a (b * d))
    (h0 : ∀ v ∉ Q, (v ∉ pPlaces p ∧ Unram2 v.D v f) ∨ ∃ u : K.toSubgroup → P, IsCont A u ∧
      ∀ a b : K.toSubgroup, ↑a ∈ v.D → ↑b ∈ v.D → f a b = ψ (eps p a) • u b - u (a * b) + u a) :
    ∑ i, ψ (c i) • (f (τ i) (φ i) - f (φ i) (τ i)) = 0 := by
  refine IsCont.krull (Module.Finite.fg_top (R := A)) fun n => (Submodule.Quotient.mk_eq_zero _).1 ?_
  suffices ∀ (X : Type) [AddCommGroup X] [Module A X] (π : P →ₗ[A] X), (∀ r ∈ Ring.jacobson A ^ n, ∀ x : X, r • x = 0) →
      π (∑ i, ψ (c i) • (f (τ i) (φ i) - f (φ i) (τ i))) = 0 from
    this _ (Submodule.mkQ _) fun r hr x => Module.isTorsionBySet_quotient_ideal_smul P _ (a := ⟨r, hr⟩)
  intro X _ _ π hX
  have hT : IsTorsionKilledByPow p X := ⟨n, fun x => by
    rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]
    exact hX _ (Ideal.pow_mem_pow (IsLocalRing.ringJacobson_eq_maximalIdeal A ▸ hp) n) x⟩
  have hm : ∀ (u : ℤ_[p]) (x : X), pmul u x = ψ u • x := let _ := Module.compHom X ψ; pmul_eq_smul hT
  have hα := isTwist_twist K.toSubgroup hT
  generalize twist K.toSubgroup hT = α at hα
  have hz : (fun a b => π (f a b)) ∈ Z2 α ⊤ := ⟨smoothOn₂_of ((hf.map π).isLocallyConstant hX) _, fun a b d _ _ _ => by
    simpa only [hα.apply, hm, map_add, map_smul] using congrArg π (h2 a b d)⟩
  have := congrArg (ψ C • ·) (sum_inv hK hQ hw hα hz fun v hv => ?_)
  · simp only [Finset.smul_sum, smul_zero] at this
    rw [map_sum, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sub, ← inv_deep hα (hq i) (hu i) (Z2_anti le_top hz) rfl rfl, hm, smul_smul, ← map_mul, hc]
  rcases h0 v hv with h | ⟨u, hu, h⟩
  · refine mem_B2_of_unram (smooth_of_isOpen fun x => ?_) hT ?_ (Z2_anti le_top hz) fun a b j ha hb hj =>
      (h.2 a b j ha hb hj).imp (congrArg π) (congrArg π)
    · simp only [hα.apply, hm]
      exact ((IsCont.padic hp ψ (f := fun g : K.toSubgroup => eps p g)
        (Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val))).smul (.const x)).isLocallyConstant hX {x}
    · intro g hg x
      simp [hα.apply, hm, Place.eps_eq_one_of_mem_I h.1 hg]
  · exact ⟨fun a => π (u a), smoothOn_of ((hu.map π).isLocallyConstant hX) _, fun a b ha hb => by
      simp only [h a b ha hb, hα.apply, hm, map_add, map_sub, map_smul]⟩

variable [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι R} {h h' : K.toSubgroup → ι → R}

omit [Fact p.Prime] [CA.IsCNL A] in
theorem exists_fg_trivial (hS : IsPrimeSet K S) (hρ : ρ.IsRep A S) (hh : IsContCocycle A ρ.lin (inertiaOff K S) h) :
    ∃ N : Submodule A (ι → R), N.FG ∧ (∀ g, h g ∈ N) ∧
      ∀ v ∈ S, h ∈ trivialOn ρ.lin {v} → ∃ x ∈ N, ∀ g : K.toSubgroup, ↑g ∈ v.D → h g = ρ.lin g x - x := by
  obtain ⟨n, v, hv⟩ := hS.exists_reps
  choose! x hx using fun i (H : ∃ x, ∀ g : K.toSubgroup, g • v i = v i → h g = ρ.lin g x - x) => H
  choose N hN hm _ using fun i => hρ.cont.orbit (x i)
  obtain ⟨N₀, hN₀, hm₀, -⟩ := hh.cont
  refine ⟨N₀ ⊔ ⨆ i, N i, hN₀.sup (Submodule.fg_iSup _ hN), fun g => Submodule.mem_sup_left (hm₀ g), fun z hz H => ?_⟩
  obtain ⟨i, k, hk, rfl⟩ := hv.surj z hz
  obtain ⟨y, hy⟩ := H _ rfl
  refine ⟨_, sub_mem (Submodule.mem_sup_right (le_iSup N i (hm i ⟨k, hk⟩))) (Submodule.mem_sup_left (hm₀ ⟨k, hk⟩)),
    hh.trivial_smul (hx i ⟨_, fun g hg => hh.trivial_smul hy ⟨k, hk⟩⁻¹ g ?_⟩) ⟨k, hk⟩⟩
  simpa [Subgroup.smul_def] using hg

theorem lin_dot_tate (hp : (p : A) ∈ nonunits A) (ψ : ℤ_[p] →+* A) (g : K.toSubgroup) (x y : ι → R) :
    ψ (eps p g) • (x ⬝ᵥ y) = ρ.lin g x ⬝ᵥ (ρ.tate A).lin g y := by
  rw [MatRep.lin_apply, MatRep.lin_apply, MatRep.tate_apply, epsChar_eq hp ψ, smul_mulVec, dotProduct_smul,
    dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec, algebraMap_smul]

theorem reciprocity' (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hρ : ρ.IsRep A S)
    (hh : IsContCocycle A ρ.lin (inertiaOff K S) h) (hh' : IsContCocycle A (ρ.tate A).lin (inertiaOff K S) h')
    (hQ : IsPrimeSet K Q) (hw : IsReps K Q w) (hq : ∀ i, Marked.IsDeep ⟨w i, τ i, φ i⟩ K) (hu : ∀ i, (w i).I ≤ K)
    (htriv : ∀ v ∈ S \ Q, h ∈ trivialOn ρ.lin {v} ∨ h' ∈ trivialOn (ρ.tate A).lin {v})
    (ψ : ℤ_[p] →+* A) (c : σ → ℤ_[p]) (C : ℤ_[p]) (hc : ∀ i, c i * (w i).tame (τ i) = C) :
    ∑ i, ψ (c i) • (h (τ i) ⬝ᵥ ρ.tate A (τ i) *ᵥ h' (φ i) - h (φ i) ⬝ᵥ ρ.tate A (φ i) *ᵥ h' (τ i)) = 0 := by
  have hρ' := hρ.tate hS.pPlaces_subset
  obtain ⟨N, fg, hN, ht⟩ := exists_fg_trivial hS.toIsPrimeSet hρ hh
  obtain ⟨N', fg', hN', ht'⟩ := exists_fg_trivial hS.toIsPrimeSet hρ' hh'
  let B : (ι → R) →ₗ[A] (ι → R) →ₗ[A] R := dotProductBilin A A
  let P := Submodule.map₂ B N N'
  have : Module.Finite A P := Module.Finite.iff_fg.2 (fg.map₂ B fg')
  have hP : ∀ {x y}, x ∈ N → y ∈ N' → x ⬝ᵥ y ∈ P := Submodule.apply_mem_map₂ B
  let f : K.toSubgroup → K.toSubgroup → P := fun a b => ⟨_, hP (hN a) (sub_mem (hN' (a * b)) (hN' a))⟩
  have hf : ∀ a b, (f a b : R) = h a ⬝ᵥ (ρ.tate A).lin a (h' b) := fun a b => by simp only [f, hh'.mul, add_sub_cancel_left]
  have hd := lin_dot_tate (ρ := ρ) hρ.p_mem ψ
  have := sum_commutator hK hρ.p_mem hQ hw hq hu ψ c C hc f (.of_injective P.subtype P.subtype_injective
    ((hh.cont.comp continuous_fst).map₂ ((hh'.cont.comp continuous_mul).sub (hh'.cont.comp continuous_fst)) B))
    (fun a b d => Subtype.ext ?_) fun v hv => ?_
  · simpa [hf] using congrArg Subtype.val this
  · simp only [Submodule.coe_add, Submodule.coe_smul, hf, hd, hh.mul, hh'.mul, map_mul, Module.End.mul_apply, map_add,
      add_dotProduct, dotProduct_add]
    ring
  by_cases hvS : v ∈ S
  · refine .inr ((htriv v ⟨hvS, hv⟩).elim (fun H => ?_) fun H => ?_)
    · obtain ⟨x, hx, e⟩ := ht v hvS H
      refine ⟨fun a => ⟨_, hP hx (hN' a)⟩, .of_injective P.subtype P.subtype_injective ((IsCont.const x).map₂ hh'.cont B),
        fun a b ha _ => Subtype.ext ?_⟩
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, hf, hd, e a ha, hh'.mul, sub_dotProduct, dotProduct_add]
      ring
    · obtain ⟨y, hy, e⟩ := ht' v hvS H
      refine ⟨fun a => ⟨_, hP (neg_mem (hN a)) (add_mem (hN' a) hy)⟩,
        .of_injective P.subtype P.subtype_injective (hh.cont.neg.map₂ (hh'.cont.add (.const y)) B),
        fun a b ha hb => Subtype.ext ?_⟩
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, hf, hd, e a ha, e b hb, e (a * b) (mul_mem ha hb),
        sub_add_cancel]
      simp only [hh.mul, map_mul, Module.End.mul_apply, map_neg, map_sub, neg_dotProduct, add_dotProduct, dotProduct_sub]
      ring
  · refine .inl ⟨fun H => hvS (hS.pPlaces_subset H), fun a b j _ _ hj => ?_⟩
    have hj : j ∈ inertiaOff K S := ⟨v, hvS, hj⟩
    constructor <;> apply Subtype.ext <;> simp [hf, hh.mul, hh'.mul, hh.unr j hj, hh'.unr j hj, hρ'.unr j hj]

end ArtinSoluble.Selmer
