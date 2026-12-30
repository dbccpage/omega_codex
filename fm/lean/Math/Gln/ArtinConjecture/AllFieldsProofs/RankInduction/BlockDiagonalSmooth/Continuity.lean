import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockReduction.Splitting
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalCondition.Consequences
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Filter

variable {E U : Type} [CommRing E] [CommRing U] {T : Type} [TopologicalSpace T]

def IsContinuousModMaximalIdealPow [IsLocalRing E] (h : T → E) : Prop :=
  ∀ k, IsLocallyConstant fun g => Ideal.Quotient.mk (maximalIdeal E ^ k) (h g)

theorem isCont_iff_continuous [IsLocalRing E] {h : T → E} : IsCont E h ↔ IsContinuousModMaximalIdealPow h := by
  have top : (⊤ : Submodule E E).FG := Module.Finite.fg_top
  refine ⟨fun ⟨N, _, _, c⟩ k => (IsLocallyConstant.iff_eventually_eq _).2 fun t => (c k t).mono fun t' ht => ?_,
    fun c => ⟨⊤, top, fun _ => trivial, fun k t => ((IsLocallyConstant.iff_eventually_eq _).1 (c k) t).mono fun t' ht => ?_⟩⟩
  · rw [ringJacobson_eq_maximalIdeal] at ht
    exact Ideal.Quotient.eq.2 (by simpa [smul_eq_mul] using Submodule.smul_mono (le_refl (maximalIdeal E ^ k)) (le_top (a := N)) ht)
  · rw [ringJacobson_eq_maximalIdeal]
    simpa [smul_eq_mul] using Ideal.Quotient.eq.1 ht

section
variable [IsLocalRing E]

theorem IsContinuousModMaximalIdealPow.of_nat {ι : Type} [Finite ι] {x : ι → T → E} (c : ∀ i, IsContinuousModMaximalIdealPow (x i)) {h : T → E}
    (e : ∀ (I : Ideal E) (g g' : T), (∀ i, Ideal.Quotient.mk I (x i g) = Ideal.Quotient.mk I (x i g')) →
      Ideal.Quotient.mk I (h g) = Ideal.Quotient.mk I (h g')) : IsContinuousModMaximalIdealPow h := fun k => (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
  have : ∀ᶠ t' in nhds t, ∀ i, Ideal.Quotient.mk (maximalIdeal E ^ k) (x i t') = Ideal.Quotient.mk _ (x i t) :=
    eventually_all.2 fun i => (IsLocallyConstant.iff_eventually_eq _).1 (c i k) t
  exact this.mono fun t' ht => e _ t' t ht

theorem IsContinuousModMaximalIdealPow.const (a : E) : IsContinuousModMaximalIdealPow fun _ : T => a := fun _ => IsLocallyConstant.const _
theorem IsContinuousModMaximalIdealPow.mul {f g : T → E} (hf : IsContinuousModMaximalIdealPow f) (hg : IsContinuousModMaximalIdealPow g) : IsContinuousModMaximalIdealPow fun t => f t * g t :=
  IsContinuousModMaximalIdealPow.of_nat (x := fun i : Bool => if i then f else g) (by rintro (_ | _) <;> simpa) fun I t t' h => by
    have a := h true; have b := h false; simp at a b; simp [a, b]
theorem IsContinuousModMaximalIdealPow.add {f g : T → E} (hf : IsContinuousModMaximalIdealPow f) (hg : IsContinuousModMaximalIdealPow g) : IsContinuousModMaximalIdealPow fun t => f t + g t :=
  IsContinuousModMaximalIdealPow.of_nat (x := fun i : Bool => if i then f else g) (by rintro (_ | _) <;> simpa) fun I t t' h => by
    have a := h true; have b := h false; simp at a b; simp [a, b]
theorem IsContinuousModMaximalIdealPow.sub {f g : T → E} (hf : IsContinuousModMaximalIdealPow f) (hg : IsContinuousModMaximalIdealPow g) : IsContinuousModMaximalIdealPow fun t => f t - g t :=
  IsContinuousModMaximalIdealPow.of_nat (x := fun i : Bool => if i then f else g) (by rintro (_ | _) <;> simpa) fun I t t' h => by
    have a := h true; have b := h false; simp at a b; simp [a, b]

theorem IsContinuousModMaximalIdealPow.map [IsLocalRing U] {f : T → E} (hf : IsContinuousModMaximalIdealPow f) (φ : E →+* U) [IsLocalHom φ] : IsContinuousModMaximalIdealPow fun t => φ (f t) := fun k =>
  (IsLocallyConstant.iff_eventually_eq _).2 fun t => ((IsLocallyConstant.iff_eventually_eq _).1 (hf k) t).mono fun t' h => by
    refine Ideal.Quotient.eq.2 ?_
    have hle : (maximalIdeal E ^ k).map φ ≤ maximalIdeal U ^ k := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono (((IsLocalRing.local_hom_TFAE φ).out 1 3 :).1 ‹IsLocalHom φ›) k
    simpa [map_sub] using hle (Ideal.mem_map_of_mem φ (Ideal.Quotient.eq.1 h))
end

theorem cont_div [IsLocalRing E] [IsNoetherianRing E] [IsLocalRing U] (ρ : E →+* U) (sρ : Function.Surjective ρ) {w : E}
    (inj : ∀ e, ρ e = 0 → w * e = 0 → e = 0) {f : T → E} (h1 : IsContinuousModMaximalIdealPow fun t => w * f t) (h2 : IsContinuousModMaximalIdealPow fun t => ρ (f t)) : IsContinuousModMaximalIdealPow f := by
  let ψ : E →ₗ[E] E × (E ⧸ RingHom.ker ρ) := (LinearMap.mul E E w).prod (Submodule.mkQ _)
  have ψi : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun e he => by
    have a : w * e = 0 := congrArg Prod.fst he
    have b : (Submodule.Quotient.mk e : E ⧸ RingHom.ker ρ) = 0 := congrArg Prod.snd he
    exact inj e ((Submodule.Quotient.mk_eq_zero _).1 b) a
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal E) (LinearMap.range ψ)
  intro m
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (h1 (m + k)) t,
    (IsLocallyConstant.iff_eventually_eq _).1 (h2 (m + k)) t] with t' a b
  refine Ideal.Quotient.eq.2 ?_
  have a' : w * (f t' - f t) ∈ maximalIdeal E ^ (m + k) := by rw [mul_sub]; exact Ideal.Quotient.eq.1 a
  have b' : ρ (f t' - f t) ∈ (maximalIdeal E ^ (m + k)).map ρ := by
    rw [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective ρ sρ, map_sub]; exact Ideal.Quotient.eq.1 b
  obtain ⟨d, hd, hdρ⟩ := (Ideal.mem_map_iff_of_surjective ρ sρ).1 b'
  generalize f t' - f t = e at a' hdρ
  have M (x : E) (hx : x ∈ maximalIdeal E ^ (m + k)) (q : E →ₗ[E] E × (E ⧸ RingHom.ker ρ)) :
      q x ∈ maximalIdeal E ^ (m + k) • (⊤ : Submodule E (E × (E ⧸ RingHom.ker ρ))) := by
    rw [show q x = x • q 1 by rw [← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem_smul hx trivial
  have he : ψ e ∈ maximalIdeal E ^ (m + k) • ⊤ ⊓ LinearMap.range ψ := by
    refine ⟨?_, LinearMap.mem_range_self ψ e⟩
    have : ψ e = LinearMap.inl E E _ (w * e) + ((LinearMap.inr E E _).comp (Submodule.mkQ _)) d := by
      refine Prod.ext (by simp [ψ]) ?_
      simp only [ψ, LinearMap.prod_apply, Function.prod, LinearMap.inl_apply, LinearMap.comp_apply, LinearMap.inr_apply, Prod.mk_add_mk, zero_add]
      exact (Submodule.Quotient.eq _).2 (by rw [RingHom.mem_ker, map_sub, hdρ, sub_self])
    rw [this]
    exact add_mem (M _ a' _) (M _ hd _)
  rw [hk _ (Nat.le_add_left k m), Nat.add_sub_cancel] at he
  have := Submodule.smul_mono (le_refl (maximalIdeal E ^ m)) inf_le_right he
  rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at this
  obtain ⟨x, hx, hxe⟩ := this
  rw [← ψi hxe]
  simpa [smul_eq_mul] using hx

section tors
variable {p : ℕ} [Fact p.Prime] {I : ImagQuad p} {F : Fld I} {v : F.Prime}

theorem pow_p_mem [IsLocalRing E] (hp : (p : E) ∈ maximalIdeal E) {x : E} (hx : x - 1 ∈ maximalIdeal E) :
    ∀ a, x ^ p ^ a - 1 ∈ maximalIdeal E ^ (a + 1)
  | 0 => by simpa using hx
  | a + 1 => by
    have ih := pow_p_mem hp hx a
    rw [pow_succ (maximalIdeal E) (a + 1), pow_succ p a, pow_mul, ← mul_geom_sum]
    refine Ideal.mul_mem_mul ih ?_
    have h1 : Ideal.Quotient.mk (maximalIdeal E) (x ^ p ^ a) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (maximalIdeal E)), Ideal.Quotient.eq]; exact Ideal.pow_le_self (by omega) ih
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [map_pow] at h1 ⊢
    simp [h1, ← map_natCast (Ideal.Quotient.mk (maximalIdeal E)), Ideal.Quotient.eq_zero_iff_mem.2 hp]

theorem tors_pow [IsCNL E] {d : Dec v → E} (c : IsContinuousModMaximalIdealPow d) (one : d 1 = 1) (mul : ∀ g h, d (g * h) = d g * d h)
    (res : ∀ g, d g - 1 ∈ maximalIdeal E) (hp : (p : E) ∈ maximalIdeal E) {g : Dec v} (h : ↑g ∈ Tors v) :
    ∃ m : ℕ, m ≠ 0 ∧ d g ^ m = 1 := by
  let i : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  obtain ⟨x, rfl⟩ : ∃ x, i x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  have k : toCl v.D Set.univ (x ^ m) = 1 := by rw [map_pow, ← cl_coe]; exact e
  let f : Dec v →* E := ⟨⟨d, one⟩, mul⟩
  refine ⟨m, m0.ne', sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal E) (M := E) _ fun a => ?_)⟩
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  let f' : v.D →* E ⧸ maximalIdeal E ^ a := ((Ideal.Quotient.mk _).toMonoidHom.comp f).comp i.toMonoidHom
  have K (y : v.D) : y ∈ f'.toHomUnits.ker ↔ Ideal.Quotient.mk (maximalIdeal E ^ a) (d (i y)) = 1 :=
    ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  have := (show clKer v.D .univ ≤ f'.toHomUnits.ker from sInf_le ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_,
    Abelianization.commutator_subset_ker _, ⟨a, fun y => ?_⟩, by simp⟩) ((QuotientGroup.eq_one_iff _).1 k)
  · have := (K _).1 this
    rwa [show d (i (x ^ m)) = d (i x) ^ m from (map_pow (f.comp i.toMonoidHom) x m), map_pow] at this
  · filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 ((c a).comp_continuous i.continuous) y] with z hz
    exact (K z).2 (hz.trans ((K y).1 hy))
  · rw [K, show d (i (y ^ p ^ a)) = d (i y) ^ p ^ a from map_pow (f.comp i.toMonoidHom) y _, ← map_one (Ideal.Quotient.mk (maximalIdeal E ^ a)),
      Ideal.Quotient.eq]
    exact Ideal.pow_le_pow_right (Nat.le_succ a) (pow_p_mem hp (res _) a)

end tors
end ArtinAllFieldsProofs.BlockDiagonalPoints
