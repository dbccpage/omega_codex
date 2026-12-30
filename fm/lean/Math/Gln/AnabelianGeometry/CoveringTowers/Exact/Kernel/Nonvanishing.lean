import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Faithful
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Johnson
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Transpose
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Eichler
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Inner
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Poisson

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Characters DualModule Topology Tower.Profinite
open scoped commutatorElement

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {s : DualModule Φ}

local notation "Λ" => Iwasawa p (Layer Φ.kernel)

theorem not_dvd_of_sub_one (hg : 2 ≤ g) {x : Layer Φ.kernel} (hx : x ≠ 1) : ¬(p : Λ) ∣ Iwasawa.of p x - 1 := by
  obtain ⟨s, hs⟩ := exists_translation_ne Φ hg (inv_ne_one.2 hx)
  exact fun h => hs (by simpa only [sub_smul, one_smul, of_smul, sub_eq_zero] using smul_eq_zero_of_dvd h s)

theorem eventually_fixesPrimitives (hg : 2 ≤ g) {O : OpenSubgroup Φ.group}
    (hO : ∀ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup, johnson c s = 0) :
    ∀ᶠ a in 𝓝 1, a ∈ torelli Φ → ∀ b, Commute (act a : Module.End (ZMod p) (DualModule Φ)) (act b) →
      FixesPrimitives s ⁅a, b⁆ := by
  obtain ⟨O₁, h₁⟩ := s.isOpenIn_ker.exists_openNormal
  obtain ⟨N, hN⟩ := exists_openNormal_subset (Filter.inter_mem O.mem_nhds_one (eventually_exists_mul_mem
    (isClosed_magnusKernel Φ (derived Φ.kernel 1)) (isClosed_derived_kernel Φ 1) (O ⊓ O₁.toOpenSubgroup)))
  filter_upwards [N.toOpenSubgroup.mem_nhds_one] with a ha ht b hab t h hh v hv
  have mem (K : Subgroup Φ.group) [K.Normal] (ha : a ∈ K) : ⁅a, b⁆ ∈ K :=
    K.commutator_le_left ⊤ (Subgroup.commutator_mem_commutator ha trivial)
  have fix (t : DualModule Φ) : act ⁅a, b⁆ t = t := by simp [commutatorElement_def, hab.eq]
  obtain ⟨n, hn, hc⟩ := exists_mul_mem_magnusKernel hg (mem _ ht) fix
  obtain ⟨small, H⟩ := hN (mem N.toSubgroup ha)
  obtain ⟨m, hm, hmO, hc⟩ := H n hn hc
  lift m to derived Φ.kernel 1 using hm
  have := congrArg (· t v) (hO _ ⟨hc, O.mul_mem hmO.1 small⟩)
  simpa [johnson_mul_of_act (fun t : DualModule Φ => t.act_of_mem m.2) fix, johnson_inner, hv,
    s.mem_ker.1 (h₁ ⟨hmO.2, m.2⟩), johnson_apply_of_act fix hh, sub_eq_zero] using this

theorem exists_commuting (h : Setting ρ Φ) (O : OpenSubgroup Φ.group) :
    ∃ (S : Set Φ.group) (N : Module.End (ZMod p) (DualModule Φ)), N * N ≠ 0 ∧
      (∀ (a : Λ) t, N (a • t) = a • N t) ∧
      (∀ a ∈ S, a ∈ O ∧ a ∈ torelli Φ ∧
        ∀ b ∈ S, Commute (act a : Module.End (ZMod p) (DualModule Φ)) (act b)) ∧
      ∀ a : Λ, Iwasawa.map p (.inv _) a = a → N * scalar Φ a ∈ Submodule.span (ZMod p) (act '' S) := by
  have prime := Iwasawa.prime_p p (Layer Φ.kernel)
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  obtain ⟨N, ⟨l, v, hv⟩, H⟩ := exists_eichler h M O
  let u (a : Λ) := 1 + (2 * a) • N + (2 * a ^ 2) • (N * N)
  let S := {e | e ∈ O ∧ e ∈ torelli Φ ∧ ∃ a, M.transpose (u a) = act e}
  have mem {a : Λ} (ha : Iwasawa.map p (.inv _) a = a) :
      M.transpose (u a) ∈ Submodule.span (ZMod p) (act '' S) := by
    obtain ⟨e, he, hρ, H⟩ := H a ha
    have := M.transpose_eq_act (f := u a) H
    exact Submodule.subset_span
      ⟨e⁻¹, ⟨inv_mem he, inv_mem ((mem_torelli_iff_hom_eq_one h.liesOver).2 hρ), a, this⟩, this.symm⟩
  refine ⟨S, M.transpose ((2 * 2 : Λ) • N), fun H => ?_, fun a => M.transpose_apply_smul a _, ?_, fun a ha => ?_⟩
  · obtain ⟨f, hf⟩ := M.transpose_eq_zero_iff.1 ((M.transpose_mul _ _).trans H)
    have four := prime.not_dvd_mul (not_dvd_two h.ne_two) (not_dvd_two h.ne_two)
    exact prime.not_dvd_mul four (prime.not_dvd_mul four hv) ⟨l (f v), by
      simpa only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
        ← Nat.cast_smul_eq_nsmul Λ] using congrArg l (LinearMap.congr_fun hf v)⟩
  · refine fun e ⟨he, ht, a, ha⟩ => ⟨he, ht, fun e' ⟨_, _, b, hb⟩ => ?_⟩
    have comm {f} (hf : Commute f N) (a) : Commute f (u a) :=
      ((Commute.one_right f).add_right (hf.smul_right _)).add_right ((hf.mul_right hf).smul_right _)
    rw [← ha, ← hb, commute_iff_eq, ← M.transpose_mul, ← M.transpose_mul, (comm (comm (.refl N) a).symm b).eq]
  · have e : u a - u (-a) = a • (2 * 2 : Λ) • N := by module
    convert sub_mem (mem ha) (mem (a := -a) (by rw [map_neg, ha])) using 1
    rw [← map_sub, e]
    exact LinearMap.ext fun t => (M.transpose_apply_smul a _ t).trans (M.transpose_smul_apply a _ t).symm

theorem exists_johnson_ne_zero_of_fixed (h : Setting ρ Φ) (O : OpenSubgroup Φ.group) (hs : s ≠ 0)
    (fixed : Φ.kernel ≤ s.stabilizer) :
    ∃ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup, johnson c s ≠ 0 := by
  by_contra! hO
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  obtain ⟨O₁, h₁⟩ := exists_openNormal_subset (s.eventually_act_eq.and (eventually_fixesPrimitives h.two_le hO))
  obtain ⟨S, N, hN, linear, hS, span⟩ := exists_commuting h O₁.toOpenSubgroup
  have right (x : Φ.kernel) {m} (hm : m ∈ derived Φ.kernel 1) : ⁅x.1, m⁆ ∈ s.ker :=
    s.act_eq_self_iff_mem_ker.1 (fixed x.2) m hm
  have left (x : Φ.kernel) {m} (hm : m ∈ derived Φ.kernel 1) : ⁅m, x.1⁆ ∈ s.ker :=
    commutatorElement_inv x.1 m ▸ inv_mem (right x hm)
  obtain ⟨y, x, hxy⟩ : ∃ y x : Φ.kernel, ⁅y.1, x.1⁆ ∉ s.ker := by
    by_contra! H
    exact hs (Characters.ext fun v => s.mem_ker.1 <| (derived_one_le_iff
      (s.isOpenIn_ker.isClosed (isClosed_derived_kernel Φ 1))).2 (fun y hy x hx => H ⟨y, hy⟩ ⟨x, hx⟩) v.2)
  have hx := not_dvd_of_sub_one h.two_le (x := Layer.mk _ x) fun H => hxy (right y (Layer.mk_eq_one_iff.1 H))
  have hy := not_dvd_of_sub_one h.two_le (x := Layer.mk _ y) fun H => hxy (left x (Layer.mk_eq_one_iff.1 H))
  have e₁ (q : Φ.kernel) : act q.1 = scalar Φ (Iwasawa.of p (Layer.mk _ q)⁻¹) :=
    (translation_mk Φ q).symm.trans (LinearMap.ext (translation_eq_smul _))
  have e₂ (q : Φ.kernel) : act q.1⁻¹ = scalar Φ (Iwasawa.of p (Layer.mk _ q)) := by
    rw [← Subgroup.coe_inv, e₁, map_inv (Layer.mk Φ.kernel), inv_inv]
  have symm (q : Φ.kernel) : N * (act q.1 + act q.1⁻¹) ∈ Submodule.span (ZMod p) (act '' S) := by
    rw [e₁, e₂, ← map_add]
    exact span _ (by rw [map_add, map_inv_of, map_inv_of, inv_inv, add_comm])
  have key {t f} (hf : IsCupPrimitive s t f) {v} (hv : s v = 0) :=
    bracket_apply_eq_zero (Γ := s.stabilizer) (fun _ => id) (S := Subtype.val ⁻¹' S) (x := ⟨x, fixed x.2⟩)
      (y := ⟨y, fixed y.2⟩) (m := ⟨_, commutator_mem_derived y.2 x.2⟩) (N := N) rfl (mt s.mem_ker.2 hxy)
      (fun a ha b hb => (h₁ (hS a ha).1).2 (hS a ha).2.1 b ((hS a ha).2.2 b hb))
      (fun a ha q hq => by
        obtain ⟨r, hr⟩ : ∃ r : Φ.kernel, q.1 = r := by rcases hq with rfl | rfl <;> exact ⟨_, rfl⟩
        rw [hr]
        rcases ha with rfl | ha
        · have := left r (commutator_mem_derived x.2 y.2)
          exact fixesPrimitives_of_apply_eq_zero (m := ⟨_, s.isOpenIn_ker.le this⟩) (s.mem_ker.1 this)
        · refine (h₁ (hS a ha).1).2 (hS a ha).2.1 r (LinearMap.ext fun t => ?_)
          simp [e₁, act_smul, mem_torelli.1 (hS a ha).2.1])
      (by
        rw [← Set.image_image act Subtype.val,
          Set.image_preimage_eq_of_subset fun a ha => ⟨⟨a, (h₁ (hS a ha).1).1⟩, rfl⟩]
        exact Set.insert_subset (by simpa using span 1) (Set.pair_subset (symm x) (symm y))) hf hv
  refine hN (LinearMap.ext fun t => Characters.ext fun v => ?_)
  have prime := Iwasawa.prime_p p (Layer Φ.kernel)
  obtain ⟨t, rfl⟩ := M.smul_surjective (prime.not_dvd_mul hx
    (prime.not_dvd_mul (not_dvd_of_sub_inv h.ne_two hx) (not_dvd_of_sub_inv h.ne_two hy))) t
  obtain ⟨f, hf⟩ := exists_isCupPrimitive s t
  have := key hf (v := MulAut.conjNormal x.1 v * v⁻¹) (s.mem_ker.1 (right x v.2))
  rw [Characters.map_mul, Characters.map_inv, ← sub_eq_add_neg, ← of_sub_one_smul_apply] at this
  refine (DFunLike.congr_fun ?_ v).trans this
  simp only [e₁, e₂, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, scalar_apply, linear]
  module

theorem exists_johnson_ne_zero (h : Setting ρ Φ) (O : OpenSubgroup Φ.group) (hs : s ≠ 0) :
    ∃ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup, johnson c s ≠ 0 := by
  obtain ⟨a, ha, fixed⟩ := exists_smul_fixed hs
  obtain ⟨c, hc, H⟩ := exists_johnson_ne_zero_of_fixed h O ha fun x hx => by
    simpa using fixed (Layer.mk _ ⟨x, hx⟩)
  exact ⟨c, hc, fun e => H (smul_mem_of_translation (A := LinearMap.ker (johnson c))
    (fun x => by simp [johnson_translation_left hc.1, e]) a)⟩

theorem infinite_range_johnson (hg : 2 ≤ g) {c : Φ.group} (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1))
    (hs : johnson c s ≠ 0) : (Set.range (johnson c s)).Infinite := fun H => hs <| LinearMap.ext fun t => by
  obtain ⟨M⟩ := nonempty_model Φ hg
  obtain ⟨N, hN⟩ := exists_openNormal_translation_eq Φ (H.insert s)
  obtain ⟨x, mem, hx⟩ : ∃ x ∈ N, x ≠ 1 := by
    have := IsFree.isMulTorsionFree p (Layer Φ.kernel)
    let i : Fin M.complex.rank := ⟨0, M.complex.rank_pos⟩
    refine ⟨_, N.toSubgroup.pow_index_mem (M.complex.basis i), fun e => not_dvd_param M.complex i ?_⟩
    simp [Crowell.param, (pow_eq_one_iff_left Subgroup.index_ne_zero_of_finite).1 e]
  obtain ⟨t, rfl⟩ := M.smul_surjective (not_dvd_of_sub_one hg (inv_ne_one.2 hx)) t
  have := johnson_translation hc x s t
  rw [hN x mem s (.inl rfl), hN x mem _ (.inr ⟨t, rfl⟩)] at this
  simp [sub_smul, of_smul, this]

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
