import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Generators
namespace ArtinSoluble.R.Construct
open Setting (Aux.exists_core Aux.eq_one_of_forall_mem)
open Filter Topology
variable {p : ℕ} [Fact p.Prime] (B : LimitField p) {x : 𝔾 p}

theorem N_le_of_isGalPExt {U U' : Subgroup (𝔾 p)} (hN : proPKer p B.toSubgroup ≤ U) (h : IsGalPExt p U U') : proPKer p B.toSubgroup ≤ U' := by
  obtain ⟨V, hV, hVU⟩ := exists_isGalPExt_subset (p := p) (H := B.toSubgroup) B.isOpen
    (Subgroup.isOpen_mono h.le h.isOpen) hN
  obtain ⟨L, hL, hle, hn⟩ := Aux.exists_core B (U' ⊓ B) (h.isOpen.inter B.isOpen)
  obtain ⟨a, ha⟩ := hV.pow_mem
  obtain ⟨b, hb⟩ := h.pow_mem
  refine le_trans (IsGalPExt.proPKer_le ⟨L.isOpen, hle.trans inf_le_right, hn, a + b, fun x hx => ?_⟩)
    (hle.trans inf_le_left)
  refine (hL _).2 fun g hg => ?_
  have : g * x * g⁻¹ ∈ B.toSubgroup := mul_mem (mul_mem hg hx) (inv_mem hg)
  rw [← conj_pow]
  refine ⟨?_, pow_mem this _⟩
  rw [pow_add, pow_mul]
  exact hb _ (hVU (ha _ this))

theorem map_N_of_pow {M : Type} [Monoid M] {U : LimitField p} (hN : proPKer p B.toSubgroup ≤ U) (f : U.toSubgroup →* M)
    (ho : IsOpen (f.ker : Set U.toSubgroup)) {n : ℕ} (hn : ∀ g, f g ^ p ^ n = 1) {x : U.toSubgroup}
    (hx : (x : 𝔾 p) ∈ proPKer p B.toSubgroup) : f x = 1 := by
  have : IsGalPExt p U.toSubgroup (f.ker.map U.toSubgroup.subtype) := by
    refine ⟨U.isOpen.isOpenMap_subtype_val _ ho, Subgroup.map_subtype_le _, ?_, n,
      fun h hh => ⟨⟨h, hh⟩ ^ p ^ n, (map_pow f _ _).trans (hn _), rfl⟩⟩
    rintro h hh _ ⟨u, hu, rfl⟩
    exact ⟨_, f.normal_ker.conj_mem u hu ⟨h, hh⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := N_le_of_isGalPExt B hN this hx
  exact (Subtype.ext e : y = x) ▸ hy

theorem map_N_of_le {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {U : LimitField p}
    (hN : proPKer p B.toSubgroup ≤ U) (f : U.toSubgroup →ₜ* G) {x : U.toSubgroup} (hx : (x : 𝔾 p) ∈ proPKer p B.toSubgroup) : f x = 1 := by
  refine Aux.eq_one_of_forall_mem fun O => ?_
  have hP : IsPGroup p (G ⧸ O.toSubgroup) := by
    intro a
    induction a using QuotientGroup.induction_on with | H a =>
    exact (IsFiniteZpModule.pow_mem O a).imp fun n h => (QuotientGroup.eq_one_iff (a ^ p ^ n)).2 h
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  refine (QuotientGroup.eq_one_iff (N := O.toSubgroup) _).1
    (map_N_of_pow B hN ((QuotientGroup.mk' O.toSubgroup).comp f.toMonoidHom) ?_ (n := n)
      (fun g => hn ▸ pow_card_eq_one') hx)
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact O.isOpen.preimage f.continuous

theorem eps_N (hB : ∀ g ∈ B, PadicInt.toZMod (eps p g : ℤ_[p]) = 1) (hx : x ∈ proPKer p B.toSubgroup) : eps p x = 1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have key : ∀ a : ℤ_[p], PadicInt.toZModPow n a = 1 ↔ a - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun a => by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  let e : B.toSubgroup →* ℤ_[p] := (Units.coeHom _).comp ((eps p).toMonoidHom.comp (Subgroup.subtype _))
  have he : Continuous e := Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)
  rw [Units.val_one, map_one]
  refine map_N_of_pow B (U := B) (proPKer_le B.isOpen) ((PadicInt.toZModPow n).toMonoidHom.comp e) ?_ (n := n) (fun g => ?_)
    (x := ⟨x, proPKer_le B.isOpen hx⟩) hx
  · have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    convert (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) (zpow_pos hp (-n : ℤ)).ne').preimage he using 1
    ext g
    rw [Set.mem_preimage, mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← key]
    rfl
  · show PadicInt.toZModPow n (e g) ^ p ^ n = 1
    have : (p : ℤ_[p]) ∣ e g - 1 := (PadicInt.norm_lt_one_iff_dvd _).1
      (TorusCoord.toZMod_eq_iff.1 ((hB g g.2).trans (map_one _).symm))
    rw [← map_pow, key, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ n.le_succ).trans (by simpa using dvd_sub_pow_of_dvd_sub this n)


omit [Fact p.Prime] in
theorem exists_involution (hp : Odd p) (hx : x * x ∈ B) : ∃ y, x⁻¹ * y ∈ B ∧ y * y ∈ proPKer p B.toSubgroup ∧
    ∀ C : Set (𝔾 p), IsClosed C → (∀ k : ℕ, x ^ k ∈ C) → y ∈ C := by
  have t := tendsto_ultralimit fun n => x ^ p ^ n
  refine ⟨_, B.isClosed.mem_of_tendsto (t.const_mul x⁻¹) (.of_forall fun n => ?_), mem_proPKer.2 fun U hU => ?_,
    fun C hC h => hC.mem_of_tendsto t (.of_forall fun _ => h _)⟩
  · obtain ⟨k, hk⟩ := hp.pow (n := n)
    rw [hk, pow_succ', inv_mul_cancel_left, pow_mul, pow_two]
    exact pow_mem hx k
  · obtain ⟨m, hm⟩ := hU.pow_mem
    refine (U.isClosed_of_isOpen hU.isOpen).mem_of_tendsto (t.mul t)
      (((eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← (Commute.refl x).mul_pow, pow_add, pow_mul]
    exact pow_mem (hm _ hx) _

omit [Fact p.Prime] in
theorem exists_lifts (hp : Odd p) {H : Subgroup (𝔾 p)} (hB : B ≤ H) (hn : ∀ g ∈ H, ∀ x ∈ B, g * x * g⁻¹ ∈ B)
    (h2 : ∀ x ∈ H, x * x ∈ B) {a b : 𝔾 p} (ha : a ∈ H) (hb : b ∈ H) :
    ∃ c σ, a⁻¹ * c ∈ B ∧ b⁻¹ * σ ∈ B ∧ c * c ∈ proPKer p B.toSubgroup ∧ σ * σ ∈ proPKer p B.toSubgroup ∧
      c * σ * c⁻¹ * σ⁻¹ ∈ proPKer p B.toSubgroup := by
  have cj : ∀ {g x}, g ∈ H → x ∈ proPKer p B.toSubgroup → g * x * g⁻¹ ∈ proPKer p B.toSubgroup := fun hg hx =>
    conj_mem_proPKer (fun y => ⟨fun h => by simpa [mul_assoc] using hn _ (inv_mem hg) _ h, hn _ hg y⟩) hx
  obtain ⟨c, c1, c2, -⟩ := exists_involution B hp (h2 a ha)
  obtain ⟨s, s1, s2, -⟩ := exists_involution B hp (h2 b hb)
  have hc : c ∈ H := by simpa using mul_mem ha (hB c1)
  have hs : s ∈ H := by simpa using mul_mem hb (hB s1)
  obtain ⟨z, z1, z2, z3⟩ := exists_involution B hp (h2 _ (mul_mem hc hs))
  have hz : z ∈ H := (H.mul_mem_cancel_left (inv_mem (mul_mem hc hs))).1 (hB z1)
  have σ2 : (c⁻¹ * z) * (c⁻¹ * z) ∈ proPKer p B.toSubgroup := by
    refine z3 _ ((isClosed_proPKer (p := p) (H := B.toSubgroup)).preimage
      (f := fun z => (c⁻¹ * z) * (c⁻¹ * z)) (by fun_prop)) fun k => ?_
    simp only [Set.mem_preimage, SetLike.mem_coe]
    induction k with
    | zero => simpa using inv_mem c2
    | succ k ih =>
      convert mul_mem (cj (mul_mem (inv_mem hc) (pow_mem (mul_mem hc hs) k)) (mul_mem (cj hc s2) c2)) ih using 1
      nth_rw 1 [pow_succ]
      rw [pow_succ']
      generalize (c * s) ^ k = y
      simp [mul_assoc]
  refine ⟨c, c⁻¹ * z, c1, by simpa [mul_assoc] using mul_mem s1 z1, c2, σ2, ?_⟩
  convert mul_mem (mul_mem z2 (cj (inv_mem (mul_mem (inv_mem hc) hz)) (inv_mem c2))) (inv_mem σ2) using 1
  simp [mul_assoc]

end ArtinSoluble.R.Construct
