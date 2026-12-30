import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
namespace ArtinSoluble.R.Setting
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {w : Place p} {q : D.Probe}
  {g : 𝔾 p} {x : D.W} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]

namespace PointWeights
variable {h : 𝔾 p} (j : ZMod p)
theorem wt_eq (hg : g ∈ D.K) : D.wt j g = (D.ξ j g, D.toΓ ⟨g, hg⟩) := by
  rw [wt, cl_of_mem (K := D.K.toSubgroup) hg]; rfl

theorem wt_mul (hg : g ∈ D.K) (hh : h ∈ D.K) : D.wt j (g * h) = D.wt (D.act h j) g * D.wt j h := by
  simp only [wt, D.ξ_mul hg hh, cl_mul (K := D.K.toSubgroup) hg hh, map_mul, Prod.mk_mul_mk]

theorem wt_mul_K1 (hg : g ∈ D.K) (hh : h ∈ D.K1) : D.wt j (g * h) = D.wt j g * D.wt j h := by
  rw [wt_mul j hg (D.K1_le_K hh), D.act_K1 hh]

variable (D) in
noncomputable def wtHom : D.K1.toSubgroup →* D.W × D.Γ := .mk' (fun g => D.wt j g) fun g h => wt_mul_K1 j (D.K1_le_K g.2) h.2

theorem continuous_wtHom : Continuous (wtHom D j) :=
  ((D.ξHom j).continuous.prodMk (D.toΓ.continuous.comp (continuous_inclusion D.K1_le_K))).congr
    fun g => (wt_eq j (D.K1_le_K g.2)).symm

@[simp] theorem wt_one : D.wt j 1 = 1 := (wtHom D j).map_one
theorem wt_pow (hg : g ∈ D.K1) (n : ℕ) : D.wt j (g ^ n) = D.wt j g ^ n := (wtHom D j).map_pow ⟨g, hg⟩ n
theorem wt_inv (hg : g ∈ D.K1) : D.wt j g⁻¹ = (D.wt j g)⁻¹ := (wtHom D j).map_inv ⟨g, hg⟩

theorem wt_conj (hg : g ∈ D.K) (hh : h ∈ D.K1) : D.wt j (g * h * g⁻¹) = D.wt (D.act g⁻¹ j) h := by
  have := wt_mul j hg (inv_mem hg)
  rw [wt_mul j (mul_mem hg (D.K1_le_K hh)) (inv_mem hg), wt_mul_K1 _ hg hh, mul_right_comm, ← this]; simp

theorem wt_c (hg : g ∈ D.K) : D.wt j (D.c * g * D.c⁻¹) = (D.wt (-j) g)⁻¹ := by
  rw [wt_eq _ hg, wt_eq _ (D.conj_mem_K D.c_mem_F hg)]
  exact Prod.ext (D.ξ_c j g hg) (D.toT_cK_eq_inv ⟨g, hg⟩)

theorem wt_unram (hw : w ∉ pPlaces p) (hI : g ∈ w.I) (hg : g ∈ D.K) : D.wt j g = 1 := by
  rw [wt_eq _ hg]; exact Prod.ext (D.ξ_unram j w hw g hI hg) (toTor_inertia hw hI)

theorem goodElt_iff (hg : g ∈ D.K) : D.IsNontrivialInGamma g ↔ (D.wt j g).2 ≠ 1 := by
  rw [wt_eq _ hg]; exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩

theorem sq_mem_Kω (hg : g ∈ D.K) : g ^ 2 ∈ D.Kω := D.mem_Kω.2 ⟨pow_mem hg 2, by simp [Int.units_sq]⟩
theorem pow_mem_K1 (hg : g ∈ D.K) : g ^ (2 * p) ∈ D.K1 := by rw [pow_mul]; exact D.pow_p_mem_K1 (sq_mem_Kω hg)
theorem two_p_ne_zero : 2 * p ≠ 0 := mul_ne_zero two_ne_zero (Fact.out : p.Prime).ne_zero

theorem exists_pow_mem (L : LimitField p) (g : 𝔾 p) : ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ L := by
  obtain ⟨n, h, -, h'⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  exact ⟨n, h.ne', h'⟩

theorem exists_preimage (N : Subgroup (D.W × D.Γ)) (hN : IsClosed (N : Set (D.W × D.Γ))) :
    ∃ H : Subgroup (𝔾 p), IsClosed (H : Set (𝔾 p)) ∧ UnramOutside D.K H (pPlaces p) ∧ ∀ g, g ∈ H ↔ g ∈ D.K1 ∧ D.wt j g ∈ N := by
  have hm g : g ∈ (N.comap (wtHom D j)).map D.K1.toSubgroup.subtype ↔ g ∈ D.K1 ∧ D.wt j g ∈ N :=
    ⟨by rintro ⟨g, hg, rfl⟩; exact ⟨g.2, hg⟩, fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩⟩
  exact ⟨_, isClosed_map_subtype (H := N.comap (wtHom D j)) (hN.preimage (continuous_wtHom j)),
    fun w hw g hg => (hm g).2 ⟨D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩, by rw [wt_unram j hw hg.1 hg.2]; exact one_mem _⟩, hm⟩

open IsLocalRing
theorem bracket_apply (a : D.W × D.Γ) : D.bracket X a = (D.θtw X D.Γ a.1).1 * Iwasawa.of X.Λbar a.2 := rfl
theorem coe_θtw (x : D.W) : (D.θtw X G x).1 = algebraMap X.Λbar _ (X.axis₀ (D.θ₀ x).1) := rfl

theorem θtw_sub_one [IsFiniteZpModule p G] (x : D.W) : (D.θtw X G x).1 - 1 ∈ maximalIdeal _ := by
  have := X.axis_finite.to_isIntegral.isLocalHom X.axis_injective
  have e : (D.θtw X G x).1 - 1 = algebraMap X.Λbar _ (X.axis₀ ((D.θ₀ x).1 - 1)) := by simp [coe_θtw]
  rw [e]
  refine map_nonunit _ _ (map_nonunit X.axis _ ?_)
  simp [MvPowerSeries.isUnit_iff_constantCoeff, D.constantCoeff_θ₀]

theorem of_sub_one [IsFiniteZpModule p G] (a : G) : Iwasawa.of X.Λbar a - 1 ∈ maximalIdeal _ := by
  simp [Iwasawa.isUnit_iff]

theorem residue_bracket (a : D.W × D.Γ) : residue _ (D.bracket X a) = 1 := by
  have h1 := (residue_eq_zero_iff _).2 (θtw_sub_one (X := X) (G := D.Γ) a.1)
  have h2 := (residue_eq_zero_iff _).2 (of_sub_one (X := X) a.2)
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [bracket_apply, map_mul, h1, h2]; simp

theorem bracket_sub_one (a : D.W × D.Γ) : D.bracket X a - 1 ∈ maximalIdeal _ := by
  rw [← residue_eq_zero_iff, map_sub, residue_bracket]; simp

theorem isCont_of_sub_one [IsFiniteZpModule p G] {A : Type} [CommRing A] [IsLocalRing A] [CharP A p] (χ : G →* A)
    (h : ∀ g, χ g - 1 ∈ maximalIdeal A) : IsCont A χ := by
  refine (isCont_char_iff (χ := χ.toHomUnits)).2 fun n => ?_
  obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (p := p) (J := maximalIdeal A) (χ := χ.toHomUnits) (by simp) h n
  exact mem_of_superset U.mem_nhds_one hU

theorem of_eq_one [IsFiniteZpModule p G] {A : Type} [CommRing A] [Nontrivial A] {a : G} (h : Iwasawa.of A a = 1) : a = 1 := by
  by_contra ha
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := a)) (Ne.symm ha)
  have := congrArg (Iwasawa.proj U.toOpenSubgroup) h
  rw [Iwasawa.proj_of, map_one, MonoidAlgebra.one_def] at this
  exact hU ((QuotientGroup.eq_one_iff a).1 (MonoidAlgebra.single_left_injective one_ne_zero this)) rfl
end PointWeights
open PointWeights

theorem mem_ptKer {a : D.W × D.Γ} : a ∈ D.ptKer y ↔ D.bracket X a - 1 ∈ y.asIdeal := Ideal.Quotient.eq (I := y.asIdeal)

theorem isClosed_ptKer (y : D.Pt X) : IsClosed (D.ptKer y : Set (D.W × D.Γ)) := by
  have := ((isCont_of_sub_one (D.bracket X) bracket_sub_one).sub (.const 1)).isClosed_mem y.asIdeal
  simpa [← mem_ptKer] using this

theorem pow_mem_ptKer {a : D.W × D.Γ} {n : ℕ} (hn : n ≠ 0) : a ^ n ∈ D.ptKer y ↔ a ∈ D.ptKer y := by
  refine ⟨?_, fun h => pow_mem h n⟩
  induction n using induction_on_primes generalizing a with
  | zero => exact (hn rfl).elim
  | one => simp
  | prime_mul l m hl ih =>
    intro h
    replace h := ih (right_ne_zero_of_mul hn) (pow_mul a l m ▸ h)
    rw [mem_ptKer] at h ⊢
    rw [map_pow] at h
    by_cases e : p = l
    · subst e
      exact y.2.mem_of_pow_mem p (by rwa [sub_pow_char, one_pow])
    · rw [← geom_sum_mul] at h
      refine (y.2.mem_or_mem h).resolve_left fun h => e ?_
      have := (IsLocalRing.residue_eq_zero_iff _).2 (IsLocalRing.le_maximalIdeal y.2.ne_top h)
      simp only [map_sum, map_pow, residue_bracket, one_pow, Finset.sum_const, Finset.card_range, nsmul_one] at this
      exact (Nat.prime_dvd_prime_iff_eq Fact.out hl).1 ((CharP.cast_eq_zero_iff _ p l).1 this)

theorem ptKer_mono (h : y' ≤ y) : D.ptKer y' ≤ D.ptKer y := fun _ ha => mem_ptKer.2 (h (mem_ptKer.1 ha))

theorem mem_ptKer_bot {a : D.W × D.Γ} : a ∈ D.ptKer (⊥ : D.Pt X) ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ one_mem _⟩
  have h : D.bracket X a = 1 := sub_eq_zero.1 (Ideal.mem_bot.1 (mem_ptKer.1 h))
  have hi : Function.Injective X.axis₀ := fun a b e => MvPowerSeries.ext fun n =>
    (ZMod.castHom (dvd_refl p) X.𝔽).injective (congrArg (MvPowerSeries.coeff n) (X.axis_injective e))
  have h1 : a.1 = 1 := D.θ₀_injective (Units.ext (hi (by
    simpa [bracket_apply, coe_θtw] using congrArg (Iwasawa.aug X.Λbar D.Γ) h)))
  exact Prod.ext h1 (of_eq_one (A := X.Λbar) (by simpa [bracket_apply, h1] using h))

theorem Vtw_isRep [IsFiniteZpModule p G] (π : D.GK →ₜ* G) (hS : pPlaces p ⊆ S) (hπ : ∀ g ∈ inertiaOff _ S, π g = 1) :
    (D.Vtw X π).IsRep (Iwasawa X.Λbar G) S := by
  have h := D.V_isRep (D.θtw X G) (by simp) θtw_sub_one hS
  exact ⟨h.p_mem, h.cont.twist ((isCont_of_sub_one _ of_sub_one).comp π.continuous),
    fun g hg => by simp [Vtw, h.unr g hg, hπ g hg]⟩

theorem VΓ_isRep (hS : pPlaces p ⊆ S) : (D.VΓ X).IsRep (Iwasawa X.Λbar D.Γ) S :=
  Vtw_isRep _ hS fun _ ⟨_, hw, hg⟩ => toTor_inertia (fun h => hw (hS h)) hg

theorem PointWeights.VΓ_K1 {g : D.GK} (hg : (g : 𝔾 p) ∈ D.K1) : D.VΓ X g = Matrix.diagonal fun j => D.bracket X (D.wt j g) := by
  rw [VΓ, Vtw, MatRep.twist_apply, D.V_K1 _ hg, ← Matrix.diagonal_smul]
  congr 1; funext j
  rw [wt_eq _ g.2, bracket_apply, mul_comm]; rfl

theorem NoInv.anti (h : D.NoInv y w) (hle : y' ≤ y) : D.NoInv y' w :=
  fun j => (h j).imp fun _ h => ⟨h.1, h.2.1, fun e => h.2.2 (ptKer_mono hle e)⟩

theorem MemOpenSet.anti (h : D.MemOpenSet y) (hle : y' ≤ y) : D.MemOpenSet y' :=
  ⟨h.axis.imp fun _ h e => h (ptKer_mono hle e), h.prod.imp fun _ h => ⟨h.1, fun e => h.2 (ptKer_mono hle e)⟩,
    fun w hw => (h.noInv w hw).anti hle⟩

theorem Simple.anti (h : D.Simple y q) (hle : y' ≤ y) : D.Simple y' q := fun j hj e => h j hj (ptKer_mono hle e)
theorem Harmless.anti (h : D.Harmless y w) (hle : y' ≤ y) : D.Harmless y' w := ⟨h.good, h.noInv.anti hle⟩

theorem simple_bot (q : D.Probe) : D.Simple (⊥ : D.Pt X) q :=
  fun j hj e => q.ξ_ne_one j hj (congrArg Prod.fst (mem_ptKer_bot.1 e))

theorem harmless_bot : D.Harmless (⊥ : D.Pt X) w ↔ D.Good w := by
  refine ⟨fun h => h.good, fun h => ⟨h, fun j => ?_⟩⟩
  obtain ⟨g, hD, hg⟩ := h.2
  exact ⟨g ^ (2 * p), pow_mem hD _, pow_mem_K1 hg.1, fun e =>
    (goodElt_iff j (pow_mem hg.1 _)).1 ((D.goodElt_pow hg.1 two_p_ne_zero).2 hg) (congrArg Prod.snd (mem_ptKer_bot.1 e))⟩

theorem simple_iff : D.Simple y q ↔ ∀ j, j ≠ 0 → (D.θtw X D.Γ (D.ξ j q.φ)).1 - 1 ∉ y.asIdeal := by
  simp [Simple, mem_ptKer, bracket_apply]

theorem HasDir.simple (h : D.HasDir x q) (hx : (x, 1) ∉ D.ptKer y) : D.Simple y q := by
  intro j hj e
  obtain ⟨n, hn, h⟩ := h j hj
  refine hx ((pow_mem_ptKer (Int.natAbs_ne_zero.2 hn)).1 ?_)
  have := zpow_mem e n.sign
  rw [h, Prod.pow_mk, ← zpow_mul, Int.mul_sign_self, zpow_natCast] at this
  simpa using this

theorem MemOpenSet.exists_scalar (hy : D.MemOpenSet y) (U : LimitField p) :
    ∃ z ∈ U, z ∈ D.K1 ∧ eps p z = 1 ∧ ∃ a ∉ D.ptKer y, ∀ j, D.wt j z = a := by
  obtain ⟨g, hg, ha⟩ := hy.prod
  have key (s : Finset (ZMod p)) : ∃ z ∈ D.K1, ∀ j, D.wt j z = ∏ i ∈ s, D.wt (i + j) g := by
    induction s using Finset.induction with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert i s hi ih =>
      obtain ⟨z, hz, h⟩ := ih
      obtain ⟨r, hr, rfl⟩ := D.rot_surj i
      have hr' := inv_mem (D.Kω_le_K hr)
      have h1 := D.conj_mem_K1 (D.K_le_F hr') hg
      refine ⟨_, mul_mem h1 hz, fun j => ?_⟩
      rw [wt_mul_K1 _ (D.K1_le_K h1) hz, wt_conj _ hr' hg, inv_inv, D.act_Kω hr, Finset.prod_insert hi, h]
  obtain ⟨z, hz, h⟩ := key .univ
  replace h j : D.wt j z = ∏ i, D.wt i g := (h j).trans (Equiv.prod_comp (Equiv.addRight j) fun i => D.wt i g)
  have h1 := D.conj_mem_K1 D.c_mem_F hz
  have h2 := mul_mem hz (inv_mem h1)
  obtain ⟨n, hn, hU⟩ := exists_pow_mem U (z * (D.c * z * D.c⁻¹)⁻¹)
  refine ⟨_, hU, pow_mem h2 n, by simp, ((∏ j, D.wt j g) ^ 2) ^ n, by rwa [pow_mem_ptKer hn, pow_mem_ptKer two_ne_zero], fun j => ?_⟩
  rw [wt_pow _ h2, wt_mul_K1 _ (D.K1_le_K hz) (inv_mem h1), wt_inv _ h1, wt_c _ (D.K1_le_K hz), h, h, inv_inv, sq]
end ArtinSoluble.R.Setting
