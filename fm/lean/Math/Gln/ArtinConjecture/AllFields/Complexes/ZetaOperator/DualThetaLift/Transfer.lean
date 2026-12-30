import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.LatticeCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Lattice
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Transfer
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift.PullbackLattices
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p q n N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {a a' : GA K (n + 1)} {y y' : Mat K n (n + 1)}
  {b : GA K n}
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)

theorem carries (h : Begins S a (y * b.val)) : Carries S n y b a := fun v hv i j _ => by
  have := congrArg (ev v) (congrFun₂ (left h a⁻¹) i j).symm
  rw [inv_mul_cancel, ← Matrix.mul_assoc] at this
  simpa [ArtinSoluble.Z.K.Ad.ev_idem, hv, one_apply, Fin.ext_iff, apply_ite (ev v)] using this

theorem eq_zero (h : Begins S a y) {v} (hv : v ∈ S) {x : Fin n → K} (e : y.map (ev v) *ᵥ (algebraMap K _ ∘ x) = 0) : x = 0 := by
  obtain ⟨r, hr⟩ := exists_inv h
  have := congrArg (r.map (ev v)).mulVec e
  rw [mulVec_mulVec, ← Matrix.map_mul, hr, map_idem_smul, if_pos hv] at this
  simpa [funext_iff] using this

variable [Fact p.Prime] (lev : IsLev p S)
include lev

theorem stable_ends (h : Begins S a y) (F : CoordSubspace K n) : (X.Stable .univ (F, ⊥) y → F = ⊥) ∧ (X.Stable .univ (F, ⊤) y → F = ⊤) := by
  obtain ⟨u, hu, w, hw, uP, wP⟩ := EndAndLeviPositions.sides X lev
  refine ⟨fun st => F.eq_bot_iff.2 fun x hx => eq_zero h hw ?_, fun st => by_contra fun ne => ?_⟩
  · have := st w trivial _ (Submodule.subset_span ⟨x, by rwa [if_neg wP], rfl⟩)
    rwa [Tr.loc_bot, if_neg wP] at this
  · obtain ⟨φ, ne, le⟩ := F.exists_le_ker_of_lt_top (Ne.lt_top ne)
    obtain ⟨ξ, rfl⟩ := (dotProductEquiv K (Fin n)).surjective φ
    have := st u trivial _ (Submodule.subset_span ⟨ξ, by rw [if_pos uP]; exact fun x hx => le hx, rfl⟩)
    rw [Tr.loc_top, if_pos uP] at this
    exact ne (by rw [eq_zero h hu this, map_zero])

variable [Algebra ℤ_[p] R] {π : Submodule R (GA K n → W)} (nil : IsNilpotent (p : R))
include nil

theorem indicator_tm_mem_tests {f} (hf : f ∈ coef S (cong p K (n + 1)) (X.ind S π 1)) {s : List (SubspaceFlagVertex K (n + 1))} (ne : s ≠ []) (A) (x : _ ⧸ lat p _ S) :
    {z | s.map (thetaLat X S · z) = A}.indicator (tm R X f · x) ∈ schwartzTensor _ (coef S (cong p K n) π) := by
  obtain ⟨j, hj⟩ := s.exists_mem_of_ne_nil ne
  generalize hH : Set.indicator _ (tm R X f · x) = H
  have inj (z : Pt n (n + 1) K) (h : H z ≠ 0) : s.map (thetaLat X S · z) = A ∧ Into S x.out z.2 z.1 ∧ ∃ a, Begins S a z.2 := by
    obtain ⟨e, h⟩ := Set.indicator_apply_ne_zero.1 (hH ▸ h)
    obtain ⟨a, ax, ha, i, -⟩ := exists_begins_of_tm_ne_zero h
    exact ⟨e, i.congr (ax.trans (QuotientGroup.out_eq' x).symm) rfl, (exists_iff _).1 ⟨a, ha⟩⟩
  rcases eq_or_ne H 0 with rfl | nz
  · exact zero_mem _
  obtain ⟨z₀, h₀⟩ := Function.ne_iff.1 nz
  obtain ⟨b, hb⟩ := thetaLat_coset X j z₀ lev (inj z₀ h₀).2.2
  have mem (z : Pt n (n + 1) K) (h : s.map (thetaLat X S · z) = A) : b ∈ thetaLat X S j z := by
    rw [List.map_inj_left.1 (h.trans (inj z₀ h₀).1.symm) j hj, hb]; exact ⟨1, one_mem _, mul_one b⟩
  have E (y : Mat K n (n + 1)) : (fun b' => H (b', y)) = if s.map (thetaLat X S · (b, y)) = A then cut R X f b x y else 0 := funext fun b' => by
    rw [ite_apply, cut, Pi.zero_apply]
    by_cases m : b⁻¹ * b' ∈ lat p n S
    · have := fun j => thetaLat_lat X j (b, y) m
      simp only [mul_inv_cancel_left] at this
      simp only [← hH, Set.indicator_apply, Set.mem_setOf_eq, this, if_pos m]
    · rw [if_neg m, ite_self]
      exact by_contra fun h => m (by simpa using inv_mem (mem _ (inj _ h).1).2)
  obtain ⟨C, c, le, off⟩ : ∃ C, IsCompact C ∧ (∀ y ∈ C, ∃ a, Begins S a y) ∧ ∀ y ∉ C, (fun b' => H (b', y)) = 0 := by
    refine ⟨_, ((isCompact_cong (p := 1)).prod ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix).image (f := fun u : GA K (n + 1) × Mat K n (n + 1) =>
      (idem S • cols (X.emb j.g * u.1) + idem Sᶜ • (x.out.val * u.2)) * b⁻¹.val) (by fun_prop), ?_, fun y hy => funext fun b' => by_contra fun h => hy ?_⟩
    · rintro _ ⟨u, -, rfl⟩
      exact (exists_iff _).2 ⟨X.emb j.g * u.1, by simp [begins_iff, smul_smul, idem_mul]⟩
    obtain ⟨e, i, a, ha⟩ := inj _ h
    obtain ⟨⟨u, hu, bg⟩, m⟩ := mem _ e
    obtain ⟨k, hk, g, hg⟩ := exists_integral ha (X.emb j.g)
    obtain ⟨k, hk, bg⟩ : ∃ k ∈ cong 1 K (n + 1), Begins S (X.emb j.g * u * k) (y * b.val) := ⟨_, (Classical.epsilon_spec
      (p := fun k => k ∈ cong 1 K (n + 1) ∧ (bases p S (X.emb j.g) y k).Nonempty) ⟨k, hk, g, 1, one_mem _, by rwa [mul_one]⟩).1, bg⟩
    refine ⟨(u * k, idem Sᶜ • (x.out⁻¹.val * y * b.val)), ⟨mul_mem (cong_anti (one_dvd p) hu) hk, i.congr rfl (QuotientGroup.eq.2 m)⟩, ?_⟩
    dsimp only
    rw [← mul_assoc, begins_iff.1 bg, Matrix.mul_smul, Matrix.mul_assoc _ y, mul_mul', mul_inv_cancel, Units.val_one, Matrix.one_mul, smul_smul, idem_sq,
      ← add_smul, idem_add_compl, one_smul, mul_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  refine mem_schwartzTensor.2 ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro c off, Set.subset_univ _⟩, fun y => ?_⟩ <;> by_cases hy : y ∈ C
  · filter_upwards [cut_eventually lev hf nil (le y hy) b x, s.finite_toSet.eventually_all.2 fun j _ => thetaLat_eventually X j (b, y) lev (le y hy)] with y' e e'
    rw [E, E, e, List.map_congr_left e']
  · exact (c.isClosed.isOpen_compl.eventually_mem hy).mono fun y' h => (off y' h).trans (off y hy).symm
  · rw [E]; split_ifs
    exacts [cut_mem lev hf nil (le y hy) b x, zero_mem _]
  · rw [off y hy]; exact zero_mem _

theorem isTransfer {𝓘} (pr : IsProper n 𝓘) :
    X.IsTransfer (X.allow S 𝓘) (coef S (cong p K n) π) (X.high S π 1 𝓘 .univ) (.id _) id (thetaKer (R := R) X S) (thetaLat X S) := by
  have inj {f : GA K (n + 1) → W} {z} (h : thetaKer (R := R) X S f z ≠ 0) : ∃ a, Begins S a z.2 :=
    (exists_iff _).1 ((of_thetaKer_ne h).imp fun _ => And.left)
  refine ⟨X.valid_sys, X.valid_sys, fun _ _ => rfl, fun s _ => ⟨fun f hf g hg => ?_, fun r f hf => ?_⟩, fun γ₁ γ j f hf => ?_, fun j f _ z h => ?_,
    fun s _ f _ => (thetaLat_fin X lev s).imp fun _ k z h => k z (inj h), fun s ne f hf A => ?_,
    fun j f _ z h F _ => (inj h).elim fun _ h => stable_ends lev h F, fun s _ f _ null z ex => by_contra fun h => ?_⟩
  · obtain ⟨T, a, b, c⟩ := ((thetaKer_sum X hf).and ((thetaKer_sum X hg).and (thetaKer_sum X (add_mem hf hg)))).exists
    exact funext fun z => by simp only [Pi.add_apply, a, b, c, latticeCorrespondenceTerm_add, Finset.sum_add_distrib]
  · obtain ⟨T, a, b⟩ := ((thetaKer_sum X hf).and (thetaKer_sum X (Submodule.smul_mem _ r hf))).exists
    exact funext fun z => by simp only [Pi.smul_apply, a, b, latticeCorrespondenceTerm_smul, Finset.smul_sum]
  · obtain ⟨T, hT⟩ := Lat.finite hf
    have (z : Pt n (n + 1) K) : X.orientationGenerator R (X.emb γ₁) (X.emb γ) • thetaKer (R := R) X S f z =
        thetaKer (R := R) X S (fun a => f ((X.emb γ)⁻¹ * a)) (X.mv (γ₁, γ) z) := by
      rw [thetaKer_eq, thetaKer_eq, smul_finsum' _ (T.finite_toSet.subset fun x h => by obtain ⟨a, rfl, -, -, h⟩ := exists_begins_of_tm_ne_zero h; exact hT a h)]
      exact finsum_eq_of_bijective _ (MulAction.bijective (X.emb γ)) fun x => (tm_translate_eq_ori_smul lev hf _ _).symm
    exact funext fun z => (this (X.mv (γ₁, γ)⁻¹ z)).trans (by rw [← Tr.mv_mul, mul_inv_cancel, Tr.mv_one]; rfl)
  · obtain ⟨x, e⟩ := thetaLat_coset X j z lev (inj h)
    exact ⟨e ▸ X.coset_good isOpen_cong le_rfl x, fun _ _ => thetaLat_move X j z _ _⟩
  · obtain ⟨T, e⟩ := (thetaKer_sum X hf).exists
    rw [funext e, ← Finset.sum_fn, Finset.indicator_sum]
    exact sum_mem fun x _ => indicator_tm_mem_tests lev nil hf ne A x
  · obtain ⟨a, ha, h⟩ := of_thetaKer_ne h
    refine h (null a fun G sh => ?_)
    obtain ⟨F, al, st⟩ := ex G (by rwa [List.map_id])
    exact X.allows_up (F := (F, G)) (carries ha) (fun v _ => st v trivial) lev pr al

end ArtinAllFields.Zeta.DualThetaLift.PullbackLattices
