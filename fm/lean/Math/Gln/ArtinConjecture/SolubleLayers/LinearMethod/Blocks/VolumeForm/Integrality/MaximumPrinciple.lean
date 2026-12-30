import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Integrality.MultiplicativeSplitting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Integrality.Annulus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.CircleDiscRings
open Filter Topology Function Bornology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S A α : Type} [NormedCommRing R] [Algebra (Unr p) R] [cR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [cS : Coef p S] [CommRing A] {m c : ℕ}
open StrictBoundaryNorm (big principalUnits₄)
open Circ (reg regConst)

def smalls (m : ℕ) (η : Kˣ →* A) : Set A := gens η ∪ Set.range (η · ^ m - 1)

theorem smalls_map {B : Type} [CommRing B] (f : A →+* B) {η : Kˣ →* A} {ξ : Kˣ →* B} (h : ∀ x, f (η x) = ξ x) : smalls m ξ = f '' smalls m η := by
  simp only [smalls, gens_map f h, Set.image_union, ← Set.range_comp, comp_def, map_sub, map_pow, map_one, h]

structure Pt (Z : Split K) (c m : ℕ) (δ : Kˣ →ₜ* Rˣ) (η : Kˣ →* R) (t : Rˣ) : Prop where
  lev : Lev m η
  has : Z.Has δ η t.1
  bdd : ∀ᶠ O in big R, ∀ x ∈ smalls m η, t⁻¹.1 ^ (p ^ Z.e * (c + 2)) * x ∈ O

variable {δ : Kˣ →ₜ* Rˣ}

theorem Pt.near {Z : Split K} {η t} (h : Pt Z c m δ η t) : Near (c + 2) δ :=
  h.has.near_iff.2 ⟨_, t.inv_mul, h.bdd.mono fun _ h x k => h x (.inl k)⟩

theorem gal_push (h : IsGal δ) (f : R →+* S) (hf) : IsGal (push f hf δ) :=
  let ⟨χ, e⟩ := h; ⟨.comp ⟨Units.map f.toMonoidHom, Continuous.units_map _ hf⟩ χ, fun w => congrArg (Units.map f.toMonoidHom) (e w)⟩

variable (Z : Split K)

theorem eventually_pt (g : IsGal δ) (h : Near (c + 2) δ) : ∃ t, ∀ᶠ n : ℕ in atTop, Pt Z c n.factorial δ (vl δ) t := by
  have := cR.ultra
  obtain ⟨τ, h1, h2⟩ := Z.near_iff.1 h
  refine ⟨(Units.mkOfMulEqOne _ _ h1)⁻¹, ?_⟩
  filter_upwards [gal_lev g, gal_pow g (((tendsto_id.sub_const 1).const_mul (τ ^ (p ^ Z.e * (c + 2)))).norm.eventually_le_const
    (u := 1) (by simp))] with n a b
  refine ⟨a, ⟨fun _ _ => rfl, rfl⟩, (h2.and (StrictBoundaryNorm.big_ball R)).mono ?_⟩
  rintro O h _ (k | ⟨x, rfl⟩)
  exacts [h.1 _ k, h.2 _ (b x)]

variable (K) in
abbrev Fn := ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R], (Kˣ →ₜ* Rˣ) → R

structure Hyp (c : ℕ) (u : Fn K) : Prop where
  nat : ∀ (R S : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S]
    (f : R →+* S) (δ η), Spec f δ η → IsGal δ → Near c δ → f (u R δ) = u S η
  ext : ∀ A : Fam K, IsGal A.δ → Off A.δ → ∀ (B) (k : Hom A B), Near c B.δ → ∃ a, k.f a = u _ B.δ

variable {u : Fn K}

def Expands (c m : ℕ) (P : ℕ → ℤ →₀ UnitsGroupRing K) (u : Fn K) : Prop :=
  ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ η} {t : Rˣ}, Pt Z c m δ η t → Conv (ev η).toRingHom t P (u R δ)

theorem Hyp.expands (H : Hyp c u) (hm : m ≠ 0) : ∃ P, Expands Z c m P u := by
  obtain ⟨U, _, i, T, _, _, h1, h2, h3, h4, h5⟩ := exists_annulus (smalls m (gr (K := K))) (p ^ Z.e * (c + 2))
  have half (n : ℕ) (x : U) (h : ‖x‖ ≤ 1) : ‖T.1 ^ (n + 1) * x‖ ≤ 1 / 2 := by
    induction n with
    | zero => rw [zero_add, pow_one, h2]; linarith
    | succ n ih => rw [pow_succ', mul_assoc, h2]; linarith
  have sm (a) (h : a ∈ smalls m gr) : ‖i a‖ ≤ 1 / 2 := by
    obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ Z.e * (c + 2)))
    simpa only [e, ← mul_assoc, ← mul_pow, T.mul_inv, one_pow, one_mul] using half n _ (h3 a h)
  have hT : ‖T.1‖ ≤ 1 / 2 := by simpa using half 0 _ (h1 1)
  let _ := (i.comp (algebraMap (Unr p) _)).toAlgebra
  have : Coef p U := ⟨‹_›, ‹_›, fun _ => h1 _, by simpa using (sm _ (.inl (.inl rfl))).trans_lt one_half_lt_one, T, by linarith,
    fun x => (norm_mul_le ..).antisymm (by rw [h2]; gcongr)⟩
  have lev : Lev m (i.toMonoidHom.comp gr) := ⟨_, one_half_lt_one, fun x => by simpa using sm _ (.inr ⟨x, rfl⟩)⟩
  obtain ⟨Δ, gal, has⟩ := Z.exists_has lev hm (hT.trans_lt one_half_lt_one)
  have near : Near (c + 2) Δ := Pt.near ⟨lev, has, (StrictBoundaryNorm.big_ball U).mono fun O h => by
    rw [smalls_map i (η := gr) (ξ := i.toMonoidHom.comp gr) fun _ => rfl]; exact Set.forall_mem_image.2 fun a k => h _ (h3 a k)⟩
  refine (h4 (u U Δ)).imp fun P hP R _ _ cR δ η t pt => ?_
  have := cR.ultra
  have := cR.complete
  obtain ⟨O, bd, a, b, d⟩ := StrictBoundaryNorm.big_exists (pt.bdd.and ((StrictBoundaryNorm.big_char δ).and (StrictBoundaryNorm.big_of (O := (ev η).toRingHom.range)
    (isBounded_iff_forall_norm_le.2 ((pt.lev.bdd hm).imp fun _ h _ ⟨s, e⟩ => e ▸ h s)))))
  obtain ⟨F, cF, e, eT⟩ := h5 (ev η).toRingHom t O bd (pt.has.eq ▸ StrictBoundaryNorm.nil δ (Z.mem _)) (pt.has.eq ▸ sub_mem (b _ (Z.mem _)) O.one_mem)
    (fun s => d ⟨s, rfl⟩) fun s h => a _ ((smalls_map (ev η).toRingHom (ev_gr η)).ge ⟨s, h, rfl⟩)
  rw [← H.nat U R F Δ δ ⟨⟨cF, fun a => (e _).trans ((ev η).commutes a)⟩, has.map F cF pt.has (fun x => (e _).trans (ev_gr η x)) eT⟩ gal
    (StrictBoundaryNorm.near_mono near (by omega))]
  exact hP.map cF e eT

section
variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {η : Kˣ →* C}

theorem exists_discFamily_specializing (c : ℕ) (h : Lev m η) (hm : m ≠ 0) : ∃ (Δ : Kˣ →ₜ* (reg C)ˣ) (t : (Circ C)ˣ), IsGal Δ ∧
    Pt Z c m (push (reg C).subtype continuous_subtype_val Δ) (Circ.const.toMonoidHom.comp η) t ∧
    (∃ ρ : C, ρ ≠ 0 ∧ ∀ j : ℤ, (t ^ j).1 = Circ.single j (ρ ^ j)) ∧ ∃ e : reg C →+* C, IsHom p e ∧ ∀ x, e (Δ x) = η x := by
  obtain ⟨δ, -, rfl⟩ := h.gal hm
  have p1 : ‖(p : C)‖ < 1 := (inferInstance : Coef p C).norm_p
  have p0 : 0 < ‖(p : C)‖ := by rw [norm_pos_iff, ← map_natCast (algebraMap (PadicAlgCl p) C), map_ne_zero]; exact NeZero.ne _
  obtain ⟨r, r0, r1, hr, hu⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ x ∈ smalls m (vl δ), ‖x‖ ≤ r) ∧ ‖(δ Z.u).1 - 1‖ ≤ r := by
    obtain ⟨r, r1, h⟩ := h
    obtain ⟨d, hd, mx⟩ := (StrictBoundaryNorm.isCompact_prin_of_finiteDimensional (K := K)).exists_isMaxOn (f := fun x => ‖(δ x).1 - 1‖) ⟨1, one_mem _⟩ (Continuous.continuousOn (by fun_prop))
    refine ⟨_, by positivity, max_lt (max_lt p1 r1) (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (StrictBoundaryNorm.nil δ hd)), ?_, le_sup_of_le_right (mx (Z.mem _))⟩
    rintro _ ((rfl | ⟨x, k, rfl⟩) | ⟨x, rfl⟩)
    exacts [by simp, le_sup_of_le_right (mx k.1), (h x).trans (by simp)]
  obtain ⟨ρ, ρ1, hρ⟩ : ∃ ρ : C, ‖ρ‖ < 1 ∧ r ≤ ‖ρ‖ ^ (p ^ Z.e * (c + 2)) := by
    obtain ⟨n, n0, hn⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).eventually_lt_const p0)).exists
    obtain ⟨ρ, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : C) (mul_pos (NeZero.pos (p ^ Z.e * (c + 2))) n0)
    rw [← e, norm_pow] at p1 hn
    exact ⟨ρ, not_le.1 fun h => p1.not_ge (one_le_pow₀ h), (lt_of_pow_lt_pow_left₀ n (by positivity) (by rwa [← pow_mul])).le⟩
  have le := hρ.trans (pow_le_of_le_one (norm_nonneg _) ρ1.le (NeZero.ne _))
  have ρ0 := norm_pos_iff.1 (r0.trans_le le)
  obtain ⟨t, ht⟩ : ∃ t : (Circ C)ˣ, ∀ j : ℤ, (t ^ j).1 = Circ.single j (ρ ^ j) :=
    let f : Multiplicative ℤ →* Circ C := ⟨⟨fun j => Circ.single j.toAdd (ρ ^ j.toAdd), by simp⟩, by simp [Circ.single_mul, zpow_add₀ ρ0]⟩
    ⟨f.toHomUnits (.ofAdd 1), fun j => by rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl⟩
  have lev : Lev m (Circ.const.toMonoidHom.comp (vl δ)) := h.imp fun r h => ⟨h.1, fun x => by
    have := h.2 x; rwa [← Circ.norm_const, map_sub, map_pow, map_one] at this⟩
  obtain ⟨Δ, gal, has⟩ := Z.exists_has (m := m) (η := regConst.toMonoidHom.comp (vl δ)) (t := ⟨_, Circ.single_mem zero_le_one ρ⟩) lev hm
    ((Circ.norm_single ..).trans_lt ρ1)
  refine ⟨Δ, t, gal, ⟨lev, ⟨fun x h => congrArg Subtype.val (has.ker x h), (congrArg Subtype.val has.eq).trans (by simpa using (ht 1).symm)⟩,
    (StrictBoundaryNorm.big_ball _).mono fun O h => ?_⟩, ⟨ρ, ρ0, ht⟩, ?_⟩
  · rw [smalls_map Circ.const (η := vl δ) (ξ := Circ.const.toMonoidHom.comp (vl δ)) fun _ => rfl]
    refine Set.forall_mem_image.2 fun a k => h _ ?_
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, inv_zpow', ht, Circ.const_eq, Circ.single_mul, Circ.norm_single, zpow_neg, zpow_natCast,
      norm_mul, norm_inv, norm_pow]
    exact inv_mul_le_one_of_le₀ ((hr a k).trans hρ) (by positivity)
  · obtain ⟨e, ce, he, -⟩ := Circ.exists_regHom (.id C) continuous_id (z := ((δ Z.u).1 - 1) / ρ) (M := 1) fun n => by
      rw [norm_pow, norm_div]; exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (hu.trans le) (by positivity))
    have k (a) : e (regConst a) = a := (he 0 le_rfl a).trans (by simp)
    exact ⟨e, ⟨ce, fun _ => k _⟩, has.map e ce (δ' := δ) (ξ := vl δ) ⟨fun _ _ => rfl, rfl⟩ (fun _ => k _)
      ((he 1 zero_le_one ρ).trans (by simp [mul_div_cancel₀ _ ρ0]))⟩

theorem Hyp.off (H : Hyp c u) {P} (hP : Expands Z c m P u) (h : Lev m η) (hm : m ≠ 0) {x} (hx : Z.ℓ x = 1)
    (ne : ∀ n : Emb p K → ℤ, η x ∉ ({algebraMap _ C (mono n x), algebraMap _ C (mono n x * absK x)} : Set C)) {j : ℤ} (hj : j < 0) :
    Tendsto (fun n => ev η (P n j)) atTop (𝓝 0) := by
  obtain ⟨Δ, t, gal, pt, ⟨ρ, ρ0, ht⟩, -⟩ := exists_discFamily_specializing Z c h hm
  have av (κ : Kˣ → PadicAlgCl p) (h : η x ≠ algebraMap _ C (κ x)) : Avoids Δ κ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨x, ?_⟩) ((sub_ne_zero.2 h).isUnit.map regConst)
    rw [map_sub]; exact congrArg (· - _) (Subtype.ext (pt.has.ker x hx))
  obtain ⟨a, ha⟩ := H.ext ⟨Δ⟩ gal ⟨fun n _ => av _ fun e => ne n (.inl e), fun n _ => av _ fun e => ne n (.inr e)⟩
    ⟨push (reg C).subtype continuous_subtype_val Δ⟩ ⟨(reg C).subtype, continuous_subtype_val, fun _ => rfl, fun _ => rfl⟩ (StrictBoundaryNorm.near_mono pt.near (by omega))
  have := (((Circ.continuous_coeff j).tendsto' _ 0 ((congrArg (Circ.coeff j) ha.symm).trans (a.2 j hj))).comp (hP pt).1).const_mul (ρ ^ j)⁻¹
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  have e (s) : (ev (Circ.const.toMonoidHom.comp η)).toRingHom s = Circ.single 0 (ev η s) := (map_ev Circ.const (fun _ => rfl) (fun _ => rfl) s).symm
  simp only [comp_apply, map_finsuppSum, ht, e, Circ.single_mul, Circ.coeff_single, add_zero]
  rw [Finsupp.sum_eq_single j (fun _ _ h => if_neg h) (by simp), if_pos rfl, inv_mul_cancel_left₀ (zpow_ne_zero _ ρ0)]

variable {l : Filter α} {s : α → UnitsGroupRing K} (h0 : ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ), IsGal δ → Near (c + 2) δ →
  Tendsto (fun a => ev (vl δ) (s a)) l (𝓝 0))

include Z h0 in
theorem maximum (h : Lev m η) (hm : m ≠ 0) : Tendsto (fun a => ev η (s a)) l (𝓝 0) := by
  obtain ⟨Δ, t, gal, pt, -, e, h1, h2⟩ := exists_discFamily_specializing Z c h hm
  have : Tendsto (fun a => ev (vl Δ) (s a)) l (𝓝 0) := tendsto_subtype_rng.2 ((h0 _ _ (gal_push gal _ _) pt.near).congr fun a =>
    (map_ev (reg C).subtype (fun _ => rfl) (fun _ => rfl) _).symm)
  exact ((h1.cont.tendsto' 0 0 e.map_zero).comp this).congr fun a => map_ev e h1.comm h2 _
end

theorem Hyp.finite (H : Hyp c u) {P} (hP : Expands Z c m P u) (hm : m ≠ 0) {j : ℤ} (hj : j < 0) (i : ℕ) (ξ : Kˣ →* ℂ_[p])
    (h : ∀ x, ξ x ^ (m * p ^ i) = 1) : Tendsto (fun n => ev ξ (P n j)) atTop (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
  obtain ⟨v, x, n, n0, hx, hv⟩ := Z.exists_val
  obtain ⟨r, r0, r1, hr⟩ := Pow.exists_of_pow p ℂ_[p] i one_pos
  have ct := (Set.countable_iUnion fun n : Emb p K → ℤ => (Set.toFinite {algebraMap _ ℂ_[p] (mono n x), algebraMap _ ℂ_[p] (mono n x * absK x)}).countable
    ).biUnion fun z _ => (Polynomial.nthRootsFinset n (z / ξ x)).countable_toSet
  obtain ⟨y, hy, lt : ‖y - 1‖ < _⟩ := (ct.dense_compl ℂ_[p]).inter_nhds_nonempty (eventually_norm_sub_lt 1 (lt_min r0 hε))
  rw [lt_min_iff] at lt
  obtain ⟨κ, k1, k2⟩ : ∃ κ : Kˣ →* ℂ_[p], κ x = y ^ n ∧ ∀ x, ‖κ x - 1‖ ≤ ‖y - 1‖ :=
    let w := Units.mk0 y fun e => by simpa [e] using lt.1.trans r1
    ⟨(Units.coeHom _).comp ((zpowersHom _ w).comp v), by simp [hv, w], fun x =>
      (Pow.nearOne ℂ_[p] (norm_nonneg _) (lt.1.trans r1)).zpow_mem (x := w) (le_refl ‖y - 1‖) (v x).toAdd⟩
  have := H.off Z hP (η := ξ * κ) ⟨r, r1, fun x => by
    rw [MonoidHom.mul_apply, mul_pow]
    exact Pow.mul_sub_one_le r1.le (hr _ (by simp [← pow_mul, h])) (Pow.pow_sub_one_le r1.le ((k2 x).trans lt.1.le) m)⟩ hm hx
    (fun a h => hy (Set.mem_biUnion (Set.mem_iUnion.2 ⟨a, h⟩) (by simp [Polynomial.mem_nthRootsFinset n0, k1, ((Group.isUnit x).map ξ).ne_zero]))) hj
  have close (s) : ‖ev (ξ * κ) s - ev ξ s‖ ≤ ‖y - 1‖ := ind s (fun _ _ a b => Pow.add_le a b (by simp only [map_add]; ring)) fun a x => by
    rw [ev_mul, ev_mul, ← mul_sub, MonoidHom.mul_apply, ← mul_sub_one]
    exact (norm_mul_le_of_le (Coef.norm_le a) (norm_mul_le_of_le
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, mul_pos hm.bot_lt (NeZero.pos _), h x⟩).norm_eq_one.le (k2 x))).trans (by simp)
  exact (NormedAddGroup.tendsto_nhds_zero.1 this ε hε).mono fun n h => (max_lt h lt.2).trans_le'
    (Pow.sub_le le_sup_left (le_sup_of_le_right (close (P n j))) (by simp))

include Z in
theorem Hyp.approx (H : Hyp c u) : ∃ l : Filter (UnitsGroupRing K), l.NeBot ∧ ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ), IsGal δ →
    Near (c + 2) δ → Tendsto (ev (vl δ)) l (𝓝 (u R δ)) := by
  choose P hP using fun m : ℕ => H.expands Z m.factorial_ne_zero
  refine ⟨atTop.bind fun m => map (fun n => (P m n).sum fun j a => if j < 0 then 0 else (gr Z.u - 1) ^ j.toNat * a) atTop,
    ⟨fun e => ?_⟩, fun R _ _ cR δ g n W hW => ?_⟩
  · obtain ⟨m, h⟩ := (eventually_bind.1 (eventually_false_iff_eq_bot.2 e)).exists
    exact h.exists.choose_spec
  · have := cR.ultra
    obtain ⟨t, h⟩ := eventually_pt Z g n
    exact h.mono fun m pt => (hP m pt).plus (fun j hj => pt.lev.tendsto m.factorial_ne_zero (H.finite Z (hP m) m.factorial_ne_zero hj))
      (T := gr Z.u - 1) (by simpa using pt.has.eq) hW

end ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
