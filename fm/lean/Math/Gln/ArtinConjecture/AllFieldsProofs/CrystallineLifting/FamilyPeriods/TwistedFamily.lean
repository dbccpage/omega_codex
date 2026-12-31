import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyPeriods.FamilyRing
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.TwistedFamilyCongruence
variable {p : ℕ} [Fact p.Prime] {E : PField p} {B : Dom E}

theorem cont_sub {T : Type} [TopologicalSpace T] {h : T → B.R} (hc : IsCont B.R h) (K : ℕ) (t : T) :
    ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal B.R ^ K := by
  obtain ⟨N, -, -, hN⟩ := hc
  filter_upwards [hN K t] with t' ht'
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ht'
  exact Submodule.smul_le.2 (fun a ha x _ => Ideal.mul_mem_right x _ ha) ht'

theorem eventually_matrix_sub_mem_maximalIdeal_pow {T : Type} [TopologicalSpace T] {n : ℕ} {h : T → Mat n B.R} (hc : IsCont B.R h) (K : ℕ) (t : T) :
    ∀ᶠ t' in nhds t, ∀ i j, (h t' - h t) i j ∈ maximalIdeal B.R ^ K := by
  obtain ⟨N, -, -, hN⟩ := hc
  filter_upwards [hN K t] with t' ht' i j
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ht'
  exact Submodule.smul_induction_on (p := fun x : Mat n B.R => ∀ i j, x i j ∈ maximalIdeal B.R ^ K) ht'
    (fun a ha x _ i j => Ideal.mul_mem_right (x i j) _ ha) (fun x y hx hy i j => add_mem (hx i j) (hy i j)) i j

theorem open_of_nhds {H : Subgroup (PadicAbsoluteGaloisGroup₂ p)} {P : H → Prop} (h : ∀ᶠ t in nhds (1 : H), P t) :
    ∃ U : Subgroup (PadicAbsoluteGaloisGroup₂ p), IsOpen (U : Set (PadicAbsoluteGaloisGroup₂ p)) ∧ ∀ g, (hg : g ∈ H) → g ∈ U → P ⟨g, hg⟩ := by
  obtain ⟨u, hu, hsub⟩ := mem_nhds_subtype _ _ _ |>.1 h
  obtain ⟨L, hL, hLu⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) u).1 hu
  exact ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen, fun g hg hgU => hsub (show (⟨g, hg⟩ : H).1 ∈ u from hLu hgU)⟩

theorem exists_resDeg (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    0 < resDeg 𝒦 ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s (resDeg 𝒦) := by
  refine Nat.sInf_mem (s := {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}) ?_
  obtain ⟨w, hw⟩ := Blk.deg_surjective (p := p) 1
  have := (𝒦.fixingSubgroup).quotient_finite_of_isOpen 𝒦.fixingSubgroup_isOpen
  obtain ⟨n, m, hnm, he⟩ : ∃ n m : ℕ, n < m ∧
      (QuotientGroup.mk (Blk.gal w ^ n) : PadicAbsoluteGaloisGroup₂ p ⧸ 𝒦.fixingSubgroup) = QuotientGroup.mk (Blk.gal w ^ m) := by
    obtain ⟨n, m, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (QuotientGroup.mk (Blk.gal w ^ n) : PadicAbsoluteGaloisGroup₂ p ⧸ 𝒦.fixingSubgroup))
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨n, m, h, he⟩, ⟨m, n, h, he.symm⟩]
  rw [QuotientGroup.eq, ← inv_pow, inv_pow, ← Nat.add_sub_cancel' hnm.le, pow_add, inv_mul_cancel_left] at he
  exact ⟨m - n, by omega, _, he, (Blk.exists_weil_iff _ _).1 ⟨w ^ (m - n), map_pow _ _ _, by simp [hw]⟩⟩

theorem dvd_of_piM {ϖ : IntegerSubring₂ E} {x : B.R} (h : x ∈ piM ϖ B) : algebraMap (IntegerSubring₂ E) B.R ϖ ∣ x :=
  Ideal.mem_span_singleton.1 ((Ideal.mul_le.2 fun _ ha b _ => Ideal.mul_mem_right b _ ha : piM ϖ B ≤ Ideal.span _) h)

theorem mem_of_degrees {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] (D : Subgroup 𝒦.fixingSubgroup)
    (hcl : IsClosed (D : Set 𝒦.fixingSubgroup)) (h0 : ∀ s : 𝒦.fixingSubgroup, HasDeg s.1 0 → s ∈ D)
    (hf : ∀ s : 𝒦.fixingSubgroup, HasDeg s.1 (resDeg 𝒦) → s ∈ D) (s : 𝒦.fixingSubgroup) : s ∈ D := by
  obtain ⟨hpos, σ, hσ, hd⟩ := exists_resDeg 𝒦
  obtain ⟨w₀, rfl, hw₀⟩ := (Blk.exists_weil_iff σ _).2 hd
  suffices h : Set.range (Blk.weilToGalois (K := 𝒦)) ⊆ D from
    hcl.closure_subset_iff.2 h (Blk.denseRange_weilToGalois s)
  rintro _ ⟨⟨w, hw⟩, rfl⟩
  set q := Blk.deg w / (resDeg 𝒦 : ℤ)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (Blk.deg w) (b := (resDeg 𝒦 : ℤ)) (by omega))
  have hdeg : Blk.deg ((w₀ ^ q)⁻¹ * w) = r := by
    have h1 := Int.mul_ediv_add_emod (Blk.deg w) (resDeg 𝒦 : ℤ)
    have h2 : Blk.deg ((w₀ ^ q)⁻¹ * w) = -(q * (resDeg 𝒦 : ℤ)) + Blk.deg w := by simp [hw₀]
    have h3 : q * (resDeg 𝒦 : ℤ) + Blk.deg w % resDeg 𝒦 = Blk.deg w := by rw [mul_comm]; exact h1
    rw [h2]
    linarith
  have hlt : r < resDeg 𝒦 := by
    have := Int.emod_lt_of_pos (Blk.deg w) (b := (resDeg 𝒦 : ℤ)) (by omega)
    omega
  have hd' := (Blk.exists_weil_iff (Blk.gal ((w₀ ^ q)⁻¹ * w)) r).1 ⟨_, rfl, hdeg⟩
  have hmem : Blk.gal ((w₀ ^ q)⁻¹ * w) ∈ 𝒦.fixingSubgroup := by
    rw [map_mul, map_inv, map_zpow]
    exact mul_mem (inv_mem (zpow_mem hσ q)) hw
  obtain rfl : r = 0 := Nat.eq_zero_of_not_pos fun hr0 =>
    Nat.notMem_of_lt_sInf (s := {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}) hlt ⟨hr0, Blk.gal ((w₀ ^ q)⁻¹ * w), hmem, hd'⟩
  have e : Blk.weilToGalois (K := 𝒦) ⟨w, hw⟩ = (⟨Blk.gal w₀, hσ⟩ : 𝒦.fixingSubgroup) ^ q * ⟨_, hmem⟩ :=
    Subtype.ext (show Blk.gal w = Blk.gal w₀ ^ q * Blk.gal ((w₀ ^ q)⁻¹ * w) by
      rw [map_mul, map_inv, map_zpow, mul_inv_cancel_left])
  rw [e]
  exact mul_mem (zpow_mem (hf ⟨Blk.gal w₀, hσ⟩ hd) q) (h0 ⟨Blk.gal ((w₀ ^ q)⁻¹ * w), hmem⟩ hd')

variable {C : Const p} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {ϖ : IntegerSubring₂ E}

theorem toQ_zpow (u : ℤ_[p]ˣ) (n : ℤ) : toQ u ^ n = toQ (u ^ n) := by
  let e : ℤ_[p]ˣ →* (PadicAlgCl p)ˣ :=
    Units.map ((algebraMap ℚ_[p] (PadicAlgCl p)).toMonoidHom.comp (PadicInt.Coe.ringHom (p := p)).toMonoidHom)
  exact (Units.val_zpow_eq_zpow_val (e u) n).symm.trans (congrArg Units.val (map_zpow e u n).symm)

theorem dvd_zpow_sub_one {u : ℤ_[p]ˣ} (h : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) (n : ℤ) :
    (p : ℤ_[p]) ∣ ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at h ⊢
  let e := Units.map (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])})).toMonoidHom
  have he : e u = 1 := Units.ext h
  exact congrArg Units.val (show e (u ^ n) = 1 by rw [map_zpow, he, one_zpow])

attribute [local instance] familyRingPadicIntAlgebra

theorem point_algebraMap_padicInt (b : B.Pt) (a : ℤ_[p]) : b.f (algebraMap ℤ_[p] B.R a) = algebraMap ℚ_[p] (PadicAlgCl p) a :=
  b.lin (integersOfPadicInt a)

theorem dvd_p (hϖ : IsUniformiserCubeDvd ϖ) : algebraMap (IntegerSubring₂ E) B.R ϖ ∣ (p : B.R) := by
  rw [← map_natCast (algebraMap (IntegerSubring₂ E) B.R)]
  exact map_dvd _ ((dvd_pow_self ϖ three_ne_zero).trans hϖ.2.2)

theorem delta_dvd (h𝒦 : Big C 𝒦) (hϖ : IsUniformiserCubeDvd ϖ) {i : Fin C.N} {c : B.R} {δ : 𝒦.fixingSubgroup →* B.R}
    (hδ : IsEpsUnr C i c δ) (hc : algebraMap (IntegerSubring₂ E) B.R ϖ ∣ c - 1) (s : 𝒦.fixingSubgroup) :
    algebraMap (IntegerSubring₂ E) B.R ϖ ∣ δ s - 1 := by
  set J : Ideal B.R := Ideal.span {algebraMap (IntegerSubring₂ E) B.R ϖ} with hJ
  let D : Subgroup 𝒦.fixingSubgroup := MonoidHom.ker ((Ideal.Quotient.mk J).toMonoidHom.comp δ).toHomUnits
  have hD : ∀ t, t ∈ D ↔ δ t - 1 ∈ J := fun t => by
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, MonoidHom.coe_toHomUnits, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      map_one, sub_eq_zero]
    rfl
  have hε : ∀ t : 𝒦.fixingSubgroup, algebraMap (IntegerSubring₂ E) B.R ϖ ∣
      algebraMap ℤ_[p] B.R ((epsL t.1 ^ C.h i : ℤ_[p]ˣ) : ℤ_[p]) - 1 := fun t => by
    have := map_dvd (algebraMap ℤ_[p] B.R) (dvd_zpow_sub_one (h𝒦.2 _ t.2) (C.h i))
    rw [map_natCast, map_sub, map_one] at this
    exact (dvd_p hϖ).trans this
  refine Ideal.mem_span_singleton.1 ((hD s).1 (mem_of_degrees D ?_ (fun t ht => ?_) (fun t ht => ?_) s))
  · refine isClosed_iff_clusterPt.2 fun t ht => (hD t).2 (krull J _ fun K => ?_)
    obtain ⟨t', ht', htD⟩ := clusterPt_principal_iff.1 ht _ (cont_sub hδ.1 K t)
    rw [show δ t - 1 = (δ t' - 1) + -(δ t' - δ t) by ring]
    exact Submodule.add_mem_sup ((hD t').1 htD) (neg_mem ht')
  · refine (hD t).2 (Ideal.mem_span_singleton.2 ?_)
    convert hε t using 2
    refine sub_eq_zero.1 (B.dense _ fun b _ => ?_)
    rw [map_sub, hδ.2.1 b t ht, point_algebraMap_padicInt, toQ_zpow, toQ, sub_self]
  · refine (hD t).2 (Ideal.mem_span_singleton.2 ?_)
    have e : δ t = algebraMap ℤ_[p] B.R ((epsL t.1 ^ C.h i : ℤ_[p]ˣ) : ℤ_[p]) * c := by
      refine sub_eq_zero.1 (B.dense _ fun b _ => ?_)
      rw [map_sub, map_mul, hδ.2.2 b t ht, point_algebraMap_padicInt, toQ_zpow, toQ, sub_self]
    rw [e, show ∀ x : B.R, x * c - 1 = (x - 1) * c + (c - 1) from fun x => by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hε t) c) hc

theorem twistedDualFamily_padically_continuous (hϖ : IsUniformiserCubeDvd ϖ) {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) B.R} (hρ : IsLift ρ)
    (hrep : ∀ s i j, (ρ s - 1) i j ∈ piM ϖ B) {δ : 𝒦.fixingSubgroup →* B.R} (hδc : IsCont B.R δ)
    (hδ : ∀ s, algebraMap (IntegerSubring₂ E) B.R ϖ ∣ δ s - 1) :
    PeriodModule.Rp 𝒦.fixingSubgroup (trTw ρ δ) := by
  have hu : IsUnit (ρ 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hn
    refine (mem_maximalIdeal (R := B.R) _).1 ((mem_maximalIdeal _).2 hn) ?_
    have hm : (residue B.R).mapMatrix (ρ 1) = 1 := by
      ext a b
      have := (residue_eq_zero_iff _).2 (piM_le_maximalIdeal ϖ B (hrep 1 a b))
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, this]
      simp [Matrix.one_apply, apply_ite (residue B.R)]
    refine isUnit_of_map_unit (residue B.R) _ ?_
    rw [RingHom.map_det, hm, Matrix.det_one]
    exact isUnit_one
  have hρ1 : ρ 1 = 1 := hu.mul_left_cancel (by rw [← hρ.mul, mul_one, mul_one])
  have htw : ∀ g (hg : g ∈ 𝒦.fixingSubgroup), trTw ρ δ g = δ ⟨g, hg⟩ • (ρ ⟨g, hg⟩⁻¹).transpose :=
    fun g hg => dif_pos hg
  have hsub : ∀ g (hg : g ∈ 𝒦.fixingSubgroup) a b, (trTw ρ δ g - 1) a b =
      (δ ⟨g, hg⟩ - 1) * (ρ ⟨g, hg⟩⁻¹) b a + (ρ ⟨g, hg⟩⁻¹ - 1) b a := fun g hg a b => by
    rw [htw g hg]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm (a := a) (b := b)]
    ring
  refine rp B hϖ 𝒦.fixingSubgroup_isOpen _ ?_ (fun g hg g' hg' => ?_) (fun K => ?_) (fun g hg a b => ?_)
  · rw [htw 1 (one_mem _), show (⟨1, one_mem _⟩ : 𝒦.fixingSubgroup) = 1 from rfl, inv_one, hρ1]
    simp
  · rw [htw _ (mul_mem hg hg'), htw _ hg, htw _ hg',
      show (⟨g * g', mul_mem hg hg'⟩ : 𝒦.fixingSubgroup) = ⟨g, hg⟩ * ⟨g', hg'⟩ from rfl, map_mul, mul_inv_rev,
      hρ.mul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · obtain ⟨U, hU, hUK⟩ := open_of_nhds ((cont_sub hδc K (1 : 𝒦.fixingSubgroup)).and
      (eventually_matrix_sub_mem_maximalIdeal_pow hρ.cont K (1 : 𝒦.fixingSubgroup)))
    refine ⟨U, hU, fun g hg hgU a b => ?_⟩
    rw [hsub g hg a b]
    have h1 := (hUK g hg hgU).1
    have h2 := (hUK _ (inv_mem hg) (inv_mem hgU)).2 b a
    rw [map_one] at h1
    rw [hρ1] at h2
    exact add_mem (Ideal.mul_mem_right _ _ h1) h2
  · rw [hsub g hg a b]
    exact dvd_add (dvd_mul_of_dvd_left (hδ _) _)
      (dvd_of_piM (hrep _ b a))

end ArtinAllFieldsProofs.TwistedFamilyCongruence
