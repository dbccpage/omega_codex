import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.ChebotarevFrobeniusChoice
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology IsUltrametricDist
noncomputable section
namespace ArtinGaloisProofs.AvatarFiniteOrderLimit
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep IsFrob)

theorem glOne_inv_entry_mul {R : Type} [CommRing R] (a : GL (Fin 1) R) : (a⁻¹).val 0 0 * a.val 0 0 = 1 := by
  rw [← glOne_val_mul, inv_mul_cancel, glOne_val_one]

section gen
variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {ρ : Rep p 1}

omit [NumberField K] in
theorem exists_gen (h : DworkFamily.St.IsRep K ρ) {m : ℕ} (hm : 0 < m) (hpow : ∀ g ∈ Gal K, ρ g ^ m = 1) :
    ∃ g0 ∈ Gal K, ∀ g ∈ Gal K, ∃ k : ℤ, (ρ g).val 0 0 = ((ρ g0).val 0 0) ^ k := by
  let ψ : Gal K →* (Ql p)ˣ :=
    { toFun := fun g => Matrix.GeneralLinearGroup.det (ρ g.1)
      map_one' := by rw [OneMemClass.coe_one, rep_one h, map_one]
      map_mul' := fun a b => by rw [Subgroup.coe_mul, h.1 a a.2 b b.2, map_mul] }
  have hval : ∀ g : Gal K, ((ψ g : (Ql p)ˣ) : Ql p) = (ρ g.1).val 0 0 := fun g => by
    show ((Matrix.GeneralLinearGroup.det (ρ g.1) : (Ql p)ˣ) : Ql p) = _
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  have hfin : (ψ.range : Set (Ql p)ˣ).Finite := by
    have : NeZero m := ⟨hm.ne'⟩
    have hf : Finite (rootsOfUnity m (Ql p)) := inferInstance
    apply (Set.finite_coe_iff.1 hf).subset
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, mem_rootsOfUnity]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hval, ← glOne_val_pow, hpow g g.2, glOne_val_one, Units.val_one]
  have : Finite ψ.range := hfin.to_subtype
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := ψ.range)
  obtain ⟨g0, hg0⟩ := r.2
  refine ⟨g0.1, g0.2, fun g hg => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hr ⟨ψ ⟨g, hg⟩, ⟨_, rfl⟩⟩)
  refine ⟨k, ?_⟩
  have e := congrArg (fun u : ψ.range => ((u : (Ql p)ˣ) : Ql p)) hk
  simp only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val] at e
  rw [← hval ⟨g, hg⟩, ← e, ← hg0, hval]

end gen

theorem rn_finite {B : Base} (D : Datum B) (n : ℕ) : ((↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F))).Finite := by
  refine D.S0.finite_toSet.union ?_
  unfold Datum.AuxiliaryPlaceSet₂
  split_ifs
  exacts [Set.finite_empty, Set.finite_range _]

theorem rep_const {p : ℕ} [Fact p.Prime] (K : Fld) : DworkFamily.St.IsRep K (fun _ => (1 : GL (Fin 1) (Ql p))) :=
  ⟨fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩

theorem frob_choice [CanP] {B : Base} (D : Datum B) (ρ : ℕ → Rep B.p 1) (N : Subgroup AbsGaloisRat) (hNo : IsOpen (N : Set AbsGaloisRat))
    (hNK : N ≤ Gal D.K) (hNn : ∀ a ∈ Gal D.K, ∀ h ∈ N, a * h * a⁻¹ ∈ N) (G : Set ℕ)
    (hG : ∀ n ∈ G, DworkFamily.St.IsRep D.K (ρ n) ∧ ∃ m, 0 < m ∧ ∀ g ∈ Gal D.K, ρ n g ^ m = 1) (g : ℕ → AbsGaloisRat)
    (hg : ∀ n ∈ G, g n ∈ N) :
    ∃ (w : ℕ → RamanujanSelberg.Pl D.K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat), Off D w ∧ (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) ∧
      (∀ n, f n ∈ N) ∧ ∀ n ∈ G, ρ n (f n) = ρ n (g n) := by
  have hfr : ∀ n, ∃ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat), ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w ∧ Lies P w ∧
      IsFrob D.K P f ∧ f ∈ N ∧ (n ∈ G → ρ n f = ρ n (g n)) := by
    intro n
    by_cases hn : n ∈ G
    · obtain ⟨hr, hm⟩ := hG n hn
      obtain ⟨w, P, f, a, b, c', d, e⟩ := chebotarevFiniteOrderChar_holds B D (ρ n) N hNo hNK hNn hr hm _ (rn_finite D n) (g n) (hg n hn)
      exact ⟨w, P, f, a, b, c', d, fun _ => e⟩
    · obtain ⟨w, P, f, a, b, c', d, -⟩ := chebotarevFiniteOrderChar_holds B D (fun _ => 1) N hNo hNK hNn (rep_const D.K)
        ⟨1, one_pos, fun _ _ => one_pow _⟩ _ (rn_finite D n) 1 N.one_mem
      exact ⟨w, P, f, a, b, c', d, fun h => absurd h hn⟩
  choose w P f hoff hlies hfrob hfN hfg using hfr
  exact ⟨w, P, f, Eventually.of_forall hoff, fun n => ⟨hlies n, hfrob n⟩, hfN, hfg⟩

theorem n_fin : ArtinGalois.Fam.AvatarFiniteOrderLimit.N_fin := by
  intro hA
  unfold ArtinGalois.Fam.F8c_lim.AvatarsBoundedOrder
  intro _ hUp hIns hO hS hF hFr
  unfold AllF
  intro B D c 𝔊 φ0 𝓕 χ x Fs ρ hAp hCen
  have hfin := hA hUp hIns hO hS hF B D c 𝔊 φ0 𝓕 χ x Fs ρ hAp hCen
  have hrep : ∀ᶠ n in NatHyperfilter₂, DworkFamily.St.IsRep D.K (ρ n) := hCen.mono fun n hn => by
    obtain ⟨_, _, _, hb⟩ := hn; exact hb.2.1
  let G : Set ℕ := {n | DworkFamily.St.IsRep D.K (ρ n) ∧ ∃ m, 0 < m ∧ ∀ g ∈ Gal D.K, ρ n g ^ m = 1}
  have hG : ∀ᶠ n in NatHyperfilter₂, n ∈ G := hrep.and hfin
  have hgen : ∀ n, ∃ g0 : AbsGaloisRat, g0 ∈ Gal D.K ∧
      (n ∈ G → ∀ g ∈ Gal D.K, ∃ k : ℤ, (ρ n g).val 0 0 = ((ρ n g0).val 0 0) ^ k) := by
    intro n
    by_cases hn : n ∈ G
    · obtain ⟨hr, m, hm, hp⟩ := hn
      obtain ⟨g0, h0, hk⟩ := exists_gen hr hm hp
      exact ⟨g0, h0, fun _ => hk⟩
    · exact ⟨1, one_mem _, fun h => absurd h hn⟩
  choose g0 hg0K hg0 using hgen
  obtain ⟨w, P, f, hOff, hLF, hfK, hfg⟩ := frob_choice D ρ (Gal D.K) gal_open le_rfl
    (fun a ha h hh => mul_mem (mul_mem ha hh) (inv_mem ha)) G (fun n hn => hn) g0 (fun n _ => hg0K n)
  have hT := (hFr B D c 𝔊 φ0 𝓕 χ x Fs hAp).2 ρ hCen w P f hOff hLF
  set L := x ((-1) ^ D.N * (𝓕.FamilyHeckePolynomial w).coeff D.N)
  have hpos : (0 : ℝ) < (B.p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : B.p.Prime).pos)
  have hball : ∀ᶠ n in NatHyperfilter₂, ‖(ρ n (f n)⁻¹).val 0 0 - L‖ < (B.p : ℝ)⁻¹ :=
    (Metric.tendsto_nhds.1 hT _ hpos).mono fun n hn => by rwa [dist_eq_norm] at hn
  set z : ℕ → Ql B.p := fun n => (ρ n (f n)⁻¹).val 0 0 with hz
  have hzr : ∀ n ∈ G, ∃ m, 0 < m ∧ z n ^ m = 1 := by
    rintro n ⟨-, m, hm, hp⟩
    exact ⟨m, hm, by rw [hz, ← glOne_val_pow, hp _ (inv_mem (hfK n)), glOne_val_one]⟩
  have hzg : ∀ n ∈ G, z n * (ρ n (g0 n)).val 0 0 = 1 := by
    intro n hn
    rw [hz, ← hfg n hn]
    simp only
    rw [rep_inv hn.1 (hfK n)]
    exact glOne_inv_entry_mul _
  obtain ⟨n0, hn0G, hn0b⟩ := (hG.and hball).exists
  obtain ⟨m0, hm0, hzm0⟩ := hzr n0 hn0G
  have hz0 : ‖z n0‖ = 1 := norm_eq_one_of_pow hm0 hzm0
  have hzZeroNe : z n0 ≠ 0 := fun e => by rw [e, norm_zero] at hz0; exact zero_ne_one hz0
  refine ⟨m0, hm0, (hG.and hball).mono fun n ⟨hnG, hnb⟩ g hg => ?_⟩
  obtain ⟨mn, hmn, hzmn⟩ := hzr n hnG
  have hu : (z n * (z n0)⁻¹) ^ (mn * m0) = 1 := by
    rw [mul_pow, pow_mul, hzmn, one_pow, one_mul, inv_pow, mul_comm mn, pow_mul, hzm0, one_pow, inv_one]
  have hun : ‖z n * (z n0)⁻¹ - 1‖ < (B.p : ℝ)⁻¹ := by
    have e : z n * (z n0)⁻¹ - 1 = (z n - z n0) * (z n0)⁻¹ := by field_simp
    rw [e, norm_mul, norm_inv, hz0, inv_one, mul_one]
    have : z n - z n0 = (z n - L) + (L - z n0) := by ring
    rw [this]
    refine (norm_add_le_max _ _).trans_lt (max_lt hnb ?_)
    rw [norm_sub_rev]; exact hn0b
  have hzz : z n = z n0 := by
    have := root_eq_one (Nat.mul_pos hmn hm0) hu hun
    rwa [mul_inv_eq_one₀ hzZeroNe] at this
  obtain ⟨k, hk⟩ := hg0 n hnG g hg
  have hgen : (ρ n (g0 n)).val 0 0 = (z n0)⁻¹ := by
    rw [← hzz]; exact eq_inv_of_mul_eq_one_right (hzg n hnG)
  apply glOne_eq_one_iff.2
  rw [glOne_val_pow, hk, hgen, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, inv_pow, hzm0, inv_one,
    one_zpow]

end ArtinGaloisProofs.AvatarFiniteOrderLimit
