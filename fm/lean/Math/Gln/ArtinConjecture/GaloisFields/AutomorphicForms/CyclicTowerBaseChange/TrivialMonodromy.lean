import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.UnramifiedAction
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open IsDedekindDomain Filter Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open LocalCorrespondence (lf WD LF)

variable {x : LF}

def FrobeniusPowerFixedPoints (x : LF) (m : ℕ) : Set x.Kb := {ζ | ζ ^ x.q ^ m = ζ}

theorem map_mem_frobeniusPowerFixedPoints {m : ℕ} (g : x.Kb ≃ₐ[x.K] x.Kb) {ζ : x.Kb} (hz : ζ ∈ FrobeniusPowerFixedPoints x m) : g ζ ∈ FrobeniusPowerFixedPoints x m := by
  show g ζ ^ x.q ^ m = g ζ
  rw [← map_pow, show ζ ^ x.q ^ m = ζ from hz]

theorem frob_comm {p g : x.Kb ≃ₐ[x.K] x.Kb} {m : ℕ} (hp : ∀ ζ ∈ FrobeniusPowerFixedPoints x m, p ζ = ζ ^ x.q) :
    ∀ (d : ℤ), ∀ ζ ∈ FrobeniusPowerFixedPoints x m, g ((p ^ d) ζ) = (p ^ d) (g ζ) := by
  intro d
  induction d using Int.induction_on with
  | zero => intro ζ _; simp
  | succ i ih =>
    intro ζ hζ
    rw [_root_.zpow_add_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih _ (map_mem_frobeniusPowerFixedPoints p hζ), hp ζ hζ, map_pow,
      ← hp _ (map_mem_frobeniusPowerFixedPoints g hζ)]
  | pred i ih =>
    intro ζ hζ
    rw [_root_.zpow_sub_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih _ (map_mem_frobeniusPowerFixedPoints p⁻¹ hζ)]
    refine congrArg _ (p.injective ?_)
    have h1 : p.symm ζ ∈ FrobeniusPowerFixedPoints x m := map_mem_frobeniusPowerFixedPoints p.symm hζ
    show p (g (p.symm ζ)) = p (p.symm (g ζ))
    rw [hp _ (map_mem_frobeniusPowerFixedPoints g h1), ← map_pow, ← hp _ h1, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem w_act {p : x.Kb ≃ₐ[x.K] x.Kb} (hp : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → p ζ = ζ ^ x.q)
    (w : x.W) : ∀ (m : ℕ), 0 < m → ∀ ζ ∈ FrobeniusPowerFixedPoints x m, w.1.1 ζ = (p ^ LF.deg w) ζ := by
  obtain ⟨w, hw⟩ := w
  show ∀ (m : ℕ), 0 < m → ∀ ζ ∈ FrobeniusPowerFixedPoints x m, w.1 ζ = (p ^ w.2.toAdd) ζ
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    intro m hm ζ hζ
    rw [hg.1, toAdd_ofAdd, zpow_one, hp ζ m hm hζ, hg.2 ζ m hm hζ]
  | one => intro m hm ζ hζ; simp
  | mul g h _ _ ig ih =>
    intro m hm ζ hζ
    show g.1 (h.1 ζ) = _
    rw [ig m hm _ (map_mem_frobeniusPowerFixedPoints h.1 hζ), ih m hm ζ hζ, Prod.snd_mul, toAdd_mul, _root_.zpow_add, AlgEquiv.mul_apply]
  | inv g _ ig =>
    intro m hm ζ hζ
    show g.1.symm ζ = _
    rw [AlgEquiv.symm_apply_eq, Prod.snd_inv, toAdd_inv, ig m hm _ (map_mem_frobeniusPowerFixedPoints _ hζ), ← AlgEquiv.mul_apply,
      ← _root_.zpow_add, add_neg_cancel, zpow_zero]
    rfl

theorem deg_inj {p : x.Kb ≃ₐ[x.K] x.Kb} (hp : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → p ζ = ζ ^ x.q)
    (d : ℤ) (h : ∀ (m : ℕ), 0 < m → ∀ ζ ∈ FrobeniusPowerFixedPoints x m, (p ^ d) ζ = ζ) : d = 0 := by
  by_contra hd
  set m := d.natAbs + 1 with hm
  have hpk : ∀ (k : ℕ) ζ, ζ ∈ FrobeniusPowerFixedPoints x m → (p ^ k) ζ = ζ ^ x.q ^ k := by
    intro k
    induction k with
    | zero => intro ζ _; simp
    | succ k ih =>
      intro ζ hζ
      rw [pow_succ', AlgEquiv.mul_apply, ih ζ hζ, map_pow, hp ζ m (by omega) hζ, ← pow_mul, ← pow_succ']
  have hfix : ∀ ζ ∈ FrobeniusPowerFixedPoints x m, ζ ^ x.q ^ d.natAbs = ζ := by
    intro ζ hζ
    rw [← hpk _ ζ hζ]
    have h0 := h m (by omega) ζ hζ
    rcases Int.natAbs_eq d with e | e <;> rw [e] at h0
    · rwa [zpow_natCast] at h0
    · rw [_root_.zpow_neg, zpow_natCast] at h0
      exact ((p ^ d.natAbs).symm_apply_eq.1 h0).symm
  have hq : 1 < x.q := q_one x.v
  have hlt : x.q ^ d.natAbs < x.q ^ m := Nat.pow_lt_pow_right hq (by omega)
  have h1 : 1 < x.q ^ d.natAbs := Nat.one_lt_pow (Int.natAbs_ne_zero.2 hd) hq
  haveI : NeZero (x.q ^ m - 1) := ⟨by omega⟩
  haveI : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  haveI : CharZero x.Kb := charZero_of_injective_algebraMap (algebraMap x.K x.Kb).injective
  haveI : NeZero ((x.q ^ m - 1 : ℕ) : x.Kb) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ m - 1)
  have hU : η ∈ FrobeniusPowerFixedPoints x m := by
    show η ^ x.q ^ m = η
    conv_lhs => rw [show x.q ^ m = x.q ^ m - 1 + 1 by omega, pow_succ, hη.pow_eq_one, one_mul]
  have h2 : η ^ (x.q ^ d.natAbs - 1) = 1 := by
    refine mul_right_cancel₀ (hη.ne_zero (by omega)) ?_
    rw [← pow_succ, one_mul, show x.q ^ d.natAbs - 1 + 1 = x.q ^ d.natAbs by omega, hfix η hU]
  have := Nat.le_of_dvd (by omega) (hη.dvd_of_pow_eq_one _ h2)
  omega

theorem w_dense {p : x.Kb ≃ₐ[x.K] x.Kb} (hp1 : (p, Multiplicative.ofAdd (1 : ℤ)) ∈ x.W)
    (hp : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → p ζ = ζ ^ x.q)
    {U : Subgroup (x.Kb ≃ₐ[x.K] x.Kb)} (hU : IsOpen (U : Set (x.Kb ≃ₐ[x.K] x.Kb))) (g : x.Kb ≃ₐ[x.K] x.Kb) :
    ∃ w : x.W, w.1.1⁻¹ * g ∈ U := by
  haveI : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  haveI : IsGalois x.K x.Kb := ⟨⟩
  let M : ℕ → ℕ := fun i => (i + 1).factorial
  let Dm : ℕ → Set (x.Kb ≃ₐ[x.K] x.Kb) := fun i =>
    ((IntermediateField.adjoin x.K (FrobeniusPowerFixedPoints x (M i))).fixingSubgroup : Set (x.Kb ≃ₐ[x.K] x.Kb))
  let I : Set (x.Kb ≃ₐ[x.K] x.Kb) := {i | ∀ (m : ℕ), 0 < m → ∀ ζ ∈ FrobeniusPowerFixedPoints x m, i ζ = ζ}
  let IU : Set (x.Kb ≃ₐ[x.K] x.Kb) := I * (U : Set (x.Kb ≃ₐ[x.K] x.Kb))
  have mono : ∀ a b : ℕ, a ∣ b → FrobeniusPowerFixedPoints x a ⊆ FrobeniusPowerFixedPoints x b := by
    rintro a b ⟨c, rfl⟩ ζ hζ
    show ζ ^ x.q ^ (a * c) = ζ
    rw [pow_mul x.q]
    exact pow_iter hζ c
  have hin : ∀ (m : ℕ), 0 < m → ∀ i, m ≤ i + 1 → FrobeniusPowerFixedPoints x m ⊆ FrobeniusPowerFixedPoints x (M i) := fun m hm i hi =>
    mono _ _ (Nat.dvd_factorial hm hi)
  have hDI : ∀ h, (∀ i, h ∈ Dm i) → h ∈ I := fun h hh m hm ζ hζ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hh m) ζ
      (IntermediateField.subset_adjoin _ _ (hin m hm m (by omega) hζ))
  have hIUo : IsOpen IU := hU.mul_left
  obtain ⟨i, hi⟩ : ∃ i, Dm i ⊆ IU := by
    by_contra hn
    simp only [not_exists, Set.not_subset] at hn
    have hcl : ∀ i, IsClosed (Dm i) := fun i => InfiniteGalois.fixingSubgroup_isClosed _
    obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => Dm i ∩ IUᶜ)
      (fun i => Set.inter_subset_inter_left _ fun h hh => by
        refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh z
          (IntermediateField.adjoin.mono _ _ _ (mono _ _ (Nat.factorial_dvd_factorial (by omega))) hz))
      (fun i => by obtain ⟨a, ha⟩ := hn i; exact ⟨a, ha.1, ha.2⟩)
      ((hcl 0).inter hIUo.isClosed_compl).isCompact
      (fun i => (hcl i).inter hIUo.isClosed_compl)
    have hh' := Set.mem_iInter.1 hh
    exact (hh' 0).2 ⟨h, hDI h fun i => (hh' i).1, 1, U.one_mem, mul_one h⟩
  have hM : 0 < M i := Nat.factorial_pos _
  obtain ⟨k, hk⟩ := unr_act x.v g hM
  have hpk : ∀ (k : ℕ) ζ, ζ ∈ FrobeniusPowerFixedPoints x (M i) → (p ^ k) ζ = ζ ^ x.q ^ k := by
    intro k
    induction k with
    | zero => intro ζ _; simp
    | succ k ih =>
      intro ζ hζ
      rw [pow_succ', AlgEquiv.mul_apply, ih ζ hζ, map_pow, hp ζ _ hM hζ, ← pow_mul, ← pow_succ']
  have hg' : (p ^ k)⁻¹ * g ∈ Dm i := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
    induction hz using IntermediateField.adjoin_induction with
    | mem ζ hζ =>
      show (p ^ k).symm (g ζ) = ζ
      rw [AlgEquiv.symm_apply_eq, hpk k ζ hζ]
      exact hk ζ hζ
    | algebraMap c => exact AlgEquiv.commutes _ c
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  obtain ⟨j, hj, u, hu, hju⟩ := hi hg'
  have hW : (j, (1 : Multiplicative ℤ)) ∈ x.W := by
    have h1 : (p * j, Multiplicative.ofAdd (1 : ℤ)) ∈ x.W := Subgroup.subset_closure ⟨rfl, fun ζ m hm hz => by
      show p (j ζ) = _
      rw [hj m hm ζ hz]
      exact hp ζ m hm hz⟩
    convert mul_mem (inv_mem hp1) h1 using 1
    simp [Prod.ext_iff, ← mul_assoc]
  refine ⟨⟨_, mul_mem (Subgroup.pow_mem _ hp1 k) hW⟩, ?_⟩
  show (p ^ k * j)⁻¹ * g ∈ U
  rw [_root_.mul_inv_rev, mul_assoc, ← hju, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hu

theorem res_self {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {n : ℕ} {e : LocalCorrespondence.Ext x x} (hf : ∀ c, e.f c = c)
    {V : WD x n} (hN : V.N = 0) : WD.IsRes e V V := by
  haveI : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  haveI : IsGalois x.K x.Kb := ⟨⟩
  obtain ⟨p, hp1, hp⟩ := exists_weil_arithmeticFrobenius ha x
  let g : x.Kb ≃ₐ[x.K] x.Kb := AlgEquiv.ofRingEquiv (f := e.b) fun c => by rw [e.comm, hf]
  have hop : {w : x.W | V.ρ w = 1} ∈ nhds (1 : x.W) := V.smooth.mem_nhds (map_one _)
  rw [nhds_subtype_eq_comap, mem_comap] at hop
  obtain ⟨T, hT, hTV⟩ := hop
  rw [show ((1 : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) = (1, 1) from rfl, mem_nhds_prod_iff] at hT
  obtain ⟨A, hA, Z, hZ, hAZ⟩ := hT
  obtain ⟨L, hfin, hnor, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal x.K x.Kb A).1 hA
  haveI := hnor
  haveI := hfin
  have hk : ∀ r : x.W, r.1.1 ∈ L.fixingSubgroup → LF.deg r = 0 → V.ρ r = 1 := by
    intro r h1 h2
    refine hTV (a := r) (hAZ ⟨hL h1, ?_⟩)
    rw [show r.1.2 = 1 from h2]
    exact mem_of_mem_nhds hZ
  obtain ⟨w, hw⟩ := w_dense hp1 hp (IntermediateField.fixingSubgroup_isOpen L) g
  have hN1 : L.fixingSubgroup.Normal := (IntermediateField.restrictNormalHom_ker L) ▸ MonoidHom.normal_ker _
  let X : GL (Fin n) ℂ := ⟨V.ρ w, V.ρ w⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  refine ⟨X, by simp [hN], fun u' u hu => ?_⟩
  show V.ρ u' * V.ρ w = V.ρ w * V.ρ u
  have hgal : u'.1.1 = g * u.1.1 * g⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact AlgEquiv.ext fun z => (hu z).symm
  have hdeg : LF.deg u' = LF.deg u := by
    refine sub_eq_zero.1 (deg_inj hp _ fun m hm ζ hζ => ?_)
    rw [sub_eq_add_neg, _root_.zpow_add, AlgEquiv.mul_apply]
    have hc := frob_comm (g := g) (fun ζ hζ => hp ζ m hm hζ)
    set ξ := (p ^ (-LF.deg u)) ζ
    have hξ : ξ ∈ FrobeniusPowerFixedPoints x m := map_mem_frobeniusPowerFixedPoints _ hζ
    rw [← w_act hp u' m hm ξ hξ, hgal, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      w_act hp u m hm _ (map_mem_frobeniusPowerFixedPoints _ hξ), hc _ _ (map_mem_frobeniusPowerFixedPoints _ hξ)]
    show (p ^ LF.deg u) (g (g.symm ξ)) = ζ
    rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.mul_apply, ← _root_.zpow_add, add_neg_cancel, zpow_zero]
    rfl
  have hr : V.ρ (w⁻¹ * u' * w * u⁻¹) = 1 := by
    refine hk _ ?_ ?_
    · show w.1.1⁻¹ * u'.1.1 * w.1.1 * u.1.1⁻¹ ∈ L.fixingSubgroup
      rw [hgal, show w.1.1⁻¹ * (g * u.1.1 * g⁻¹) * w.1.1 * u.1.1⁻¹ =
        (w.1.1⁻¹ * g) * (u.1.1 * (w.1.1⁻¹ * g)⁻¹ * u.1.1⁻¹) by group]
      exact mul_mem hw (hN1.conj_mem _ (inv_mem hw) _)
    · show (w.1.2⁻¹ * u'.1.2 * w.1.2 * u.1.2⁻¹).toAdd = 0
      have : u'.1.2.toAdd = u.1.2.toAdd := hdeg
      simp [this]
  have e' : u' * w = w * ((w⁻¹ * u' * w * u⁻¹) * u) := by group
  rw [← map_mul, e', map_mul, map_mul, hr, one_mul]

end ArtinGaloisProofs.F8T_tower
end
