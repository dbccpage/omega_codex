import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Basic
namespace ArtinSoluble.R.Setting
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {w : Place p} {q : D.Probe}
  {g : 𝔾 p} {x : D.W} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]
namespace PointWeights

theorem conj_involution {H : Type} [Group H] {e c : H} (he : e * e = 1) (hc : c * c = 1) {a : ℕ} (h : (e * c⁻¹) ^ (2 * a + 1) = 1) :
    (e * c⁻¹) ^ a * e * ((e * c⁻¹) ^ a)⁻¹ * c⁻¹ = 1 := by
  have h1 : SemiconjBy e (e * c⁻¹)⁻¹ (e * c⁻¹) := by
    simp [SemiconjBy, inv_eq_of_mul_eq_one_left he, inv_eq_of_mul_eq_one_left hc, mul_assoc]
  rw [mul_assoc _ e, ← inv_pow, (h1.pow_right a).eq, ← h, two_mul, pow_succ, pow_add]; simp only [mul_assoc]

theorem sq_mem_K1 {φ : 𝔾 p} (h : φ * D.c⁻¹ ∈ D.K1) : φ ^ 2 ∈ D.K1 := by
  convert mul_mem (mul_mem h (D.conj_mem_K1 D.c_mem_F h)) (show D.c * D.c ∈ D.K1 from D.N_le_K1 D.c_sq) using 1
  rw [sq]; group

theorem exists_involution {φ : 𝔾 p} (h : φ * D.c⁻¹ ∈ D.K1) (H : Subgroup (𝔾 p)) (hH : IsClosed (H : Set (𝔾 p))) (hφ : φ ∈ H) :
    ∃ e ∈ H, ∃ t ∈ D.K1, t * e * t⁻¹ * D.c⁻¹ ∈ D.N := by
  have U₀ : {U // IsGalPExt p D.Kω.toSubgroup U} := ⟨_, D.isGalPExt_K1⟩
  have : Nonempty {U // IsGalPExt p D.Kω.toSubgroup U} := ⟨U₀⟩
  let Z (U : {U // IsGalPExt p D.Kω.toSubgroup U}) : Set (𝔾 p × 𝔾 p) := {a | a.1 ∈ H ∧ a.2 ∈ D.K1 ∧ a.2 * a.1 * a.2⁻¹ * D.c⁻¹ ∈ U.1}
  have hZ U : IsClosed (Z U) := (hH.preimage continuous_fst).inter ((D.K1.isClosed.preimage continuous_snd).inter
    ((U.1.isClosed_of_isOpen U.2.isOpen).preimage (f := fun a : 𝔾 p × 𝔾 p => a.2 * a.1 * a.2⁻¹ * D.c⁻¹) (by fun_prop)))
  have hne U : (Z U).Nonempty := by
    obtain ⟨n, hn⟩ := U.2.pow_mem
    obtain ⟨a, ha⟩ := D.p_odd.pow (n := n)
    rw [ha] at hn
    have hk : φ ^ (2 * a + 1) * D.c⁻¹ ∈ D.K1 := by rw [pow_succ, pow_mul, mul_assoc]; exact mul_mem (pow_mem (sq_mem_K1 h) a) h
    refine ⟨(φ ^ (2 * a + 1), (φ ^ (2 * a + 1) * D.c⁻¹) ^ a), pow_mem hφ _, pow_mem hk a, ?_⟩
    let C := (U.1.subgroupOf D.F.toSubgroup).normalCore
    let c : D.F.toSubgroup := ⟨D.c, D.c_mem_F⟩
    let f : D.F.toSubgroup := ⟨φ, by simpa using mul_mem (D.K_le_F (D.K1_le_K h)) D.c_mem_F⟩
    have h1 (k : D.F.toSubgroup) (hk : k.1 ∈ D.K1) : (k : _ ⧸ C) ^ (2 * a + 1) = 1 :=
      (QuotientGroup.eq_one_iff (k ^ (2 * a + 1))).2 fun b => by
        simpa [Subgroup.mem_subgroupOf] using hn _ (D.K1_le_Kω (D.conj_mem_K1 b.2 hk))
    have := conj_involution (e := (f : _ ⧸ C) ^ (2 * a + 1)) (c := (c : _ ⧸ C)) (a := a)
      (by rw [← sq, pow_right_comm]; exact h1 (f ^ 2) (sq_mem_K1 h))
      ((QuotientGroup.eq_one_iff (c * c)).2 fun b => U.2.proPKer_le (D.conj_mem_N b.2 D.c_sq)) (h1 (f ^ (2 * a + 1) * c⁻¹) hk)
    exact Subgroup.normalCore_le (U.1.subgroupOf D.F.toSubgroup) ((QuotientGroup.eq_one_iff
      ((f ^ (2 * a + 1) * c⁻¹) ^ a * f ^ (2 * a + 1) * ((f ^ (2 * a + 1) * c⁻¹) ^ a)⁻¹ * c⁻¹)).1 this)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    (fun U V => ⟨⟨_, U.2.inf V.2⟩, fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩) hne (fun U => (hZ U).isCompact) hZ
  rw [Set.mem_iInter] at ha
  exact ⟨a.1, (ha U₀).1, a.2, (ha U₀).2.1, mem_proPKer.2 fun U hU => (ha ⟨U, hU⟩).2.2⟩

theorem wt_ramKer (h : g ∈ ramKer D.K (pPlaces p)) (j) : g ∈ D.K1 ∧ D.wt j g = 1 := by
  obtain ⟨H, h1, h2, h3⟩ := exists_preimage (D := D) j ⊥ (by simp)
  exact (h3 g).1 ((ramKer_le_iff (isLevel_pPlaces _).stable h1).2 h2 h)

theorem ξ_sq {u : 𝔾 p} (hu : u ∈ D.K1) (j) : D.ξ j ((u * D.c) ^ 2) = D.ξ j u / D.ξ (-j) u := by
  have h1 := D.conj_mem_K1 D.c_mem_F hu
  rw [show (u * D.c) ^ 2 = u * (D.c * u * D.c⁻¹) * (D.c * D.c) by rw [sq]; group,
    D.ξ_mul_K1 (D.K1_le_K (mul_mem hu h1)) (D.N_le_K1 D.c_sq), D.ξ_mul_K1 (D.K1_le_K hu) h1, D.ξ_N D.c_sq,
    D.ξ_c _ _ (D.K1_le_K hu), mul_one, div_eq_mul_inv]

def Over (u : 𝔾 p) (S : Set (Place p)) (q : D.Probe) : Prop :=
  q.w ∉ S ∧ (∀ j, D.ξ j q.φ = D.ξ j u / D.ξ (-j) u) ∧ ∃ t ∈ D.K1, ∃ r ∈ D.K1, r ∈ ramKer D.K S ∧ q.φ = t * ((u * D.c) ^ 2 * r) * t⁻¹

theorem exists_over {u : 𝔾 p} (hu : u ∈ D.K1) (hε : eps p u = 1) (hξ : ∀ j, j ≠ 0 → D.ξ j u / D.ξ (-j) u ≠ 1)
    (hS : IsPrimeSet D.Kc S) : ∃ q : D.Probe, Over u S q := by
  have hT := hS.union (isLevel_pPlaces _).toIsPrimeSet
  have hg : u * D.c ∈ D.Kc := mul_mem (D.setting_le_conjugationFixedField (D.K1_le_K hu)) D.conjugation_mem_conjugationFixedField
  have hun (w : Place p) : w.Unram D.Kc D.K := fun g hg => D.K1_le_K (D.K1_unram w ⟨hg.1, D.basicData_Kc_le_F hg.2⟩)
  have hk := ramKer_eq (L := D.K.toSubgroup) hT.stable D.setting_le_conjugationFixedField fun w _ => hun w
  have hwt {r} (hr : r ∈ ramKer D.Kc (S ∪ pPlaces p)) := wt_ramKer (D := D) (ramKer_mono le_rfl Set.subset_union_right (hk.ge hr))
  obtain ⟨q, hq, -, -, hav, hr, heps, -⟩ := chebotarev hT hg Set.countable_empty
  have h1 : q.φ * D.c⁻¹ ∈ D.K1 := by
    convert mul_mem hu (D.conj_mem_K1 D.c_mem_F (hwt hr 0).1) using 1; group
  have h2 := sq_mem_K1 h1
  have hr2 : ((u * D.c) ^ 2)⁻¹ * q.φ ^ 2 ∈ ramKer D.Kc (S ∪ pPlaces p) := by
    convert mul_mem (conj_mem_ramKer (K := D.Kc.toSubgroup) (inv_mem hg) hr) hr using 1; rw [sq, sq]; group
  have hF : q.w.IsFrob D.K (q.φ ^ 2) := by
    have h := hq.isFrob.pow_mem_iff D.setting_le_conjugationFixedField (hun _)
    have := ((Nat.dvd_prime Nat.prime_two).1 ((h 2).1 (D.K1_le_K h2))).resolve_left fun e =>
      D.c_notMem_K (by simpa using mul_mem (inv_mem (D.K1_le_K h1)) ((h 1).2 (by rw [e])))
    exact this ▸ hq.isFrob.pow D.setting_le_conjugationFixedField (hun _)
  obtain ⟨e, he, t, ht, hN⟩ := exists_involution h1 (q.w.D ⊓ .centralizer {q.φ ^ 2})
    (q.w.isClosed_D.inter (Set.isClosed_centralizer _)) ⟨hq.isFrob.mem_D, Subgroup.mem_centralizer_singleton_iff.2 (by group)⟩
  have htK := D.K1_le_K ht
  have hξ' j : D.ξ j (t * q.φ ^ 2 * t⁻¹) = D.ξ j u / D.ξ (-j) u := by
    have := D.ξ_conj htK h2 j
    rw [D.act_K1 ht] at this
    rw [this, ← mul_inv_cancel_left ((u * D.c) ^ 2) (q.φ ^ 2), D.ξ_mul_K1 (D.K1_le_K (sq_mem_K1 (by simpa using hu))) (hwt hr2 j).1,
      ξ_sq hu, mul_eq_left]
    exact congrArg Prod.fst (hwt hr2 j).2
  have hm : (t • q.w).IsMoving := by simpa using hq.moving
  obtain ⟨τ, hI, hτ⟩ := Place.tame_surjOn hm.not_mem_pPlaces 1
  replace hF := hF.smul (g := t) htK
  have hd : Marked.IsDeep ⟨t • q.w, τ, t * q.φ ^ 2 * t⁻¹⟩ D.K :=
    ⟨⟨hm, ⟨⟨hI, D.K_fixed _ (hm.toAbsoluteGalois_eq_one_of_mem_inertia hI)⟩, fun _ _ => by rw [hτ]; exact one_dvd _⟩, hF⟩,
      (hF.isDeep_iff hm.not_mem_pPlaces).2 (by simp [heps, hε])⟩
  refine ⟨⟨_, hd, hτ, ⟨_, D.conj_mem_N (inv_mem D.c_mem_F) hN, ?_⟩, ?_, fun j hj => hξ' j ▸ hξ j hj⟩,
    fun h => hav t (.inl h), hξ', t, ht, _, (hwt hr2 0).1, ramKer_mono le_rfl Set.subset_union_left (hk.ge hr2), by simp⟩
  · convert (Place.conj_mem_D_smul (g := t)).2 he.1 using 1; group
  · have hc : e⁻¹ * q.φ ^ 2 * e = q.φ ^ 2 := by
      rw [mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.1 he.2]; group
    have : D.c * (t * (e⁻¹ * q.φ ^ 2 * e) * t⁻¹) * D.c⁻¹ * (t * q.φ ^ 2 * t⁻¹)⁻¹ ∈ D.N := by
      convert mul_mem (inv_mem hN) (D.conj_mem_N (D.K_le_F hF.mem) hN) using 1; group
    rwa [hc] at this
end PointWeights
end ArtinSoluble.R.Setting
