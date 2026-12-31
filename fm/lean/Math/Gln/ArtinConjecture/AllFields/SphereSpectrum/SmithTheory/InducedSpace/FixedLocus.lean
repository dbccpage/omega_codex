import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.Basic
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LayerDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa Topology Function Space
variable {p N : ℕ} {K L G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Group G] [MulSemiringAction G L]
  {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G} {θ₀ : Torus N K →* Equiv.Perm Q₀}
  {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n : Equiv.Perm Q}

theorem map_of (h : IsOver X T θ₀ Y S θ i m) (g a q) : (mk X T θ₀ a q).map Y S θ g i m = mk Y S θ (g * adelicGeneralLinearMap i a) (m q) :=
  congr_mk (fun a q => mk Y S θ (g * adelicGeneralLinearMap i a) (m q))
    (fun a q b t k => by rw [map_mul, adelicGeneralLinearMap_part, h.lev, ← mul_assoc, mk_flag ((isTri_adelicGeneralLinearMap h.side).2 k), h.eqv])
    (fun a q u k => by rw [map_mul, adelicGeneralLinearMap_part, Set.preimage_compl, h.lev, ← mul_assoc, mk_lat ((adelicGeneralLinearMap_mem_cong i).2 k)]) (mk_out (mk X T θ₀ a q))

theorem continuous_map (h : IsOver X T θ₀ Y S θ i m) (g) : Continuous fun y : Space X T θ₀ => y.map Y S θ g i m := continuous_of fun q => by
  simp only [map_of h]; exact (continuous_mk _).comp ((isClosedEmbedding_adelicGeneralLinearMap i).continuous.const_mul g)

theorem adelicGeneralLinearMap_lat (h : below i ⁻¹' T = S) {a : GA K N} : part Sᶜ (adelicGeneralLinearMap i a) ∈ cong p L N ↔ part Tᶜ a ∈ cong p K N := by
  rw [← adelicGeneralLinearMap_mem_cong i, adelicGeneralLinearMap_part, Set.preimage_compl, h]

theorem adelicGeneralLinearMap_mem_stabiliser_iff (h : below i ⁻¹' T = S) {a : GA K N} : adelicGeneralLinearMap i a ∈ standardFlagStabilizer p N S ↔ a ∈ standardFlagStabilizer p N T := by
  rw [mem_stb_iff_part_mem, mem_stb_iff_part_mem, adelicGeneralLinearMap_lat h, ← h, ← adelicGeneralLinearMap_part]
  generalize part T a = b
  exact and_congr_left' (forall₃_congr fun j k _ => map_eq_zero_iff (finiteAdeleEmbeddingMap i) (isClosedEmbedding_finiteAdeleEmbeddingMap i).injective (x := b.val j k))

theorem map_lat (h : IsOver X T θ₀ Y S θ i m) (g) (y z : Space X T θ₀) : (y.map Y S θ g i m).lat = (z.map Y S θ g i m).lat ↔ y.lat = z.lat := by
  obtain ⟨a, q, rfl⟩ := mk_surjective y
  obtain ⟨b, r, rfl⟩ := mk_surjective z
  simp only [map_of h, lat_of, lat_iff]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, adelicGeneralLinearMap_lat h.lev]

theorem exists_mk_iff {a b : GA L N} (q) : (∃ r, mk Y S θ a q = mk Y S θ b r) ↔ b⁻¹ * a ∈ standardFlagStabilizer p N S :=
  ⟨fun ⟨r, e⟩ => by obtain ⟨h, rfl, -⟩ := mk_eq.1 e; rw [inv_mul_cancel_left]; exact h.2,
    fun h => ⟨_, mk_eq.2 ⟨⟨_, h⟩, (mul_inv_cancel_left ..).symm, rfl⟩⟩⟩

theorem map_inj (h : IsOver X T θ₀ Y S θ i m) (inj : Injective m) : Injective fun y : Space X T θ₀ => y.map Y S θ 1 i m := fun y z e => by
  obtain ⟨b, r, rfl⟩ := mk_surjective z
  obtain ⟨q, rfl⟩ : ∃ q, y = mk X T θ₀ b q := by
    obtain ⟨a, q, rfl⟩ := mk_surjective y
    simp only [map_of h, one_mul] at e
    rw [exists_mk_iff, ← adelicGeneralLinearMap_mem_stabiliser_iff h.lev, map_mul, map_inv]
    exact (exists_mk_iff _).1 ⟨_, e⟩
  simp only [map_of h] at e
  rw [inj (mk_inj _ e)]

theorem smooth_of (h : IsOver X T θ₀ Y S θ i m) (inj : Injective m) (sm : Smooth S θ) : Smooth T θ₀ := by
  have : Continuous fun t : Torus N K => ideleMap i ∘ t :=
    continuous_pi fun j => (Continuous.units_map (finiteAdeleEmbeddingMap i).toMonoidHom (continuous_finiteAdeleEmbeddingMap i)).comp (continuous_apply j)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ((IsLocallyConstant.comp_continuous sm this).eventually_eq t).mono fun s e => ?_
  exact Equiv.ext fun q => inj (by rw [h.eqv, h.eqv]; exact Equiv.congr_fun e _)

variable [Fact p.Prime]

theorem closedEmbedding (h : IsFix X T Y S i σ θ₀ θ m n) : IsClosedEmbedding fun y : Space X T θ₀ => y.map Y S θ 1 i m := by
  have := h.finite
  have := Finite.of_injective m h.inj
  have := separated Y h.smooth
  have c := continuous_map h.emb 1
  refine .of_continuous_injective_isClosedMap c (map_inj h.emb h.inj) (isProperMap_iff_isCompact_preimage.2 ⟨c, fun C k => ?_⟩).isClosedMap
  refine ((k.image continuous_lat).finite_of_discrete.isCompact_biUnion (f := fun x => {y : Space X T θ₀ | (y.map Y S θ 1 i m).lat = x})
    fun x _ => ?_).of_isClosed_subset (k.isClosed.preimage c) fun y hy => Set.mem_biUnion ⟨_, hy, rfl⟩ rfl
  obtain e | ⟨y, rfl⟩ := Set.eq_empty_or_nonempty {y : Space X T θ₀ | (y.map Y S θ 1 i m).lat = x}
  · rw [e]; exact isCompact_empty
  · simp only [map_lat h.emb]; exact proper_lat isCompact_singleton

theorem descend (h : BrauerQuotient.IsLayer X T Y S i σ) {a : GA L N} (st : a⁻¹ * adelicGeneralLinearMap (gal L σ) a ∈ standardFlagStabilizer p N S) : ∃ b, a⁻¹ * adelicGeneralLinearMap i b ∈ standardFlagStabilizer p N S := by
  have H (τ : Subgroup.zpowers σ) : a⁻¹ * adelicGeneralLinearMap (gal L τ) a ∈ standardFlagStabilizer p N S := by
    obtain ⟨j, e : σ ^ j = _⟩ := (orderOf_pos_iff.1 (h.order ▸ NeZero.pos p)).mem_powers_iff_mem_zpowers.2 τ.2
    rw [show gal L τ = gal L τ.1 from rfl, ← e]
    clear e
    induction j with
    | zero => rw [pow_zero, gal_one, adelicGeneralLinearMap_id, inv_mul_cancel]; exact one_mem _
    | succ j ih =>
      have := mul_mem st ((adelicGeneralLinearMap_mem_stabiliser_iff (h.up.stable σ)).2 ih)
      rwa [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, ← adelicGeneralLinearMap_comp, ← gal_mul, ← pow_succ'] at this
  obtain ⟨b, hb⟩ : ∃ b, part S (a⁻¹ * adelicGeneralLinearMap i b) ∈ borel₂ N L := h.fixed.flag T h.places h.lev.finite fun τ => (mem_stb_iff_part_mem.1 (H τ)).1
  obtain ⟨c, hc⟩ := h.fixed.lattice T h.places h.unram fun τ => cong_anti (one_dvd p) (mem_stb_iff_part_mem.1 (H τ)).2
  have hc := part_mem_cong_of_tame (p := p) (T := Sᶜ) (fun v n w => n (h.up.wild w)) hc
  refine ⟨part T b * part Tᶜ c, ?_⟩
  rw [map_mul, adelicGeneralLinearMap_part, adelicGeneralLinearMap_part, Set.preimage_compl, h.places, mem_stb_iff_part_mem]
  exact ⟨by simpa [part_part] using hb, by simpa [part_part] using hc⟩

theorem range_eq (h : IsFix X T Y S i σ θ₀ θ m n) (z : Space Y S θ) :
    (∃ y : Space X T θ₀, y.map Y S θ 1 i m = z) ↔ z.map Y S θ 1 (gal L σ) n = z := by
  have H (b : GA K N) : adelicGeneralLinearMap (gal L σ) (adelicGeneralLinearMap i b) = adelicGeneralLinearMap i b := by
    rw [← adelicGeneralLinearMap_comp, show (gal L σ).comp i = i from RingHom.ext fun x => (h.layer.fixed.range _).1 ⟨x, rfl⟩ ⟨σ, Subgroup.mem_zpowers σ⟩]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, q, rfl⟩ := mk_surjective y
    rw [map_of h.emb, map_of h.gal, one_mul, one_mul, H, (h.fixed _).1 ⟨q, rfl⟩]
  intro e
  obtain ⟨b, q, rfl⟩ : ∃ b q, z = mk Y S θ (adelicGeneralLinearMap i b) q := by
    obtain ⟨a, q, rfl⟩ := mk_surjective z
    rw [map_of h.gal, one_mul] at e
    obtain ⟨b, hb⟩ := descend h.layer ((exists_mk_iff _).1 ⟨_, e⟩)
    exact ⟨b, (exists_mk_iff q).2 (by simpa only [mul_inv_rev, inv_inv] using inv_mem hb)⟩
  rw [map_of h.gal, one_mul, H] at e
  obtain ⟨q, rfl⟩ := (h.fixed q).2 (mk_inj _ e)
  exact ⟨mk X T θ₀ b q, by rw [map_of h.emb, one_mul]⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
