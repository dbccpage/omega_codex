import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {K' : PField p} [FiniteDimensional ℚ_[p] K']

theorem gal_injective : Function.Injective (gal (p := p)) :=
  (injective_iff_map_eq_one _).2 fun w h => by
  have := (WeilDegreesDigits.spec ⟨w, WeilDegreesDigits.mem_bot w⟩).2
  rw [(WeilDegreesDigits.eq_iff _ 1).2 ((map_one _).trans (congrArg QuotientGroup.mk (Subtype.ext h.symm))), Units.val_one, norm_one, one_pow, eq_comm,
    zpow_eq_one_iff_right₀ p.cast_nonneg WeilDegreesDigits.one_lt.ne', neg_eq_zero] at this
  exact Subtype.ext (Prod.ext h this)
theorem denseRange_weilToGalois : DenseRange (weilToGalois (K := K)) :=
  (ClassFieldTheory₃.dense K).mono fun _ h => h.elim fun _ => WeilDegreesDigits.exists_weil
theorem deg_surjective : Function.Surjective (deg (p := p)) :=
  fun n => by
  obtain ⟨w, h⟩ := WeilDegreesDigits.exists_deg (⊥ : PField p)
  exact ⟨w.1 ^ n, by simp [h]⟩
theorem exists_weil_iff (s : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : (∃ w, gal w = s ∧ deg w = n) ↔ HasDeg s n :=
  (WeilDegreesDigits.weil_iff s n).trans (WeilDegreesDigits.hasDeg_iff s n).symm
theorem exists_weil_emb (σ : Emb p K) : ∃ w : Weil p, ∀ x : K, gal w x = σ x := by
  let g : PadicAbsoluteGaloisGroup₂ p := .ofBijective (σ.liftNormal (PadicAlgCl p)) (Algebra.IsAlgebraic.algHom_bijective _)
  obtain ⟨w, h⟩ := (denseRange_weilToGalois (K := (⊥ : PField p))).exists_mem_open
    (K.fixingSubgroup_isOpen.preimage ((continuous_const (y := g⁻¹)).mul continuous_subtype_val)) ⟨⟨g, by simp⟩, by simp⟩
  exact ⟨w, fun x => (g.symm_apply_eq.1 (h x)).trans (σ.liftNormal_commutes (PadicAlgCl p) x)⟩
theorem isOpen_inertia : IsOpen (inertia K : Set (Weil p)) :=
  (WeilDegreesDigits.isOpen_weil K).inter WeilDegreesDigits.isOpen_deg
instance : CompactSpace (inertia K) := (isCompact_iff_compactSpace (s := (inertia K : Set (Weil p)))).1
  (WeilDegreesDigits.isCompact_deg.inter_left ((weil K).isClosed_of_isOpen (WeilDegreesDigits.isOpen_weil K)))
theorem hasBasis_inertia :
    (𝓝 (1 : Weil p)).HasBasis (fun L : PField p => FiniteDimensional ℚ_[p] L ∧ IsGalois ℚ_[p] L) fun L => inertia L := by
  refine ⟨fun S => ⟨fun h => ?_, fun ⟨L, ⟨_, _⟩, h⟩ => mem_of_superset (isOpen_inertia.mem_nhds (one_mem _)) h⟩⟩
  obtain ⟨T, m, l⟩ := (mem_nhds_subtype (weilPairs p : Set (PadicAbsoluteGaloisGroup₂ p × Multiplicative ℤ)) (1 : weilPairs p) S).1 h
  obtain ⟨A, a, B, b, k⟩ := mem_nhds_prod_iff.1 m
  obtain ⟨L, f, _, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ_[p] (PadicAlgCl p) A).1 a
  exact ⟨L, ⟨f, {}⟩, fun w h => l (k ⟨hL h.1, Set.mem_of_eq_of_mem h.2 (mem_of_mem_nhds b)⟩)⟩

def IsFrob (Φ : weil K) : Prop := 0 < deg Φ.1 ∧ ∀ w : weil K, deg Φ.1 ∣ deg w.1

variable (K) in
theorem exists_isFrob : ∃ Φ : weil K, IsFrob Φ := by
  obtain ⟨_, ⟨pos, Φ, rfl⟩, min⟩ := Int.exists_least_of_bdd (P := fun d => 0 < d ∧ ∃ w : weil K, deg w.1 = d) ⟨0, fun _ h => h.1.le⟩
    ⟨_, Nat.cast_pos.2 Module.finrank_pos, WeilDegreesDigits.exists_deg K⟩
  refine ⟨Φ, pos, fun w => Int.dvd_of_emod_eq_zero (by_contra fun n => (Int.emod_lt_of_pos (deg w.1) pos).not_ge ?_)⟩
  exact min _ ⟨(Int.emod_nonneg _ pos.ne').lt_of_ne' n, w * (Φ ^ (deg w.1 / deg Φ.1))⁻¹, by simp [Int.emod_def]; ring⟩
theorem side_eq [HasQuad K] {σ : Emb p K} {w : Weil p} (h : ∀ x : K, gal w x = σ x) : side σ = !(deg w).bodd := by
  have : (∀ x : K, x ^ p ^ 2 = x → σ x = x) ↔ Even (deg w) := Iff.trans
    ⟨fun k x e => (h ⟨x, HasQuad.mem x e⟩).trans (k _ (Subtype.ext e)), fun k x e => (h x).symm.trans (k x (congrArg Subtype.val e))⟩ (WeilDegreesDigits.even_iff w)
  have b := (deg w).bodd_add_div2
  rw [Bool.eq_iff_iff, side, @decide_eq_true_iff _ (_), this, Int.even_iff]
  cases e : (deg w).bodd <;> simp [e] at b ⊢ <;> omega
theorem even_deg [HasQuad K] (w : weil K) : Even (deg w.1) :=
  (WeilDegreesDigits.even_iff _).1 fun x e => w.2 ⟨x, HasQuad.mem x e⟩
theorem IsFrob.card {Φ : weil K} (h : IsFrob Φ) (d : ℤ) :
    Nat.card {σ : Emb p K // ∃ w : Weil p, deg w = d ∧ ∀ x : K, gal w x = σ x} * deg Φ.1 = Module.finrank ℚ_[p] K := by
  obtain ⟨f, hf⟩ := Int.eq_ofNat_of_zero_le h.1.le
  choose φ hφ using fun i : ZMod f => deg_surjective (p := p) i.cast
  rw [hf, ← Nat.cast_mul, ← Nat.card_zmod f, ← Nat.card_prod, ← AlgHom.card ℚ_[p] K (PadicAlgCl p), ← Nat.card_eq_fintype_card, Nat.cast_inj]
  refine Nat.card_eq_of_bijective (fun x => (gal (φ x.2)).toAlgHom.comp x.1.1) ⟨?_, fun σ => ?_⟩
  · rintro ⟨⟨σ, v, dv, hv⟩, i⟩ ⟨⟨τ, w, dw, hw⟩, j⟩ e
    have e : ∀ x, gal (φ i) (σ x) = gal (φ j) (τ x) := DFunLike.congr_fun e
    have := h.2 ⟨(φ j * w)⁻¹ * (φ i * v), WeilDegreesDigits.inv_mul_mem.2 fun x => by simp [hv, hw, e]⟩
    rw [hf, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simp [hφ, dv, dw] at this
    obtain rfl : i = j := by linear_combination this
    obtain rfl : σ = τ := AlgHom.ext fun x => (gal _).injective (e x)
    rfl
  obtain ⟨w, hw⟩ := exists_weil_emb σ
  obtain ⟨i, k, hk⟩ : ∃ i, deg Φ.1 ∣ deg (φ i) + d - deg w := ⟨deg w - d, by rw [hf, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hφ]⟩
  refine ⟨⟨⟨(gal (φ i)⁻¹).toAlgHom.comp σ, (φ i)⁻¹ * w * (Φ ^ k).1, by simp; linarith, fun x => ?_⟩, i⟩, by ext; simp⟩
  exact congrArg (gal (φ i)⁻¹) ((congrArg (gal w) ((Φ ^ k).2 x)).trans (hw x))

theorem recip_eq_iff (w : weil K) (u : Kˣ) : recip w = u ↔ artin K u = QuotientGroup.mk (weilToGalois w) :=
  WeilDegreesDigits.eq_iff w u
theorem recip_surjective : Function.Surjective (recip (K := K)) :=
  WeilDegreesDigits.surj
theorem isOpenMap_recip : IsOpenMap (recip (K := K)) := by
  have := FiniteDimensional.proper ℚ_[p] K
  choose φ h using deg_surjective (p := p)
  have : SigmaCompactSpace (Weil p) := .of_countable (Set.range fun n => (φ n * ·) '' {w | deg w = 0}) (Set.countable_range _)
    (Set.forall_mem_range.2 fun _ => WeilDegreesDigits.isCompact_deg.image (by fun_prop))
    (Set.eq_univ_of_forall fun w => ⟨_, ⟨deg w, rfl⟩, by simp [h]⟩)
  have : SigmaCompactSpace (weil K) := ((weil K).isClosed_of_isOpen (WeilDegreesDigits.isOpen_weil K)).sigmaCompactSpace
  exact recip.toMonoidHom.isOpenMap_of_sigmaCompact WeilDegreesDigits.surj recip.continuous
theorem norm_recip (w : weil K) : ‖(recip w : K)‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ (-deg w.1) :=
  (WeilDegreesDigits.spec w).2
theorem algNorm_recip (w : weil K) : Algebra.norm ℚ_[p] (recip w : K) = ((cyc w.1 : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ deg w.1 := by
  have := norm_recip w
  rw [← ClassFieldTheory₃.norm_norm, Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.2 (Units.ne_zero _)),
    zpow_right_inj₀ (one_pos.trans WeilDegreesDigits.one_lt) WeilDegreesDigits.one_lt.ne'] at this
  rw [show ((cyc w.1 : ℤ_[p]) : ℚ_[p]) = _ from ClassFieldTheory₃.cyclotomic (WeilDegreesDigits.spec w).1, this, mul_assoc, zpow_neg_mul_zpow_self _ (NeZero.ne _), mul_one]
theorem onUnits_recip {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G] (φ : K.fixingSubgroup →ₜ* G) (w : weil K) :
    onUnits φ (recip w) = φ (weilToGalois w) :=
  ClassFieldTheory₃.onUnits_eq φ (WeilDegreesDigits.spec w).1

def normAlong (j : K →ₐ[ℚ_[p]] K') : K'ˣ →* Kˣ := letI := j.toAlgebra; Units.map (Algebra.norm K)

variable {s : Weil p} {j : K →ₐ[ℚ_[p]] K'} {R : Type} [NormedCommRing R]

theorem conj_mem (h : ∀ x : K, gal s x = j x) (w : weil K') : s⁻¹ * w * s ∈ weil K := by
  rw [mul_assoc, WeilDegreesDigits.inv_mul_mem]
  intro x; rw [map_mul, AlgEquiv.mul_apply, h]; exact w.2 (j x)
theorem recip_conj (h : ∀ x : K, gal s x = j x) (w : weil K') : recip ⟨_, conj_mem h w⟩ = normAlong j (recip w) := by
  obtain ⟨M, e, hM, he⟩ : ∃ (M : PField p) (e : K ≃ₐ[ℚ_[p]] M), K.map (gal s).toAlgHom = M ∧ ∀ x, (e x).1 = gal s x :=
    ⟨_, K.equivMap (gal s).toAlgHom, rfl, fun _ => rfl⟩
  have := e.toLinearEquiv.finiteDimensional
  have le : M ≤ K' := by rw [← hM]; rintro _ ⟨x, m, rfl⟩; exact Set.mem_of_eq_of_mem (s := (K' : Set _)) (h ⟨x, m⟩) (j _).2
  obtain ⟨t, ht, a⟩ := ClassFieldTheory₃.artin_conj (v := Units.mapEquiv e.toMulEquiv (recip ⟨_, conj_mem h w⟩)) (gal s) hM (WeilDegreesDigits.spec ⟨_, conj_mem h w⟩).1 (he _)
  have := congrArg Units.val (WeilDegreesDigits.inj (a.trans (ClassFieldTheory₃.artin_norm le (WeilDegreesDigits.spec w).1 (ht.trans (show gal (s * (s⁻¹ * w.1 * s) * s⁻¹) = gal w.1 by group))).symm))
  let := j.toAlgebra; let := (IntermediateField.inclusion le).toAlgebra
  exact Units.ext (e.injective (Eq.trans ‹_› (Algebra.norm_eq_of_ringEquiv (C := K') e.toRingEquiv
    (RingHom.ext fun x => Subtype.ext ((he x).trans (h x))) (recip w).1).symm))

theorem conj_ofChar (h : ∀ x : K, gal s x = j x) {δ : Kˣ →ₜ* Rˣ} {δ' : K'ˣ →ₜ* Rˣ} (e : ∀ u, δ' u = δ (normAlong j u)) :
    Conj s (ofChar δ) (ofChar δ') := ⟨conj_mem h, fun w => by ext; simp [e, recip_conj h]⟩

end ArtinSoluble.L.Blk
