import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.IdealsAndMinors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.AbelianLayers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.R.Divides
open Setting Iwasawa IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {S : Set (Place p)} {L L' : D.Layer}

def Inside (S : Set (Place p)) (L : D.Layer) : Prop := ∀ g : D.GK, ↑g ∈ D.Kω → toCl _ S g = 1 → ↑g ∈ L.U

theorem Inside.mono (h : Inside S L) (hL : L ≤ L') : Inside S L' := fun g a b => hL (h g a b)
theorem Inside.inf (h : Inside S L) (h' : Inside S L') : Inside S (L ⊓ L') := fun g a b => ⟨h g a b, h' g a b⟩

theorem Inside.abelian (H : Inside S L) : L.Abelian := fun g hg h hh => by
  refine H (⟨g, hg⟩ * ⟨h, hh⟩ * ⟨g, hg⟩⁻¹ * ⟨h, hh⟩⁻¹) (D.mem_Kω.2 ⟨Subtype.prop _, ?_⟩) ?_ <;>
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]

theorem Inside.unram (H : Inside S L) : UnramOutside D.K L.U S := fun w hw g hg =>
  H ⟨g, hg.2⟩ (D.K1_le_Kω (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩))
    ((cl_coe _).symm.trans (cl_eq_one_of_mem_I hw hg.1))

theorem Inside.splits (H : Inside S L) {Q : Finset D.Probe} (hQ : L'.Splits Q)
    (h : ∀ q ∈ Q, cl D.K S q.φ = 1) : L.Splits Q :=
  ⟨hQ.distinct, fun q hq => (q.split_iff L).2 (H q.φK (D.K1_le_Kω q.φ_mem_K1) ((cl_coe _).symm.trans (h q hq)))⟩

variable (p) in
noncomputable def epsMod (k : ℕ) : 𝔾 p →* ZMod (p ^ k) :=
  (PadicInt.toZModPow k).toMonoidHom.comp ((Units.coeHom _).comp (eps p).toMonoidHom)

theorem epsMod_apply (k : ℕ) (g : 𝔾 p) : epsMod p k g = PadicInt.toZModPow k (eps p g : ℤ_[p]) := rfl

theorem isLocallyConstant_epsMod (k : ℕ) : IsLocallyConstant (epsMod p k) := by
  refine IsLocallyConstant.comp_continuous (g := PadicInt.toZModPow (p := p) k) ?_
    (Units.continuous_val.comp (eps p).continuous)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-k))] with y hy
  rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]

theorem epsMod_succ {k : ℕ} {g h : 𝔾 p} (e : epsMod p (k + 1) g = epsMod p (k + 1) h) :
    epsMod p k g = epsMod p k h := by
  simp only [epsMod_apply] at e ⊢
  rw [← PadicInt.cast_toZModPow k (k + 1) k.le_succ, e, PadicInt.cast_toZModPow k (k + 1) k.le_succ]

theorem epsMod_pow {g : 𝔾 p} (hg : g ∈ D.K) (k : ℕ) : epsMod p k g ^ p ^ k = 1 := by
  have h : (p : ℤ_[p]) ∣ (eps p g : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g hg]
  rw [epsMod_apply, ← map_pow, ← map_one (PadicInt.toZModPow (p := p) k), ← RingHom.sub_mem_ker_iff,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simpa using (pow_dvd_pow _ k.le_succ).trans (dvd_sub_pow_of_dvd_sub h k)

theorem eps_eq_one_of_toCl (hS : pPlaces p ⊆ S) {g : D.GK} (hg : toCl _ S g = 1) : eps p g = 1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun k => ?_)
  rw [Units.val_one, map_one]
  have h1 : g ∈ clKer D.K.toSubgroup S := (QuotientGroup.eq_one_iff g).1 hg
  change g ∈ ((epsMod p k).comp D.K.toSubgroup.subtype).ker
  refine Subgroup.mem_sInf.1 h1 _
    ⟨((isLocallyConstant_epsMod k).isOpen_fiber 1).preimage continuous_subtype_val, ?_,
      ⟨k, fun x => (map_pow _ _ _).trans (epsMod_pow x.2 k)⟩, fun w hw x hx => ?_⟩
  · rw [← MonoidHom.ker_toHomUnits]; exact Abelianization.commutator_subset_ker _
  · simp [epsMod_apply, Place.eps_eq_one_of_mem_I (fun h => hw (hS h)) (Subgroup.mem_subgroupOf.1 hx)]

variable (D) in
theorem exists_generator : ∃ γ ∈ D.Kω, ¬ IsOfFinOrder (eps p γ) ∧
    ∀ H : LimitField p, ∀ x ∈ H, eps p x = eps p γ ^ 2 → ∀ g ∈ D.Kω, ∃ l ∈ H, eps p l = eps p g := by
  have cpt : ∀ (H : LimitField p) (P : ∀ k, ZMod (p ^ k) → Prop),
      (∀ k g, P (k + 1) (epsMod p _ g) → P k (epsMod p k g)) → (∀ k, ∃ g ∈ H, P k (epsMod p k g)) →
      ∃ g ∈ H, ∀ k, P k (epsMod p k g) := fun H P h1 h2 => by
    have hc : ∀ k, IsClosed {g | g ∈ H ∧ P k (epsMod p k g)} := fun k =>
      H.isClosed.inter ⟨isLocallyConstant_epsMod k {a | P k a}ᶜ⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => {g | g ∈ H ∧ P k (epsMod p k g)}) (fun k g h => ⟨h.1, h1 k g h.2⟩) h2 (hc 0).isCompact hc
    rw [Set.mem_iInter] at hg
    exact ⟨g, (hg 0).1, fun k => (hg k).2⟩
  obtain ⟨γ, hγ, h⟩ := cpt D.Kω (fun k a => ∀ g ∈ D.Kω, ∃ n : ℕ, a ^ n = epsMod p k g)
    (fun k x h g hg => (h g hg).imp fun n => by simp only [← map_pow]; exact epsMod_succ) fun k => by
      have := ZMod.isCyclic_units_of_prime_pow p hp.out D.p_ne_two k
      obtain ⟨⟨_, z, hz, rfl⟩, h⟩ := IsCyclic.exists_monoid_generator (α := D.Kω.toSubgroup.map (epsMod p k).toHomUnits)
      refine ⟨z, hz, fun g hg => ?_⟩
      obtain ⟨n, hn⟩ := h ⟨_, g, hg, rfl⟩
      exact ⟨n, congr($hn.1.1)⟩
  refine ⟨γ, hγ, fun hf => ?_, fun H x hx he g hg => ?_⟩
  · obtain ⟨n, hn, hf⟩ := hf.exists_pow_eq_one
    obtain ⟨a, ha⟩ : IsUnit ((p + 1 : ℕ) : ℤ_[p]) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
    obtain ⟨g, rfl⟩ := eps_surjective a
    obtain ⟨m, hm, -, hg⟩ := D.Kω.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
    have : (eps p (g ^ m) : ℤ_[p]) ^ n = 1 := PadicInt.ext_of_toZModPow.1 fun k => by
      obtain ⟨j, hj⟩ := h k _ hg
      rw [map_pow, ← epsMod_apply, ← hj, pow_right_comm, epsMod_apply, ← map_pow, ← Units.val_pow_eq_pow_val, hf]
      simp
    rw [map_pow, Units.val_pow_eq_pow_val, ha] at this
    have : ((p + 1) ^ m) ^ n = 1 := by exact_mod_cast this
    simp [hm.ne', hn.ne', hp.out.ne_zero] at this
  · obtain ⟨l, hl, h⟩ := cpt H (fun k a => a = epsMod p k g) (fun _ _ => epsMod_succ) fun k => by
      obtain ⟨n, hn⟩ := h k g hg
      obtain ⟨j, hj⟩ := D.p_odd.pow (n := k)
      have h1 : epsMod p k x = epsMod p k γ ^ 2 := by simp [epsMod_apply, he]
      refine ⟨(x ^ (j + 1)) ^ n, pow_mem (pow_mem hx _) _, ?_⟩
      rw [map_pow, map_pow, h1, ← pow_mul _ 2, show 2 * (j + 1) = p ^ k + 1 by omega, pow_succ,
        epsMod_pow (D.Kω_le_K hγ), one_mul, hn]
    exact ⟨l, hl, Units.ext (PadicInt.ext_of_toZModPow.1 h)⟩

variable [IsFiniteZpModule p (Cl D.K S)] {A : Type} [CommRing A] [PComplete p A]

theorem eq_zero_of_safe (f : ℤ_[p] →+* A) (hS : D.IsLarge S) (hc : D.CStable S) (ht : ∃ w ∈ S, w ∉ pPlaces p)
    {z : Iwasawa A (Cl D.K S)} (hz : ∀ (L : D.Layer) (V : OpenSubgroup (Cl D.K S)), Inside S L → L.Safe →
      (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ V) → proj V z = 0) : z = 0 := by
  obtain ⟨γ, hγ, hf, hgen⟩ := exists_generator D
  obtain ⟨γ, rfl⟩ : ∃ x : D.GK, ↑x = γ := ⟨⟨γ, D.Kω_le_K hγ⟩, rfl⟩
  obtain ⟨τ, hτ, hε, hτf⟩ : ∃ τ : D.GK, ↑τ ∈ D.Kω ∧ eps p τ = 1 ∧ ¬ IsOfFinOrder (toCl _ S (τ * D.cK τ)) := by
    obtain ⟨w, hw, hwp⟩ := ht
    obtain ⟨q, rfl, hq⟩ := (hS.deep w hw hwp).1.exists_marked D.K
    obtain ⟨F, h1, h2⟩ := hS.L1 S hS.toIsGoodModulus le_rfl q ⟨hq, hS.deep _ hw hwp⟩ hw _
      (hS.good _ hw hwp).c_notMem_prime
    have hτ := hq.isTau.1
    refine ⟨⟨q.τ, hτ.2⟩, D.K1_le_Kω (D.K1_unram q.w ⟨hτ.1, D.K_le_F hτ.2⟩),
      Place.eps_eq_one_of_mem_I hwp hτ.1, fun H => ?_⟩
    obtain ⟨n, hn, H⟩ := H.exists_pow_eq_one
    replace H := congr((F $H).toAdd)
    rw [map_mul, ← cl_coe, ← cl_coe, map_pow, map_mul, coe_conj_complexConjugation, h1, h2 _ (Place.conj_mem_I_smul.2 hτ.1)] at H
    simp [hn.ne'] at H
  have hεc : ∀ g : D.GK, eps p (D.cK g) = eps p g := fun g => by simp
  have hcc : ∀ g : D.GK, toCl _ S (D.cK (D.cK g)) = toCl _ S g := fun g => by
    rw [show D.cK (D.cK g) = ⟨_, D.N_le_K D.c_sq⟩ * g * ⟨_, D.N_le_K D.c_sq⟩⁻¹ from
      Subtype.ext (by simp [mul_assoc]), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have hcl : ∀ g : D.GK, toCl _ S g = 1 → toCl _ S (D.cK g) = 1 := fun g hg => by
    rw [← cl_coe, coe_conj_complexConjugation, ← Cl.conj_cl (T := S) (L := D.K) (fun _ => D.conj_mem_K D.c_mem_F)
      (fun w => ((hc.isStable hS.stable).smul_mem_iff D.conjugation_mem_conjugationFixedField).1) g.2, cl_coe, hg, map_one]
  have hcs : IsClosed {g : D.GK | eps p g = 1} :=
    isClosed_eq ((eps p).continuous.comp continuous_subtype_val) continuous_const
  refine eq_zero_of_lines f (g := toCl _ S (γ * D.cK γ)) (((epsKer p).subgroupOf D.K).map (toCl _ S).toMonoidHom)
    (hcs.isCompact.image (toCl D.K.toSubgroup S).continuous).isClosed ⟨τ * D.cK τ, by simp [Subgroup.mem_subgroupOf, hε], rfl⟩ hτf ?_
    fun i U hU => ?_
  · rintro n hn ⟨x, hx : eps p x = 1, he : toCl _ S x = _⟩
    have := eps_eq_one_of_toCl hS.pPlaces_subset (g := (γ * D.cK γ) ^ n / x) (by rw [map_div, map_pow, he, div_self'])
    refine hf (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, ?_⟩)
    simpa [hx, pow_mul, sq] using this
  obtain ⟨L, hLa, hL⟩ := exists_layer (D := D) (toCl _ S) U fun w hw hb g hg =>
    have := (cl_coe (S := S) g).symm.trans (cl_eq_one_of_mem_I (fun h => hb (hS.good w h hw)) hg)
    ⟨this, hcl g this⟩
  refine hz L U (fun g h1 h2 => (hL g).2 ⟨h1, h2 ▸ one_mem _, hcl g h2 ▸ one_mem _⟩)
    (hLa.safe_iff.2 (hgen L.U _ ((hL (γ * D.cK γ * (τ * D.cK τ) ^ i)).2 ⟨?_, ?_, ?_⟩) (by simp [hε, sq])))
    fun g hg => ((hL g).1 hg).2.1
  · exact mul_mem (mul_mem hγ (D.conj_mem_Kω D.c_mem_F hγ)) (pow_mem (mul_mem hτ (D.conj_mem_Kω D.c_mem_F hτ)) i)
  · simpa using hU
  · simpa [hcc, mul_comm] using hU

theorem exists_safe_bound [IsArtinianRing A] [IsLocalRing A] (f : ℤ_[p] →+* A) (hS : D.IsLarge S)
    (hc : D.CStable S) (ht : ∃ w ∈ S, w ∉ pPlaces p) (U : OpenSubgroup (Cl D.K S)) :
    ∃ L' : D.Layer, Inside S L' ∧ ∀ z : Iwasawa A (Cl D.K S),
      (∀ (L : D.Layer) (V : OpenSubgroup (Cl D.K S)), L' ≤ L → L.Safe →
        (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ V) → proj V z = 0) → proj U z = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, maximalIdeal (Iwasawa A (Cl D.K S)) ^ n ≤ RingHom.ker (proj (A := A) U) := by
    have : IsArtinianRing (Level A U) := .of_finite A _
    have := (Ideal.quotientKerAlgEquivOfSurjective (proj_surjective (A := A) U)).symm.toRingEquiv.isArtinianRing
    exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _
  obtain ⟨J, hJ⟩ : ∃ J : {L : D.Layer // Inside S L} → Ideal (Iwasawa A (Cl D.K S)), ∀ L' z, z ∈ J L' ↔
      ∀ (L : D.Layer) (V : OpenSubgroup (Cl D.K S)), L'.1 ≤ L → L.Safe →
        (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ V) → proj V z = 0 := by
    simp only [← RingHom.mem_ker, ← Ideal.mem_iInf]
    exact ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨L', h⟩ := CA.chevalley J (fun a b => ⟨⟨_, a.2.inf b.2⟩,
      fun z hz => (hJ _ _).2 fun L V h => (hJ _ _).1 hz L V (inf_le_left.trans h),
      fun z hz => (hJ _ _).2 fun L V h => (hJ _ _).1 hz L V (inf_le_right.trans h)⟩)
    (eq_bot_iff.2 fun z hz => eq_zero_of_safe f hS hc ht fun L V hL =>
      (hJ _ _).1 (Ideal.mem_iInf.1 hz ⟨L, hL⟩) L V le_rfl) n
  exact ⟨L'.1, L'.2, fun z hz => hn (h ((hJ _ _).2 hz))⟩

end ArtinSoluble.R.Divides
