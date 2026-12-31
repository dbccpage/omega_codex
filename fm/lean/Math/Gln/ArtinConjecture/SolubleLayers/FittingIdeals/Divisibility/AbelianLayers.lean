import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
namespace ArtinSoluble.R.Divides
open Setting Filter
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem exists_layer (φ : D.GK →ₜ* G) (U : OpenSubgroup G)
    (hφ : ∀ w ∉ pPlaces p, ¬ D.Good w → ∀ g : D.GK, ↑g ∈ w.I → φ g = 1 ∧ φ (D.cK g) = 1) :
    ∃ L : D.Layer, L.Abelian ∧ ∀ g : D.GK, ↑g ∈ L.U ↔ ↑g ∈ D.Kω ∧ φ g ∈ U ∧ φ (D.cK g) ∈ U := by
  have ex : ∀ ψ : D.GK →ₜ* G, ∃ H : LimitField p, ∀ g : D.GK, ↑g ∈ H ↔ ψ g ∈ U := fun ψ =>
    ⟨⟨(U.toSubgroup.comap ψ.toMonoidHom).map (Subgroup.subtype _),
      D.K.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage ψ.continuous)⟩,
      fun g => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)⟩
  obtain ⟨H, hω, hH⟩ : ∃ H : LimitField p, H ≤ D.Kω ∧
      ∀ g : D.GK, ↑g ∈ H ↔ ↑g ∈ D.Kω ∧ φ g ∈ U ∧ φ (D.cK g) ∈ U := by
    obtain ⟨H₁, h₁⟩ := ex φ
    obtain ⟨H₂, h₂⟩ := ex (φ.comp D.cK)
    exact ⟨D.Kω ⊓ (H₁ ⊓ H₂), inf_le_left, fun g => and_congr_right' (and_congr (h₁ g) (h₂ g))⟩
  have hK : ∀ g ∈ D.K, ∀ x ∈ H, g * x * g⁻¹ ∈ H := fun g hg x hx => by
    have hx' := D.Kω_le_K (hω hx)
    refine (hH (⟨g, hg⟩ * ⟨x, hx'⟩ * ⟨g, hg⟩⁻¹)).2 ⟨D.conj_mem_Kω (D.K_le_F hg) (hω hx), ?_⟩
    simpa only [map_mul, map_inv, mul_inv_cancel_comm] using ((hH ⟨x, hx'⟩).1 hx).2
  have hc : ∀ x ∈ H, D.c * x * D.c⁻¹ ∈ H := fun x hx => by
    have hx' := D.Kω_le_K (hω hx)
    refine (hH (D.cK ⟨x, hx'⟩)).2 ⟨D.conj_mem_Kω D.c_mem_F (hω hx), ((hH ⟨x, hx'⟩).1 hx).2.2,
      ((hH _).1 ?_).2.1⟩
    simpa [mul_assoc] using hK _ (D.N_le_K D.c_sq) x hx
  have hpow : ∃ n, ∀ g ∈ D.Kω, g ^ p ^ n ∈ H := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := G ⧸ U.toSubgroup)).1 fun x =>
      QuotientGroup.induction_on x fun x => (IsFiniteZpModule.pow_mem (p := p) U x).imp fun _ =>
        (QuotientGroup.eq_one_iff _).2
    have : ∀ x : G, x ^ p ^ n ∈ U := hn ▸ U.toSubgroup.pow_index_mem
    exact ⟨n, fun g hg => (hH (⟨g, D.Kω_le_K hg⟩ ^ p ^ n)).2 ⟨pow_mem hg _, by
      simp only [map_pow, this, and_self]⟩⟩
  refine ⟨⟨H, hω, IsGalPExt.proPKer_le ⟨H.isOpen, hω, fun g hg => hK g (D.Kω_le_K hg), hpow⟩, fun g hg x hx => ?_,
    fun w hw hb g hg => ?_⟩, fun g hg h hh => ?_, hH⟩
  · rcases D.mem_Kc.1 hg with h | h
    · exact hK g h x hx
    · simpa [mul_assoc] using hc _ (hK _ h x hx)
  · obtain ⟨h1, h2⟩ := hφ w hw hb ⟨g, hg.2⟩ hg.1
    exact (hH ⟨g, hg.2⟩).2 ⟨(⊤ : D.Layer).unram w hw hb hg, h1 ▸ one_mem _, h2 ▸ one_mem _⟩
  · refine (hH (⟨g, hg⟩ * ⟨h, hh⟩ * ⟨g, hg⟩⁻¹ * ⟨h, hh⟩⁻¹)).2 ⟨D.mem_Kω.2 ⟨Subtype.prop _, ?_⟩, ?_⟩ <;>
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel,
        one_mem, and_self]

theorem eventually_subset {O : Set G} (hO : IsOpen O) (h1 : 1 ∈ O) [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] : ∀ᶠ V : OpenSubgroup G in atBot, ∀ g ∈ V, g ∈ O := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  exact (eventually_le_atBot V.toOpenSubgroup).mono fun W hW g hg => hV (hW hg)

variable {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K S)] [IsFiniteZpModule p (D.T S)]

theorem exists_admissible (hS : D.IsGoodModulus S) (hc : D.CStable S)
    (hinj : ∀ w ∈ S, w ∉ pPlaces p → ∀ g : D.GK, ↑g ∈ w.I → D.toT S g = 1 → g = 1) (n : ℕ)
    (U : OpenSubgroup (Cl D.K S)) :
    ∃ L : D.Layer, L.Admissible n ∧ L.Abelian ∧ UnramOutside D.K L.U S ∧
      (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) ∧ ∀ g : D.GK, ↑g ∈ D.Kω → toCl _ S g = 1 → ↑g ∈ L.U := by
  have hI : ∀ w ∉ S, ∀ g : D.GK, ↑g ∈ w.I → toCl _ S g = 1 := fun w hw g hg =>
    (cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg)
  have hcl : ∀ g : D.GK, toCl _ S g = 1 → toCl _ S (D.cK g) = 1 := fun g hg => by
    rw [← cl_coe, coe_conj_complexConjugation, ← Cl.conj_cl (T := S) (L := D.K) (fun _ => D.conj_mem_K D.c_mem_F)
      (fun w hw => (hS.stable.smul_mem_iff (D.N_le_K D.c_sq)).1 (mul_smul D.c D.c w ▸ hc _ hw)) g.2,
      cl_coe, hg, map_one]
  have hT : ∀ g : D.GK, toCl _ S g = 1 → D.toT S g = 1 := fun g hg => by
    rw [← Tor.ofCl_toCl, hg, map_one]
  have hTc : ∀ g : D.GK, D.toT S (D.cK g) = (D.toT S g)⁻¹ := fun g => toTor_conj rfl
  have hbad : ∀ w ∉ pPlaces p, ¬ D.Good w → ∀ g : D.GK, ↑g ∈ w.I →
      toCl _ S g = 1 ∧ toCl _ S (D.cK g) = 1 := fun w hw hb g hg =>
    have := hI w (fun h => hb (hS.good w h hw)) g hg
    ⟨this, hcl g this⟩
  obtain ⟨L, hLa, hL⟩ := exists_layer (toCl _ S) U hbad
  have hL1 : ∀ g : D.GK, ↑g ∈ D.Kω → toCl _ S g = 1 → ↑g ∈ L.U := fun g h1 h2 =>
    (hL g).2 ⟨h1, h2 ▸ one_mem _, hcl g h2 ▸ one_mem _⟩
  let P : Place p → OpenSubgroup (D.T S) → Prop := fun w V => w ∉ pPlaces p →
    (∀ g : D.GK, ↑g ∈ w.I → D.toT S g ∈ V → ↑g ∈ L.U) ∧ ∃ τ : D.GK, ↑τ ∈ w.I ∧ D.toT S τ ^ p ^ n ∉ V
  have h1 : ∀ w ∈ S, ∀ᶠ V in atBot, P w V := fun w hw => by
    refine eventually_imp_distrib_left.2 fun hwp => .and ?_ ?_
    · have : IsClosed {g : D.GK | ↑g ∈ w.I ∧ ↑g ∉ L.U} :=
        (w.isClosed_I.sdiff L.U.isOpen).preimage continuous_subtype_val
      refine (eventually_subset (this.isCompact.image (D.toT S).continuous).isClosed.isOpen_compl ?_).mono
        fun V hV g hg h => not_not.1 fun h' => hV _ h ⟨g, ⟨hg, h'⟩, rfl⟩
      rintro ⟨g, hg, h⟩
      obtain rfl := hinj w hw hwp g hg.1 h
      exact hg.2 (one_mem _)
    · obtain ⟨τ, hτ⟩ := Place.exists_isTau D.K hwp
      have ht : ∀ k : ℕ, w.tame (τ ^ k) = k * w.tame τ + w.tame 1 := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', w.tame_mul, ih, Place.eps_eq_one_of_mem_I hwp hτ.1.1]; push_cast; ring
      refine (eventually_subset (isOpen_ne (x := D.toT S ⟨τ, hτ.1.2⟩ ^ p ^ n)) fun h => ?_).mono
        fun V hV => ⟨⟨τ, hτ.1.2⟩, hτ.1.1, fun h => hV _ h rfl⟩
      have h2 : τ ^ p ^ n = 1 := congrArg Subtype.val
        (hinj w hw hwp (⟨τ, hτ.1.2⟩ ^ p ^ n) (w.I.pow_mem hτ.1.1 _) ((map_pow _ _ _).trans h.symm))
      simpa [h2, hτ.tame_ne_zero hwp, hp.out.ne_zero] using ht (p ^ n)
  obtain ⟨V, hV⟩ : ∃ V, ∀ w ∈ S, P w V := by
    obtain ⟨k, v, hv⟩ := hS.toIsPrimeSet.exists_reps
    obtain ⟨V, hV⟩ := (eventually_all.2 fun i => h1 _ (hv.mem i)).exists
    refine ⟨V, fun w hw hwp => ?_⟩
    obtain ⟨i, x, hx, rfl⟩ := hv.surj w hw
    obtain ⟨h2, τ, h3, h4⟩ := hV i (by simpa using hwp)
    refine ⟨fun g hg h => ?_, ⟨x, hx⟩ * τ * ⟨x, hx⟩⁻¹, Place.conj_mem_I_smul.2 h3, by
      simpa only [map_mul, map_inv, mul_inv_cancel_comm]⟩
    simpa [mul_assoc] using L.conj_mem x (D.setting_le_conjugationFixedField hx) _ (h2 (⟨x, hx⟩⁻¹ * g * ⟨x, hx⟩)
      (Place.mem_I_smul.1 hg) (by simpa only [map_mul, map_inv, inv_mul_cancel_comm]))
  obtain ⟨B, hBa, hB⟩ := exists_layer (D.toT S) V fun w hw hb g hg => (hbad w hw hb g hg).imp (hT _) (hT _)
  simp only [hTc, inv_mem_iff, and_self] at hB
  have h2 : ∀ g : D.GK, ↑g ∈ D.Kω → toCl _ S g = 1 → ↑g ∈ (L ⊓ B).U := fun g h1 h2 =>
    ⟨hL1 g h1 h2, (hB g).2 ⟨h1, hT g h2 ▸ one_mem _⟩⟩
  have h3 : UnramOutside D.K (L ⊓ B).U S := fun w hw g hg =>
    h2 ⟨g, hg.2⟩ (D.K1_le_Kω (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩)) (hI w hw _ hg.1)
  refine ⟨L ⊓ B, ⟨B, ⟨⟨hBa, fun g hg => ?_⟩, fun w hw => ?_⟩, inf_le_right, fun w hwp g hg => ?_⟩,
    fun g hg h hh => ⟨hLa g hg h hh, hBa g hg h hh⟩, h3, fun g hg => ((hL g).1 hg.1).2.1, h2⟩
  · exact (hB (D.cK ⟨g, D.Kω_le_K hg⟩ * ⟨g, D.Kω_le_K hg⟩)).2
      ⟨mul_mem (D.conj_mem_Kω D.c_mem_F hg) hg, by rw [map_mul, hTc, inv_mul_cancel]; exact one_mem _⟩
  · obtain ⟨-, τ, hτ, h⟩ := hV w (hS.R_subset hw) (D.R_deep w hw).1.not_mem_pPlaces
    have : (B.U.toSubgroup.subgroupOf (w.I ⊓ D.K)).Normal :=
      ⟨fun x hx g => B.conj_mem g (D.setting_le_conjugationFixedField g.2.2) x hx⟩
    have h4 := ((hB (τ ^ B.U.toSubgroup.relIndex (w.I ⊓ D.K))).1
      ((B.U.toSubgroup.subgroupOf (w.I ⊓ D.K)).pow_index_mem ⟨τ, hτ, τ.2⟩)).2
    obtain ⟨a, ha⟩ := IsFiniteZpModule.pow_mem (p := p) V (D.toT S τ)
    have key : ∀ k, D.toT S τ ^ k ∈ V ↔ orderOf (D.toT S τ : D.T S ⧸ V.toSubgroup) ∣ k := fun k => by
      rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; rfl
    rw [map_pow] at h4
    rw [key] at ha h h4
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp.out).1 ha
    rw [hb] at h h4
    exact (pow_dvd_pow p (le_of_not_ge fun h' => h (pow_dvd_pow p h'))).trans h4
  · have hg' := B.le_K hg.2
    by_cases hw : w ∈ S
    · exact ⟨(hV w hw hwp).1 ⟨g, hg'⟩ hg.1 ((hB ⟨g, hg'⟩).1 hg.2).2, hg.2⟩
    · exact h3 w hw ⟨hg.1, hg'⟩

end ArtinSoluble.R.Divides
