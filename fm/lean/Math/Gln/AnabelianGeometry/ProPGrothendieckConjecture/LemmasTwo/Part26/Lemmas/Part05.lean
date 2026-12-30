import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology
theorem isLocallyConstant_of_open_le_ker₂ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (f : G →* H) {V : Subgroup G} (o : IsOpen (V : Set G)) (h : V ≤ f.ker) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{y | x⁻¹ * y ∈ V}, o.preimage (continuous_const.mul continuous_id), by simp [V.one_mem], fun y hy => by
    have : f (x⁻¹ * y) = 1 := h hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm⟩
theorem exists_openNormal_eq_ker_not_dvd_index {G H : Type} [Group G] [TopologicalSpace G] [Group H] [Finite H] {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (ne : l ≠ p) (pg : IsPGroup l H) (f : G →* H) (c : IsLocallyConstant f) :
    ∃ V : OpenNormalSubgroup G, V.toSubgroup = f.ker ∧ ¬ p ∣ V.toSubgroup.index := by
  refine ⟨⟨⟨f.ker, c.isOpen_fiber 1⟩, inferInstanceAs f.ker.Normal⟩, rfl, fun h => ?_⟩
  have := Fact.mk hl
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (pg.to_subgroup f.range)
  rw [show (_ : Subgroup G).index = f.ker.index from rfl, Subgroup.index_ker, hn] at h
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
theorem proP_element_mem_of_not_dvd_index {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} (hp : p.Prime) {t : G} (h : Tendsto (fun k => t ^ p ^ k) atTop (𝓝 1)) (V : OpenNormalSubgroup G) (i : ¬ p ∣ V.toSubgroup.index) : t ∈ V.toSubgroup := by
  obtain ⟨k, hk⟩ := (h.eventually (V.isOpen.mem_nhds V.one_mem)).exists
  have a : (t : G ⧸ V.toSubgroup) ^ p ^ k = 1 := by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk
  have b : (t : G ⧸ V.toSubgroup) ^ V.toSubgroup.index = 1 := by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact V.toSubgroup.pow_index_mem t
  have c := pow_gcd_eq_one.2 ⟨a, b⟩
  rw [Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 i), pow_one, QuotientGroup.eq_one_iff] at c
  exact c
theorem prime_not_dvd_index_inf {G : Type} [Group G] {p : ℕ} (hp : p.Prime) (V W : Subgroup G) [V.Normal] (a : ¬ p ∣ V.index) (b : ¬ p ∣ W.index) : ¬ p ∣ (V ⊓ W).index := by
  rw [← Subgroup.relIndex_mul_index (inf_le_right : V ⊓ W ≤ W), Subgroup.inf_relIndex_right]
  exact fun h => (hp.dvd_mul.1 h).elim (fun h => a (h.trans (Subgroup.relIndex_dvd_index_of_normal V W))) b
theorem exists_l_part_of_element {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {l : ℕ} (hl : l.Prime) (z0 : G) :
    ∃ z : G, (∀ K : Subgroup G, IsClosed (K : Set G) → z0 ∈ K → z ∈ K) ∧ Tendsto (fun k => z ^ l ^ k) atTop (𝓝 1) ∧
      ∀ (H : Type) [Group H] (φ : G →* H), IsLocallyConstant φ → φ z0 ^ l = 1 → φ z = φ z0 := by
  let e : ℕ → ℕ := fun n => (ordCompl[l] n.factorial) ^ l.totient
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map (fun n => z0 ^ e n) atTop)
  have cl : ∀ S : Set G, IsClosed S → (∀ᶠ n in atTop, z0 ^ e n ∈ S) → z ∈ S := fun S c h => isClosed_iff_clusterPt.1 c z (hz.mono (le_principal_iff.2 (mem_map.2 h)))
  refine ⟨z, fun K c m => cl K c (Eventually.of_forall fun n => K.pow_mem m _), fun S hS => ?_, fun H _ φ c h => ?_⟩
  · obtain ⟨S', sub, o, m⟩ := mem_nhds_iff.1 hS
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
    have N0 : W.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have key : z ^ l ^ (W.toSubgroup.index.factorization l) ∈ W.toSubgroup := cl {y | y ^ l ^ (W.toSubgroup.index.factorization l) ∈ W.toSubgroup}
      ((W.toOpenSubgroup.isClosed).preimage (continuous_pow _)) (eventually_atTop.2 ⟨W.toSubgroup.index, fun n hn => by
        have d : W.toSubgroup.index ∣ e n * l ^ (W.toSubgroup.index.factorization l) := by
          conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self W.toSubgroup.index l, mul_comm]
          exact Nat.mul_dvd_mul_right ((Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero N0) hn) l).trans
            (dvd_pow_self _ (Nat.totient_pos.2 hl.pos).ne')) _
        obtain ⟨c, hc⟩ := d
        show (z0 ^ e n) ^ l ^ _ ∈ W.toSubgroup
        rw [← pow_mul, hc, pow_mul]
        exact W.toSubgroup.pow_mem (W.toSubgroup.pow_index_mem z0) c⟩)
    refine mem_map.2 (mem_atTop_sets.2 ⟨W.toSubgroup.index.factorization l, fun k hk => sub (hW ?_)⟩)
    show z ^ l ^ k ∈ W.toSubgroup
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_mul]
    exact W.toSubgroup.pow_mem key _
  · refine cl (φ ⁻¹' {φ z0}) (c.isClosed_fiber _) (Eventually.of_forall fun n => ?_)
    have m : e n % l = 1 := Eq.trans (Nat.ModEq.pow_totient (Nat.coprime_ordCompl hl n.factorial_ne_zero).symm) (Nat.mod_eq_of_lt hl.one_lt)
    show φ (z0 ^ e n) = φ z0
    rw [map_pow, pow_eq_pow_mod _ h, m, pow_one]
theorem exists_transfer_eq_prod_conjNormal₂ {P A : Type} [Group P] [CommGroup A] (U : Subgroup P) [U.Normal] [U.FiniteIndex] (f : U →* A) :
    ∃ (_ : Fintype (P ⧸ U)) (T : P →* A) (t : P ⧸ U → P), ∀ u : U, T u = ∏ k, f (MulAut.conjNormal (t k) u) := by
  let S : U.LeftTransversal := default
  refine ⟨U.fintypeQuotientOfFiniteIndex, f.transfer, fun k => ((S.2.leftQuotientEquiv k : P))⁻¹, fun u => ?_⟩
  have fixq : ∀ k : P ⧸ U, (u : P)⁻¹ • k = k := fun k => by
    induction k using QuotientGroup.induction_on with
    | H x => exact QuotientGroup.eq.2 (by simpa [mul_assoc] using ‹U.Normal›.conj_mem _ u.2 x⁻¹)
  rw [MonoidHom.transfer_def f S]
  refine Finset.prod_congr rfl fun k _ => congrArg f (Subtype.ext ?_)
  simp [Subgroup.smul_apply_eq_smul_apply_inv_smul, fixq, mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.T1
