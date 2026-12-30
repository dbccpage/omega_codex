import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FrattiniSubgroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Subgroup
theorem u2_hall {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) (α : MulAut G) (h : ∀ (φ : G →* Multiplicative (ZMod p)) g, φ (α g) = φ g) :
    ∃ k, α ^ p ^ k = 1 := by
  classical
  have n0 : orderOf α ≠ 0 := (orderOf_pos α).ne'
  refine ⟨_, (Nat.eq_prime_pow_of_unique_prime_dvd n0 fun {l} hl d => by_contra fun ne => ?_) ▸ pow_orderOf_eq_one α⟩
  have := Fact.mk hl
  obtain ⟨γ, o, h⟩ : ∃ γ : MulAut G, orderOf γ = l ∧ ∀ (φ : G →* Multiplicative (ZMod p)) g, φ (γ g) = φ g := ⟨α ^ (orderOf α / l), orderOf_pow_orderOf_div n0 d, fun φ => by
    induction orderOf α / l with
    | zero => simp
    | succ i ih => intro g; rw [pow_succ, MulAut.mul_apply, ih, h]⟩
  have : γ.toMonoidHom.eqLocus (.id G) = ⊤ := frattini_nongenerating (eq_top_iff.2 fun g _ => by
    have := Fintype.ofFinite {x // g⁻¹ * x ∈ frattini G}
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 (hG.to_subgroup (frattini G))
    obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := l) (n := 1) (α := {x // g⁻¹ * x ∈ frattini G})
      (by rw [← Nat.card_eq_fintype_card, Nat.card_congr ((Equiv.mulLeft g⁻¹).subtypeEquiv (p := fun x => g⁻¹ * x ∈ frattini G) (q := (· ∈ frattini G)) fun _ => .rfl)]
          exact fun d => ne ((Nat.prime_dvd_prime_iff_eq hl hp.out).1 (hl.dvd_of_dvd_pow (hj ▸ d))))
      (σ := (MulAut.toPerm G γ).subtypePerm fun x => by simp [CurveFamilyReduction.mem_frattini_iff_forall_zmod_character hG, show MulAut.toPerm G γ x = γ x from rfl, h])
      (by rw [Equiv.Perm.subtypePerm_pow]; ext x; simp [← map_pow, ← o])
    rw [show g = a.1 * (g⁻¹ * a.1)⁻¹ by group]
    exact mul_mem_sup (congrArg Subtype.val ha) (inv_mem a.2))
  have : γ = 1 := MulEquiv.ext fun g => this.ge (mem_top g)
  exact hl.ne_one (by rw [← o, this, orderOf_one])
section
variable {Γ E A : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {P : Set ℕ}
theorem u2_idx {J : Set Γ} {W : Subgroup Γ} (o : IsOpen (W : Set Γ)) (r : primeSetResidualKernel P J ≤ W) : ∀ q, q.Prime → q ∣ W.index → q ∈ P := by
  let A := {U : Subgroup Γ | U.Normal ∧ IsOpen (U : Set Γ) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧ J ⊆ U}
  have : Nonempty A := ⟨⟨⊤, inferInstance, isOpen_univ, fun q u v => (u.not_dvd_one (by simpa using v)).elim, fun _ _ => trivial⟩⟩
  obtain ⟨⟨U, _, w1, w2, w3⟩, w⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (o.isClosed_compl.isCompact) (fun U : A => (U.1 : Set Γ)) (fun U => U.1.isClosed_of_isOpen U.2.2.1)
    (Set.eq_empty_of_forall_notMem fun x u => u.1 (r (mem_sInf.2 fun U v => Set.mem_iInter.1 u.2 ⟨U, v⟩))) fun ⟨U, _, u1, u2, u3⟩ ⟨V, _, v1, v2, v3⟩ =>
      ⟨⟨U ⊓ V, inferInstance, u1.inter v1, fun q u v => by
        rw [← relIndex_mul_index (inf_le_right (a := U)), inf_relIndex_right] at v
        exact (u.dvd_mul.1 v).elim (fun v => u2 q u (v.trans (relIndex_dvd_index_of_normal ..))) (v2 q u), Set.subset_inter u3 v3⟩, fun _ => And.left, fun _ => And.right⟩
  exact fun q a b => w2 q a (b.trans (index_dvd_of_le fun x u => by_contra fun n => w.le ⟨n, u⟩))
variable [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group A] [TopologicalSpace A] [T2Space A]
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Γ] [T2Space E] in
theorem u2_lim {p : ℕ} [hp : Fact p.Prime] (ρ : Γ →* E) [ρ.range.Normal] (N : Subgroup E) [N.Normal] (cN : IsClosed (N : Set E)) (q : E →* A) (qc : Continuous q) (qs : Function.Surjective q)
    (h : P = Set.univ ∨ p ∈ P ∧ ∀ V : Subgroup E, V.Normal → IsOpen (V : Set E) → N ≤ V → ∀ τ, ∃ k, ∀ u, τ ^ p ^ k * ρ u * (τ ^ p ^ k)⁻¹ * (ρ u)⁻¹ ∈ V)
    {J : Set A} (hJ : ∀ s ∈ J, ∃ τ, q τ = s ∧ ∀ u, τ * ρ u * τ⁻¹ * (ρ u)⁻¹ ∈ N) {s} (hs : s ∈ primeSetResidualKernel P J) : ∃ τ, q τ = s ∧ ∀ u, τ * ρ u * τ⁻¹ * (ρ u)⁻¹ ∈ N := by
  let I := {V : Subgroup E // V.Normal ∧ IsOpen (V : Set E) ∧ N ≤ V}
  have : Nonempty I := ⟨⟨⊤, inferInstance, isOpen_univ, le_top⟩⟩
  have : ∀ V : I, ∃ Z : Subgroup E, Z.Normal ∧ IsOpen (Z : Set E) ∧ ∀ τ, τ ∈ Z ↔ ∀ u, τ * ρ u * τ⁻¹ * (ρ u)⁻¹ ∈ V.1 := fun ⟨V, _, o, _⟩ => by
    have : (ρ.range.map (QuotientGroup.mk' V)).Normal := .map inferInstance _ (QuotientGroup.mk'_surjective V)
    have e : ∀ τ, τ ∈ (centralizer (ρ.range.map (QuotientGroup.mk' V) : Set (E ⧸ V))).comap (QuotientGroup.mk' V) ↔ ∀ u, τ * ρ u * τ⁻¹ * (ρ u)⁻¹ ∈ V := fun τ => by
      simp [mem_centralizer_iff, ← QuotientGroup.eq_one_iff, mul_inv_eq_iff_eq_mul, eq_comm (a := (τ : E ⧸ V) * _)]
    exact ⟨_, inferInstance, isOpen_mono (fun τ m => (e τ).2 fun u => by
      simpa [mul_assoc] using mul_mem m (Normal.conj_mem ‹_› _ (inv_mem m) (ρ u))) o, e⟩
  choose Z z1 z2 z3 using this
  have cl : ∀ V, IsClosed ((Z V : Set E) ∩ q ⁻¹' {s}) := fun V => ((Z V).isClosed_of_isOpen (z2 V)).inter (isClosed_singleton.preimage qc)
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun V => (Z V : Set E) ∩ q ⁻¹' {s})
    (fun U V => by
      have := U.2.1
      have := V.2.1
      exact ⟨⟨U.1 ⊓ V.1, inferInstance, U.2.2.1.inter V.2.2.1, le_inf U.2.2.2 V.2.2.2⟩, fun x m => ⟨(z3 _ _).2 fun u => ((z3 _ _).1 m.1 u).1, m.2⟩,
        fun x m => ⟨(z3 _ _).2 fun u => ((z3 _ _).1 m.1 u).2, m.2⟩⟩)
    (fun V => by
      have := (z1 V).map q qs
      refine mem_sInf.1 hs ((Z V).map q) ⟨this, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (qc.isClosedMap.isQuotientMap qc qs)).isOpenMap _ (z2 V), fun l hl d => ?_,
        fun a m => (hJ a m).imp fun τ k => ⟨(z3 _ _).2 fun u => V.2.2.2 (k.2 u), k.1⟩⟩
      obtain rfl | ⟨pP, h⟩ := h
      · trivial
      have := z1 V
      have := (Z V).quotient_finite_of_isOpen (z2 V)
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 (show IsPGroup p (E ⧸ Z V) from fun g => by
        obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective g
        exact (h V.1 V.2.1 V.2.2.1 V.2.2.2 τ).imp fun k m => (QuotientGroup.eq_one_iff (τ ^ p ^ k)).2 ((z3 _ _).2 m))
      rwa [(Nat.prime_dvd_prime_iff_eq hl hp.out).1 (hl.dvd_of_dvd_pow ((d.trans ((Z V).index_map_dvd qs)).trans hj.dvd))])
    (fun V => (cl V).isCompact) cl
  rw [Set.mem_iInter] at hτ
  refine ⟨τ, (hτ (Classical.arbitrary I)).2, fun u => (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨N, cN⟩).ge (mem_sInf.2 fun W ⟨o, le⟩ => ?_)⟩
  have := W.quotient_finite_of_isOpen o
  have : W.FiniteIndex := finiteIndex_of_finite_quotient
  exact W.normalCore_le ((z3 ⟨_, inferInstance, isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ (W.isClosed_of_isOpen o)), normal_le_normalCore.2 le⟩ τ).1 (hτ _).1 u)
theorem u2_abs {p : ℕ} [hp : Fact p.Prime] (hP : P = {p} ∨ P = Set.univ) (ρ : Γ →* E) (rc : Continuous ρ) (ri : Function.Injective ρ) [rn : ρ.range.Normal] (q : E →* A) (qc : Continuous q) (qs : Function.Surjective q)
    {J₀ J₁ : Set Γ} (h0 : ∀ δ ∈ J₀, ∀ τ δ', ρ δ' = τ * ρ δ * τ⁻¹ → δ' ∈ J₀) (h1 : ∀ δ ∈ J₁, δ ∈ J₀ ∨ ∀ τ, ∃ u, τ * ρ δ * τ⁻¹ = ρ (u * δ * u⁻¹))
    (h2 : ∀ τ, ∃ t, ∀ u u', ρ u' = τ * ρ u * τ⁻¹ → t⁻¹ * u' * t * u⁻¹ ∈ primeSetResidualKernel {p} J₁)
    {J : Set A} (hJ : ∀ s ∈ J, ∃ τ, q τ = s ∧ ∀ u, ∃ v, ρ v = τ * ρ u * τ⁻¹ ∧ v * u⁻¹ ∈ primeSetResidualKernel P J₀) {s} (hs : s ∈ primeSetResidualKernel P J) :
    ∃ τ, q τ = s ∧ ∀ u, ∃ v w, ρ v = τ * ρ u * τ⁻¹ ∧ ρ w = τ⁻¹ * ρ u * τ ∧ v * u⁻¹ ∈ primeSetResidualKernel P J₀ ∧ w * u⁻¹ ∈ primeSetResidualKernel P J₀ := by
  choose c₀ hc using fun τ u => rn.conj_mem _ ⟨u, rfl⟩ τ
  obtain ⟨c, hc⟩ : ∃ c : E → Γ →* Γ, ∀ τ u, ρ (c τ u) = τ * ρ u * τ⁻¹ := ⟨fun τ => .mk' (c₀ τ) fun a b => ri (by simp [hc]), hc⟩
  have cc : ∀ τ, Continuous (c τ) := fun τ => (rc.isClosedEmbedding ri).continuous_iff.2 (by
    rw [show ρ ∘ c τ = fun u => τ * ρ u * τ⁻¹ from funext (hc τ)]; fun_prop)
  have cN : ∀ τ, ∀ n ∈ primeSetResidualKernel P J₀, c τ n ∈ primeSetResidualKernel P J₀ := fun τ n => klA (c τ) (cc τ) fun δ m => h0 δ m τ _ (hc τ δ)
  have : ((primeSetResidualKernel P J₀).map ρ).Normal := ⟨by rintro _ ⟨n, m, rfl⟩ τ; exact ⟨_, cN τ n m, hc τ n⟩⟩
  refine (u2_lim (p := p) ρ ((primeSetResidualKernel P J₀).map ρ) (rc.isClosedMap _ (by rw [primeSetResidualKernel, coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)) q qc qs
    (hP.symm.imp_right ?_) (fun s m => (hJ s m).imp fun τ k => ⟨k.1, fun u => let ⟨v, a, b⟩ := k.2 u; ⟨_, b, by rw [map_mul, map_inv, a]⟩⟩) hs).imp fun τ ⟨e, h⟩ => ?_
  swap
  · have k : ∀ u, c τ u * u⁻¹ ∈ primeSetResidualKernel P J₀ := fun u => (mem_map_iff_mem ri).1 (by rw [map_mul, map_inv, hc]; exact h u)
    refine ⟨e, fun u => ⟨_, c τ⁻¹ u, hc τ u, by rw [hc, inv_inv], k u, ?_⟩⟩
    have := inv_mem (k (c τ⁻¹ u))
    rwa [show c τ (c τ⁻¹ u) = u from ri (by simp [hc, mul_assoc]), mul_inv_rev, inv_inv] at this
  rintro rfl
  refine ⟨rfl, fun V _ o le τ => ?_⟩
  have := V.quotient_finite_of_isOpen o
  let f := ((QuotientGroup.mk' V).comp ρ).rangeRestrict
  have fs : Function.Surjective f := MonoidHom.rangeRestrict_surjective _
  have fk : f.ker = V.comap ρ := by rw [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have fo : IsOpen (f.ker : Set Γ) := fk ▸ o.preimage rc
  have fl : primeSetResidualKernel {p} J₀ ≤ f.ker := fk ▸ map_le_iff_le_comap.1 le
  have : ((QuotientGroup.mk' V).comp ρ).range.Normal := MonoidHom.range_comp (QuotientGroup.mk' V) ρ ▸ rn.map _ (QuotientGroup.mk'_surjective V)
  obtain ⟨k, hk⟩ := u2_hall (p := p) (IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {l} a b => u2_idx fo fl l a (by
      rwa [index_ker, MonoidHom.range_eq_top.2 fs, card_top]))) (MulAut.conjNormal (H := ((QuotientGroup.mk' V).comp ρ).range) (QuotientGroup.mk' V (τ ^ p))) fun φ g => by
    obtain ⟨u, rfl⟩ := fs g
    let ψ := (φ.comp f).comp (c τ) / φ.comp f
    have hψ : ∀ u, φ (f (c τ u)) = φ (f u) * ψ u := fun u => by simp [ψ]
    have k1 : primeSetResidualKernel {p} J₁ ≤ ψ.ker := sInf_le ⟨inferInstance, isOpen_mono (H₁ := f.ker.comap (c τ) ⊓ f.ker) (fun u m => by
      have a : f (c τ u) = 1 := m.1
      have b : f u = 1 := m.2
      simpa [a, b] using (hψ u).symm) ((fo.preimage (cc τ)).inter fo), fun l a b => (Nat.prime_dvd_prime_iff_eq a hp.out).1 (b.trans (by
        rw [index_ker]; simpa using card_subgroup_dvd_card ψ.range)), fun δ m => by
      have j : ∀ δ ∈ J₀, f δ = 1 := fun δ m => fl (mem_sInf.2 fun U u => u.2.2.2 m)
      obtain m | m := h1 δ m
      · simpa [j δ m, j _ (h0 δ m τ _ (hc τ δ))] using (hψ δ).symm
      · obtain ⟨u, e⟩ := m τ
        simpa [ri ((hc τ δ).trans e)] using (hψ δ).symm⟩
    obtain ⟨t, ht⟩ := h2 τ
    have k2 : ∀ u, ψ (c τ u) = ψ u := fun u => by simpa [mul_inv_eq_one] using k1 (ht u _ (hc τ u))
    have k3 : ∀ (n : ℕ) u, φ (f (c (τ ^ n) u)) = φ (f u) * ψ u ^ n := fun n => by
      induction n with
      | zero => intro u; rw [show c (τ ^ 0) u = u from ri (by simp [hc]), pow_zero, mul_one]
      | succ n ih => intro u; rw [show c (τ ^ (n + 1)) u = c (τ ^ n) (c τ u) from ri (by simp [hc, pow_succ, mul_assoc]), ih, hψ, k2, pow_succ', mul_assoc]
    have := k3 p u
    rw [show ψ u ^ p = 1 by simpa using pow_card_eq_one' (x := ψ u), mul_one] at this
    rw [← this]
    exact congrArg φ (Subtype.ext (by rw [MulAut.conjNormal_apply]; simp [f, hc]))
  refine ⟨k + 1, fun u => ?_⟩
  have := congrArg Subtype.val (MulEquiv.congr_fun hk (f u))
  rw [← map_pow, ← map_pow, ← pow_mul, ← pow_succ'] at this
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  exact this
end
end ProPGrothendieck.HyperbolicCurves
