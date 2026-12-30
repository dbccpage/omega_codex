import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.NormsOrDependent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CoreTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Norm

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {Φ G : Type} [Group Φ] [Group G]
theorem corestriction_comap {M : Type} [AddCommGroup M] (φ : Φ →* G) {A C : Subgroup G} (s : ∀ a ∈ A, ∃ z, φ z = a) {β : G → M} {z : Φ} (h : ∀ a ∈ A, ∀ c ∈ C, β (c⁻¹ * (a⁻¹ * φ z * a) * c) = β (a⁻¹ * φ z * a)) :
    cor (A.comap φ) (C.comap φ) (fun y => β (φ y)) z = cor A C β (φ z) := by
  refine finsum_eq_of_bijective (fun q => ((⟨_, q.out.2⟩ : A) : A ⧸ C.subgroupOf A)) ⟨fun q q' e => ?_, fun q => ?_⟩ fun q => ?_
  · rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 e)
  · obtain ⟨y, e⟩ := s _ q.out.2
    refine ⟨(⟨y, show φ y ∈ A from e ▸ q.out.2⟩ : A.comap φ), ?_⟩
    obtain ⟨c, k⟩ := QuotientGroup.mk_out_eq_mul ((C.comap φ).subgroupOf (A.comap φ)) ⟨y, show φ y ∈ A from e ▸ q.out.2⟩
    refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
    show (φ (Subtype.val (Quotient.out _)))⁻¹ * q.out.1 ∈ C
    rw [k]
    show (φ (y * c.1.1))⁻¹ * q.out.1 ∈ C
    rw [map_mul, e, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem (c.2 : φ c.1.1 ∈ C)
  · obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (C.subgroupOf A) ⟨_, q.out.2⟩
    rw [e]
    refine .trans ?_ ((h _ q.out.2 _ c.2).symm.trans (congrArg β (show _ = (φ q.out.1 * c.1.1)⁻¹ * φ z * (φ q.out.1 * c.1.1) by simp [mul_assoc])))
    simp only [map_mul, map_inv]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {N : Subgroup G} {U : ℕ → Subgroup G} (T : IsCofinalOpenNormalTower N U)
include T
theorem isLevelTrivialFormCocycle_dependent (hP : ProP p G) {g} {a b : Fin g → (⊤ : Subgroup G)} (hS : SurfSys p ⊤ g a b) (st : N = ⊤ ∨ ∀ i, U (i + 1) ≠ U i) : (∀ f : ℕ → G → G → ℤ_[p], isLevelTrivialFormCocycle N U f → ∀ y, isNormFromAllLevels N U (f 0 y)) ∨
    ∀ f f' : ℕ → G → G → ℤ_[p], isLevelTrivialFormCocycle N U f → isLevelTrivialFormCocycle N U f' → ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y z, a * f 0 y z + b * f' 0 y z = 0 := by
  obtain ⟨Φ, _, _, _, _, _, _, x, pr, hΦ, ⟨e, hF⟩, c, s, -, -⟩ := surfaceGroupFreeCoverExists_holds₂ p G g (Sum.elim (fun i => (a i : G)) (Sum.elim (fun i => (b i : G)) Fin.elim0)) hP hS.2
  have t := T.2.2.2.1
  have cp i j {m : G → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) m) z (u : pr z ∈ U j) := corestriction_comap pr (A := U i) (fun a _ => s a) (z := z) fun a _ c v => by
    simpa using hom_conj_eq_of_mem h (inv_mem v) (inv_mul_mul_mem_of_normal (t j).1 u a)
  have pl {f} (h : isLevelTrivialFormCocycle (p := p) N U f) : isLevelTrivialFormCocycle (N.comap pr) (fun i => (U i).comap pr) fun i y z => f i (pr y) (pr z) := ⟨fun i y => ⟨(h.1 i _).1.comp c.continuousOn fun _ => id, fun y u z v => by simp only [map_mul, (h.1 i _).2 _ u _ v]⟩,
    fun i y z r m => by simp only [map_mul, map_inv, h.2.1 i _ _ _ m], fun i y u r m => h.2.2.1 i _ u _ m, fun i j o y z u => (h.2.2.2 i j o _ _ u).trans (cp i j (h.1 j _) z u).symm⟩
  refine (norms_or_dependent (tower_comap_of_surjective pr c s T) hΦ ⟨_, _, hF⟩ (st.imp (by simp [·]) fun o i w => o i (Subgroup.comap_injective s w))).imp (fun H f h y k => ?_) fun H f f' h h' =>
    (H _ _ (pl h) (pl h')).imp fun a => .imp fun b => .imp_right fun w => s.forall.2 fun y => s.forall.2 (w y)
  obtain ⟨y, rfl⟩ := s y
  obtain ⟨m, m1, m2, m3⟩ := H _ (pl h) y k
  have : CompactSpace ((U k).comap pr) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ ((t k).2.1.preimage c)).isCompact
  obtain ⟨τ, c', w⟩ := ProPGrothendieck.SO.V.exists_continuous_factor_of_ker_le₂ (pr.subgroupComap (U k)) ((c.comp continuous_subtype_val).subtype_mk _) (pr.subgroupComap_surjective_of_surjective _ s) (.mk' (fun z => ofAdd (m z)) fun y z => m1.2 _ y.2 _ z.2)
    (continuousOn_iff_continuous_restrict.1 m1.1) fun z o => m2 _ (show pr z ∈ N from (show pr z = 1 from congrArg Subtype.val o).symm ▸ one_mem N)
  classical
  have q z (u : pr z ∈ U k) : (if h : pr z ∈ U k then (τ ⟨_, h⟩).toAdd else 0) = m z := (dif_pos u).trans (congrArg toAdd (w ⟨z, u⟩))
  have hm : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k) fun z => if h : z ∈ U k then (τ ⟨z, h⟩).toAdd else 0 := ⟨continuousOn_iff_continuous_restrict.2 (c'.congr fun z => show (τ z).toAdd = if h : z.1 ∈ U k then (τ ⟨z, h⟩).toAdd else 0 from by rw [dif_pos z.2]),
    s.forall.2 fun y u => s.forall.2 fun z v => by beta_reduce; rw [← map_mul, q _ u, q _ v, q _ (by rw [map_mul]; exact mul_mem u v), m1.2 _ u _ v]⟩
  exact ⟨_, hm, s.forall.2 fun r o => (q r ((t k).2.2.2 o)).trans (m2 r o), s.forall.2 fun z u => (m3 z u).trans ((corestriction_congr _ _ fun v _ => (q _ (inv_mul_mul_mem_of_normal ((t k).1.comap pr) u v)).symm).trans (cp 0 k hm z u))⟩
omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem universalNorm_of_isNormFromAllLevels {L : G → ℤ_[p]} (n : isNormFromAllLevels N U L) {l : G →* Multiplicative ℤ_[p]} {c : ℤ_[p]} (e : ∀ z, (l z).toAdd = c * L z) : IsUniversalNormHom N l := fun V _ o le => by
  obtain ⟨k, lk⟩ := T.2.2.2.2 V o le
  obtain ⟨m, m1, m2, m3⟩ := n k
  obtain ⟨nk, ok, -, rk⟩ := T.2.2.2.1 k
  obtain ⟨χ, c1, c2⟩ := u2_t nk ok lk m1
  refine ⟨.mk' (fun z => ofAdd (c * χ z)) fun s t => (congrArg (c * ·) (c1.2 _ s.2 _ t.2)).trans (mul_add _ _ _), show Continuous fun z : V => c * χ z from continuous_const.mul (continuousOn_iff_continuous_restrict.1 c1.1),
    fun r w => congrArg ofAdd (by rw [c2 r.1 (rk w), u2_c0 T.1 m2 (r := r.1) w, mul_zero]), MonoidHom.ext fun z => ?_⟩
  have := (U k).quotient_finite_of_isOpen ok
  have u := (U k).pow_index_mem z
  refine toAdd.injective (nsmul_right_injective ((U k).index_ne_zero_of_finite) ?_)
  simp only [← toAdd_pow, ← map_pow]
  have := Fintype.ofFinite (G ⧸ V)
  have := finite_quotient_subgroupOf_of_isOpen ⊤ V o
  have := finite_quotient_subgroupOf_of_isOpen V _ ok
  have : Finite (G ⧸ V.comap (.id G)) := inferInstanceAs (Finite (G ⧸ V))
  have w := on_cor_pull (B := ⊤) nk lk (.id G) (fun _ => trivial) (fun y _ => ⟨y, by simp⟩) (u2_hi c1 lk).2 u (β := χ)
  rw [transfer_toAdd_eq_finsum _ fun x => lk (inv_mul_mul_mem_of_normal nk u x), e, m3 _ u, T.2.2.1, corestriction_trans nk le_top lk (u2_hi m1 le_rfl).2 u, ← corestriction_congr _ _ fun v _ => c2 _ (inv_mul_mul_mem_of_normal nk u v), (show cor ⊤ V χ (z ^ (U k).index) = ∑ᶠ q : G ⧸ V, χ (q.out⁻¹ * z ^ (U k).index * q.out) from w),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rfl
end ProPGrothendieck.SO.U
