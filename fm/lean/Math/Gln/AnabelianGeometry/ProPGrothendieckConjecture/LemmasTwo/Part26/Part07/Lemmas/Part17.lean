import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.X.E PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem exists_zmod_character_eq_toZMod {V : Subgroup Q} {l : Q → ℤ_[p]} (h : IsHom p V l) : ∃ c : V →* Multiplicative (ZMod p), Continuous c ∧ ∀ d, toAdd (c d) = toZMod (l d) :=
  ⟨(toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp (c1M h), (c1_lc _ (Subgroup.isOpen_mono (H₁ := LevelSubgroupAt (c1M h) 1) (fun d m => by
    exact (FreeQuotientUniqueCurveFinGen.a2_z (l d)).2 (pow_one (p : ℤ_[p]) ▸ mem_level_iff_pow_dvd.1 m)) (isOpen_level_of_continuous (continuous_ofAdd.comp h.1.domRestrict)))).continuous, fun _ => rfl⟩
omit [IsTopologicalGroup Q] in
theorem monoidHom_ext_of_surfSys {V : Subgroup Q} {h : ℕ} {a b : Fin h → V} (S : SurfSys p V h a b) {c c' : V →* Multiplicative (ZMod p)} (k : Continuous c) (k' : Continuous c') (e : c ∘ Sum.elim a b = c' ∘ Sum.elim a b) : c = c' :=
  (S.2.2 _ (IsPGroup.of_card (n := 1) (by simp)) (c' ∘ a) (c' ∘ b) (by simp)).unique ⟨(IsLocallyConstant.iff_continuous _).2 k, fun i => congrFun e (.inl i), fun i => congrFun e (.inr i)⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 k', fun _ => rfl, fun _ => rfl⟩
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_level_duality_sum_conj (pro : ProP p Q) {g : ℕ} {A B : Fin g → Q} (sf : IsProPSurfaceGroup p A B) {τ : Q →* Multiplicative ℤ_[p]} (c : Continuous τ) {t : Q} (t1 : τ t = ofAdd 1) : ∃ L : ℕ → Q → Q → ℤ_[p], ∀ k,
    {φ : LevelSubgroupAt τ k →* Multiplicative (ZMod p) | Continuous φ}.Finite ∧ (∀ φ : LevelSubgroupAt τ k →* Multiplicative (ZMod p), Continuous φ → ∃ s ∈ LevelSubgroupAt τ k, ∀ d, toAdd (φ d) = toZMod (L k s d)) ∧
    (∀ s ∈ LevelSubgroupAt τ k, IsHom p (LevelSubgroupAt τ k) (L k s) ∧ ∀ d ∈ LevelSubgroupAt τ k, L k s d = -L k d s ∧ ∀ q, L k (q * s * q⁻¹) d = L k s (q⁻¹ * d * q)) ∧
    ∀ s ∈ LevelSubgroupAt τ (k + 1), ∀ d ∈ LevelSubgroupAt τ (k + 1), L k s d = ∑ i ∈ Finset.range p, L (k + 1) s ((t ^ (i * p ^ k))⁻¹ * d * t ^ (i * p ^ k)) := by
  classical
  have S := isProPSurfaceGroup_surfaceSystem_top sf
  choose h a b S' e using fun k => IR.exists_system_form_eq_index_mul pro S _ (isOpen_level_of_continuous (k := k) c)
  choose! l hl kl using fun k s (m : s ∈ LevelSubgroupAt τ k) => u0_h2_orthExists p (S' k) m
  have nl : ∀ k, (LevelSubgroupAt τ k).Normal := fun _ => Subgroup.normal_comap _
  have fi : ∀ k, (LevelSubgroupAt τ k).FiniteIndex := fun k => have := (LevelSubgroupAt τ k).quotient_finite_of_isOpen (isOpen_level_of_continuous c); Subgroup.finiteIndex_of_finite_quotient
  refine ⟨l, fun k => ⟨.of_finite_image (f := fun φ => φ ∘ Sum.elim (a k) (b k)) (Set.toFinite _) fun _ x _ y => monoidHom_ext_of_surfSys (S' k) x y, fun φ o => ?_, fun s m => ⟨hl k s m, fun d n => ⟨?_, fun q => ?_⟩⟩, fun s m d n => ?_⟩⟩
  · obtain ⟨η, hη, z⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p (S' k)) fun j => ((toAdd (φ (Sum.elim (a k) (b k) j))).val : ℤ_[p])
    obtain ⟨π, hπ, he⟩ := u0_h2_dual p (S' k)
    obtain ⟨s, m, hs⟩ := exists_coords_eq_of_dual_homs p (isOpen_level_of_continuous c) π hπ he (Sum.elim (fun i => -η (b k i)) fun i => η (a k i))
    obtain ⟨ψ, o', y⟩ := exists_zmod_character_eq_toZMod hη
    obtain rfl : φ = ψ := monoidHom_ext_of_surfSys (S' k) o o' (funext fun j => toAdd.injective (by simp [y, z]))
    refine ⟨s, m, fun d => (y d).trans (congrArg _ (eqOn_of_pairing_eq (S' k) hη (hl k s m) (fun n hn => ?_) d d.2))⟩
    rw [kl k s m n hn, u0_h2_rep p (S' k) hπ he hn s m, Fintype.sum_sum_type, SecondMomentModules.om, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, Sum.elim_inl, Sum.elim_inr]; ring
  · rw [← kl k d n _ (hl k s m), ← kl k s m _ (hl k d n)]
    simp [SecondMomentModules.om, mul_comm]
  · have cj : ∀ (q : Q) {f}, IsHom p (LevelSubgroupAt τ k) f → IsHom p (LevelSubgroupAt τ k) fun d => f (q⁻¹ * d * q) := fun q f o => ⟨o.1.comp (by fun_prop) fun d m => (nl k).conj_mem' d m q, fun x u y v =>
      (congrArg f (by group)).trans (o.2 _ ((nl k).conj_mem' x u q) _ ((nl k).conj_mem' y v q))⟩
    refine eqOn_of_pairing_eq (S' k) (hl k _ ((nl k).conj_mem s m q)) (cj q (hl k s m)) (fun f o => ?_) d n
    have := form_conjNormal_comp_eq S (S' k) (e k) q⁻¹ (hl k s m) (cj q⁻¹ o)
    rw [kl k s m _ (cj q⁻¹ o), inv_inv] at this
    rw [kl k _ ((nl k).conj_mem s m q) _ o, ← this]
    simp [SecondMomentModules.om, mul_assoc]
  have le : LevelSubgroupAt τ (k + 1) ≤ LevelSubgroupAt τ k := fun d m => mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_level_iff_pow_dvd.1 m))
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have w : ∀ i : ℕ, toAdd (τ (t ^ (i * p ^ k))) = p ^ k * i := fun i => by simp [t1, mul_comm]
  let u : Fin p → LevelSubgroupAt τ k := fun i => ⟨t ^ (i * p ^ k), mem_level_iff_pow_dvd.2 ⟨_, w i⟩⟩
  have x : ∀ i (d : LevelSubgroupAt τ k) r, toAdd (τ d) = p ^ k * r → ((u i : _ ⧸ (LevelSubgroupAt τ (k + 1)).subgroupOf (LevelSubgroupAt τ k)) = d ↔ ((i : ℕ) : ZMod p) = toZMod r) := fun i d r y => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_level_iff_pow_dvd, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, toAdd_mul, toAdd_inv, w, y, ← mul_neg, ← mul_add, pow_succ, mul_dvd_mul_iff_left p0,
      ← FreeQuotientUniqueCurveFinGen.a2_z, map_add, map_neg, map_natCast, neg_add_eq_zero]
  rw [Finset.sum_range]
  exact c1_step S le (isOpen_level_of_continuous c) (S' k) (S' _) (e k) (e _) u ⟨fun i j y => by
      have := (x i _ _ (w j)).1 y
      rw [map_natCast, ZMod.natCast_eq_natCast_iff] at this
      exact Fin.ext (this.eq_of_lt_of_lt i.2 j.2), QuotientGroup.mk_surjective.forall.2 fun d => by
      obtain ⟨r, y⟩ := mem_level_iff_pow_dvd.1 d.2
      exact ⟨⟨_, ZMod.val_lt (toZMod r)⟩, (x _ d r y).2 (ZMod.natCast_zmod_val _)⟩⟩ (hl k s (le m)) (hl _ s m) (kl k s (le m)) (kl _ s m) d n
omit [T2Space Q] in
theorem exists_normal_prime_pow_index_apply_eq_one {τ : Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (f : τ.ker →* Multiplicative (ZMod p)) (o : Continuous f) :
    ∃ N : Subgroup Q, (IsOpen (N : Set Q) ∧ N.Normal ∧ ∃ e, N.index = p ^ e) ∧ ∀ d, d.1 ∈ N → f d = 1 := by
  obtain ⟨W, w1, w2⟩ := isOpen_induced_iff.1 ((isOpen_discrete {1}).preimage o)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w1 (w2.ge (show (1 : τ.ker) ∈ _ from f.map_one))
  let M := ((f.ker.map τ.ker.subtype).map (QuotientGroup.mk' U.toSubgroup)).comap (QuotientGroup.mk' U.toSubgroup)
  have oM : IsOpen (M.normalCore : Set Q) := Subgroup.isOpen_mono (Subgroup.normal_le_normalCore.2 fun d m => ⟨1, one_mem _, ((QuotientGroup.eq_one_iff d).2 m).symm⟩) U.isOpen
  obtain ⟨k, hk⟩ := (B.eventually_level_inf_near_ker_inf (I := ⊤) c isClosed_univ U.isOpen).exists
  refine ⟨_, ⟨oM, inferInstance, (B.isOpenNormalOfPrimePowerIndex_subgroupOf (p := p) (U := ⊤) oM fun u _ => ⟨k + 1, fun q => ?_⟩).2.2.imp fun _ => (Subgroup.relIndex_top_right _).symm.trans⟩, fun d m => ?_⟩
  · obtain ⟨d, m, n⟩ := hk ((q * u * q⁻¹) ^ p ^ k) ⟨trivial, mem_level_iff_pow_dvd.2 (by simp)⟩
    refine ⟨d ^ p, ⟨(⟨d, m.2⟩ : τ.ker) ^ p, (map_pow f _ p).trans (toAdd.injective (by simp)), rfl⟩, ?_⟩
    rw [← conj_pow, pow_succ, pow_mul, map_pow, map_pow _ _ p]
    exact congrArg (· ^ p) (QuotientGroup.eq.2 n)
  obtain ⟨_, ⟨x, n, rfl⟩, y⟩ := M.normalCore_le m
  have : f (x⁻¹ * d) = 1 := w2.le (hU (QuotientGroup.eq.1 y))
  rwa [map_mul, map_inv, show f x = 1 from n, inv_one, one_mul] at this
open Polynomial in
theorem sub_one_pow_char_pow_and_geom_sum {R : Type} [Ring R] [Algebra (ZMod p) R] (T : R) (k : ℕ) : (T - 1) ^ p ^ k = T ^ p ^ k - 1 ∧ ∑ i ∈ Finset.range p, T ^ (i * p ^ k) = (T - 1) ^ (p ^ k * (p - 1)) := by
  have a : ∀ k, (X - 1 : (ZMod p)[X]) ^ p ^ k = X ^ p ^ k - 1 := fun k => by rw [sub_pow_char_pow, one_pow]
  have b : ∑ i ∈ Finset.range p, (X : (ZMod p)[X]) ^ (i * p ^ k) = (X - 1) ^ (p ^ k * (p - 1)) := mul_right_cancel₀ (pow_ne_zero (p ^ k) (X_sub_C_ne_zero 1)) (by
    rw [C_1, ← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos, ← pow_succ, a, a, pow_succ, pow_mul, ← geom_sum_mul (X ^ p ^ k)]
    simp only [pow_mul'])
  exact ⟨by simpa using congrArg (aeval T) (a k), by simpa using congrArg (aeval T) b⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
