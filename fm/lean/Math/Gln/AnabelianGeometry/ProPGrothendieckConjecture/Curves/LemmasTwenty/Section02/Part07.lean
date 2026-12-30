import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.C (c4_op exists_localFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
theorem c4_lim (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {C : Subgroup G} (c : IsClosed (C : Set G)) {δ : G} (m : δ ∈ C) :
    ∃ ε ∈ C, ∀ γ, ∀ V ∈ 𝓝 (1 : G), ∀ e, ∃ k ≥ e, (γ * ε * γ⁻¹)⁻¹ * (γ * δ * γ⁻¹) ^ p ^ k ∈ V := by
  obtain ⟨ε, d⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => δ ^ p ^ k) atTop)
  refine ⟨ε, c.mem_of_mapClusterPt d (.of_forall fun _ => pow_mem m _), fun γ V v => ?_⟩
  simp only [conj_pow]
  exact frequently_atTop.1 (MapClusterPt.frequently d (p := fun g => (γ * ε * γ⁻¹)⁻¹ * (γ * g * γ⁻¹) ∈ V)
    ((by fun_prop : Continuous fun g => (γ * ε * γ⁻¹)⁻¹ * (γ * g * γ⁻¹)).continuousAt.preimage_mem_nhds (by simpa only [inv_mul_cancel] using v)))
theorem c4_of : ProPGrothendieck.CurveTowers.T.B.C4 := by
  intro p hp Y T N ⟨⟨B₀, hN⟩, hL, nm⟩ B K₀ fd
  classical
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤ := fun a m => hL ▸ subset_adjoin _ _ m
  obtain ⟨i, hi⟩ : ∃ i : Y.Q →* (T.KK ≃ₐ[N] T.KK), ∀ q a, i q a = T.af q a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := T.af q) fun a => (tower_mem_fixedField_top_iff T _).1 (NL a a.2) q) fun q r => AlgEquiv.ext fun a => (DFunLike.congr_fun (map_mul T.af q r) a :), fun _ _ => rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩, rfl⟩
  have rk : ∀ σ : T.KK ≃ₐ[N] T.KK, (∀ a ∈ fx (Qb p) T.af ⊤, σ a = a) → σ ∈ i.range := fun σ h => by
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv h
    exact ⟨c, AlgEquiv.ext fun a => (hi c a).trans (DFunLike.congr_fun e a).symm⟩
  have : i.range.Normal := by
    rw [show i.range = b.ker from le_antisymm ?_ fun σ h => rk σ fun a m => ?_]
    · infer_instance
    · rintro _ ⟨q, rfl⟩
      exact AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb _ c).trans ((hi _ _).trans (T.lin.1 q c)))
    rw [← hL] at m
    induction m using adjoin_induction with
    | mem a m => exact σ.commutes ⟨a, m⟩
    | algebraMap c => rw [← hb, show b σ = 1 from h]; rfl
    | add _ _ _ _ s t => rw [map_add, s, t]
    | inv _ _ s => rw [map_inv₀, s]
    | mul _ _ _ _ s t => rw [map_mul, s, t]
  obtain ⟨U, u1, u2⟩ := c4_grp Y i (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ i fun t z => by simpa only [hi] using (isLocallyConstant_orbit_map₂ T.lin.2 z).eventually_eq t)
    (fun q r e => T.inj (RingEquiv.ext fun a => by rw [← hi, e, hi])) this
  obtain ⟨S₂, u1⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 u1
  obtain ⟨A, fA, a2, a4⟩ : ∃ A : Set T.KK, A.Finite ∧ ↑B ⊆ A ∧ ↑S₂ ⊆ A := ⟨B ∪ S₂, B.finite_toSet.union S₂.finite_toSet, fun _ => .inl, fun _ => .inr⟩
  have fA' : ∀ σ ∈ (adjoin N A).fixingSubgroup, ∀ a ∈ A, σ a = a := fun σ m a k => m ⟨a, subset_adjoin _ _ k⟩
  have cA := InfiniteGalois.fixingSubgroup_isClosed (adjoin N A)
  obtain ⟨K', _, k1⟩ := c4_op hN fA b bc hb
  obtain ⟨K₁, l, e, ro⟩ := exists_localFieldPairCondition Y.odd (K₀ ⊔ K')
  refine ⟨K₁, le_sup_left.trans l, e, fun n => ?_⟩
  obtain ⟨K, ϖ, ro⟩ := ro n
  obtain ⟨H₁, h1⟩ : ∃ H₁, H₁ = (adjoin N A).fixingSubgroup ⊓ K.fixingSubgroup.comap b := ⟨_, rfl⟩
  have lf : ∀ g, ∃ γ ∈ H₁, b γ = MeasureValuedCocycles.rs K g := fun g => by
    have m := (K.fixingSubgroupEquiv.symm g).2
    obtain ⟨γ, c, d⟩ := k1 (fixingSubgroup_le (le_sup_right.trans (l.trans ro.1)) m)
    exact ⟨γ, h1 ▸ ⟨c, show b γ ∈ _ from d ▸ m⟩, d⟩
  have dn : ∀ γ ∈ H₁, ∃ g, b γ = MeasureValuedCocycles.rs K g := fun γ m => ⟨K.fixingSubgroupEquiv ⟨_, (h1.le m).2⟩, rfl⟩
  have cH : IsClosed (H₁ : Set (T.KK ≃ₐ[N] T.KK)) := h1 ▸ cA.inter ((InfiniteGalois.fixingSubgroup_isClosed K).preimage bc)
  let f := MulSemiringAction.toRingAut (T.KK ≃ₐ[N] T.KK) T.KK
  let C := H₁ ⊓ Subgroup.centralizer (i.range : Set _)
  have cj : ∀ γ ∈ H₁, ∀ δ ∈ C, γ * δ * γ⁻¹ ∈ C := fun γ c δ m => ⟨H₁.mul_mem (H₁.mul_mem c m.1) (H₁.inv_mem c), Subgroup.Normal.conj_mem inferInstance _ m.2 γ⟩
  have zb : ∀ δ ∈ C, ∀ B' : Set T.KK, (∀ a ∈ B', δ a = a) → f δ ∈ InertialCentralizer T N B' := fun δ m B' h => by
    refine ⟨?_, (_root_.mem_fixingSubgroup_iff _).2 ?_⟩
    · rintro _ ⟨q, rfl⟩
      refine RingEquiv.ext fun a => ?_
      show T.af q (δ a) = δ (T.af q a)
      rw [← hi, ← hi]
      exact DFunLike.congr_fun (m.2 _ ⟨q, rfl⟩) a
    · rintro a ((o | o) | ⟨c, o, rfl⟩)
      · exact δ.commutes ⟨a, o⟩
      · exact h a o
      · exact (hb δ c).symm.trans (congrArg _ ((h1.le m.1).2 ⟨c, ro.2.1.2.2.1 c o⟩))
  have fB : ∀ δ ∈ C, ∀ a ∈ (B : Set T.KK), δ a = a := fun δ m a o => fA' δ (h1.le m.1).1 a (a2 o)
  let D : Subgroup (T.KK ≃ₐ[N] T.KK) := C ⊓ ⨅ γ : H₁, (InertialCentralizerPResidual T N B).comap (f.comp (MulAut.conj γ.1).toMonoidHom)
  have mD : ∀ δ, δ ∈ D ↔ δ ∈ C ∧ ∀ γ ∈ H₁, f (γ * δ * γ⁻¹) ∈ InertialCentralizerPResidual T N B := fun δ => and_congr_right fun _ => Subgroup.mem_iInf.trans Subtype.forall
  have lim : ∀ δ ∈ C, ∃ ε ∈ D, ∀ V ∈ 𝓝 (1 : T.KK ≃ₐ[N] T.KK), ∃ k, ε⁻¹ * δ ^ p ^ k ∈ V := fun δ m => by
    obtain ⟨ε, e1, e2⟩ := c4_lim p (C := C) (cH.inter (Set.isClosed_centralizer _)) m
    refine ⟨ε, (mD ε).2 ⟨e1, fun γ c => Subgroup.mem_sInf.2 ?_⟩, fun V v => ?_⟩
    · rintro H ⟨-, nH, ⟨j, hj⟩, B', hB⟩
      obtain ⟨k, kj, hk⟩ := e2 γ {σ | ∀ a ∈ B', σ a = a} ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨B', fun _ h => h⟩) j
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le kj
      have m1 := cj γ c δ m
      have m2 := mul_mem (inv_mem (cj γ c ε e1)) (pow_mem m1 (p ^ (j + k)))
      have m3 := hB (zb _ m2 _ fun a o => o.elim (fB _ m2 a) (hk a))
      have m4 : f (γ * δ * γ⁻¹) ^ p ^ j ∈ H := hj ▸ Subgroup.pow_index_mem (H.subgroupOf (InertialCentralizer T N B)) ⟨_, zb _ m1 _ (fB _ m1)⟩
      rwa [map_mul, map_pow, pow_add, pow_mul, H.mul_mem_cancel_right (pow_mem m4 _), map_inv, inv_mem_iff] at m3
    · obtain ⟨k, -, h⟩ := e2 1 V v 0
      exact ⟨k, by simpa using h⟩
  let Z := D.map f
  choose r hr using fun σ : Z => show ∃ g : Qb p ≃ₐ[K] Qb p, ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (g c) by
    obtain ⟨_, δ, m, rfl⟩ := σ
    obtain ⟨g, d⟩ := dn δ m.1.1
    exact ⟨g, fun c => (hb δ c).symm.trans (by rw [d]; rfl)⟩
  have ij := (algebraMap (Qb p) T.KK).injective
  let ρ : Z →* (Qb p ≃ₐ[K] Qb p) := .mk' r fun s t => AlgEquiv.ext fun c => ij (by rw [← hr, AlgEquiv.mul_apply, ← hr, ← hr]; rfl)
  have mr : ∀ g, g ∈ ρ.range ↔ ∃ δ ∈ D, b δ = MeasureValuedCocycles.rs K g := fun g => ⟨by
    rintro ⟨⟨_, δ, m, rfl⟩, rfl⟩
    exact ⟨δ, m, AlgEquiv.ext fun c => ij ((hb δ c).trans (hr ⟨_, δ, m, rfl⟩ c))⟩, fun ⟨δ, m, d⟩ => ⟨⟨_, δ, m, rfl⟩, AlgEquiv.ext fun c => ij ((hr _ c).symm.trans ((hb δ c).symm.trans (by rw [d]; rfl)))⟩⟩
  have nr : ρ.range.Normal := ⟨fun s m g => by
    obtain ⟨δ, m, d⟩ := (mr s).1 m
    obtain ⟨γ, c, k⟩ := lf g
    exact (mr _).2 ⟨γ * δ * γ⁻¹, (mD _).2 ⟨cj γ c δ m.1, fun γ' c' => by simpa only [mul_assoc, mul_inv_rev] using ((mD δ).1 m).2 _ (mul_mem c' c)⟩, by simp only [map_mul, map_inv, d, k]⟩⟩
  refine ⟨K, ϖ, Z, ρ, ro, ⟨nr, fun V => ?_⟩, ?_, hr⟩
  · have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono (le_sup_right (a := ρ.range)) V.isOpen)
    refine IsPGroup.iff_card.1 fun g => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨γ, c, d⟩ := lf g
    obtain ⟨O', o1, o2⟩ := ((RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ (MeasureValuedCocycles.rs K) fun t y => RestrictedRamification.eventually_algEquiv_apply_eq₃ t y).isClosedEmbedding fun a b t => AlgEquiv.ext fun y => (DFunLike.congr_fun t y :)).isEmbedding.isOpen_iff.1 V.isOpen
    have nb := (o1.preimage bc).mem_nhds (show b 1 ∈ O' by rw [map_one, ← map_one (MeasureValuedCocycles.rs K)]; exact o2.ge (one_mem V))
    obtain ⟨k, δ, d1, d2, d3⟩ := u2 γ (u1 γ fun a m => fA' γ (h1.le c).1 a (a4 m)) H₁ cH c _ nb
    obtain ⟨ε, e1, e2⟩ := lim δ ⟨d1, d2⟩
    obtain ⟨j, e2⟩ := e2 _ nb
    obtain ⟨s, t⟩ := dn δ d1
    obtain ⟨s', t'⟩ := dn ε e1.1.1
    have q1 : (s : _ ⧸ (ρ.range ⊔ V.toSubgroup)) = (g ^ p ^ k :) := QuotientGroup.eq.2 (Subgroup.mem_sup_right (o2.le (show MeasureValuedCocycles.rs K _ ∈ O' by
      simpa only [Set.mem_preimage, map_mul, map_inv, map_pow, d, t] using d3)))
    have q2 : (s' : _ ⧸ (ρ.range ⊔ V.toSubgroup)) = (s ^ p ^ j :) := QuotientGroup.eq.2 (Subgroup.mem_sup_right (o2.le (show MeasureValuedCocycles.rs K _ ∈ O' by
      simpa only [Set.mem_preimage, map_mul, map_inv, map_pow, t', t] using e2)))
    refine ⟨k + j, ?_⟩
    rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, ← q1, ← QuotientGroup.mk_pow, ← q2]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ((mr s').2 ⟨ε, e1, t'⟩))
  rintro _ ⟨δ, m, rfl⟩
  simpa using ((mD δ).1 m).2 1 (one_mem _)
theorem c4_holds : ProPGrothendieck.CurveTowers.T.B.C4 := c4_of
end ProPGrothendieck.CurveTowers.T.B
