import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open AbsoluteGrothendieck IntermediateField
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.L0 (Qb)
theorem isProPSurfaceGroup_of_presentation {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g : ℕ} {a b : Fin g → V} {y : Fin 0 → V} (pa : PreAll a b y) (hg : 2 ≤ g) (l : ℕ) : IsProPSurfaceGroup l a b :=
  ⟨hg, (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators a b y).symm.trans pa.1, fun T _ _ _ u v r => by
    obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := pa.2 T u v Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v _).trans r)
    exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩⟩
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {M : IntermediateField (Qb p) Ω}
theorem sq_hs : Function.Surjective (algebraMap (Qb p) (algebraicClosure (Qb p) Ω)) := fun c => by
  obtain ⟨d, e⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) c.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (mem_algebraicClosure_iff.1 c.2).isIntegral))
  exact ⟨d, Subtype.ext e⟩
theorem sq_lb (z : Ω) : z ∈ CurvesBelowTowersStatements.GeometricFunctionField M ↔ z ∈ M := by
  refine ⟨fun m => ?_, fun m => subset_adjoin _ _ m⟩
  have le : CurvesBelowTowersStatements.GeometricFunctionField M ≤ M.toSubfield.toIntermediateField fun c => by
      obtain ⟨d, rfl⟩ := sq_hs c
      exact M.algebraMap_mem d := adjoin_le_iff.2 fun x hx => hx
  exact le m
theorem genus_algebraicClosure_base_change [CharZero (algebraicClosure (Qb p) Ω)] [IsAlgClosed (algebraicClosure (Qb p) Ω)] (gn : IsFunctionFieldOfGenus (Qb p) M g) : IsFunctionFieldOfGenus (algebraicClosure (Qb p) Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) g :=
  genus_transport_of_ringEquiv sq_hs
    { toFun := fun z => ⟨z.1, (sq_lb z.1).2 z.2⟩
      invFun := fun z => ⟨z.1, (sq_lb z.1).1 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl } (fun _ => Subtype.ext rfl) gn
end
theorem sq_pre {p : ℕ} [Fact p.Prime] {g : ℕ} {Ω P : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {M : IntermediateField (Qb p) Ω} {h : Ge M →* P}
    (gn : IsFunctionFieldOfGenus (Qb p) M g) (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h) : ∃ (a b : Fin g → P) (y : Fin 0 → P), PreAll a b y := by
  have : CharZero (algebraicClosure (Qb p) Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) Ω) := IsAlgClosure.isAlgClosed (Qb p)
  have hι : Nonempty (algebraicClosure (Qb p) Ω →+* Qb p) := ⟨(RingEquiv.ofBijective (algebraMap (Qb p) (algebraicClosure (Qb p) Ω)) ⟨(algebraMap (Qb p) _).injective, sq_hs⟩).symm.toRingHom⟩
  have hn := genus_algebraicClosure_base_change gn
  obtain ⟨G, _, _, _, _, a, b, h', pre, c', s', k'⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS Set.univ mc.1 hι hn
  have := mc.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨φ, cφ, eφ⟩ := CurveSurfaceGroup.as_lift h' h c' s' mc.2.1 fun γ m => (mc.2.2.2.1.ge (k'.le m) : γ ∈ h.ker)
  obtain ⟨ψ, cψ, eψ⟩ := CurveSurfaceGroup.as_lift h h' mc.2.1 mc.2.2.1 c' fun γ m => (k'.ge (mc.2.2.2.1.le m) : γ ∈ h'.ker)
  have ψφ : ∀ u, ψ (φ u) = u := fun u => by obtain ⟨γ, rfl⟩ := s' u; rw [eφ, eψ]
  have φψ : ∀ u, φ (ψ u) = u := fun u => by obtain ⟨γ, rfl⟩ := mc.2.2.1 u; rw [eψ, eφ]
  refine ⟨fun i => φ (a i), fun i => φ (b i), Fin.elim0, ?_, fun T _ _ u v ξ r => ?_⟩
  · rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]
    exact (ProSigmaSurfaceGroups.rel_comp_map φ a b).trans ((congrArg φ pre.1).trans (map_one φ))
  · obtain ⟨t, ⟨t0, ta, tb⟩, tu⟩ := pre.2 T (fun _ _ _ => trivial) u v ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v ξ).symm.trans r)
    refine ⟨t.comp ψ, ⟨t0.comp_continuous cψ, fun i => (congrArg t (ψφ _)).trans (congrFun ta i), fun i => (congrArg t (ψφ _)).trans (congrFun tb i), fun c => c.elim0⟩, fun s ⟨s0, sa, sb, _⟩ => ?_⟩
    have := tu (s.comp φ) ⟨s0.comp_continuous cφ, funext sa, funext sb⟩
    exact MonoidHom.ext fun u => by rw [← this]; exact (congrArg s (φψ u)).symm
theorem sq_ab {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] {g : ℕ} {a b : Fin g → P} {y : Fin 0 → P} (pa : PreAll a b y) (hg : g ≤ 1) (u v : P) :
    u * v = v * u := by
  have cz : ∀ c : P, (∀ i, c * a i = a i * c) → (∀ i, c * b i = b i * c) → ∀ w, c * w = w * c := fun c ha hb w => by
    have cl : IsClosed ((Subgroup.centralizer {c} : Subgroup P) : Set P) := by
      have : ((Subgroup.centralizer {c} : Subgroup P) : Set P) = {w | c * w = w * c} := by ext w; simp [Subgroup.mem_centralizer_iff]
      rw [this]
      exact isClosed_eq (by fun_prop) (by fun_prop)
    simpa [Subgroup.mem_centralizer_iff] using sq_dn pa (Subgroup.centralizer {c}) cl (fun i => by simpa [Subgroup.mem_centralizer_iff] using ha i) (fun i => by simpa [Subgroup.mem_centralizer_iff] using hb i) (fun i => i.elim0) w
  have ss : Subsingleton (Fin g) := ⟨fun i j => Fin.ext (by omega)⟩
  have ab : ∀ i j, a i * b j = b j * a i := fun i j => by
    obtain rfl : g = 1 := le_antisymm hg (Nat.one_le_iff_ne_zero.2 fun o => (o ▸ i).elim0)
    have := pa.1
    rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators] at this
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, one_mul, mul_inv_eq_iff_eq_mul] at this
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact this
  have ca : ∀ i w, a i * w = w * a i := fun i => cz _ (fun j => by rw [Subsingleton.elim i j]) (ab i)
  have cb : ∀ i w, b i * w = w * b i := fun i => cz _ (fun j => (ab j i).symm) fun j => by rw [Subsingleton.elim i j]
  exact cz u (fun i => (ca i u).symm) (fun i => (cb i u).symm) v
theorem sq_kl {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] {l : ℕ} [Fact l.Prime] {g : ℕ} {a b : Fin g → V} (sf : IsProPSurfaceGroup l a b) {w : V} (cw : ∀ v, w * v = v * w) {T : Type} [Group T] (t : V →* T)
    (o : IsOpen (t.ker : Set V)) (pw : ∀ v, ∃ k : ℕ, t v ^ l ^ k = 1) : t w = 1 := by
  have := normal_sInf_pcS (p := l) (V := V)
  have := totallyDisconnected_quotient_sInf_pcS (p := l) (V := V)
  have : MeasureValuedCocycles.Pf (V ⧸ sInf (pcS l V)) := {}
  have sf' := sf_quotient_sInf_pcS sf
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' sf.1
  let S : CuspidalExtension.ProPSurfaceGroup l (n + 2) 0 (V ⧸ sInf (pcS l V)) := ⟨QuotientGroup.mk' (sInf (pcS l V)) ∘ a, QuotientGroup.mk' (sInf (pcS l V)) ∘ b, Fin.elim0, index_eq_prime_pow_quotient_sInf_pcS, by simpa [CuspidalExtension.rel, rel] using sf'.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using sf'.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
  have ce := (CuspidalExtension.unitriangular_CU_of_CZ CuspidalExtension.finiteOrderExponent_CZ_holds l _ 0 _ S (by omega)).1
  have m : (QuotientGroup.mk w : V ⧸ sInf (pcS l V)) ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 (QuotientGroup.mk_surjective.forall.2 fun v => congrArg QuotientGroup.mk (cw v).symm)
  have k : w ∈ sInf (pcS l V) := (QuotientGroup.eq_one_iff w).1 (ce.le m)
  exact Subgroup.mem_sInf.1 k t.ker (pPower_index_of_forall_pow_prime_pow_mem inferInstance o fun v => (pw v).imp fun k e => by rw [MonoidHom.mem_ker, map_pow]; exact e)
theorem t1e_sq_holds : CenterlessWithSurfaceGroupLayers := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h hp gn mc
  obtain ⟨a, b, y, pb⟩ := sq_pre gn mc
  have g2 : 2 ≤ g := by
    by_contra o
    obtain ⟨u, v, n⟩ := mc.2.2.2.2.1
    have k : u * v * u⁻¹ * v⁻¹ ∈ h.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, sq_ab pb (by omega) (h u) (h v)]
      group
    rw [mc.2.2.2.1] at k
    exact n (Subgroup.mem_sInf.2 fun U c => Subgroup.mem_sInf.1 k U ⟨c.1, c.2.1, fun _ _ _ => trivial, c.2.2.2⟩)
  obtain ⟨Γ, E, _, _, _, _, _, _, π, α, β, x, -, cπ, -, hyp⟩ := CurveGroupType.existsGraphMovingExtension_holds p hp g 1 le_rfl (by omega)
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage cπ))
  obtain ⟨q, kq⟩ := sq_q hyp.1 pb
  have lay : ∀ (O : OpenSubgroup P) (l : ℕ), ∃ a b : Fin (O.toSubgroup.index * (g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup l a b := fun O l => by
    obtain ⟨g1, a1, b1, y1, p1, e1⟩ := openSubgroup_preAll_riemann_hurwitz hyp.1 kq O.toSubgroup O.isOpen'
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
    have i0 : O.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain rfl : g1 = O.toSubgroup.index * (g' + 1 - 1) + 1 := by
      rw [Nat.add_sub_cancel]
      have : 2 * (g1 : ℤ) - 2 = 2 * ((O.toSubgroup.index * g' : ℕ) : ℤ) := by rw [e1]; push_cast; ring
      omega
    have := Nat.mul_pos (Nat.pos_of_ne_zero i0) (show 0 < g' + 1 - 1 by omega)
    exact ⟨a1, b1, isProPSurfaceGroup_of_presentation p1 (by omega) l⟩
  refine ⟨eq_bot_iff.2 fun z hz => Subgroup.mem_bot.2 (by_contra fun z1 => ?_), fun O l _ => lay O l⟩
  obtain ⟨N, nN, oN, hN⟩ := exists_open_normal_subgroup_subset_nhds_one (W := ({z} : Set P)ᶜ) isOpen_compl_singleton (fun o => z1 (Eq.symm o))
  have := N.quotient_finite_of_isOpen oN
  have zb1 : (QuotientGroup.mk z : P ⧸ N) ≠ 1 := fun o => hN ((QuotientGroup.eq_one_iff z).1 o) rfl
  generalize hzb : (QuotientGroup.mk z : P ⧸ N) = zb at zb1
  have lp : (orderOf zb).minFac.Prime := Nat.minFac_prime fun o => zb1 (orderOf_eq_one_iff.1 o)
  have ow := orderOf_pow_orderOf_div (orderOf_pos zb).ne' (Nat.minFac_dvd (orderOf zb))
  generalize (orderOf zb).minFac = l at lp ow
  generalize orderOf zb / l = k at ow
  have := Fact.mk lp
  have le : N ≤ (Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) := fun n hn => Subgroup.mem_comap.2 (Set.mem_of_eq_of_mem ((QuotientGroup.eq_one_iff n).2 hn) (one_mem _))
  obtain ⟨a1, b1, sf⟩ := lay ⟨_, Subgroup.isOpen_mono le oN⟩ l
  have oO : IsOpen (((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) : Subgroup P) : Set P) := Subgroup.isOpen_mono le oN
  have : CompactSpace ((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N)) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oO).isCompact
  let t : (Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) →* Subgroup.zpowers (zb ^ k) := ((QuotientGroup.mk' N).comp (Subgroup.subtype _)).codRestrict _ fun u => u.2
  have wO : z ^ k ∈ (Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) := Subgroup.mem_comap.2 (by rw [map_pow]; exact hzb ▸ Subgroup.mem_zpowers _)
  have ot : IsOpen (t.ker : Set ((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N))) := by
    have : (t.ker : Set ((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N))) = Subtype.val ⁻¹' (N : Set P) := by
      ext u
      exact ⟨fun m => (QuotientGroup.eq_one_iff u.1).1 (congrArg Subtype.val m), fun m => Subtype.ext ((QuotientGroup.eq_one_iff u.1).2 m)⟩
    rw [this]
    exact oN.preimage continuous_subtype_val
  have e := sq_kl sf (w := ⟨z ^ k, wO⟩) (fun v => Subtype.ext (Subgroup.mem_center_iff.1 (pow_mem hz k) v.1).symm) t ot fun v => ⟨1, by rw [pow_one, ← ow, ← Nat.card_zpowers]; exact pow_card_eq_one'⟩
  have e' : zb ^ k = 1 := by rw [← hzb]; exact congrArg Subtype.val e
  rw [e', orderOf_one] at ow
  exact lp.ne_one ow.symm
end ProPGrothendieck.MotivicMarkedExtensions.T1
