import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.SourceGroup.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FixedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Topology
open scoped Pointwise
theorem normal_range_conj₂ {Q : Type} [Group Q] : (MulAut.conj.range : Subgroup (MulAut Q)).Normal := ⟨by
  rintro _ ⟨q, rfl⟩ g
  exact ⟨g q, MulEquiv.ext fun x => by simp⟩⟩
theorem x1_cen {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (Q : Subgroup E) [Q.Normal] [CompactSpace Q] (U : OpenSubgroup Q) :
    ∃ V : Set E, IsOpen V ∧ 1 ∈ V ∧ ∀ e ∈ V, MulAut.conjNormal (H := Q) e ∈ MulAut.conj.range → ∃ u ∈ U, MulAut.conj u = MulAut.conjNormal (H := Q) e := by
  have o : IsOpen ((U : Set Q) * (Subgroup.center Q : Set Q)) := U.isOpen.mul_right
  have c := (Set.isClosed_centralizer (Q : Set E)).mul_left_of_isCompact (o.isClosed_compl.isCompact.image continuous_subtype_val)
  refine ⟨_, c.isOpen_compl, ?_, ?_⟩
  · rintro ⟨_, ⟨q, m, rfl⟩, z, hz, e⟩
    refine m ⟨1, U.one_mem, q, Subgroup.mem_center_iff.2 fun x => Subtype.ext ?_, one_mul q⟩
    have := hz x x.2
    rw [eq_inv_of_mul_eq_one_right e] at this
    exact (Commute.inv_right_iff.1 this).eq
  · rintro e m ⟨q, hq⟩
    obtain ⟨u, m, z, hz, rfl⟩ : q ∈ (U : Set Q) * (Subgroup.center Q : Set Q) := by_contra fun n => m ⟨q, ⟨q, n, rfl⟩, q.1⁻¹ * e, fun x m => by
      have : q.1 * x * q.1⁻¹ = e * x * e⁻¹ := congrArg (fun f : MulAut Q => (f ⟨x, m⟩).1) hq
      rw [eq_mul_inv_iff_mul_eq] at this
      rw [mul_assoc, ← this]
      group, mul_inv_cancel_left _ _⟩
    refine ⟨u, m, Eq.trans (MulEquiv.ext fun x => ?_) hq⟩
    simp only [MulAut.conj_apply, mul_inv_rev]
    rw [mul_assoc u z, ← Subgroup.mem_center_iff.1 hz x]
    group
variable {p : ℕ} {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] {C : Set (ValuationSubring L)} {j : (Ω ≃ₐ[L] Ω) →* E}
theorem x1_in (jk : j.ker = (MaxProPUnramifiedKernel L C p).map (ProPGrothendieck.Ge L).subtype) [((ProPGrothendieck.Ge L).map j).Normal] :
    InnerActingElements p L C = MulAut.conj.range.comap ((MulAut.conjNormal (H := (ProPGrothendieck.Ge L).map j)).comp j) := by
  rw [InnerActingElements, ← jk]
  refine le_antisymm (sup_le (fun u m => ⟨⟨_, u, m, rfl⟩, MulAut.conjNormal_val.symm⟩) ((Subgroup.closure_le _).2 fun s H => ⟨1, MulEquiv.ext ?_⟩)) ?_
  · rintro ⟨_, u, m, rfl⟩
    have := H u m
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
    exact Subtype.ext (by simpa using this.symm)
  · rintro s ⟨⟨_, v, m, rfl⟩, e⟩
    rw [← mul_inv_cancel_left v s]
    refine Subgroup.mul_mem_sup m (Subgroup.subset_closure fun u n => ?_)
    have : j v * j u * (j v)⁻¹ = j s * j u * (j s)⁻¹ := congrArg (fun f : MulAut ((ProPGrothendieck.Ge L).map j) => (f ⟨_, u, n, rfl⟩).1) e
    simp only [MonoidHom.mem_ker, map_mul, map_inv]
    rw [show (j v)⁻¹ * j s * j u * ((j v)⁻¹ * j s)⁻¹ * (j u)⁻¹ = (j v)⁻¹ * (j s * j u * (j s)⁻¹) * j v * (j u)⁻¹ by group, ← this]
    group
theorem x1_mk (θ : Ω ≃ₐ[algebraicClosure K Ω] Ω) (h : ∀ x ∈ L, θ x = x) : ∃ g ∈ ProPGrothendieck.Ge L, ∀ x, g x = θ x :=
  ⟨.ofRingEquiv (f := θ.toRingEquiv) fun z => h z z.2, (hm_mem _).2 fun x hx => θ.commutes ⟨x, mem_algebraicClosure_iff.2 hx⟩, fun _ => rfl⟩
theorem x1_up (fg : L.FG) : ∃ t : Finset Ω, ∀ s : Ω ≃ₐ[K] Ω, (∀ z ∈ t, s z = z) → ∃ g : Ω ≃ₐ[L] Ω, ∀ x, g x = s x := by
  obtain ⟨t, ht⟩ := fg
  refine ⟨t, fun s hs => ⟨.ofRingEquiv (f := s.toRingEquiv) fun ⟨z, m⟩ => ?_, fun _ => rfl⟩⟩
  change s z = z
  rw [← ht] at m
  induction m using adjoin_induction with
  | mem x m => exact hs x m
  | algebraMap c => exact s.commutes c
  | add x y _ _ h1 h2 => rw [map_add, h1, h2]
  | inv x _ h1 => rw [map_inv₀, h1]
  | mul x y _ _ h1 h2 => rw [map_mul, h1, h2]
theorem x1_sa (hp : p.Prime) (jk : j.ker = (MaxProPUnramifiedKernel L C p).map (ProPGrothendieck.Ge L).subtype) {b : Ω ≃ₐ[L] Ω} {θ θ' : Ω ≃ₐ[algebraicClosure K Ω] Ω} {φ' : (Ω ≃ₐ[L] Ω) →* E}
    (c : CarriesOnGeometricGroups (j.comp (MulAut.conj b).toMonoidHom) j θ) (c' : CarriesOnGeometricGroups φ' j θ') (o : ∀ x ∈ L, θ (θ' x) = x) : ActsTriviallyOnProGroup {p} L C (θ.toRingEquiv * b.toRingEquiv) := by
  have k : ∀ v u : ProPGrothendieck.Ge L, j v = j u → v * u⁻¹ ∈ NuS L C {p} := fun v u e => by
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C hp, ← Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective, ← jk, MonoidHom.mem_ker]
    simp [e]
  obtain ⟨g, g0, hg⟩ := x1_mk (θ'.trans θ) o
  replace hg : ∀ x, g x = θ (θ' x) := hg
  intro u
  obtain ⟨y, y0, y1, y2⟩ := c u u.2
  obtain ⟨z, z0, z1, -⟩ := c' _ (normal_geometricGroup.conj_mem _ u.2 b)
  have v0 := normal_geometricGroup.conj_mem _ z0 g
  have v1 : ∀ x, (g * z * g⁻¹) (θ x) = θ ((b * u * b⁻¹) x) := fun x => by
    obtain ⟨x, rfl⟩ := θ'.surjective x
    rw [← hg, ← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, hg, z1]
  obtain ⟨w, -, w1, w2⟩ := c _ v0
  obtain rfl : w = b * u * b⁻¹ := AlgEquiv.ext fun x => θ.injective ((w1 x).symm.trans (v1 x))
  refine ⟨⟨_, v0⟩, ⟨_, normal_geometricGroup.conj_mem' _ y0 b⟩, fun x => ⟨?_, ?_⟩, k _ _ (by simpa using w2.symm), k _ _ (by simp [y2, mul_assoc])⟩
  · exact (v1 (b x)).trans (congrArg (fun y => θ (b (u.1 y))) (b.symm_apply_apply x))
  · exact (y1 (b x)).trans (congrArg θ (b.apply_symm_apply _).symm)
theorem x1_of (_gs : SubPadicGaloisFieldClass) (_sm : TrivialCentraliserInfiniteImageUp) (x3 : X3) (nbg : NBg) : X1 := by
  classical
  intro p _ K Ω _ _ _ _ _ L C p2 sp cv ⟨x, y, ab⟩ hy' A B nA nB cm inf
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have := compactSpace_Ge L
  have hι := (inH.emb p (algebraicClosure K Ω) K sp).1
  obtain ⟨E, _, _, _, _, j, -, jc, js, jk, -⟩ := exists_source_group_factorization (C := C) (p := p) (φ := (1 : _ →* Ω ≃ₐ[L] Ω)) continuous_const fun _ _ => rfl
  obtain ⟨M, D, ψ, m1, m2, e, m3, n4, n5⟩ := exists_curve_over_algebraicClosure_nu_iff p cv
  obtain ⟨h, H, hh⟩ := exists_gk_hom_to_map jc jk m1 ψ m2 m3
  have := (Ge_normal₃ L).map j js
  have : CompactSpace ((ProPGrothendieck.Ge L).map j) := isCompact_iff_compactSpace.1 ((isCompact_iff_compactSpace.2 ‹CompactSpace (ProPGrothendieck.Ge L)›).image jc)
  obtain ⟨T, hT⟩ := x3 p {p} K Ω L C p2 rfl ⟨K, _, Algebra.id K, IsGalois.self K, sp⟩ cv.1 cv.2.1 cv.2.2.2.2 ⟨x, y, by rwa [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C Fact.out]⟩
  rw [x1_in jk] at cm inf ⊢
  set κ := (MulAut.conjNormal (H := (ProPGrothendieck.Ge L).map j)).comp j with hκ
  have ni := normal_range_conj₂ (Q := (ProPGrothendieck.Ge L).map j)
  have na : (⟨_, x.1, x.2, rfl⟩ * ⟨_, y.1, y.2, rfl⟩ : (ProPGrothendieck.Ge L).map j) ≠ ⟨_, y.1, y.2, rfl⟩ * ⟨_, x.1, x.2, rfl⟩ := fun a => ab (by
    have : j x * j y = j y * j x := congrArg Subtype.val a
    rw [← Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective, ← jk, MonoidHom.mem_ker]
    simp [this])
  have core : ∀ b ∈ B, ∃ θ : Ω ≃ₐ[algebraicClosure K Ω] Ω, CarriesHomTo θ (κ b ∘ h) h := fun b hb =>
    nbg p _ Ω _ M D h p2 hι H K _ M D h (κ b).toMonoidHom (A.map (κ.prod (κ.comp (MulAut.conj b).toMonoidHom))) sp H
      (hy'.imp (.imp_right n5) (.imp_left (.imp_right n4))) (continuous_conjNormal₃ _ _) ⟨_, _, (κ b).injective.ne na⟩
      (by
        rintro _ ⟨a, -, rfl⟩
        exact ⟨continuous_conjNormal₃ _ _, continuous_conjNormal₃ _ _, fun u => by simp⟩)
      (by
        rw [Subgroup.relIndex_comap] at inf
        refine Subgroup.relIndex_eq_zero_of_le_right ?_ inf
        rintro _ ⟨a, m, rfl⟩
        exact ⟨_, ⟨_, nA.conj_mem' a m b, rfl⟩, by simp [mul_assoc]⟩)
      fun U => by
        obtain ⟨V, oV, V1, hV⟩ := x1_cen _ U
        obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oV.preimage jc) (show j 1 ∈ V by rwa [map_one])
        obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset (W : Set (Ω ≃ₐ[L] Ω))).1 W.toOpenSubgroup.mem_nhds_one
        obtain ⟨t, ht⟩ := x1_up cv.1
        refine ⟨S ∪ t, fun s κ₁ κ₂ hs c c' => ?_⟩
        rintro _ ⟨a, m, rfl⟩
        obtain ⟨g, hg⟩ := ht s fun z m => hs z (Finset.mem_union_right _ m)
        have gW : g ∈ W.toSubgroup := hS g fun z m => (hg z).trans (hs z (Finset.mem_union_left _ m))
        have cj : ∀ a : Ω ≃ₐ[L] Ω, ∀ x, (g * a * g⁻¹) (s x) = s (a x) := fun a x => by
          rw [← hg, ← hg, ← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply]
        have nW := W.isNormal'
        obtain ⟨q, q1, q2⟩ := hV (j (b * (g * a * g⁻¹) * b⁻¹ * (g * (b * a * b⁻¹) * g⁻¹)⁻¹)) (hW (show _ ∈ W.toSubgroup by
          rw [← QuotientGroup.eq_one_iff] at gW ⊢
          simp [gW])) (by
            have h1 := cm (Subgroup.commutator_mem_commutator m hb)
            have h2 := cm (Subgroup.commutator_mem_commutator (nA.conj_mem a m g) hb)
            convert mul_mem (inv_mem h2) ((ni.comap κ).conj_mem _ h1 g) using 0
            rw [Subgroup.mem_comap, commutatorElement_def, commutatorElement_def]
            congr! 3
            group
            rfl)
        refine ⟨q, q1, g * a * g⁻¹, nA.conj_mem a m g, Prod.ext (conj_conjNormal_eq_conjNormal ψ e s.injective h hh c (cj a)).symm ?_⟩
        change MulAut.conjNormal (j (b * (g * a * g⁻¹) * b⁻¹)) = _ * (κ₂ * MulAut.conjNormal (j (b * a * b⁻¹)) * κ₂⁻¹)
        rw [conj_conjNormal_eq_conjNormal ψ e s.injective h hh c' (cj _), q2, ← map_mul, ← map_mul, inv_mul_cancel_right]
  choose! θ hθ using core
  have nc : ∀ b ∈ B, CarriesOnGeometricGroups (j.comp (MulAut.conj b).toMonoidHom) j (θ b) := fun b hb => (ca_iff_carriesOnGeometricGroups e e (fun u => by simp [κ, hh]) hh _).1 (hθ b hb)
  have tt : ∀ b : B, ∃ τ : T, ∀ x ∈ L, θ b x = τ.1 x := fun ⟨b, hb⟩ => by
    have one := fixed_tower_holds p _ Ω _ M D h p2 hι H ⟨_, _, na⟩ M h ((θ b⁻¹).trans (θ b)) .refl m1.1 (fun u => by
      obtain ⟨v, e, f⟩ := hθ b hb u
      obtain ⟨w, e', f'⟩ := hθ _ (inv_mem hb) v
      exact ⟨w, fun x => (e _).trans (congrArg (θ b) (e' x)), by simp [f', f]⟩) fun u => ⟨u, fun _ => rfl, rfl⟩
    obtain ⟨τ, m, o⟩ := hT b.toRingEquiv ((θ b).restrictScalars K) (fun x m => b.commutes ⟨x, m⟩) (fun x => ⟨fun a => b.symm_apply_apply x ▸ isAlgebraic_algEquiv_apply₂ b.symm a, isAlgebraic_algEquiv_apply₂ b⟩)
      (fun x hx => (θ b).commutes ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      (x1_sa Fact.out jk (nc b hb) (nc _ (inv_mem hb)) fun x m => one x fun u _ => (e u x).symm.trans ((ψ u).1.commutes ⟨x, m⟩))
    exact ⟨⟨τ, m⟩, o⟩
  choose τ hτ using tt
  have : Finite (B ⧸ (MulAut.conj.range.comap κ).subgroupOf B) := Finite.of_injective (fun c => τ c.out) fun c c' o => by
    rw [← c.out_eq', ← c'.out_eq']
    beta_reduce at o
    generalize c.out = b, c'.out = b' at o ⊢
    obtain ⟨g, g0, hg⟩ := x1_mk ((θ b').trans (θ b).symm) fun x m => (θ b).symm_apply_eq.2 (by rw [hτ b x m, o]; exact hτ b' x m)
    replace hg : ∀ x, θ b (g x) = θ b' x := fun x => (hg x).symm ▸ (θ b).apply_symm_apply _
    refine QuotientGroup.eq.2 ((ni.comap κ).mem_comm (a := b') (b := b⁻¹) ⟨⟨_, g, g0, rfl⟩⁻¹, ?_⟩)
    rw [map_mul, map_inv κ, eq_mul_inv_iff_mul_eq]
    refine MulEquiv.ext fun ⟨_, u, m, rfl⟩ => Subtype.ext ?_
    obtain ⟨v, -, v1, v2⟩ := nc b b.2 u m
    obtain ⟨w, -, w1, w2⟩ := nc b' b'.2 u m
    have : g * w = v * g := AlgEquiv.ext fun x => (θ b).injective (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg, ← w1, ← v1, hg])
    have := congrArg j this
    rw [map_mul, map_mul, v2, w2, ← eq_inv_mul_iff_mul_eq] at this
    simpa [κ, mul_assoc] using this.symm
  exact Subgroup.index_ne_zero_of_finite
end ProPGrothendieck.HyperbolicCurves
