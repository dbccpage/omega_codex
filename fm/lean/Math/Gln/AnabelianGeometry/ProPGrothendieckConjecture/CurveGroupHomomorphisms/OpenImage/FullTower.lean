import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω]
  [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} {L : IntermediateField K Ω} {D : Subgroup Q} {h : Ge L →* D}

theorem exists_solution_of_fullTower_embedding (F : InF) (hS : IsOddProPSurfaceGroup p a b) (hD : IsOpen (D : Set Q)) (hh : Function.Surjective h)
    {T : BranchedGaloisCover (algebraicClosure K Ω) D} {e} (hR : Rep L h T e) (T0 : BranchedGaloisCover (algebraicClosure K Ω) Q)
    (ε : T0.KK →ₐ[algebraicClosure K Ω] Ω) (hF : T0.IsFreeOnPlacesWithGenus g) (hε : ∀ s z, ε (T0.af (h s) z) = s.1 (ε z)) :
    ∃ (n : ℕ) (a' b' : Fin n → (⊤ : Subgroup D)) (K1 : IntermediateField _ T.KK), n + D.index = 1 + D.index * g ∧ IsOddProPSurfaceGroup p a' b' ∧
      T.Sol n K1 ∧ ∀ x, (∃ z, ε z = x) ↔ ∃ w ∈ K1, e w = x := by
  obtain ⟨n, a', b', T', i, h1, h2, h3, h4⟩ := exists_fullTower_restrict_openSubgroup F hS T0 hF D hD
  obtain ⟨θ, hθ⟩ := exists_algHom_factor_of_mem_range (ε.comp i.toAlgHom) e fun z => (hR.1 _).2 fun s hs => by
    have := hε s (i z)
    rw [show h s = 1 from hs, OneMemClass.coe_one, map_one] at this
    exact this.symm
  have hθ' : ∀ z, e (θ z) = ε (i z) := hθ
  refine ⟨n, a', b', _, h1, h2, ⟨T', θ, h3, fun d z => ?_, rfl⟩, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hh d
    apply e.injective
    show e _ = e _
    rw [hθ', hR.2, hθ', h4, hε]
  · rintro ⟨z, rfl⟩
    exact ⟨θ (i.symm z), ⟨_, rfl⟩, by rw [hθ', i.apply_symm_apply]⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨i z, (hθ' z).symm⟩

theorem map_fixedField_le_of_towers (F : InF) (Z : PadicConstantsStatements) (xu : EquivariantOfEquivariantOnOpen) (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (algebraicClosure K Ω →+* Qb p))
    (hD : IsOpen (D : Set Q)) (hh : Function.Surjective h)
    {T : BranchedGaloisCover (algebraicClosure K Ω) D} {e} (hR : Rep L h T e) (T0 T0' : BranchedGaloisCover (algebraicClosure K Ω) Q)
    (ε : T0.KK →ₐ[algebraicClosure K Ω] Ω) (ε' : T0'.KK →ₐ[algebraicClosure K Ω] Ω) (hF : T0.IsFreeOnPlacesWithGenus g) (hF' : T0'.IsFreeOnPlacesWithGenus g)
    (hε : ∀ s z, ε (T0.af (h s) z) = s.1 (ε z)) (hε' : ∀ s z, ε' (T0'.af (h s) z) = s.1 (ε' z)) :
    (fx _ T0.af ⊤).map ε ≤ (fx _ T0'.af ⊤).map ε' := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  obtain ⟨n, a1, b1, K1, e1, s1, t1, r1⟩ := exists_solution_of_fullTower_embedding F hS hD hh hR T0 ε hF hε
  obtain ⟨n', -, -, K2, e2, -, t2, r2⟩ := exists_solution_of_fullTower_embedding F hS hD hh hR T0' ε' hF' hε'
  obtain rfl : n = n' := by omega
  obtain rfl := Z.unq p _ D a1 b1 s1 hι T K1 K2 t1 t2
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_restrict_of_range_eq ε.toRingHom ε'.toRingHom (RingEquiv.refl Ω) (fun z => (r2 _).2 ((r1 _).1 ⟨z, rfl⟩))
    (fun w => ((r1 _).2 ((r2 _).1 ⟨w, rfl⟩)).imp fun _ h => h.symm)
  have hτ' : ∀ z, ε' (τ z) = ε z := hτ
  have key := xu p _ Q a b D T0 T0' id τ 1 hS hι hD hF
    (fun c => ε'.injective ((hτ' _).trans ((ε.commutes c).trans (ε'.commutes c).symm))) (fun v hv z => by
      obtain ⟨s, hs⟩ := hh ⟨v, hv⟩
      obtain rfl : (h s : Q) = v := congrArg Subtype.val hs
      apply ε'.injective
      show ε' _ = ε' (T0'.af (h s) _)
      rw [hτ', hε, hε', hτ'])
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨τ z, (tower_mem_fixedField_top_iff _ _).2 fun d => ?_, hτ' z⟩
  exact (key d z).symm.trans (congrArg τ ((tower_mem_fixedField_top_iff _ _).1 hz d))

theorem exists_galois_stable_full_tower [CharZero K] [IsAlgClosed Ω] (F : InF) (Z : PadicConstantsStatements) (hl : RestrictionToConstantsOpenSurjective) (ho : GaloisActsOnTower) (xt : OpenSubgroupActionExtends) (xu : EquivariantOfEquivariantOnOpen) {C} (hc : Cv L C)
    (hS : IsOddProPSurfaceGroup p a b) (hp : IsSubPadic p K) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (hD : IsOpen (D : Set Q)) (hq : IsStableUnramifiedProPQuotient L C p h)
    (κ : (Ω ≃ₐ[L] Ω) → MulAut Q) (k0 : κ 1 = 1) (k1 : ∀ s (x y : Ge L), y.1 = s * x.1 * s⁻¹ → (h y : Q) = κ s (h x))
    (k2 : ∀ x, Continuous fun s => κ s x) {T : BranchedGaloisCover (algebraicClosure K Ω) D} {e} (hR : Rep L h T e)
    {n : ℕ} {a' b' : Fin n → (⊤ : Subgroup D)} (hS' : IsOddProPSurfaceGroup p a' b') {K1} (hK : T.Sol n K1) :
    ∃ (T0 : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T0.KK →ₐ[algebraicClosure K Ω] Ω), T0.IsFreeOnPlacesWithGenus g ∧
      (∀ s z, ε (T0.af (h s) z) = s.1 (ε z)) ∧ ∀ s : Ω ≃ₐ[L] Ω, ∃ τ : T0.KK ≃+* T0.KK, (∀ z, ε (τ z) = s (ε z)) ∧
        ∀ d z, τ (T0.af d z) = T0.af (κ s d) (τ z) := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have := hc.2.2.2.1
  obtain ⟨-, -, hN, -, l5⟩ := hl K Ω L C hc
  have ov := ho K Ω L C hc D h T e hq.2.1 hq.2.2.2 hR
  have st : ∀ s : Ω ≃ₐ[L] Ω, ∀ z ∈ K1, ∃ w ∈ K1, e w = s (e z) := fun s z hz => by
    obtain ⟨σ, τ, κ', o1, o2, -⟩ := ov s
    obtain ⟨K2, hK2, h2⟩ := (F.twistAux₂ _ D T σ τ κ' ∅ o1).2 n K1 hK
    rw [← Z.unq p _ D a' b' hS' hι T K1 K2 hK hK2] at h2
    exact ⟨τ z, (h2 z).2 hz, o2 z⟩
  obtain ⟨T1, θ, hf, hm, rfl⟩ := hK
  have ea : ∀ s z, (e.comp θ) (T1.af (h s) z) = s.1 ((e.comp θ) z) := fun s z => by
    rw [AlgHom.comp_apply, hm, hR.2]; rfl
  have eb : ∀ (s : Ω ≃ₐ[L] Ω) z, ∃ w, (e.comp θ) w = s ((e.comp θ) z) := fun s z => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := st s (θ z) ⟨z, rfl⟩
    exact ⟨w, hw⟩
  generalize e.comp θ = η at ea eb
  have ec : ∀ s : Ω ≃ₐ[L] Ω, ∃ (τ : RingAut T1.KK) (κ' : MulAut D), (∀ z, η (τ z) = s (η z)) ∧ (∀ v : D, (κ' v : Q) = κ s v) ∧
      ∀ d z, τ (T1.af d z) = T1.af (κ' d) (τ z) := fun s => by
    obtain ⟨τ, hτ⟩ := exists_ringEquiv_restrict_of_range_eq η.toRingHom η.toRingHom s.toRingEquiv (eb s) fun w =>
      (eb s.symm w).imp fun z hz => (s.symm_apply_eq.1 hz.symm)
    have hτ' : ∀ z, η (τ z) = s (η z) := hτ
    obtain ⟨-, -, κ', -, -, -, o4⟩ := ov s
    refine ⟨τ, κ', hτ', fun v => ?_, fun d z => ?_⟩
    · obtain ⟨x, rfl⟩ := hq.2.1 v
      rw [← o4 x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, k1 s x _ rfl]
    · obtain ⟨x, rfl⟩ := hq.2.1 d
      apply η.injective
      show η _ = η _
      rw [← o4 x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, ea, hτ', hτ', ea]
      show _ = s (x.1 (s.symm (s _)))
      rw [s.symm_apply_apply]
  obtain ⟨T0, i, t1, t2⟩ := xt p _ Q a b K D a' b' T1 hS hp hD hS' hf fun B N d hN => by
    have w1 : {s : Ω ≃ₐ[L] Ω | ∀ x ∈ B.image η, s x = x} ∈ nhds 1 := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨_, fun _ h => h⟩
    have w2 : (fun s => d * (κ s d)⁻¹) ⁻¹' (N : Set Q) ∈ nhds 1 :=
      (hN.preimage (continuous_const.mul (k2 d).inv)).mem_nhds (by simp [k0])
    obtain ⟨U, hU⟩ := exists_openSubgroup_subset_of_mem_nhds_one (Filter.inter_mem w1 w2)
    obtain ⟨c, hc⟩ := l5 U
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨s, s1, s2⟩ := hc σ hσ
    obtain ⟨τ, κ', u1, u2, u3⟩ := ec s
    refine ⟨τ, κ s, κ', ⟨fun x => η.injective ?_, u3, fun z hz => η.injective ?_⟩, u2, (hU s s1).2⟩
    · exact (u1 _).trans ((congrArg s (η.commutes x)).trans ((s2 x).trans (η.commutes _).symm))
    · exact (u1 _).trans ((hU s s1).1 _ (Finset.mem_image_of_mem _ hz))
  refine ⟨T0, η.comp i.symm.toAlgHom, t1, fun s z => ?_, fun s => ?_⟩
  · obtain ⟨z, rfl⟩ := i.surjective z
    show η (i.symm _) = s.1 (η (i.symm _))
    rw [← t2, i.symm_apply_apply, i.symm_apply_apply, ea]
  · obtain ⟨τ, κ', u1, u2, u3⟩ := ec s
    obtain ⟨σ, -, -, -, -, o3, -⟩ := ov s
    refine ⟨(i.symm.toRingEquiv.trans τ).trans i.toRingEquiv, fun z => ?_,
      xu p _ Q a b D T0 T0 σ _ (κ s) hS hι hD t1 (fun c => ?_) fun v hv z => ?_⟩
    · show η (i.symm (i (τ (i.symm z)))) = s (η (i.symm z))
      rw [i.symm_apply_apply, u1]
    · show i (τ (i.symm _)) = _
      rw [i.symm.commutes, ← i.commutes]
      exact congrArg i (η.injective ((u1 _).trans ((congrArg s (η.commutes c)).trans ((o3 c).trans (η.commutes _).symm))))
    · obtain ⟨z, rfl⟩ := i.surjective z
      show i (τ (i.symm _)) = T0.af _ (i (τ (i.symm _)))
      rw [← t2 ⟨v, hv⟩, i.symm_apply_apply, i.symm_apply_apply, u3, t2, u2]
end ProPGrothendieck
