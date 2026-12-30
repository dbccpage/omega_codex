import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q}
  {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] {ζ ζ' : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a) (T' : MarkedPuncturedLine p x ζ' a)
omit [CharZero k] in
theorem ac_eq {Ω : Type} [Field Ω] [Algebra k Ω] (θ : κ →ₐ[k] Ω) : ∃ ε : κ ≃ₐ[k] algebraicClosure k Ω, ∀ y, (ε y : Ω) = θ y := by
  have := IsAlgClosure.isAlgClosed k (K := κ)
  let f : κ →ₐ[k] algebraicClosure k Ω := θ.codRestrict (algebraicClosure k Ω).toSubalgebra fun y => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k κ (algebraicClosure k Ω) := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.IsAlgebraic κ (algebraicClosure k Ω) := .tower_top (K := k) κ
  exact ⟨.ofBijective f IsAlgClosed.algebraMap_bijective_of_isIntegral, fun _ => rfl⟩
omit [Fact p.Prime] in
theorem ac_pi : ∃ π : (T.Ω ≃ₐ[T.M] T.Ω) →* (κ ≃ₐ[k] κ), Continuous π ∧ Function.Surjective π ∧ (∀ s y, T.θ (π s y) = s (T.θ y)) ∧ π.ker ≤ Ge T.M := by
  classical
  obtain ⟨ε, e⟩ := ac_eq T.θ
  have : Algebra.IsAlgebraic k⟮T.z.1⟯ T.Ω := by rw [T.gen]; infer_instance
  have cv := (FinitelyGeneratedFields.Cv_adjoin_of_transcendental T.z.1 fun h => T.tr ((isAlgebraic_algHom_iff T.M.val Subtype.val_injective).1 h)).2.2.1
  rw [T.gen] at cv
  let π := ε.symm.autCongr.toMonoidHom.comp (restrictToConstants T.M)
  have h : ∀ s y, T.θ (π s y) = s (T.θ y) := fun s y => by
    rw [← e, ← e]; exact congrArg _ (ε.apply_symm_apply _)
  refine ⟨π, continuous_of_continuousAt_one _ fun U hU => ?_, ε.symm.autCongr.surjective.comp (restrictToConstants_surjective₂ T.M cv), h, fun s o => (mem_Ge_iff_fixes_algebraic _ _).2 fun y m => ?_⟩
  · rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image T.θ, fun s o => hS _ fun y m => T.θ.injective ((h _ _).trans (o _ (Finset.mem_image_of_mem _ m)))⟩
  · obtain ⟨c, o'⟩ := ε.surjective ⟨y, mem_algebraicClosure_iff.2 m⟩
    obtain rfl : T.θ c = y := (e c).symm.trans (congrArg Subtype.val o')
    rw [← h, o]; rfl
omit [Fact p.Prime] in
theorem ac_iso : ∃ ψ : T.Ω ≃ₐ[k] T'.Ω, ψ T.z = T'.z ∧ ∀ y, ψ (T.θ y) = T'.θ y := by
  have A : ∀ {ζ : ℕ → κ} (T : MarkedPuncturedLine p x ζ a), ∃ e : RatFunc k ≃ₐ[k] T.M, e RatFunc.X = T.z := fun T =>
    ⟨(RatFunc.algEquivOfTranscendental T.z.1 fun h => T.tr ((isAlgebraic_algHom_iff T.M.val Subtype.val_injective).1 h)).trans (equivOfEq T.gen), Subtype.ext (RatFunc.algEquivOfTranscendental_X _ _)⟩
  obtain ⟨e, he⟩ := A T
  obtain ⟨e', he'⟩ := A T'
  have : IsAlgClosure T.M T.Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure T'.M T'.Ω := ⟨inferInstance, inferInstance⟩
  have c := IsAlgClosure.equivOfEquiv_algebraMap T.Ω T'.Ω (e.symm.trans e').toRingEquiv
  let ψ : T.Ω ≃ₐ[k] T'.Ω := .ofRingEquiv (f := IsAlgClosure.equivOfEquiv T.Ω T'.Ω (e.symm.trans e').toRingEquiv) fun y => (c (algebraMap k _ y)).trans (congrArg _ ((e.symm.trans e').commutes y))
  obtain ⟨ε, h⟩ := ac_eq T'.θ
  obtain ⟨ε', h'⟩ := ac_eq (ψ.toAlgHom.comp T.θ)
  obtain ⟨π, -, ps, pe, -⟩ := ac_pi T'
  obtain ⟨s, hs⟩ := ps (ε'.trans ε.symm)
  refine ⟨ψ.trans (s.symm.restrictScalars k), ?_, fun y => s.symm_apply_eq.2 ?_⟩
  · exact (congrArg s.symm (c T.z)).trans ((s.symm.commutes _).trans (by simp [← he, he']))
  · rw [← pe, hs, ← h]; simpa using (h' y).symm
end
theorem ac_of : CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → MarkedLineOuterActionExists := by
  intro ru ti p _ Q _ _ _ _ _ _ n x mk pp k κ _ _ _ _ _ ζ a T
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := isGalois_of_isAlgClosed_of_charZero T.M
  have N := Ge_normal₃ T.M
  have := compactSpace_Ge T.M
  obtain ⟨π, pc, ps, pe, pk⟩ := ac_pi T
  choose β b1 b2 using fun s : T.Ω ≃ₐ[T.M] T.Ω => ac_st T T (s.restrictScalars k) (s.commutes T.z) ru ti pp (la := ck p (π s)) fun m =>
    (pe s _).symm.trans (by rw [((ru p κ).2 ζ T.ep).2.2.2.2, map_pow])
  have b : ∀ s (u v : Ge T.M), v.1 = s * u.1 * s⁻¹ → T.h v = β s (T.h u) := fun s u v e => b2 s u v fun y => by simp [e]
  have b' : ∀ s u, β s (T.h u) = T.h ⟨_, N.conj_mem _ u.2 s⟩ := fun s u => (b s u _ rfl).symm
  have q : Continuous (Prod.map (id : (T.Ω ≃ₐ[T.M] T.Ω) → _) T.h) := continuous_id.prodMap T.hc
  refine ⟨⟨_, π, .mk' β fun s t => MulEquiv.ext (T.hs.forall.2 fun u => by simp [b', mul_assoc]), pc, ps,
    (q.isClosedMap.isQuotientMap q (Function.surjective_id.prodMap T.hs)).continuous_iff.2 ((T.hc.comp (Continuous.subtype_mk (by fun_prop) _)).congr fun z => (b' z.1 z.2).symm),
    b1, fun s o => ⟨T.h ⟨s, pk o⟩, T.hs.forall.2 fun u => (b' s u).trans (by rw [id, ← map_mul, ← map_inv, ← map_mul]; rfl)⟩⟩, fun σ c => exists_congr fun s => and_congr
      ⟨fun h => AlgEquiv.ext fun y => T.θ.injective ((pe s y).trans (h y).symm), fun h => h ▸ pe s⟩ ⟨fun h => funext (T.hs.forall.2 fun u => (b' s u).trans (h _ _ rfl)), fun h => h ▸ b s⟩⟩
theorem markingsOfLineUnique_of_kummerCharacters : CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → G1 → MarkingsOfLineUnique := by
  intro ru ti g1 p _ Q _ _ _ _ _ _ n x mk pp k κ _ _ _ _ _ ζ ζ' a T
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k _).injective
  refine ⟨fun T' => ?_, fun β la st ep hl => ?_⟩
  · have A : ∀ {ζ ζ' : ℕ → κ} (T : MarkedPuncturedLine p x ζ a) (T' : MarkedPuncturedLine p x ζ' a) (ψ : T.Ω ≃ₐ[k] T'.Ω) (β : MulAut Q), ψ T.z = T'.z → (∀ y, ψ (T.θ y) = T'.θ y) →
        (∀ (u : Ge T.M) (v : Ge T'.M), (∀ y, v.1 (ψ y) = ψ (u.1 y)) → T'.h v = β (T.h u)) → ∀ σ c, T.IsGaloisActionOnMarkedLine σ c → T'.IsGaloisActionOnMarkedLine σ (β ∘ c ∘ β.symm) := by
      rintro _ _ T T' ψ β hz ht hb σ c ⟨s, s1, s2⟩
      obtain ⟨G, -, e⟩ := ac_gal T T' ψ hz
      obtain ⟨-, -, d, -⟩ := ac_map T' T ψ.symm (ψ.symm_apply_eq.2 hz.symm)
      refine ⟨G s, fun y => by simp [e, ← ht, s1], fun u v o => ?_⟩
      obtain ⟨u', hu⟩ := d u
      obtain ⟨v', hv⟩ := d v
      rw [hb u' u (ψ.symm.surjective.forall.2 fun y => by simp [hu]), hb v' v (ψ.symm.surjective.forall.2 fun y => by simp [hv]), s2 u' v' (AlgEquiv.ext (ψ.symm.surjective.forall.2 fun y => by
        rw [hv, o, ← map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e, ← hu]; simp))]
      simp
    obtain ⟨ψ, hz, ht⟩ := ac_iso T T'
    obtain ⟨la, hl, -⟩ := ((ru p κ).2 ζ' T'.ep).2.2.1 ζ (by simpa using (T.ep 0).1) fun m => (T.ep m).2
    obtain ⟨β, b1, b2⟩ := ac_st T T' ψ hz ru ti pp (la := la) fun m => by rw [ht, hl, map_pow]
    refine ⟨β, la, b1, hl, fun σ c => ⟨A T T' ψ β hz ht b2 σ c, fun h => ?_⟩⟩
    simpa [Function.comp_def] using A T' T ψ.symm β.symm (ψ.symm_apply_eq.2 hz.symm) (fun y => ψ.symm_apply_eq.2 (ht y).symm)
      (fun v u o => β.eq_symm_apply.2 (b2 u v (ψ.symm.surjective.forall.2 fun y => by simp [o])).symm) σ _ h
  obtain ⟨pz, -, -, g, -⟩ := g1 p Q n x mk pp
  obtain ⟨-, l, e, -, w, hw⟩ := g _ _ _ _ st st
  obtain ⟨r1, r2, -⟩ := (ru p κ).2 ζ' ep
  refine ⟨{ T with
    h := β.toMonoidHom.comp T.h, ep := ep, hc := st.1.comp T.hc, hs := β.surjective.comp T.hs, hk := T.hk ▸ Subgroup.ext fun u => by simp, can := fun i => ?_ },
    fun σ c => exists_congr fun s => and_congr_right' (forall₃_congr fun u v _ => by simp)⟩
  obtain ⟨V, s, v1, v2, v3, v4, v5⟩ := T.can i
  obtain ⟨-, c1, c2⟩ := ((ti p k _ T.M T.z _ T.gen T.tr (T.ep.map T.θ.toRingHom)).2.2 _ (isAlgebraic_algebraMap (a i))).2 V v1 v2
  obtain ⟨t, t1, t2⟩ := c1 l
  have := (pz _ _).unique (hw i) (v4 ▸ c2 Q pp _ T.hc s t l v3 t1 (fun m r e => by rw [← map_pow, ((ru p _).2 _ T.ep).1]; exact v5 m r e) t2)
  obtain ⟨g, hg⟩ := T.hs (w i)
  have u := ac_lt g.1.toRingEquiv (V := V) (V' := V.comap ((g.1⁻¹ :) : T.Ω →+* T.Ω)) (by simp)
  have z : g.1 (T.z - algebraMap k _ (a i)) = T.z - algebraMap k _ (a i) := g.1.commutes (T.z - algebraMap k _ (a i))
  refine ⟨_, g * t * g⁻¹, pl_comap_algEquiv _ v1 g.1⁻¹, z ▸ (u _).2 v2, g.1.surjective.forall.2 fun y o => by simpa using (u _).2 (t1 y (by simpa using o)), by simp [← this, hg, mul_assoc],
    fun m => g.1.surjective.forall.2 fun r o => ?_⟩
  have := t2 m r (g.1.injective (by rw [map_pow, o, z]))
  rw [← map_pow, hl, ← (r2 m la l).2, e, r1] at this
  simpa [this] using .inl ((mem_Ge_iff_fixes_algebraic _ _).1 g.2 _ ((Algebra.IsAlgebraic.isAlgebraic (ζ' m)).algHom T.θ))
end ProPGrothendieck.MarkedLine
