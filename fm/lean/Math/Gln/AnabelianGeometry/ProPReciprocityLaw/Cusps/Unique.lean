import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Gluing
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Rigid
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable [RiemannExistence] {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

open MochizukiProPIsomorphism in
theorem exists_algEquiv_of_lifts {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    {P : ProfiniteGrp.{0}} (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (Z Z' : UniversalCover p k P)
    (h : ∀ (s : Finset Z.E) (s' : Finset Z'.E), ∀ᶠ σ in globalGalois k, ∃ α : P ≃ₜ* P, Lifts σ α s ∧ Lifts σ α s') :
    ∃ ε : Z.E ≃ₐ[k] Z'.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y := by
  have := MochizukiProPIsomorphism.nonempty_openNormalSubgroup P
  have : IsAlgClosure ℚ k := ⟨‹_›, ‹_›⟩
  obtain ⟨_, _, pencil⟩ := Z.exists_isCanonicalPencil hg hP
  obtain ⟨_, _, pencil'⟩ := Z'.exists_isCanonicalPencil hg hP
  obtain ⟨N, hN, iso⟩ := ((Z.eventually_adjoin_polar hg hP pencil).and (Z.eventually_isomorphic Z' hg hP)).exists
  obtain ⟨ι, field⟩ : ∃ ι : k →+* ℂ_[p], IsTateField p ι :=
    ⟨_, isTateField_padicComplex (p := p) (IsAlgClosed.lift (R := ℚ)).toRingHom⟩
  let : NormedField k := .induced _ _ ι ι.injective
  let : NormedAlgebra k ℂ_[p] := { ι.toAlgebra with norm_smul_le := fun c x => norm_mul_le (ι c) x }
  exact ((Z.toCover hP.1 pencil).exists_algHom (P := P) (C := ℂ_[p]) (Z'.toCover hP.1 pencil')
    (fun s s' => eventually_globalGalois.1 (h s s')) field hN).elim iso

namespace PuncturedCover
variable (Y Y' : PuncturedCover p X (AlgebraicClosure K))

def HasAction : Prop :=
  ∀ S : Finset Y.E, ∀ᶠ e in 𝓝 1, ∃ ε, Y.IsSymmetry (X.proj e).toRingEquiv e ε ∧ ∀ y ∈ S, ε y = y

def invariants : Set Y.E := {y | ∀ e ε, Y.IsSymmetry (X.proj e).toRingEquiv e ε → ε y = y}

variable {Y Y'}

theorem HasAction.exists_algEquiv (hX : IsProHyperbolic p X) (h : Y.HasAction) (h' : Y'.HasAction) :
    ∃ ε : Y.E ≃ₐ[AlgebraicClosure K] Y'.E, ∀ (γ : X.Δ) y, ε (γ • y) = γ • ε y := by
  classical
  suffices H : ∀ᶠ N in atBot, ∃ f : Y.E → Y'.E, IsIsoOn N 1 1 f by
    obtain ⟨ε, const, deck⟩ := exists_ringEquiv_of_eventually hX H
    exact ⟨.ofRingEquiv (f := ε) const, fun γ y => (deck γ y).trans (by rw [map_one]; rfl)⟩
  filter_upwards [Y.eventually_exists_filling hX] with N ⟨A, g, hg, hP⟩
  obtain ⟨Z, φ, hφ⟩ := A.exists_cover Y
  obtain ⟨Z', φ', hφ'⟩ := A.exists_cover Y'
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨ε, hε⟩ := exists_algEquiv_of_lifts hg hP Z Z' fun S S' => by
    filter_upwards [eventually_exists_lift X (.id _) ((h (S.image φ)).and (h' (S'.image φ')))]
      with σ ⟨e, ⟨⟨η, hη, fixed⟩, η', hη', fixed'⟩, above⟩
    obtain rfl : (X.proj e).toRingEquiv = σ := RingEquiv.ext above
    obtain ⟨ε, hε, const, deck⟩ := (hη.isIsoOn hX N).exists_ringEquiv hφ hφ
    obtain ⟨ε', hε', const', deck'⟩ := (hη'.isIsoOn hX N).exists_ringEquiv hφ' hφ'
    exact ⟨continuousAut _ (A.continuous_conj e),
      ⟨ε, const, deck, fun z hz => φ.injective ((hε z).trans (fixed _ (S.mem_image_of_mem φ hz)))⟩,
      ε', const', deck', fun z hz => φ'.injective ((hε' z).trans (fixed' _ (S'.mem_image_of_mem φ' hz)))⟩
  exact exists_isIsoOn hφ hφ' ε.toRingEquiv ε.commutes (by simpa using hε)

omit [RiemannExistence] [Fact p.Prime] [NumberField K] in
theorem mem_invariants_of_apply {ε : Y.E ≃ₐ[AlgebraicClosure K] Y'.E} (hε : ∀ (γ : X.Δ) y, ε (γ • y) = γ • ε y) {y : Y.E}
    (hy : ε y ∈ Y'.invariants) : y ∈ Y.invariants := fun e η hη => by
  simpa using hy e (ε.symm.toRingEquiv.trans (η.trans ε.toRingEquiv))
    ⟨fun c => by simp [hη.1], fun γ => ε.surjective.forall.2 fun y => by simp [← hε, hη.2]⟩

end PuncturedCover

theorem PuncturedModel.exists_embedding (M : PuncturedModel p X K) (hX : IsProHyperbolic p X) :
    ∃ (Y : PuncturedCover p X (AlgebraicClosure K)) (i : M.C.F →+* Y.E), Y.HasAction ∧ Set.range i = Y.invariants ∧
      (∀ c, i (algebraMap K _ c) = algebraMap (AlgebraicClosure K) _ (algebraMap K _ c)) ∧
      ∀ w : Place (AlgebraicClosure K) Y.E, w.ring.comap i ∈ M.C.cusps ↔ stabilizer X.Δ w.ring ≠ ⊥ := by
  obtain ⟨Y, _, h, hj⟩ := M.exists_cover hX ⟨M.θ, M.θ_algebraMap⟩
  have inj := (algebraMap Y.E M.C.Ω).injective
  obtain ⟨i, hi⟩ := Models.exists_comp_eq (F := Y.E) (algebraMap M.C.F M.C.Ω) fun a => h.mem_range _ fun s _ _ => s.commutes a
  choose ρ symmetry hρ using fun s =>
    h.exists_isSymmetry hj (s := s) (σ := (X.proj (M.f s)).toRingEquiv) fun c => (M.proj_apply s c).symm
  refine ⟨Y, i, fun S => ?_, Set.Subset.antisymm ?_ fun y hy => ?_, fun c => inj ?_, fun w => ?_⟩
  · rw [← map_one M.f]
    refine (M.f.isOpenMap_of_sigmaCompact M.surjective M.continuous).nhds_le 1 <| eventually_map.2 ?_
    filter_upwards [S.eventually_all.2 fun y _ =>
      (stabilizer_isOpen_of_isIntegral (K := M.C.F) (algebraMap Y.E M.C.Ω y)).eventually_mem (one_mem _)] with s hs
    exact ⟨ρ s, symmetry s, fun y hy => inj ((hρ s y).trans (hs y hy))⟩
  · rintro _ ⟨a, rfl⟩ e ε hε
    obtain ⟨s, rfl⟩ := M.surjective e
    obtain rfl : ε = ρ s := inv_mul_eq_one.1 (Y.eq_one_of_isSymmetry hX (by simpa using hε.inv.mul (symmetry s)))
    exact inj (by rw [hρ, hi, s.commutes])
  · exact ((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M.C.F) (algebraMap Y.E M.C.Ω y)).2 fun s => by
      rw [← hρ, hy _ _ (symmetry s)]).imp fun a ha => inj ((hi a).trans ha)
  · rw [hi, hj, AlgHom.commutes]
    rfl
  · obtain ⟨V, hV, rfl⟩ := h.exists_place_eq hj w
    refine Iff.trans ?_ (h.mem_cusps_iff hX.bot_notMem hV)
    rw [← (RingHom.ext hi : (algebraMap Y.E M.C.Ω).comp i = _)]
    rfl

theorem PuncturedModel.exists_matchesCusps (M M' : PuncturedModel p X K) (hX : IsProHyperbolic p X) :
    ∃ e : M.C.F ≃ₐ[K] M'.C.F, AnabelianReciprocityLaw.Complements.MatchesCusps e := by
  obtain ⟨Y, i, action, range, const, cusps⟩ := M.exists_embedding hX
  obtain ⟨Y', i', action', range', const', cusps'⟩ := M'.exists_embedding hX
  obtain ⟨ε, hε⟩ := action.exists_algEquiv hX action'
  have hε' (γ : X.Δ) (y) : ε.symm (γ • y) = γ • ε.symm y := ε.injective (by simp [hε])
  obtain ⟨e, he⟩ : ∃ e : M.C.F →+* M'.C.F, ∀ a, i' (e a) = ε (i a) :=
    let _ := i'.toAlgebra
    Models.exists_comp_eq (ε.toRingHom.comp i) fun a =>
      range'.ge (PuncturedCover.mem_invariants_of_apply hε' (by simpa using range.le ⟨a, rfl⟩))
  have onto : Function.Surjective e := fun b =>
    (range.ge (PuncturedCover.mem_invariants_of_apply hε (y := ε.symm (i' b)) (by simpa using range'.le ⟨b, rfl⟩))).imp
      fun a ha => i'.injective (by rw [he, ha, ε.apply_symm_apply])
  refine ⟨.ofBijective ⟨e, fun c => i'.injective ((he _).trans (by rw [const, const', ε.commutes]))⟩ ⟨e.injective, onto⟩,
    fun v top hK => ?_⟩
  obtain ⟨W, rfl⟩ := AnabelianReciprocityLaw.Layers.Places.exists_comap_eq i' v
  have mem (c) : c ∈ W.comap (algebraMap (AlgebraicClosure K) Y'.E) :=
    AnabelianReciprocityLaw.Layers.Places.mem_of_isAlgebraic (V := W.comap (algebraMap (AlgebraicClosure K) Y'.E))
      (fun c : K => by simpa [const'] using hK c) (Algebra.IsAlgebraic.isAlgebraic c)
  let w' : Place (AlgebraicClosure K) Y'.E := ⟨W, fun h => top (top_unique fun _ _ => h.ge trivial), mem⟩
  obtain ⟨w, hw⟩ := w'.exists_over ε.symm.toAlgHom
  replace hw (y) : y ∈ w.ring ↔ ε y ∈ W := by simpa using hw (ε y)
  have below : (W.comap i').comap e = w.ring.comap i := SetLike.ext fun a => by simp [hw, he]
  have same : stabilizer X.Δ w.ring = stabilizer X.Δ W := Subgroup.ext fun γ => by
    simp only [mem_stabilizer_iff, smul_valuationSubring_eq_iff, ε.surjective.forall, hw, hε]
  exact ((below ▸ cusps w).trans (same ▸ cusps' w').symm : (W.comap i').comap e ∈ _ ↔ _)

theorem puncturedCurveIsUnique_of_riemann : PuncturedCurveIsUnique := by
  intro p K _ _ X C C' hp hX h h'
  have := Fact.mk hp
  obtain ⟨M, ⟨G⟩⟩ := exists_puncturedModel h
  obtain ⟨M', ⟨G'⟩⟩ := exists_puncturedModel h'
  obtain ⟨_, _, _, _, -⟩ := h
  obtain ⟨_, _, _, _, -⟩ := h'
  obtain ⟨e, he⟩ := M.exists_matchesCusps M' hX
  exact (AnabelianReciprocityLaw.Complements.curvesOver K).iso ⟨C⟩ ⟨C'⟩ _ _ e G G' he

end MainClauses.AnabelianReciprocity.ProP.Cusps
