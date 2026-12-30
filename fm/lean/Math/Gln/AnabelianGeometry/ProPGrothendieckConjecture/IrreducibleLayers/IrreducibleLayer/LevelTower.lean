import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FiniteIndexMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.LevelTower

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_Hm_not_isOfFinOrder (jf : FiniteGeometricInfiniteFrobenius) {K Ω E : Type} [Field K] [CharZero K] [IsAlgClosed K] {T : Set K} (hc : Cardinal.mk K ≤ Cardinal.continuum) (hT : IsTranscendenceBasis ℚ ((↑) : T → K)) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : TowerLevels₃.IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n})
    (gl : G1 p (cs κ.range)) {C : MulAut Y.Q → Prop} {S : Finset Ω} (ar : ∀ s : Ω ≃+* Ω, (∀ z ∈ S, s z = z) → (∀ z ∈ T, s (algebraMap K Ω z) = algebraMap K Ω z) → ∃ c, C c ∧ ConjugatesActionBy j π s c) :
    ∃ c, C c ∧ ∀ u, MapActsOnSecondHomologyBy p Y.a Y.b c u → ¬ IsOfFinOrder u := by
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨B, AB, hs, ic⟩ := exists_integral_element_cutting_open_subgroup A _ πo
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  let π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have up : ∀ s : Ω ≃ₐ[adjoin K (B : Set Ω)] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra ic
  have H := jf p K T Y.odd hc hT Ω Y.Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm) Y.g Y.a Y.b Y.sf Y.pro
  obtain ⟨s, a, b, c⟩ := (H ⟨S, fun s a b => (ar s a b).imp fun _ => And.right⟩ (irreducible_layer_mono (by rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, hκ e⟩) gl)).2 S
  exact (ar s a b).imp fun d h => ⟨h.1, fun u => c d u h.2⟩
theorem isOpen_normalizer_map_of_ker_le {E H : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {δ : E →* H} (c : Continuous δ) [n : δ.range.Normal]
    (R : OpenSubgroup E) (k : δ.ker ≤ R) : IsOpen (Subgroup.normalizer (R.toSubgroup.map δ : Set H) : Set H) := by
  have : ∀ᶠ h in 𝓝 (1 : H), ∀ x ∈ R.toSubgroup.map δ, h * x * h⁻¹ ∈ R.toSubgroup.map δ := (R.isClosed.isCompact.eventually_forall_of_forall_eventually (x₀ := (1 : H)) (P := fun h e => h * δ e * h⁻¹ ∈ (δ '' (R : Set E)ᶜ)ᶜ) fun e m =>
    (Continuous.tendsto' (f := fun z : H × E => z.1 * δ z.2 * z.1⁻¹) (by fun_prop) _ (δ e) (by simp)).eventually_mem ((R.isOpen.isClosed_compl.isCompact.image c).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, a, b⟩ => a (by simpa using R.mul_mem (k (show x * e⁻¹ ∈ δ.ker by simp [b])) m))).mono fun h a => by
    rintro _ ⟨e, m, rfl⟩
    obtain ⟨x, b⟩ := n.conj_mem _ ⟨e, rfl⟩ h
    exact ⟨x, not_not.1 fun o => a e m ⟨x, o, b⟩, b⟩
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ((this.and ((continuous_inv.tendsto' 1 1 inv_one).eventually this)).mono fun h a x => ⟨a.1 x, fun m => ?_⟩)
  simpa [mul_assoc] using a.2 _ m
variable (Y : ClosedProPSurfaceGroup p) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (α : H →* MulAut Y.Q) (cα : Continuous fun z : H × Y.Q => α z.1 z.2) [CompactSpace H] (D : Subgroup H)
include cα
theorem exists_branchedGaloisCover_of_level (bp : SingleIrreducibleLayerTheorem) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (pt : IsFiniteOverPurelyTranscendental₂ K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (ι : Nonempty (Ω →+* Qb p)) (ρ : H →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (cρ : Continuous ρ) (hD : ∀ d ∈ D, ρ d ∈ Ge _) (gl : G1 p (cs (D.map α))) (R : OpenSubgroup H) (o1 : IsOpen (R.toSubgroup.map ρ : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)))
    (r1 : ∀ y, ∃ d ∈ D, d ∈ R ∧ ρ d = 1 ∧ α d = MulAut.conj y) (r2 : ∀ h ∈ R, ρ h = 1 → α h ∈ MulAut.conj.range)
    (r3 : ∀ (s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) (n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)), n.IsMaximal → (∀ y z, z.1 = s y.1 → z - y ∈ n) → ∃ h ∈ R, ρ h = s ∧ α h = 1) :
    ∃ T : BranchedGaloisCover Ω Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup H, ∀ h ∈ U, ∃ τ, T.LiesOverWithActionFixing (ρ h) τ (α h) B := by
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨G, _, _, _, _, _, L, ki, kc, -, into⟩ := exists_compact_continuous_aut_group (endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf)
  obtain ⟨k, ck, hk⟩ := into H α cα
  obtain ⟨J, cJ, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  let N := R.toSubgroup
  have oN : IsOpen (N : Set H) := R.isOpen
  let M := N.map (k.prod ρ)
  have : CompactSpace M := isCompact_iff_compactSpace.1 ((N.isClosed_of_isOpen oN).isCompact.image (ck.prodMk cρ))
  let m : N →* M := ((k.prod ρ).comp N.subtype).codRestrict M fun n => ⟨n, n.2, rfl⟩
  have cm : Continuous m := ((ck.prodMk cρ).comp continuous_subtype_val).subtype_mk _
  have ms : Function.Surjective m := fun ⟨_, n, a, rfl⟩ => ⟨⟨n, a⟩, rfl⟩
  let j : Y.Q →* M := (J.prod 1).codRestrict M fun y => let ⟨d, _, a, b, c⟩ := r1 y; ⟨d, a, Prod.ext (ki ((hk d).trans (c.trans (hJ y).symm))) b⟩
  let π : M →* _ := (MonoidHom.snd _ _).comp M.subtype
  let κ : M →* _ := L.comp ((MonoidHom.fst _ _).comp M.subtype)
  have km : ∀ n, κ (m n) = α n := fun n => hk n
  have kj : ∀ y, κ (j y) = MulAut.conj y := hJ
  have ij : Function.Injective j := (injective_iff_map_eq_one _).2 fun y e => eq_one_of_centralizes_openSubgroup Y ⊤ y fun v _ => mul_inv_eq_iff_eq_mul.1 (by
    rw [← MulAut.conj_apply, ← kj, e, map_one]; rfl)
  have hκ : ∀ e y, j (κ e y) = e * j y * e⁻¹ := fun e y => Subtype.ext (Prod.ext (ki (MulEquiv.ext fun x => by
    show κ (j _) x = κ (e * j y * e⁻¹) x
    simp [kj])) (show 1 = π (e * j y * e⁻¹) by rw [map_mul, map_mul, show π (j y) = 1 from rfl]; simp))
  obtain ⟨T, t1, t2⟩ := exists_branchedGaloisCover_over_openSubgroup bp pt A ι Y (j := j) (π := π) (κ := κ) ⟨(cJ.prodMk continuous_const).subtype_mk _, ij, continuous_snd.comp continuous_subtype_val,
    Subgroup.isOpen_mono (by rintro _ ⟨n, a, rfl⟩; exact ⟨m ⟨n, a⟩, rfl⟩) o1, le_antisymm (ms.forall.2 fun n a => (r2 n n.2 a).imp fun y b =>
      Subtype.ext (Prod.ext (ki ((hJ y).trans (b.trans (hk n).symm))) a.symm)) (by rintro _ ⟨y, rfl⟩; rfl), hκ⟩ (by
      rintro s ⟨n, a, b⟩ -
      obtain ⟨h, u, v, w⟩ := r3 s n a b
      exact ⟨m ⟨h, u⟩, v, (km _).trans w⟩) (irreducible_layer_mono (G := cs ((N ⊓ D).map α)) (by rintro _ ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨_, ⟨m ⟨e, a.1⟩, hD e a.2, km _⟩, rfl⟩) (irreducible_layer_of_relIndex_ne_zero Y (by rintro _ ⟨d, -, rfl⟩; exact cα.comp (Continuous.prodMk_right d))
      (Subgroup.map_mono inf_le_right) (by rintro _ ⟨y, rfl⟩; exact (r1 y).imp fun d r => ⟨⟨r.2.1, r.1⟩, r.2.2.2⟩) (fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have z' := Subgroup.relIndex_eq_zero_of_le_left (H := N ⊓ D) (fun e a => by exact ⟨e, a, rfl⟩) z
      rw [Subgroup.inf_relIndex_right] at z'
      have := N.quotient_finite_of_isOpen oN
      exact N.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z')) gl))
  refine ⟨T, t1, fun B => ?_⟩
  obtain ⟨U, hU⟩ := t2 B
  refine ⟨⟨(U.toSubgroup.comap m).map N.subtype, oN.isOpenMap_subtype_val _ (U.isOpen.preimage cm)⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, a⟩ := hU _ he
  rw [km] at a
  exact ⟨τ, a⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
