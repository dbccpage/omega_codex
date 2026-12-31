import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.CharacterPoint
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedCoeffCharacters
open ArtinGalois.Fam
open ArtinSoluble ArtinSoluble.Iwasawa

theorem isOpen_powRange {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {m : ℕ} (b : G ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (a : ℕ) :
    IsOpen ((powMonoidHom (p ^ a) : G →* G).range : Set G) := by
  have hp := (Fact.out : p.Prime)
  have hop : IsOpen ({g | ∀ i, ‖Multiplicative.toAdd (b g) i‖ ≤ ((p : ℝ) ^ (-(a : ℤ)))} : Set G) := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    simp only [← mem_closedBall_zero_iff]
    exact ((IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast hp.pos) _).ne').preimage
      ((continuous_apply i).comp (continuous_toAdd.comp b.continuous)))
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset (hop.mem_nhds fun i => by simp) fun g hg => ?_)
  choose z hz using fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ a).1 (hg i))
  refine MonoidHom.mem_range.2 ⟨b.symm (Multiplicative.ofAdd z), b.injective (Multiplicative.toAdd.injective (funext fun i => ?_))⟩
  rw [powMonoidHom_apply, map_pow, ContinuousMulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd, Pi.smul_apply, hz]
  simp

theorem isOpen_prodPow {G H : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] {a : ℕ} (h1 : IsOpen ((powMonoidHom a : G →* G).range : Set G))
    (h2 : IsOpen ((powMonoidHom a : H →* H).range : Set H)) :
    IsOpen ((powMonoidHom a : G × H →* G × H).range : Set (G × H)) := by
  refine Subgroup.isOpen_mono (H₁ := (powMonoidHom a : G →* G).range.prod (powMonoidHom a : H →* H).range) ?_ (h1.prod h2)
  rintro ⟨u, v⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  exact ⟨(x, y), rfl⟩

theorem iwasawa_induction_discrete {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {P : Iwasawa A G → Prop} (h : ∀ a g, P (algebraMap A _ a * Iwasawa.of A g))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : Iwasawa A G) : P x := by
  have key : ∀ y : MonoidAlgebra A G, ∃ x', P x' ∧ toGroupRing A (MonoidHom.id G) (isOpen_discrete _) x' = y := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨algebraMap A _ 0 * Iwasawa.of A 1, h _ _, by rw [map_zero, zero_mul, map_zero]⟩
    | add u v hu hv =>
      obtain ⟨a, ha, ha'⟩ := hu
      obtain ⟨a', hv, hv'⟩ := hv
      exact ⟨a + a', hadd _ _ ha hv, by rw [map_add, ha', hv']⟩
    | single g a =>
      refine ⟨algebraMap A _ a * Iwasawa.of A g, h _ _, ?_⟩
      rw [map_mul, AlgHom.commutes, toGroupRing_of]
      simp
  obtain ⟨x', hx', e⟩ := key (toGroupRing A (MonoidHom.id G) (isOpen_discrete _) x)
  rwa [← toGroupRing_bijective.1 e]

theorem val_le {A G L : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [NormedField L]
    [IsUltrametricDist L] (e : Iwasawa A G →+* L) (hA : ∀ a, ‖e (algebraMap A _ a)‖ ≤ 1) {N : ℕ} (hN : N ≠ 0)
    (hG : ∀ g : G, g ^ N = 1) (s : Iwasawa A G) : ‖e s‖ ≤ 1 := by
  induction s using iwasawa_induction_discrete with
  | h a g =>
    have h1 : ‖e (Iwasawa.of A g)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1
      (by rw [← norm_pow, ← map_pow, ← map_pow, hG, map_one, map_one, norm_one])
    rw [map_mul, norm_mul, h1, mul_one]
    exact hA a
  | hadd x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem exists_val {A G R : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [CommRing R]
    (f : A →+* R) (θ : G →* Rˣ) :
    ∃ e : Iwasawa A G →+* R, (∀ a, e (algebraMap A _ a) = f a) ∧ ∀ g, e (Iwasawa.of A g) = θ g := by
  let U : OpenSubgroup G := ⟨θ.ker, isOpen_discrete _⟩
  have hU : ∀ g ∈ U, θ g = 1 := fun g hg => hg
  refine ⟨(evalLevel f θ U hU).comp (proj U).toRingHom, fun a => ?_, fun g => ?_⟩
  · show evalLevel f θ U _ (proj U (algebraMap A _ a)) = _
    rw [proj_algebraMap]
    simp [evalLevel, MonoidAlgebra.liftNCRingHom]
  · show evalLevel f θ U _ (proj U (Iwasawa.of A g)) = _
    rw [proj_of, evalLevel_single, map_one, one_mul]

theorem exists_quot_val {A G R : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] (N : Subgroup G)
    [DiscreteTopology (G ⧸ N)] [CommRing R] (f : A →+* R) (θ : G →* Rˣ) (h : N ≤ θ.ker) :
    ∃ e : Iwasawa A (G ⧸ N) →+* R, (∀ a, e (algebraMap A _ a) = f a) ∧
      ∀ g : G, e (Iwasawa.of A (QuotientGroup.mk g : G ⧸ N)) = θ g := by
  obtain ⟨e, h1, h2⟩ := exists_val f (QuotientGroup.lift N θ h)
  exact ⟨e, h1, fun g => (h2 _).trans rfl⟩

theorem iwasawaAlgebraMap_algebraMap₃ {O O' G G' : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (a : O) :
    iwasawaAlgebraMap f φ hφ (algebraMap O _ a) = algebraMap O' _ (f a) := by
  simp [iwasawaAlgebraMap]

theorem iwasawaAlgebraMap_of₄ {O O' G G' : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (g : G) :
    iwasawaAlgebraMap f φ hφ (Iwasawa.of O g) = Iwasawa.of O' (φ g) := by
  simp [iwasawaAlgebraMap]
  rfl

theorem push_kills {O O' G G' : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (V : OpenSubgroup G') :
    ∃ U : OpenSubgroup G, ∀ x, proj U x = 0 → proj V (iwasawaAlgebraMap f φ hφ x) = 0 := by
  obtain ⟨U, hU⟩ := exists_level (⟨φ, hφ⟩ : G →ₜ* G') V
  refine ⟨U, fun x hx => ?_⟩
  show proj V (push O' ⟨φ, hφ⟩ (mapCoeff G f x)) = 0
  rw [proj_push _ U V hU, proj_mapCoeff, hx, map_zero, map_zero]

theorem kills_top {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] {x : Iwasawa O G}
    (h : proj (⟨⊥, isOpen_discrete _⟩ : OpenSubgroup G) x = 0) : x = 0 := Iwasawa.ext fun W => by
  rw [← transition_proj (show (⟨⊥, isOpen_discrete _⟩ : OpenSubgroup G) ≤ W from fun g (hg : g = 1) => hg ▸ one_mem W),
    h, map_zero, map_zero]

theorem val_lift {O O' W Δ Υ L Q : Type} [CommRing O] [CommRing O'] [CommGroup W] [TopologicalSpace W] [CommGroup Δ]
    [TopologicalSpace Δ] [CommGroup Υ] [CommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [NormedField L]
    [IsUltrametricDist L] (f : O →+* O') (φ : W × Δ →* Q) (hφ : Continuous φ) (e : Iwasawa O' Q →+* L)
    (g : MonoidAlgebra (Iwasawa O W) Υ →+* L) (κ : O → L) (ν : W → L) (η : Υ → L) (sec : Υ → Δ)
    (eA : ∀ a, e (algebraMap O' _ (f a)) = κ a) (eW : ∀ w, e (Iwasawa.of O' (φ (w, 1))) = ν w)
    (eD : ∀ d, e (Iwasawa.of O' (φ (1, sec d))) = η d)
    (gA : ∀ a, g (algebraMap (Iwasawa O W) _ (algebraMap O _ a)) = κ a)
    (gW : ∀ w, g (algebraMap (Iwasawa O W) _ (Iwasawa.of O w)) = ν w)
    (gD : ∀ d, g (MonoidAlgebra.of (Iwasawa O W) Υ d) = η d)
    (gC : ∀ ε > 0, ∃ U : OpenSubgroup W, ∀ x, proj U x = 0 → ‖g (algebraMap (Iwasawa O W) _ x)‖ ≤ ε)
    (s : MonoidAlgebra (Iwasawa O W) Υ) : e (iwasawaAlgebraMap f φ hφ (ArtinGaloisProofs.F8R_S.iwasawaSectionLift O W sec s)) = g s := by
  let F : Iwasawa O W →+* L := e.comp ((iwasawaAlgebraMap f φ hφ).comp (ArtinGaloisProofs.F8R_S.inl' O W Δ))
  let F' : Iwasawa O W →+* L := g.comp (algebraMap (Iwasawa O W) _)
  obtain ⟨U1, hU1⟩ := push_kills f φ hφ ⟨⊥, isOpen_discrete _⟩
  obtain ⟨U0, hU0⟩ := push_kills (RingHom.id O) (MonoidHom.inl W Δ) (Continuous.prodMk_left 1) U1
  have hF : ∀ y, proj U0 y = 0 → F y = 0 := fun y hy => by
    show e (iwasawaAlgebraMap f φ hφ (ArtinGaloisProofs.F8R_S.inl' O W Δ y)) = 0
    rw [kills_top (hU1 (ArtinGaloisProofs.F8R_S.inl' O W Δ y) (hU0 y hy)), map_zero]
  have hFF : ∀ x, F x = F' x := fun x => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_))
    obtain ⟨v, -, h, h'⟩ := ArtinGaloisProofs.ComplexRankBound.gen_approx (⊤ : Subring L) κ ν (fun _ => Subring.mem_top _)
      (fun _ => Subring.mem_top _) F F'
      (fun a => by
        show e (iwasawaAlgebraMap f φ hφ (ArtinGaloisProofs.F8R_S.inl' O W Δ _)) = _
        rw [ArtinGaloisProofs.F8R_S.inl'_algebraMap, iwasawaAlgebraMap_algebraMap₃, eA])
      gA
      (fun w => by
        show e (iwasawaAlgebraMap f φ hφ (ArtinGaloisProofs.F8R_S.inl' O W Δ _)) = _
        rw [ArtinGaloisProofs.F8R_S.inl'_of, iwasawaAlgebraMap_of₄, eW])
      gW ε ⟨U0, fun y hy => by rw [hF y hy, norm_zero]; exact hε.le⟩ (gC ε hε) x
    rw [show F x - F' x = (F x - v) + -(F' x - v) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single d a =>
    have hs : MonoidAlgebra.single d a = algebraMap (Iwasawa O W) (MonoidAlgebra (Iwasawa O W) Υ) a *
        MonoidAlgebra.of (Iwasawa O W) Υ d := by simp
    rw [ArtinGaloisProofs.F8R_S.iwasawaSectionLift_single, map_mul, map_mul, iwasawaAlgebraMap_of₄, eD, hs, map_mul, gD]
    exact congrArg (· * η d) (hFF a)

end ArtinGaloisProofs.UnramifiedCoeffCharacters
