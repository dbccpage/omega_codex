import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.MonomialMatrix
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InducedMonomialMatrix
open scoped Classical

variable {G : Type} [Group G]

theorem diag_span {k : Type} [Field k] {N : ℕ} {D : Subgroup G} (f : Fin N → (D →* k))
    (hinj : Function.Injective f) :
    Submodule.span k (Set.range fun h : D => fun y => f y h) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  have hli := (linearIndependent_monoidHom D k).comp f hinj
  have hz : ∀ h : D, φ (fun y => f y h) = 0 := by
    intro h
    have hv : (fun y => f y h) ∈ Submodule.span k (Set.range fun h : D => fun y => f y h) :=
      Submodule.subset_span ⟨h, rfl⟩
    have h2 := Submodule.mem_map_of_mem (f := φ) hv
    rw [hmap] at h2
    exact (Submodule.mem_bot k).mp h2
  have hc := Fintype.linearIndependent_iff.mp hli (fun y => φ fun j => if y = j then 1 else 0) (by
    funext h
    have e := LinearMap.pi_apply_eq_sum_univ φ (fun y => f y h)
    rw [hz h] at e
    simp only [smul_eq_mul] at e
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun y _ => mul_comm _ _).trans e.symm)
  apply hφ
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.pi_apply_eq_sum_univ φ v]
  simp [hc]

theorem burnside_field {k : Type} [Field k] {N : ℕ} {Hk Hm H D : Subgroup G} {s : Fin N → G} {χ : G → k}
    (S : Setup Hk Hm H D s χ) :
    ∃ g : Fin (N * N) → G, (∀ i, g i ∈ H) ∧ LinearIndependent k fun i => mono Hm s χ (g i) := by
  set T : Set (Matrix (Fin N) (Fin N) k) := mono Hm s χ '' (H : Set G) with hT
  set A := Submodule.span k T with hA
  have hmulA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A := by
    intro a ha b hb
    have h1 : a * b ∈ A * A := Submodule.mul_mem_mul ha hb
    rw [hA, Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩
    exact ⟨g₁ * g₂, mul_mem hg₁ hg₂,
      mono_mul S.sk S.sectionInjective S.exists_coset_representative S.mul (S.HH hg₂)⟩
  have hχ1 : χ 1 = 1 := chi_one S.mul S.ne
  let f : Fin N → (D →* k) := fun y =>
    { toFun := fun h => χ ((s y)⁻¹ * (h : G) * s y)
      map_one' := by simp [hχ1]
      map_mul' := by
        intro a b
        have e : (s y)⁻¹ * ((a : G) * b) * s y = ((s y)⁻¹ * a * s y) * ((s y)⁻¹ * b * s y) := by group
        simp only [Subgroup.coe_mul]
        rw [e, S.mul _ (S.Dc _ a.2 y) _ (S.Dc _ b.2 y)] }
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨h, hD, hh⟩ := S.dist x y hne
    exact hh (DFunLike.congr_fun hxy ⟨h, hD⟩)
  have hdiag : ∀ y, Matrix.single y y (1 : k) ∈ A := by
    intro y
    have hs := diag_span f hinj
    have hmem : (Pi.single y (1 : k) : Fin N → k) ∈ Submodule.span k (Set.range fun h : D => fun y => f y h) := by
      rw [hs]; trivial
    have h2 := Submodule.mem_map_of_mem (f := Matrix.diagonalLinearMap (Fin N) k k) hmem
    rw [Submodule.map_span] at h2
    rw [← Matrix.diagonal_single]
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨h, S.SmallSubgroupLe h.2, ?_⟩
    rw [mono_diag S.sectionInjective (S.Dc _ h.2)]
    rfl
  have hall : ∀ x y, Matrix.single x y (1 : k) ∈ A := by
    intro x y
    obtain ⟨g, hg, hm⟩ := S.tr x y
    have hgA : mono Hm s χ g ∈ A := Submodule.subset_span ⟨g, hg, rfl⟩
    have h3 := hmulA _ (hmulA _ (hdiag x) _ hgA) _ (hdiag y)
    rw [Matrix.single_mul_mul_single, one_mul, mul_one] at h3
    have hne : mono Hm s χ g x y ≠ 0 := by
      simp only [mono, Matrix.of_apply, if_pos hm]; exact S.ne _ hm
    have h4 := A.smul_mem (mono Hm s χ g x y)⁻¹ h3
    rwa [Matrix.smul_single, smul_eq_mul, inv_mul_cancel₀ hne] at h4
  have htop : A = ⊤ := by
    refine eq_top_iff.mpr fun M _ => ?_
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have := A.smul_mem (M i j) (hall i j)
    rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent k T
  have hbspan : Submodule.span k b = ⊤ := by rw [hspan, ← hA, htop]
  have hfin : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  let bas := Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan])
  have hcard : Fintype.card b = N * N := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_matrix, Module.finrank_self]
    simp
  let e : Fin (N * N) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hch : ∀ i, ∃ g ∈ H, mono Hm s χ g = (e i : Matrix (Fin N) (Fin N) k) := fun i => hbT (e i).2
  choose g hgH hge using hch
  refine ⟨g, hgH, ?_⟩
  have : (fun i => mono Hm s χ (g i)) = (Subtype.val : b → _) ∘ e := funext fun i => hge i
  rw [this]
  exact hli.comp e e.injective

theorem burnside_domain {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {Hk Hm H D : Subgroup G} {s : Fin N → G}
    {χ : G → R} (S : Setup Hk Hm H D s χ) :
    ∃ g : Fin (N * N) → G, (∀ i, g i ∈ H) ∧ LinearIndependent R fun i => mono Hm s χ (g i) := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  have S' : Setup Hk Hm H D s (fun g => algebraMap R (FractionRing R) (χ g)) :=
    { sk := S.sk, sectionInjective := S.sectionInjective, exists_coset_representative := S.exists_coset_representative,
      mul := fun a ha b hb => by simp only [S.mul a ha b hb, map_mul]
      ne := fun a ha => by
        intro h0
        exact S.ne a ha (hinj (h0.trans (map_zero _).symm))
      HH := S.HH, SmallSubgroupLe := S.SmallSubgroupLe, Dc := S.Dc,
      dist := fun x y hxy => by
        obtain ⟨h, hD, hh⟩ := S.dist x y hxy
        exact ⟨h, hD, fun e => hh (hinj e)⟩
      tr := S.tr }
  obtain ⟨g, hg, hli⟩ := burnside_field S'
  refine ⟨g, hg, ?_⟩
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have hmap : ∀ g0, mono Hm s (fun g => algebraMap R (FractionRing R) (χ g)) g0 =
      (mono Hm s χ g0).map (algebraMap R (FractionRing R)) := by
    intro g0; ext x y; simp only [mono, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
  have h1 := hli (fun i => algebraMap R (FractionRing R) (c i)) (by
    simp only [hmap]
    ext x y
    have e := congrArg (fun M : Matrix (Fin N) (Fin N) R => algebraMap R (FractionRing R) (M x y)) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, Matrix.zero_apply,
      map_zero] at e
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.zero_apply]
    exact e)
  exact hinj (by simpa using h1 i)

end ArtinGaloisProofs.InducedMonomialMatrix
