import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.TowerLevels₃
variable {p : ℕ} [Fact p.Prime] {Q E G : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group G] [TopologicalSpace G]
theorem exists_openSubgroup_acting_as_conj {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] (Γ : Subgroup A) [Γ.Normal] (h : Γ →* E) (c : Continuous h) (R : OpenSubgroup E)
    (o : {s | ∃ e, ∀ u, h (MulAut.conjNormal s u) = e * h u * e⁻¹} ∈ nhds (1 : A)) :
    ∃ H : Subgroup A, IsOpen (H : Set A) ∧ ∀ s, s ∈ H ↔ ∃ e ∈ R, ∀ u, h (MulAut.conjNormal s u) = e * h u * e⁻¹ := by
  let T : Subgroup (A × E) := ⟨⟨⟨{z | ∀ u, h (MulAut.conjNormal z.1 u) = z.2 * h u * z.2⁻¹}, fun {a b} x y u => by
    rw [Prod.fst_mul, map_mul, MulAut.mul_apply, x, y, Prod.snd_mul]; group⟩, fun u => by simp⟩, fun {a} x u => by
      have := x (MulAut.conjNormal a.1⁻¹ u)
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
      rw [this, Prod.fst_inv, Prod.snd_inv]; group⟩
  have t : IsClosed (T : Set (A × E)) := by
    change IsClosed {z : A × E | ∀ u, _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_eq (c.comp (Continuous.subtype_mk (by fun_prop : Continuous fun z : A × E => z.1 * u * z.1⁻¹) _)) (by fun_prop)
  refine ⟨(T ⊓ R.toSubgroup.comap (.snd A E)).map (.fst A E), isOpen_image_inter_of_isOpen_map (f := .fst A E) continuous_fst t (Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset o fun s ⟨e, w⟩ => ⟨(s, e), w, rfl⟩))
    (R.isOpen.preimage continuous_snd), fun s => ⟨?_, fun ⟨e, m, w⟩ => ⟨(s, e), ⟨w, m⟩, rfl⟩⟩⟩
  rintro ⟨z, ⟨w, m⟩, rfl⟩
  exact ⟨z.2, m, w⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] {N : Subgroup Q} {q : N →* G}
theorem ker_eq_primeSetResidualKernel (o : IsOpen (N : Set Q)) (up : ProfiniteSurfaceGroupLocal.Up p N q) {J : Set N} (j : J ⊆ {1}) : q.ker = primeSetResidualKernel {p} J := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen o).isCompact
  refine SetLike.ext fun u => (up.2.2 u).trans (.trans ⟨fun h U ⟨a, b, c, _⟩ => h U a b ?a, fun h U a b ⟨n, e⟩ => h U ⟨a, b, fun l x y => ?b, fun z w => (j w).symm ▸ U.one_mem⟩⟩ Subgroup.mem_sInf.symm)
  case a =>
    have := U.quotient_finite_of_isOpen b
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite (c _)⟩
  exact (Nat.prime_dvd_prime_iff_eq x Fact.out).1 (x.dvd_of_dvd_pow (e ▸ y))
theorem level_inertia_subset_image_and_curve_action [T2Space Q] {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] (sp : IsSubPadic p k) {j : Q →* E} (jc : Continuous j) (ji : Function.Injective j)
    {a : E →* MulAut Q} (kj : ∀ e x, j (a e x) = e * j x * e⁻¹) (r : E → κ → κ) (S : Finset κ) (ro : ∀ σ : κ ≃ₐ[k] κ, (∀ x ∈ S, σ x = x) → ∃ e, ⇑σ = r e) {𝓘}
    (w : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ 𝓘 fun (σ : κ ≃ₐ[k] κ) c => ∃ e ∈ Set.univ, ⇑σ = r e ∧ c = a e) (up : ProfiniteSurfaceGroupLocal.Up p N q) (R : OpenSubgroup E) (kR : a.ker ≤ R) (jR : ∀ d, j d ∈ R ↔ d ∈ N) :
    ∃ (𝓙 : Set (Set G)) (k₁ : IntermediateField k κ), FiniteDimensional k k₁ ∧ ⋃₀ 𝓙 ⊆ q '' (N.subtype ⁻¹' ⋃₀ 𝓘) ∧
      SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓙 fun (σ : κ ≃ₐ[k₁] κ) c => ∃ e ∈ R, ⇑σ = r e ∧ ∀ u v : N, v.1 = a e u → c (q u) = q v := by
  classical
  obtain ⟨Ω, _, _, _, M, C, θ, h, ⟨v, c, su, ke, ab, rfl⟩, w⟩ := w
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := .of_algebraMap_eq fun x => (θ.commutes x).symm
  have := v.2.2.2.1
  have := Ge_normal₃ M
  have := compactSpace_Ge M
  have := isGalois_of_isAlgClosed_of_charZero M
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have no : IsOpen (N : Set Q) := (Set.ext jR : j ⁻¹' R = N) ▸ R.isOpen.preimage jc
  have iR : ∀ e ∈ R, ∀ e', (∀ u, e * j (h u) * e⁻¹ = e' * j (h u) * e'⁻¹) → e' ∈ R := fun e m e' z =>
    (R.toSubgroup.mul_mem_cancel_left (inv_mem m)).1 (kR (MulEquiv.ext (su.forall.2 fun u => ji (by
      rw [kj]
      calc _ = e⁻¹ * (e' * j (h u) * e'⁻¹) * e := by group
        _ = _ := by rw [← z]; simp [mul_assoc]))))
  have w' : ∀ (s : Ω ≃ₐ[M] Ω) (σ : κ ≃ₐ[k] κ) e, (∀ y, θ (σ y) = s (θ y)) → ⇑σ = r e → ∃ d, (∀ u v : ProPGrothendieck.Ge M, v.1 = s * u.1 * s⁻¹ → h v = d * a e (h u) * d⁻¹) ∧
      ∀ u, j (h (MulAut.conjNormal s u)) = j d * e * j (h u) * (j d * e)⁻¹ := fun s σ e x y =>
    let ⟨d, z⟩ := w s σ _ x ⟨e, trivial, y, rfl⟩; ⟨d, z, fun u => by rw [z u _ rfl, map_mul, map_mul, map_inv, kj]; group⟩
  obtain ⟨H, o, m⟩ := exists_openSubgroup_acting_as_conj (ProPGrothendieck.Ge M) (j.comp h) (jc.comp c) R ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image θ, fun s z => by
    have y : ∀ y, θ ((s.restrictScalars k).restrictNormal κ y) = s (θ y) := AlgEquiv.restrictNormal_commutes (s.restrictScalars k) κ
    obtain ⟨e, x⟩ := ro _ fun x b => θ.injective ((y x).trans (z _ (Finset.mem_image_of_mem _ b)))
    obtain ⟨d, -, z⟩ := w' s _ e y x
    exact ⟨_, z⟩⟩)
  obtain ⟨k₁, fd, M₁, i, e, v₁, f⟩ := exists_curve_fixed_by_open_subgroup (κ := κ) v H o
  have := v₁.2.2.2.1
  have := compactSpace_Ge M₁
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := C) (M := M₁) (fun x => ⟨(·.restrictScalars k), (·.tower_top k₁)⟩) i e
  have fin : {W : ValuationSubring M₁ | W.comap i ∈ C}.Finite := by
    have l : M ≤ M₁.restrictScalars k := fun x b => (show (i ⟨x, b⟩).1 = x from e _) ▸ (i ⟨x, b⟩).2
    have : Algebra.EssFiniteType k₁ M₁ := essFiniteType_iff.2 v₁.1
    have z : Algebra.EssFiniteType k M₁ := .comp k k₁ M₁
    obtain rfl : i = (inclusion l : M →+* M₁.restrictScalars k) := RingHom.ext fun x => Subtype.ext (e x)
    exact klF l (essFiniteType_iff.1 z) v.2.2.2.2
  generalize {W : ValuationSubring M₁ | W.comap i ∈ C} = D at r3 fin
  have g : ∀ s : ProPGrothendieck.Ge M, s ∈ ρ.range ↔ h s ∈ N := fun s => by
    have cn : ∀ u, j.comp h (MulAut.conjNormal s.1 u) = j (h s) * j (h u) * (j (h s))⁻¹ := fun u => by rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]; rfl
    refine ⟨?_, fun a => r4 s ((f _).1 ((m _).2 ⟨_, (jR _).2 a, cn⟩))⟩
    rintro ⟨t, rfl⟩
    obtain ⟨q, a, b⟩ := (m _).1 ((f (ρ t).1).2 fun x u => (r0 t x).trans (t.1.commutes ⟨x, u⟩))
    exact (jR _).1 (iR q a _ fun u => (b u).symm.trans (cn u))
  let φ : ProPGrothendieck.Ge M₁ →* N := (h.comp ρ).codRestrict _ fun t => (g _).1 ⟨t, rfl⟩
  have c1 : Continuous φ := (c.comp r1).subtype_mk _
  have s1 : Function.Surjective φ := fun ⟨x, a⟩ => by
    obtain ⟨s, rfl⟩ := su x
    obtain ⟨t, rfl⟩ := (g s).2 a
    exact ⟨t, rfl⟩
  have op : IsOpen (ρ.range : Set (ProPGrothendieck.Ge M)) := (Set.ext g : _ = h ⁻¹' N) ▸ no.preimage c
  rw [klE] at ke ab
  refine ⟨_, k₁, fd, ?_, Ω, _, _, ‹_›, M₁, D, IsScalarTower.toAlgHom k₁ κ Ω, q.comp φ, ⟨⟨v₁.1, v₁.2.1, v₁.2.2.1, v₁.2.2.2.1, fin⟩, up.1.comp c1, up.2.1.comp s1, ?_, ?_, rfl⟩, ?_⟩
  · rintro _ ⟨_, ⟨V, b, rfl⟩, t, d, rfl⟩
    exact ⟨φ t, ⟨_, ⟨V, ⟨b.1, fun x y => b.2 x (y.tower_top k₁)⟩, rfl⟩, ρ t, fun x y => (r0 t x).symm ▸ d x y, rfl⟩, rfl⟩
  · rw [klE, ← MonoidHom.comap_ker]
    refine le_antisymm (fun t z => mem_primeSetResidualKernel_of_map_mem φ c1 s1 (fun t a => ?_) (Set.empty_subset _) ((ker_eq_primeSetResidualKernel no up (Set.empty_subset _)).le z)) fun t z => (ker_eq_primeSetResidualKernel no up le_rfl).ge (klA φ c1 (fun t a => ?_) z)
    · exact klB ρ r1 r2 op (fun s b => (g s).2 ((show h s = 1 from ke.ge b) ▸ one_mem _)) (fun _ u g => klS g.1 rfl u) r3.le (Set.subset_univ _) (ke.le (congrArg Subtype.val a :))
    · exact Subtype.ext (ke.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 (r3.ge a)))
  · obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, u⟩ := klG v.1 v.2.1 v.2.2.2.2 sp ab op
    exact ⟨x, y, fun m => u (by simpa only [map_mul, map_inv] using klA ρ r1 r3.ge ((klE M₁ D _).le m))⟩
  rintro s σ c' a₀ ⟨e₀, m₀, b, d⟩
  let s₀ : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := s.toRingEquiv) fun x => show s x.1 = x.1 from e x ▸ s.commutes (i x)
  obtain ⟨z, hq, hz⟩ := w' s₀ (σ.restrictScalars k) e₀ a₀ b
  obtain ⟨o₁, m₁, e₁⟩ := (m s₀).1 ((f s₀).2 fun x u => s.commutes ⟨x, u⟩)
  have mq : z ∈ N := (jR _).1 ((R.toSubgroup.mul_mem_cancel_right m₀).1 (iR _ m₁ _ fun u => (e₁ u).symm.trans (hz u)))
  refine ⟨q ⟨z, mq⟩, fun u t y => ?_⟩
  have x := hq (ρ u) (ρ t) (AlgEquiv.ext fun x => by rw [r0, y, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, r0]; rfl)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, d (φ u) (⟨z, mq⟩⁻¹ * φ t * ⟨z, mq⟩) (show z⁻¹ * h (ρ t) * z = a e₀ (h (ρ u)) by rw [x]; group), map_mul, map_mul, map_inv]
  group
end ProPGrothendieck.MarkedSurfaceGroups
