import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.TowerLevels₃ Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem co_cm {p : ℕ} {Q E G : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group G] [TopologicalSpace G]
    {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] {j : Q →* E} (jc : Continuous j) (ji : Function.Injective j)
    {a : E →* MulAut Q} (kj : ∀ e x, j (a e x) = e * j x * e⁻¹) (r : E → κ → κ) (S : Finset κ) (ro : ∀ σ : κ ≃ₐ[k] κ, (∀ x ∈ S, σ x = x) → ∃ e, ⇑σ = r e) {𝓘}
    (w : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : κ ≃ₐ[k] κ) c => ∃ e ∈ Set.univ, ⇑σ = r e ∧ c = a e) {F : G →* Q} (fo : IsOpenEmbedding F) (na : ∃ x y : G, x * y ≠ y * x) (R : OpenSubgroup E) (kR : a.ker ≤ R) (jR : ∀ d, j d ∈ R ↔ d ∈ F.range) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} ((F ⁻¹' ·) '' 𝓘) fun (σ : κ ≃ₐ[k₁] κ) c => ∃ e ∈ R, ⇑σ = r e ∧ ∀ u, F (c u) = a e (F u) := by
  classical
  obtain ⟨Ω, _, _, _, M, C, θ, h, ⟨v, c, su, ke, -, rfl⟩, w⟩ := w
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := .of_algebraMap_eq fun x => (θ.commutes x).symm
  have := v.2.2.2.1
  have := Ge_normal₃ M
  have := compactSpace_Ge M
  have := isGalois_of_isAlgClosed_of_charZero M
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have iR : ∀ e ∈ R, ∀ e', (∀ u, e * j (h u) * e⁻¹ = e' * j (h u) * e'⁻¹) → e' ∈ R := fun e m e' z =>
    (R.toSubgroup.mul_mem_cancel_left (inv_mem m)).1 (kR (MulEquiv.ext (su.forall.2 fun u => ji (by
      rw [kj]
      calc _ = e⁻¹ * (e' * j (h u) * e'⁻¹) * e := by group
        _ = _ := by rw [← z]; simp [mul_assoc]))))
  have w' : ∀ (s : Ω ≃ₐ[M] Ω) (σ : κ ≃ₐ[k] κ) e, (∀ y, θ (σ y) = s (θ y)) → ⇑σ = r e → ∃ d, (∀ u v : ProPGrothendieck.Ge M, v.1 = s * u.1 * s⁻¹ → h v = d * a e (h u) * d⁻¹) ∧
      ∀ u, j (h (MulAut.conjNormal s u)) = j d * e * j (h u) * (j d * e)⁻¹ := fun s σ e x y =>
    let ⟨d, z⟩ := w s σ _ x ⟨e, trivial, y, rfl⟩; ⟨d, z, fun u => by rw [z u _ rfl, map_mul, map_mul, map_inv, kj]; group⟩
  obtain ⟨H, o, m⟩ := MarkedSurfaceGroups.exists_openSubgroup_acting_as_conj (ProPGrothendieck.Ge M) (j.comp h) (jc.comp c) R ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image θ, fun s z => by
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
  have g : ∀ s : ProPGrothendieck.Ge M, s ∈ ρ.range ↔ h s ∈ F.range := fun s => by
    have cn : ∀ u, j.comp h (MulAut.conjNormal s.1 u) = j (h s) * j (h u) * (j (h s))⁻¹ := fun u => by rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]; rfl
    refine ⟨?_, fun a => r4 s ((f _).1 ((m _).2 ⟨_, (jR _).2 a, cn⟩))⟩
    rintro ⟨t, rfl⟩
    obtain ⟨q, a, b⟩ := (m _).1 ((f (ρ t).1).2 fun x u => (r0 t x).trans (t.1.commutes ⟨x, u⟩))
    exact (jR _).1 (iR q a _ fun u => (b u).symm.trans (cn u))
  let φ : ProPGrothendieck.Ge M₁ →* G := (MonoidHom.ofInjective fo.injective).symm.toMonoidHom.comp ((h.comp ρ).codRestrict _ fun t => (g _).1 ⟨t, rfl⟩)
  have fe : ∀ t, F (φ t) = h (ρ t) := fun t => MonoidHom.apply_ofInjective_symm fo.injective _
  have c1 : Continuous φ := fo.isInducing.continuous_iff.2 ((c.comp r1).congr fun t => (fe t).symm)
  have lf : ∀ x s, h s = F x → ∃ t, ρ t = s ∧ φ t = x := fun x s o => by
    obtain ⟨t, rfl⟩ := (g s).2 ⟨x, o.symm⟩
    exact ⟨t, rfl, fo.injective ((fe t).trans o)⟩
  have s1 : Function.Surjective φ := fun x => let ⟨s, o⟩ := su (F x); let ⟨t, _, u⟩ := lf x s o; ⟨t, u⟩
  have op : IsOpen (ρ.range : Set (ProPGrothendieck.Ge M)) := (Set.ext g : _ = h ⁻¹' F.range) ▸ fo.isOpen_range.preimage c
  rw [klE] at ke
  have kφ : φ.ker = NuS M₁ D {p} := by
    rw [klE]
    exact le_antisymm (fun t z => klB ρ r1 r2 op (fun s b => (g s).2 ((show h s = 1 from ke.ge b) ▸ one_mem _)) (fun _ u g => klS g.1 rfl u) r3.le le_rfl (ke.le ((fe t).symm.trans ((congrArg F z).trans (map_one F)))))
      fun t z => fo.injective ((fe t).trans ((show h (ρ t) = 1 from ke.ge (klA ρ r1 r3.ge z)).trans (map_one F).symm))
  have iv : ∀ V : ValuationSubring Ω, F ⁻¹' (h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}) = φ '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} := fun V => Set.ext fun x => ⟨fun ⟨s, u, o⟩ => by
    obtain ⟨t, rfl, rfl⟩ := lf x s o
    exact ⟨t, fun x y => r0 t x ▸ u x y, rfl⟩, fun ⟨t, u, o⟩ => ⟨ρ t, fun x y => (r0 t x).symm ▸ u x y, (fe t).symm.trans (congrArg F o)⟩⟩
  refine ⟨k₁, fd, Ω, _, _, ‹_›, M₁, D, IsScalarTower.toAlgHom k₁ κ Ω, φ, ⟨⟨v₁.1, v₁.2.1, v₁.2.2.1, v₁.2.2.2.1, fin⟩, c1, s1, kφ, ?_, Set.ext fun H => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨x, y, u⟩ := na
    obtain ⟨x, rfl⟩ := s1 x
    obtain ⟨y, rfl⟩ := s1 y
    exact ⟨x, y, fun m => u (by simpa [mul_inv_eq_iff_eq_mul] using (show φ _ = 1 from kφ.ge m))⟩
  · rintro ⟨_, ⟨V, b, rfl⟩, rfl⟩
    exact ⟨V, ⟨b.1, fun x y => b.2 x (y.restrictScalars k)⟩, iv V⟩
  · rintro ⟨V, b, rfl⟩
    exact ⟨_, ⟨V, ⟨b.1, fun x y => b.2 x (y.tower_top k₁)⟩, rfl⟩, iv V⟩
  rintro s σ c' a₀ ⟨e₀, m₀, b, d⟩
  let s₀ : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := s.toRingEquiv) fun x => show s x.1 = x.1 from e x ▸ s.commutes (i x)
  obtain ⟨z, hq, hz⟩ := w' s₀ (σ.restrictScalars k) e₀ a₀ b
  obtain ⟨o₁, m₁, e₁⟩ := (m s₀).1 ((f s₀).2 fun x u => s.commutes ⟨x, u⟩)
  obtain ⟨z, rfl⟩ := (jR z).1 ((R.toSubgroup.mul_mem_cancel_right m₀).1 (iR _ m₁ _ fun u => (e₁ u).symm.trans (hz u)))
  refine ⟨z, fun u t y => fo.injective ?_⟩
  rw [map_mul, map_mul, map_inv, d, fe, fe]
  exact hq (ρ u) (ρ t) (AlgEquiv.ext fun x => by rw [r0, y, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, r0]; rfl)
theorem co_sep {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {H : Subgroup E} (c : IsCompact (H : Set E)) {U : Set E} (o : IsOpen U) (l : ↑H ⊆ U) :
    ∃ R : OpenSubgroup E, H ≤ R ∧ ↑R ⊆ U := by
  obtain ⟨W, w, a⟩ := compact_open_separated_mul_right c o l
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 w)
  exact ⟨⟨H ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen⟩, le_sup_left, (Subgroup.mul_normal H V.toSubgroup).le.trans ((Set.mul_subset_mul_left (v.trans interior_subset)).trans a)⟩
theorem co_holds : CoveringsClaim := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - hy D D' _ _ _ _ _ i f 𝓙 ι ic ii fo na ⟨N, κ, n1, n2, n3, n4, n5, k, fd, fc⟩
  have : IsGalois ℚ_[p] (PadicAlgCl p) := {}
  have : CompactSpace (padicAbsGaloisGroup p) := inferInstanceAs (CompactSpace (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
  have : CompactSpace N := isCompact_iff_compactSpace.1 n1.isCompact
  let j : D →* N := ((X.j.toMonoidHom.comp i).prod 1).codRestrict N fun d => ((n4 _).2 ⟨d, rfl⟩).1
  have jc : Continuous j := ((X.j.continuous.comp ic).prodMk continuous_const).subtype_mk _
  have ji : Function.Injective j := fun a b e => ii (X.inj (congrArg (·.1.1) e))
  have kj : ∀ e x, j (κ e x) = e * j x * e⁻¹ := fun e x => Subtype.ext (Prod.ext (n5 e x) (show (1 : padicAbsGaloisGroup p) = e.1.2 * 1 * e.1.2⁻¹ by simp))
  have zc : ∀ d, κ (j d) = 1 → d = 1 := fun d o => by_contra fun d1 => by
    obtain ⟨x, -, a, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g (n + 1) P X.S (i d) (by omega) (mt (map_eq_one_iff i ii).1 d1)
    have : ∀ y, ∃ t, i y = x t := fun y => (a _).1 (Commute.map (show y * d = d * y from ji (by
      have := kj (j d) y
      rw [o, MulAut.one_apply, eq_mul_inv_iff_mul_eq] at this
      rw [map_mul, map_mul, this])) i)
    obtain ⟨y, z, u⟩ := na
    obtain ⟨s, hs⟩ := this (f y)
    obtain ⟨t, ht⟩ := this (f z)
    exact u (fo.injective (ii (by rw [map_mul, map_mul, map_mul, map_mul, hs, ht, ← map_mul, ← map_mul, mul_comm])))
  have kc : IsClosed (κ.ker : Set N) := by
    rw [show (κ.ker : Set N) = ⋂ x, {e | j x = e * j x * e⁻¹} from Set.ext fun e => ⟨fun o => Set.mem_iInter.2 fun x => (congrArg (fun a : MulAut D => j (a x)) o).symm.trans (kj e x),
      fun o => MulEquiv.ext fun x => ji ((kj e x).trans (Set.mem_iInter.1 o x).symm)⟩]
    exact isClosed_iInter fun x => isClosed_eq continuous_const (by fun_prop)
  obtain ⟨R, r1, r2⟩ := co_sep (H := f.range.map j ⊔ κ.ker) (by rw [Subgroup.mul_normal]; exact ((f.range.isClosed_of_isOpen fo.isOpen_range).isCompact.image jc).mul kc.isCompact)
    (fo.isOpen_range.isClosed_compl.isCompact.image jc).isClosed.isOpen_compl (by
      rw [Subgroup.mul_normal]
      rintro _ ⟨_, ⟨b, m, rfl⟩, c, o, rfl⟩ ⟨d, u, e⟩
      obtain rfl : b = d := inv_mul_eq_one.1 (zc _ (by rw [map_mul, map_inv, e, inv_mul_cancel_left]; exact o))
      exact u m)
  have jR : ∀ d, j d ∈ R ↔ d ∈ f.range := fun d => ⟨fun m => by_contra fun u => r2 m ⟨d, u, rfl⟩, fun m => r1 (Subgroup.mem_sup_left ⟨d, m, rfl⟩)⟩
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (n3.mem_nhds ⟨1, N.one_mem, rfl⟩)
  obtain ⟨k₁, f₁, Ω', _, _, _, M, C, θ, h, c1, c2⟩ := co_cm (k := k) jc ji kj (fun e => e.1.2) S (fun σ o => let ⟨e, m, w⟩ := hS (σ.restrictScalars ℚ_[p]) o; ⟨⟨e, m⟩, (congrArg DFunLike.coe w).symm⟩) fc fo na R (le_sup_right.trans r1) jR
  let ν : R.toSubgroup.map N.subtype →* N := Subgroup.inclusion (Subgroup.map_subtype_le _)
  have νR : ∀ z, ν z ∈ R := fun z => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 z.2
  choose c hc using fun z d => (jR (κ (ν z) (f d))).1 (by rw [kj]; exact mul_mem (mul_mem (νR z) ((jR _).2 ⟨d, rfl⟩)) (inv_mem (νR z)))
  let κ' : R.toSubgroup.map N.subtype →* MulAut D' := .mk' (fun z => ⟨⟨c z, c z⁻¹, fun d => fo.injective (by simp [hc]), fun d => fo.injective (by simp [hc])⟩, fun _ _ => fo.injective (by simp [hc])⟩)
    fun y z => MulEquiv.ext fun d => fo.injective (show f (c _ d) = f (c y (c z d)) by simp [hc])
  refine ⟨_, κ', (R.isClosed.isCompact.image continuous_subtype_val).isClosed, fun z m => n2 (Subgroup.map_subtype_le _ m), ?_, fun z => ⟨fun ⟨m, o⟩ => ?_, ?_⟩, fun z d => (congrArg (fun d => X.j (i d)) (hc z d)).trans (n5 _ _),
    k₁.restrictScalars ℚ_[p], show Module.Finite ℚ_[p] k₁ from .trans k k₁, Ω', _, _, ‹_›, M, C, θ, h, c1, fun s σ a o ⟨e, _, u, v⟩ => c2 s σ a o ⟨ν e, νR e, u, v ▸ hc e⟩⟩
  · have := MarkedSurfaceGroups.isOpen_image_inter_of_isOpen_map (f := (MonoidHom.snd _ _).comp N.subtype) (continuous_snd.comp continuous_subtype_val) (A := ⊤) isClosed_univ (by rw [← Subgroup.map_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]; exact n3) R.isOpen
    rw [Subgroup.coe_top, Set.univ_inter, MonoidHom.coe_comp, Set.image_comp] at this
    exact this
  · obtain ⟨d, rfl⟩ := (n4 z).1 ⟨Subgroup.map_subtype_le _ m, o⟩
    obtain ⟨d, rfl⟩ := (jR d).1 (νR ⟨_, m⟩)
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨j (f d), (jR _).2 ⟨d, rfl⟩, rfl⟩, rfl⟩
theorem co_of : CoveringsClaim := co_holds
end ProPGrothendieck.MotivicMarkedExtensions
