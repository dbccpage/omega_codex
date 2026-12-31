import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ActionExtensionDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveToSolutionSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem exists_monoidHom_glue_of_normal {G H E : Type} [Group G] [Group H] [Group E] (N : Subgroup G) (hN : N.Normal) (u : H →* G) (f : N →* E) (φ : H →* E)
    (h1 : ∀ x, ∃ s, x * (u s)⁻¹ ∈ N) (h2 : ∀ s (x : N), x.1 = u s → f x = φ s)
    (h3 : ∀ s (x y : N), y.1 = u s * x.1 * (u s)⁻¹ → f y = φ s * f x * (φ s)⁻¹) :
    ∃ i : G →* E, (∀ x : N, i x = f x) ∧ ∀ s, i (u s) = φ s := by
  choose r hr using h1
  have key : ∀ (x : G) (y : N) s, x = y.1 * u s → f ⟨_, hr x⟩ * φ (r x) = f y * φ s := fun x y s e => by
    have := h2 (s * (r x)⁻¹) (y⁻¹ * ⟨_, hr x⟩) (by
      show y.1⁻¹ * (x * (u (r x))⁻¹) = _
      rw [map_mul, map_inv, ← mul_assoc, inv_mul_eq_iff_eq_mul.2 e])
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul] at this
    rw [this]; group
  refine ⟨MonoidHom.mk' (fun x => f ⟨_, hr x⟩ * φ (r x)) fun x y => ?_, fun x => ?_, fun s => ?_⟩
  · rw [key (x * y) (⟨_, hr x⟩ * ⟨_, hN.conj_mem _ (hr y) (u (r x))⟩) (r x * r y) (by
      rw [map_mul, Subgroup.coe_mul]; group), map_mul, map_mul,
      h3 (r x) ⟨_, hr y⟩ ⟨_, hN.conj_mem _ (hr y) (u (r x))⟩ rfl]
    group
  · exact (key x x 1 (by simp)).trans (by simp)
  · exact (key (u s) 1 s (by simp)).trans (by simp)

theorem exists_ringEquiv_restrict_of_range_eq {A B Ω : Type} [Field A] [Field B] [Field Ω] (ε : A →+* Ω) (ε' : B →+* Ω) (s : Ω ≃+* Ω)
    (h1 : ∀ z, ∃ w, ε' w = s (ε z)) (h2 : ∀ w, ∃ z, ε' w = s (ε z)) : ∃ τ : A ≃+* B, ∀ z, ε' (τ z) = s (ε z) := by
  choose f hf using h1
  let F : A →+* B :=
    { toFun := f
      map_one' := ε'.injective (by simp [hf])
      map_mul' := fun x y => ε'.injective (by simp [hf])
      map_zero' := ε'.injective (by simp [hf])
      map_add' := fun x y => ε'.injective (by simp [hf]) }
  refine ⟨RingEquiv.ofBijective F ⟨F.injective, fun w => ?_⟩, hf⟩
  obtain ⟨z, hz⟩ := h2 w
  exact ⟨z, ε'.injective ((hf z).trans hz.symm)⟩

theorem exists_openSubgroup_subset_of_mem_nhds_one {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {W : Set (Ω ≃ₐ[F] Ω)} (hW : W ∈ nhds 1) :
    ∃ U : OpenSubgroup (Ω ≃ₐ[F] Ω), ∀ s ∈ U, s ∈ W := by
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff F Ω W).1 hW
  exact ⟨⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, fun s hs => h hs⟩

theorem isProPSurfaceGroup_surfaceSystem_top {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) :
    SurfSys p ⊤ g (tp a) (tp b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, Subtype.ext ?_, fun P _ _ hP α β hr => ?_⟩
  · rw [← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
    exact h2
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := h3 P hP α β hr
    refine ⟨t.comp (⊤ : Subgroup Q).subtype, ⟨t1.comp_continuous continuous_subtype_val, congrFun t2, congrFun t3⟩,
      fun u ⟨u1, u2, u3⟩ => ?_⟩
    rw [← ht (u.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial))
      ⟨u1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext u2, funext u3⟩]
    rfl

theorem actsOnSecondHomologyBy_of_form_eq_mul {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (κ : MulAut Q) (u : ℤ_[p])
    (H : ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (κ ∘ a) (κ ∘ b) l m = u * om p a b l m) :
    ActsOnSecondHomologyBy p (tp a) (tp b) κ u := fun l l' hl hl' => by
  let f : ∀ l : Q → ℤ_[p], IsHom p ⊤ l → Q →* Multiplicative ℤ_[p] := fun l hl =>
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) fun x y => by
      rw [hl.2 x trivial y trivial, ofAdd_add]
  have hc : ∀ l hl, Continuous (f l hl) := fun l hl => by
    have : Continuous l := by simpa using hl.1
    exact continuous_ofAdd.comp this
  exact H (f l hl) (f l' hl') (hc _ hl) (hc _ hl')

theorem exists_surfaceSystem_openSubgroup_actsOnSecondHomologyBy {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (hS : IsOddProPSurfaceGroup p a b) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) :
    ∃ (n : ℕ) (a' b' : Fin n → (⊤ : Subgroup D)), IsOddProPSurfaceGroup p a' b' ∧ ∀ (κ : MulAut Q) (κ' : MulAut D) (u : ℤ_[p]), Continuous κ →
      (∀ v : D, (κ' v : Q) = κ v) → ActsOnSecondHomologyBy p a b κ u → ActsOnSecondHomologyBy p a' b' κ' u := by
  classical
  obtain ⟨n, a1, b1, h1, h2⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_sys p hS.2.1 hS.2.2 D hD
  refine ⟨n, _, _, ⟨hS.1, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hS.2.1 hD, GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p D a1 b1 h1⟩, fun κ κ' u hc hκ H l l' hl hl' => ?_⟩
  let f : (D → ℤ_[p]) → Q → ℤ_[p] := fun l x => if h : x ∈ D then l ⟨x, h⟩ else 0
  have f1 : ∀ l (v : D), f l v = l v := fun l v => dif_pos v.2
  have f2 : ∀ l, IsHom p ⊤ l → IsHom p D (f l) := fun l hl => by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous l := by simpa using hl.1
      exact this.congr fun v => (f1 l v).symm
    · exact (f1 l (⟨x, hx⟩ * ⟨y, hy⟩)).trans ((hl.2 _ trivial _ trivial).trans
        (congrArg₂ (· + ·) (f1 l ⟨x, hx⟩).symm (f1 l ⟨y, hy⟩).symm))
  have := h2 κ u hc (fun v => hκ v ▸ (κ' v).2) H (f l) (f l') (f2 l hl) (f2 l' hl')
  simp only [SecondMomentModules.om, ← hκ, f1] at this
  exact this

theorem exists_continuous_conj_mulAut_normal {Q E G : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [Group G] [TopologicalSpace G] (j : Q →* E) (φ : G →* E) (h1 : Continuous j) (h2 : Function.Injective j)
    (h3 : j.range.Normal) (h4 : Continuous φ) : ∃ κ : G → MulAut Q, (∀ s x, j (κ s x) = φ s * j x * (φ s)⁻¹) ∧
      (∀ s, Continuous (κ s)) ∧ ∀ x, Continuous fun s => κ s x := by
  have he := (h1.isClosedEmbedding h2).isEmbedding
  let e := MonoidHom.ofInjective h2
  let κ : G → MulAut Q := fun s => (e.trans (MulAut.conjNormal (φ s))).trans e.symm
  have hκ : ∀ s x, j (κ s x) = φ s * j x * (φ s)⁻¹ := fun s x =>
    congrArg Subtype.val (e.apply_symm_apply (MulAut.conjNormal (φ s) (e x)))
  refine ⟨κ, hκ, fun s => he.continuous_iff.2 ?_, fun x => he.continuous_iff.2 ?_⟩
  · simp only [Function.comp_def, hκ]; fun_prop
  · simp only [Function.comp_def, hκ]; fun_prop
end ProPGrothendieck
