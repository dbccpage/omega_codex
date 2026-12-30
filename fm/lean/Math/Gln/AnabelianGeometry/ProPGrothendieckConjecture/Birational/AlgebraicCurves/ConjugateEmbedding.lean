import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.Stabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Topology
theorem isAlgebraic_int_map_iff {T Ω : Type} [Field T] [Field Ω] (f : T →+* Ω) (z : T) : IsAlgebraic ℤ (f z) ↔ IsAlgebraic ℤ z :=
  isAlgebraic_algHom_iff f.toIntAlgHom f.injective
theorem exists_finset_fixing_mem_of_mem_nhds_one {F T : Type} [Field F] [Field T] [Algebra F T] {s : Set (T ≃ₐ[F] T)} (h : s ∈ 𝓝 1) : ∃ S : Finset T, ∀ g : T ≃ₐ[F] T, (∀ x ∈ S, g x = x) → g ∈ s := by
  obtain ⟨E, f, e⟩ := (krullTopology_mem_nhds_one_iff F T s).1 h
  obtain ⟨S, hS⟩ : E.toSubmodule.FG := Module.Finite.iff_fg.1 f
  refine ⟨S, fun g o => e fun y => ?_⟩
  exact (Submodule.span_le (p := LinearMap.eqLocus g.toLinearMap LinearMap.id)).2 o (hS.ge y.2)
theorem trdeg_kb_eq_one (X : Bd) : Algebra.trdeg X.kb X.Ω = 1 := by
  have a := trdeg_add_eq X.L X.kb (A := X.Ω)
  have b := trdeg_add_eq X.L X.F (A := X.Ω)
  rw [trdeg_eq_zero (R := X.L), zero_add] at a
  rw [trdeg_eq_zero (R := X.F), add_zero, X.one] at b
  exact a.trans b.symm
theorem exists_finset_determining_fixes_field (X : Bd) : ∃ S : Finset X.Ω, (∃ x ∈ S, Transcendental X.kb x) ∧ (∀ x ∈ S, x ∈ X.F) ∧ ∀ φ : X.A, (∀ x ∈ S, φ x = x) → ∀ x ∈ X.F, φ x = x := by
  obtain ⟨S, hS⟩ := X.fg
  refine ⟨S, ?_, fun x m => hS.le (subset_adjoin _ _ m), fun φ h x m => ?_⟩
  · by_contra! n
    have := isAlgebraic_adjoin (K := X.L) (S := (S : Set X.Ω)) fun x m => isIntegral_trans (A := X.kb) x (not_not.1 (n x m)).isIntegral
    rw [hS] at this
    exact X.tr trdeg_eq_zero
  · obtain ⟨ψ, e⟩ := exists_restrictScalars_eq_of_fixes (k := X.L) (B := S) (φ := φ.restrictScalars X.L) h
    exact (congrArg (· x) e).symm.trans (ψ.commutes ⟨x, hS.ge m⟩)
section
variable (w : W0)
include w
theorem isAlgebraic_int_iff_mem_constants (X : Bd) (z : X.T) : IsAlgebraic ℤ z ↔ (z : X.Ω) ∈ X.kb := (isAlgebraic_int_map_iff X.T.val.toRingHom z).symm.trans ((w X).2.1 z).1
theorem mem_towerField_of_mem_adjoin (X : Bd) {S : Set X.Ω} (h : ∀ x ∈ S, x ∈ X.T) {t : X.Ω} (m : t ∈ adjoin X.kb S) : t ∈ X.T :=
  (adjoin_le_iff (T := X.T.toSubfield.toIntermediateField fun a : X.kb => ((w X).2.1 a).2 (((w X).2.1 a).1.2 a.2))).2 h m
theorem exists_en_restrict {X : Bd} (ρ : X.A) (h : ∀ z ∈ X.T, ρ z ∈ X.T) : ∃ μ : ConstantFixingEndomorphisms X.T, ∀ z : X.T, ρ z = μ.1 z :=
  ⟨⟨ρ.toRingEquiv.toRingHom.restrict X.T X.T h, fun z a => Subtype.ext (ρ.commutes ⟨z, (isAlgebraic_int_iff_mem_constants w X z).1 a⟩)⟩, fun _ => rfl⟩
variable {X Y : Bd} {B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T} {A : X.A ≃* Y.A} (c : IsFractionMap B A)
include c
theorem map_fixes_field_of_fixes_field (f : X.P → Y.P) (hB : ∀ (g : X.P) (μ : ConstantFixingEndomorphisms X.T), (∀ z, μ.1 z = g z) → ∀ z, (B μ).1 z = f g z) (φ : X.A) (h : ∀ x ∈ X.F, φ x = x) : ∀ y ∈ Y.F, A φ y = y := by
  have := (w X).1
  let χ : X.Ω ≃ₐ[X.F] X.Ω := .ofRingEquiv (f := φ.toRingEquiv) fun y => h y y.2
  have e : ∀ z : X.T, (χ.restrictNormal X.T z : X.Ω) = φ z := χ.restrictNormal_commutes X.T
  obtain ⟨μ, hμ⟩ := exists_en_restrict w φ fun z m => e ⟨z, m⟩ ▸ Subtype.mem _
  obtain ⟨φ', p⟩ := c μ 1 φ 1 fun z => ⟨rfl, hμ z⟩
  intro y m
  obtain ⟨a, b⟩ := p (algebraMap Y.F Y.T ⟨y, m⟩)
  rw [hB (χ.restrictNormal X.T) μ (fun z => Subtype.ext ((hμ z).symm.trans (e z).symm)), AlgEquiv.commutes] at b
  rw [map_one] at a
  exact φ'.injective (b.trans a.symm)
theorem induced_endomorphism_translate_eq {τ : X.kb ≃+* Y.kb} {t : X.T} {s : Y.T} (h : ∀ (φ : X.A) b, φ t = t + algebraMap X.kb X.Ω b → A φ s = s + algebraMap Y.kb Y.Ω (τ b))
    (μ ν : ConstantFixingEndomorphisms X.T) (b : X.kb) (e : (μ.1 t : X.Ω) = ν.1 t + b) : ((B μ).1 s : Y.Ω) = (B ν).1 s + τ b := by
  obtain ⟨φ, hφ⟩ := ((w X).2.2.2 ν).1
  obtain ⟨ψ, hψ⟩ := ((w X).2.2.2 μ).1
  obtain ⟨φ', p⟩ := c μ ν (ψ.trans φ.symm) φ fun z => ⟨hφ z, (φ.apply_symm_apply _).trans (hψ z)⟩
  rw [← (p s).1, ← (p s).2, h _ b (φ.injective ?_), map_add, φ'.commutes]
  · rfl
  · rw [map_add, φ.commutes, hφ]
    exact (φ.apply_symm_apply _).trans ((hψ t).trans e)
end
theorem exists_conj_embedding {X : Bd} (g : X.P) (μ : ConstantFixingEndomorphisms X.T) : ∃ ν : ConstantFixingEndomorphisms X.T, ∀ z, ν.1 (g z) = g (μ.1 z) :=
  ⟨⟨g.toRingEquiv.toRingHom.comp (μ.1.comp g.symm.toRingEquiv.toRingHom), fun z a =>
    (congrArg g (μ.2 (g.symm z) ((isAlgebraic_int_map_iff g.symm.toRingEquiv.toRingHom z).2 a))).trans (g.apply_symm_apply z)⟩, fun z => congrArg (g <| μ.1 ·) (g.symm_apply_apply z)⟩
theorem conjugateEmbeddingStatement_of (w : W0) (or : TowerImagesDirected) (me : ExistsEndomorphismMonoidIso) (co : EndomorphismIsoGivesFractionMap) (lu : FiniteSetStabilizerStatement) (mo : GeneratorStabilizerMatching) : ConjugateEmbeddingStatement := by
  classical
  intro X Y α gx gy kw
  obtain ⟨B, ex⟩ := me X Y α gx gy kw
  obtain ⟨A, c, c'⟩ := co X Y B
  obtain ⟨S, tS, mS, fS⟩ := exists_finset_determining_fixes_field X
  obtain ⟨S', tS', mS', fS'⟩ := exists_finset_determining_fixes_field Y
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  have : IsAlgClosed Y.kb := IsAlgClosure.isAlgClosed Y.L
  have : CharZero X.kb := charZero_of_injective_algebraMap (algebraMap X.L X.kb).injective
  have : CharZero Y.kb := charZero_of_injective_algebraMap (algebraMap Y.L Y.kb).injective
  have := (w Y).1
  obtain ⟨t, mt, t', mt', tt, tt', h⟩ := lu X.kb X.Ω Y.kb Y.Ω A (trdeg_kb_eq_one X) (trdeg_kb_eq_one Y) S S' tS tS' fun φ =>
    ⟨fun o y m => map_fixes_field_of_fixes_field w c α (fun g μ => (ex g μ).1.1) φ (fS φ o) y (mS' y m), fun o x m => by
      have := map_fixes_field_of_fixes_field w c' α.symm (fun g μ q => (ex (α.symm g) (B.symm μ)).1.2 (by rwa [B.apply_symm_apply, α.apply_symm_apply])) (A φ) (fS' _ o) x (mS x m)
      rwa [A.symm_apply_apply] at this⟩
  obtain ⟨τ, s, ms, hs⟩ := mo X.kb X.Ω Y.kb Y.Ω A (trdeg_kb_eq_one X) (trdeg_kb_eq_one Y) t t' tt tt' h
  have it := mem_towerField_of_mem_adjoin w X (fun x m => X.T.algebraMap_mem ⟨x, mS x m⟩) mt
  have is := mem_towerField_of_mem_adjoin w Y (S := {t'}) (fun x m => m ▸ mem_towerField_of_mem_adjoin w Y (fun x m => Y.T.algebraMap_mem ⟨x, mS' x m⟩) mt') ms
  lift t to X.T using it
  lift s to Y.T using is
  obtain ⟨R, hR⟩ := exists_finset_fixing_mem_of_mem_nhds_one (s := α ⁻¹' MulAction.stabilizer Y.P s) (((stabilizer_isOpen_of_isIntegral s).preimage α.continuous).mem_nhds (by simp))
  refine ⟨τ, insert t R, fun g o a b x y ex' ey eb => ?_⟩
  have gt := o t (Finset.mem_insert_self _ _)
  have gs : α g s = s := hR g fun z m => o z (Finset.mem_insert_of_mem m)
  obtain ⟨ψ, hψ⟩ := HyperbolicCurves.exists_algEquiv_map_transcendental_eq (trdeg_kb_eq_one X) tt (u := t + algebraMap X.kb X.Ω a) fun q => tt (by
    simpa using (q.isIntegral.sub (isIntegral_algebraMap (x := a))).isAlgebraic)
  obtain ⟨ρ, -, hρ⟩ := or X 1 ψ 0
  obtain ⟨ν, hν⟩ := exists_en_restrict w ρ fun z m => (hρ z m).1
  obtain ⟨μ, hμ⟩ := exists_en_restrict w (ψ.trans ρ) fun z m => (hρ z m).2
  have e : (μ.1 t : X.Ω) = ν.1 t + a := by
    rw [← hμ, ← hν, AlgEquiv.trans_apply, hψ, map_add, ρ.commutes]; rfl
  obtain ⟨μ', pμ⟩ := exists_conj_embedding g μ
  obtain ⟨ν', pν⟩ := exists_conj_embedding g ν
  have e1 : μ.1 t = ν.1 t + x := Subtype.ext (e.trans (by rw [← ex']; rfl))
  have e2 : (B μ).1 s = (B ν).1 s + y := Subtype.ext ((induced_endomorphism_translate_eq w c hs μ ν a e).trans (by rw [← ey]; rfl))
  have e3 : μ'.1 t = ν'.1 t + g x := by rw [← gt, pμ, pν, e1, map_add]
  have e4 := induced_endomorphism_translate_eq w c hs μ' ν' b ((congrArg Subtype.val e3).trans (by rw [← eb]; rfl))
  rw [← gs, (ex g μ).2 μ' pμ, (ex g ν).2 ν' pν, e2, map_add] at e4
  exact add_left_cancel e4
end ProPGrothendieck.Birational₂
