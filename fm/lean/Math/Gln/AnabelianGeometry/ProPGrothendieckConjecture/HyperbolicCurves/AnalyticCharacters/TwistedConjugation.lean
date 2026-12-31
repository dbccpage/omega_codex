import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Matrix
theorem eq_of_strictMono_of_apply_le {α : Type} [PartialOrder α] [WellFoundedLT α] {f : α → α} (h : StrictMono f) {a : α} (l : f a ≤ a) : f a = a := by
  by_contra n
  obtain ⟨x, x1, x2⟩ := wellFounded_lt.has_min {x | f x < x} ⟨a, l.lt_of_ne n⟩
  exact x2 _ (h x1) x1
section
variable {F : Type} [Field F] {r : ℕ} (σ : F ≃+* F) (m : GL (Fin r) F) (A : Subalgebra F (Matrix (Fin r) (Fin r) F))
def diC : Matrix (Fin r) (Fin r) F ≃+* Matrix (Fin r) (Fin r) F := σ.mapMatrix.trans (MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct m))
theorem twistedConj_apply (a : Matrix (Fin r) (Fin r) F) : diC σ m a = m.1 * a.map σ * m⁻¹.1 := rfl
theorem exists_twistedConj_eq_of_mapsTo (h : ∀ a ∈ A, diC σ m a ∈ A) : ∀ a ∈ A, ∃ b ∈ A, diC σ m b = a := by
  let T : Matrix (Fin r) (Fin r) F →ₛₗ[σ.toRingHom] Matrix (Fin r) (Fin r) F :=
    { toFun := diC σ m
      map_add' := map_add _
      map_smul' := fun c a => by
        rw [twistedConj_apply, twistedConj_apply, ← smul_mul_assoc, ← mul_smul_comm]
        congr 2
        ext; simp }
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  exact fun a o => (eq_of_strictMono_of_apply_le (Submodule.orderIsoMapComapOfBijective T (diC σ m).bijective).strictMono (a := A.toSubmodule) (Submodule.map_le_iff_le_comap.2 h)).ge o
theorem mulVec_comp_mem_socle (h : ∀ a ∈ A, diC σ m a ∈ A) (v : Fin r → F) (o : v ∈ sSup {W : Submodule A (Fin r → F) | IsSimpleModule A W}) :
    m.1 *ᵥ (σ ∘ v) ∈ sSup {W : Submodule A (Fin r → F) | IsSimpleModule A W} := by
  let φ : A →+* A := ((diC σ m).toRingHom.comp A.val.toRingHom).codRestrict A fun a => h a a.2
  have : RingHomSurjective φ := ⟨fun a => let ⟨b, u, w⟩ := exists_twistedConj_eq_of_mapsTo σ m A h a a.2; ⟨⟨b, u⟩, Subtype.ext w⟩⟩
  let T : (Fin r → F) →ₛₗ[φ] Fin r → F :=
    { toFun := fun v => m.1 *ᵥ (σ ∘ v)
      map_add' := fun v w => by rw [← mulVec_add]; congr 1; ext; simp
      map_smul' := fun a v => by
        change m.1 *ᵥ (σ ∘ (a.1 *ᵥ v)) = (m.1 * a.1.map σ * m⁻¹.1) *ᵥ (m.1 *ᵥ (σ ∘ v))
        rw [mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec]
        congr 1
        exact funext (RingHom.map_mulVec σ.toRingHom a.1 v) }
  have b : Function.Bijective T := (MulAction.bijective m).comp σ.bijective.comp_left
  refine (sSup_le fun W w => Submodule.map_le_iff_le_comap.1 (le_sSup ?_) : _ ≤ Submodule.comap T _) o
  exact isSimpleModule_iff_isAtom.2 (((Submodule.orderIsoMapComapOfBijective T b).isAtom_iff W).2 (isSimpleModule_iff_isAtom.1 w))
theorem subalgebra_eq_top_of_centralizer_eq_bot₂ [IsSemisimpleModule A (Fin r → F)] (h : Subalgebra.centralizer F (A : Set (Matrix (Fin r) (Fin r) F)) = ⊥) : A = ⊤ := by
  classical
  refine top_unique fun b _ => ?_
  let f : Module.End (Module.End A (Fin r → F)) (Fin r → F) :=
    { toFun := (b *ᵥ ·)
      map_add' := mulVec_add b
      map_smul' := fun g v => by
        have e : ∀ v, LinearMap.toMatrix' (g.restrictScalars F) *ᵥ v = g v := fun v => by simp
        obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h.le (show LinearMap.toMatrix' (g.restrictScalars F) ∈ _ from fun a o => ext_iff_mulVec.2 fun v => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, e, e]; exact (g.map_smul ⟨a, o⟩ v).symm))
        change b *ᵥ g v = g (b *ᵥ v)
        rw [← e, ← e, mulVec_mulVec, mulVec_mulVec, ← hc, Algebra.commutes] }
  obtain ⟨a, ha⟩ := jacobson_density f (Finset.univ.image fun j => Pi.single j 1)
  convert a.2
  ext i j
  simpa using congrFun (show b *ᵥ _ = a.1 *ᵥ _ from ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
end
theorem stableSubalgebraDichotomy_of (ir : IR) (c1 : C1) (c2 : C2) : StableSubalgebraDichotomy := by
  intro C _ _ r K ok A sa
  by_cases h : ∀ a ∈ A, ∀ b ∈ A, Commute a b
  · exact .inl (c2 C r K ok A sa h)
  push Not at h
  have : IsSemisimpleModule A (Fin r → K.F) := by
    refine .of_sSup_simples_eq_top ((ir C r K ok ((sSup {W : Submodule A (Fin r → K.F) | IsSimpleModule A W}).restrictScalars K.F)
      (sa.mono fun e o => mulVec_comp_mem_socle _ _ A o)).elim (fun z => ?_) (Submodule.restrictScalars_eq_top_iff ..).1)
    rw [Submodule.restrictScalars_eq_bot_iff] at z
    have := isArtinian_of_tower K.F (S := A) (M := Fin r → K.F) inferInstance
    refine (eq_bot_or_exists_atom_le (⊤ : Submodule A (Fin r → K.F))).elim (z.trans ·.symm) fun ⟨W, w, _⟩ => (w.1 (le_bot_iff.1 (z ▸ le_sSup (isSimpleModule_iff_isAtom.2 w)))).elim
  refine .inr (subalgebra_eq_top_of_centralizer_eq_bot₂ A (c2 C r K ok _ (sa.mono fun e o b u a v => ?_) fun b u b' u' => c1 C r K ok _ sa h b b' fun a v => ⟨u a v, u' a v⟩))
  obtain ⟨a, w, rfl⟩ := exists_twistedConj_eq_of_mapsTo _ _ A o a v
  rw [← twistedConj_apply, ← map_mul, ← map_mul, u a w]
end ProPGrothendieck.HyperbolicCurves
