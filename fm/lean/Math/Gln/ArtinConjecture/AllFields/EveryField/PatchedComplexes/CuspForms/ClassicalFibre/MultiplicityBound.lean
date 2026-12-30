import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.ClassicalFibre
open CategoryTheory HomologicalComplex
variable {O L C κ : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field L] [AddCommGroup C] [Module O C]

theorem count {f : O →+* L} (hf : Function.Injective f) {Y : ArtinAllFields.OperatorCalculus.Cx L} (T : κ → (Y ⟶ Y)) {k : ℤ} (ι : C →ₛₗ[f] Y.X k) (Z B : Submodule O C)
    (τ : κ → Module.End O C) (q : κ → O) {t : O} (t0 : t ≠ 0) (fg : (Z.map B.mkQ).FG) (st : ∀ a, ∀ z ∈ Z, τ a z ∈ Z) (eqv : ∀ a z, ((T a).f k).hom (ι z) = ι (τ a z))
    (hB : ∀ z ∈ B, ∃ y, (Y.d (k - 1) k).hom y = ι z) (inj : ∀ z ∈ Z, ∀ y, (Y.d (k - 1) k).hom y = ι z → t • z ∈ B)
    (sur : ∀ u, (Y.d k (k + 1)).hom u = 0 → ∃ s ≠ (0 : L), ∃ z ∈ Z, ∃ y, (Y.d (k - 1) k).hom y = s • u - ι z) :
    HomotopyMultiplicities.mu T (fun a => f (q a)) k ≤ Module.finrank O (Submodule.span O (B.mkQ '' {z | z ∈ Z ∧ ∀ a, ∃ n : ℕ, ((τ a - q a • 1) ^ n) z ∈ B})) := by
  obtain ⟨mono, epi, ei, eπ⟩ := HomotopyMultiplicities.pres k Y
  have ti (y) : (Y.iCycles k).hom ((Y.toCycles (k - 1) k).hom y) = (Y.d (k - 1) k).hom y := congr($(Y.toCycles_i (k - 1) k).hom y)
  have zero (w) : (Y.homologyπ k).hom w = 0 ↔ ∃ y, (Y.d (k - 1) k).hom y = (Y.iCycles k).hom w := by
    rw [← LinearMap.mem_ker, ← eπ]; simp only [← ti, mono.eq_iff, LinearMap.mem_range]
  let G (z : C) (v : Y.homology k) := z ∈ Z ∧ ∃ w, (Y.iCycles k).hom w = ι z ∧ (Y.homologyπ k).hom w = v
  have pow (a) (n : ℕ) {z v} (g : G z v) : G (((τ a - q a • 1) ^ n) z) ((((homologyMap (T a) k).hom - f (q a) • 1) ^ n) v) := by
    induction n generalizing z v with
    | zero => exact g
    | succ n ih =>
      obtain ⟨m, w, e, rfl⟩ := g
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
      refine ih ⟨Z.sub_mem (st a z m) (Z.smul_mem _ m), (cyclesMap (T a) k).hom w - f (q a) • w, ?_, ?_⟩ <;>
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, LinearMap.map_smulₛₗ, RingHom.id_apply, ← eqv, ← e, sub_left_inj]
      exacts [congr($(cyclesMap_i (T a) k).hom w), congr($((homologyπ_naturality (T a) k).symm).hom w)]
  set X := {z | z ∈ Z ∧ ∀ a, ∃ n : ℕ, ((τ a - q a • 1) ^ n) z ∈ B}
  have ex (v : genEig Y T (fun a => f (q a)) k) : ∃ s ≠ (0 : L), ∃ z ∈ X, ∃ w, (Y.iCycles k).hom w = ι z ∧ (Y.homologyπ k).hom w = s • v.1 := by
    obtain ⟨w, e⟩ := epi v
    obtain ⟨s, s0, z, m, y, hy⟩ := sur _ (ei.le ⟨w, rfl⟩)
    have g : G z (s • v.1) := ⟨m, s • w - (Y.toCycles (k - 1) k).hom y, by rw [map_sub, map_smul, ti, hy, sub_sub_cancel],
      by rw [map_sub, map_smul, e, (zero _).2 ⟨y, (ti y).symm⟩, sub_zero]⟩
    refine ⟨f t * s, mul_ne_zero ((map_ne_zero_iff f hf).2 t0) s0, t • z, ⟨Z.smul_mem _ m, fun a => ?_⟩,
      g.2.elim fun w h => ⟨f t • w, by rw [map_smul, h.1, ι.map_smulₛₗ], by rw [map_smul, h.2, mul_smul]⟩⟩
    obtain ⟨n, hn⟩ := HomotopyMultiplicities.mem_eig.1 (s • v).2 a
    obtain ⟨m, w, h, h'⟩ := pow a n g
    obtain ⟨y, hy⟩ := (zero w).1 (h'.trans hn)
    exact ⟨n, by rw [map_smul]; exact inj _ m y (hy.trans h)⟩
  choose s s0 z m w hi hπ using ex
  obtain ⟨v, li⟩ := exists_linearIndependent_of_le_finrank (R := L) (M := genEig Y T (fun a => f (q a)) k) le_rfl
  have : Module.Finite O (Submodule.span O (B.mkQ '' X)) := Module.Finite.iff_fg.2 (fg.of_le (Submodule.span_le.2 (Set.image_mono fun _ h => h.1)))
  have li' : LinearIndependent O fun i => B.mkQ (z (v i)) := Fintype.linearIndependent_iff.2 fun c e i => by
    simp only [← map_smul, ← map_sum] at e
    obtain ⟨y, hy⟩ := hB _ ((Submodule.Quotient.mk_eq_zero _).1 e)
    have := (zero (∑ i, f (c i) • w (v i))).2 ⟨y, by simp only [hy, map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply, hi]⟩
    simp only [map_sum, map_smul, hπ, smul_smul] at this
    exact (map_eq_zero_iff f hf).1 ((mul_eq_zero.1 (Fintype.linearIndependent_iff.1 (li.map' _ (Submodule.ker_subtype _)) _ this i)).resolve_right (s0 _))
  exact (Fintype.card_fin _).ge.trans (LinearIndependent.of_comp (Submodule.span O (B.mkQ '' X)).subtype
    (v := fun i => ⟨_, Submodule.subset_span ⟨_, m (v i), rfl⟩⟩) li').fintype_card_le_finrank

end ArtinAllFields.EF.Sh.PatchedCuspForms.ClassicalFibre
