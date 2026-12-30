import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.DeepRamification.ArtinMapUnits
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.DeepRamification.Norm
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.RamifiedTwists
import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.WeilGroupMap
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.LocalRestrictionInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.InertiaCompact
noncomputable section
namespace ArtinSoluble.X.A12.Deep
open LocalCorrespondence LocalCorrespondence.LF Slope Filter ArtinGaloisProofs
variable {x : LF} {n : ℕ}

theorem deg_pow (w : x.W) (i : ℕ) : deg (w ^ i) = i * deg w := rfl

variable (x) in
theorem exists_unr (hLLC : LLC) (n0 : 0 < n) : ∃ (y : LF) (e : Ext x y) (ζ : x.Kb), ζ ^ (x.q ^ n - 1) = 1 ∧ e.deg = n ∧
    (∀ z, z ∈ IntermediateField.adjoin x.K {ζ} ↔ ∃ a : y.K, e.b.symm (algebraMap _ _ a) = z) ∧
    (∀ w : x.W, (∃ k : ℕ, w.1.1 ζ = ζ ^ k) ∧ (w.1.1 ζ = ζ ↔ (n : ℤ) ∣ deg w)) ∧ ∀ w, (∃ w', e.Im w' w) ↔ (n : ℤ) ∣ deg w := by
  have q1 := Slope.one_lt_q x
  have N1 := Nat.one_lt_pow n0.ne' q1
  have : NeZero (x.q ^ n - 1) := ⟨by omega⟩
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F _).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ n - 1)
  have A (w : x.W) : (∃ k : ℕ, w.1.1 ζ = ζ ^ k) ∧ (w.1.1 ζ = ζ ↔ (n : ℤ) ∣ deg w) := by
    obtain ⟨k, l, d⟩ := Int.existsUnique_equiv_nat (deg w) (Int.natCast_pos.2 n0)
    replace l : k < n := mod_cast l
    have e := e_e53.act w ζ n n0 (by rw [← Nat.sub_add_cancel N1.le, pow_succ, hζ.1, one_mul]) k d.symm.dvd
    refine ⟨⟨_, e⟩, ?_⟩
    rw [e, ← d.dvd_iff, Int.natCast_dvd_natCast]
    rcases k.eq_zero_or_pos with rfl | k0
    · simp
    have a := Nat.one_lt_pow k0.ne' q1
    have b := Nat.pow_lt_pow_right q1 l
    rw [← Nat.sub_add_cancel a.le, pow_succ, mul_eq_right₀ (hζ.ne_zero (NeZero.ne _)), hζ.pow_eq_one_iff_dvd]
    exact iff_of_false (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (Nat.not_dvd_of_pos_of_lt k0 l)
  obtain ⟨y, e, h⟩ := hLLC.1.2 x (.adjoin x.K {ζ}) (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ))
  replace h := fun z => (h z).trans (exists_congr fun a => eq_comm.trans e.b.symm_apply_eq.symm)
  have B (w) : (∃ w', e.Im w' w) ↔ (n : ℤ) ∣ deg w := by
    rw [KrasnerLocalFields.im_iff_fix, ← (A w).2]
    have := IntermediateField.forall_mem_adjoin_smul_eq_self_iff x.K (S := {ζ}) w.1.1
    simpa only [h, AlgEquiv.smul_def, forall_exists_index, forall_apply_eq_imp_iff, Set.mem_singleton_iff, forall_eq] using this
  refine ⟨y, e, ζ, hζ.1, ?_, h, A, B⟩
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨M, M', d, im⟩ : ∃ (M : LocalFieldModel x) (M' : LocalFieldModel y), e.deg = M'.pt.W.relIndex M.pt.W ∧ ∀ w' w, e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = M.θ w :=
    ⟨_, _, LocalParameterResInd.up_deg e, LocalParameterResInd.up_im e⟩
  rw [d, Subgroup.relIndex, ← Subgroup.index_comap_of_surjective _ (f := M.θ.toMonoidHom) M.θ.surjective]
  refine (congrArg _ (Subgroup.ext fun w => ?_)).trans (((AddSubgroup.zmultiples (n : ℤ)).toSubgroup.index_comap_of_surjective
    (f := (MonoidHom.snd _ _).comp x.W.subtype) fun k => ⟨Φ ^ (-k.toAdd), show -k.toAdd * deg Φ = k.toAdd by simp [hΦ]⟩).trans (by simp))
  refine Iff.trans ?_ ((B w).trans Int.mem_zmultiples_iff.symm)
  simp only [im]
  exact ⟨fun m => ⟨M'.θ.symm ⟨M.θ w, m⟩, congrArg Subtype.val (M'.θ.apply_symm_apply _)⟩, fun ⟨w', e⟩ => show (M.θ w).1 ∈ M'.pt.W from e ▸ (M'.θ w').2⟩

theorem exists_frob (hLLC : LLC) (n0 : 0 < n) {Φ : x.W} (hΦ : deg Φ = -1) : ∃ (y : LF) (e : Ext x y) (s : Ext y y), e.deg = n ∧
    (∀ w, (∃ w', e.Im w' w) ↔ (n : ℤ) ∣ deg w) ∧ (∀ z, s.b (e.b z) = e.b (Φ.1.1 z)) ∧ Function.Surjective s.f ∧
    ∀ (χ : y.Kˣ →* ℂˣ) (r : ℝ), Continuous χ → 0 < r → r < 1 → (∀ u v : y.Kˣ, ‖u.1 - 1‖ ≤ r → s.f u = v → χ v = χ u) →
      ∃ ψ : x.Kˣ →* ℂˣ, Continuous ψ ∧ ∀ (u : y.Kˣ) (v : x.Kˣ), ‖u.1 - 1‖ ≤ r → v.1 = e.nm u → ψ v = χ u := by
  obtain ⟨y, e, ζ, hζ, d, h, A, B⟩ := exists_unr x hLLC n0
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F _).injective
  let _ := e.f.toAlgebra
  obtain ⟨j, hj⟩ : ∃ j : y.K →ₐ[x.K] x.Kb, ∀ a, e.b.symm (algebraMap _ _ a) = j a :=
    ⟨⟨e.b.symm.toRingHom.comp (algebraMap y.K y.Kb), fun a => e.b.symm_apply_eq.2 (e.comm a).symm⟩, fun _ => rfl⟩
  simp only [hj] at h
  obtain ⟨σ, hσ⟩ := exists_aut (n0.trans_eq d.symm) j (IntermediateField.ext h) Φ.1.1 (A Φ).1.choose_spec
  obtain ⟨z, rfl⟩ := (h ζ).1 (IntermediateField.mem_adjoin_simple_self _ _)
  obtain ⟨c, H⟩ := descend (K := x.K) (E := y.K) e.cont n0 d (Slope.one_lt_q x) (by
      simpa [LF.q] using (NumberField.FinitePlace.norm_lt_one_iff_mem (K := x.F) x.v _).2 (Ideal.absNorm_mem _))
    (ζ := z) ((map_eq_one_iff j j.injective).1 (by rwa [map_pow])) σ fun i k => by
      have := Function.Semiconj.iterate_right (f := j) hσ i z
      rw [← AlgEquiv.coe_pow, ← AlgEquiv.coe_pow, k] at this
      simpa [deg_pow, hΦ, Int.natCast_dvd_natCast] using (A (Φ ^ i)).2.1 this.symm
  refine ⟨y, e, ⟨σ.toAlgHom.toRingHom, c, e.b.symm.trans (Φ.1.1.toRingEquiv.trans e.b), fun a => e.b.symm.injective ?_⟩, d, B, by simp, σ.surjective,
    fun χ r a b c d => (H χ r a b c d).imp fun ψ k => ⟨k.1, fun u v l e => (congrArg ψ (Units.ext e)).trans (k.2 u l)⟩⟩
  simp [hj, hσ]

theorem norm_surj {K E : Type} [Field K] [Field E] (f : K →+* E) (h : Function.Surjective f) (a : E) : letI := f.toAlgebra; f (Algebra.norm K a) = a := by
  let _ := f.toAlgebra
  obtain ⟨a, rfl⟩ := h a
  exact congrArg f ((Algebra.norm_eq_of_algEquiv (.ofBijective (Algebra.ofId K E) ⟨f.injective, h⟩) a).trans (by simp))

theorem exists_ext (hLLC : LLC) (hA : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) {a ε r} (hL : IsLocalLanglandsData a ε r) (n0 : 0 < n) {χ : x.W → ℂ}
    (mul : ∀ w w', (n : ℤ) ∣ deg w → (n : ℤ) ∣ deg w' → χ (w * w') = χ w * χ w') {S : Set x.W} (o : IsOpen S) (S1 : 1 ∈ S)
    (sm : ∀ w ∈ S, (n : ℤ) ∣ deg w → χ w = 1) {k : ℕ} (k0 : 0 < k) :
    ∀ᶠ L : FiniteGaloisIntermediateField x.K x.Kb in atTop, ∀ j, ∑ i ∈ Finset.range j, wt L.1 (i + 1) = k → (∀ w ∈ ram L.1 j, ∀ g, χ (g⁻¹ * w * g) = χ w) →
      ∃ ψ : x.W →* ℂˣ, IsOpen {w | ψ w = 1} ∧ ∀ᶠ L : FiniteGaloisIntermediateField x.K x.Kb in atTop,
        ∀ j, ∑ i ∈ Finset.range j, wt L.1 (i + 1) = k → ∀ w ∈ ram L.1 j, ψ w * χ w = 1 := by
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨y, e, s, d, B, sb, sf, H⟩ := exists_frob hLLC n0 hΦ
  have nat (x y : LF) (e : Ext x y) := ((hLLC.2.2.2.2.2.2 a ε r hL).2 x y e).1
  obtain ⟨ι, im⟩ : ∃ ι : y.W →* x.W, ∀ w' w, e.Im w' w ↔ ι w' = w :=
    ⟨KrasnerLocalFields.iotaHom hLLC e, fun w' _ => ⟨KrasnerLocalFields.iota_eq hLLC e, fun h => h ▸ KrasnerLocalFields.iota_im hLLC e w'⟩⟩
  have ct (S) (o : IsOpen S) : IsOpen {w | ι w ∈ S} := by simpa only [im, exists_eq_right'] using KrasnerLocalFields.im_open hLLC e S o
  have dv (w) := (B _).1 ⟨w, (im _ _).2 rfl⟩
  have unr (w) (z : deg w = 0) := (B w).2 (by simp [z])
  have T (μ ν : y.W →* ℂˣ) (o : IsOpen {w | μ w = 1}) (o' : IsOpen {w | ν w = 1}) :
      ∀ᶠ L : FiniteGaloisIntermediateField x.K x.Kb in atTop, ∀ j, ∑ i ∈ Finset.range j, wt L.1 (i + 1) = k →
        ((∀ w, ι w ∈ ram L.1 j → μ w = ν w) ↔ ∀ w, ‖(a y w : y.K) - 1‖ ≤ (y.q : ℝ) ^ (-k : ℤ) → μ w = ν w) := by
    obtain ⟨θ, E⟩ : ∃ θ : y.W →* ℂ, ∀ w, θ w = 1 ↔ μ w = ν w := ⟨(Units.coeHom ℂ).comp (μ / ν), fun w => Units.val_eq_one.trans div_eq_one⟩
    simpa only [im, forall_eq', E] using triv_iff hLLC hA hL e (d ▸ n0) unr θ
      (θ.ker.isOpen_of_mem_nhds (mem_of_superset ((o.inter o').mem_nhds ⟨μ.map_one, ν.map_one⟩) fun w m => (E w).2 (m.1.trans m.2.symm))) k0
  obtain ⟨μ, hμ⟩ : ∃ μ : y.W →* ℂˣ, ∀ w, (μ w).1 = χ (ι w) :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun w => χ (ι w), sm _ (by rwa [map_one]) (dv 1)⟩, fun u v => (congrArg χ (ι.map_mul u v)).trans (mul _ _ (dv u) (dv v))⟩, fun _ => rfl⟩
  have oμ : IsOpen {w | μ w = 1} := μ.ker.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((ct S o).mem_nhds (by simpa)) fun w m => Units.ext ((hμ w).trans (sm _ m (dv w))))
  obtain ⟨θ, cθ, hθ⟩ := e_e22.exChar hL y μ oμ
  have conj (w) : (θ ((a y w).map s.f.toMonoidHom)).1 = χ (Φ⁻¹⁻¹ * ι w * Φ⁻¹) := by
    obtain ⟨u, hu⟩ := (B (Φ * ι w * Φ⁻¹)).2 (show _ ∣ deg Φ + deg (ι w) + -deg Φ by simpa using dv w)
    rw [inv_inv, ← (im _ _).1 hu, ← hμ, ← hθ]
    refine congrArg _ (congrArg θ (Units.ext ((congrArg s.f (nat y y s u w (e.b.surjective.forall.2 fun z => ?_))).trans (norm_surj s.f sf _))))
    rw [← (im w _).2 rfl z, sb, sb, ← hu]; simp
  filter_upwards [T ((θ.comp (Units.map s.f.toMonoidHom)).comp (a y)) μ (e_e22.open_ker hL y (θ.comp (Units.map s.f.toMonoidHom)) (cθ.comp (Units.continuous_map s.cont))) oμ] with L h j sum inv
  replace h := (h j sum).1 fun w m => Units.ext ((conj w).trans ((inv _ m _).trans (hμ w).symm))
  have q1 : (1 : ℝ) < y.q := mod_cast Slope.one_lt_q y
  obtain ⟨ψ, cψ, hψ⟩ := H θ ((y.q : ℝ) ^ (-k : ℤ)) cθ (by positivity) (zpow_lt_one_of_neg₀ q1 (by omega))
    ((hL.1 y).1.forall.2 fun w v l e => (congrArg θ (Units.ext e.symm)).trans ((h w l).trans (hθ w).symm))
  have oψ := e_e22.open_ker hL x ψ cψ
  refine ⟨(ψ.comp (a x))⁻¹, by simpa using oψ, (T ((ψ.comp (a x)).comp ι) μ (ct _ oψ) oμ).mono fun L h j sum w m => ?_⟩
  obtain ⟨u, hu⟩ := unr w m.1
  obtain rfl := (im _ _).1 hu
  rw [← hμ, ← (h j sum).2 (fun w l => (hψ _ _ l (nat x y e w _ ((im _ _).2 rfl))).trans (hθ w)) u m]
  exact Units.inv_mul _

end ArtinSoluble.X.A12.Deep
