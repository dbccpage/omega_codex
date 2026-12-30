import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Levels
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.BorelWeil
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.IntegralComplexComparison
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.Annihilation
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {O : Type} [CommRing O] {N b p : ℕ} [Fact p.Prime] {S : Finset (Pl K)}

theorem exists_wt {a : (K →+* ℂ) → Fin (N + 1) → ℤ} (h : ∀ τ, Antitone (a τ)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ (GLq K (N + 1)) W), ArtinGalois.RCt.IsWt a ρ := by
  choose d ξ hw using fun τ => exists_highestWeight_rep (h τ)
  obtain ⟨l, e⟩ : ∃ l : ArtinGalois.RCt.WeightWithModels K (N + 1), l.a = a := ⟨⟨a, h, _, _, _, _, fun _ => hw _, fun _ => hw _⟩, rfl⟩
  refine ⟨l.δ → ℂ, inferInstance, inferInstance,
    MonoidHom.comp Matrix.toLinAlgEquiv'.toMonoidHom ⟨⟨fun γ => Matrix.of (l.ent fun i => γ.map (AutomorphicRepresentationsGL.coE i)), ?_⟩, fun γ δ => ?_⟩, l, .refl _ _, e, fun _ _ _ => rfl⟩
  · ext x y
    simp [ArtinGalois.RCt.WeightWithModels.ent, Matrix.one_apply, ← ite_and, Finset.prod_boole, funext_iff, Prod.ext_iff, and_comm]
  · ext x y
    simp only [ArtinGalois.RCt.WeightWithModels.ent, Matrix.of_apply, map_mul, Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Fintype.prod_sum, ← Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by ring

theorem coefficientHypothesis_restrict {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module O V] {U J L D U' J' L' D' : Subgroup G} {σ : Representation O J V}
    {h1 h2 lam v ell} (hV : SchwartzLifting.IwahoriModuleHypotheses p U J L D σ h1 h2 lam v ell) (lJ : J' ≤ J) (lD : D' ≤ D) (k1 : L' ≤ J') (k2 : D' ≤ J')
    (lo : ∀ j : J, j.1 ∈ L' → ∃ a : J, σ a = σ j ∧ a.1 ∈ L) (up : ∀ j : J, j.1 ∈ U' → ∃ a : J, σ a = σ j ∧ a.1 ∈ U) :
    SchwartzLifting.IwahoriModuleHypotheses p U' J' L' D' (σ.comp (Subgroup.inclusion lJ)) k1 k2 (lam.comp (Subgroup.inclusion lD)) v ell := by
  refine ⟨fun n => (hV.cont n).preimage (continuous_inclusion lJ), fun j => ?_, fun j m => ?_, hV.functional_apply_eq_one, fun a => hV.vector_character ⟨a, lD a.2⟩, fun a => hV.functional_character ⟨a, lD a.2⟩⟩
  · obtain ⟨a, e, m⟩ := lo ⟨j, lJ (k1 j.2)⟩ j.2
    exact congr($e v).symm.trans (hV.vectorFixed ⟨a, m⟩)
  · obtain ⟨a, e, m⟩ := up ⟨j, lJ j.2⟩ m
    exact congr(ell ∘ₗ $e).symm.trans (hV.functional_invariant a m)

theorem link_res {V W : Type} [AddCommGroup V] [Module O V] [AddCommGroup W] [Module ℂ W] {J J' : Subgroup (GLa K N)} {σ : Representation O J V}
    {ρ : Representation ℂ (GLq K N) W} {ι σℂ B} (h : IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B) (le : J' ≤ J) : IntegralWeightHeckeData.IsContragredientLattice p ι (σ.comp (Subgroup.inclusion le)) ρ σℂ B :=
  ⟨h.1, h.2, h.3, h.4, fun j => h.5 ⟨j, le j.2⟩⟩

theorem match_res {D D' : Subgroup (GLa K N)} {lam : D →* Oˣ} {ι k ext} (h : IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext) (le : D' ≤ D) :
    IntegralWeightHeckeData.BorelWeilMatchWeights ι (lam.comp (Subgroup.inclusion le)) k ext := fun a => h ⟨a, le a.2⟩

abbrev Wild (p : ℕ) (w : Pl K) : Prop := (p : 𝓞 K) ∈ w.asIdeal

theorem mem_Up_iff_isUnipotentAboveP (g : GLa K N) : g ∈ Up N (Wild p) ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g := by simp only [Up, mem_split, mem_upperUnipotent_iff₂]; rfl

theorem mem_Lo_iff_isJm (g : GLa K N) : g ∈ Lo N b (Wild p) ↔ GLIwahoriLevelData.IsLowerUnipotentCongruence p (b + 1) g :=
  mem_split.trans (forall_congr' fun w => and_congr (imp_congr_right fun h => by rw [Subgroup.mem_inf, mem_principalCongruenceSubgroup_iff₃, residueChar_eq_of_mem h]; exact and_assoc) .rfl)

theorem mem_diagonalLevelFactor_wild_iff (g : GLa K N) : g ∈ DiagonalLevelFactor N b S (Wild p) ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p (b + 1) (lev N b S) g := by
  refine mem_split.trans (forall_congr' fun w => and_congr (imp_congr_right fun h => ?_) .rfl)
  rw [Subgroup.mem_inf, mem_principalCongruenceSubgroup_iff₃, residueChar_eq_of_mem h, mem_diag]
  refine and_congr_right fun d => ⟨fun h => h.entry, fun h i j => ?_⟩
  split_ifs with e
  exacts [e ▸ h i, ⟨0, zero_mem _, by rw [d e, mul_zero, add_zero]⟩]

variable (le : ∀ w, Wild p w → w ∈ S)
include le

theorem isJ (g : GLa K N) : g ∈ Lev N b S ↔ GLIwahoriLevelData.IsInCongruenceLevel p (b + 1) (lev N b S) g := by
  have on {w} (h : Wild p w) : localComponentGL w g ∈ lev N b S w ↔ ArtinAllFieldsLemmas.TriangularLevelData.IsCongruentOneModPrimePower p (b + 1) w (localComponentGL w g).1 := by rw [lev_on (le w h), mem_principalCongruenceSubgroup_iff₃, residueChar_eq_of_mem h]
  exact mem_Lev.trans (forall_congr' fun w => ⟨fun m => ⟨fun h => (on h).1 m, fun _ => m⟩, fun m => (em _).elim (fun h => (on h).2 (m.1 h)) m.2⟩)

variable {ι : O →+* ℂ} (inj : Function.Injective ι) {k : (K →+* ℂ) → Fin N → ℤ} {ext : (K →+* ℂ) → Σ w : Pl K, Fv K w →+* ℂ} (e1 : ∀ τ, Wild p (ext τ).1)
  (e3 : ∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers K, ∃ o, ι o = (ext τ).2 y)
include inj e1 e3

omit le in
theorem exists_lam : ∃ lam : DiagonalLevelFactor N b S (Wild p) →* Oˣ, IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext := by
  have ex (τ j) : ∃ φ : DiagonalLevelFactor N b S (Wild p) →* O, ∀ t, ι (φ t) = (ext τ).2 ((localComponentGL (ext τ).1 t.1).1 j j) := by
    have m (t : DiagonalLevelFactor N b S (Wild p)) := ((mem_diagonalLevelFactor_wild_iff _).1 t.2 _).1 (e1 τ)
    choose φ h using fun t : DiagonalLevelFactor N b S (Wild p) => e3 τ ((localComponentGL (ext τ).1 t.1).1 j j) (by
      obtain ⟨y, hy, e⟩ := (m t).2 j
      rw [e]; exact add_mem (one_mem _) (mul_mem (pow_mem (natCast_mem ..) _) hy))
    refine ⟨⟨⟨φ, inj (by simp [h])⟩, fun s t => inj ?_⟩, h⟩
    simp only [map_mul, h, Subgroup.coe_mul, Units.val_mul]
    rw [tri_mul_diag (fun _ _ lt => (m s).1 lt.ne') fun _ _ lt => (m t).1 lt.ne', map_mul]
  choose φ h using ex
  have zp (u : Oˣ) (n : ℤ) : ι (u ^ n).1 = ι u ^ n := (ι.toMonoidHom.comp (Units.coeHom O)).map_zpow u n
  exact ⟨∏ τ, ∏ j : Fin N, (φ τ j.rev).toHomUnits ^ (-(j : ℤ) - k τ j), fun t => by simp [zp, h]⟩

theorem exists_coefficientHypothesis [IsTotallyComplex K] [IsDomain O] [Algebra ℤ_[p] O] (pos : 0 < N) (anti : ∀ τ, StrictAnti (k τ))
    (e2 : ∀ τ x, (ext τ).2 (algebraMap K _ x) = τ x) {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GLq K N) W} (wt : ArtinGalois.RCt.IsWt (IntegralWeightHeckeData.wtW k) ρ) :
    ∀ᶠ b in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (σ : Representation O (Lev N b S) V), ∃ lam v ell σℂ B, Module.Free O V ∧ Module.Finite O V ∧
      SchwartzLifting.IwahoriModuleHypotheses p (Up N (· ∈ S)) _ (Lo N b (· ∈ S)) (DiagonalLevelFactor N b S (· ∈ S)) σ (Lo_le fun _ => id) (Di_le_Lev fun _ => id) lam v ell ∧ IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B ∧
      IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext := by
  obtain ⟨S₀, h₀⟩ : ∃ S₀ : Finset (Pl K), ∀ w, w ∈ S₀ ↔ Wild p w := ⟨S.filter (Wild p), by simpa using le⟩
  have le₀ (w) := (h₀ w).2
  obtain ⟨b₀, H⟩ := p2LinkH2_holds borelWeil K N pos p (lev N 0 S₀) isLev O ι inj k anti ext e1 e2 e3 W ρ wt
  filter_upwards [eventually_ge_atTop b₀] with b lb
  obtain ⟨lam, hl⟩ := exists_lam (b := b) (S := S₀) (k := k) inj e1 e3
  have same (g : GLa K N) {Q : Pl K → Prop} :
      (∀ w, Q w ∧ (¬ Wild p w → localComponentGL w g ∈ lev N b S₀ w)) ↔ ∀ w, Q w ∧ (¬ Wild p w → localComponentGL w g ∈ lev N 0 S₀ w) := by simp +contextual only [← h₀, lev, if_false]
  obtain ⟨V, _, _, σ, v, ell, σℂ, B, fr, fin, hV, hB⟩ := H (b + 1) (by omega) _ _ _ _ (Di_le_Lev le₀) (Lo_le le₀) mem_Up_iff_isUnipotentAboveP (fun g => (mem_diagonalLevelFactor_wild_iff g).trans (same g))
    (fun g => (isJ le₀ g).trans (same g)) mem_Lo_iff_isJm lam hl
  have lJ : Lev N b S ≤ Lev N b S₀ := iInf_mono fun w => Subgroup.comap_mono (by
    by_cases h : w ∈ S₀
    · rw [lev_on h, lev_on (le w ((h₀ w).1 h))]
    · rw [lev_off h, ← integralGL_eq_maxCompact]; exact (isLev.1 w).2)
  have lD : DiagonalLevelFactor N b S (· ∈ S) ≤ DiagonalLevelFactor N b S₀ (Wild p) := fun _ m => mem_split.2 fun w =>
    ⟨fun k => (mem_split.1 m w).1 (le w k), fun _ => mem_Lev.1 (lJ (Di_le_Lev (fun _ => id) m)) w⟩
  have part {H} (j : Lev N b S₀) (m : j.1 ∈ split N (· ∈ S) H fun _ => ⊥) : ∃ a : Lev N b S₀, σ a = σ j ∧ a.1 ∈ split N (Wild p) H fun _ => ⊥ := by
    obtain ⟨a, a1, a2⟩ := ArtinAllFieldsLemmas.TriangularLevelData.glue S₀ (localComponentGL · j.1)
    simp only [h₀] at a1 a2
    obtain ⟨a, rfl⟩ : ∃ x : Lev N b S₀, x.1 = a := ⟨⟨a, mem_Lev.2 fun w => by
      by_cases h : Wild p w
      · rw [a1 w h]; exact mem_Lev.1 j.2 w
      · rw [a2 w h]; exact one_mem _⟩, rfl⟩
    refine ⟨a, ?_, mem_split.2 fun w => ⟨fun h => by rw [a1 w h]; exact (mem_split.1 m w).1 (le w h), a2 w⟩⟩
    rw [← mul_inv_cancel_left j a, map_mul, ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation.contragredientLattice_act_eq_one inj hB (j⁻¹ * a) fun w h => by simp [a1 w h], mul_one]
  exact ⟨V, _, _, _, _, v, ell, σℂ, B, fr, fin, coefficientHypothesis_restrict hV lJ lD (Lo_le fun _ => id) (Di_le_Lev fun _ => id) (U' := Up N (· ∈ S)) (by rw [Lo, Lo]; exact part)
    (by rw [Up, Up]; exact part), link_res hB lJ, match_res hl lD⟩

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
