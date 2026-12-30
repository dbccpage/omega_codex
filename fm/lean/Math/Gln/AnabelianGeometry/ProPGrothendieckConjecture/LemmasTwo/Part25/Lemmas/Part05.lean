import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Projection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CurveGroupAction

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V V₁ : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V₁] [Module ℚ_[p] V₁] {H : Type} [AddCommGroup H] [Module ℂ_[p] H]
  {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
theorem eq_top_of_stable_of_min_dim [FiniteDimensional ℚ_[p] V] {D : End ℚ_[p] V} (h : aeval D (cyclotomic (p ^ (m + 1)) ℤ) = 0) (fr : finrank ℚ_[p] V ≤ p ^ m * (p - 1)) {W : Submodule ℚ_[p] V}
    (st : ∀ x ∈ W, D x ∈ W) (n0 : W ≠ ⊥) : W = ⊤ := by
  have : NeZero (p ^ (m + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ (m + 1))
  have ir : Irreducible (cyclotomic (p ^ (m + 1)) ℚ_[p]) := by
    rw [← ProPGrothendieck.SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic (Nat.le_add_left 1 m) hζ]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ)
  have := Submodule.nontrivial_iff_ne_bot.2 n0
  have pw : ∀ (n : ℕ) (x : W), (((D.restrict st) ^ n) x).1 = (D ^ n) x.1 := fun n => by
    induction n with
    | zero => simp
    | succ n e => intro x; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, e]; rfl
  have tr : ∀ (q : ℚ_[p][X]) (x : W), (aeval (D.restrict st) q x).1 = aeval D q x.1 := fun q x => by
    induction q using Polynomial.induction_on' with
    | add a b e e' => simp [e, e']
    | monomial n c => simp [aeval_monomial, pw]
  have z : aeval (D.restrict st) (cyclotomic (p ^ (m + 1)) ℚ_[p]) = 0 := LinearMap.ext fun x => Subtype.ext (by
    rw [tr, ← map_cyclotomic _ (algebraMap ℤ ℚ_[p]), aeval_map_algebraMap, h]; rfl)
  have e := minpoly.eq_of_irreducible_of_monic ir z (cyclotomic.monic _ _)
  have le := natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly (D.restrict st)) (LinearMap.charpoly_monic _).ne_zero
  rw [← e, natDegree_cyclotomic, LinearMap.charpoly_natDegree, Nat.totient_prime_pow_succ Fact.out] at le
  exact Submodule.eq_top_of_finrank_eq (le_antisymm W.finrank_le (fr.trans le))
theorem image_eq_zero_of_mem_other_images {Γ G : Type} [AddCommGroup G] [Module ℚ_[p] G] {g : Γ → End ℚ_[p] V} {g₁ : Γ → End ℚ_[p] V₁} {R : Γ → End ℚ_[p] G}
    (h : ∀ n (W : Submodule ℚ_[p] ((Fin n → V₁) × V)), (∀ w ∈ W, ∀ γ, (g₁ γ ∘ w.1, g γ w.2) ∈ W) → ∀ w ∈ W, (0, w.2) ∈ W) {b : V →ₗ[ℚ_[p]] G} (hb : ∀ γ v, b (g γ v) = R γ (b v)) {v}
    (o : b v ∈ Submodule.span ℚ_[p] {x | ∃ ψ : V₁ →ₗ[ℚ_[p]] G, (∀ γ v, ψ (g₁ γ v) = R γ (ψ v)) ∧ ∃ v, ψ v = x}) : b v = 0 := by
  obtain ⟨n, c, x, e⟩ := Submodule.mem_span_set'.1 o
  choose ψ eψ z hz using fun i => (x i).2
  have := h n (LinearMap.eqLocus ((∑ i, ψ i ∘ₗ LinearMap.proj i) ∘ₗ .fst _ _ _) (b ∘ₗ .snd _ _ _)) (fun w a γ => by
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, Function.comp_apply, eψ, hb] at a ⊢
    rw [← a, map_sum]) (fun i => c i • z i, v) (by simpa [hz] using e)
  simpa [eq_comm] using this
set_option maxHeartbeats 800000 in
theorem exists_coordinate_on_line [IsAlgClosed F] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} (cc : IsCyclicCoveringOfLine y π d m) (nw : IsNewPartAction d m ι g) {θ : ℂ_[p]} {τ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p fun _ : Fin 1 => (Qb p)⟮u, y⟯)}
    {l : CurveHomProduct p fun _ : Fin 1 => (Qb p)⟮u, y⟯} (hθ : IsPrimitiveRoot θ (p ^ (m + 1))) (l0 : l ≠ 0) (eg : (τ d).eigenspace θ = ℂ_[p] ∙ l)
    (sy : ∀ γ, IsCurvePermutingAction (fun _ : Fin 1 => (Qb p)⟮u, y⟯) (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ)) :
    (l 0).1 ≠ 0 ∧ finrank ℚ_[p] V ≤ p ^ m * (p - 1) ∧ ∃ c : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p], (∀ v, c v • (l 0).1 = fun x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) ∧
      (∃ v, c v ≠ 0) ∧ ∀ γ, ∃ μ : ℂ_[p], τ γ l = μ • l ∧ ∀ v, c (g γ v) = c v * μ := by
  have ex : ∀ a b : CurveHomProduct p fun _ : Fin 1 => (Qb p)⟮u, y⟯, (a 0).1 = (b 0).1 → a = b := fun a b e => funext fun i => Subtype.ext (by rwa [Subsingleton.elim i 0])
  have L0 : (l 0).1 ≠ 0 := fun e => l0 (ex _ _ e)
  have inj := smul_left_injective ℂ_[p] L0
  have pr := fun (γ : GaloisGroupOverLine k u) z => ((sy γ 0).2.1 z).2
  have mv : ∀ (γ : GaloisGroupOverLine k u) w, CarriesFunctionTo γ (w 0).1 (τ γ w 0).1 := fun γ w a b o => (sy γ 0).2.2 w a b o
  obtain ⟨-, -, cm, hv⟩ := v1_of completeCurveMapsFreeValues_holds p F k u y π d m V ι g cc nw
  refine (hv θ hθ (ℂ_[p] ∙ (l 0).1) _ (fun l' => ⟨fun o => ?_, fun ⟨a, b⟩ => ?_⟩) fun _ _ => rfl).elim fun sp fr => ?_
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 o
    have := mv d (a • l)
    rw [End.mem_eigenspace_iff.1 (eg.ge (Submodule.mem_span_singleton.2 ⟨a, rfl⟩))] at this
    exact ⟨hc_mem.1 ((a • l) 0).2, this⟩
  · obtain ⟨h, e⟩ := Submodule.mem_span_singleton.1 (eg.le (End.mem_eigenspace_iff.2 (ex (τ d fun _ => ⟨l', Submodule.subset_span a⟩) _ (j1_mv d.toRingEquiv (pr d) (mv d _) b))))
    exact Submodule.mem_span_singleton.2 ⟨h, congrArg (fun w => (w 0).1) e⟩
  rw [finrank_span_singleton L0, one_mul] at fr
  choose c hc using fun v => Submodule.mem_span_singleton.1 (sp.ge (Submodule.subset_span ⟨v, rfl⟩))
  obtain ⟨v₀, h₀⟩ : ∃ v, c v ≠ 0 := by
    by_contra! n
    refine L0 (Submodule.span_singleton_eq_bot.1 (sp.trans (Submodule.span_eq_bot.2 ?_)))
    rintro _ ⟨v, rfl⟩
    exact (hc v).symm.trans (by rw [n, zero_smul])
  have eq : ∀ γ v, c v • τ γ l = c (g γ v) • l := fun γ v => by
    rw [← map_smul]
    refine ex _ _ (j1_mv γ.toRingEquiv (pr γ) (mv γ _) fun a b o => ?_)
    refine (congrFun (hc _) b).trans (Eq.trans ?_ (congrFun (hc _) a).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nw.2.1 γ (g (d ^ i) v) a b o, map_pow, ← End.mul_apply, ← ((cm γ).pow_right i).eq, End.mul_apply]
  refine ⟨L0, fr.le, ⟨⟨c, fun a b => inj ?_⟩, fun t a => inj ?_⟩, hc, ⟨v₀, h₀⟩, fun γ => ?_⟩
  · show c _ • _ = (c a + c b) • _
    rw [add_smul, hc, hc, hc]; funext; simp [add_smul, Finset.sum_add_distrib]
  · show c (t • a) • _ = (_ • c a) • _
    rw [smul_assoc, hc, hc, algebraMap_smul]; funext; simp [Finset.smul_sum, mul_smul]
  have e : τ γ l = ((c v₀)⁻¹ * c (g γ v₀)) • l := by rw [mul_smul, ← eq, inv_smul_smul₀ h₀]
  refine ⟨_, e, fun v => smul_left_injective ℂ_[p] l0 ?_⟩
  show c _ • l = (c v * _) • l
  rw [← eq, mul_smul, ← e]
variable [IsAlgClosed Ω'] {P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H} {B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C)} {g : GaloisGroupOverLine k u → End ℚ_[p] V}
  {σ : GaloisGroupOverLine k u →* Equiv.Perm (Fin r)} {a : GaloisGroupOverLine k u → Fin r → RingAut Ω'} {ρ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p C)}
theorem equivariant_of_fixing_pair (h1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (h2 : ∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
    (ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v))) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) : ∃ (J : Finset F) (J' : Finset Ω'), ∀ (γ : GaloisGroupOverLine k u) (s' : ConstantPreservingAutomorphisms (Qb p) Ω'),
    ⇑s'.1.2 = π γ → (∀ z ∈ J, γ z = z) → (∀ z ∈ J', s'.1.1 z = z) → ∀ v i, ψ (g γ v) i = ac p s' (ψ v i) := by
  have cv := fun i => (h1 i).1
  choose t ht using fun i => (cv i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in nhds 1, σ e i = i ∧ a e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, (a 1 i).injective (by simpa using (((h1 i).2 z m).2 1 1).symm)⟩
  obtain ⟨J, hJ⟩ := exists_finset_fixing_subset_of_mem_nhds (s := {e | ∀ i, σ e i = i ∧ ∀ z ∈ t i, a e i z = z}) (eventually_all.2 fun i => ((o i 0 (zero_mem _)).mono fun _ h => h.1).and
    ((eventually_all_finset _).2 fun z m => (o i z (ht i ▸ subset_adjoin _ _ m)).mono fun _ h => h.2))
  refine ⟨J, Finset.univ.biUnion t, fun γ s' e a1 a2 v i => ?_⟩
  have n := hJ γ a1
  refine congrFun (linearFormOfValuesSpan_apply_comm (A := LinearMap.pi fun i => ac p s' ∘ₗ LinearMap.proj i) (fun f T m v => funext fun i => ?_) m v) i
  have := linearFormGerms_symmetry_apply completeCurveMapsFreeValues_holds ge_holds cv (h2 γ) (b := ⟨(a γ i, (π γ).toRingEquiv), (h2 γ i).1⟩) rfl f (T (P v))
  rw [ev γ T m, (congrArg _ (n i).1.symm).trans this]
  refine germ_action_eq_of_agree ge_holds (cv i) (fun z m => ringAut_eq_of_mem_adjoin (k' := Qb p) _ _ (t i) (fun z m => ((n i).2 z m).trans (a2 z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)).symm) (fun c => ?_) z (ht i ▸ m)) (linearFormGerms_mem_germSpanOfClasses completeCurveMapsFreeValues_holds cv _ _ _)
  rw [s'.2 c, e]
  exact (h2 γ i).1 c
theorem tg_of_projector_onto_ranges (h1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (h2 : ∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
    (ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v))) {θ : ℂ_[p]} (hd : ∀ v, P (g d v) = θ • P v) {ε : End ℂ_[p] (CurveHomProduct p C)} (h5 : ε ≠ 0)
    {A} (mA : j1M id A) (a1 : ∀ ψ ∈ linearFormOfValuesSpan P B, ∀ v, ψ v = A (ψ v)) (a2 : ∀ f w, A (linearFormGerms C f w) ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range) : S.InertiaActsByCorrespondences₂ π d g (linearFormOfValuesSpan P B) := by
  have cv := fun i => (h1 i).1
  have rb := completeCurveMapsFreeValues_holds
  have ge := ge_holds
  refine ⟨?_, fun ψ m => ⟨comp_mem_linearFormOfValuesSpan hd m, equivariant_of_fixing_pair h1 h2 ev m⟩, fun X cx γ _ => ?_⟩
  · obtain ⟨i₀⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => h5 (LinearMap.ext fun _ => funext isEmptyElim)
    choose t ht using fun i => (cv i).1
    have cx := (AbsoluteGenusZero.N.liftingStatement_holds p Ω' _ (cv i₀)).2.1 (Finset.univ.biUnion t)
    exact ⟨_, cx, fun ψ m v i => j1_le ge (cv i) cx (le_sup_of_le_right (ht i ▸ adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))))) (linearFormOfValuesSpan_apply_mem_germSpan rb cv m v i)⟩
  choose E e1 e2 e3 using fun i => averagingOperatorExists_of_germsNatural ge p Ω' _ (cv i) X cx
  obtain ⟨R, mR, eR⟩ := actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ) (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), (h2 γ i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨M, m1, m2⟩ := (mA.mul mR).mul (matrix_entries_pi_comp_proj id e1)
  refine ⟨fun i j => ⟨M i j, m1 i j⟩, fun ψ m v i => ?_, fun x hx j => ?_⟩
  · rw [← m2, a1 ψ m, linearFormOfValuesSpan_apply_comm (A := R) (fun f T m v => by rw [ev γ T m, eR]) m]
    exact congrArg (fun x => A (R x) i) (funext fun j => (e3 j _ (linearFormOfValuesSpan_apply_mem_germSpan rb cv m v j)).symm)
  · obtain ⟨w, hw⟩ := exists_linearFormGerms_eq_smul cv (x := fun i => E i ((Pi.single j x : Fin r → _) i)) fun i => e2 i _ (by
      rw [Pi.single_apply]; split_ifs; exacts [hx, zero_mem _])
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
    convert a2 f (ρ γ w) using 1
    rw [eR, hw, hf, one_smul]
    refine funext fun i => Eq.trans ?_ (m2 (Pi.single j x) i).symm
    rw [Finset.sum_eq_single j (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (by simp), Pi.single_eq_same]
end ProPGrothendieck.MotivicMarkedExtensions.S
