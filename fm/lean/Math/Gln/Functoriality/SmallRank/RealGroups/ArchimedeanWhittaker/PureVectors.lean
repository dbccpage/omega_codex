import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanOperators
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open SymplecticTransfer LocalHarmonicAnalysis
section gen
variable {H G' : Type} [Group H] [TopologicalSpace H] [Group G'] [TopologicalSpace G'] {A' : URep G'} {π : UnitaryContinuousRep H}
  {j : G' →* H}
theorem isClosed_MEv (a : A'.E) : IsClosed (MEv A' π j a : Set π.E) := by
  by_cases ha : a = 0
  · subst ha
    have : MEv A' π j 0 = ⊥ := eq_bot_iff.2 (by rintro _ ⟨T, rfl⟩; simp [homEv])
    rw [this]; exact isClosed_singleton
  · exact isClosed_intertwinerValues ha
theorem hasOrthogonalProjection_multiplicity_eval (a : A'.E) : (MEv A' π j a).HasOrthogonalProjection := by
  have := (isClosed_MEv (π := π) (j := j) a).completeSpace_coe; infer_instance
end gen
variable {H : Type} [Group H] [TopologicalSpace H] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] (p : (∀ i, G i) →* H) (E : URep H) (A : ∀ i, URep (G i))
def jj (i : ι) : G i →* H := p.comp (MonoidHom.mulSingle G i)
theorem factorEmbedding_apply₂ (i : ι) (g : G i) : jj p i g = p (Pi.mulSingle i g) := rfl
variable {p}
theorem cm {k} {h : ∀ i, G i} (hk : h k = 1) (g : G k) : p h * jj p k g = jj p k g * p h :=
  (map_mul p _ _).symm.trans ((congrArg p (mul_mulSingle_comm_of_eq_one hk g)).trans (map_mul p _ _))
theorem jj_mul_comm_of_ne {i k : ι} (hik : i ≠ k) (g : G i) (g' : G k) : jj p i g * jj p k g' = jj p k g' * jj p i g :=
  cm (h := Pi.mulSingle i g) (Pi.mulSingle_eq_of_ne (Ne.symm hik) _) g'
theorem dec (k : ι) (g : ∀ i, G i) : p g = jj p k (g k) * p (Function.update g k 1) := by
  rw [factorEmbedding_apply₂, ← map_mul]; congr 1; funext i
  by_cases e : i = k
  · subst e; simp
  · simp [e]
variable {E A}
theorem rho_jj_mem_MEv {k : ι} {b : (A k).E} {z : E.E} (hz : z ∈ MEv (A k) (ur E) (jj p k) b) (g : G k) :
    E.ρ (jj p k g) z ∈ MEv (A k) (ur E) (jj p k) ((A k).ρ g b) := by
  obtain ⟨T, rfl⟩ := hz
  exact ⟨T, show T.1 ((A k).ρ g b) = E.ρ (jj p k g) (T.1 b) from T.2 g b⟩
theorem dense1 (hp : Function.Surjective p) (k : ι) {S : Set (A k).E} (hS : Dense S)
    (h0 : BoundedIntertwiners (A k) (ur E) (jj p k) ≠ ⊥) {y : E.E} (y0 : y ≠ 0) :
    ∃ b ∈ S, b ≠ 0 ∧ y ∉ (MEv (A k) (ur E) (jj p k) b)ᗮ := by
  by_contra! hc
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 T0
  have o : ∀ T ∈ BoundedIntertwiners (A k) (ur E) (jj p k), ∀ b, ⟪T b, y⟫_ℂ = 0 := fun T hT b => by
    have e := Continuous.ext_on (f := fun b => ⟪T b, y⟫_ℂ) (g := fun _ => (0 : ℂ)) hS (by fun_prop) continuous_const
      (fun b hb => by
        by_cases b0 : b = 0
        · simp [b0]
        · exact (Submodule.mem_orthogonal _ _).1 (hc b hb b0) _ (LinearMap.mem_range.2 ⟨⟨T, hT⟩, rfl⟩))
    exact congrFun e b
  refine y0 (total E {z | ∃ b, z ∈ MEv (A k) (ur E) (jj p k) b} ?_ ⟨b, LinearMap.mem_range.2 ⟨⟨T, hT⟩, rfl⟩⟩ hb ?_)
  · rintro g z ⟨c, hz⟩
    obtain ⟨g, rfl⟩ := hp g
    refine Submodule.subset_span ⟨(A k).ρ (g k) c, ?_⟩
    rw [dec k g, (ur E).mul]
    exact rho_jj_mem_MEv (intertwinerValues_invariant_of_commute (cm (h := Function.update g k 1) (by simp)) z hz) _
  · rintro _ ⟨c, ⟨T, rfl⟩⟩
    exact o T.1 T.2 c
theorem pure (hp : Function.Surjective p) {S : ∀ k, Set (A k).E} (hS : ∀ k, Dense (S k))
    (h0 : ∀ k, BoundedIntertwiners (A k) (ur E) (jj p k) ≠ ⊥) {z : E.E} (z0 : z ≠ 0) :
    ∃ b : ∀ k, (A k).E, (∀ k, b k ∈ S k ∧ b k ≠ 0) ∧ ∃ u, u ≠ 0 ∧ (∀ k, u ∈ MEv (A k) (ur E) (jj p k) (b k)) ∧
      ⟪u, z⟫_ℂ ≠ 0 := by
  have Q : ∀ s : Finset ι, ∃ b : ∀ k, (A k).E, (∀ k ∈ s, b k ∈ S k ∧ b k ≠ 0) ∧ ∃ u, u ≠ 0 ∧
      (∀ k ∈ s, u ∈ MEv (A k) (ur E) (jj p k) (b k)) ∧
      ∀ v, (∀ k ∈ s, v ∈ MEv (A k) (ur E) (jj p k) (b k)) → ⟪v, z⟫_ℂ = ⟪v, u⟫_ℂ := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, z, z0, by simp, fun v _ => rfl⟩
    | insert k s hk ih =>
      obtain ⟨b, hb, u, u0, hu, hv⟩ := ih
      obtain ⟨c, cS, c0, hc⟩ := dense1 hp k (hS k) (h0 k) u0
      have := hasOrthogonalProjection_multiplicity_eval (π := ur E) (j := jj p k) (A' := A k) c
      replace hc := fun e => hc ((Submodule.starProjection_apply_eq_zero_iff _).1 e)
      have := fun i (b : (A i).E) => hasOrthogonalProjection_multiplicity_eval (π := ur E) (j := jj p i) (A' := A i) b
      set P := (MEv (A k) (ur E) (jj p k) c).starProjection
      refine ⟨Function.update b k c, fun i hi => ?_, P u, hc, fun i hi => ?_, fun v hv' => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using ⟨cS, c0⟩
        · have : i ≠ k := fun e => hk (e ▸ hi)
          simpa [Function.update_of_ne this] using hb i hi
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using Submodule.starProjection_apply_mem _ u
        · have ne : i ≠ k := fun e => hk (e ▸ hi)
          rw [Function.update_of_ne ne]
          exact intertwinerValues_map_mem P (fun g y => intertwinerValues_starProjection_comm (fun g' => (jj_mul_comm_of_ne ne g g')) y) u (hu i hi)
      · have vk : v ∈ MEv (A k) (ur E) (jj p k) c := by simpa using hv' k (Finset.mem_insert_self k s)
        have vs : ∀ i ∈ s, v ∈ MEv (A i) (ur E) (jj p i) (b i) := fun i hi => by
          have ne : i ≠ k := fun e => hk (e ▸ hi)
          simpa [Function.update_of_ne ne] using hv' i (Finset.mem_insert_of_mem hi)
        rw [hv v vs, ← Submodule.inner_starProjection_left_eq_right, (Submodule.starProjection_eq_self_iff).2 vk]
  obtain ⟨b, hb, u, u0, hu, hv⟩ := Q Finset.univ
  refine ⟨b, fun k => hb k (Finset.mem_univ k), u, u0, fun k => hu k (Finset.mem_univ k), ?_⟩
  rw [hv u fun k _ => hu k (Finset.mem_univ k)]
  exact inner_self_ne_zero.2 u0
theorem schur_intertwiner_mem_pure {i k : ι} (hik : i ≠ k) {T : (A k).E →L[ℂ] E.E} (hT : T ∈ BoundedIntertwiners (A k) (ur E) (jj p k)) {b : (A k).E}
    (b0 : b ≠ 0) {c : (A i).E} (hb : T b ∈ MEv (A i) (ur E) (jj p i) c) (e : (A k).E) :
    T e ∈ MEv (A i) (ur E) (jj p i) c := by
  have := hasOrthogonalProjection_multiplicity_eval (π := ur E) (j := jj p i) (A' := A i) c
  set P := (MEv (A i) (ur E) (jj p i) c).starProjection
  have hP : P ∘L T ∈ BoundedIntertwiners (A k) (ur E) (jj p k) := fun g u => by
    show P (T ((A k).ρ g u)) = E.ρ (jj p k g) (P (T u))
    rw [hT g u]; exact intertwinerValues_starProjection_comm (fun g' => (jj_mul_comm_of_ne hik g' g).symm) _
  have z := hom_zero (sub_mem hT hP) b0 (by
    simp [P, (Submodule.starProjection_eq_self_iff).2 hb])
  have : T e = P (T e) := by
    have := congrArg (fun F : (A k).E →L[ℂ] E.E => F e) z
    simpa [sub_eq_zero] using this
  rw [this]; exact Submodule.starProjection_apply_mem _ _
theorem prodF {a b : ∀ k, (A k).E} (a0 : ∀ k, a k ≠ 0) (b0 : ∀ k, b k ≠ 0) : ∀ (s : Finset ι) (u x : E.E),
    (∀ k ∈ s, u ∈ MEv (A k) (ur E) (jj p k) (b k) ∧ x ∈ MEv (A k) (ur E) (jj p k) (a k)) →
    ∃ C : ℂ, ∀ g : ∀ k, G k, ⟪u, E.ρ (p (s.piecewise g 1)) x⟫_ℂ = C * ∏ k ∈ s, ⟪b k, (A k).ρ (g k) (a k)⟫_ℂ := by
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u x _ => ⟨⟪u, x⟫_ℂ, fun g => by simp⟩
  | insert k s hk ih =>
    intro u x hux
    obtain ⟨hu, hx⟩ := hux k (Finset.mem_insert_self k s)
    obtain ⟨T, rfl⟩ := hu
    obtain ⟨S, rfl⟩ := hx
    have := (A k).nontriv
    obtain ⟨e, he⟩ := exists_norm_eq (A k).E zero_le_one
    have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
    obtain ⟨C, hC⟩ := ih (T.1 e) (S.1 e) fun i hi => by
      have ne : i ≠ k := fun h => hk (h ▸ hi)
      obtain ⟨h1, h2⟩ := hux i (Finset.mem_insert_of_mem hi)
      exact ⟨schur_intertwiner_mem_pure ne T.2 (b0 k) h1 e, schur_intertwiner_mem_pure ne S.2 (a0 k) h2 e⟩
    refine ⟨C, fun g => ?_⟩
    set h := s.piecewise g 1 with hh
    have hk1 : h k = 1 := by simp [hh, Finset.piecewise_eq_of_notMem _ _ _ hk]
    have eg : (insert k s).piecewise g 1 = Pi.mulSingle k (g k) * h := funext fun i => by
      by_cases e : i = k
      · subst e; simp [hk1]
      · simp [e, Finset.piecewise_insert_of_ne, hh]
    have hS' : (ur E).L (p h) ∘L S.1 ∈ BoundedIntertwiners (A k) (ur E) (jj p k) := fun g' u' => by
      show E.ρ (p h) (S.1 ((A k).ρ g' u')) = E.ρ (jj p k g') (E.ρ (p h) (S.1 u'))
      rw [S.2 g' u', ← (ur E).mul, ← (ur E).mul, cm hk1]
    obtain ⟨c, -, hc⟩ := hom_inner T.2 hS'
    have c1 : c = C * ∏ i ∈ s, ⟪b i, (A i).ρ (g i) (a i)⟫_ℂ := by
      have := hc e e
      rw [ee, mul_one] at this
      rw [← this, ← hC g]; rfl
    have : E.ρ (p ((insert k s).piecewise g 1)) (S.1 (a k)) = ((ur E).L (p h) ∘L S.1) ((A k).ρ (g k) (a k)) := by
      rw [eg, map_mul, ← factorEmbedding_apply₂]
      show E.ρ (jj p k (g k) * p h) (S.1 (a k)) = E.ρ (p h) (S.1 ((A k).ρ (g k) (a k)))
      rw [S.2 (g k) (a k), ← cm hk1]; exact (ur E).mul _ _ _
    show ⟪T.1 (b k), E.ρ (p ((insert k s).piecewise g 1)) (S.1 (a k))⟫_ℂ = _
    rw [this, hc, c1, Finset.prod_insert hk]; ring
theorem exists_matrixCoefficient_eq_prod (hp : Function.Surjective p) {a b : ∀ k, (A k).E} (a0 : ∀ k, a k ≠ 0) (b0 : ∀ k, b k ≠ 0) {u x : E.E}
    (hu : ∀ k, u ∈ MEv (A k) (ur E) (jj p k) (b k)) (hx : ∀ k, x ∈ MEv (A k) (ur E) (jj p k) (a k)) :
    ∃ C : ℂ, ∀ g : ∀ k, G k, ⟪u, E.ρ (p g) x⟫_ℂ = C * ∏ k, ⟪b k, (A k).ρ (g k) (a k)⟫_ℂ := by
  obtain ⟨C, hC⟩ := prodF a0 b0 Finset.univ u x fun k _ => ⟨hu k, hx k⟩
  exact ⟨C, fun g => by simpa using hC g⟩
end ArchimedeanWhittakerTheory.Coef
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {π : Cusp K (Fin m)}
theorem place {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin m) 𝕜 →* RankinSelbergTheory.ArchimedeanGL₃ K m} {p : RankinSelbergTheory.ArchimedeanGL₃ K m →* GL (Fin m) 𝕜} (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π)
    (h : D.s.re = 0) {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)} (hE : JS' E1 (tE D h) ≠ ⊥) {χ : Fin m → 𝕜 → ℂ} (qc : ∀ i, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (χ i))
    (hI : ∃ M ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK M ∧ Maps ((MonoidHom.inl _ _).comp j0) M π.1) :
    ∃ A : URep (GL (Fin m) 𝕜), BoundedIntertwiners A (ur E1) j0 ≠ ⊥ ∧ ∀ x : A.E, A.IsKFiniteVector (UnitaryMaximalCompact 𝕜 (Fin m) : Set _) x →
      ∃ f, Continuous f ∧ LocalHarmonicAnalysis.Lr.Eqv χ f ∧ ∀ y : A.E, A.IsKFiniteVector (UnitaryMaximalCompact 𝕜 (Fin m) : Set _) y →
        ∃ f₀, Continuous f₀ ∧ ∀ g, ⟪y, A.ρ g x⟫_ℂ = LocalHarmonicAnalysis.Lr.pr f₀ f g := by
  obtain ⟨M, le, gk, mp⟩ := hI
  rw [span_principalSeriesKFinite] at le
  obtain ⟨A, c, c0, hA, T, t, t0⟩ := RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_arch_unitary_hom_ne_bot_and_maps P D h gk mp
  refine ⟨A, hom_down StrongMultiplicityOne₂.flI.toGen2 hE hA, fun x hx => ?_⟩
  obtain ⟨f, hf, hTf⟩ := LocalHarmonicAnalysis.Lr.G.onto gk (irrGK_range_coefficient A ch1 c0) t t0 _ ⟨⟨x, hx⟩, rfl⟩
  refine ⟨f, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (le hf).1, (le hf).2.2, fun y hy => ?_⟩
  obtain ⟨f0, hf0, H⟩ := LocalHarmonicAnalysis.Lr.standardModule_coefficients LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv m A c χ M T c0 qc le gk t ⟨y, hy⟩
  exact ⟨f0, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (le hf0).1, H f hf ⟨x, hx⟩ hTf⟩
def sp (g : RankinSelbergTheory.ArchimedeanGL₃ K m) : ∀ i, ArchimedeanLocalGL K m i
  | .inl w => g.1 w
  | .inr w => g.2 w
theorem pS_surj : Function.Surjective (pS (K := K) (n := m)) := fun g => ⟨sp g, rfl⟩
def ArchimedeanFactorRep (AR : RP K → URep (GL (Fin m) ℝ)) (AC : CP K → URep (GL (Fin m) ℂ)) : ∀ i, URep (ArchimedeanLocalGL K m i)
  | .inl w => AR w
  | .inr w => AC w
def ArchimedeanCompactFactor : ∀ i, Set (ArchimedeanLocalGL K m i)
  | .inl _ => ((UnitaryMaximalCompact ℝ (Fin m) : Subgroup (GL (Fin m) ℝ)) : Set (GL (Fin m) ℝ))
  | .inr _ => ((UnitaryMaximalCompact ℂ (Fin m) : Subgroup (GL (Fin m) ℂ)) : Set (GL (Fin m) ℂ))
theorem jjR (w : RP K) : jj (pS (K := K) (n := m)) (.inl w) =
    (MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin m) ℝ) w) := by
  refine MonoidHom.ext fun g => Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)
  · show Pi.mulSingle (Sum.inl w) g (Sum.inl w') = (Pi.mulSingle w g : RP K → GL (Fin m) ℝ) w'
    by_cases e : w' = w
    · subst e; rw [Pi.mulSingle_eq_same]; exact (Pi.mulSingle_eq_same (M := fun _ : RP K => GL (Fin m) ℝ) w' g).symm
    · rw [Pi.mulSingle_eq_of_ne (by simpa using e)]
      exact (Pi.mulSingle_eq_of_ne (M := fun _ : RP K => GL (Fin m) ℝ) e g).symm
  · show Pi.mulSingle (Sum.inl w) g (Sum.inr w') = (1 : CP K → GL (Fin m) ℂ) w'
    rw [Pi.mulSingle_eq_of_ne (by simp)]; rfl
theorem jjC (w : CP K) : jj (pS (K := K) (n := m)) (.inr w) =
    (MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin m) ℂ) w) := by
  refine MonoidHom.ext fun g => Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)
  · show Pi.mulSingle (Sum.inr w) g (Sum.inl w') = (1 : RP K → GL (Fin m) ℝ) w'
    rw [Pi.mulSingle_eq_of_ne (by simp)]; rfl
  · show Pi.mulSingle (Sum.inr w) g (Sum.inr w') = (Pi.mulSingle w g : CP K → GL (Fin m) ℂ) w'
    by_cases e : w' = w
    · subst e; rw [Pi.mulSingle_eq_same]; exact (Pi.mulSingle_eq_same (M := fun _ : CP K => GL (Fin m) ℂ) w' g).symm
    · rw [Pi.mulSingle_eq_of_ne (by simpa using e)]
      exact (Pi.mulSingle_eq_of_ne (M := fun _ : CP K => GL (Fin m) ℂ) e g).symm
theorem coefE1 {e u l z} (hI : Ind π e u l z) (D : Dat π) (h : D.s.re = 0) {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)}
    (hE : JS' E1 (tE D h) ≠ ⊥) : ∃ (x : E1.E) (fx : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ), x ≠ 0 ∧ Sect e l (u, z) fx ∧
      ∀ z' : E1.E, z' ≠ 0 → ∃ (U : E1.E) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Continuous F₀ ∧ ⟪U, z'⟫_ℂ ≠ 0 ∧
        ∀ g, ⟪U, E1.ρ g x⟫_ℂ = ∫ k, F₀ k * fx (kI k * g) ∂μK K m := by
  choose AR hAR kR using fun w => place (plR w) D h hE (fun i => LocalHarmonicAnalysis.Lr.C.qcR _ _) (hI.1 w)
  choose AC hAC kC using fun w => place (plC w) D h hE (fun i => LocalHarmonicAnalysis.Lr.C.qcC _ _) (hI.2 w)
  have h0 : ∀ i, BoundedIntertwiners (ArchimedeanFactorRep AR AC i) (ur E1) (jj pS i) ≠ ⊥ := fun i => match i with
    | .inl w => by rw [jjR]; exact hAR w
    | .inr w => by rw [jjC]; exact hAC w
  have hS : ∀ i, Dense {b | (ArchimedeanFactorRep AR AC i).IsKFiniteVector (ArchimedeanCompactFactor i) b} := fun i => match i with
    | .inl w => WhittakerFunctionals.dense_kFinite_vectors (AR w) (UnitaryMaximalCompact ℝ (Fin m)) Loc.isCompact_unitaryMaximalCompact
    | .inr w => WhittakerFunctionals.dense_kFinite_vectors (AC w) (UnitaryMaximalCompact ℂ (Fin m)) Loc.isCompact_unitaryMaximalCompact
  have := E1.nontriv
  obtain ⟨z0, hz0⟩ := exists_ne (0 : E1.E)
  obtain ⟨a, ha, x, x0, hx, -⟩ := pure pS_surj hS h0 hz0
  choose fR hfR using fun w => kR w (a (.inl w)) (ha (.inl w)).1
  choose fC hfC using fun w => kC w (a (.inr w)) (ha (.inr w)).1
  refine ⟨x, fP fR fC, x0, sect_fP (fun w => ⟨(hfR w).1, (hfR w).2.1⟩) (fun w => ⟨(hfC w).1, (hfC w).2.1⟩),
    fun z' z0' => ?_⟩
  obtain ⟨b, hb, U, U0, hU, hUz⟩ := pure pS_surj hS h0 z0'
  choose f0R hf0R using fun w => (hfR w).2.2 (b (.inl w)) (hb (.inl w)).1
  choose f0C hf0C using fun w => (hfC w).2.2 (b (.inr w)) (hb (.inr w)).1
  obtain ⟨C, hC⟩ := exists_matrixCoefficient_eq_prod pS_surj (fun i => (ha i).2) (fun i => (hb i).2) hU hx
  refine ⟨U, fun k => C * ((∏ w, conj (f0R w (k.1 w).1)) * ∏ w, conj (f0C w (k.2 w).1)), ?_, hUz, fun g => ?_⟩
  · exact continuous_const.mul ((continuous_finsetProd _ fun w _ => Complex.continuous_conj.comp ((hf0R w).1.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)))).mul
      (continuous_finsetProd _ fun w _ => Complex.continuous_conj.comp ((hf0C w).1.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)))))
  · rw [← coef_prod]
    show ⟪U, E1.ρ (pS (sp g)) x⟫_ℂ = _
    rw [hC (sp g), Fintype.prod_sum_type]
    exact congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun w _ => (hf0R w).2 (g.1 w))
      (Finset.prod_congr rfl fun w _ => (hf0C w).2 (g.2 w)))
end ArchimedeanWhittakerTheory.Coef
end
end
