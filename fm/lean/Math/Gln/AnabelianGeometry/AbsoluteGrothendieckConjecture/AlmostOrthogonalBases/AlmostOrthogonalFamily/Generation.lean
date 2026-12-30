import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Eigenvalue.MeansOfTwists

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (N : leafBundle S L Y)

theorem zero_mem_subbundleTowerSections {n : ℕ} {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)} :
    (0 : Fin N.B.n → S.Ainf) ∈ subbundleTowerSections N n E :=
  ⟨fun _ => Subring.zero_mem _, Matrix.mulVec_zero _⟩

theorem add_mem_subbundleTowerSections {n : ℕ} {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    {u v : Fin N.B.n → S.Ainf} (hu : u ∈ subbundleTowerSections N n E) (hv : v ∈ subbundleTowerSections N n E) :
    u + v ∈ subbundleTowerSections N n E :=
  ⟨fun i => Subring.add_mem _ (hu.1 i) (hv.1 i), by rw [Matrix.mulVec_add, hu.2, hv.2]⟩

theorem smul_mem_subbundleTowerSections {n : ℕ} {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    {c : S.Ainf} (hc : c ∈ S.A n ⊤) {v : Fin N.B.n → S.Ainf} (hv : v ∈ subbundleTowerSections N n E) :
    c • v ∈ subbundleTowerSections N n E := by
  refine ⟨fun i => ?_, by rw [Matrix.mulVec_smul, hv.2]⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Subring.mul_mem _ hc (hv.1 i)

theorem sum_mem_subbundleTowerSections {n : ℕ} {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    {ι : Type*} (s : Finset ι) (f : ι → Fin N.B.n → S.Ainf) (hf : ∀ i ∈ s, f i ∈ subbundleTowerSections N n E) :
    ∑ i ∈ s, f i ∈ subbundleTowerSections N n E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_subbundleTowerSections N
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_mem_subbundleTowerSections N (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem mulVec_idempotent_mem_subbundleTowerSections {n : ℕ} (hn : L.n0 ≤ n)
    {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hEE : E * E = E)
    {v : Fin N.B.n → S.Ainf} (hv : ∀ i, v i ∈ S.A n ⊤) :
    (E.map (Y.jt n)).mulVec v ∈ subbundleTowerSections N n E := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Y.levelRestriction_mem₂ n hn _ (hE i j)) (hv j)
  · rw [Matrix.mulVec_mulVec, map_jt_mul_map_jt N n hn E E hE hE, hEE]

theorem mem_subbundleTowerSections_of_mul_eq {n : ℕ} (hn : L.n0 ≤ n)
    {E F : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hF : ∀ i j, F i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (hFE : F * E = E) {u : Fin N.B.n → S.Ainf} (hu : u ∈ subbundleTowerSections N n E) :
    u ∈ subbundleTowerSections N n F := by
  refine ⟨hu.1, ?_⟩
  conv_lhs => rw [← hu.2]
  rw [Matrix.mulVec_mulVec, map_jt_mul_map_jt N n hn F E hF hE, hFE, hu.2]

theorem sum_map_mulVec_eq_map_sum_mulVec {n : ℕ} (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι)
    (E : ι → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ x ∈ s, ∀ i j, E x i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (v : Fin N.B.n → S.Ainf) :
    ∑ x ∈ s, ((E x).map (Y.jt n)).mulVec v = ((∑ x ∈ s, E x).map (Y.jt n)).mulVec v := by
  funext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jt_map_sum n hn s (fun x => E x i j) fun x hx => hE x hx i j, Finset.sum_mul]

theorem subbundleTowerSections_generated_by_image {n : ℕ} (hn : L.n0 ≤ n)
    {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hEE : E * E = E)
    (heE : N.B.e (Y.rho n) * E = E) {k : ℕ}
    (ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hws : ∀ j, ws j ∈ subbundleSections N E (Y.rho n))
    (hgen : ∀ w ∈ subbundleSections N E (Y.rho n), ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) ∧ w = ∑ j, f j • ws j) :
    ∀ u ∈ subbundleTowerSections N n E, ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
      u = ∑ j, g j • (fun i => Y.jt n (ws j i)) := by
  intro u hu
  have hcol : ∀ i, (fun a => E a i) ∈ subbundleSections N E (Y.rho n) := by
    intro i
    refine ⟨⟨fun a => hE a i, ?_⟩, ?_⟩
    · funext a
      have h := congrFun (congrFun heE a) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    · funext a
      have h := congrFun (congrFun hEE a) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  choose f hf hfe using fun i => hgen _ (hcol i)
  refine ⟨fun j => ∑ i, u i * Y.jt n (f i j), fun j => ?_, ?_⟩
  · exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hu.1 i) (Y.levelRestriction_mem₂ n hn _ (hf i j))
  · have hwsm : ∀ j a, ws j a ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun j a => (hws j).1.1 a
    have hentry : ∀ a i, Y.jt n (E a i) = ∑ j, Y.jt n (f i j) * Y.jt n (ws j a) := by
      intro a i
      have h := congrFun (hfe i) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h, jt_map_sum n hn _ _ fun j _ => Subring.mul_mem _ (hf i j) (hwsm j a)]
      exact Finset.sum_congr rfl fun j _ => Y.jt_mul n hn _ (hf i j) _ (hwsm j a)
    funext a
    conv_lhs => rw [← hu.2]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hentry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

theorem sub_self_mem_leafClassLattice (x : Cp) : x - x ∈ leafClassLattice S := by
  rw [sub_self]
  exact ⟨0, (S.lat 0).zero_mem, by simp [W4Base.be]⟩

theorem C3gen_proof : eigenvectorGeneration := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y N XX E mx hLC
  obtain ⟨-, -, -, hEx, -, hsumE, h1, -, -⟩ := hLC
  refine ⟨L.n0, fun n hn naA hNa => ?_⟩
  have hr := Y.rho_mem n
  have hent : ∀ x ∈ XX, ∀ i j, E x (Y.rho n) i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    fun x hx => (hEx _ hr x hx).1
  refine ⟨fun v hv => ⟨fun x hx => mulVec_idempotent_mem_subbundleTowerSections N hn (hent x hx) (hEx _ hr x hx).2.1 hv.1, ?_⟩,
    fun x hx => ?_⟩
  · rw [sum_map_mulVec_eq_map_sum_mulVec N hn XX (fun x => E x (Y.rho n)) hent v, hsumE _ hr, hv.2]
  · obtain ⟨hE, hEE, heE, -, -, -, -⟩ := hEx _ hr x hx
    have he : ∀ i j, N.B.e (Y.rho n) i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      fun i j => N.B.e_mem _ hr i j
    have hsub : ∀ u ∈ subbundleTowerSections N n (E x (Y.rho n)), u ∈ subbundleTowerSections N n (N.B.e (Y.rho n)) :=
      fun u hu => mem_subbundleTowerSections_of_mul_eq N hn hE he heE hu
    obtain ⟨k, ws, hws, hgen⟩ := h1 x hx x (sub_self_mem_leafClassLattice x) _ hr
    have hjtMemSections : ∀ j, (fun i => Y.jt n (ws j i)) ∈ subbundleTowerSections N n (E x (Y.rho n)) := fun j =>
      ⟨fun i => Y.levelRestriction_mem₂ n hn _ ((hws j).1.1.1 i),
        map_jt_mulVec_eq_of_fixed N n hn _ hE _ (hws j).1.1.1 (hws j).1.2⟩
    have hnaws : ∀ j, naA (fun i => Y.jt n (ws j i)) =
        S.mono 0 (MvPowerSeries.C x) • (fun i => Y.jt n (ws j i)) := by
      intro j
      rw [hNa.2.2 _ (hws j).1.1, (hws j).2]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Y.jt_mul n hn _ (MvPowerSeries.isRestricted_C _ _) _ ((hws j).1.1.1 i), Y.jt_C n hn]
    have hgA := subbundleTowerSections_generated_by_image N hn hE hEE heE ws (fun j => (hws j).1) hgen
    refine ⟨fun u hu => ⟨hsub u hu, ?_⟩, k, fun i => fun j => Y.jt n (ws i j),
      fun j => ⟨hjtMemSections j, hnaws j⟩, hgA⟩
    obtain ⟨g, hg, rfl⟩ := hgA u hu
    rw [map_sum]
    refine sum_mem_subbundleTowerSections N _ _ fun j _ => ?_
    rw [hNa.2.1 _ (hg j) _ (hsub _ (hjtMemSections j)), hnaws j]
    exact add_mem_subbundleTowerSections N (smul_mem_subbundleTowerSections N (dA_mem_A n n (hg j)) (hjtMemSections j))
      (smul_mem_subbundleTowerSections N (hg j) (smul_mem_subbundleTowerSections N (AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters.mono_zero_C_mem_A₂ S n x) (hjtMemSections j)))

end

end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
