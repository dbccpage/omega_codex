import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.GoodReduction
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.Defs
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter Topology
  FastGrowingBounds ParabolicBundle
open scoped NNReal RealInnerProductSpace

noncomputable section

open PadicPoint

variable {F : Type} [Field F] [NumberField F]

namespace FiltrationCone

theorem tendsto_normalizedLogNorm :
    Tendsto (fun v : PadicPoint (𝓞 F) => v.ideal.normalizedLogNorm) (largePrimes _) atTop := by
  simp only [IsDedekindDomain.HeightOneSpectrum.normalizedLogNorm, logNorm_ideal]
  exact (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_comap)).atTop_div_const
    (mod_cast Module.finrank_pos)

instance : ((hyperfilter ℕ : Filter ℕ).curry (largePrimes (𝓞 F))).NeBot :=
  (frequently_true_iff_neBot _).1 <| (frequently_curry_iff _).2 <|
    .of_forall fun _ => .of_forall fun _ => trivial

variable (F) in
abbrev Stage : Type := ℕ × PadicPoint (𝓞 F)

variable (F) in
def stageUltrafilter : Ultrafilter (Stage F) :=
  .of ((hyperfilter ℕ : Filter ℕ).curry (largePrimes _))

theorem eventually_stageUltrafilter {P : ℕ → PadicPoint (𝓞 F) → Prop}
    (h : ∀ᶠ k in atTop, ∀ᶠ v in largePrimes _, P k v) : ∀ᶠ q :
    Stage F in stageUltrafilter F, P q.1 q.2 :=
  Ultrafilter.of_le _ (eventually_curry_iff.2 (Nat.hyperfilter_le_atTop h))

theorem eventually_le_prime (u : ℕ → ℝ) : ∀ᶠ q : Stage F in stageUltrafilter F, u q.1 ≤ q.2.p :=
  eventually_stageUltrafilter (P := fun k v => u k ≤ v.p) <| .of_forall fun k =>
    (tendsto_natCast_atTop_atTop.comp tendsto_comap).eventually_ge_atTop (u k)

theorem tendsto_fst_stageUltrafilter :
    Tendsto Prod.fst (stageUltrafilter F).toFilter (hyperfilter ℕ).toFilter :=
  tendsto_fst.mono_left ((Ultrafilter.of_le _).trans curry_le_prod)

theorem tendsto_dyadicScale_stageUltrafilter :
    Tendsto (fun q : Stage F => (dyadicScale q.1 : ℝ)) (stageUltrafilter F) atTop :=
  tendsto_dyadicScale_hyperfilter.comp tendsto_fst_stageUltrafilter

theorem tendsto_snd_stageUltrafilter :
    Tendsto Prod.snd (stageUltrafilter F).toFilter (largePrimes _) :=
  tendsto_snd.mono_left ((Ultrafilter.of_le _).trans curry_le_prod)

open AdelicModel RealFiltration ValuedModule

variable {A : FiltrationCone F} {ι : Type} [Fintype ι]

theorem eventually_eq_of_map_toResidue_eq (x y : OnePoint (𝓞 F)) :
    ∀ᶠ v : PadicPoint (𝓞 F) in largePrimes _, x.map v.toResidue = y.map v.toResidue → x = y := by
  have finite (x y : 𝓞 F) :
      ∀ᶠ v : PadicPoint (𝓞 F) in largePrimes _, v.toResidue x = v.toResidue y → x = y :=
    ((ResiduePoint.eventually_injOn_toResidue (Set.toFinite {x, y})).comap p).mono fun v apart =>
      Set.injOn_pair.1 (apart v rfl)
  cases x <;> cases y <;> simp [finite]

variable (A)

abbrev FiltrationsModP : Type 1 := ∀ q : Stage F, (A.fibre q.2).M.Filtration

abbrev residues (x : ℕ → A.M.Filtration) : A.FiltrationsModP :=
  fun q => (A.reductionAt q.2).mapFiltration (x q.1)

abbrev LimitFiltrationModP := Ultralimit (stageUltrafilter F) fun q => (A.fibre q.2).M.Filtration

def reduce (ξ : A) : A.LimitFiltrationModP :=
  ofFamily _ (A.residues ξ.out)

variable {A} {x : ℕ → A.M.Filtration} {ξ : A}

theorem represents_reduce (hx : Represents x ξ) : Represents (A.residues x) (A.reduce ξ) := by
  have bounded : IsBoundedAlong (stageUltrafilter F) (A.residues ξ.out) :=
    ξ.represents_out.bounded.imp fun _ le => by
      simpa only [Reduction.norm_mapFiltration] using tendsto_fst_stageUltrafilter.eventually le
  have near : Tendsto (fun k => dist (ξ.out k) (x k)) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ξ.represents_out.tendsto_dist hx
  exact .congr_dist ⟨bounded, rfl⟩ <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_map_le ..)
      (near.comp tendsto_fst_stageUltrafilter)

theorem reduce_symmetry_smul (g : PartitionProfile.Symmetry) (ξ) :
    A.reduce (g • ξ) = g • A.reduce ξ :=
  (represents_reduce (ξ.represents_out.group_smul g)).unique
    ((represents_reduce ξ.represents_out).group_smul g) fun _ => A.mapFiltration_symmetry_smul ..

theorem reduce_smul (g : LocalPerm) (ξ : A) : A.reduce (g • ξ) = g • A.reduce ξ :=
  reduce_symmetry_smul (.ofLocalPerm g) ξ

section Pencil

variable {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F}
  (hν : ∀ i, ν i = (node i).map (algebraMap (𝓞 F) F)) {s : 𝓞 F} (off : ↑(s : F) ∉ Set.range ν)
include hν off

omit off in
theorem exists_reduced_markedPoints :
    ∃ ν' : ∀ q : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod q.2.p)),
    ∀ᶠ q in stageUltrafilter F, ∀ i, ν' q i = (node i).map q.2.toResidue := by
  have (K : Type) [Infinite K] : Nonempty (ι ↪ K) :=
    (nonempty_embedding_nat ι).map (·.trans (Infinite.natEmbedding K))
  have apart : ∀ᶠ v : PadicPoint (𝓞 F) in largePrimes _, ∀ i j,
      (node i).map v.toResidue = (node j).map v.toResidue → node i = node j := by
    simp only [eventually_all, eventually_eq_of_map_toResidue_eq, implies_true]
  refine (Filter.skolem (P := fun (q : Stage F) (ν' : ι ↪ _) =>
    ∀ i, ν' i = (node i).map q.2.toResidue)).1 ?_
  filter_upwards [tendsto_snd_stageUltrafilter.eventually apart] with q apart
  exact ⟨⟨_, fun i j eq => ν.injective (by rw [hν, hν, apart i j eq])⟩, fun _ => rfl⟩

variable {ν' : ∀ q : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod q.2.p))}
  (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ν' q i = (node i).map q.2.toResidue)
  (ξ : ι → FiltrationUltralimit A.M)
include nodes

theorem exists_represents_reduce_harderNarasimhanFibre : ∃ y : ι → ℕ → A.M.Filtration,
    (∀ i, Represents (fun k => (dyadicScale k)⁻¹ • y i k) (ξ i)) ∧
      Represents (fun q => (dyadicScale q.1)⁻¹ •
        harderNarasimhanFibre (ν' q) (fun i => A.residues (y i) q) (q.2.toResidue s))
        (A.reduce (harderNarasimhanFibre ν ξ (s : F))) := by
  choose y R integral steps near using fun i k =>
    (dyadicScale k • (ξ i).out k).exists_hasIntegerJumps_and_stepsIn (K := A.definableLattice)
      (A.isGenerated.dense Unit) A.degree.top_mem A.bot_mem_definableSubspaces
  let D (k : ℕ) : ParabolicStructure A.M ι := ⟨ν, (y · k), _, (integral · k)⟩
  have model : IsIntegralApproximation ν ξ D :=
    ⟨fun _ => rfl, fun i => (ξ i).represents_out.inv_smul_of_dist_smul_le
      tendsto_dyadicScale_hyperfilter (.of_forall (near i))⟩
  let u (k : ℕ) := (D k).harderNarasimhanAt (s : F)
  choose C reduces using fun k =>
    exists_forall_dist_harderNarasimhanAt_le (D := D k) (steps · k) hν off
  have large (k : ℕ) : ∀ᶠ v : PadicPoint (𝓞 F) in largePrimes _,
      C k ≤ v.toResiduePoint.ideal.normalizedLogNorm :=
    tendsto_normalizedLogNorm.eventually_ge_atTop _
  have good : ∀ᶠ q in stageUltrafilter F, dist (A.residues u q)
      (harderNarasimhanFibre (ν' q) (fun i => A.residues (y i) q) (q.2.toResidue s)) ≤ 1 := by
    filter_upwards [nodes, eventually_stageUltrafilter (.of_forall large)] with q nodes large
    exact reduces q.1 _ large nodes
  have limit : Represents (A.residues fun k => (dyadicScale k)⁻¹ • u k)
      (A.reduce (harderNarasimhanFibre ν ξ (s : F))) :=
    represents_reduce (model.represents_harderNarasimhanAt (s : F))
  exact ⟨y, model.represents, limit.inv_smul_of_dist_smul_le tendsto_dyadicScale_stageUltrafilter
    (by simpa [residues, Reduction.mapFiltration_smul, NeZero.ne] using good)⟩

theorem exists_dist_reduce_harderNarasimhanFibre_le {z : ι → A.FiltrationsModP}
    {ζ : ι → A.LimitFiltrationModP} (hz : ∀ i, Represents (z i) (ζ i)) :
    ∃ τ, Represents (fun q => (dyadicScale q.1)⁻¹ • harderNarasimhanFibre (ν' q)
        (dyadicScale q.1 • z · q) (q.2.toResidue s)) τ ∧
      dist (A.reduce (harderNarasimhanFibre ν ξ (s : F))) τ ≤
        ∑ i, dist (A.reduce (ξ i)) (ζ i) := by
  obtain ⟨y, weights, fibres⟩ := exists_represents_reduce_harderNarasimhanFibre hν off nodes ξ
  let e (q : Stage F) := ∑ i, dist (A.residues (fun k => (dyadicScale k)⁻¹ • y i k) q) (z i q)
  have error : Tendsto e (stageUltrafilter F) (𝓝 _) :=
    tendsto_finsetSum .univ fun i _ => (represents_reduce (weights i)).tendsto_dist (hz i)
  let t (x : ι → A.FiltrationsModP) (q : Stage F) :=
    (dyadicScale q.1)⁻¹ • harderNarasimhanFibre (ν' q) (x · q) (q.2.toResidue s)
  let scaled (i) (q : Stage F) := dyadicScale q.1 • z i q
  have close (q) : dist (t (A.residues <| y ·) q) (t scaled q) ≤ e q := by
    grw [dist_smul_smul, dist_harderNarasimhanFibre_le]
    simp only [e, scaled, residues, Reduction.mapFiltration_smul, Finset.mul_sum, ← dist_smul_smul,
      inv_smul_smul₀ (NeZero.ne _), le_refl]
  have bounded : IsBoundedAlong (stageUltrafilter F) (t scaled) := fibres.bounded.of_dist_le
    ((error.eventually_le_const (lt_add_one _)).mono fun q => (close q).trans)
  have limit : Represents (t scaled) (ofFamily _ (t scaled)) := ⟨bounded, rfl⟩
  exact ⟨_, limit, le_of_tendsto_of_tendsto' (fibres.tendsto_dist limit) error close⟩

end Pencil

open OnePoint nonZeroDivisors in
theorem exists_smul_integer_eq [DecidableEq F] {κ : Type} [Finite κ] (x : κ → OnePoint F) :
    ∃ (γ : GL (Fin 2) F) (a : κ → 𝓞 F), ∀ i, γ • ((a i : F) : OnePoint F) = x i := by
  obtain ⟨t, off⟩ := (Set.finite_range x).exists_notMem
  obtain ⟨γ, rfl⟩ := exists_mem_SL2 F t
  choose c hc using fun i => ne_infty_iff_exists.1 fun eq => off ⟨i, inv_smul_eq_iff.1 eq⟩
  obtain ⟨N, multiples⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰ c
  choose a ha using multiples
  refine ⟨γ.mapGL F * .mkOfDetNeZero !![1, 0; 0, N.1] (by simp), a, fun i => ?_⟩
  rw [mul_smul, ← eq_inv_smul_iff, ← hc]
  simp [smul_some_eq_ite, ha, Algebra.smul_def]

theorem exists_represents_harderNarasimhanFibre {ν : ι ↪ OnePoint F} {s} (off : s ∉ Set.range ν) :
    ∃ (ν' : ∀ q : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod q.2.p))) (s' : ∀ _, OnePoint _),
      ∀ {ξ : ι → _} {z : ι → A.FiltrationsModP}, (∀ i, Represents (z i) (A.reduce (ξ i))) →
        Represents (fun q => (dyadicScale q.1)⁻¹ • harderNarasimhanFibre (ν' q) (dyadicScale q.1 • z · q)
          (s' q)) (A.reduce (harderNarasimhanFibre ν ξ s)) := by
  classical
  obtain ⟨γ, a, eq⟩ := exists_smul_integer_eq (ν.optionElim s off)
  let μ := ν.trans (MulAction.toPerm γ⁻¹).toEmbedding
  have integral (i) : μ i = .map (algebraMap (𝓞 F) F) (a i) := inv_smul_eq_iff.2 (eq i).symm
  have off' : ↑(a none : F) ∉ Set.range μ :=
    fun ⟨i, node⟩ => off ⟨i, (inv_smul_eq_iff.1 node).trans (eq none)⟩
  obtain ⟨ν', nodes⟩ := exists_reduced_markedPoints integral
  refine ⟨ν', (·.2.toResidue (a none)), fun {ξ _} hz => ?_⟩
  obtain ⟨τ, limit, near⟩ := exists_dist_reduce_harderNarasimhanFibre_le integral off' nodes ξ hz
  obtain rfl : A.reduce (harderNarasimhanFibre ν ξ s) = τ := by
    simpa [harderNarasimhanFibre_mobius ν ξ _ γ (ν' := μ) fun _ => smul_inv_smul .., eq] using near
  exact limit

variable (A) in
theorem isConeEmbedding_reduce : IsConeEmbedding A.reduce where
  map_inner ξ η := by
    obtain ⟨_, _, fibres⟩ := exists_represents_harderNarasimhanFibre (A := A) (s := (1 : F))
      (ν := ⟨![(0 : F), .infty], by simp⟩) (by simp)
    have sums := fibres (ξ := ![ξ, η]) fun _ => represents_reduce (represents_out _)
    rw [harderNarasimhanFibre_fin_two] at sums
    have additive : A.reduce (ξ ∔ η) = A.reduce ξ ∔ A.reduce η := sums.unique
      ((represents_reduce ξ.represents_out).coneAdd (represents_reduce η.represents_out))
      fun _ => by simp [harderNarasimhanFibre_fin_two, ← smul_coneAdd, NeZero.ne]
    have norm_eq (ξ) : ‖A.reduce ξ‖ = ‖ξ‖ := by
      refine tendsto_nhds_unique (represents_reduce ξ.represents_out).tendsto_norm ?_
      simpa only [Reduction.norm_mapFiltration] using! ξ.represents_out.tendsto_norm.comp
        tendsto_fst_stageUltrafilter
    have sum : ‖A.reduce ξ ∔ A.reduce η‖ ^ 2 = ‖ξ ∔ η‖ ^ 2 := by rw [← additive, norm_eq]
    simpa [norm_coneAdd_sq, norm_eq] using sum

end FiltrationCone
