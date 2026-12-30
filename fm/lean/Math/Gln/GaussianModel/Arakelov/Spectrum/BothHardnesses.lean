import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Main
import Gln.GaussianModel.Arakelov.MatrixModules.SiteScale
import Gln.GaussianModel.Varieties.Pascal.Existence

noncomputable section
namespace Arakelov.Spectrum
open GaussianFoundations Filter Topology GaussianFoundations.Points.Hardness

section
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Scales Maass.HardSubspace₂.Charges GaussianFoundations.Motives GaussianFoundations.Motives.Split
variable {L : Lin} [World L] {c : ℝ} {j₀ : ℕ}

theorem separating (h : HasChains L c j₀) (p : 0 < c) : Separating (Neutral : Class L) := by
  refine MeetsAll.separating (c := min c 1) (j₀ := j₀) (fun r l => ?_) (by positivity)
  obtain ⟨Z, h⟩ := h r l 1
  refine ⟨Z 0, h.neutral 0, min_le_of_left_le (h.far 0), fun j => (mul_le_of_le_one_left (cross_nonneg (g := r.g j)) (min_le_right ..)).trans ?_⟩
  obtain o | o := le_total (r.k j) (2 ^ r.level)
  · exact (h.gentle j o 0 one_pos).1
  refine le_trans (div_le_one_of_le₀ ?_ (by positivity)) ((one_le_div (by positivity)).2 (le_add_of_nonneg_of_le (by positivity) (Real.sqrt_le_sqrt (mod_cast o))))
  rw [← Nat.cast_mul, ← Nat.card_prod]; exact (excess_le_rk₂ ..).trans (rk_le_card _)

theorem exists_cubes_over : ∃ c > (0 : ℝ), ∃ j₀, ∀ (K : Type) [Field K] [NumberField K],
    ExistsAdmissibleModel K fun L _ => HasChains L c j₀ ∧ ∃ C, ∀ T : Finset Site, Nonempty (Charges.Cube L T C) := by
  obtain ⟨c, p, long⟩ := exists_long
  obtain ⟨c', p', j₀, sep⟩ := exists_separates p
  refine ⟨c', p', j₀, fun K _ _ => ?_⟩
  have : Nonempty Request := ⟨0, 0, 0, 0⟩
  obtain ⟨R, all⟩ := exists_surjective_nat Request
  have (m : ℕ) : ExistsAdmissibleModel K fun L _ => Nonempty (NearCube (Neutral : Class L) m ((218736 / c) ^ 5) (1 / (m + 1))) ∧
      ∀ k : Fin m, j₀ ≤ (R k).level → ∀ T, ∃ Z : ℕ → L.Sub _, Separates c' (R k) T Z := by
    obtain ⟨J, long, ⟨g, cube⟩, big⟩ := ((long (Option (Fin m))).and ((exists_cube p m (Nat.one_div_pos_of_nat (n := m))).and
      (eventually_all.2 fun k : Fin m => eventually_gt_atTop (R k).level))).exists
    refine (long K (·.elim g fun k => letters (R k) J)).imp' fun L _ s h => ?_
    choose y h using h
    exact ⟨cube L _ (h none), fun k o => sep L _ J _ s (h (some k)) o (big k)⟩
  choose L _ W unit swaps near sep using this
  obtain ⟨L', w, ⟨Λ⟩⟩ := HasLimits.out _ L (fun _ => 1) (Ultrafilter.of_le atTop) fun _ => one_pos
  obtain ⟨C, Q⟩ := exists_cubes Λ swaps fun m => (near m).some
  exact ⟨L', w, .lim Λ W ⟨1, one_pos, by simp [unit]⟩, tendsto_nhds_unique (Wide.tendsto_unit_lim ..) (by simp [unit]), Λ.hasSwaps_neutral swaps,
    hasChains_limit Λ (all.forall.2 fun k l => Λ.le_atTop ((eventually_gt_atTop k).mono fun m g => sep m ⟨k, g⟩ l)), C, fun _ => Q _⟩

theorem exists_gaussian {K : Type} [Field K] [NumberField K] (h : HasChains L c j₀) (𝓦 : Wide .factorial K L) (one : 𝓦.unit = 1)
    (swaps : (Neutral : Class L).HasSwaps) {C} (Q : ∀ T : Finset Site, Charges.Cube L T C) :
    ∃ (L' : Lin) (_ : World L') (𝓦 : Wide .factorial K L') (B : GaussianFoundations.Statement.BitPermutationGraphs L'), 𝓦.unit = 1 ∧ HasChains L' c j₀ ∧
      (∀ ξ, TestsBoundedBy.HasKurtosisBound (∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1) (B.q ξ)) ∧ (Neutral : Class L').HasSwaps ∧ HasReadings L' := by
  have s : Site := Classical.arbitrary _
  obtain ⟨L₁, _, swaps₁, ⟨B⟩, ⟨T⟩⟩ := exists_transfer_bits (𝓦.large one s) Q
  obtain ⟨A⟩ := First.nonempty_carry T ⟨fun n => Charges.blocks (n, s), fun _ => by simp⟩ fun S f o => On.mono o (Set.image_subset_iff.2 fun n m =>
    show (Charges.blocks.symm (Charges.blocks (n, s))).1 ∈ S by simpa)
  obtain ⟨M, L', _, w, φ, A', B, k⟩ := First.exists_gaussian swaps₁ B
  have ex (a : Consts L) := T.exists_to (lies_copyAt (Finset.mem_singleton_self s) a.1) (size_copyAt (size_zero.2 a.2) s)
  obtain ⟨ρ, t⟩ := exists_link_hom T.toLink ((copyAt s).comp (Subring.subtype _)) fun a => (ex a).imp fun _ => And.left
  let π := (φ.onEnd Unit).comp ρ
  have this a : (On ({s} : Finset Site)).HasMap (π a) ∧ Size (π a) 0 := by
    obtain ⟨f, u, o, z⟩ := ex a
    cases T.eq u (t a) (.of_forall fun _ => rfl)
    exact ⟨let ⟨S, l, k, e⟩ := o; ⟨S, l, k, fun g h => by simpa [π] using (φ.map_perm g _).symm.trans congr(φ $(e g h))⟩, by simpa [π] using size_ext φ z⟩
  have tame a : First.Tame (π a) := ⟨_, _, this a⟩
  let ψ : Consts L →+* End L' := .mk' ⟨⟨fun a => A'.op (π a), by rw [map_one, A'.one]⟩, fun a b => by simp only [map_mul, A'.mul (tame a) (tame b)]⟩
    fun a b => (congrArg A'.op (map_add π a b)).trans (A'.add (tame a) (tame b))
  exact ⟨L', w, A'.wide ((First.Carry.ofExt φ).wide (A.wide 𝓦)), B, one,
    h.hom swaps (ψ.codRestrict _ fun a => size_zero.1 (map_zero A'.div ▸ A'.size (tame a) (this a).2)), k⟩

open GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Module in
theorem exists_allFields : ∃ c > (0 : ℝ), ∃ (j₀ : ℕ) (L : Lin) (_ : World L) (_ : AllFields .factorial L), (Neutral : Class L).HasSwaps ∧ HasReadings L ∧
    HasChains L c j₀ ∧ ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L) (C : ℝ), ∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ) := by
  obtain ⟨c, p, j₀, h⟩ := exists_cubes_over
  have this n := let ⟨_, _, W, one, swaps, h, _, Q⟩ := h (layer n); exists_gaussian h W one swaps fun T => (Q T).some
  choose L _ W B unit met kurt swaps read using this
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ L (fun n => finrank ℚ (layer n)) (Ultrafilter.of_le atTop) fun _ => mod_cast finrank_pos
  obtain ⟨𝔸, -⟩ := AllFields.exists_of_layers Λ W (by simp [unit])
  exact ⟨c, p, j₀, L', _, 𝔸, Λ.hasSwaps_neutral swaps, ChargedBitReadingsExist.limit Λ.toEquivariantLimit read,
    hasChains_limit Λ fun r l => .of_forall (met · r l), limit_bits Λ B kurt⟩

theorem exists_arith : ∃ c > (0 : ℝ), ∃ (j₀ : ℕ) (L : Lin) (_ : World L) (A : Grand.Arith L), HasChains L c j₀ ∧ A.τ.base = A.τ.N := by
  obtain ⟨c, p, j₀, L, _, W, swaps, readings, h, bits, C, kurt⟩ := exists_allFields
  obtain ⟨e, L₀, _, Λ, ⟨G⟩⟩ := SteinbergRankThree.Origin.exists_ground W swaps (Fields.NumberFieldEmbedding.hasCharges bits kurt)
  have dvd (n : ℕ+) : ∀ᶠ i : ℕ in hyperfilter ℕ, (n : ℕ) ∣ i.factorial := Nat.hyperfilter_le_atTop ((eventually_ge_atTop (n : ℕ)).mono fun _ => Nat.dvd_factorial n.2)
  have fits : ∀ᶠ i in (Scale.factorial.stretch (hyperfilter ℕ) e).𝒰, Merge.Fits (τ := Scale.factorial.stretch (hyperfilter ℕ) e) i :=
    Scale.eventually_stretch.2 (.of_forall fun m => (dvd (e m)).mono fun i d => (mul_dvd_mul_right d i.factorial).trans (sq _).symm.dvd)
  let ψ := _root_.RankTwoForms.Merge.ext L₀
  obtain ⟨L₁, _, φ, -, large⟩ := Integers.largeExtensions.exists_large _ (G.map ψ).Θ.primes (Merge.hasSwaps (Λ.hasSwaps_neutral fun _ => swaps))
  have := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.emb ψ.toEmb ψ.map_perm ψ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings))
  replace h := ((hasChains_limit Λ fun r l => .of_forall fun _ => h r l).ext ψ).ext φ
  refine ⟨c, p, j₀, L₁, _, ⟨_, (Merge.allFields fits (.stretch Λ fun _ => W)).map φ, ((G.map ψ).map φ).Θ, ((G.map ψ).map φ).primes_eq.trans ?_, separating h p,
    fun n => (Scale.eventually_stretch (τ := .factorial) (e := e)).2 (.of_forall fun _ => (dvd n).mono fun _ d => d.mul_left _)⟩, h, rfl⟩
  rfl
end

open GaussianVarieties GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent GaussianVarieties.Pascal in
theorem exists_ground : ∃ _ : Ground, Points.Hard Setting.L ∧ Ground.τ.base = Ground.τ.N := by
  obtain ⟨c, p, j₀, L₀, _, A₀, chains, plain⟩ := exists_arith
  obtain ⟨L, _, _, R, swaps, -⟩ := RankTwoForms.exists_realisation A₀.Θ.cover Set.countable_empty
  let A := Grand.Arith.map R.ext
  obtain ⟨Ω, closure⟩ := (theorem2 A.Θ).embeds
  have ⟨G, _, _, _, _, _, ⟨E⟩⟩ := closure.1
  obtain ⟨β, theta, flow, -⟩ := (theorem4 A.Θ).automorphisms E closure
  obtain ⟨j, map⟩ : ∃ j : Op (constants L).lin →+* Op L, ∀ y, (j y).graph = (constants L).incl y.graph := ⟨Op.mapHom _, Op.graph_map _⟩
  have (x : Qbar) : ∃ y, ∀ u, j y u = num A.W (fun _ => x) (fun _ => u) () := by
    obtain ⟨Γ, e⟩ := (constants L).exists_incl (Lin.Map.mor_zero_iff.1 ((anyFrame A.W (.N _)).mor_act (entries_smul (.const x))))
    obtain ⟨y, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨(constants L).incl.eq_iff.1 (by rw [Hom.map_map, e]; simp), (constants L).incl.eq_iff.1 (by rw [Hom.map_comap, e]; simp)⟩
    exact ⟨y, fun u => (Op.rel_graph (v := fun _ => u)).1 (by rw [map, e]; exact Lin.Map.rel_graph.2 rfl)⟩
  choose f h using this
  have graph x : (num A.W fun _ => x).graph = (constants L).incl (f x).graph := by rw [← map]; exact Lin.Sub.rel_ext (by simp [h, funext_iff, Unique.forall_iff])
  have inj {a b} (e : ∀ u, j a u = j b u) : a = b := Op.graph_inj.1 ((constants L).incl.eq_iff.1 (by rw [← map, ← map, DFunLike.ext _ _ e]))
  let s : Qbar →+* Op (constants L).lin :=
    .mk' ⟨⟨f, inj (by simp [h, num_one])⟩, fun x y => inj (by simp [h, num_mul (.const x) (.const y)])⟩ fun x y => inj (by simp [h, num_add (.const x) (.const y)])
  refine ⟨{
    L, Θ := A.Θ, Kbar := Ω, isClosure := closure, G, galExt := E, flow := β, flow_theta := theta, flow_spec := flow _ _, scalars := s
    smul_scalars g x := Op.graph_inj.1 ((Op.graph_smul g).trans (On.fixed ((constants L).incl.on_iff.1 (graph x ▸ (anyFrame ..).on_scalar (.const x))) (by simp)))
    τ := A.τ, dvd := A.dvd, matrices := A.W, primes_eq := A.primes_eq, hard := inferInstance
    scalars_eq 𝔉 x := (congrArg _ (𝔉.scalar_eq _ (.const x))).trans (graph x)
    exists_curve := ⟨⟨R.base, swaps, ((R.base.hasZeros (Join.weilBound ℚ).zeta).out (Motives.GaloisCurveConstruction.arithmetic (Motives.GaloisCurveConstruction.toBase R))).binomial⟩, fun _ => rfl⟩ },
    (chains.ext R.ext).hard p fun v e => ?_, plain⟩
  have : j (s 2⁻¹) + j (s 2⁻¹) = 1 := by rw [← map_add, ← map_add]; norm_num
  exact (congr($this v)).symm.trans ((map_add (j (s 2⁻¹)) v v).symm.trans (by rw [e, map_zero]))

end Arakelov.Spectrum
