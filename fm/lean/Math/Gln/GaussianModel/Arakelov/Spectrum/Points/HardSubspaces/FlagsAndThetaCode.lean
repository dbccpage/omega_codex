import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.SeparatingFlags
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Cube
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.ExactLimit
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.FirstConditioning
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.RankPreservation
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Limit
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.SecondConditioning
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.Readings.Main

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Scales Maass.HardSubspace₂.Charges GaussianFoundations.Motives GaussianFoundations.Motives.Split Filter Topology Lin.Map
variable {L L' : Lin} [World L] [World L'] {c : ℝ} {j₀ : ℕ}

theorem hasChains_limit {𝒰} {L : ℕ → Lin} [∀ n, World (L n)] {a} (Λ : ModelUltralimit 𝒰 L a L')
    (h : ∀ r : Request, j₀ ≤ r.level → ∀ᶠ n : ℕ in 𝒰, ∀ T, ∃ Z : ℕ → (L n).Sub _, Separates c r T Z) : HasChains L' c j₀ := fun r l T => by
  have this n : ∃ Z : ℕ → (L n).Sub _, (∀ t, Neutral (Z t)) ∧ ((∃ Z : ℕ → (L n).Sub _, Separates c r T Z) → Separates c r T Z) :=
    (em _).elim (fun ⟨Z, a⟩ => ⟨Z, a.neutral, fun _ => a⟩) fun k : ¬∃ Z : ℕ → (L n).Sub _, Separates c r T Z => ⟨⊤, fun _ => Neutral.top, (k · |>.elim)⟩
  choose X n sep using this
  replace h := (h r l).mono fun n h => sep n (h T)
  choose S s o using fun n => exists_on_family (X n)
  choose Y t using fun t => exists_to Λ.toEquivariantLimit (Set.countable_iUnion s) (fun n => On.mono (o n t) (Set.subset_iUnion S n)) (n · t)
  have lim {κ : Type} [Finite κ] (g i j) : Tendsto (fun n => cross (κ := κ) g (X n i) (X n j)) 𝒰 (𝓝 (cross g (Y i) (Y j))) :=
    ((((t i).right κ).map g).tendsto_excess₂ ((t j).right κ)).div_const _
  exact ⟨Y, fun i => neutral_of_to (t i) (n · i),
    fun i j l => cross_one.1 (tendsto_nhds_unique_of_eventuallyEq (lim ..) tendsto_const_nhds (h.mono fun _ h => cross_one.2 (h.anti l))),
    fun i => ge_of_tendsto (lim ..) (h.mono fun _ h => h.far i), fun j k i l => ⟨le_of_tendsto (lim ..) (h.mono fun _ h => (h.gentle j k i l).1),
      le_of_tendsto (tendsto_finsetSum _ fun _ _ => lim ..) (h.mono fun _ h => (h.gentle j k i l).2)⟩⟩

theorem HasChains.of_cross (h : HasChains L c j₀) (e : ∀ {ι : Type} [Finite ι] (X : ℕ → L.Sub ι), (∀ t, Neutral (X t)) → ∃ Y : ℕ → L'.Sub ι,
    (∀ t, Neutral (Y t)) ∧ ∀ {κ : Type} [Finite κ] g i j, cross (κ := κ) g (Y i) (Y j) = cross g (X i) (X j)) : HasChains L' c j₀ := fun r l T => by
  obtain ⟨X, h⟩ := h r l T
  obtain ⟨Y, n, e⟩ := e X h.neutral
  exact ⟨Y, n, fun _ _ l => cross_one.1 ((e ..).trans (cross_one.2 (h.anti l))), by simpa only [e] using h.far, by simpa only [Gentle, e] using h.gentle⟩

theorem HasChains.ext (h : HasChains L c j₀) (φ : Ext L L') : HasChains L' c j₀ := h.of_cross fun X n =>
  ⟨fun t => φ (X t), fun t => φ.neutral_iff.2 (n t), fun _ _ _ => by simp only [cross, ← Lax.map_right, ← Hom.map_map, Emb.excess_hom_eq]⟩

theorem cross_range {ι κ : Type} [Finite ι] [Finite κ] {e : L.Map ι ι} (h : e.comp e = e) (f : L.Map ι ι) (g : Mat (κ × ι) (κ × ι)) :
    cross g f.range e.range = rk (((1 - e).right κ).comp ((ofMat g).comp (f.right κ))).range / (Nat.card κ * Nat.card ι) := by
  have k : (1 - e).ker = e.range := by
    ext x; simpa [sub_eq_zero] using ⟨fun k => ⟨x, k.symm⟩, by rintro ⟨y, rfl⟩; exact congr($h y).symm⟩
  have : ((1 - e).right κ).ker = e.range.right κ := by rw [← k, ← preimage_right]; exact congrArg ((1 - e).right κ).preimage (by ext; simp [funext_iff])
  rw [cross, Lin.Map.range.eq_1 (Lin.Map.comp ..), image_comp, rk_image, this, image_comp, image_ofMat, ← range_right]

theorem HasChains.hom (h : HasChains L c j₀) (swaps : (Neutral : Class L).HasSwaps) (φ : Consts L →+* Consts L') : HasChains L' c j₀ := h.of_cross fun X n => by
  have rich : (Integers.constants L).Rich := .of_hasSwaps (Integers.hasPackings le_rfl) swaps le_rfl
  choose C c i using fun t => rich.exists_isCompl (X := X t) (le_baseConstantPart (n t))
  choose e n t using fun t => exists_takes φ (hasMap_projAlong (i t) (n t) (c t))
  have sq t : (projAlong (i t)).comp (projAlong (i t)) = projAlong (i t) := Lin.Map.ext (by simp)
  have r t : (projAlong (i t)).range = X t := by simp [image_projAlong]
  refine ⟨fun t => (e t).range, fun t => (n t).image Neutral.top, fun g i j => .trans ?_ congr(cross g $(r i) $(r j))⟩
  rw [cross_range (sq j), cross_range (((t j).comp (t j)).unique ((sq j).symm ▸ t j)),
    (((Takes.one.sub (t j)).right _).comp ((Takes.ofMat g).comp ((t i).right _))).rk_eq rich]

theorem exists_chains [HasFlags] : ∃ c > (0 : ℝ), ∃ j₀, ExistsAdmissibleModel ℚ fun L _ => HasChains L c j₀ ∧ ∃ C, ∀ T : Finset Site, Nonempty (Charges.Cube L T C) := by
  obtain ⟨c, p, long⟩ := exists_long
  obtain ⟨c', p', j₀, sep⟩ := exists_separates p
  have : Nonempty Request := ⟨0, 0, 0, 0⟩
  have : Countable Request := Function.Surjective.countable
    (f := fun x : Σ (l J : ℕ) (k : Fin J → ℕ), ∀ j, Bits (k j) × Bits (2 ^ l) → Bits (k j) × Bits (2 ^ l) →₀ ℤ =>
      ⟨x.1, x.2.1, x.2.2.1, fun j => ⟨x.2.2.2 j⟩⟩) fun r => ⟨⟨_, _, _, fun j => (r.g j).row⟩, rfl⟩
  obtain ⟨R, all⟩ := exists_surjective_nat Request
  have (m : ℕ) : ExistsAdmissibleModel ℚ fun L _ => Nonempty (NearCube (Neutral : Class L) m ((218736 / c) ^ 5) (1 / (m + 1))) ∧
      ∀ k : Fin m, j₀ ≤ (R k).level → ∀ T, ∃ Z : ℕ → L.Sub _, Separates c' (R k) T Z := by
    obtain ⟨J, long, ⟨g, cube⟩, big⟩ := ((long (Option (Fin m))).and ((exists_cube p m (Nat.one_div_pos_of_nat (n := m))).and
      (eventually_all.2 fun k : Fin m => eventually_gt_atTop (R k).level))).exists
    refine (long ℚ (·.elim g fun k => letters (R k) J)).imp' fun L _ s h => ?_
    choose y h using h
    exact ⟨cube L _ (h none), fun k o => sep L _ J _ s (h (some k)) o (big k)⟩
  choose L _ W unit swaps near sep using this
  obtain ⟨L', w, ⟨Λ⟩⟩ := HasLimits.out _ L (fun _ => 1) (Ultrafilter.of_le atTop) fun _ => one_pos
  obtain ⟨C, Q⟩ := exists_cubes Λ swaps fun m => (near m).some
  exact ⟨c', p', j₀, L', w, .lim Λ W ⟨1, one_pos, by simp [unit]⟩, tendsto_nhds_unique (Wide.tendsto_unit_lim ..) (by simp [unit]), Λ.hasSwaps_neutral swaps,
    hasChains_limit Λ (all.forall.2 fun k l => Λ.le_atTop ((eventually_gt_atTop k).mono fun m g => sep m ⟨k, g⟩ l)), C, fun _ => Q _⟩

theorem HasChains.someWorld_hasChains_and_hasCharges (h : HasChains L c j₀) (𝓦 : Wide .factorial ℚ L) (one : 𝓦.unit = 1) (swaps : (Neutral : Class L).HasSwaps) {C}
    (Q : ∀ T : Finset Site, Charges.Cube L T C) : ExistsAdmissibleModel ℚ fun L _ => HasChains L c j₀ ∧ ∃ C, Theta.Marks.HasCharges L C := by
  have s : Site := Classical.arbitrary _
  obtain ⟨L₁, _, swaps₁, ⟨B⟩, ⟨T⟩⟩ := exists_transfer_bits (𝓦.large one s) Q
  obtain ⟨A⟩ := First.nonempty_carry T ⟨fun n => Charges.blocks (n, s), fun _ => by simp⟩ fun S f o => On.mono o (Set.image_subset_iff.2 fun n m =>
    show (Charges.blocks.symm (Charges.blocks (n, s))).1 ∈ S by simpa)
  obtain ⟨M, L', _, w, φ, A', B, kurt, swaps', -⟩ := First.exists_gaussian swaps₁ B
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
  exact ⟨L', w, A'.wide ((First.Carry.ofExt φ).wide (A.wide 𝓦)), one, swaps',
    h.hom swaps (ψ.codRestrict _ fun a => size_zero.1 (map_zero A'.div ▸ A'.size (tame a) (this a).2)), _, Fields.NumberFieldEmbedding.hasCharges B kurt⟩

theorem ker_nsmul {τ} (𝓦 : Wide τ ℚ L) {n : ℕ} (p : n ≠ 0) : (.ker (n • 1 : Mat Unit Unit) : L.Sub Unit) = ⊥ := by
  obtain ⟨f, e⟩ : ∃ f : ℚ →+ L.Map Unit Unit, f 1 = 1 := ⟨.mk' (fun q => 𝓦.act ((Chart.unit τ).kernel (Adic.asMatrix fun _ => q)))
    fun a b => 𝓦.act_add (.unit τ) (.const a) (.const b), by rw [← 𝓦.act_unit]; rfl⟩
  refine eq_bot_iff.2 fun x m => ?_
  have : n • f (n : ℚ)⁻¹ = 1 := by rw [← map_nsmul, ← e]; simp [p]
  have z : n • x = 0 := by simpa using m
  have : n • f (n : ℚ)⁻¹ x = x := congr($this x)
  rw [← map_nsmul, z] at this; simpa using this.symm

theorem exists_large_theta_hasChains [HasFlags] : ∃ c > (0 : ℝ), ∃ (j₀ : ℕ) (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧
    (∀ (n : ℕ) (x : L.M), n ≠ 0 → n • x = 0 → x = 0) ∧ HasChains L c j₀ := by
  obtain ⟨c, p, j₀, _, _, W, one, swaps, h, _, Q⟩ := exists_chains
  obtain ⟨L₀, _, W, one, swaps, h, _, H⟩ := h.someWorld_hasChains_and_hasCharges W one swaps fun T => (Q T).some
  obtain ⟨_, L, _, Λ, Z, q, A, _, lip, -⟩ := Theta.exists_code_rat (W.large one (Classical.arbitrary _)) H
  obtain ⟨L', _, φ, -, large⟩ := GaussianFoundations.Large.exists_large (P := Nat.Primes) A.toPrimeDivisors (Λ.hasSwaps_neutral fun _ => swaps)
  obtain ⟨B, u, b, ne⟩ := Integers.exists_invariant A lip
  refine ⟨c, p, j₀, L', _, large, ⟨Integers.Theta.map ⟨A.toPrimeDivisors, B, u, b.ht_le.imp fun _ k t => by simpa using And.intro (b.bdl (Z.real t)) (k (Z.real t)),
    b.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩ φ.weak⟩, fun n x p e => ?_, (hasChains_limit Λ fun r l => .of_forall fun _ => h r l).ext φ⟩
  · have k : (.ker (n • 1 : Mat Unit Unit) : L.Sub Unit) = ⊥ := (Λ.to_bot.comap _).unique (by convert Λ.to_bot (ι := Unit); exact ker_nsmul W p)
    simpa [funext_iff, e] using congr((fun _ => x) ∈ φ $k)
  have e := Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

end GaussianFoundations.Points.Hardness
