import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SymmetricGenerators
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.Algebra.Group.Matrix

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Cover.Model
open Matrix NumberField IsDedekindDomain Filter Topology Nat
open Grand.Lower (IsStableRing isStableRing_adeles)

section
variable {G Γ I : Type*} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {Δ : Subgroup (G × Γ)}

theorem mem_of_tendsto_conj (closed : IsClosed (Δ : Set (G × Γ))) (onto : ∀ g, ∃ γ, (g, γ) ∈ Δ) {l : Filter I} [l.NeBot] {a : I → G} {u}
    (t : Tendsto (fun i => a i * u * (a i)⁻¹) l (𝓝 1)) : (u, 1) ∈ Δ := by
  choose γ mem using onto
  obtain ⟨α, -, lim : Tendsto (γ ∘ a) (Ultrafilter.of l) _⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of l).map (γ ∘ a)) (by simp)
  have one : (1, α * γ u * α⁻¹) ∈ Δ := closed.mem_of_tendsto ((t.mono_left (Ultrafilter.of_le l)).prodMk_nhds ((lim.mul_const _).mul lim.inv))
    (.of_forall fun i => Δ.mul_mem (Δ.mul_mem (mem (a i)) (mem u)) (Δ.inv_mem (mem (a i))))
  have two := closed.mem_of_tendsto ((tendsto_const_nhds (x := (1 : G))).prodMk_nhds ((lim.inv.mul_const (α * γ u * α⁻¹)).mul lim))
    (.of_forall fun i => by simpa using Δ.mul_mem (Δ.mul_mem (Δ.inv_mem (mem (a i))) one) (mem (a i)))
  simpa [mul_assoc] using Δ.mul_mem (mem u) (Δ.inv_mem two)

end

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem block_mem {M : Submonoid (Matrix ι ι R)} (mem : ∀ {i j}, i ≠ j → ∀ c, transvection i j c ∈ M) (p : ι → Prop) (A : Matrix ι ι R)
    (h : ∀ a b, ¬(p a ∧ ¬p b) → A a b = 0) : 1 + A ∈ M := by
  classical
  let f : Matrix ι ι R →+ Matrix ι ι R := .mk' (fun A => of fun a b => if p a ∧ ¬p b then A a b else 0) fun _ _ => by
    ext; simp only [of_apply, Matrix.add_apply]; split <;> simp
  have val (A a b) : f A a b = if p a ∧ ¬p b then A a b else 0 := rfl
  rw [show A = f A by ext a b; rw [val]; grind]; clear h
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B a b =>
    have z : f A * f B = 0 := by ext; exact Finset.sum_eq_zero fun c _ => by by_cases p c <;> simp [*]
    convert mul_mem a b using 1; simp [mul_add, add_mul, z, add_assoc]
  | h_std_basis i j c =>
    by_cases q : p i ∧ ¬p j
    · rw [show f (single i j c) = single i j c by ext; simp only [val, single_apply]; grind]; exact mem (by grind) c
    · simp [show f (single i j c) = 0 by ext; simp only [val, single_apply, Matrix.zero_apply]; grind]

theorem mem_of_transvections (stable : IsStableRing R) {H : Subgroup (SpecialLinearGroup ι R)} (mem : ∀ {i j} (ne : i ≠ j) c, .transvection ne c ∈ H) (g) : g ∈ H := by
  suffices ∀ (s : Finset ι) (g : SpecialLinearGroup ι R), (∀ a, ∀ c ∉ s, g.1 a c = (1 : Matrix ι ι R) a c) → g ∈ H from this .univ g (by simp)
  let M := H.toSubmonoid.map ((Units.coeHom _).comp SpecialLinearGroup.toGL)
  replace mem {i j} (ne : i ≠ j) (c) : transvection i j c ∈ M := ⟨_, mem ne c, rfl⟩
  have red {g : SpecialLinearGroup ι R} {A} (m : A ∈ M) (h : ∀ g' : SpecialLinearGroup ι R, g'.1 = A * g.1 → g' ∈ H) : g ∈ H := by
    obtain ⟨a, e, rfl⟩ := m; exact (H.mul_mem_cancel_left e).1 (h (a * g) rfl)
  intro s
  induction s using Finset.induction with
  | empty => exact fun g h => by rw [show g = 1 by ext; simp [h]]; exact one_mem _
  | insert i s new ih =>
  have one (g : SpecialLinearGroup ι R) (h : ∀ a, ∀ c ∉ insert i s, g.1 a c = (1 : Matrix ι ι R) a c) (u : g.1 i i = 1) : g ∈ H := by
    refine red (block_mem mem (· ≠ i) (vecMulVec (Pi.single i 1 - fun a => g.1 a i) (Pi.single i 1)) fun a b q => ?_) fun g' e => ih _ fun a c m => ?_
    · simp only [vecMulVec_apply, Pi.sub_apply, Pi.single_apply]; grind
    rw [e, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, single_one_vecMul, row_apply]
    by_cases z : c = i
    · simp [z, u, Pi.single_apply, one_apply]
    · simp [h _ c (by simp [z, m]), one_apply_ne' z]
  have unit (g : SpecialLinearGroup ι R) (h : ∀ a, ∀ c ∉ insert i s, g.1 a c = (1 : Matrix ι ι R) a c) (u : IsUnit (g.1 i i)) : g ∈ H := by
    obtain rfl | ⟨j, m⟩ := s.eq_empty_or_nonempty
    · have e : g.1 = updateCol 1 i (g.1 · i) := by ext a c; by_cases z : c = i <;> simp [z, h]
      exact one g h (by simpa [← cramer_apply] using congrArg det e.symm)
    have ne : j ≠ i := by grind
    refine red (mul_mem (mem ne.symm (1 - g.1 i i)) (mem ne ((1 - g.1 j i) * u.unit⁻¹))) fun g' e => one _ (fun a c out => ?_) (by simp [e, mul_assoc, ne.symm])
    have x : g.1 i c = 0 := (h i c out).trans (one_apply_ne (by grind))
    have y : g.1 j c = 0 := (h j c out).trans (one_apply_ne (by grind))
    rw [← h a c out, e, mul_assoc]
    by_cases p : a = i
    · simp [p, ne.symm, x, y]
    · by_cases q : a = j <;> simp [p, q, ne, x]
  intro g h
  obtain ⟨t, u⟩ := stable (g.1 i i) (1 - g⁻¹.1 i i * g.1 i i) ⟨g⁻¹.1 i i, 1, by ring⟩
  refine red (block_mem mem (· = i) (vecMulVec (Pi.single i t) (g⁻¹.1 i - Pi.single i (g⁻¹.1 i i))) fun a b q => ?_) fun g' e => ?_
  · simp only [vecMulVec_apply, Pi.sub_apply, Pi.single_apply]; grind
  have val (a c) : g'.1 a c = g.1 a c + (if a = i then t else 0) * ((1 : Matrix ι ι R) i c - g⁻¹.1 i i * g.1 i c) := by
    rw [e, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, sub_vecMul, single_vecMul, Pi.single_apply,
      ← show g⁻¹.1 * g.1 = 1 from congrArg Subtype.val (inv_mul_cancel g)]; rfl
  refine unit _ (fun a c m => ?_) (by rwa [val, ite_eq_left rfl, one_apply_eq])
  rw [val, h a c m, h i c m, one_apply_ne (i := i) (by grind)]; simp

variable {F : Type} [Field F] [NumberField F]

theorem tendsto_factorial (v : HeightOneSpectrum (𝓞 F)) : Tendsto (fun m : ℕ => (m ! : v.adicCompletion F)) atTop (𝓝 0) := by
  have lt : ‖(Ideal.absNorm v.asIdeal : v.adicCompletion F)‖ < 1 := by simpa using (FinitePlace.norm_lt_one_iff_mem F v _).2 v.asIdeal.absNorm_mem
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_
  obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one e lt
  filter_upwards [eventually_ge_atTop (Ideal.absNorm v.asIdeal ^ j)] with m l
  obtain ⟨c, e⟩ := dvd_factorial (pow_pos (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos j) l
  rw [e, cast_mul, cast_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans_lt small

variable (F) in
theorem exists_small_ideles : ∃ t : ℕ → AdeleRing (𝓞 F) F, (∀ m, IsUnit (t m)) ∧ Tendsto t atTop (𝓝 0) := by
  have (v : InfinitePlace F) : ∃ a : v.Completion, a ≠ 0 ∧ ‖a‖ < 1 := ⟨2⁻¹, by
    rw [← norm_ne_zero_iff, ← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _), map_inv₀, map_ofNat]; norm_num⟩
  choose a ne lt using this
  refine ⟨fun m => (a ^ m, m !), fun m => Prod.isUnit_iff.2 ⟨(Pi.isUnit_iff.2 (ne · |>.isUnit)).pow m, ?_⟩,
    .prodMk_nhds (tendsto_pi_nhds.2 fun v => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt v)) ?_⟩
  · simpa using (IsUnit.mk0 (m ! : F) (mod_cast m.factorial_ne_zero)).map (algebraMap F (FiniteAdeleRing (𝓞 F) F))
  have t : Tendsto (fun (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) => (m ! : v.adicCompletionIntegers F)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun v => tendsto_subtype_rng.2 (by simpa using tendsto_factorial v)
  exact ((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite) (A := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F)
    (R := fun v => v.adicCompletion F)).continuous.tendsto _).comp t

theorem special_mem {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {Δ : Subgroup (GL ι (AdeleRing (𝓞 F) F) × Γ)}
    (closed : IsClosed Δ.carrier) (onto : ∀ g, ∃ γ, (g, γ) ∈ Δ) (g : SpecialLinearGroup ι (AdeleRing (𝓞 F) F)) : (g.toGL, 1) ∈ Δ := by
  refine mem_of_transvections (H := Δ.comap ((MonoidHom.inl ..).comp SpecialLinearGroup.toGL)) (isStableRing_adeles F) (fun {i j} ne c => ?_) g
  obtain ⟨t, unit, lim⟩ := exists_small_ideles F
  have d (m) : IsUnit (diagonal fun a => if a = i then t m else 1) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by split <;> simp [unit])
  have cont : Continuous fun s => (SpecialLinearGroup.transvection ne (s * c)).toGL := SpecialLinearGroup.continuous_toGL.comp <| .subtype_mk
    (continuous_const.add (continuous_matrix fun a b => by simp only [single_apply]; split <;> fun_prop)) _
  refine mem_of_tendsto_conj closed onto (a := fun m => (d m).unit) (((cont.tendsto' 0 1 (by simp)).comp lim).congr fun m => eq_mul_inv_of_mul_eq (Units.ext ?_))
  change transvection i j (t m * c) * diagonal _ = diagonal _ * transvection i j c
  refine Matrix.ext fun a b => ?_
  simp only [mul_diagonal, diagonal_mul, transvection, Matrix.add_apply, single_apply, one_apply]
  grind

end FormsAsCovers.Cover.Model
