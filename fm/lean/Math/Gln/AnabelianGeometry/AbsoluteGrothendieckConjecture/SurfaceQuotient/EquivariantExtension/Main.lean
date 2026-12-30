import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.EquivariantExtension.OpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W V : Subgroup F}

theorem exists_homs_dual_to_generators (L : SurfaceTowerFloor p ρ W) : ∃ l : ProPSurfaceGroupDuality.Gen L.g 0 → F → ℤ_[p], ∀ j : ProPSurfaceGroupDuality.Gen L.g 0, IsHom p W (l j) ∧
    ∀ i : ProPSurfaceGroupDuality.Gen L.g 0, l j (L.s i) = if i = j then 1 else 0 := by
  classical
  have : ∀ j : ProPSurfaceGroupDuality.Gen L.g 0, ∃ l : F → ℤ_[p], IsHom p W l ∧
      ∀ i : ProPSurfaceGroupDuality.Gen L.g 0, l (L.s i) = if i = j then 1 else 0 := fun j => by
    obtain ⟨l, h1, h2⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p L.sys)
      (Sum.elim (fun i => if ProPSurfaceGroupDuality.ga i = j then 1 else 0) fun i => if ProPSurfaceGroupDuality.gb i = j then 1 else 0)
    refine ⟨l, h1, ?_⟩
    rintro (i | i | i)
    · exact h2 (.inl i)
    · exact h2 (.inr i)
    · exact i.elim0
  choose l hl using this
  exact ⟨l, hl⟩

theorem action_cocycle_map_one {L : SurfaceTowerFloor p ρ W} (A : Act L V) : A.D 1 = 0 := by
  have h1 : L.ab (1 : W) = 0 := funext fun j => by
    have := (L.hom j).2 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this
    show L.ab 1 j = 0
    linear_combination -this
  have := A.D_mul 1 1
  have h2 : th p (0 : Fin L.h → ℤ_[p]) = 1 := DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one
  rw [mul_one, h1, h2, one_smul] at this
  exact left_eq_add.1 this

theorem exists_crossedHom_extending_prime_pow_smul {L : SurfaceTowerFloor p ρ W} (A : Act L V) (N : Subgroup F) (c k : ℕ) (hW : IsOpen (W : Set F)) (hWV : W ≤ V)
    (hn : ∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) (hC : Crs A N c) (M : Type) [AddCommGroup M] [Finite M]
    [DistribMulAction V M] (hk : ∀ a : M, p ^ k • a = 0) (ht : ∀ y : V, (y : F) ∈ W → ∀ a : M, y • a = a) (γ : V → M)
    (hl : IsLocallyConstant γ) (ha : ∀ y z : V, (y : F) ∈ W → (z : F) ∈ W → γ (y * z) = γ y + γ z)
    (he : ∀ y z : V, (z : F) ∈ W → γ (y * z * y⁻¹) = y • γ z) :
    ∃ φ : V → M, IsLocallyConstant φ ∧ (∀ y z : V, φ (y * z) = φ y + y • φ z) ∧
      ∀ n : V, (n : F) ∈ W → (n : F) ∈ N → φ n = p ^ c • γ n := by
  classical
  obtain ⟨m, E, m1, m2, m3, m4⟩ := hC
  obtain ⟨l, hlj⟩ := exists_homs_dual_to_generators L
  let _ : Module (ZMod (p ^ k)) M := AddCommGroup.zmodModule hk
  let _ : Module (padicIntMvPowerSeries p L.h) M :=
    Module.compHom M ((PadicInt.toZModPow k).comp (MvPowerSeries.constantCoeff (σ := Fin L.h) (R := ℤ_[p])))
  have sm : ∀ (a : padicIntMvPowerSeries p L.h) (x : M), a • x = PadicInt.toZModPow k (MvPowerSeries.constantCoeff a) • x :=
    fun _ _ => rfl
  have aug : ∀ (y : W) (z : L.P), cl L z = A.D y → ∀ j, MvPowerSeries.constantCoeff (z j) = l j y := by
    intro y z hz j
    rw [A.D_aug (l j) y z (hlj j).1 hz]
    simp [(hlj j).2]
  let inc : W →* V := Subgroup.inclusion hWV
  have cinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  let b0 : L.P →ₗ[padicIntMvPowerSeries p L.h] M := Fintype.linearCombination (padicIntMvPowerSeries p L.h) fun j => γ (inc (L.s j))
  have b0r : b0 L.rel = 0 := by
    have h1 : cl L L.rel = A.D 1 := by
      rw [action_cocycle_map_one]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
    have h2 : ∀ j, l j (1 : F) = 0 := fun j => by
      have := (hlj j).1.2 1 W.one_mem 1 W.one_mem
      rw [mul_one] at this
      linear_combination -this
    simp [b0, Fintype.linearCombination_apply, sm, aug 1 _ h1, h2]
  let bh : TT L →ₗ[padicIntMvPowerSeries p L.h] M := (Submodule.span _ {L.rel}).liftQ b0 (by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact b0r)
  have lin : ∀ (f : TT L →ₗ[padicIntMvPowerSeries p L.h] M) (y : W), f (A.D y) =
      ∑ j, PadicInt.toZModPow k (l j y) • f (cl L (Pi.single j 1)) := fun f y => by
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (A.D y)
    have e : z = ∑ j, z j • (Pi.single j 1 : L.P) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [← hz]
    conv_lhs => rw [e]
    simp only [map_sum, map_smul, sm, aug y z hz]
  have lc : ∀ x : ProPSurfaceGroupDuality.Gen L.g 0 → M, IsLocallyConstant fun y : W => ∑ j, PadicInt.toZModPow k (l j y) • x j := by
    intro x
    have : IsLocallyConstant fun y : W => fun j => PadicInt.toZModPow k (l j y) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      have := fun j => ((isLocallyConstant_toZModPow₄ p k).comp_continuous (hlj j).1.1.domRestrict).eventually_eq y
      filter_upwards [Filter.eventually_all.2 this] with z hz
      exact funext hz
    exact this.comp fun t => ∑ j, t j • x j
  have bs : ∀ j, bh (cl L (Pi.single j 1)) = γ (inc (L.s j)) := fun j => by
    show b0 (Pi.single j 1) = _
    simp [b0]
  have bD : ∀ y : W, bh (A.D y) = γ (inc y) := by
    have hp : IsPGroup p (Multiplicative M) := fun x => ⟨k, hk x.toAdd⟩
    let t1 : W →* Multiplicative M := MonoidHom.mk' (fun y => Multiplicative.ofAdd (γ (inc y))) fun y z => by
      rw [map_mul, ha _ _ y.2 z.2, ofAdd_add]
    let t2 : W →* Multiplicative M := MonoidHom.mk'
      (fun y => Multiplicative.ofAdd (∑ j, PadicInt.toZModPow k (l j y) • γ (inc (L.s j)))) fun y z => by
        rw [← ofAdd_add, ← Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [Subgroup.coe_mul, (hlj j).1.2 _ y.2 _ z.2, map_add, add_smul]
    have e12 : ∀ i, t2 (L.s i) = t1 (L.s i) := fun i => by
      show Multiplicative.ofAdd (∑ j, PadicInt.toZModPow k (l j (L.s i)) • γ (inc (L.s j))) = _
      simp [(hlj _).2, apply_ite (PadicInt.toZModPow k), t1]
    obtain ⟨t, -, hu⟩ := L.sys.2.2 (Multiplicative M) hp (fun i => t1 (L.s (ProPSurfaceGroupDuality.ga i))) (fun i => t1 (L.s (ProPSurfaceGroupDuality.gb i)))
      (by simp)
    have e : t2 = t1 := (hu t2 ⟨(lc _).comp Multiplicative.ofAdd, fun i => e12 _, fun i => e12 _⟩).trans
      (hu t1 ⟨(hl.comp_continuous cinc).comp Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩).symm
    intro y
    rw [lin]
    simp only [bs]
    exact DFunLike.congr_fun e y
  have eqv : ∀ (v : V) (t : TT L), A.dT t = 0 → bh (A.τ v t) = v • bh t := fun v t h => by
    obtain ⟨y, -, rfl⟩ := A.D_onto t h
    rw [A.τ_D v y ⟨v * y * (v : F)⁻¹, hn v v.2 y y.2⟩ rfl, bD, bD, ← he v (inc y) y.2]
    rfl
  have crs : ∀ y z : V, bh (m (y * z)) = bh (m y) + y • bh (m z) := fun y z => by
    rw [m2, map_add, eqv y _ (m1 z)]
  have z1 : bh (m 1) = 0 := by
    have := crs 1 1
    rw [mul_one, one_smul] at this
    exact left_eq_add.1 this
  refine ⟨fun v => bh (m v), isLocallyConstant_of_mul_open_invariant _ (inc '' {w : W | bh (m (inc w)) = 0}) ?_ ⟨1, by simpa using z1, map_one _⟩ ?_,
    crs, fun n h1 h2 => ?_⟩
  · have h1 : IsOpen {w : W | bh (m (inc w)) = 0} := by
      have e : (fun w : W => bh (m (inc w))) =
          fun w : W => ∑ j, PadicInt.toZModPow k (l j w) • (bh.comp E) (cl L (Pi.single j 1)) :=
        funext fun w => by rw [m3 (inc w) w rfl, ← lin]; rfl
      have := lc (fun j => (bh.comp E) (cl L (Pi.single j 1))) {0}
      rw [← e] at this
      exact this
    have h2 := (hW.isOpenMap_subtype_val _ h1).preimage (continuous_subtype_val (p := fun y : F => y ∈ V))
    convert h2 using 1
    ext v
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, congrArg Subtype.val e⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, Subtype.ext e⟩⟩
  · rintro y _ ⟨w, hw, rfl⟩
    show bh (m (y * inc w)) = bh (m y)
    rw [crs, hw, smul_zero, add_zero]
  · show bh (m n) = _
    rw [m3 n ⟨n, h1⟩ rfl, m4 _ h2, map_smul, bD, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rfl
end

variable (p)
theorem equivariantExtension_holds : HighFloorsToFiniteModules p := by
  intro H0 F _ _ _ _ _ _ ρ V N U c hP hV hUV hNV hT ⟨i0, hi0⟩ M _ _ _ ⟨k, hk⟩ ho ht β hl ha he
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨X, γ, x1, x2, x3, x4, x5, x6, x7⟩ := equivariant_hom_extends_to_open_subgroup _ hT.1 ho ht β hl ha he
  obtain ⟨i1, hi1⟩ := hT.2.2.2.2 X x1 x2
  have anti : Antitone fun i : ℕ => (U i).subgroupOf V := antitone_nat_of_succ_le fun i => (hT.2.2.2.1 i).2.2.1
  have hX : (U (max i0 i1)).subgroupOf V ≤ X := le_trans (anti (le_max_right _ _)) hi1
  obtain ⟨L, A, hC⟩ := hi0 _ (le_max_left i0 i1)
  obtain ⟨k1, k2, -, k4⟩ := hT.2.2.2.1 (max i0 i1)
  have hW : IsOpen (U (max i0 i1) : Set F) := by
    have := hV.isOpenMap_subtype_val _ k2
    convert this using 1
    ext y
    exact ⟨fun h => ⟨⟨y, hUV _ h⟩, h, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩
  obtain ⟨φ, f1, f2, f3⟩ := exists_crossedHom_extending_prime_pow_smul A N c k hW (hUV _)
    (fun v hv y hy => k1.conj_mem ⟨y, hUV _ hy⟩ hy ⟨v, hv⟩) hC M hk (fun y hy => x3 y (hX hy)) γ x4
    (fun y z hy hz => x5 y (hX hy) z (hX hz)) fun y z hz => x6 y z (hX hz)
  exact ⟨φ, f1, f2, fun n hn => by rw [f3 n (k4 hn) hn, x7 n hn]⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
