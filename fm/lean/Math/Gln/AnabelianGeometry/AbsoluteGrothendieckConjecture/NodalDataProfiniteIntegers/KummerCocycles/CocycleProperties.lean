import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.CocycleExistence

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ NuA)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ+ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ProfiniteInt₂ˣ} {g : ℕ}

theorem continuousOn_profiniteInt_of_locally_modEq {X : Type} [TopologicalSpace X] (f : X → ProfiniteInt₂) (S : Set X)
    (hf : ∀ (m : ℕ+), ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ x' ∈ U, x' ∈ S →
      ex (f x') m ≡ ex (f x) m [MOD m]) : ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_continuous_profiniteIntToZMod fun m => IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ?_)
  obtain ⟨U, hU, hxU, h1⟩ := hf m x x.2
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, fun x' hx' => ?_⟩
  rw [← ex_cast, ← ex_cast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h1 x' hx' x'.2)

theorem continuous_additive_profiniteInt_eq_mul (f : ProfiniteInt₂ → ProfiniteInt₂) (hf : Continuous f) (hadd : ∀ u v : ProfiniteInt₂, f (u + v) = f u + f v)
    (u : ProfiniteInt₂) : f u = u * f 1 := by
  have h0 : f 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linear_combination -this
  have hn : ∀ n : ℕ, f n = n * f 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih => rw [Nat.cast_succ, hadd, ih]; ring
  have hc : Continuous fun v : ProfiniteInt₂ => v * f 1 := continuous_id.mul continuous_const
  exact congrFun (denseRange_natCast_profiniteInt.equalizer hf hc (funext hn)) u

variable {O : ValuationSubring (Fx C.π)} {r : ℕ+ → Fx C.π} {κ : E → ProfiniteInt₂}

theorem kummerCocycle_modEq_of_fixes_root (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O) (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ ex (κ e) m))
    {e e' : E} (he : C.KeepsValuationSubring O e) (he' : C.KeepsValuationSubring O e') {m : ℕ+} (h1 : C.Φ (e⁻¹ * e') (r m) = r m) :
    ex (κ e') m ≡ ex (κ e) m [MOD m] := by
  have h2 : C.Φ e' (r m) = C.Φ e (r m) := by
    conv_rhs => rw [← h1]
    rw [show C.Φ e' = C.Φ e * C.Φ (e⁻¹ * e') by rw [← map_mul, mul_inv_cancel_left]]
    rfl
  exact modEq_of_congruentToConstant_pow hk hε (hκ e' he' m) (h2 ▸ hκ e he m)

theorem continuousOn_kummerCocycle [IsTopologicalGroup E] (hI : IsMaximalUnramifiedTower C ε ι pr y h g)
    (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O) (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ ex (κ e) m)) :
    ContinuousOn κ {e : E | C.KeepsValuationSubring O e} :=
  continuousOn_profiniteInt_of_locally_modEq κ _ fun m e he => ⟨(fun e' => e⁻¹ * e') ⁻¹' {a : E | C.Φ a (r m) = r m},
    (hI.2.2.2.2.2.2.1 (r m)).preimage (continuous_const.mul continuous_id), by simp,
    fun _ h1 he' => kummerCocycle_modEq_of_fixes_root hk hε hκ he he' h1⟩

theorem kummer_cocycle_mul (hχ : CyclotomicCharacterLaws p) (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O)
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hr : ∀ m : ℕ+, r m ≠ 0)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ ex (κ e) m))
    (e e' : E) (he : C.KeepsValuationSubring O e) (he' : C.KeepsValuationSubring O e') : κ (e * e') = κ e + chA p (pr e) * κ e' := by
  have hm : ∀ z : Fx C.π, C.Φ (e * e') z = C.Φ e (C.Φ e' z) := fun z => by rw [map_mul]; rfl
  have h1 : C.KeepsValuationSubring O (e * e') := fun z => by rw [hm, ← he, ← he']
  refine exponent_unique_of_congruentToConstant hk hε (hκ _ h1) fun m => ?_
  rw [hm]
  exact congruentToConstant_ratio_comp_exponent (T1 := C.Φ e) (T2 := C.Φ e') ((hχ.1 _ _).2 rfl) hk ⟨he, tower_act_algebraMap_const hI e⟩ hε (hr m) (hκ e he m) (hκ e' he' m)

theorem kummerCocycle_profinitePow_generator (hχ : CyclotomicCharacterLaws p) (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hι : ι.range = pr.ker) {c : J} (hO : C.IsPlaceWithCyclicStabiliser ι c (y c) O)
    (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hr : ∀ m : ℕ+, r m ≠ 0)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ ex (κ e) m))
    {w0 : F} (h0 : PwA (y c) h w0) (h1 : κ (ι w0) = 1) (a : ProfiniteInt₂) (w : F) (hw : PwA (y c) a w) :
    h * κ (ι w) = a := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, hs, -⟩ := hI.2.2.2.1
  obtain ⟨e, he, he1, rfl⟩ := hw
  obtain rfl := profinitePow_unique ⟨e, he, he1, rfl⟩ h0
  have hK : ∀ u : ProfiniteInt₂, C.KeepsValuationSubring O (ι (e (Multiplicative.ofAdd u))) := fun u =>
    (hO.2 _).2 (profinitePow_mem_procyclic ⟨e, he, he1, rfl⟩)
  have he' : Continuous fun u : ProfiniteInt₂ => e (Multiplicative.ofAdd u) := he.comp continuous_ofAdd
  have h2 := continuous_additive_profiniteInt_eq_mul (fun u : ProfiniteInt₂ => κ (ι (e (Multiplicative.ofAdd u)))) (continuousOn_univ.1
    (continuousOn_profiniteInt_of_locally_modEq _ _ fun m u _ => by
      obtain ⟨N, hN, -, h3⟩ := exists_open_normal_fixing_kernelField hc hs (tower_acts_of_maximalUnramifiedTower hI) (r m)
      refine ⟨(fun u' => (e (Multiplicative.ofAdd u))⁻¹ * e (Multiplicative.ofAdd u')) ⁻¹' N,
        hN.preimage (continuous_const.mul he'), by simp, fun u' h4 _ => kummerCocycle_modEq_of_fixes_root hk hε hκ (hK u) (hK u') ?_⟩
      rw [← map_inv, ← map_mul]
      exact h3 _ h4)) fun u v => by
      have h5 : pr (ι (e (Multiplicative.ofAdd u))) = 1 := MonoidHom.mem_ker.1 (hι ▸ ⟨_, rfl⟩)
      rw [ofAdd_add, map_mul, map_mul, kummer_cocycle_mul hχ hI hk hε hr hκ _ _ (hK u) (hK v), h5, hχ.2.1, one_mul]
  have h6 := h2 h
  rw [h2 a]
  rw [h1] at h6
  linear_combination -a * h6

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
