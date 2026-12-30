import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UniformiserRoots.Part01

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section

theorem exists_compatible_roots {L : Type} [Field L] [IsAlgClosed L] (t : L) :
    ∃ ρ : ℕ+ → L, ρ 1 = t ∧ ∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m := by
  choose g hg using fun (x : L) (n : ℕ) => IsAlgClosed.exists_pow_nat_eq x n.succ_pos
  let R : ℕ → L := fun n => Nat.rec t (fun k x => g x k) n
  have h1 : ∀ n j : ℕ, ∃ c : ℕ, (n + j).factorial = n.factorial * c ∧ R (n + j) ^ c = R n := by
    intro n j
    induction j with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨c, h2, h3⟩ := ih
      refine ⟨(n + j + 1) * c, by rw [← add_assoc, Nat.factorial_succ, h2]; ring, ?_⟩
      rw [pow_mul, ← h3]
      exact congrArg (· ^ c) (hg (R (n + j)) (n + j))
  refine ⟨fun m => R m ^ ((m : ℕ) - 1).factorial, hg t 0, fun m m' => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right (m : ℕ) m'.pos)
  obtain ⟨c, h2, h3⟩ := h1 m j
  show (R (m * m' : ℕ+) ^ _) ^ _ = R m ^ _
  rw [← h3, ← hj, PNat.mul_coe, ← pow_mul, ← pow_mul]
  congr 1
  refine Nat.eq_of_mul_eq_mul_left m.pos ?_
  rw [← hj, ← Nat.mul_factorial_pred m.pos.ne', ← Nat.mul_factorial_pred (Nat.mul_pos m.pos m'.pos).ne'] at h2
  linear_combination h2

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem exists_openNormal_dvd_of_pow_mem {x : F} (hx : ProfinitePowInjective x) (m : ℕ+) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ ∀ a : ℕ, x ^ a ∈ N → (m : ℕ) ∣ a := by
  obtain ⟨e, he, h1, -⟩ := exists_profiniteIntHom_range_eq_procyclic x
  have hc : IsClosed ((fun u : ProfiniteInt₂ => e (Multiplicative.ofAdd u)) '' {u : ProfiniteInt₂ | profiniteIntToZMod m u = 0}ᶜ) :=
    (((isOpen_discrete {0}).preimage (continuous_profiniteIntToZMod m)).isClosed_compl.isCompact.image
      (he.comp continuous_ofAdd)).isClosed
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hc.isOpen_compl (by
    rintro ⟨u, hu, h2⟩
    exact hu (by rw [hx u 0 1 ⟨e, he, h1, h2⟩ ⟨e, he, h1, map_one e⟩]; exact map_zero _))
  refine ⟨N.toSubgroup, N.isOpen', N.isNormal', fun a ha => ?_⟩
  by_contra hd
  refine hN ha ⟨a, fun h2 => hd ?_, by rw [← h1]; exact profiniteIntHom_natCast e a⟩
  rwa [Set.mem_setOf_eq, map_natCast, ZMod.natCast_eq_zero_iff] at h2

theorem ful_of_pwA_unit {y w : F} {u : ProfiniteInt₂ˣ} (hy : ProfinitePowInjective y) (h : PwA y u w) : ProfinitePowInjective w := fun _ _ v ha hb =>
  (Units.mul_right_inj u).1 (hy _ _ v (profinitePow_trans h ha) (profinitePow_trans h hb))

variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem exists_fixed_root_valuation_pow_eq (π : GaM M →* F) (hc : Continuous π) (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {t : M} (ht : IsUnif V t) {γ : GaM M}
    (hγ : stabilisesValuationRing O γ) (hf : ProfinitePowInjective (π γ)) (m : ℕ+) :
    ∃ r : AlgebraicClosure M, r ≠ 0 ∧ (∀ δ : GaM M, π δ = 1 → δ r = r) ∧
      O.valuation r ^ (m : ℕ) = O.valuation (algebraMap M (AlgebraicClosure M) t) := by
  have := charZero_of_algebra_padicClosure p (M := M)
  have := isGalois_algebraicClosure_of_padicClosure p (M := M)
  obtain ⟨N, hNo, hNn, hγN⟩ := exists_openNormal_dvd_of_pow_mem hf m
  set H : Subgroup (GaM M) := N.comap π
  have hHo : IsOpen (H : Set (GaM M)) := hNo.preimage hc
  have hHn : H.Normal := hNn.comap π
  have hHc : IsClosed (H : Set (GaM M)) := H.isClosed_of_isOpen hHo
  set L := IntermediateField.fixedField H
  have hLH : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hfd : FiniteDimensional M L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hLH]; exact hHo)
  have hgal : IsGalois M L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hLH]; exact hHn)
  obtain ⟨sL, e, hsL, hsL0, -, -, hv, -, -, hact, htriv, -⟩ := stabiliser_action_finite_level hO ht L
  have hk := algebraMap_const_mem_of_comap_eq₂ V hO
  obtain ⟨c, hce, hcs⟩ := hact γ hγ
  have h1 := acts_npow hk hγ hsL0 hcs e
  rw [hce] at h1
  have h2 := htriv (γ ^ e) (stabilisesValuationRing_pow hγ _) h1
  have h3 : γ ^ e ∈ H := by
    rw [← hLH]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h2 x hx
  have h4 : π γ ^ e ∈ N := by
    have : π (γ ^ e) ∈ N := h3
    rwa [map_pow] at this
  obtain ⟨a, rfl⟩ := hγN e h4
  refine ⟨sL ^ a, pow_ne_zero _ hsL0, fun δ hδ => ?_, ?_⟩
  · have hδH : δ ∈ H := by
      show π δ ∈ N
      rw [hδ]
      exact N.one_mem
    rw [map_pow, (IntermediateField.mem_fixedField_iff _ _).1 hsL δ hδH]
  · rw [hv, map_pow, ← pow_mul, mul_comm]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
