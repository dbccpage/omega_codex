import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Cocycles.Nodes
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.ChartTransfer
import Mathlib.RingTheory.MvPowerSeries.Rename
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p n : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] {D : Setting p} [CommRing R] [IsCNL R]

theorem DeformedCharacterContinuity.char (s : Seeds D) (a : ℕ) {f : Fin (n + 1) → R0 O n} (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0) {T : Finset D.K.Prime}
    (all : ∀ w ∈ T, w.place.prime s.F' ⊆ D.all.set) {γ : D.K.Prime → 𝔾 p → ℤ_[p]} (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    (φ : FirstStepSeriesRing O n T →+* R) (m : ∀ x, φ (.C (f x)) ∈ maximalIdeal R) (mX : ∀ i, φ (.X i) ∈ maximalIdeal R) (x) :
    PrimitiveCocycles.IsChar s (pPlaces p ∪ D.all.set) (fun g => φ (deformedCharacter s a n f T γ x g)) ∧ ∀ g, φ (deformedCharacter s a n f T γ x g) - 1 ∈ maximalIdeal R := by
  have e (g) : φ (deformedCharacter s a n f T γ x g) = φ.comp MvPowerSeries.C (PrimitiveCocycles.bin O (kindOf s (a + x.1) g) (f x)) *
      (φ (PrimitiveCocycles.bin O (p ^ x.1 * s.γ₁ g) (.X none)) * ∏ v : T, φ (PrimitiveCocycles.bin O (γ v.1 g) (.X (some (x, v))))) := by
    rw [deformedCharacter, φ.map_mul, φ.map_mul, map_prod]; rfl
  simp only [e]
  refine ⟨.times ?_ (.times ?_ (.prod fun v => ?_)), fun g => ?_⟩
  · unfold kindOf; split_ifs
    exacts [PrimitiveCocycles.isChar_bin (hf x) _ (m x) Set.subset_union_left subset_rfl s.anti' s.level.mem,
      PrimitiveCocycles.isChar_bin (hf x) _ (m x) Set.subset_union_left subset_rfl s.anti (Set.empty_subset _)]
  · exact PrimitiveCocycles.isChar_bin (MvPowerSeries.constantCoeff_X _) φ (mX _) Set.subset_union_left subset_rfl (PrimitiveCocycles.anti_mul s.anti₁ _) (Set.empty_subset _)
  · exact PrimitiveCocycles.isChar_bin (MvPowerSeries.constantCoeff_X _) φ (mX _) Set.subset_union_left subset_rfl (hγ v.1 v.2) ((Set.iUnion₂_subset all).trans Set.subset_union_right)
  have mul (a b : R) (h : a - 1 ∈ maximalIdeal R) (k : b - 1 ∈ maximalIdeal R) : a * b - 1 ∈ maximalIdeal R := by
    simpa using Ideal.mul_sub_mul_mem _ h k
  exact mul _ _ (PrimitiveCocycles.bin_mem (hf x) (φ.comp MvPowerSeries.C) (m x) _) (mul _ _ (PrimitiveCocycles.bin_mem (MvPowerSeries.constantCoeff_X _) φ (mX _) _)
    (Finset.prod_induction _ (· - 1 ∈ maximalIdeal R) mul (by simp) fun _ _ => PrimitiveCocycles.bin_mem (MvPowerSeries.constantCoeff_X _) φ (mX _) _))

theorem DeformedCharacterContinuity.cont_k {s : Seeds D} {Q} {ψ : 𝔾 p → R} (h : PrimitiveCocycles.IsChar s Q ψ) : IsCont R fun g : D.k.toSubgroup => ψ g :=
  h.cont.comp (f := fun g : D.k.toSubgroup => ⟨g, s.galois.le g.2.1, g.2.2⟩) (continuous_subtype_val.subtype_mk _)

theorem DeformedCharacterContinuity.cont {χ : Fin (n + 1) → 𝔾 p → R} {E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R} (a : ∀ x, IsCont R fun g : D.k.toSubgroup => χ x g)
    (b : ∀ x y, x ≠ y → IsCont R fun g : D.F.toSubgroup => E x y g) :
    (∀ x y, IsCont R fun g : D.F.toSubgroup => mkR D χ E g.1 x y) ∧ ∀ (v : WildPrime D.K) x, IsCont R fun g : Dec v.1 => χ x g.1.1 := by
  refine ⟨fun x y => ?_, fun v x => (a x).comp (f := fun g : Dec v.1 => ⟨g.1.1, D.K_le_k g.1.2⟩) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  let _ : WithIdeal R := ⟨maximalIdeal R⟩
  have iff {T : Type} [TopologicalSpace T] (u : T → R) : IsCont R u ↔ Continuous u := by
    rw [isCont_self_iff, forall_comm, continuous_iff_continuousAt]
    exact forall_congr' fun t => .symm (tendsto_sub_nhds_zero_iff.symm.trans ((maximalIdeal R).hasBasis_nhds_zero_adic.tendsto_right_iff.trans (by simp)))
  simp only [iff] at a b ⊢
  have k : Continuous fun g : D.k.toSubgroup => rE χ E g x y := by
    simp only [rE, Matrix.of_apply]
    split_ifs with h
    · exact a x
    · exact (b x y h).comp (f := fun g : D.k.toSubgroup => ⟨g, g.2.1⟩) (continuous_subtype_val.subtype_mk _)
    · exact ((((b y x (Ne.symm h)).comp (f := fun g : D.k.toSubgroup => ⟨_, (D.galois_k.conj_mem _ D.c_mem _ g.2).1⟩) (by fun_prop)).mul (a x)).mul (a y)).neg
  have c : Continuous fun g : 𝔾 p => if g ∈ D.E.E then g else g * (complexConjugation p)⁻¹ :=
    continuous_id.if (fun g m => (D.E.E.isClopen.frontier_eq.le m).elim) (by fun_prop)
  refine (k.comp ((c.comp continuous_subtype_val).subtype_mk fun g : D.F.toSubgroup => ?_)).congr fun g => ?_
  · dsimp only [Function.comp]; split_ifs with h
    exacts [⟨g.2, h⟩, MC.ParallelDensity.ChartTransfer₂.mul_c g.2 h]
  · rw [mkR, if_pos (show g.1 ∈ D.F from g.2)]; dsimp only [Function.comp]; split_ifs <;> rfl

variable (n) in
theorem DeformedCharacterContinuity.exists_proj (𝔮 : Ideal R) : ∃ π : MvPowerSeries (Fin n ⊕ Unit) R →+* MvPowerSeries Unit (R ⧸ 𝔮), Function.Surjective π ∧
    (∀ r, π (.C r) = .C (Ideal.Quotient.mk 𝔮 r)) ∧ π (.X (.inr ())) = .X () ∧ ∀ j, π (.X (.inl j)) = 0 := by
  let e : Unit ↪ Fin n ⊕ Unit := .inr
  refine ⟨(MvPowerSeries.map (Ideal.Quotient.mk 𝔮)).comp (MvPowerSeries.killCompl e).toRingHom, ?_, by simp, ?_, fun j => ?_⟩
  · rw [RingHom.coe_comp]
    exact Function.Surjective.comp (Ideal.Quotient.mk_surjective (I := 𝔮)).comp_left fun f => ⟨_, MvPowerSeries.killCompl_rename_app f⟩
  · exact (congrArg (MvPowerSeries.map (Ideal.Quotient.mk 𝔮)) (MvPowerSeries.killCompl_X (e := e) ())).trans (MvPowerSeries.map_X ..)
  · exact (congrArg (MvPowerSeries.map (Ideal.Quotient.mk 𝔮)) (MvPowerSeries.killCompl_X_eq_zero (e := e) (t := .inl j) (by simp [e]))).trans (map_zero _)

theorem DeformedCharacterContinuity.special {V : Type} [CommRing V] [Nontrivial V] [Algebra O R] [Algebra O V] (loc : IsLocalHom (algebraMap O R)) (π : R →+* V) (onto : Function.Surjective π)
    (c : ∀ o, π (algebraMap O R o) = algebraMap O V o) {P : Pl D Unit n R} (Q) (e : P.map π = Q) (sm : ∀ i, P.co i ∈ maximalIdeal R) (t : Q.t = 0) (X : Set (WildPrime D.K))
    (δ : ∀ v ∈ X, ∀ g i, Q.δ v g i = 1) {A : D.Cls} (sol : ∀ᶠ S in far A, conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S ≤ RingHom.ker (P.hom O)) :
    (∀ i, Q.hom O (Ser.X O i) = Q.co i) ∧ RingHom.ker (P.hom O) ≤ RingHom.ker (Q.hom O) ∧ ∃ S : A.Level, parallelDiagonalIdeal O (disc n) X S.1 ≤ RingHom.ker (Q.hom O) := by
  have : IsCNL V := isCNL_of_surjective_of_nontrivial π onto
  have := onto.isLocalHom
  have : IsLocalHom (algebraMap O V) := ⟨fun o u => loc.1 o (isUnit_of_map_unit π _ (c o ▸ u))⟩
  obtain ⟨f, hf⟩ : ∃ f : PlainUniversalRing O D Unit n →ₐ[O] V, ⇑f = π ∘ P.hom O := ⟨.comp ⟨π, c⟩ (P.hom O), rfl⟩
  have : IsLocalHom f := (Ser.isLocalHom_iff f).2 fun i => by rw [hf, Function.comp, Pl.hom, Ser.ev_X sm]; exact map_nonunit π _ (sm i)
  obtain rfl : (uP O D Unit n).map f = Q := by rw [hf, ← e]; exact congrArg (Pl.map π) (Pl.map_hom (O := O) sm)
  refine ⟨Ser.ev_X (Pl.uP_mem f), ?_⟩
  have le : RingHom.ker (P.hom O) ≤ RingHom.ker f := fun r (m : P.hom O r = 0) => by rw [RingHom.mem_ker, hf, Function.comp, m, map_zero]
  obtain ⟨S, sol⟩ := (eventually_map.1 sol).exists
  rw [Pl.hom_map]
  refine ⟨le, S, sup_le (sup_le (le_sup_left.trans (sol.trans le)) (Ideal.span_le.2 fun r h => ?_)) (Ideal.span_le.2 ?_)⟩
  · have k {r} (h : Cond.Eqn O (.diag { modp := True }) (uP O D Unit n).toLoc r) := le (sol (Ideal.mem_sup_right (Ideal.subset_span h)))
    cases h with
    | zero j => exact congrFun t j
    | w => exact k .w
    | tri v g i j h => exact k (.tri v g i j h)
    | chr v g i => exact k (.chr v g i)
    | tors v g j h => exact k (.tors v g j h)
    | wt v g i h a b => exact k (.wt v g i h a b)
    | cut v g i j h => exact k (.cut v g i j h)
    | half v g i j a b => exact k (.half v g i j a b)
    | tie v g i j a => exact k (.tie v g i j a)
    | modp o a b => exact k (.modp o a b)
  · rintro _ ⟨v, m, g, i, rfl⟩
    exact (RingHom.sub_mem_ker_iff f).2 ((δ v m g i).trans (map_one f).symm)

theorem DeformedCharacterContinuity.quiet (s : Seeds D) {a : ℕ} {v : WildPrime D.K} (h : v ∈ LocalAtP.quiet D (a + n)) (g : Dec v.1) (i : Fin (n + 1)) : kindOf s (a + i.1) g.1.1 = 0 := by
  have m : g.1.1 ∈ v.1.place.D ⊓ s.F'.toSubgroup := ⟨g.2, s.galois.le (D.K_le_F g.1.2)⟩
  unfold kindOf; split_ifs with c
  · exact s.triv' _ v.2 _ m
  · exact s.triv _ (Or.imp_right (·.resolve_right (by omega)) h) _ m

end ArtinAllFieldsProofs.GrowthAtP
