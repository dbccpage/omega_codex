import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.FormComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Boundary

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Filter

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {χ : S.X} {x : S.Pos A} {F : S.Frames} (D : X.Kur F.blocks)

local notation "𝐫" => IsJet.r (C := C) (A := A)

variable (X) in
theorem nonempty_test (h : χ ∈ S.clean) : ∃ (W : Finset (Marked p)) (d : ℕ) (e : Fin d → _) (T : Test X (Subtype.val : W → _) e), evC X χ T.f ≠ 0 := by
  let _ := (evC X χ).toAlgebra
  have : ∀ u, FiniteDimensional C (universalCocycles (X.univ.loc (X.place u)) (evC X χ) ∅) := fun u => (((univ_rep X).base C).isTate (X.place u)).finrank_contCocycles.1
  let f : (∀ u, universalCocycles (X.univ.loc (X.place u)) (evC X χ) ∅) →ₗ[C] Ω S → C := ⟨⟨fun x => whole fun u g => (x u).1 (de X u g), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have := Submodule.finiteDimensional_of_le (show LocalCohomologyAboveP X (evC X χ) ≤ LinearMap.range f from fun y m =>
    ⟨fun u => ⟨fun g => part u y ((de X u).symm g), (comp_de_mem_universalCocycles_iff X _ u _).1 (by simpa using ((mem_Lc X _).1 m u).1)⟩, part_ext fun u g => (congrArg (part u y) ((de X u).symm_apply_apply g) :)⟩)
  obtain ⟨e, co⟩ := exists_coords (LocalCohomologyAboveP X (evC X χ))
  obtain ⟨W, l, -, lg⟩ := exists_large X h co X.level.toIsPrimeSet
  exact ⟨W, _, e, exists_test X h co l (lg _ l fun q => ⟨q, rfl⟩)⟩

theorem exists_perm {I} (h : pl (v₀ x) I ≠ 0) : ∃ π : Equiv.Perm S.Slot, ∀ k, (I (π k)).1 = k.1 := by
  rw [pl, det_apply'] at h
  obtain ⟨π, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨π, fun k => by_contra fun n => right_ne_zero_of_mul h (Finset.prod_eq_zero (Finset.mem_univ k) (v₀_off n))⟩

theorem ctr_plucker_eq_zero_of_ne {I : S.Slot → Ω S} (h : ∀ k, (I k).1 = k.1) {l : S.Slot} {ω : Ω S} (n : ω.1 ≠ l.1) : ctr (pl (v₀ x)) I l ω = 0 := by
  by_contra z
  obtain ⟨π, e⟩ := exists_perm z
  have := Equiv.sum_comp π fun k => if (update I l ω k).1 = ω.1 then 1 else 0
  simp only [e] at this
  exact this.not_lt (Finset.sum_lt_sum (fun k _ => by by_cases e : k = l <;> simp [e, h, n.symm]) ⟨l, by simp [n.symm]⟩)

variable {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} (M : S.Comp ρ) (l : ∀ χ ∈ S.gen, IsLift X χ (flat.toLinearMap ∘ₗ M.m χ))
  (t : ∀ χ ∈ S.gen, ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → IsProportionalOn χ Q D (flat.toLinearMap ∘ₗ M.m χ))
include l t

theorem exists_bounded (h : χ ∈ S.clean) (s) : ∃ (Z : S.X → (S.Slot → Ω S) → A) (f : S.X → C) (d : ℕ) (e : Fin d → Ω S),
    (∀ I, S.Over X.W.ι (Z · I)) ∧ (∀ᶠ χ in S.E.near C, ∀ I, Bd fun n => 𝐫 (Z (S.seq χ n) I)) ∧
    Chars.Hol f ∧ f ≠ 0 ∧ ∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∃ (x : S.Pos A) (u : A),
      (∀ b, F.blocks.half s b χ = .span A (.range fun k => x ⟨b, k⟩)) ∧ Z χ = u • pl ((flat.toLinearMap ∘ₗ M.m χ) ∘ S.vec x) ∧
      (f χ ≠ 0 → 𝐫 u ≠ 0 ∧ ∃ I, pl (v₀ x) (e ∘ I) ≠ 0) := by
  obtain ⟨W, d, e, T, f0⟩ := nonempty_test X h
  obtain ⟨θ, a, ov, a0, near, -⟩ := D.bdry _ T.lines s
  have oe : ∀ a, S.Over X.W.ι (evA X · a) := fun a =>
    (over_val X (Bdry.isOver_algebraMap a)).congr ((Edge.val_algebraMap (E := S.E) X.point).mono fun _ h => h a)
  refine ⟨fun χ I => algebraMap C A (evC X χ (T.f * a)) * ∑ J, evA X χ (T.Ψ I J) * S.E.val X.ι (θ J) χ, _, d, e, fun I =>
    .mul (fun μ => oe (T.f * a) (μ ∘ₗ Algebra.linearMap C A ∘ₗ (𝐫).toLinearMap)) (.sum _ fun J _ => (oe _).mul (over_val X (ov J))),
    ?_, hol_evC (T.f * a), ne_iff.2 (exists_ev_ne X fun ⟨k, z⟩ => ?_), ?_⟩
  · filter_upwards [eventually_all.2 fun J => Site.tendsto_holNear ((over_val X (ov J)).holNear X.W.point (𝐫).toLinearMap)] with χ k I
    have c := fun a => Site.tendsto_reg (P := (Classical.ofNonempty : BallNeighbourhood χ)) (.of_hol (hol_evC (X := X) a))
    simp only [map_mul 𝐫, map_sum, AlgHom.commutes]
    exact ((c (T.f * a)).mul (tendsto_finset_sum .univ fun J _ => (c (T.Ψ I J)).mul (k J))).isBigO_one C
  · have inj := Edge.algebraMap_injective (E := S.E) (Λ := X.Λ)
    refine f0 (IsNilpotent.map ⟨k, (map_eq_zero_iff _ inj).1 ?_⟩ _).eq_zero
    exact (pow_mem ((nilpotent_or X _).resolve_left (mt (IsNilpotent.map_iff inj).1 a0)) k).2 _ (by rw [← map_pow, ← map_mul, ← mul_pow, z, map_zero])
  filter_upwards [near, exists_half F s] with χ near half g
  obtain ⟨x, ind, sp⟩ := half g
  by_cases z : evC X χ (T.f * a) = 0
  · exact ⟨x, 0, sp, by rw [z]; ext; simp, (absurd z ·)⟩
  obtain ⟨f0, a0⟩ := mul_ne_zero_iff.1 (map_mul (evC X χ) _ _ ▸ z)
  have mh : ∀ k, x k ∈ F.blocks.half s k.1 χ := fun k => (sp _).ge (Submodule.subset_span ⟨k.2, rfl⟩)
  have mz := fun k => F.blocks.half_le _ _ _ (mh k)
  obtain ⟨u, hu⟩ := T.Z_eq g D f0 (l χ g) (t χ g _ T.lines)
  obtain ⟨v, hv : ∀ J, evA X χ a * _ = _⟩ := near g x mh
  obtain ⟨J, uJ⟩ := (T.unit_iff g D f0 mz).2 (exists_pl_ne_zero ind)
  have ua : IsUnit (evA X χ a) := (CrystallineBlocks.isUnit_iff C).2 a0
  obtain ⟨v, rfl⟩ : IsUnit v := isUnit_of_mul_isUnit_left (hv J ▸ ua.mul uJ)
  refine ⟨x, _, sp, funext fun I => ?_, fun _ => ⟨(CrystallineBlocks.isUnit_iff C).1 ((((Ne.isUnit z).map (algebraMap C A)).mul (v⁻¹.isUnit.mul ua)).mul u.isUnit), ?_⟩⟩
  · rw [mul_smul, ← (hu x mz).1, Pi.smul_apply, T.Z_apply, Finset.smul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by rw [← v.inv_mul_eq_iff_eq_mul.2 (hv J), smul_eq_mul]; ring
  obtain ⟨J, ne⟩ := T.form_ne f0 mz ind
  exact (Finset.exists_ne_zero_of_sum_ne_zero ne).imp fun I h => right_ne_zero_of_mul h.2

set_option maxHeartbeats 800000 in
theorem isTest : F.blocks.IsTest X.W.ι M := by
  refine ⟨fun χ₀ h P w sec => ?_, fun s b => ?_⟩
  · obtain ⟨W, d, e, T, f0⟩ := nonempty_test X (h.elim (·.1) fun ⟨_, h⟩ => h.clean)
    choose! U hU using fun χ (g : χ ∈ S.gen) f0 => T.Z_eq g D f0 (l χ g) (t χ g _ T.lines)
    have U0 := fun χ => (CrystallineBlocks.isUnit_iff C).1 (U χ).isUnit
    have rg : ∀ a, P.Reg (evC X · a) := fun a => .of_hol (hol_evC a)
    have mz : ∀ x : S.X → S.Pos A, (∀ k : S.Slot, P.Sec (F.blocks.hi k.1) (x · k)) → ∀ᶠ χ in P.ballZariskiNhds, evC X χ T.f ≠ 0 ∧ ∀ k, x χ k ∈ S.Z k.1 χ := fun x s =>
      ((rg _).ne f0).and (eventually_all.2 fun k => (s k).2.mono fun _ h => F.blocks.hi_le _ _ h)
    obtain ⟨a, ra, ea⟩ := reg_of_positions (n := Finset W) F h P (fun χ => (𝐫 (U χ))⁻¹) fun x s => by
      choose G rG eG using D.hol _ T.lines χ₀ h P x s
      refine ⟨fun J χ => 𝐫 (G J χ), fun J => ⟨Site.reg_linear (rG J) (𝐫).toLinearMap, fun χ => (evC X χ T.f)⁻¹ * form T.δ (evC X χ) (v₀ (x χ) · ∘ e) J,
        ((rg _).inv f0).mul (.sum _ fun I _ => (rg _).mul ?_), ?_⟩, ?_⟩
      · have : ∀ k ω, P.Reg fun χ => v₀ (x χ) k ω := fun ⟨b, k⟩ ⟨c, g⟩ => by
          obtain rfl | n := eq_or_ne c b
          · simp only [v₀_on]; exact Site.reg_red (s ⟨c, k⟩) g
          · exact (BallNeighbourhood.Reg.const 0).congr (.of_forall fun _ => (v₀_off (by exact n)).symm)
        simp only [pl, det_apply']
        refine .sum _ fun π _ => (BallNeighbourhood.Reg.const _).mul ?_
        rw [← Finset.prod_fn]; exact (P.regularFunctions₂ C).prod_mem fun k _ => this k _
      · filter_upwards [mz x s, eG J] with χ m k g
        have := U0 χ
        rw [eq_inv_mul_iff_mul_eq₀ m.1, ← mul_assoc, ← k.1 g, (hU χ g m.1 _ m.2).2]; field_simp
      filter_upwards [mz x s, eventually_all.2 eG] with χ m k ind
      exact (T.acyclic m.1 m.2 ind).imp fun J ac => (CrystallineBlocks.isUnit_iff C).1 ((k J).2 ind ac)
    choose G rG eG using D.hol _ T.lines χ₀ h P (fun χ k => w k.1 k.2 χ) fun _ => sec _ _
    refine ⟨fun χ => (𝐫 (U χ))⁻¹ • (U χ).1, fun χ => by simp [U0], fun I => ⟨fun χ => a χ • ∑ J, evA X χ (T.Ψ I J) * G J χ,
      ra.smul (.sum _ fun J _ => (BallNeighbourhood.Reg.of_hol (X.point.hol_ev (p := p) _)).mul (rG J)), ?_⟩⟩
    filter_upwards [mz (fun χ k => w k.1 k.2 χ) fun _ => sec _ _, eventually_all.2 eG, ea] with χ m k ea g
    simp only [← (k _).1 g]
    rw [← T.Z_apply, (hU χ g m.1 _ m.2).1, ← ea g, smul_mul_assoc]; rfl
  obtain em | ⟨χ₁, h⟩ := S.gen.eq_empty_or_nonempty
  · exact ⟨0, 0, 0, by simp, by simp, by simp, _, hol_evC (X := X) 1, ne_iff.2 ⟨1, by simp⟩, by simp [em]⟩
  obtain ⟨Z, f, _, e, ov, bdd, hol, f0, near⟩ := exists_bounded D M l t h.1 s
  obtain ⟨N, nN, H⟩ := near.exists_mem
  choose! x u sp eZ ne using H
  obtain ⟨d, I, j, ok, all⟩ : ∃ (d : ℕ) (I : Fin d → S.Slot → Ω S) (j : Fin d → Fin (S.a b.1)), (∀ i k, (I i k).1 = k.1) ∧
      ∀ J : S.Slot → _, (∀ k, (e (J k)).1 = k.1) → ∀ k, ∃ i, I i = e ∘ J ∧ j i = k := by
    obtain ⟨d, ⟨q⟩⟩ := Finite.exists_equiv_fin ({J : S.Slot → _ // ∀ k, (e (J k)).1 = k.1} × Fin (S.a b.1))
    exact ⟨d, fun i => e ∘ (q.symm i).1.1, fun i => (q.symm i).2, fun i => (q.symm i).1.2, fun J h k => ⟨q (⟨J, h⟩, k), by simp⟩⟩
  have : ∀ i, ∀ χ ∈ N, χ ∈ S.gen → ∃ w : S.V A, flat (M.m χ w) = ctr (Z χ) (I i) ⟨b, j i⟩ ∧ (∀ c, w c ∈ F.blocks.half s c χ) ∧
      ∀ c g, red C (w c) g = 𝐫 (u χ) * ctr (pl (v₀ (x χ))) (I i) ⟨b, j i⟩ ⟨c, g⟩ := fun i χ n g => by
    have mh : ∀ k, x χ k ∈ F.blocks.half s k.1 χ := fun k => (sp χ n g _).ge (Submodule.subset_span ⟨k.2, rfl⟩)
    have := Submodule.smul_mem _ (u χ) (ctr_plucker_mem_span (y := (flat.toLinearMap ∘ₗ M.m χ) ∘ S.vec (x χ)) (I := I i) ⟨b, j i⟩)
    rw [Set.range_comp, ← Submodule.map_span] at this
    obtain ⟨w, m, ew⟩ := this
    have m : ∀ c, w c ∈ F.blocks.half s c χ := fun c => (Submodule.span_le (p := .pi .univ (F.blocks.half s · χ))).2
      (Set.range_subset_iff.2 fun k c _ => vec_mem (Z := (F.blocks.half s · χ)) mh k c) m c trivial
    refine ⟨w, by rw [eZ χ n g]; exact ew, m, fun c a => (congrFun ((l χ g w).2 fun c => F.blocks.half_le _ _ _ (m c)) ⟨c, a⟩).symm.trans ?_⟩
    rw [ew, ctr, ← (l χ g).pl fun k => F.blocks.half_le _ _ _ (mh k), ← map_mul]; rfl
  choose! w ew mw rw using this
  refine ⟨d, fun i χ => flat.symm (ctr (Z χ) (I i) ⟨b, j i⟩), w, fun _ _ _ => ov _, ?_, ?_, f, hol, f0, ?_⟩
  · exact bdd.mono fun χ h i g => h _
  · filter_upwards [nN] with χ n g i
    exact ⟨flat.eq_symm_apply.2 (ew i χ n g), fun c => ⟨mw i χ n g c, fun k => funext fun a => by rw [rw i χ n g, ctr_plucker_eq_zero_of_ne (ok i) k]; simp⟩⟩
  filter_upwards [nN] with χ n g z
  obtain ⟨u0, J, z⟩ := ne χ n g z
  obtain ⟨π, hπ⟩ := exists_perm z
  have z : pl (v₀ (x χ)) (e ∘ J ∘ π) ≠ 0 := (plucker_perm (I := e ∘ J) π).trans_ne (mul_ne_zero (π.sign.isUnit.map (Int.castRingHom C)).ne_zero z)
  rintro _ ⟨y, m, rfl⟩
  replace m := (sp χ n g b).le m
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c y _ a => convert Submodule.smul_mem _ (𝐫 c) a; ext; simp
  | mem _ m =>
    obtain ⟨k, rfl⟩ := m
    rw [show red C (x χ ⟨b, k⟩) = LinearMap.funLeft C C (⟨b, ·⟩) (v₀ (x χ) ⟨b, k⟩) from funext fun g => (v₀_on b k g).symm,
      ← Submodule.smul_mem_iff _ z, ← _root_.map_smul, ← sum_smul_ctr_pl, map_sum]
    refine sum_mem fun ⟨c, k⟩ _ => ?_
    rw [_root_.map_smul]; refine Submodule.smul_mem _ _ ?_
    obtain rfl | nc := eq_or_ne b c
    · obtain ⟨i, eI, rfl⟩ := all (J ∘ π) hπ k
      rw [← eI]; exact (Submodule.smul_mem_iff _ u0).1 (Submodule.subset_span ⟨i, funext (rw i χ n g b)⟩)
    · convert Submodule.zero_mem _; exact funext fun g => ctr_plucker_eq_zero_of_ne (I := e ∘ J ∘ π) hπ (by exact nc)

end ArtinSoluble.L.Crys.PositionCondition
