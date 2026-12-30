import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.SmoothVector

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Topology Filter
open mixedEmbedding (mixedSpace)
open Bounded (Grows IsBump IsKernel IsLip spread)
open Grand.Cusp (IsForm Decays)
open scoped Classical

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {S : Finset (Place E)} {α : Place E → Fin n → ℂ}
  {f : GA n E → ℂ} (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E))

lemma grows_all {φ : Fn n E} (h : 2 ≤ n → ∀ s, Grows s φ → Grows (s - (n : ℝ)⁻¹) φ) (s) : Grows s φ := by
  have easy (s) (h : ∀ t : Fin n → ℝ, 0 ≤ s * spread t) : Grows s φ := fun _ _ =>
    ⟨‖φ‖, fun t _ _ _ => (φ.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (h t)))⟩
  obtain small | two := lt_or_ge n 2
  · exact easy s fun t => by
      rw [(Bounded.spread_le le_rfl fun i j => by simp [show i = j by omega]).antisymm (Bounded.spread_nonneg (t := t)),
        mul_zero]
  obtain ⟨m, le⟩ : ∃ m : ℕ, 0 ≤ s + m * (n : ℝ)⁻¹ := (exists_nat_ge (-s * n)).imp fun m le =>
    neg_le_iff_add_nonneg'.1 ((le_mul_inv_iff₀ (by positivity)).2 le)
  induction m generalizing s with
  | zero => exact easy s fun _ => mul_nonneg (by simpa using le) Bounded.spread_nonneg
  | succ m ih => simpa using h two _ (ih (s + (n : ℝ)⁻¹) (by push_cast at le; linarith))

theorem exists_hasCharacter (c : IsForm S α f) (ne : f ≠ 0) : ∃ N ≠ 0, ∃ (μ : Bool → Fin n → ℂ) (φ : Fn n E),
    φ ≠ 0 ∧ (IsForm S α φ ∧ HasLevel N φ ∧ Decays φ) ∧ (∀ x, ∃ f, IsOrbit ι φ x f ∧ HasCharacter μ f) ∧
    ∀ D ∈ envelope n, ∃ ψ : Fn n E, Takes ι D φ ψ ∧ IsForm S α ψ ∧ HasLevel N ψ ∧ Decays ψ := by
  obtain ⟨N, nz, φ₀, ne, form, level⟩ := exists_levelled c ne
  obtain ⟨B, closed, mem⟩ := exists_like N φ₀
  obtain ⟨ω, central⟩ := Grand.Cusp.exists_character S α
  obtain ⟨v⟩ : Nonempty (Place E) :=
    (Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField E)).elim fun p h => ⟨⟨p, h.2, h.1⟩⟩
  have stable {T} (k : Keeps T) (ψ) (m : ψ ∈ B) : T ψ ∈ B := (mem _).2 (((mem ψ).1 m).keeps k)
  have forms (ψ) (m : ψ ∈ B) : IsForm S α ψ := by
    obtain ⟨c, -, u, e⟩ := (mem ψ).1 m
    refine ⟨⟨ψ.continuous, ⟨_, ψ.norm_coe_le_norm⟩, c.1, c.2⟩, fun p out => ?_⟩
    have s := satake_iff.1 (form.satake p out)
    exact satake_iff.2 ⟨u p s.1, fun j => e _ (.hecke p j s.1) _ (s.2 j)⟩
  let := borel (GL (Fin n) ℂ)
  have : BorelSpace (GL (Fin n) ℂ) := ⟨rfl⟩
  obtain ⟨b, bump, β, kernel, lip, T₁, g₁, T₂, g₂, T₃, g₃, e₁, e₂, compact, φ, m, ne, l, fixed⟩ :=
    exists_fixed ι (z := primeIdele v) (c := ω (primeIdele v))
      ((Real.log_pos (one_lt_pnorm' v)).trans_eq (pos_primeClass v).symm)
      (fun ψ m => ⟨((mem ψ).1 m).1, DFunLike.ext _ _ fun g => by
        rw [rightBy_apply, ← commute_centre, central _ (forms ψ m)]; rfl⟩) stable nz (fun ψ m => ((mem ψ).1 m).2.1) closed
      ((mem φ₀).2 ⟨⟨form.left, form.cuspidal⟩, level, fun _ => id, fun _ _ _ => id⟩) ne
  obtain ⟨T, g, eT⟩ : ∃ T ∈ good ι, T = l • (T₁ * T₂ * T₃) :=
    ⟨_, Subalgebra.smul_mem _ (mul_mem (mul_mem g₁ g₂) g₃) l, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : Submodule ℂ (Fn n E), ∀ φ, φ ∈ M ↔ T φ = φ ∧ φ ∈ B :=
    ⟨Module.End.eigenspace T.1 1 ⊓ B, by simp⟩
  have : FiniteDimensional ℂ M := by
    refine .of_isCompactOperator_id ?_
    have : IsCompactOperator (Subtype.val : M → _) := by
      convert (compact.comp_clm (M.subtypeL.codRestrict _ fun φ => ((eM _).1 φ.2).2)).smul l using 1
      exact funext fun φ => (eT ▸ ((eM _).1 φ.2).1).symm
    exact this.codRestrict (V := M) (·.2)
      ((Set.ext eM : (M : Set (Fn n E)) = {φ | T φ = φ} ∩ B) ▸ (isClosed_eq T.continuous continuous_id).inter closed)
  have der (D) (d : D ∈ envelope n) : ∃ A ∈ good ι, ∀ φ ∈ M, Takes ι D φ (A φ) := by
    obtain ⟨A, a, e⟩ := exists_conv ι .haar (map_continuous ι) (D b).continuous_on (envelope_bumps d b bump)
    refine ⟨A * (l • (T₂ * T₃)), mul_mem a (Subalgebra.smul_mem _ (mul_mem g₂ g₃) l), fun φ m => ?_⟩
    convert takes_smoothed ι .haar d bump (l • T₂ (T₃ φ)) using 1
    · rw [← e₁, map_smul]; exact congrArg _ (eT ▸ ((eM _).1 m).1).symm
    · exact funext (e _)
  choose A gA takes using fun e c => der _ (capAt_envelope (n := n) e c)
  have keep (e c φ) (m : φ ∈ M) : A e c φ ∈ M := by
    have t := g.2.2 e c _ _ (takes e c φ m)
    rw [((eM _).1 m).1] at t
    exact (eM _).2 ⟨t.unique (takes e c φ m), stable (gA e c).1 _ ((eM _).1 m).2⟩
  obtain ⟨φ, m, ne, common⟩ := exists_common (fun T => ∃ e c, A e c = T) M
    ((Submodule.ne_bot_iff _).2 ⟨φ, (eM _).2 ⟨eT ▸ fixed, m⟩, ne⟩) (by rintro _ ⟨e, c, rfl⟩; exact keep e c) (by
      rintro φ m _ _ ⟨e, c, rfl⟩ ⟨e', c', rfl⟩
      exact (takes e c _ (keep e' c' φ m)).unique ((gA e' c').2.2 e c _ _ (takes e c φ m)))
  choose value eigen using fun e c => common _ ⟨e, c, rfl⟩
  obtain ⟨fixed, inB⟩ := (eM _).1 m
  have grows := grows_all (φ := φ) fun two s h => by
    have i := stable g₃.1 _ inB
    have d := forms _ i
    have := (g₃.2.1 s _ h).conv two d.continuous d.left ((isCuspidal_iff d.continuous d.left).2 d.cuspidal) kernel lip
    rw [← e₂ _ i] at this
    rw [← fixed, eT]
    exact (Subalgebra.smul_mem _ g₁ l).2.1 _ _ this
  have nice {A} (a : A ∈ good ι) : IsForm S α (A φ) ∧ HasLevel N (A φ) ∧ Decays (A φ) :=
    have i := stable a.1 _ inB
    ⟨forms _ i, ((mem _).1 i).2.1, (Grand.Cusp.decays_iff (forms _ i).left).2 fun s => a.2.1 s _ (grows s)⟩
  choose F orbit _ using takes false 0 φ m
  have eq (x e c) : capAt (leftFunDerivation (n := n) e) c • F x = value e c • F x := by
    obtain ⟨f, p, q⟩ := takes e c φ m x
    obtain rfl : f = F x := Weights.ext_on fun g => (p g).trans (orbit x g).symm
    exact Weights.ext_on fun g => (q g).trans (by rw [eigen, map_smul, p]; rfl)
  obtain ⟨x, hx⟩ : ∃ g, φ g ≠ 0 := DFunLike.ne_iff.1 ne
  choose μ roots using fun e => exists_parameters (f := F x) (fun z => hx (by simpa [z] using (orbit x 1).symm)) (eq x e)
  refine ⟨N, nz, μ, φ, ne, nice (one_mem _), fun x => ⟨F x, orbit x, fun e c => roots e c ▸ eq x e c⟩, fun D d => ?_⟩
  obtain ⟨A, a, t⟩ := der D d
  exact ⟨A φ, t φ m, nice a⟩

theorem exists_equiv [IsTotallyComplex E] (d : Module.finrank ℚ E = 2) (w : {w : InfinitePlace E // w.IsComplex}) :
    ∃ ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E), ∀ g i j, (ι g i j).2 w = g i j := by
  have : IsEmpty {w : InfinitePlace E // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have : Subsingleton {w : InfinitePlace E // w.IsComplex} := Fintype.card_le_one_iff_subsingleton.1 (by
    have := IsTotallyComplex.finrank E
    rw [InfinitePlace.nrComplexPlaces] at this
    omega)
  let e : ℂ ≃+* mixedSpace E :=
    { toFun z := (0, fun _ => z)
      invFun x := x.2 w
      left_inv _ := rfl
      right_inv x := Prod.ext (Subsingleton.elim _ _) (funext fun u => congrArg x.2 (Subsingleton.elim w u))
      map_mul' _ _ := Prod.ext (Subsingleton.elim _ _) rfl
      map_add' _ _ := Prod.ext (Subsingleton.elim _ _) rfl }
  have c : Continuous e := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have c' : Continuous e.symm := (continuous_apply w).comp continuous_snd
  exact ⟨Units.mapContinuousMulEquiv ⟨e.mapMatrix.toMulEquiv, continuous_id.matrix_map c, continuous_id.matrix_map c'⟩,
    fun _ _ _ => rfl⟩

end FormsAsCovers.Infinity.Capelli
