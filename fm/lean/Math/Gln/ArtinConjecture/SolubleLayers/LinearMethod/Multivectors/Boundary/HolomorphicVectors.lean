import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ExtensionOfCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem Edge.OverFun.multilinear {C ι A : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [Fintype ι]
    [NormedAddCommGroup A] [NormedSpace C A] {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace C (V i)]
    (σ : ContinuousMultilinearMap C V A) {a : ∀ i, Chars G C → V i} (h : ∀ i, E.OverFun (a i)) : E.OverFun fun χ => σ (a · χ) := by
  classical
  have key {U : Type} [NormedAddCommGroup U] [NormedSpace C U] {n : ℕ} {σ : Chars G C → U [×n]→L[C] A} (hσ : E.OverFun σ)
      {a : Fin n → Chars G C → U} (h : ∀ i, E.OverFun (a i)) : E.OverFun fun χ => σ χ (a · χ) := by
    induction n with
    | zero => exact (hσ.map (ContinuousMultilinearMap.apply C _ A 0)).congr (.of_forall fun χ => congrArg (σ χ) (Subsingleton.elim _ _))
    | succ n ih =>
      have := (hσ.map (continuousMultilinearCurryLeftEquiv C _ A).toLinearIsometry.toContinuousLinearMap).bilin
        (ContinuousLinearMap.coeLM C) (fun f x => f.le_opNorm x) (h 0)
      exact (ih this fun i => h i.succ).congr (.of_forall fun χ => congrArg (σ χ) (Fin.cons_self_tail (a · χ)))
  let b (i : ι) (χ) : ∀ i, V i := Pi.single i (a i χ)
  have := key (.const ((σ.compContinuousLinearMap fun i => .proj i).domDomCongr (Fintype.equivFin ι)))
    (a := fun i => b ((Fintype.equivFin ι).symm i)) fun i => (h _).map (.single C V _)
  simp only [ContinuousMultilinearMap.domDomCongr_apply, Equiv.symm_apply_apply] at this
  simpa [b] using this

namespace Vec

theorem exists_overFun {Λ I : Type} [Fintype I] [DecidableEq I] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {ι : Λ →+* ℂ_[p]}
    (hι : IsPoint ι) {c : ℕ} {A : Pole p I → E.𝔸 Λ} (h : Bdry.Null c A) :
    ∃ a : Chars G ℂ_[p] → M p I, E.OverFun a ∧ ∀ᶠ χ in E.near ℂ_[p], ∀ α, a χ α = E.val ι (A α) χ := by
  classical
  obtain ⟨m, hm⟩ := h.1
  have sm (j : ℕ) : ∀ᶠ α in cofinite, ∀ χ : Chars G ℂ_[p], E.Conv ι c χ → ‖E.val ι (A α) χ‖ ≤ ‖E.t χ‖ ^ j := by
    filter_upwards [h.2 j] with α k χ (H : Bdry.Conv ..)
    have := H.norm_le k
    rwa [H.val_inv_pow_mul (hm α), norm_smul, norm_inv, norm_pow, pow_zero, inv_one, inv_mul_le_one₀ (pow_pos H.pos _)] at this
  have this (χ : Chars G ℂ_[p]) (H : E.Conv ι c χ) : ∃ a : M p I, ∀ α, a α = E.val ι (A α) χ := by
    refine ⟨⟨⟨fun α => E.val ι (A α) χ, continuous_of_discreteTopology⟩, ?_⟩, fun _ => rfl⟩
    rw [cocompact_eq_cofinite]
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε ε0 => ?_
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ε0 H.norm_lt
    exact (sm j).mono fun α k => (k χ H).trans_lt hj
  choose! a ha using this
  obtain ⟨d, B, H⟩ := E.exists_holAt ℂ_[p] hι c
  have o := E.eventually_conv (C := ℂ_[p]) hι c
  obtain ⟨n, le, hn⟩ := ((eventually_ge_atTop d).and (E.eventually_near'.1 o)).exists
  refine ⟨a, ⟨⟨n, .of_pow 1 fun j => ?_⟩, _, (o.and (E.eventually_nearSet _ (d + 1))).mono fun χ k =>
    M.norm_le_iff.2 fun α => (congrArg norm (ha χ k.1 α)).trans_le ((H m _ (hm α)).2 χ k.2)⟩, o.mono ha⟩
  obtain ⟨s, hs⟩ := (eventually_cofinite.1 (sm j)).exists_finset
  refine ⟨_, .sum s fun α _ => ((H m _ (hm α)).1.mono (Nat.succ_le_succ le)).smul (.const (M.single α)), fun χ k => M.norm_le_iff.2 fun α => ?_⟩
  by_cases q : α ∈ s
  · simp [Symb.sum_apply, Symb.single_apply, ha χ (hn χ k), q]
  · simpa [Symb.sum_apply, Symb.single_apply, ha χ (hn χ k), q] using not_not.1 (mt (hs α).2 q) χ (hn χ k)

variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {F : Model 𝔈 K} {𝒱 : Weight N}

theorem exists_ring {n : ℕ} (x : Fin n → ℂ_[p]) : ∃ (P : Edge.Pointed p ℂ_[p]) (j : Z2 p →+* P.S) (r : Fin n → P.S) (c : ℂ_[p]),
    c ≠ 0 ∧ (∀ z, P.ι (j z) = inc z) ∧ ∀ i, P.ι (r i) = x i * c := by
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℂ_[p] ‖x‖
  have c0 := (norm_nonneg _).trans_lt hc
  obtain ⟨χ, e, -⟩ := Chars.exists_of_free (IsFreeFamily.of_hom (.id (Multiplicative (Fin n → ℤ_[p])))
    (g := fun i => .ofAdd (Pi.single i 1)) fun _ => rfl) (fun i => x i / c + 1)
      fun i => by simpa [div_lt_one c0] using (norm_le_pi_norm x i).trans_lt hc
  refine ⟨⟨_, _, (isPoint_inc (p := p)).isPoint_evHom χ⟩, algebraMap _ (Iwasawa (Z2 p) _), fun i => Iwasawa.of _ (.ofAdd (Pi.single i 1)) - 1, c⁻¹,
    inv_ne_zero (norm_pos_iff.1 c0), fun z => ev_algebraMap _ z χ, fun i => ?_⟩
  rw [RingHom.map_sub, RingHom.map_one, sub_eq_iff_eq_add]
  exact (ev_of inc _ χ).trans (e i)

theorem Vectors.exists_boundary_holomorphicFunction (V : Vectors F 𝒱) (S : Site K E) (s : Bool) (n : CoefficientExtension₂.FunctionWithNebentypus F 𝒱) (h : support (coef 𝒱 n.Φ) ⊆ cpt K N) :
    ∃ a : Chars G ℂ_[p] → M p (F.Idx N), E.OverFun a ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s 𝒱 y.1.χ → ∀ α,
      dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ n.Φ) α = V.u s n.ϰ y.1.n y.1.χ * a y.2 α := by
  obtain ⟨m, g, e, he, k⟩ := exists_interpolation 𝒱 (I := Unit) fun _ => ⟨h, _, n.cc, rfl⟩
  obtain ⟨P, j, r, c, c0, hj, hr⟩ := exists_ring fun i => coef 𝒱 n.Φ (g i)
  let _ := j.toAlgebra
  let f : lat K P.S 𝒱 := ∑ i, r i • CoefficientExtension₂.gen P.S ⟨e i, he i⟩
  obtain ⟨a, ha, va⟩ := exists_overFun P.pt ((V.isVectors S P.S).null s f).choose_spec
  refine ⟨_, (Edge.OverFun.const c⁻¹).smul ha, ?_⟩
  have := (V.isVectors S P.S).value s f ℂ_[p] P.ι P.pt hj n.ϰ Unit (fun _ => c) _ (fun _ => n.cc) (fun _ => n.neb) fun x => by
    rw [CoefficientExtension₂.sum_gen, k () x]; simp [RingHom.algebraMap_toAlgebra, hj, hr, Finset.sum_mul, mul_right_comm _ c]
  filter_upwards [this, S.of_near va] with y h va o α
  replace h := h o α
  simp only [Fintype.sum_unique, smul_eq_mul, ← va] at h
  show _ = _ * (c⁻¹ * a y.2 α)
  rw [mul_left_comm, ← h]; field_simp

end Vec
end ArtinSoluble.L
