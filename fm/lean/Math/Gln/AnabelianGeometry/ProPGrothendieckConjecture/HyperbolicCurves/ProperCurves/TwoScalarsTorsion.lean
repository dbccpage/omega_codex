import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.ScalarsOnFormsAndKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {O : OpenSubgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} {κ : MulAut Y.Q} {s : X.Au} {μ : ℂ_[p]} {l e : Y.Q → ℂ_[p]}
variable (A) in
def deepPowerActsByTwoScalars : Prop := ∀ N : OpenSubgroup Y.Q, ∃ O ≤ N, SubgroupLayerCondition O.toSubgroup ∧ HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∃ m ≠ 0, ∃ μ, actsByTwoScalars A O (κ ^ m) μ (zC p (X.χ s) ^ m)
theorem exists_scalar_pow_sq_eq_character_pow (tj : MapOfPreservedKernels) (av2 : AutomorphismSubgroupStatement) (tg : A.IsProPGroupOfCurve₂) (na : A.CurveMapAuxCondition) (D : deepPowerActsByTwoScalars A) (ch : SubgroupLayerCondition O.toSubgroup) (st : s A.t = A.t) (g : A.IsCompatibleAutomorphismPair s κ) {m : ℕ} (L : actsByTwoScalars A O (κ ^ m) μ (zC p (X.χ s) ^ m))
    (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (b : A.bz 1 l ≠ 0) (ze : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 e) (be : A.bz 1 e = 0) {u} (uo : u ∈ O) (eu : e u ≠ 0) : ∃ k ≠ 0, (μ ^ k) ^ 2 = (zC p (X.χ s) ^ m) ^ k := by
  by_contra! nt
  have cz : ∀ n ∈ Subgroup.zpowers κ, Continuous n := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using (ga_pow_pow g k).1
    · simpa using (galois_action_graph_inv (ga_pow_pow g k)).1
  suffices G : ∀ n ∈ Subgroup.zpowers κ, ∀ A₁ : Cu X Y.Q, A₁.IsComposedWith A n → ∃ θ, A₁.Im A θ by
    obtain ⟨k, k0, -, ⟨q, hq⟩, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (av2 p X Y.odd Y.Q A tg na (Subgroup.zpowers κ) fun n hn => ⟨cz n hn, G n hn⟩) (Subgroup.mem_zpowers κ)
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
    obtain ⟨i, i0, -, qi⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite q
    have L' := actsByTwoScalars_pow ch (continuous_aut_pow_of_continuous g.1 m) L (k * i)
    have t : ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → ∀ u ∈ O, l (((κ ^ m) ^ (k * i)) u) = l u := fun l z u o => by
      rw [← pow_mul, mul_comm m, pow_mul, pow_mul, ← hq, ← map_pow, ← map_pow]
      simpa [-map_pow] using d1_conj z (inv_mem (pow_mem qi m)) o rfl
    have a1 : μ ^ (k * i) = 1 := smul_left_injective _ b ((L' l z).1.symm.trans ((one_smul _ _).symm.trans
      (smul_bz_eq_of_mul_eq_on (cocycle_comp_of_continuous ch (continuous_aut_pow_of_continuous (continuous_aut_pow_of_continuous g.1 m) _) z) z fun u o => congrArg _ (t l z u o))))
    have a2 := (L' e ze).2 be u uo
    rw [t e ze u uo] at a2
    exact nt (k * i) (by positivity) (by rw [← mul_right_cancel₀ eu a2, a1, one_pow])
  intro n hn A₁ cm
  have c1 := cz n hn
  have cn : ∀ k : ℕ, n * κ ^ k = κ ^ k * n := fun k => by
    obtain ⟨j, rfl⟩ := hn
    exact (Commute.refl κ).zpow_left j |>.pow_right k
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A.t ∧ B₁ = A.B ∧ J₁ = A.J ∧ π₁ = n ∘ A.π := cm
  refine tj p X Y.odd Y.Q A Y.Q A _ n.toMonoidHom tg tg ⟨rfl, rfl, rfl, rfl⟩ c1 (let ⟨a, a1, b, b1, o⟩ := na; ⟨a, a1, b, b1, fun e => o (n.injective (by rw [map_mul, map_mul]; exact e))⟩) fun N => ?_
  obtain ⟨O', le, ch', S, f, hS⟩ := D (N ⊓ O)
  obtain ⟨j, j0, sj⟩ := exists_pow_mem_fixing_of_finite Y.odd A.mp.rc.1 st f
  obtain ⟨m', m0, μ', L1⟩ := hS _ sj _ (ga_pow_pow g j)
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair O'.toSubgroup 1 l := d1_mono (fun _ o => (le o).2) z fun _ _ => rfl
  refine ⟨O', fun _ o => (le o).1, ⟨fun _ => l ∘ ⇑n⁻¹, fun _ => cocycle_comp_of_continuous ch' (cz _ (inv_mem hn)) z', linearIndependent_unique_iff.2 fun o => b ?_⟩, fun c zc bc => ?_⟩
  · rw [show l = (l ∘ ⇑n⁻¹) ∘ n from funext fun u => by simp]
    exact o
  have L2 := actsByTwoScalars_pow ch' (continuous_aut_pow_of_continuous (continuous_aut_pow_of_continuous g.1 j) m') L1 m
  have L3 := actsByTwoScalars_pow ch (continuous_aut_pow_of_continuous g.1 m) L (j * m')
  rw [← pow_mul, ← pow_mul, map_pow, Units.val_pow_eq_pow_val, map_pow, ← pow_mul, ← pow_mul, show j * (m' * m) = m * (j * m') by ring] at L2
  rw [← pow_mul] at L3
  rw [smul_left_injective _ b ((L2 l z').1.symm.trans (L3 l z).1)] at L2
  have zn := cocycle_comp_of_continuous ch' c1 zc
  have := smul_bz_eq_of_mul_eq_on (A := A) (cocycle_comp_of_continuous ch' (continuous_aut_pow_of_continuous g.1 (m * (j * m'))) zn) zn fun u o => (congrArg (_ * c ·) (DFunLike.congr_fun (cn _) u)).trans ((L2 c zc).2 bc _ ((ch' n c1 u).2 o))
  rw [(L2 _ zn).1, smul_smul, ← sq, pow_mul (zC p _)] at this
  exact by_contra fun o => nt _ (by positivity) (smul_left_injective _ o this)
end ProPGrothendieck.HyperbolicCurves
