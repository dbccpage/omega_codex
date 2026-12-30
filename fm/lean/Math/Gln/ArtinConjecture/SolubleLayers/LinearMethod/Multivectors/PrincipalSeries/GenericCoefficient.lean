import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.SphericalFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Existence
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology Submodule IsLocalRing
attribute [local irreducible] PS.K0
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N c n : ℕ} {R M : Type} [CommRing R] [Algebra ℂ_[p] R]
  [AddCommGroup M] [Module R M] {χ χ' : UpperBorel K N →* R} {Λ : Line K N} {η : Fin N → Kˣ →* Rˣ} {ω : GL (Fin N) K → R}

theorem exists_coef (h : Λ.IsSph η ω) : (∀ c, Small Λ.ϰ c → Good (chi η) c) ∧
    ∃ (w : Ind (chi (opp η))) (v : Ind (chi η)), ∀ g, ω g = pair w (tr g v) := by
  obtain ⟨v, e, ⟨x, one⟩, -, sph⟩ := h.line
  lift v to Ind (chi η) using (inPrincipalSeries_iff η).1 e.1
  have gd := fun c => good_of (c := c) (one ▸ isUnit_one : IsUnit (v.1 x))
  obtain ⟨w, hw⟩ : ∃ w : Ind (chi (opp η)), pair w v = 1 := by
    obtain ⟨c, a, b⟩ := (v.2.1.and (tr x v).2.1).exists
    exact ⟨tr x⁻¹ (dirac _ c), by rwa [(dual η).adj, inv_inv, (dual η).value ((dual η).symm.good (gd c a)) b, tr_apply, one_mul]⟩
  refine ⟨fun c s => gd c fun u m g => by simp [e.right g ⟨u, s.1 m⟩, s.2 ⟨u, s.1 m⟩ m], Λ.mean fun k => tr k⁻¹ w, v, fun g => ?_⟩
  have : (Λ.mean fun k => tr k (tr g v)) = ω g • v := Subtype.ext (funext fun x => (mean_apply Λ _ x).trans (sph x g))
  rw [← mul_one (ω g), ← hw, ← smul_eq_mul, ← map_smul, ← this, lin_mean Λ ((hasLevel_translate₂ _).lc fun k => k), pair_comm, lin_mean Λ ((hasLevel_translate₂ _).lc (·⁻¹))]
  exact congrArg _ (funext fun k => by rw [pair_comm, (dual η).symm.adj])

def Cyclic (v : Ind χ) : Prop := span R (.range (tr · v)) = ⊤

@[simp] def side {G : Type} [Group G] : Bool → G → G
  | true, g => g⁻¹
  | false, g => g

theorem Cyclic.onto {v : Ind χ} (h : Cyclic v) (s) : Function.Surjective (Finsupp.linearCombination R fun g => tr (side s g) v) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff, ← h]
  exact span_mono (Set.range_subset_iff.2 fun g => ⟨side s g, by cases s <;> simp⟩)

theorem comb_lin {G V : Type} [AddCommGroup V] [Module R V] (l : V →ₗ[R] M) (v : G → V) {F : G → M} (e : ∀ g, F g = l (v g)) (x : G →₀ R) :
    comb x F = l (Finsupp.linearCombination R v x) := funext e ▸ (Finsupp.apply_linearCombination R l v x).symm

theorem Cyclic.borel {v : Ind χ} (h : Cyclic v) (D : Dual χ χ') {w : Ind χ'} {s} (e : ∀ g, ω g = pair w (tr (side s g) v))
    {m} (gd : Good χ m) {y : ℕ → _} (hy : ∀ c, Finsupp.linearCombination R (fun g => tr (side s g) v) (y c) = dirac χ (max m c))
    {F : _ → M} (hF : Follows s ω F) (b : UpperBorel K N) (i : Inv s c F) (i' : Inv s n (F ∘ onSide s b.1)) :
    comb (y n) (F ∘ onSide s b.1) = χ' (side s b)⁻¹ • comb (y c) F := by
  have sd : ∀ y g, tr (side s (onSide s y g)) v = tr (side s y) (tr (side s g) v) := by cases s <;> simp
  obtain ⟨l, hl⟩ : ∃ l : Ind χ →ₗ[R] M, ∀ g, F g = l (tr (side s g) v) := by
    refine ⟨liftQ _ (Finsupp.linearCombination R F) (fun x hx => hF x fun y => ?_) ∘ₗ (LinearMap.quotKerEquivOfSurjective _ (h.onto s)).symm.toLinearMap,
      fun g => ?_⟩
    · rw [comb_lin (F := ω ∘ onSide s y) (pair w ∘ₗ tr (side s y)) (fun g => tr (side s g) v) fun g => (e _).trans (congrArg _ (sd y g)), hx, map_zero]
    · rw [show tr (side s g) v = Finsupp.linearCombination R (fun g => tr (side s g) v) (.single g 1) by simp, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]
      exact ((Finsupp.linearCombination_single R 1 g).trans (one_smul _ _)).symm
  have fx : ∀ {F c} {l : Ind χ →ₗ[R] M}, (∀ g, F g = l (tr (side s g) v)) → Inv s c F → Fixed (max m c) l := fun {F c l} e i u hu =>
    LinearMap.congr_fun (f := l ∘ₗ tr u) (LinearMap.ext_on_range h fun g => by
      have m : side s u ∈ CongruenceSubgroupOfDepth K N c := by cases s <;> simp [Kc_antitone (le_max_right _ _) hu]
      have := congrFun (i _ m) (side s g)
      cases s <;> simpa [e] using this)
  have hl' : ∀ g, (F ∘ onSide s b.1) g = (l ∘ₗ tr (side s b).1) (tr (side s g) v) := by cases s <;> simp [hl]
  rw [comb_lin _ _ hl, comb_lin _ _ hl', hy, hy]
  have g : ∀ c, Good χ (max m c) := fun c b a => gd b (Kc_antitone (le_max_left _ _) a)
  exact D.edge (g c) (g n) _ (fx hl i) (fx hl' i')

theorem Cyclic.isUnit [IsLocalRing R] {w : Ind χ'} (h : Cyclic w) (D : Dual χ χ') {v : Ind χ} {s} (e : ∀ g, ω g = pair w (tr (side s g) v))
    {m} (gd : Good χ m) {y : ℕ → _} (hy : ∀ c, Finsupp.linearCombination R (fun g => tr (side s g) v) (y c) = dirac χ (max m c)) :
    ∃ g, ∀ᶠ c in atTop, IsUnit (comb (y c) (ω ∘ onSide s g)) := by
  obtain ⟨a, ha⟩ := h.onto false (bump χ' m)
  have u : IsUnit ((bump χ' m).1 1) := by rw [(D.good gd).spec.1]; exact isUnit_one
  rw [← ha, Finsupp.linearCombination_apply, Finsupp.sum, coe_sum, Finset.sum_apply] at u
  obtain ⟨x, -, u⟩ := exists_of_isUnit_sum u
  refine ⟨side s x⁻¹, ?_⟩
  filter_upwards [(tr x w).2.1, eventually_ge_atTop m] with c l le
  rw [comb_lin (pair (tr x w)) (fun g => tr (side s g) v) (by cases s <;> simp [e, D.symm.adj]), hy, max_eq_right le, pair_comm,
    D.value (fun b a => gd b (Kc_antitone le a)) l]
  exact isUnit_of_mul_isUnit_right u

theorem bordered (A B : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) : (Matrix.of fun k j => A k ⬝ᵥ B j).det * a ⬝ᵥ b =
    ∑ j, a ⬝ᵥ B j * ∑ k, (Matrix.of fun k j => A k ⬝ᵥ B j).adjugate j k * A k ⬝ᵥ b := by
  open Matrix in
  show (A * Bᵀ).det * _ = (a ᵥ* Bᵀ) ⬝ᵥ ((A * Bᵀ).adjugate *ᵥ A *ᵥ b)
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul_distrib, ← mul_assoc, Matrix.mul_adjugate, mul_assoc, Matrix.adjugate_mul]
  simp [Matrix.smul_mulVec]; ring

theorem exists_relation {G : Type} {I : G → Type} [∀ g, Fintype (I g)] (a : ∀ g, I g → ℂ_[p]) (u : ∀ g, I g → G) (t : Fin n → G → G) (z : Fin n → G) (g : G) :
    ∃ x : G →₀ MvPolynomial G ℂ_[p], ∀ {R M : Type} [CommRing R] [Algebra ℂ_[p] R] [AddCommGroup M] [Module R M] (ω : G → R) (Ω : G → Fin n → R)
      (F Φ : G → M), (∀ g j, ∑ i, a g i • ω (t j (u g i)) = Ω g j) → (∀ g, ∑ i, algebraMap _ R (a g i) • F (u g i) = Φ g) →
      comb (x.mapRange (MvPolynomial.aeval ω) (map_zero _)) F =
        (Matrix.of (Ω ∘ z)).det • Φ g - ∑ j, Ω g j • ∑ k, (Matrix.of (Ω ∘ z)).adjugate j k • Φ (z k) := by
  let P g j : MvPolynomial G ℂ_[p] := ∑ i, a g i • .X (t j (u g i))
  let ε g : G →₀ MvPolynomial G ℂ_[p] := ∑ i, .single (u g i) (.C (a g i))
  refine ⟨(Matrix.of (P ∘ z)).det • ε g - ∑ j, P g j • ∑ k, (Matrix.of (P ∘ z)).adjugate j k • ε (z k), fun {R M} _ _ _ _ ω Ω F Φ h1 h2 => ?_⟩
  let φ := (MvPolynomial.aeval (R := ℂ_[p]) ω).toRingHom
  let T : (G →₀ MvPolynomial G ℂ_[p]) →ₛₗ[φ] M := (Finsupp.linearCombination R F).comp (Finsupp.mapRange.linearMap φ.toSemilinearMap)
  have e1 : ∀ g j, Ω g j = φ (P g j) := by simp [φ, P, h1]
  have e2 : ∀ g, T (ε g) = Φ g := fun g => by
    have : ∀ g r, T (.single g r) = φ r • F g := by simp [T]
    simp only [ε, map_sum, this, ← h2]; simp [φ]
  show T _ = _
  rw [show Matrix.of (Ω ∘ z) = φ.mapMatrix (.of (P ∘ z)) from Matrix.ext fun _ _ => e1 _ _, ← φ.map_det, ← φ.map_adjugate]
  simp only [map_sub, map_sum, map_smulₛₗ, e1, e2]; rfl

theorem exists_minor [IsLocalRing R] {G : Type} {A : G → Fin n → R} (h : span R (.range A) = ⊤) : ∃ z : Fin n → G, IsUnit (Matrix.of (A ∘ z)).det := by
  by_contra! no
  have := MultilinearMap.ext_of_span_eq_top (g := fun _ : Fin n => A) (fun _ => h)
    (φ := (maximalIdeal R).mkQ.compMultilinearMap Matrix.detRowAlternating.toMultilinearMap) (φ' := 0) fun z => (Quotient.mk_eq_zero _).2 (no z)
  have : (1 : Matrix (Fin n) (Fin n) R).det ∈ maximalIdeal R := (Quotient.mk_eq_zero _).1 (DFunLike.congr_fun this (1 : Matrix (Fin n) (Fin n) R))
  simp at this

theorem Dual.factor (D : Dual χ' χ) (gd : Good χ c) {x : Fin n → K0 K N} (hx : ∀ g, ∃! i, g * (x i).1⁻¹ ∈ cell (CongruenceSubgroupOfDepth K N c))
    {v : Ind χ} {w : Ind χ'} (e : ∀ g, ω g = pair w (tr g v)) (s) : ∃ A B : _ → Fin n → R,
      (∀ g y, (avg p fun u : CongruenceSubgroupOfDepth K N c => ω (onSide s y (onSide s u.1 g))) = A g ⬝ᵥ B y) ∧
      (Cyclic w → Cyclic v → span R (.range A) = ⊤ ∧ span R (.range B) = ⊤) := by
  obtain ⟨a, b, ab, pr⟩ : ∃ (a : Fin n → Ind χ') (b : Fin n → Ind χ), (∀ i j, pair (a i) (b j) = if i = j then 1 else 0) ∧
      ∀ f, proj c f = ∑ i, pair (a i) f • b i := by
    refine ⟨fun i => tr (x i).1⁻¹ (dirac _ c), fun i => tr (x i).1⁻¹ (bump _ c), fun i j => ?_,
      fun f => (gd.expand hx (level_proj f)).trans (by simp only [D.proj_apply (D.symm.good gd)])⟩
    rw [D.value_at (D.symm.good gd) (f := tr (x j).1⁻¹ (bump _ c)) (gd.spec.2.1.K0 (x j)⁻¹.2), tr_apply]
    split_ifs with n
    · rw [n, mul_inv_cancel, gd.spec.1]
    · exact gd.spec.2.2 _ fun m => n ((hx (x i)).unique (by simp [one_mem_cell]) m)
  have sp : ∀ {χ : UpperBorel K N →* R} {v : Ind χ}, Cyclic v → ∀ s (l : Fin n → Ind χ →ₗ[R] R) (b : Fin n → Ind χ), (∀ i j, l i (b j) = if i = j then 1 else 0) →
      span R (.range fun g i => l i (tr (side s g) v)) = ⊤ := fun {_ v} h s l b e => top_unique fun r _ => by
    obtain ⟨y, hy⟩ := h.onto s (∑ i, r i • b i)
    exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨y, (comb_lin (.pi l) (fun g => tr (side s g) v) (fun _ => rfl) y).trans (by rw [hy]; ext; simp [e])⟩
  have k : ∀ g y, (avg p fun u : CongruenceSubgroupOfDepth K N c => ω (g * u * y)) = (fun i => pair (b i) (tr g⁻¹ w)) ⬝ᵥ fun i => pair (a i) (tr y v) := fun g y => by
    have := (lin_avg ((hasLevel_translate₂ (tr y v)).lc fun u : CongruenceSubgroupOfDepth K N c => u) (pair (tr g⁻¹ w))).symm.trans (congrArg _ (pr _))
    simpa [e, mul_assoc, dotProduct, pair_comm (b _), D.adj, mul_comm] using this
  have h1 := fun h : Cyclic w => sp h true (fun i => pair (b i)) a fun i j => by simp only [pair_comm (b _), ab, eq_comm]
  have h2 := fun h : Cyclic v => sp h false (fun i => pair (a i)) b ab
  cases s
  · exact ⟨_, _, fun g y => Eq.trans (by simp only [onSide, mul_assoc]) ((k y g).trans (dotProduct_comm _ _)), fun a b => ⟨h2 b, h1 a⟩⟩
  · exact ⟨_, _, k, fun a b => ⟨h1 a, h2 b⟩⟩

variable [FiniteDimensional ℂ_[p] R] [IsLocalRing R]

theorem cyclic (sm : SmoothChars η) (gen : Generic η) {v : Ind (chi η)} {w : Ind χ} (one : pair w v = 1) : Cyclic v := by
  have := IsArtinianRing.of_finite ℂ_[p] R
  obtain ⟨π⟩ : Nonempty (R →ₐ[ℂ_[p]] ℂ_[p]) := ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ ℂ_[p] (maximalIdeal R))⟩
  let ε i := (Units.map π.toMonoidHom).comp (η i)
  have ps : ∀ f : Ind (chi η), InPrincipalSeries ε (π ∘ f.1) := fun f => (inPrincipalSeries_iff ε).2
    ⟨f.2.1.mono fun _ h u m g => congrArg π (h u m g), fun b g => by simp [f.2.2, chi_apply, ε]⟩
  obtain ⟨x, ne⟩ : ∃ x, π (v.1 x) ≠ 0 := by
    by_contra! z
    simpa [← pair_apply, one, z] using lin_avg (p := p) (lc_mul w v) π.toLinearMap
  have ker := ker_eq_maximalIdeal π.toRingHom fun a => ⟨_, π.commutes a⟩
  have step : ⊤ ≤ span R (.range (tr · v)) ⊔ maximalIdeal R • ⊤ := fun f _ => by
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (ClassicalResults.principalSeries_irreducible (η := ε) (fun i => (sm i).comp (Units.map π.toMonoidHom))
      (fun i j n r => (gen i j n r).imp fun u h => by simpa [ε] using h.map π) (ps v) (fun z => ne (congrFun z x)) (ps f))
    obtain ⟨d, rfl⟩ := add_left_surjective (∑ y ∈ a.support, a y • tr y v) f
    refine add_mem_sup (sum_mem fun y _ => smul_of_tower_mem _ _ (subset_span ⟨y, rfl⟩)) ?_
    obtain ⟨c, l, l'⟩ := (v.2.1.and d.2.1).exists
    obtain ⟨n, y, hy⟩ := exists_reps K N c
    rw [(good_of (x := x) (by_contra fun h => ne (ker.ge h)) l).expand hy l']
    exact sum_mem fun i _ => smul_mem_smul (ker.le (by simpa [Finsupp.sum] using congrFun ha (y i))) trivial
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 this
  unfold Cyclic
  generalize span R (.range (tr · v)) = S at step
  have : ∀ n, ⊤ ≤ S ⊔ maximalIdeal R ^ n • ⊤ := Nat.rec (by simp) fun n ih => ih.trans (sup_le le_sup_left <|
    (Submodule.smul_mono le_rfl step).trans (by rw [smul_sup, pow_succ, Submodule.mul_smul]; exact sup_le_sup_right smul_le_right _))
  simpa [hn] using this n

theorem cyclic_pair (h : Λ.IsSph η ω) (gen : Generic η) {w : Ind (chi (opp η))} {v : Ind (chi η)} (e : ∀ g, ω g = pair w (tr g v)) :
    Cyclic w ∧ Cyclic v := by
  have one : pair w v = 1 := by rw [← h.one, e, tr_one]
  refine ⟨cyclic (fun i => locConst_of_one ?_) (fun i j n r => ?_) ((pair_comm _ _).trans one), cyclic h.smooth gen one⟩
  · filter_upwards [eventually_unit, (h.smooth i).eventually_eq 1] with u a b
    exact Units.ext (by rw [opp_apply]; simp [modulus_eq_one_of_norm_eq_one a, b])
  obtain ⟨u, hu⟩ := gen i j n (-r)
  refine ⟨u⁻¹, ?_⟩
  rw [opp_apply, opp_apply, inv_inv, smul_comm, ← smul_sub, modul_eq, map_inv, inv_zpow', Algebra.smul_def]
  exact (((modulus_ne_zero₂ u).isUnit.pow _).map _).mul hu

end ArtinSoluble.L.Multivectors.PS
