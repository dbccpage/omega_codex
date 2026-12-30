import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}

theorem dom_clopen (F : Model 𝔈 K) {s : Bool} {A : Set (GL (Fin N) K)} (c : IsClopen A) (le : A ⊆ Vec.cpt K N) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ)
    {D : Emb p K → ℤ} (big : ∀ σ, N + D σ ≤ integerWeights χ σ) (m) : A.indicator (monom m D) ∈ BoundaryVector.dom N s χ := by
  have z (f : _ → ℂ_[p]) (x) (n : x ∉ Vec.cpt K N) : A.indicator f x = 0 := Set.indicator_of_notMem (fun m => n (le m)) _
  obtain ⟨h, c, u⟩ := (tt_pol F (s := s) (Φ := A.indicator 1) (φ := fun x => A.indicator (monom m D) x / algHom (integerWeights χ) x.det)
    ⟨(LocallyConstant.charFn ℂ_[p] c).2, .intro Vec.RationalInterpolation.isCompact_cpt (z 1)⟩ (fun σ => ∏ i, ∏ j, .X (i, j) ^ m σ i j) (k := integerWeights χ - D)
    (fun σ _ => le_sub_iff_add_le.2 (big σ)) fun x => by
      conv_lhs => rw [← add_sub_cancel D (integerWeights χ), BoundaryVector.algHom_add]
      by_cases k : x ∈ A <;> simp [k, monom, mul_div_mul_left]).1
  obtain ⟨h, c, u⟩ := BoundaryVector.IsUniformlyDominant.sm (φ := fun _ : Unit => A.indicator (monom m D)) alg ⟨h, c, fun _ => u⟩ fun _ => z _
  exact ⟨h, c, u ()⟩

theorem exists_hasFibreRectangles (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, 𝔉.U j ⊆ Vec.cpt K N ×ˢ Vec.cpt K N ∧ IsClopen (𝔉.U j) ∧ IsCompact (𝔉.U j) ∧
    (∃ h, ∀ k ∈ 𝔉.U j, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ 𝔉.U j) ∧
    ∃ (n : ℕ) (A B : Fin n → Set (GL (Fin N) K)), (∀ i, IsClopen (A i) ∧ A i ⊆ Vec.cpt K N ∧ IsClopen (B i) ∧ B i ⊆ Vec.cpt K N) ∧
      ∀ x y, (𝔉.U j).indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (x, y) = ∑ i, (A i).indicator (1 : GL (Fin N) K → ℂ_[p]) x * (B i).indicator (1 : GL (Fin N) K → ℂ_[p]) y := by
  filter_upwards [Vec.Frame.eventually_subgroup 𝔉] with j ⟨U, e, o, c, le, _⟩
  have one : ((1, 1) : Vec.GG K N) ∈ 𝔉.U j := by simpa using (e 1).1 U.one_mem
  obtain ⟨h, hh⟩ : ∃ h, ∀ u ∈ lev K N h, ((u, 1) : Vec.GG K N) ∈ 𝔉.U j ∧ ((1, u) : Vec.GG K N) ∈ 𝔉.U j ∧ u ∈ Vec.cpt K N := by
    have k : {u : GL (Fin N) K | ((u, 1) : Vec.GG K N) ∈ 𝔉.U j ∧ ((1, u) : Vec.GG K N) ∈ 𝔉.U j} ∈ 𝓝 1 :=
      inter_mem ((Continuous.prodMk_left 1).tendsto 1 |>.eventually_mem (o.mem_nhds one))
        ((Continuous.prodMk_right 1).tendsto 1 |>.eventually_mem (o.mem_nhds one))
    obtain ⟨h, -, hh⟩ := basis_lev.toHasBasis.mem_iff.1 k
    exact ⟨h, fun u hu => ⟨(hh hu).1, (hh hu).2, Circ.iw_le_cptG (lev_le hu)⟩⟩
  have st : ∀ k ∈ 𝔉.U j, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ 𝔉.U j := fun k hk u hu v hv => by
    have a : ((k.1, k.2⁻¹) : Vec.GG K N) ∈ U := (e _).2 (by simpa using hk)
    have b : ((u, 1) : Vec.GG K N) ∈ U := (e _).2 (by simpa using (hh u hu).1)
    have d : ((1, v⁻¹) : Vec.GG K N) ∈ U := (e _).2 (by simpa using (hh v hv).2.1)
    simpa [mul_inv_rev] using (e _).1 (U.mul_mem d (U.mul_mem a b))
  have clU : IsClopen (𝔉.U j) := ⟨c.isClosed, o⟩
  refine ⟨le, clU, c, ⟨h, st⟩, ?_⟩
  let H := lev K N h
  have oH : IsOpen (H : Set (GL (Fin N) K)) := H.isOpen_of_mem_nhds (basis_lev.mem h)
  have := QuotientGroup.discreteTopology oH
  let π : GL (Fin N) K × GL (Fin N) K → (GL (Fin N) K ⧸ H) × (GL (Fin N) K ⧸ H) := Prod.map (↑) (↑)
  have πc : Continuous π := QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk
  obtain ⟨T, hT⟩ := (c.image πc).finite_of_discrete.exists_finset_coe
  have mem (k) : k ∈ 𝔉.U j ↔ π k ∈ T := by
    rw [← Finset.mem_coe, hT]
    refine ⟨fun m => ⟨k, m, rfl⟩, fun ⟨t, m, q⟩ => ?_⟩
    have q1 := QuotientGroup.eq.1 (congrArg Prod.fst q)
    have q2 := QuotientGroup.eq.1 (congrArg Prod.snd q)
    simpa using st t m _ q1 _ q2
  have cl (q : GL (Fin N) K ⧸ H) : IsClopen {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = q} := (isClopen_discrete {q}).preimage QuotientGroup.continuous_mk
  let t := T.equivFin
  refine ⟨T.card, fun i => {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = (t.symm i).1.1}, fun i => {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = (t.symm i).1.2},
    fun i => ?_, fun x y => ?_⟩
  · obtain ⟨k, m, q⟩ : (t.symm i).1 ∈ π '' 𝔉.U j := hT ▸ (t.symm i).2
    refine ⟨cl _, fun x hx => ?_, cl _, fun x hx => ?_⟩
    · have := QuotientGroup.eq.1 ((congrArg Prod.fst q).trans hx.symm)
      have h2 := (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem (le m).1 (hh _ this).2.2
      rw [mul_inv_cancel_left] at h2
      exact h2
    · have := QuotientGroup.eq.1 ((congrArg Prod.snd q).trans hx.symm)
      have h2 := (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem (le m).2 (hh _ this).2.2
      rw [mul_inv_cancel_left] at h2
      exact h2
  · rw [t.symm.sum_comp (fun q : T => Set.indicator {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = q.1.1} (1 : GL (Fin N) K → ℂ_[p]) x *
        Set.indicator {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = q.1.2} (1 : GL (Fin N) K → ℂ_[p]) y),
      T.sum_coe_sort (fun q => Set.indicator {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = q.1} (1 : GL (Fin N) K → ℂ_[p]) x *
        Set.indicator {x : GL (Fin N) K | (x : GL (Fin N) K ⧸ H) = q.2} (1 : GL (Fin N) K → ℂ_[p]) y)]
    by_cases m : (x, y) ∈ 𝔉.U j
    · rw [Finset.sum_eq_single_of_mem (π (x, y)) ((mem _).1 m)]
      · simp [m, π]
      · intro q _ ne
        by_contra n
        simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at n
        exact ne (Prod.ext n.1.symm n.2.symm)
    · rw [Set.indicator_of_notMem m, Finset.sum_eq_zero]
      intro q hq
      by_contra n
      simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at n
      exact m ((mem _).2 ((Prod.ext n.1 n.2 : π (x, y) = q) ▸ hq))

theorem monom_transpose (m : Emb p K → Fin N → Fin N → ℕ) (D) (z : GL (Fin N) K) :
    monom m D (idOrInverseTranspose false z⁻¹) = monom (fun σ i j => m σ j i) D z := by
  have e1 : (idOrInverseTranspose false z⁻¹).det = z.det := Units.ext (by simp [idOrInverseTranspose, Matrix.det_transpose, Matrix.det_nonsing_inv])
  have e2 : ∀ i j, (idOrInverseTranspose false z⁻¹)⁻¹ i j = z⁻¹ j i := fun i j => by rw [← map_inv, inv_inv]; simp [idOrInverseTranspose]
  simp only [monom, e1, e2]
  exact congrArg _ (Finset.prod_congr rfl fun σ _ => Finset.prod_comm)

theorem monom_sep (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (D) :
    (fun k : GL (Fin N) K × GL (Fin N) K => monom m D (a * (k.1 * k.2) * b)) ∈
      Submodule.span ℂ_[p] {f | ∃ m₁ m₂, f = fun k : GL (Fin N) K × GL (Fin N) K => monom m₁ D k.1 * monom m₂ D k.2} := by
  let Z : Submonoid (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) := ⟨⟨{f | ∃ m m', ∀ k, f k = monom m 0 k.1 * monom m' 0 k.2},
    fun ⟨m, m', e⟩ ⟨n, n', e'⟩ => ⟨m + n, m' + n', fun k => by
      rw [Pi.mul_apply, e, e', mul_mul_mul_comm, ← BoundaryVector.monom_add, ← BoundaryVector.monom_add, add_zero]⟩⟩, 0, 0, by simp [monom, algHom_apply]⟩
  have mem : ∏ σ, ∏ i, ∏ j, (∑ r, ∑ c, ∑ d, (embIn ℂ_[p] σ (b⁻¹ i r) * embIn ℂ_[p] σ (a⁻¹ d j)) •
      fun k : GL (Fin N) K × GL (Fin N) K => embIn ℂ_[p] σ (k.1⁻¹ c d) * embIn ℂ_[p] σ (k.2⁻¹ r c)) ^ m σ i j ∈
      Algebra.adjoin ℂ_[p] (Z : Set _) := prod_mem fun σ _ => prod_mem fun i _ => prod_mem fun j _ => pow_mem (sum_mem fun r _ => sum_mem fun c _ =>
        sum_mem fun d _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, _, fun k => (congrArg₂ _ (BoundaryVector.monom_single σ c d k.1) (BoundaryVector.monom_single σ r c k.2)).symm⟩)) _) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  let S := Submodule.span ℂ_[p] {f | ∃ m₁ m₂, f = fun k : GL (Fin N) K × GL (Fin N) K => monom m₁ D k.1 * monom m₂ D k.2}
  have le : Submodule.span ℂ_[p] (Z : Set _) ≤ S.comap (LinearMap.mulLeft ℂ_[p] fun k : GL (Fin N) K × GL (Fin N) K => monom 0 D k.1 * monom 0 D k.2) :=
    Submodule.span_le.2 fun f ⟨m, m', e⟩ => Submodule.subset_span ⟨m, m', funext fun k => by
      rw [LinearMap.mulLeft_apply, Pi.mul_apply, e, mul_mul_mul_comm, ← BoundaryVector.monom_add, ← BoundaryVector.monom_add, zero_add, zero_add, add_zero]⟩
  refine Set.mem_of_eq_of_mem (funext fun k => ?_) (S.smul_mem ((algHom D a.det : ℂ_[p]) * algHom D b.det) (le mem))
  have ent (σ i j) : ∑ r, ∑ c, ∑ d, embIn ℂ_[p] σ (b⁻¹ i r) * embIn ℂ_[p] σ (a⁻¹ d j) * (embIn ℂ_[p] σ (k.1⁻¹ c d) * embIn ℂ_[p] σ (k.2⁻¹ r c)) =
      embIn ℂ_[p] σ ((a * (k.1 * k.2) * b)⁻¹ i j) := by
    simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  simp only [LinearMap.mulLeft_apply, Pi.smul_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, Finset.sum_apply, smul_eq_mul, ent]
  simp [monom, -mul_inv_rev, -Matrix.coe_units_inv]
  ring

variable {s : Bool}

theorem sep_fubini (F : Model 𝔈 K) {n : ℕ} {A B : Fin n → Set (GL (Fin N) K)} (hAB : ∀ i, IsClopen (A i) ∧ A i ⊆ Vec.cpt K N ∧ IsClopen (B i) ∧ B i ⊆ Vec.cpt K N)
    {W : Set (GL (Fin N) K × GL (Fin N) K)} (hW : ∀ x y, W.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (x, y) = ∑ i, (A i).indicator (1 : GL (Fin N) K → ℂ_[p]) x * (B i).indicator (1 : GL (Fin N) K → ℂ_[p]) y)
    {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ) {D : Emb p K → ℤ} (big : ∀ σ, N + D σ ≤ integerWeights χ σ) (m) (a b : GL (Fin N) K)
    {f : GL (Fin N) K × GL (Fin N) K → ℂ_[p]} (e : f = W.indicator fun k => monom m D (a * (k.1 * k.2) * b))
    (S T : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) :
    (∀ x, (fun y => f (x, y)) ∈ BoundaryVector.dom N (!s) χ) ∧ (∀ y, (fun x => f (x, y)) ∈ BoundaryVector.dom N s χ) ∧
      (fun x => T fun y => f (x, y)) ∈ BoundaryVector.dom N s χ ∧ (fun y => S fun x => f (x, y)) ∈ BoundaryVector.dom N (!s) χ ∧
      S (fun x => T fun y => f (x, y)) = T fun y => S fun x => f (x, y) := by
  let P : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) := {g | ∃ φ ∈ BoundaryVector.dom N s χ, ∃ ψ ∈ BoundaryVector.dom N (!s) χ, g = fun k => φ k.1 * ψ k.2}
  have hf : f ∈ Submodule.span ℂ_[p] P := by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulLeft ℂ_[p] (W.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]))) (monom_sep a b m D)
    refine Set.mem_of_eq_of_mem ?_ ((Submodule.span_le (p := Submodule.span ℂ_[p] P)).2 ?_ this)
    · subst e; funext k; by_cases h : k ∈ W <;> simp [h]
    rintro _ ⟨_, ⟨m₁, m₂, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.sum_mem (t := Finset.univ) (Submodule.span ℂ_[p] P) fun i _ =>
      Submodule.subset_span ⟨_, dom_clopen F (hAB i).1 (hAB i).2.1 alg big m₁, _, dom_clopen F (hAB i).2.2.1 (hAB i).2.2.2 alg big m₂, rfl⟩)
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Finset.sum_apply, hW, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases u : k.1 ∈ A i <;> by_cases v : k.2 ∈ B i <;> simp [u, v]
  clear e
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := hg
    have l (x) : (fun y => φ x * ψ y) = φ x • ψ := rfl
    have r (y) : (fun x => φ x * ψ y) = ψ y • φ := funext fun x => mul_comm (φ x) (ψ y)
    have l' : (fun x => T fun y => φ x * ψ y) = T ψ • φ := funext fun x => by rw [l, LinearMap.map_smul]; exact mul_comm _ _
    have r' : (fun y => S fun x => φ x * ψ y) = S φ • ψ := funext fun y => by rw [r, LinearMap.map_smul]; exact mul_comm _ _
    refine ⟨fun x => Set.mem_of_eq_of_mem (l x) (Submodule.smul_mem _ _ hψ), fun y => Set.mem_of_eq_of_mem (r y) (Submodule.smul_mem _ _ hφ),
      Set.mem_of_eq_of_mem l' (Submodule.smul_mem _ _ hφ), Set.mem_of_eq_of_mem r' (Submodule.smul_mem _ _ hψ), ?_⟩
    show S (fun x => T fun y => φ x * ψ y) = T fun y => S fun x => φ x * ψ y
    rw [l', r', LinearMap.map_smul, LinearMap.map_smul]
    exact mul_comm _ _
  | zero =>
    have a : (fun _ : GL (Fin N) K => T (0 : GL (Fin N) K → ℂ_[p])) = 0 := funext fun _ => T.map_zero
    have b : (fun _ : GL (Fin N) K => S (0 : GL (Fin N) K → ℂ_[p])) = 0 := funext fun _ => S.map_zero
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, Set.mem_of_eq_of_mem a (Submodule.zero_mem _),
      Set.mem_of_eq_of_mem b (Submodule.zero_mem _), (congrArg S a).trans ((S.map_zero.trans T.map_zero.symm).trans (congrArg T b).symm)⟩
  | add u v _ _ hu hv =>
    have a : (fun x => T fun y => (u + v) (x, y)) = (fun x => T fun y => u (x, y)) + fun x => T fun y => v (x, y) :=
      funext fun x => T.map_add (fun y => u (x, y)) fun y => v (x, y)
    have b : (fun y => S fun x => (u + v) (x, y)) = (fun y => S fun x => u (x, y)) + fun y => S fun x => v (x, y) :=
      funext fun y => S.map_add (fun x => u (x, y)) fun x => v (x, y)
    refine ⟨fun x => Submodule.add_mem _ (hu.1 x) (hv.1 x), fun x => Submodule.add_mem _ (hu.2.1 x) (hv.2.1 x),
      Set.mem_of_eq_of_mem a (Submodule.add_mem _ hu.2.2.1 hv.2.2.1), Set.mem_of_eq_of_mem b (Submodule.add_mem _ hu.2.2.2.1 hv.2.2.2.1), ?_⟩
    rw [a, b, LinearMap.map_add, LinearMap.map_add, hu.2.2.2.2, hv.2.2.2.2]
  | smul c u _ hu =>
    have a : (fun x => T fun y => (c • u) (x, y)) = c • fun x => T fun y => u (x, y) := funext fun x => T.map_smul c fun y => u (x, y)
    have b : (fun y => S fun x => (c • u) (x, y)) = c • fun y => S fun x => u (x, y) := funext fun y => S.map_smul c fun x => u (x, y)
    refine ⟨fun x => Submodule.smul_mem _ _ (hu.1 x), fun x => Submodule.smul_mem _ _ (hu.2.1 x),
      Set.mem_of_eq_of_mem a (Submodule.smul_mem _ _ hu.2.2.1), Set.mem_of_eq_of_mem b (Submodule.smul_mem _ _ hu.2.2.2.1), ?_⟩
    rw [a, b, LinearMap.map_smul, LinearMap.map_smul, hu.2.2.2.2]

end ArtinAllFieldsProofs.AnalyticPairing
