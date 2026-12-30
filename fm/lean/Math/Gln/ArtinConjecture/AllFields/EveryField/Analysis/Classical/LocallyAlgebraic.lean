import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.ClassicalWeights
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec Filter Topology Function IsLocalRing
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) (𝒱 : Weight N)
  {s : Bool} {y : Pt K} {φ ψ : GL (Fin N) K → ℂ_[p]} {α β : Pole p (F.Idx N)} {a b : ℂ_[p]} {Φ Φ' : GL (Fin N) K → 𝒱.End K ℂ_[p]}
  {Ω Ω' : GL (Fin N) K × GL (Fin N) K → ℂ_[p]} {D : Emb p K → ℤ}

variable (s y φ α a) in
def T1 : Prop := (∃ h c, Under (doms N K s h) c fun g => (y.χ g.det : ℂ_[p])⁻¹ • φ g) ∧ tn F s φ y α = a

variable (s y α β a Ω) in
def T2 : Prop := ∃ φ, T1 F s y φ α a ∧ ∀ k, T1 F (!s) y (fun k' => Ω (k, k')) β (φ k)

variable {F}

theorem T1.add (h : T1 F s y φ α a) (k : T1 F s y ψ α b) : T1 F s y (φ + ψ) α (a + b) := by
  obtain ⟨⟨h, c, u⟩, rfl⟩ := h
  obtain ⟨⟨h', c', u'⟩, rfl⟩ := k
  simp only [T1, tn, Pi.add_apply, smul_add]
  exact ⟨⟨max h h', _, DistributionRules.under_add (u.under_doms_mono le_sup_left) (u'.under_doms_mono le_sup_right)⟩, congrFun (tt_add F u u') _⟩

theorem T1.smul (h : T1 F s y φ α a) (b : ℂ_[p]) : T1 F s y (b • φ) α (b * a) := by
  obtain ⟨⟨h, c, u⟩, rfl⟩ := h
  simp only [T1, tn, Pi.smul_apply, smul_comm _ b]
  exact ⟨⟨h, _, DistributionRules.under_smul u b⟩, congrFun (tt_smul F u b) _⟩

theorem T1.zero : T1 F s y 0 α 0 := by
  simpa using T1.smul (F := F) (s := s) (y := y) (φ := 0) (α := α) ⟨⟨0, 0, BoundedFunctionSets.of_eq (BoundedFunctionSets.zero le_rfl) (by simp)⟩, rfl⟩ 0

theorem T1.sum {ι : Type} (t : Finset ι) {φ a : ι → _} (h : ∀ i, T1 F s y (φ i) α (a i)) : T1 F s y (∑ i ∈ t, φ i) α (∑ i ∈ t, a i) :=
  Finset.sum_hom_rel (r := (T1 F s y · α ·)) .zero fun i _ _ => (h i).add

theorem T1.congr (h : T1 F s y φ α a) (e : ∀ x, φ x = ψ x) (e' : a = b) : T1 F s y ψ α b := by rwa [← funext e, ← e']

theorem T2.eq (h : T2 F s y α β a Ω) : tn F s (fun k => tn F (!s) (fun k' => Ω (k, k')) y β) y α = a := by
  obtain ⟨φ, h, k⟩ := h; simp only [(k _).2, h.2]

theorem T2.add : T2 F s y α β a Ω → T2 F s y α β b Ω' → T2 F s y α β (a + b) (Ω + Ω') :=
  fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, h.add h', fun x => (k x).add (k' x)⟩

theorem T2.smul (b : ℂ_[p]) : T2 F s y α β a Ω → T2 F s y α β (b * a) (b • Ω) := fun ⟨_, h, k⟩ => ⟨_, h.smul b, fun x => (k x).smul b⟩
theorem T2.zero : T2 F s y α β 0 0 := ⟨0, .zero, fun _ => .zero⟩
theorem T2.congr (h : T2 F s y α β a Ω) (e : ∀ x, Ω x = Ω' x) : T2 F s y α β a Ω' := funext e ▸ h

theorem T1.mul (h : T1 F s y φ α a) (k : T1 F (!s) y ψ β b) : T2 F s y α β (b * a) fun x => φ x.1 * ψ x.2 :=
  ⟨_, h.smul b, fun x => (k.smul (φ x)).congr (fun _ => rfl) (mul_comm ..)⟩

def evalInverseEntriesProd (f : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (x : GL (Fin N) K) : ℂ_[p] := ∏ σ, (f σ).eval fun i => embIn ℂ_[p] σ (x⁻¹ i.1 i.2)

theorem T1.pol (alg : IsAlg y.χ) (le : ∀ σ ∈ cmType K s, N + D σ ≤ integerWeights y.χ σ) (h : IsCc φ) (f α) :
    T1 F s y (fun x => φ x * (algHom D x.det * evalInverseEntriesProd f x)) α
      (dilate (y.n / 2 : ℕ) (F.pol s (fun g => φ g / sm y.χ g.det) f fun σ => integerWeights y.χ σ - D σ) α) := by
  refine (tt_pol (s := s) (φ := fun x => (y.χ x.det : ℂ_[p])⁻¹ • (φ x * (algHom D x.det * evalInverseEntriesProd f x))) (Φ := fun g => φ g / sm y.χ g.det) (k := fun σ => integerWeights y.χ σ - D σ) F ?_ f (fun σ m => by linarith [le σ m]) fun x => ?_).imp id
    fun e => congrArg (dilate (y.n / 2 : ℕ) · α) e
  · simp only [div_eq_mul_inv]
    exact TwoAux.cc_mul h ((alg.smooth.comp_continuous Matrix.GeneralLinearGroup.continuous_det).comp fun u => u.val⁻¹)
  · rw [← evalInverseEntriesProd]
    generalize x.det = u
    have e : (algHom (fun σ => integerWeights y.χ σ - D σ) u : ℂ_[p]) = algHom (integerWeights y.χ) u / algHom D u := by simp [algHom_apply, zpow_sub₀]
    rw [e, show sm y.χ u = y.χ u / algHom (integerWeights y.χ) u from rfl, Units.val_div_eq_div_val, smul_eq_mul]; field_simp

theorem V_inv (x : GL (Fin N) K) (u v) :
    TwoAux.V 𝒱 x⁻¹ u v = algHom (fun _ => -𝒱.shift) x.det * evalInverseEntriesProd (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) x := by
  rw [V_apply, algHom_const_eq_norm_zpow, map_inv, Units.val_inv_eq_inv_val, inv_zpow', evalInverseEntriesProd]; simp only [MvPolynomial.eval_map]; rfl

variable {𝒱} in
theorem T1.coef (alg : IsAlg y.χ) (le : ∀ σ ∈ cmType K s, 1 - 𝒱.low ≤ integerWeights y.χ σ) (h : IsCc Φ) (α) :
    T1 F s y (coef 𝒱 Φ) α (dilate (y.n / 2 : ℕ) (tf F 𝒱 s y.χ Φ) α) := by
  have le (σ) (m : σ ∈ cmType K s) : N + -𝒱.shift ≤ integerWeights y.χ σ := by have := le σ m; simp only [Weight.shift]; omega
  have t (u v : Emb p K → 𝒱.d) := T1.pol (F := F) (D := fun _ => -𝒱.shift) alg le (TwoAux.cc_map h (· v u) rfl)
    (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) α
  have t (u : Emb p K → 𝒱.d) := T1.sum .univ (t u)
  refine (T1.sum .univ t).congr (fun x => ?_) ?_
  · simp only [Finset.sum_apply, ← V_inv]; exact Finset.sum_comm
  · simp only [dilate, tf, ← DistributionRules.ev_apply F, map_sum, Model.tM, sub_neg_eq_add]

theorem T2.monom (alg : IsAlg y.χ) (le : ∀ σ, N + D σ ≤ integerWeights y.χ σ) (h : IsCc Ω) (m g α β) :
    ∃ a, T2 F s y α β a fun k => Ω k * monom m D (k.1 * g * k.2) := by
  refine TwoAux.prod_ind Ω h (fun A B a b => ?_) fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.add b).congr fun _ => (add_mul ..).symm⟩
  obtain ⟨e, he⟩ : ∃ e : _ × _ →* GL (Fin N) K × GL (Fin N) K → ℂ_[p], ∀ f k, e f k = evalInverseEntriesProd f.1 k.1 * evalInverseEntriesProd f.2 k.2 :=
    ⟨⟨⟨fun f k => evalInverseEntriesProd f.1 k.1 * evalInverseEntriesProd f.2 k.2, by ext; simp [evalInverseEntriesProd]⟩, fun f g => by ext; simp [evalInverseEntriesProd, Finset.prod_mul_distrib]; ring⟩, fun _ _ => rfl⟩
  have E (σ i j) : (fun k => embIn ℂ_[p] σ ((k.1 * g * k.2)⁻¹ i j)) ∈ Algebra.adjoin ℂ_[p] (MonoidHom.mrange e : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p])) := by
    have X (i j) (x : GL (Fin N) K) : evalInverseEntriesProd (Pi.mulSingle σ (.X (i, j))) x = embIn ℂ_[p] σ (x⁻¹ i j) := by
      rw [evalInverseEntriesProd, Fintype.prod_eq_single σ fun τ n => by simp [n], Pi.mulSingle_eq_same, MvPolynomial.eval_X]
    rw [show (fun k : _ × _ => embIn ℂ_[p] σ ((k.1 * g * k.2)⁻¹ i j)) =
      ∑ u, ∑ v, embIn ℂ_[p] σ (g⁻¹ u v) • e (Pi.mulSingle σ (.X (v, j)), Pi.mulSingle σ (.X (i, u))) from funext fun k => by
        simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, he, X, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
    exact Subalgebra.sum_mem _ fun _ _ => Subalgebra.sum_mem _ fun _ _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (MonoidHom.mem_mrange.2 ⟨_, rfl⟩)) _
  suffices ∀ w ∈ Algebra.adjoin ℂ_[p] (MonoidHom.mrange e : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p])),
      ∃ a, T2 F s y α β a fun k => A k.1 * B k.2 * (algHom D (k.1 * g * k.2).det * w k) by
    simpa only [Finset.prod_apply, Pi.pow_apply, An.monom] using this _ (Subalgebra.prod_mem (t := .univ) _ fun σ _ =>
      Subalgebra.prod_mem (t := .univ) _ fun i _ => Subalgebra.prod_mem (t := .univ) _ fun j _ => Subalgebra.pow_mem _ (E σ i j) (m σ i j))
  intro w h
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨f, rfl⟩ := h
    exact ⟨_, (((T1.pol alg (fun σ _ => le σ) a f.1 α).mul (T1.pol alg (fun σ _ => le σ) b f.2 β)).smul (algHom D g.det)).congr fun k => by
      simp only [he, map_mul, Units.val_mul, Pi.smul_apply, smul_eq_mul]; ring⟩
  | zero => exact ⟨0, T2.zero.congr (by simp)⟩
  | add _ _ _ _ h k => exact ⟨_, (h.choose_spec.add k.choose_spec).congr fun _ => by simp only [Pi.add_apply]; ring⟩
  | smul c _ _ h => exact ⟨_, (h.choose_spec.smul c).congr fun _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

variable (K) in
def mons : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
  {f | ∃ m, ∃ g ∈ cpt K N, (f = fun k => monom m (fun _ => -𝒱.shift) (k.1 * g * k.2)) ∧ ∀ σ, ∑ i, ∑ j, m σ i j = ∑ i, 𝒱.hw i}

theorem V_mem {g} (hg : g ∈ cpt K N) (u v) : (fun k => TwoAux.V 𝒱 (k.1 * g * k.2)⁻¹ u v) ∈ Submodule.span ℂ_[p] (mons K 𝒱) := by
  simp only [V_inv, evalInverseEntriesProd, MvPolynomial.eval_map, MvPolynomial.eval₂_eq', Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun m h => ?_
  convert Submodule.smul_mem _ (∏ σ, Int.castRingHom ℂ_[p] ((𝒱.poly (u σ) (v σ)).coeff (m σ)))
    (Submodule.subset_span (s := mons K 𝒱) ⟨fun σ i j => m σ (i, j), g, hg, rfl, fun σ => ?_⟩) using 1
  · ext k; simp only [Pi.smul_apply, monom, Finset.prod_mul_distrib, Fintype.prod_prod_type, smul_eq_mul]; ring
  · simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type] using 𝒱.homog _ _ (MvPolynomial.mem_support_iff.1 (Fintype.mem_piFinset.1 h σ))

theorem V_mul_V_mem_span_mons (u v u' v') : (fun k => TwoAux.V 𝒱 k.2⁻¹ u' v' * TwoAux.V 𝒱 k.1⁻¹ u v) ∈ Submodule.span ℂ_[p] (mons K 𝒱) := by
  suffices ∀ A : 𝒱.End K ℂ_[p], (fun k => (TwoAux.V 𝒱 k.2⁻¹ * (A * TwoAux.V 𝒱 k.1⁻¹)) u' v) ∈ Submodule.span ℂ_[p] (mons K 𝒱) by
    simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using this (.single v' u 1)
  intro A
  have h := (𝒱.span_loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) RationalInterpolation.isClopen_cpt.2 ⟨1, RationalInterpolation.one_mem_cpt⟩).ge (Submodule.mem_top (x := A))
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨g, h, rfl⟩ := h
    simpa only [mul_inv_rev, inv_inv, map_mul] using V_mem 𝒱 (g := g⁻¹) ((OverconvergentVectorExistence.compactSubgroupGL K N).inv_mem h) u' v
  | zero => simp only [zero_mul, mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => simp only [add_mul, mul_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => simp only [Matrix.smul_mul, Matrix.mul_smul]; exact Submodule.smul_mem _ c h

variable (F) in
def boxed (h : ℕ) : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) := .image2 Set.indicator {W | IsBox F h W} (mons K 𝒱)

theorem box_clopen {h} {W : Set (GL (Fin N) K × GL (Fin N) K)} (b : IsBox F h W) : IsClopen W := by
  have : IsLocallyConstant (· ∈ W) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    rw [← map_mul_left_nhds_one x, eventually_map]
    filter_upwards [prod_mem_nhds (basis_lev.mem h) (basis_lev.mem h)] with u m
    refine propext ⟨fun k => by simpa using b.mem _ k 1 _ ((lev K N h).inv_mem m.1) _ ((lev K N h).inv_mem m.2), fun k => ?_⟩
    simpa [Prod.mul_def] using b.mem _ k 1 _ m.1 _ m.2
  simpa using this.isClopen_fiber True

theorem box_compact {h} {W : Set (GL (Fin N) K × GL (Fin N) K)} (b : IsBox F h W) : HasCompactSupport (W.indicator Ω) :=
  .of_support_subset_isCompact (RationalInterpolation.isCompact_cpt.prod RationalInterpolation.isCompact_cpt) (Set.support_indicator_subset.trans b.le)

theorem mul_mem {ϰ} (n : IsNebentypusEquivariant F 𝒱 ϰ Φ) (n' : IsNebentypusEquivariant F 𝒱 ϰ Φ') :
    ∀ᶠ h in atTop, (fun k => coef 𝒱 Φ k.1 * coef 𝒱 Φ' k.2) ∈ Submodule.span ℂ_[p] (boxed F 𝒱 h) := by
  classical
  filter_upwards [basis_lev.eventually_subset (level n.cc), basis_lev.eventually_subset (level n'.cc)] with h l l'
  simp only [coef, Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Fintype.sum_prod_type', Finset.sum_mul_sum]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun ⟨⟨v, u⟩, v', u'⟩ _ => ?_
  obtain ⟨Ψ, cc, e⟩ : ∃ Ψ : _ × _ → _, IsCc Ψ ∧ ∀ k, Ψ k = Φ k.1 v u * Φ' k.2 v' u' :=
    ⟨_, TwoAux.cc_prod (TwoAux.cc_map n.cc (· v u) rfl) (TwoAux.cc_map n'.cc (· v' u') rfl), fun _ => rfl⟩
  obtain ⟨T, cov⟩ := cc.2.isCompact.elim_finite_subcover (fun r => {k | Ψ k = r}) cc.1.isOpen_fiber fun k _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  have box {r} (ne : r ≠ 0) : IsBox F h {k | Ψ k = r} := ⟨by
    rintro k rfl; exact ⟨n.le fun z => by simp [e, z] at ne, n'.le fun z => by simp [e, z] at ne⟩, by
    rintro k rfl z a ha b hb
    simp only [Set.mem_setOf, e, l ha _, l' hb _]
    rw [← n.eq z k.1, ← n'.eq z⁻¹ k.2, Matrix.smul_apply, Matrix.smul_apply, smul_mul_smul_comm, map_inv ϰ, Units.mul_inv, one_smul]⟩
  have {r} (ne : r ≠ 0) {f} (m : f ∈ Submodule.span ℂ_[p] (mons K 𝒱)) : {k | Ψ k = r}.indicator f ∈ Submodule.span ℂ_[p] (boxed F 𝒱 h) := by
    induction m using Submodule.span_induction with
    | mem w m => exact Submodule.subset_span ⟨_, box ne, w, m, rfl⟩
    | zero => simp
    | add _ _ _ _ h k => rw [Set.indicator_add']; exact Submodule.add_mem _ h k
    | smul c _ _ h => rw [Pi.smul_def, Set.indicator_const_smul]; exact Submodule.smul_mem _ c h
  convert Submodule.sum_mem (t := T.erase 0) _ fun r m => Submodule.smul_mem _ r (this (Finset.ne_of_mem_erase m) (V_mul_V_mem_span_mons 𝒱 u v u' v')) using 1
  ext k
  dsimp only
  rw [mul_mul_mul_comm, ← e]
  by_cases z : Ψ k = 0
  · simp [Set.indicator_apply, z]
  · have : Ψ k ∈ T := by simpa using cov (subset_tsupport _ z)
    simp [Set.indicator_apply, z, this, mul_comm]

end ArtinAllFields.EF.An.ClassicalWeights
