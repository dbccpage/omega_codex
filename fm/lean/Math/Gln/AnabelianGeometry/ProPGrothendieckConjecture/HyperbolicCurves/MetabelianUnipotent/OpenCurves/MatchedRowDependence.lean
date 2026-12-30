import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.StableLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.LineLemmas

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q} {u : (Q → ℂ_[p]) → P → ℂ_[p]} {l : Q → ℂ_[p]}
theorem h5_ser {ρ ρ' E E' : ℂ_[p]⟦X⟧} (q : ρ' * E = ρ * E') (a : coeff 0 E = 0) (b : coeff 0 E' = 0) (c : coeff 0 ρ = 0) (d : coeff 0 ρ' ≠ 0) : coeff 1 E = 0 := by
  simpa [coeff_mul, Finset.Nat.antidiagonal_succ, a, b, c, d, -coeff_zero_eq_constantCoeff] using congrArg (coeff 1) q
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2)
include hp
theorem h5_add (a : ℂ_[p]) {l m : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (k : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) (V) : A.bz 1 (a • l + m) V = a * A.bz 1 l V + A.bz 1 m V :=
  congrFun (((co_holds p X hp _ _ _ _ _ A.mp ⊤).2 1 l h).2.1 a m k) V
theorem open_formValue_eq_zero_of_frequently (h : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (k : ∃ᶠ V in A.𝓩, A.bz 1 l V = 0) : A.bz 1 l = 0 :=
  (zeros_lemma_holds p X hp _ _ A.mp.rc.1 A.mp.rc.2.1).1 _ (((co_holds p X hp _ _ _ _ _ A.mp ⊤).2 1 l h).2.2.1 rfl)
    ((frequently_cofinite_iff_infinite.1 (frequently_comap.1 k)).mono fun _ e => e.imp fun _ e => e.symm)
theorem h5_l0 (ok : A.IsAdmissibleRankSixCurveGroup) (fo : A.HasCommonWeightOneKernel l) : l ≠ 0 := by
  rintro rfl
  obtain ⟨c, z, li⟩ := ok.2.2
  refine li.ne_zero 0 (funext fun V => u5_ind hp ok.1 (Φ := fun c => A.bz 1 c V) (fun a _ _ h k => h5_add hp a h k V) (fun _ w => congrFun (form_eq_zero_of_weightZero hp ok.1 w) V) (fun m w => ?_) (z 0))
  rw [show m = 0 from funext fun a => ((fo.2 a).1 rfl).2 m w w.1, formValue_one_zero A hp]; rfl
theorem formValue_eq_zero_of_conj {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) {V W : A.P} (j : A.AreConjugatePlaces₂ ⊤ V W) (v : A.bz 1 c V = 0) : A.bz 1 c W = 0 :=
  form_zero_at_conjugate_place hp co_holds ⊤ z j v (by rw [sub_self, formValue_one_zero A hp]; rfl)
omit hp in
theorem exists_isFormalCocycle_formValue_ne_zero {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (nh : A.NonhyperellipticSeparation) {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l) (wv : A.HasWeight₂ ⊤ 1 l) (l0 : l ≠ 0) (V : A.P) :
    ∃ d, IsFormalCocycle l d ∧ A.bz 1 (fun y => coeff 0 (d y)) V ≠ 0 := by
  obtain ⟨h, x, hs⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  obtain ⟨i, x0⟩ : ∃ i, l (x i) ≠ 0 := not_forall.1 fun o => l0 (weight_one_class_eq_zero_of_form Y.odd tg wv ((orthogonal_formKernel_iff S hs tg nc hl.1).1 fun _ _ _ => by simp [sy, o]))
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨-, F, -, -, -, -, hF, -⟩ := line_germs_adjugate_det_ne_zero S hs hl en x0 A (H := Unit) (fun _ => 1) 1 (fun _ => galois_action_one A) (fun _ => 1) (fun _ u => by simp [cyclotomicScalar, k2_1]) ⊥ fun _ _ _ => rfl
  obtain ⟨c, z, y, o⟩ := exists_orthogonal_hom_form_ne_zero S hs tg nc nh wv V
  obtain ⟨d, d1, rfl⟩ := h1c_lift (m4_H S hs i).U x0 hF z y
  exact ⟨d, d1, o⟩
theorem h5_lift (ok : A.IsAdmissibleRankSixCurveGroup) (hl : IsBoundedHom ⊤ l) (wv : A.HasWeight₂ ⊤ 1 l) (l0 : l ≠ 0) (V : A.P) : ∃ d, IsFormalCocycle l d ∧ A.bz 1 (fun y => coeff 0 (d y)) V ≠ 0 := by
  obtain ⟨tg, ⟨-, bf, nh, -⟩, rk⟩ := ok
  by_cases cs : ∃ V, A.IsCuspPlace V
  · obtain ⟨H, g, o⟩ := bf V
    obtain ⟨c, z, hc⟩ := (cocycle_forms_eq_eigenforms hp tg ⊤ (ζ := 1) (d1_zero _) (M := 0) (by simp) (η := 1) (by simp)).2.1 H (fun s m => by simpa using g.1 s m) g.2
    obtain ⟨M, C, k, G, hJ, hI⟩ := tg
    obtain ⟨g, n, a, b, y, ⟨fr, -⟩, -⟩ := exists_mc_of_normal_of_cusp (O := ⊤) hp G hJ hI isOpen_univ cs
    generalize Fin.append (Fin.append a b) (y ∘ .succ) = x at fr
    generalize g + g + n = N at x fr
    have := rank_le_card_of_homs_determined A hp rk x (hom_eq_zero_of_isFreeProPOn fr)
    rw [Fintype.card_fin] at this
    obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
    obtain ⟨d, d1, rfl⟩ := exists_isFormalCocycle_coeff_zero_eq_of_free A hp (by omega) fr hl l0 z
    exact ⟨d, d1, fun q => o (by simpa using (hc V).symm.trans q)⟩
  · obtain ⟨g, a, b, hQ, s, ⟨S⟩⟩ := exists_isProPSurfaceGroup_of_no_cusp hp tg rk (not_exists.1 cs)
    exact exists_isFormalCocycle_formValue_ne_zero (Y := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s }) S tg (not_exists.1 cs) nh hl wv l0 V
theorem pair_relation_of_conj_points (tg : A.IsProPGroupOfCurve₂) (wv : A.HasWeight₂ ⊤ 1 l) {z : Fin 2 → A₀.P} {V W : Fin 2 → A.P} (j : ∀ i, A.AreConjugatePlaces₂ ⊤ (V i) (W i)) (q : Q2' A₀ A u l z W) : Q2' A₀ A u l z V := by
  choose γ m e using j
  obtain ⟨a, b, q⟩ := q
  have iv : ∀ x, l x⁻¹ = -l x := fun x => eq_neg_of_add_eq_zero_left (by rw [← map_mul_of_trivial_cocycle wv.1, inv_mul_cancel, hom_apply_one_eq_zero wv.1])
  refine ⟨a * A.π (γ 0) * (A.π (γ 1))⁻¹, b, nearOne_mono (nearOne_and q (nearOne_and wv.2 (eventually_exists_galois_action hp tg))) fun s ⟨q, w, κ, k, _⟩ g g' h => ?_⟩
  have J := fun i => (k.2 _ (m i).1).1
  have := q g (fun i => s * γ i * s⁻¹ * g' i * (γ i)⁻¹) fun i => ⟨(h i).1, (h i).2.1, mul_mem (mul_mem (J i) (h i).2.2.1) (inv_mem (m i).1), by
    rw [← e i, mul_smul, inv_smul_smul, mul_smul, ← (h i).2.2.2, mul_smul, inv_smul_smul, mul_smul]⟩
  simp only [fun i => A.mp.mul _ (mul_mem (J i) (h i).2.2.1) _ (inv_mem (m i).1), fun i => A.mp.mul _ (J i) _ (h i).2.2.1, fun i => co_inv A.mp (m i).1, fun i => (k.2 _ (m i).1).2.2,
    map_mul_of_trivial_cocycle wv.1, iv, fun x => w κ k x trivial, pow_one, padicAbsGalois_smul_def, map_add, map_neg] at this ⊢
  linear_combination this
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (t0 : A₀.IsProPGroupOfCurve₂) {ψ : P →* Q}
include t0
theorem h5_rk (ok : A.IsAdmissibleRankSixCurveGroup) (uq : IsInjectiveLinearOnHoms A₀ A u) : A.HasRank₂ ⊤ 2 ∧ A₀.HasRank₂ ⊤ 2 := by
  obtain ⟨n, l, g, G, n6, -, -, -, -, li, -, hG, -⟩ := u5_b hp ok.1 t0 uq ok.2.2
  obtain ⟨c, z, o⟩ := ok.2.2
  have : LinearIndependent ℂ_[p] fun i => A₀.bz 1 (u (l i)) := Fintype.linearIndependent_iff.2 fun b q => (coefficient_eq_zero_of_values_sum_eq_zero hp A₀ li (fun i => (hG i).2.1.2.1) b fun V => by
    simpa [(hG _).2.2] using congrFun q V)
  exact ⟨⟨_, fun i => z _, o.comp _ (Fin.castLE_injective (by omega : 2 ≤ 6))⟩, _, fun i => (hG _).1.1, this.comp _ (Fin.castLE_injective (by omega : 2 ≤ n))⟩
omit hp [TotallyDisconnectedSpace P] in
theorem h5_con (h : A.π = ψ ∘ A₀.π) : Continuous ψ := by
  obtain ⟨M, C, k, g, eJ, id⟩ := t0
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  refine (g.2.1.isClosedMap.isQuotientMap g.2.1 g.2.2.1).continuous_iff.2 (continuous_of_continuousAt_one (ψ.comp k) ?_)
  rw [ContinuousAt, map_one]
  refine ((tendsto_nhds_of_tendsto_nhdsWithin (co_tend A.mp ⊤)).comp tι).congr fun u => ?_
  obtain ⟨v, a, b⟩ := id (ι u) (eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩))
  rw [h, show u = v from Subtype.ext (AlgEquiv.ext fun x => (hι u x).symm.trans (a x))] at *
  exact congrArg ψ b.symm
theorem liftsToCocyclesOnSubgroup_comp {τ : X.Au} (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (cψ : Continuous ψ) (k : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s)) {Γ} (gq : A₀.IsStableHomTrivialSubgroup Γ) : LiftsToCocyclesOnSubgroup A₀ A (· ∘ ψ) Γ := by
  obtain ⟨S, f, j⟩ := nearOne_and (eventually_mul_conj_inv_mem (A := A) c) gq
  refine ⟨S, f, fun l ⟨⟨z, _⟩, _⟩ => ⟨LinearMap.funLeft _ _ ψ, fun c o => ⟨⟨fun n => (o.1 n).comp cψ, fun a b => (congrArg c (map_mul ψ a b)).trans (o.2 _ _)⟩, rfl⟩, rfl,
    fun s ⟨m', m⟩ μ κ g₀ g => ⟨l (A.π (s * (τ⁻¹ * s * τ)⁻¹)), fun c o => ⟨-c (A.π (s * (τ⁻¹ * s * τ)⁻¹)), funext fun a => ?_⟩⟩⟩⟩
  have t := (j s m).2.1 m' μ g₀
  have q : κ (ψ a) * A.π (s * (τ⁻¹ * s * τ)⁻¹) = A.π (s * (τ⁻¹ * s * τ)⁻¹) * ψ (μ a) := by
    obtain ⟨b, n, rfl⟩ := (galoisActionAndLayers_holds p X hp _ A₀ t0).1 a
    rw [← (g₀.2 b n).2.2, ← (k b n).2, ← (g.2 _ (k b n).1).2.2, ← (k _ (g₀.2 b n).1).2, ← A.mp.mul _ (g.2 _ (k b n).1).1 _ (j s m).1, ← A.mp.mul _ (j s m).1 _ (k _ (g₀.2 b n).1).1]
    congr 1; group
  have q1 := congrArg l q
  have q2 := congrArg c q
  rw [map_mul_of_trivial_cocycle z, map_mul_of_trivial_cocycle z, add_comm, add_right_inj, show l (ψ (μ a)) = l (ψ a) from t.2 (l ∘ ψ) ⟨continuousOn_const, z.2.1.comp cψ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul z]⟩ a trivial] at q1
  rw [o.2, o.2, q1] at q2
  change c (κ (ψ a)) = _ * c (ψ (μ a)) + _ * (ex (l (ψ a)) - 1)
  linear_combination q2
end ProPGrothendieck.HyperbolicCurves
end

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
def h5_K : Prop := A5 fun p _ X P Q _ _ _ _ A₀ A u => ∀ Γ, A₀.IsStableHomTrivialSubgroup Γ → A.IsStableHomTrivialSubgroup Γ → A.CommutatorsSpanMatricesOnFreeLines Γ → ∀ l G G', A.HasCommonWeightOneKernel l → A.HasWeight₂ ⊤ 1 l → IsBoundedHom ⊤ (u l) → A.Gd ⊤ G' → A₀.HasRowsAtZeros (u l) G → A.HasRowsAtZeros l G' →
  ∃ (a r : ℕ) (R₀ : (P → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin a → ℂ_[p]⟦X⟧) (R : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧) (V₀ : Fin a → A₀.P) (V : Fin r → A.P) (T : Set (Fin a)), 3 ≤ r ∧
    (∀ i, X.ev (V₀ i) G = 0 ∧ ((V₀ i).1.valuation G = (V₀ i).1.valuation (A₀.t - X.c (X.ev (V₀ i) A₀.t)) → i ∈ T) ∧ (i ∈ T → ∀ d, IsFormalCocycle (u l) d → coeff 0 (R₀ d i) = A₀.bz 1 (fun y => coeff 0 (d y)) (V₀ i))) ∧
    (∀ j, X.ev (V j) G' = 0 ∧ (∀ k, A.AreConjugatePlaces₂ ⊤ (V j) (V k) → j = k) ∧ ∀ d, IsFormalCocycle l d → coeff 0 (R d j) = A.bz 1 (fun y => coeff 0 (d y)) (V j)) ∧
    (∀ d, IsFormalCocycle (u l) d → A₀.bz 1 (fun y => coeff 0 (d y)) = 0 → (∀ j ∉ T, R₀ d j = 0) → (∀ j ∈ T, coeff 1 (R₀ d j) = 0) → ∀ y, coeff 0 (d y) = 0) ∧
    ∀ (S : Set X.Ω) (β : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] P → ℂ_[p]⟦X⟧), S.Finite → (∀ c, IsFormalCocycle l c → IsFormalCocycle (u l) (β c)) → β (ex ∘ l - 1) = ex ∘ u l - 1 →
      (∀ s ∈ Γ ⊓ X.PointwiseFixingSubgroup S, ∀ μ κ, A₀.IsCompatibleAutomorphismPair s μ → A.IsCompatibleAutomorphismPair s κ → ∃ e : ℂ_[p], ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ex e • β c ∘ μ + b • (ex ∘ u l - 1)) →
      ∀ Rel : Fin a → Fin r → Prop, (∀ i j, Rel i j → i ∈ T) → (∀ z : Fin r → Fin a, (∀ j n, Q2' A₀ A u l ![V₀ (z j), V₀ (z n)] ![V j, V n]) → ∀ j, Rel (z j) j) →
        ∀ i d, IsFormalCocycle l d → (∀ j, Rel i j → R d j = 0) → R₀ (β d) i = 0
def h5_C : Prop := A5 fun _ _ _ _ _ _ _ _ _ A₀ A u => ∀ Γ, A₀.IsStableHomTrivialSubgroup Γ → A.IsStableHomTrivialSubgroup Γ → LiftsToCocyclesOnSubgroup A₀ A u Γ → A.CommutatorsSpanMatricesOnFreeLines Γ → NoBasePointOverMarkedValues A₀ u → ∀ u', LiftsToCocyclesOnSubgroup A₀ A u' Γ → (∀ l, A.HasWeight₂ ⊤ 1 l → u' l = u l) → (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → A₀.bz 1 (u c - u' c) = 0) →
  ∀ S ∈ A₀.𝓩, ∃ l, IsBoundedHom ⊤ l ∧ A.HasWeight₂ ⊤ 1 l ∧ l ≠ 0 ∧ (∃ z ∈ S, ∃ z', IsParallelPair A₀ A u z z' ∧ A.bz 1 l z' = 0) ∧
    ∀ d, IsFormalCocycle l d → A.bz 1 (fun y => coeff 0 (d y)) = 0 → u (fun y => coeff 0 (d y)) = u' fun y => coeff 0 (d y)
theorem h5_core (ro : RowsOfRankTwo) (m55 : ThreeMatchedPointsOfLift) (K : h5_K) : h5_C := by
  rintro p _ X hp Q _ _ _ _ _ _ A ok P _ _ _ _ _ _ A₀ t0 u uq Γ g₀ g ub ai nb u' ⟨S₂, f₂, ub'⟩ uw uz Z hZ
  obtain ⟨l, m, W, G, G', lf, zs, bz', fo, hb₀, lw, rg, gd, bz, rel⟩ := h5_line p X hp Q A ok P A₀ t0 u uq nb Z hZ
  obtain ⟨hl, wv, -⟩ := lf.hb
  have tg := ok.1
  have nh := ok.2.1.2.2.1
  have l0 := h5_l0 hp ok fo
  obtain ⟨rk, rk₀⟩ := h5_rk hp t0 ok uq
  refine ⟨l, hl, wv, l0, ?_, fun d d1 o => ?_⟩
  · obtain ⟨z, z', h⟩ := m55 p X hp Q A ok P A₀ t0 u uq Γ g₀ g ub ai (fun z z' => ∃ k, z k ∈ Z ∧ IsParallelPair A₀ A u (z k) (z' 0) ∧ X.ev (z k) G = 0)
      ⟨l, m, W, G, G', lf, zs, bz', fo, hb₀, lw, rg, bz, fun z j a b c => (rel z j a b c).imp fun k q => ⟨q.1, q.2, b k⟩⟩
    obtain ⟨k, a, b, c⟩ := (h 0 1 (by decide)).2
    exact ⟨_, a, _, b, (b l hl.1).1 ((bz _).trans (by simp [c]))⟩
  obtain ⟨a, r, R₀, R, V₀, V, T, r3, v₀, v, jf, key⟩ := K p X hp Q A ok P A₀ t0 u uq Γ g₀ g ai l G G' fo wv hb₀ zs.1
    (ro p X hp P A₀ t0 rk₀ _ G hb₀ (weight_map_of_isInjectiveLinearOnHoms hp tg uq wv) (mt (uq.1 l hl.1).2.1 l0) lw rg bz) (ro p X hp Q A tg rk l G' hl wv l0 zs.1.1 zs.1.2.1 bz')
  obtain ⟨S₁, f₁, ub⟩ := ub
  obtain ⟨β, b1, b2, b3⟩ := ub l fo
  obtain ⟨β', b1', b2', b3'⟩ := ub' l fo
  rw [uw l wv] at b1' b2' b3'
  choose k cj using fun j => (zs.2.2 _).1 (v j).1
  have sy : ∀ {V W : A.P}, A.AreConjugatePlaces₂ ⊤ V W → A.AreConjugatePlaces₂ ⊤ W V := fun ⟨s, a, b⟩ => ⟨s⁻¹, ⟨inv_mem a.1, trivial⟩, inv_smul_eq_iff.2 b.symm⟩
  have ki : ∀ j n, k j = k n → j = n := fun j n e => (v j).2.1 n (by
    obtain ⟨s, a, b⟩ := sy (cj j)
    obtain ⟨s', a', b'⟩ := cj n
    exact ⟨s' * s, ⟨mul_mem a'.1 a.1, trivial⟩, by rw [mul_smul, b, e, b']⟩)
  have un : ∀ a j n, IsParallelPair A₀ A u a (V j) → IsParallelPair A₀ A u a (V n) → j = n := fun a j n q q' => (v j).2.1 n (conjugate_of_isParallelPair_nonhyperelliptic hp tg nh q q')
  have pj : ∀ a j, IsParallelPair A₀ A u a (W (k j)) → IsParallelPair A₀ A u a (V j) := fun a j q c z => (q c z).trans ⟨formValue_eq_zero_of_conj hp z (cj j), formValue_eq_zero_of_conj hp z (sy (cj j))⟩
  have lo := fun d (o : IsFormalCocycle l d) => cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp)
  have hI : ∀ n j, IsParallelPair A₀ A u (V₀ n) (V j) → n ∈ T := fun n j q => (v₀ n).2.1 (gd _ (v₀ n).1 (by
    obtain ⟨d, a, b⟩ := h5_lift hp ok hl wv l0 (V j)
    exact ⟨_, lo d a, mt (q _ (lo d a)).1 b⟩))
  have hQ : ∀ z : Fin r → Fin a, (∀ j n, Q2' A₀ A u l ![V₀ (z j), V₀ (z n)] ![V j, V n]) → ∀ j, IsParallelPair A₀ A u (V₀ (z j)) (V j) := fun z hz j =>
    (h1c_three (S := fun _ => True) (z := V₀ ∘ z) r3 un (fun j n jn => (Fin.exists_fin_two.1 (rel ![V₀ (z j), V₀ (z n)] ![k j, k n] (mt (ki j n) jn) (Fin.forall_fin_two.2 ⟨(v₀ _).1, (v₀ _).1⟩)
      (pair_relation_of_conj_points hp tg wv (W := ![V j, V n]) (Fin.forall_fin_two.2 ⟨cj j, cj n⟩) (hz j n)))).imp (fun q => ⟨trivial, pj _ _ q.2⟩) fun q => pj _ _ q.2) j).2
  have k1 := key S₁ β f₁ (fun c o => (b1 c o).1) b2 b3 _ hI hQ
  have k2 := key S₂ β' f₂ (fun c o => (b1' c o).1) b2' b3' _ hI hQ
  have δ0 : ∀ d, IsFormalCocycle l d → (fun a => coeff 0 ((β d - β' d) a)) = u (fun a => coeff 0 (d a)) - u' fun a => coeff 0 (d a) := fun d o => by
    rw [← (b1 d o).2, ← (b1' d o).2]; exact funext fun a => map_sub _ _ _
  have δ1 : ∀ d, IsFormalCocycle l d → IsFormalCocycle (u l) (β d - β' d) := fun d o => sub_mem (H := formalCocycleModule (u l)) (b1 d o).1 (b1' d o).1
  have δ2 : ∀ d, IsFormalCocycle l d → A₀.bz 1 (fun a => coeff 0 ((β d - β' d) a)) = 0 := fun d o => δ0 d o ▸ uz _ (lo d o)
  have k3 := fun n d o q => show R₀ (β d - β' d) n = 0 by rw [map_sub, Pi.sub_apply, k1 n d o q, k2 n d o q, sub_zero]
  refine sub_eq_zero.1 ((δ0 d d1).symm.trans (funext (jf _ (δ1 d d1) (δ2 d d1) (fun n m => k3 n d d1 fun j w => (m (hI n j w)).elim) fun n m => ?_)))
  by_cases w : ∃ j, IsParallelPair A₀ A u (V₀ n) (V j)
  swap
  · rw [k3 n d d1 fun j q => (w ⟨j, q⟩).elim, map_zero]
  obtain ⟨j, w⟩ := w
  obtain ⟨d', d2, o'⟩ := h5_lift hp ok hl wv l0 (V j)
  have t := k3 n _ (sub_mem ((formalCocycleModule l).smul_mem (R d' j) d1) ((formalCocycleModule l).smul_mem (R d j) d2)) fun j' w' => by rw [← un _ _ _ w w']; simp [mul_comm]
  have O := fun d o => ((v₀ n).2.2 m _ (δ1 d o)).trans (congrFun (δ2 d o) _)
  refine h5_ser (ρ := R d j) (ρ' := R d' j) ?_ (O d d1) (O d' d2) (((v j).2.2 d d1).trans (congrFun o _)) (((v j).2.2 d' d2).trans_ne o')
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at t ⊢
  linear_combination t
theorem h5_end (K : h5_C) (lf : WeightZeroClassesLift) : H5 := by
  rintro p _ X hp Q _ _ _ _ _ _ A ok P _ _ _ _ _ _ A₀ t0 u uq Γ g₀ g ub ai nb ψ A₁ θ ⟨-, -, cJ, cπ⟩ im uz
  have tg := ok.1
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have cτ : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ θ.commutes a
  have hτ : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s) := fun s m => by
    obtain ⟨s', a, b, d⟩ := im s (cJ ▸ m)
    rw [show τ⁻¹ * s * τ = s' from AlgEquiv.ext fun z => τ.symm_apply_eq.2 (b z), d, cπ]
    exact ⟨a, rfl⟩
  have cψ := h5_con t0 cπ
  have uw : ∀ l, A.HasWeight₂ ⊤ 1 l → l ∘ ψ = u l := fun l w => (sub_eq_zero.1 (weight_one_class_eq_zero_of_form hp t0 (weight_sub₂ (weight_map_of_isInjectiveLinearOnHoms hp tg uq w) (weight_comp_of_curve_map hp tg t0 cτ cψ hτ l w)) (uz l w.1))).symm
  replace K := K p X hp Q A ok P A₀ t0 u uq Γ g₀ g ub ai nb _ (liftsToCocyclesOnSubgroup_comp hp t0 cτ cψ hτ g₀) uw uz
  obtain ⟨l, h, w, l0, -, k⟩ := K _ univ_mem
  obtain ⟨l', h', w', l0', ⟨z, s, z', pl, o⟩, k'⟩ := K {z | ¬ A₀.bz 1 (u l) z = 0} (not_frequently.1 fun q => l0 ((uq.1 l w.1).2.1 (weight_one_class_eq_zero_of_form hp t0 (weight_map_of_isInjectiveLinearOnHoms hp tg uq w) (open_formValue_eq_zero_of_frequently hp (uq.1 l w.1).1 q))))
  refine fun c zc => funext fun y => sub_eq_zero.1 (u5_ind hp tg (Φ := fun c => u c y - c (ψ y)) (fun a l m z z' => by simp [(uq.1 l z).2.2 a m z']; ring) (fun e we => ?_)
    (fun l w => by rw [← uw l w]; exact sub_self _) zc)
  obtain ⟨d, d1, d2⟩ := lf p X hp Q A ok ![l, l'] e (Fin.forall_fin_two.2 ⟨h, h'⟩) (linearIndependent_fin2.2 ⟨mt (weight_one_class_eq_zero_of_form hp tg w') l0', fun a q => s ((pl l w.1).2
    ((congrFun q z').symm.trans (mul_eq_zero_of_right a o)))⟩) we.1 (form_eq_zero_of_weightZero hp tg we)
  have := (uq.1 _ (cocycle_lowest_coeff_of_mem_formalCocycleModule (d1 0).1 0 (by simp))).2.2 1 _ (cocycle_lowest_coeff_of_mem_formalCocycleModule (d1 1).1 0 (by simp))
  rw [k _ (d1 0).1 (d1 0).2, k' _ (d1 1).1 (d1 1).2, one_smul, one_smul] at this
  rw [show e = (fun a => coeff 0 (d 0 a)) + fun a => coeff 0 (d 1 a) from funext fun a => (d2 a).trans (Fin.sum_univ_two _), this]
  exact sub_self _
end ProPGrothendieck.HyperbolicCurves
end
