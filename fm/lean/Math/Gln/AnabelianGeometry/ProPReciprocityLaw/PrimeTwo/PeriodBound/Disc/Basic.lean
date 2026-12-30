import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.BoundedSeries

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Filter Topology Matrix MumfordTateTateForms.LG

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {w v : Fin n → ℂ}
  {r r' : ℝ} {x : Fin n → ℂ_[2]} {F G : Fn n}

theorem Converges.isBounded (h : Converges ι Φ w r F) : Disc.IsBounded r ((Φ.ser w F).map ι.toRingHom) := h.2

theorem Converges.of_isBounded (an : AnalyticAt ℂ F w) (h : Disc.IsBounded r ((Φ.ser w F).map ι.toRingHom)) :
    Converges ι Φ w r F := ⟨an, h⟩

theorem Converges.mono (h : Converges ι Φ w r F) (h₀ : 0 ≤ r') (le : r' ≤ r) : Converges ι Φ w r' F :=
  .of_isBounded h.1 (h.isBounded.mono h₀ le)

theorem Converges.const (c : ℂ) : Converges ι Φ w r fun _ => c :=
  .of_isBounded analyticAt_const (by rw [Raw.ser_const, MvPowerSeries.map_C]; exact Disc.isBounded_C _)

theorem Converges.hasSum (h : Converges ι Φ w r F) (hx : ‖x - ι ∘ Φ.y w‖ < r) :
    HasSum (fun d : Fin n →₀ ℕ => ι ((Φ.ser w F).coeff d) * ∏ i, (x i - ι (Φ.y w i)) ^ d i)
      (Φ.val ι.toRingHom w x F) :=
  (h.isBounded.summable hx).hasSum

theorem Disc.val_eq_seriesSum_taylorSeries (F : Fn n) :
    Φ.val ι.toRingHom w x F = sm (x - ι ∘ Φ.y w) ((Φ.ser w F).map ι.toRingHom) := rfl

theorem Disc.val_const_mul (c : ℂ) (F : Fn n) :
    Φ.val ι.toRingHom w x (fun y => c * F y) = ι c * Φ.val ι.toRingHom w x F := by
  rw [Raw.val, Raw.val, ← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [show (Φ.ser w fun y => c * F y).coeff d = c * (Φ.ser w F).coeff d from MumfordTateTateForms.coeff_taylorSeries_const_mul c _ d, map_mul]
  exact mul_assoc _ _ _

section

variable (hF : Φ.Fam l) (hw : w ∈ Φ.T)
include hF hw

theorem Disc.taylorSeriesAt_add₂ (h : AnalyticAt ℂ F w) (h' : AnalyticAt ℂ G w) : Φ.ser w (F + G) = Φ.ser w F + Φ.ser w G :=
  map_add (Φ.serHom w) ⟨F, hF.mem_analyticSubring_of_analyticAt hw h⟩ ⟨G, hF.mem_analyticSubring_of_analyticAt hw h'⟩

theorem Disc.taylorSeriesAt_mul₂ (h : AnalyticAt ℂ F w) (h' : AnalyticAt ℂ G w) : Φ.ser w (F * G) = Φ.ser w F * Φ.ser w G :=
  map_mul (Φ.serHom w) ⟨F, hF.mem_analyticSubring_of_analyticAt hw h⟩ ⟨G, hF.mem_analyticSubring_of_analyticAt hw h'⟩

theorem Disc.coeff_zero_taylorSeriesAt (F : Fn n) : (Φ.ser w F).coeff 0 = F w :=
  (MumfordTateTateForms.taylorCoeff_zero₄ _).trans (congrArg F (hF.chart.2 w hw).2.1)

theorem Disc.val_congr (e : ∀ τ ∈ Φ.T, F τ = G τ) : Φ.val ι.toRingHom w x F = Φ.val ι.toRingHom w x G := by
  rw [Raw.val, hF.ser_congr hw e, Raw.val]

theorem Disc.val_coordinate (i : Fin n) : Φ.val ι.toRingHom w x (Φ.y · i) = x i :=
  (val_res hF _ hw x _).symm.trans (value_extendZero_coordinate hF _ hw x i)

theorem Converges.congr (h : Converges ι Φ w r F) (e : ∀ τ ∈ Φ.T, F τ = G τ) : Converges ι Φ w r G :=
  ⟨h.1.congr (eventually_of_mem (hF.dom.1.mem_nhds hw) e), hF.ser_congr hw e ▸ h.2⟩

theorem Converges.add (hr : 0 < r) (h : Converges ι Φ w r F) (h' : Converges ι Φ w r G) :
    Converges ι Φ w r (F + G) :=
  .of_isBounded (h.1.add h'.1) (by rw [Disc.taylorSeriesAt_add₂ hF hw h.1 h'.1, map_add]; exact h.isBounded.add hr.le h'.isBounded)

theorem Converges.mul (hr : 0 < r) (h : Converges ι Φ w r F) (h' : Converges ι Φ w r G) :
    Converges ι Φ w r (F * G) :=
  .of_isBounded (h.1.mul h'.1) (by rw [Disc.taylorSeriesAt_mul₂ hF hw h.1 h'.1, map_mul]; exact h.isBounded.mul hr h'.isBounded)

theorem Converges.val_add (hx : ‖x - ι ∘ Φ.y w‖ < r) (h : Converges ι Φ w r F) (h' : Converges ι Φ w r G) :
    Φ.val ι.toRingHom w x (F + G) = Φ.val ι.toRingHom w x F + Φ.val ι.toRingHom w x G := by
  rw [Disc.val_eq_seriesSum_taylorSeries, Disc.taylorSeriesAt_add₂ hF hw h.1 h'.1, map_add]
  exact h.isBounded.seriesSum_add h'.isBounded hx

theorem Converges.val_mul (hx : ‖x - ι ∘ Φ.y w‖ < r) (h : Converges ι Φ w r F) (h' : Converges ι Φ w r G) :
    Φ.val ι.toRingHom w x (F * G) = Φ.val ι.toRingHom w x F * Φ.val ι.toRingHom w x G := by
  rw [Disc.val_eq_seriesSum_taylorSeries, Disc.taylorSeriesAt_mul₂ hF hw h.1 h'.1, map_mul]
  exact h.isBounded.seriesSum_mul h'.isBounded hx

theorem Converges.tendsto_val (hr : 0 < r) (h : Converges ι Φ w r F) :
    Tendsto (Φ.val ι.toRingHom w · F) (𝓝 (ι ∘ Φ.y w)) (𝓝 (ι (F w))) := by
  rw [← Disc.coeff_zero_taylorSeriesAt hF hw F]
  exact (h.isBounded.tendsto_seriesSum_nhds_zero hr).comp (tendsto_sub_nhds_zero_iff.2 tendsto_id)

namespace Disc

theorem norm_val_sub_le {M : ℝ} (h : ∀ d, ‖ι ((Φ.ser w F).coeff d)‖ * r ^ d.degree ≤ M)
    (hx : ‖x - ι ∘ Φ.y w‖ < r) : ‖Φ.val ι.toRingHom w x F - ι (F w)‖ ≤ M * (‖x - ι ∘ Φ.y w‖ / r) := by
  rw [← coeff_zero_taylorSeriesAt hF hw F]
  exact norm_seriesSum_sub_le_schwarz (f := (Φ.ser w F).map ι.toRingHom) h hx

variable (ι) in
def convergent (hr : 0 < r) : Subring (Fn n) where
  carrier := {F | Converges ι Φ w r F}
  zero_mem' := Converges.const 0
  one_mem' := Converges.const 1
  add_mem' := Converges.add hF hw hr
  mul_mem' := Converges.mul hF hw hr
  neg_mem' h := ((Converges.const (-1)).mul hF hw hr h).congr hF hw fun _ _ => neg_one_mul _

theorem mem_convergent {hr : 0 < r} : F ∈ convergent ι hF hw hr ↔ Converges ι Φ w r F := Iff.rfl

def sumHom (hx : ‖x - ι ∘ Φ.y w‖ < r) : convergent ι hF hw ((norm_nonneg _).trans_lt hx) →+* ℂ_[2] where
  toFun F := Φ.val ι.toRingHom w x F
  map_zero' := (Raw.val_const 0).trans (map_zero _)
  map_one' := (Raw.val_const 1).trans (map_one _)
  map_add' F G := Converges.val_add hF hw hx F.2 G.2
  map_mul' F G := Converges.val_mul hF hw hx F.2 G.2

theorem sumHom_apply (hx : ‖x - ι ∘ Φ.y w‖ < r) (F) : sumHom hF hw hx F = Φ.val ι.toRingHom w x F.1 := rfl

theorem converges_sum {J : Type} (hr : 0 < r) (s : Finset J) {F : J → Fn n} (h : ∀ j ∈ s, Converges ι Φ w r (F j)) :
    Converges ι Φ w r fun y => ∑ j ∈ s, F j y :=
  Finset.sum_fn s F ▸ (convergent ι hF hw hr).sum_mem h

theorem val_sum {J : Type} (hx : ‖x - ι ∘ Φ.y w‖ < r) (s : Finset J) {F : J → Fn n}
    (h : ∀ j, Converges ι Φ w r (F j)) :
    Φ.val ι.toRingHom w x (fun y => ∑ j ∈ s, F j y) = ∑ j ∈ s, Φ.val ι.toRingHom w x (F j) := by
  have := map_sum (sumHom hF hw hx) (fun j => ⟨F j, (mem_convergent hF hw).2 (h j)⟩) s
  simpa only [sumHom_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_fn] using this

end Disc

end

namespace Disc

variable (ι Φ) in
def sumMatrix (w : Fin n → ℂ) (x : Fin n → ℂ_[2]) (A : (Fin n → ℂ) → Mx g ℂ) : Mx g ℂ :=
  of fun i j => ι.symm (Φ.val ι.toRingHom w x (A · i j))

theorem sumMatrix_const (A : Mx g ℂ) : sumMatrix ι Φ w x (fun _ => A) = A := by
  ext i j
  exact ι.symm_apply_eq.2 (Raw.val_const _)

section

variable (hF : Φ.Fam l) (hw : w ∈ Φ.T) {A B : (Fin n → ℂ) → Mx g ℂ}
include hF hw

theorem sumMatrix_congr (e : ∀ τ ∈ Φ.T, A τ = B τ) : sumMatrix ι Φ w x A = sumMatrix ι Φ w x B := by
  ext i j
  exact congrArg ι.symm (val_congr hF hw fun τ hτ => by rw [e τ hτ])

theorem converges_matrix_mul (hr : 0 < r) (hA : ∀ i j, Converges ι Φ w r (A · i j))
    (hB : ∀ i j, Converges ι Φ w r (B · i j)) (i j) : Converges ι Φ w r fun y => (A y * B y) i j :=
  converges_sum hF hw hr .univ fun k _ => (hA i k).mul hF hw hr (hB k j)

theorem sumMatrix_mul (hx : ‖x - ι ∘ Φ.y w‖ < r) (hA : ∀ i j, Converges ι Φ w r (A · i j))
    (hB : ∀ i j, Converges ι Φ w r (B · i j)) :
    sumMatrix ι Φ w x (fun y => A y * B y) = sumMatrix ι Φ w x A * sumMatrix ι Φ w x B := by
  ext i j
  have := val_sum hF hw hx .univ fun k => (hA i k).mul hF hw ((norm_nonneg _).trans_lt hx) (hB k j)
  simp only [(hA _ _).val_mul hF hw hx (hB _ _), Pi.mul_apply] at this
  simp only [sumMatrix, of_apply, Matrix.mul_apply, this, map_sum, map_mul]

theorem transport_eq (hx : ‖x - ι ∘ Φ.y w‖ < r) (h : ∀ i j, Converges ι Φ w r (Φ.per · i j)) :
    ProP.Count.Periods.transport Φ ι w x = sumMatrix ι Φ w x Φ.per := by
  change sumMatrix ι Φ w x (fun y => Φ.per y * (Φ.per w)⁻¹) * Φ.per w = _
  rw [sumMatrix_mul (B := fun _ => (Φ.per w)⁻¹) hF hw hx h fun _ _ => .const _, sumMatrix_const,
    nonsing_inv_mul_cancel_right _ _ (hF.per_unit hw)]

end

theorem eventually_mem : ∀ᶠ v in nearby ι Φ w, v ∈ Φ.T := mem_inf_of_left (mem_principal_self _)

theorem tendsto_nearby {X : Type} {L : Filter X} {s : X → Fin n → ℂ} :
    Tendsto s L (nearby ι Φ w) ↔ (∀ᶠ t in L, s t ∈ Φ.T) ∧
      Tendsto (fun t => ι ∘ Φ.y (s t)) L (𝓝 (ι ∘ Φ.y w)) ∧ Tendsto (fun t => ι (Φ.a (s t))) L (𝓝 (ι (Φ.a w))) := by
  rw [nearby, tendsto_inf, tendsto_principal, tendsto_comap_iff, Prod.tendsto_iff]
  rfl

theorem tendsto_coordinates_nearby : Tendsto (ι ∘ Φ.y ·) (nearby ι Φ w) (𝓝 (ι ∘ Φ.y w)) := (tendsto_nearby.1 tendsto_id).2.1

theorem tendsto_primitive_nearby : Tendsto (fun v => ι (Φ.a v)) (nearby ι Φ w) (𝓝 (ι (Φ.a w))) :=
  (tendsto_nearby.1 tendsto_id).2.2

theorem hasBasis_nearby : (nearby ι Φ w).HasBasis (fun ε : ℝ => 0 < ε) fun ε =>
    {v | v ∈ Φ.T ∧ ‖ι ∘ Φ.y v - ι ∘ Φ.y w‖ < ε ∧ ‖ι (Φ.a v) - ι (Φ.a w)‖ < ε} := by
  refine ((Metric.nhds_basis_ball.comap _).principal_inf Φ.T).congr (fun _ => Iff.rfl) fun ε _ => ?_
  ext v
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_ball_iff_norm, Prod.mk_sub_mk, Prod.norm_mk, max_lt_iff]
  rfl

theorem eventually_norm_lt (hr : 0 < r) : ∀ᶠ v in nearby ι Φ w, ‖ι ∘ Φ.y v - ι ∘ Φ.y w‖ < r :=
  hasBasis_nearby.eventually_iff.2 ⟨r, hr, fun _ h => h.2.1⟩

theorem mem_of_mem_nearby (hw : w ∈ Φ.T) {V : Set (Fin n → ℂ)} (hV : V ∈ nearby ι Φ w) : w ∈ V := by
  obtain ⟨ε, hε, h⟩ := hasBasis_nearby.mem_iff.1 hV
  exact h (by simp [hw, hε])

theorem eventually_mem_nearby {V : Set (Fin n → ℂ)} (hV : V ∈ nearby ι Φ w) :
    ∀ᶠ v in nearby ι Φ w, V ∈ nearby ι Φ v := by
  obtain ⟨U, hU, h⟩ := (((nhds_basis_opens _).comap _).principal_inf Φ.T).mem_iff.1 hV
  filter_upwards [mem_inf_of_right (preimage_mem_comap (hU.2.mem_nhds hU.1))] with v hv
  exact (((nhds_basis_opens _).comap _).principal_inf Φ.T).mem_iff.2 ⟨U, ⟨hv, hU.2⟩, h⟩

theorem eventually_nearby_le {V : Set (Fin n → ℂ)} (hV : V ∈ nearby ι Φ w) :
    ∀ᶠ v in nearby ι Φ w, nearby ι Φ v ≤ 𝓟 V :=
  (eventually_mem_nearby hV).mono fun _ => le_principal_iff.2

theorem tendsto_aeval (P : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) :
    Tendsto (fun v => ι (MvPolynomial.aeval (Φ.y v) P)) (nearby ι Φ w) (𝓝 (ι (MvPolynomial.aeval (Φ.y w) P))) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using tendsto_const_nhds
  | add P Q h h' => simpa only [map_add] using h.add h'
  | mul_X P i h =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact h.mul (tendsto_pi_nhds.1 tendsto_coordinates_nearby i)

theorem tendsto_regular_nearby (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hG : G ∈ Φ.Reg) :
    Tendsto (fun v => ι (G v)) (nearby ι Φ w) (𝓝 (ι (G w))) := by
  induction hG using Algebra.adjoin_induction with
  | mem G h =>
    rcases h with rfl | rfl | ⟨i, rfl⟩
    · exact tendsto_primitive_nearby
    · simpa only [map_inv₀] using (tendsto_aeval Φ.d).inv₀ ((map_ne_zero ι).2 (hF.dom.2.2 w hw))
    · exact tendsto_pi_nhds.1 tendsto_coordinates_nearby i
  | algebraMap c => exact tendsto_const_nhds
  | add F G _ _ h h' => simpa only [Pi.add_apply, map_add] using h.add h'
  | mul F G _ _ h h' => simpa only [Pi.mul_apply, map_mul] using h.mul h'

theorem primitive_mem_regular : Φ.a ∈ Φ.Reg := Algebra.subset_adjoin (.inl rfl)

theorem coordinate_mem_regular (i : Fin n) : (Φ.y · i) ∈ Φ.Reg := Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩))

theorem exists_reg {f : BaseFunction Φ} (hf : f ∈ RegK Φ K₀) : ∃ G ∈ Φ.Reg, (fun τ : Φ.T => G τ) = f := by
  have hb := Φ.Reg.algebraMap_mem ⟨(Φ.b : ℂ)⁻¹, Subring.subset_closure (.inl rfl)⟩
  refine reg_le (A := Φ.Reg.toSubring.map (RingHom.pi fun τ : Φ.T => Pi.evalRingHom _ τ.1))
    (pol_ind (fun c hc => ?_) fun i => ⟨_, coordinate_mem_regular i, rfl⟩) ⟨_, primitive_mem_regular, rfl⟩ ?_ ⟨_, hb, rfl⟩ hf
  · exact ⟨_, Φ.Reg.algebraMap_mem ⟨c, Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 hc))⟩, rfl⟩
  · refine ⟨_, Φ.Reg.mul_mem (pow_mem hb (cc Φ)) (Algebra.subset_adjoin (.inr (.inl rfl))), funext fun τ => ?_⟩
    change (Φ.b : ℂ)⁻¹ ^ cc Φ * _⁻¹ = ((Φ.b : ℂ) ^ cc Φ * _)⁻¹
    rw [mul_inv, inv_pow]

theorem same_of_regular (hF : Φ.Fam l) (hw : w ∈ Φ.T) (h : ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w x G = ι (G v))
    (hv : v ∈ Φ.T) : LevelRing.C.Same Φ K₀ (Φ.val ι.toRingHom w x) fun F => ι (F v) := fun F mem => by
  obtain ⟨G, hG, e⟩ := exists_reg mem
  rw [← val_congr hF hw fun τ hτ => congrFun e ⟨τ, hτ⟩, h G hG]
  exact congrArg ι (congrFun e ⟨v, hv⟩)

theorem isUnit_det_of_symplectic {R : Type} [CommRing R] {A : Mx g R} (h : Aᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ R g * A = MumfordTateTateForms.StandardAlternatingMatrix₂ R g) :
    IsUnit A.det :=
  ProP.Count.Periods.isUnit_det_of_similitude isUnit_one (h.trans (one_smul _ _).symm)

theorem sends_unique [Fact l.Prime] (h : MumfordTateTateForms.LG.Std Φ K₀ l) {s t : Fn n → ℂ_[2]} (hs : LevelRing.C.IsTowerPoint l Φ K₀ s)
    (ht : LevelRing.C.IsTowerPoint l Φ K₀ t) {γ γ' : Mx g ℤ_[l]} (a : Φ.Sends s t γ) (a' : Φ.Sends s t γ') : γ = γ' := by
  refine LevelRing.C.padicMatrix_ext_of_mod fun ν m m₁ h₁ => ?_
  obtain ⟨m₂, h₂⟩ := LevelRing.C.exists_isMulVecModPow ν γ' m
  obtain ⟨c₁, e₁⟩ := a ν m m₁ h₁
  obtain ⟨c₂, e₂⟩ := a' ν m m₂ h₂
  obtain ⟨i, hi⟩ := (hs.sep h ν m).1
  refine (funext ((ht.sep h ν m₁).2 m₂ (c₁⁻¹ * c₂) fun j => ?_)).trans h₂
  rw [mul_assoc, ← e₂, e₁, inv_mul_cancel_left₀ (left_ne_zero_of_mul (e₁ i ▸ hi))]

end Disc

namespace Carries

variable [Fact l.Prime] {γ γ' : Mx g ℤ_[l]} {T T' : Mx g ℂ}

theorem same (c : Carries ι Φ w v γ T) (hF : Φ.Fam l) (hw : w ∈ Φ.T) :
    LevelRing.C.Same Φ K₀ (Φ.val ι.toRingHom w (ι ∘ Φ.y v)) fun F => ι (F v) :=
  Disc.same_of_regular hF hw c.regular c.mem

theorem isUnit_det_tate (c : Carries ι Φ w v γ T) : IsUnit γ.det :=
  Disc.isUnit_det_of_symplectic c.tate_symplectic

theorem isUnit_det_deRham (c : Carries ι Φ w v γ T) : IsUnit T.det :=
  Disc.isUnit_det_of_symplectic c.deRham_symplectic

theorem unique (h : MumfordTateTateForms.LG.Std Φ K₀ l) (c : Carries ι Φ w v γ T) (c' : Carries ι Φ w v γ' T') :
    γ = γ' ∧ T = T' :=
  ⟨Disc.sends_unique h c.point (LevelRing.C.pt_ev ι.toRingHom c.mem) c.sends c'.sends,
    ((isUnit_iff_isUnit_det _).2 (h.fam.per_unit c.mem)).mul_left_cancel (c.transport.symm.trans c'.transport)⟩

end Carries

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
