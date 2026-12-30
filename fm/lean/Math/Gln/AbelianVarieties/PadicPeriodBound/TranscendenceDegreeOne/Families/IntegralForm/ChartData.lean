import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.IntegralForm.GhostLift
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.MapsOfJetRows

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.CF
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc E.Cx MumfordTateTateForms.AW GW
open MumfordTateTateForms (slotwiseTensorAction)
open MumfordTateTateForms.AS (hd)
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {δ : ℕ}
def ix : (Uz δ).σ g δ ≃ TensorIndex₃ g δ where
  toFun α t := (α.1.1 t.castSucc).get ((α.2.2 _).2 t.2)
  invFun s := ⟨(Fin.snoc (α := fun _ => Option _) (some ∘ s) none, ⟨δ, by omega⟩), rfl, fun t => by refine Fin.lastCases ?_ (fun t => ?_) t <;> simp⟩
  left_inv α := Subtype.ext (Prod.ext (funext fun t => by
    refine Fin.lastCases ?_ (fun t => by simp) t
    have := α.2.2 (Fin.last _)
    simp at this
    simp [this]) (Fin.ext α.2.1.symm))
  right_inv s := funext fun t => by simp
theorem tensor_apply_index {S : Type} [Zero S] (x : TensorCoordinates₂ g δ S) (α) : tn x α = x (ix α) := dif_pos fun s => (α.2.2 _).2 s.2
theorem tensorPowerEntry_eq_prod {S : Type} [CommRing S] (t : Mx g S) (α α' : (Uz δ).σ g δ) : tensorPowerEntry₂ t α.1 α'.1 = ∏ s, t (ix α s) (ix α' s) := by
  obtain ⟨a, rfl⟩ := ix.symm.surjective α
  obtain ⟨a', rfl⟩ := ix.symm.surjective α'
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, tensorPowerEntry₂, Fin.prod_univ_castSucc]
  simp [ix]
theorem map_tensorPowerEntry {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (t : Mx g S) (r r' : LetterRow g δ) : f (tensorPowerEntry₂ t r r') = tensorPowerEntry₂ (t.map f) r r' := by
  rw [tensorPowerEntry₂, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  cases r.1 s <;> cases r'.1 s <;> simp
variable (Φ δ) in
abbrev Dat (v : Plc K) := (ℕ → Mx g (RegK Φ K)) × (ℕ → RegK Φ K) × ((Fin n →₀ ℕ) → Matrix (TensorIndex₃ g δ) (TensorIndex₃ g δ) (WittVector v.p.1 (RegK Φ K)))
def At (w C : ℕ) {v : Plc K} (x : Dat Φ δ v) {L : Lcl v} {z : Φ.T} {D : NodeJetData Φ K z} (E : JetsIntegralAt L D) (e : TensorCoordinates₂ g δ K) : Prop := (∀ r < w, (x.2.1 r).1 z ≠ 0) ∧
  E.Wit w C x.1 x.2.1 (D.f e) ∧ E.FlatSectionWittCoefficients w x.2.2 ∧ ∀ M ≤ v.p.1, ∃ P, E.Cut M (D.f e) P
def Szs (w C : ℕ) {v : Plc K} (x : Dat Φ δ v) : Prop := (∀ r < w, x.2.1 r ≠ 0 ∧ (x.1 r).det ≠ 0 ∧ x.2.1 r ∈ RegularFunctionsOfLinearDegree Φ K (C * v.p.1 ^ r) ∧ ∀ a a', x.1 r a a' ∈ RegularFunctionsOfLinearDegree Φ K (C * v.p.1 ^ r)) ∧
  ∀ α t t', FD v.p.1 w (RegularFunctionsOfLinearDegree Φ K) C (x.2.2 α t t')
variable [NumberField K] {A : Arith} {l k : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
theorem ex_dat (G : NodeJetsMainStatement) {J : Type} [Fintype J] (s : J → c.NodeClassWithJet) (F : Φ.Frob K (fun i => (s i).z) fun i => (s i).e) (D : ∀ t, NodeJetData Φ K (s t).z) (w : ℕ) :
    ∃ C, Far fun v : Plc K => Nat.card v.k = v.p.1 → ∃ x : Dat Φ δ v, Szs w C x ∧ ∃ L : Lcl v, ∀ t, ∃ E : JetsIntegralAt L (D t), At w C x E fun a => ⟨_, (s t).cls.2.2.1 a⟩ := by
  obtain ⟨-, -, -, -, -, -, lc, no, na, gh, wi, -⟩ := G
  obtain ⟨-, f, a, b, -⟩ := c.std
  have fil := filtration_regularDegree (⟨f, a, inferInstance⟩ : Std Φ K l)
  obtain ⟨C, gh⟩ := gh _ _ _ l Φ K f a inferInstance b δ w J _ D _ (fun t a => ⟨_, (s t).cls.2.2.1 a⟩) (fun _ _ => rfl) F
  obtain ⟨C', na⟩ := na _ _ _ l Φ K f a inferInstance b δ w
  refine ⟨C + C', ?_⟩
  filter_upwards [gh, na, eventually_all.2 fun t => no _ _ _ l Φ K f a inferInstance b _ (D t) δ fun a => ⟨_, (s t).cls.2.2.1 a⟩] with q gh na no v e d
  obtain ⟨L⟩ := lc K v d
  obtain ⟨φ, u, p, gh⟩ := gh v e L
  obtain ⟨nb, p', na⟩ := na v e L
  have p' := fun α t t' => (p' α t t').mono fil (Nat.le_add_left _ C)
  have : Nontrivial (RegK Φ K) := let ⟨z, _⟩ := c.Z_finite_nonempty_le.2.1; (at' Φ K z).domain_nontrivial
  cases isEmpty_or_nonempty J with
  | inl => exact ⟨(1, 1, nb), ⟨fun r _ => ⟨one_ne_zero, by simp, fil.1 (Nat.zero_le _) fil.2.1, NodeJetData.one_mem' (fil.1 (Nat.zero_le _) fil.2.1)⟩, p'⟩, L, isEmptyElim⟩
  | inr h =>
    have m : ∀ r, C * v.p.1 ^ r ≤ (C + C') * v.p.1 ^ r := fun r => Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    refine ⟨(φ, u, nb), ⟨fun r o => ?_, p'⟩, L, fun t => ?_⟩
    · obtain ⟨t⟩ := h
      obtain ⟨E⟩ := (no t v e L).1
      exact ⟨fun z => (gh t E r o).1 (by rw [show u r = 0 from z]; rfl), fun z => (gh t E r o).2.1 (by rw [show (φ r).det = 0 from z]; rfl),
        fil.1 (m r) (p r o).1, fun a a' => fil.1 (m r) ((p r o).2 a a')⟩
    · obtain ⟨E⟩ := (no t v e L).1
      exact ⟨E, fun r o => (gh t E r o).1, fun M M' P x y z => wi _ _ _ l Φ K f a inferInstance b v L _ _ E δ w C φ u _ (gh t E) M M' P x y (by omega), na _ _ E,
        fun M o => ((no t v e L).2 E M o).imp fun _ h => h.1⟩
def γl (x : c.V → Fin (2 * k)) : Fin n →₀ ℕ := mon fun i => x (.inl i)
def γr (x : c.V → Fin (2 * k)) : Ax →₀ ℕ := mon fun i => x (.inr i)
theorem mon_eq (x : c.V → Fin (2 * k)) : mon x = Finsupp.sumElim (γl x) (γr x) ∧ ∑ u, (x u : ℕ) = (γl x).degree + (γr x).degree :=
  ⟨Finsupp.ext fun u => by cases u <;> rfl, by rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]; exact Fintype.sum_sum_type (α₁ := Fin n) (α₂ := Ax) _⟩
def chartWittVector {v : Plc K} (x : Dat Φ δ v) (y : TaylorIndex₂ k c.V c.σU) (α : c.σU) : WittVector v.p.1 (RegK Φ K) := if γr y.2 = 0 then x.2.2 (γl y.2) (ix y.1) (ix α) else 0
def uu {v : Plc K} (x : Dat Φ δ v) (a : ℕ) : RegK Φ K := v.p.1 ^ (a * δ) * x.2.1 a ^ (2 * δ)
variable {s : c.NodeClassWithJet} {W m m' h} {r : s.JetGridPresentation W m m' h} {i} {D₀ : NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀} {v : Win c.F} {C : ℕ}
theorem co {v : Plc K} {L : Lcl v} (E : JetsIntegralAt L D₀) {j} (D : c.NodeFrameData j L.O) (e : D.y = E.y) {M M'} (a : M' + 2 * (2 * k) ≤ M) {P} {f : PS n K} (cut : Van M (L.up (pat E.y P) - f))
    (t : Ax → ℕ) {α} (y : c.V → Fin (2 * k)) (H : ∀ (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < 2 * k → (∀ i, β i < M) →
      MvPowerSeries.coeff β (MvPolynomial.aeval (σ := c.V) (Sum.elim (fun i => .C (D₀.y i) + .X i) fun u => L.up (D.w u)) (hd (Finsupp.sumElim γ γ') (r.F j α))) =
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) f else 0) :
    MvPolynomial.aeval (fun u => WittVector.teichmuller v.p.1 ((D.map L.ρ).pt t u)) (hd (mon y) (r.AuxiliaryBranchFamily j t α)) - (if γr y = 0 then μ Ax (E.te (hd (γl y) P)) else 0) ∈
      VI _ _ (2 * k - ((γl y).degree + (γr y).degree)) ⊔ WittNodeIdeal n Ax v M' := by
  have := core (w := 2 * k) (M' := M') E (by have := c.pos; omega) a D.w (r.F j α) cut H
    (fun u => WittVector.teichmuller v.p.1 ((D.map L.ρ).pt t u) - Nat.cast (Sum.elim 0 t u)) (fun i => by simp [NodeFrameData.pt, NodeFrameData.map, e])
    (fun u => by rw [map_sub, map_natCast]; simp [NodeFrameData.pt, NodeFrameData.map]; ring) (γl y) (γr y)
  rw [← aeval_hasseDeriv_shift _ (Sum.elim (fun _ => 0) fun u => (t u : MvPolynomial (Fin n ⊕ Ax) ℤ)) _ (by rintro (_ | _) <;> simp)] at this
  rw [(mon_eq y).1]
  exact this
theorem wq (sz : ∀ᶠ j in c.UU, m j ≤ (v j).p.1 ∧ m j / 2 + (C + 4 * k) ≤ m j ∧ n * m j ≤ m' j) : ∀ᶠ j in c.UU, ∀ (x : Dat Φ δ (K := K) (v j)) (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L D₀)
    (o : IntegralFormWithFrobenius 𝒥 j E) (ε : RegK Φ K →+* c.cov.S j) T (f : c.cov.S j), At (2 * k) C x E (fun a => ⟨_, s.cls.2.2.1 a⟩) → (∀ x, ε x = c.em j x) →
    T * affM v j (fun a => onL j (Uz δ) fun y y' => if y = y' then ε (uu x a) else 0) = f • (gamM v j _ * affM v j fun a => onL j (Uz δ) (tensorPowerEntry₂ ((x.1 a).map ε))) →
    ChartAndConnectionAlongPresentation v o T fun y α => WittVector.map ε (chartWittVector x y α) := by
  filter_upwards [sz, r.ok] with j sz ok x L E o ε T f ha e e'
  obtain ⟨a, wi, na, cu⟩ := ha
  obtain ⟨P, cu⟩ := cu _ sz.1
  have sf : ∀ α, s.f α = D₀.f (fun a => ⟨_, s.cls.2.2.1 a⟩) (ix α) := fun α =>
    toC_inj ((s.eq.2 α).trans ((tensor_apply_index _ _).trans (D₀.dR δ s.e _ (fun _ => rfl) _).symm))
  generalize (fun a => (⟨_, s.cls.2.2.1 a⟩ : K)) = e₀ at *
  have sy : s.y = D₀.y := funext fun i => Subtype.ext ((s.eq.1 i).trans (D₀.y_eq i).symm)
  have sw : r.w j = fun u => L.up (o.D.w u) := funext fun u => by
    have := congrFun (congrFun o.up.1 0) (.inr u)
    simp only [NodeFrameData.pt, NodeFrameData.map, Sum.elim_inr, (𝒥.is j).2.2.2.1] at this
    exact (add_right_cancel (MvPolynomial.C_injective _ _ (add_right_cancel this))).symm
  refine ⟨ε, chartWittVector x, fun a => tensorPowerEntry₂ (x.1 a), uu x, f, e, fun _ _ => rfl, fun b p => ?_, by simpa only [map_tensorPowerEntry] using e', fun t z z0 => ?_⟩
  · rw [uu, map_mul, map_pow, map_pow, map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := K))]
    refine ((IsUnit.mk0 _ (Nat.cast_ne_zero.2 (v j).p.2.ne_zero)).map _ |>.pow _).mul ((unit_of ?_).pow _)
    refine fun q => a b p (Eq.trans ?_ ((congrArg _ (D₀.s_eq _)).symm.trans q))
    refine Eq.trans ?_ (MumfordTateTateForms.taylorCoeff_zero₄ _).symm
    show _ = MumfordTateTateForms.LG.ext Φ _ (Φ.sec _ 0)
    rw [(c.std.2.1.chart.2 _ s.z.2).2.1]; exact (Subtype.val_injective.extend_apply _ _ _).symm
  have c1 : ∀ y : TaylorIndex₂ k c.V c.σU, bW r v (o.D.map L.ρ) t y - (if γr y.2 = 0 then μ Ax (E.te (hd (γl y.2) (P (ix y.1)))) else 0) ∈
      VI _ _ (2 * k - ((γl y.2).degree + (γr y.2).degree)) ⊔ WittNodeIdeal n Ax (v j) (m j / 2) := fun y => by
    refine (co (M' := m j / 2) E o.D o.up.2.1 (by omega) (cu (ix y.1)) t y.2 fun γ γ' β p q => ?_ :)
    rw [← sf, ← sy, ← sw]
    exact (ok.2.2 y.1).2.2 γ γ' β p (le_trans (by
      rw [Finsupp.degree_eq_sum]; exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => (q i).le).trans_eq (by simp)) sz.2.2)
  have c0 : ∀ α, bW r v (o.D.map L.ρ) t (α, z) - μ Ax (E.te (P (ix α))) ∈ VI _ _ (2 * k) ⊔ WittNodeIdeal n Ax (v j) (m j / 2) := fun α => by
    have := c1 (α, z)
    rwa [show γl z = 0 from Finsupp.ext fun _ => z0 _, show γr z = 0 from Finsupp.ext fun _ => z0 _, if_pos rfl,
      show hd 0 (P (ix α)) = P (ix α) from MvPolynomial.ext _ _ fun β => by simp [coeff_hasseDerivative]] at this
  refine ⟨fun y _ => sup_le_sup_right (verschiebungIdeal_antitone (show dw k true y ≤ 2 * k - ((γl y.2).degree + (γr y.2).degree) by
    rw [← (mon_eq y.2).2]; unfold dw dp; split_ifs; exacts [Nat.zero_le _, le_rfl])) _ (?_ : _ ∈ _ ⊔ WittNodeIdeal n Ax (v j) (m j / 2)), ?_⟩
  · have := c1 y
    by_cases q : γr y.2 = 0
    · by_cases p : (γl y.2).degree < 2 * k
      · have b := sup_le_sup_right (verschiebungIdeal_antitone (Nat.sub_le (2 * k) ((γl y.2).degree + (γr y.2).degree))) _ (sub_mem (μ_mem (na e₀ _ (m j / 2) P _ (ix y.1) cu (by omega) p))
          (Ideal.sum_mem _ fun α (_ : α ∈ Finset.univ) => Ideal.mul_mem_left _ (μ Ax (WittVector.map (L.dn.comp E.s) (x.2.2 (γl y.2) (ix y.1) (ix α)))) (c0 α)))
        rw [if_pos q] at this
        convert add_mem this b using 1
        simp only [chartWittVector, if_pos q, map_sub, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib, ← ix.sum_comp]
        exact (by intros; ring : ∀ a b c d : WittVector (v j).p.1 (Aj Ax n (v j).k), a - b = a - c + (c - d - (b - d))) _ _ _ _
      · rw [Nat.sub_eq_zero_of_le (by omega), verschiebungIdeal_zero, top_sup_eq]; trivial
    · simpa only [chartWittVector, if_neg q, map_zero, zero_mul, Finset.sum_const_zero] using this
  · obtain ⟨B, b, b'⟩ := wi _ (m j / 2) P cu sz.1 (by omega)
    choose B' p p' using fun α => lift (B (ix α)) (by
      have := sub_mem (c0 α) (Ideal.mem_sup_left (map_mem_verschiebungIdeal MvPolynomial.C (b (ix α))))
      rwa [map_sub, sub_sub_sub_cancel_right] at this)
    refine ⟨B', fun α => by rw [p, sub_self]; exact zero_mem _, fun a q α => ?_⟩
    refine Set.mem_of_eq_of_mem ?_ (add_mem (van_C (Ax := Ax) (b' a q (ix α))) (Ideal.sum_mem _ fun α' (_ : α' ∈ Finset.univ) =>
      Ideal.mul_mem_left _ (.C (D₀.s (tensorPowerEntry₂ (x.1 a) α.1 α'.1))) (p' α' a q)) :)
    simp only [slotwiseTensorAction, uu, sf, map_prod, Matrix.map_apply, tensorPowerEntry_eq_prod, map_sub, map_sum, map_mul, map_pow, map_natCast, mul_sub, Finset.sum_sub_distrib, ← ix.sum_comp]
    ring

end TranscendenceDegreeOne.E.CF
