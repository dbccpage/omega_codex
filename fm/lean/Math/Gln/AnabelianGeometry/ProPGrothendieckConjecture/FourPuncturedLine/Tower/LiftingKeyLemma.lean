import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GaloisKernel.Main

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionWeightCriterion IsLocalRing
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem preserves_of_unique_gauss_extension {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring k} {R : ValuationSubring L} {x : L} (τ : L ≃+* L) (σ : k → k)
    (h : ∀ a, τ (algebraMap k L a) = algebraMap k L (σ a)) (o : ∀ a, σ a ∈ O ↔ a ∈ O) (g : LiesOverGaussPoint O (τ x) R) (u : ∀ R', LiesOverGaussPoint O x R' ↔ R' = R) : PreservesValuationSubring₃ τ R := by
  have m : ∀ z, τ.toRingHom z ∈ R ↔ z ∈ R.comap τ.toRingHom := fun _ => Iff.rfl
  have := (u (R.comap τ.toRingHom)).1 ⟨fun a => (m _).symm.trans (by rw [← o, ← g.1, ← h]; rfl), fun a ha => (valuation_map_eq_one_iff m _).1 (by
    have := g.2 _ ((o a).2 ha)
    rwa [← h, ← map_sub] at this)⟩
  exact fun z => (m z).trans (by rw [this])
theorem b7_inv {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring k} {R : ValuationSubring L} {x : L} {t : k} (g : LiesOverGaussPoint O x R) (ht : O.valuation t = 1) :
    LiesOverGaussPoint O (algebraMap k L t / x) R := by
  refine ⟨g.1, fun a ha => ?_⟩
  have x1 : R.valuation x = 1 := by simpa using g.2 0 (zero_mem _)
  have x0 : x ≠ 0 := by rintro rfl; simp at x1
  have t1 := (valuation_map_eq_one_iff g.1 t).2 ht
  rcases ((O.valuation_le_one_iff a).2 ha).eq_or_lt with a1 | a1
  · have a0 : a ≠ 0 := by rintro rfl; simp at a1
    have a' : algebraMap k L a ≠ 0 := by simpa using a0
    have := g.2 (t / a) ((O.valuation_le_one_iff _).1 (by rw [map_div₀, ht, a1, div_one]))
    rw [show algebraMap k L t / x - algebraMap k L a = -(algebraMap k L a * (x - algebraMap k L (t / a)) / x) by rw [map_div₀]; field_simp; ring,
      Valuation.map_neg, map_div₀, map_mul, this, x1, (valuation_map_eq_one_iff g.1 a).2 a1]
    simp
  · have e : R.valuation (algebraMap k L t / x) = 1 := by rw [map_div₀, t1, x1, div_one]
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [e]; exact (valuation_map_lt_one_iff_of_mem_iff₂ g.1 a).2 a1), e]
section
variable {k k₀ Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] [Group Q] [TopologicalSpace Q] [Pf Q]
theorem b7_gal (U : BranchedGaloisCover k₀ Q) {v : U.KK} (hv : k₀⟮v⟯ = fx k₀ U.af ⊤) (ρ : RingAut U.KK) (c : ∀ a, ρ (algebraMap k₀ _ a) = algebraMap k₀ _ a) (e : ρ v = v) :
    ∃ q, ∀ z, U.af q z = ρ z := by
  have : k₀⟮v⟯ ≤ (ρ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField c := adjoin_simple_le_iff.2 e
  exact AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv (M := fx k₀ U.af ⊤) U.lin.2 (fun z h => ⟨⟨z, (tower_mem_fixedField_top_iff U z).2 h⟩, rfl⟩) (fun f m => (tower_mem_fixedField_top_iff U m.1).1 m.2 f)
    { ρ with commutes' := fun m => this (hv.ge m.2) }
theorem b7_key {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k₀ Q} {O : ValuationSubring k} {π : k → k₀} {R : ValuationSubring T.KK} {r : T.KK → U.KK} {u : T.KK} (hπ : NodalCurveReduction.IsResidueMap₂ O π) (hu : u ∈ fx k T.af ⊤)
    (g : ∀ R', LiesOverGaussPoint O u R' ↔ R' = R) (s : NodalCurveReduction.IsResidueMap₂ R r) (c : ∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ _ (π a)) (hv : k₀⟮r u⟯ = fx k₀ U.af ⊤)
    (f : ∀ d, ∀ z ∈ R, r (T.af d z) = U.af d (r z)) {σ : k → k} {τ κ B} (o : T.LiesOverWithActionFixing σ τ κ B) {σ' : k₀ → k₀} {τ' κ' B'} (o' : U.LiesOverWithActionFixing σ' τ' κ' B')
    (m : ∀ a, σ a ∈ O ↔ a ∈ O) (n : ∀ a ∈ O, π (σ a) = σ' (π a)) (g' : LiesOverGaussPoint O (τ u) R) (e : τ' (r u) = r (τ u)) : ∃ q, ∀ d, κ' d = q * κ d * q⁻¹ := by
  have G := (g R).2 rfl
  have uR : u ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (G.2 0 (zero_mem _)).le)
  have kd : ∀ d, PreservesValuationSubring₃ (T.af d) R := fun d => kp_of_unique_gs (T.af d) id (T.lin.1 d) (fun _ => Iff.rfl) ((tower_mem_fixedField_top_iff T u).1 hu d) g
  have K := preserves_of_unique_gauss_extension τ σ o.1 m g' g
  obtain ⟨τ₀, t⟩ := exists_residue_ringAut_of_preserves s τ K
  have w : ∀ d y, τ₀ (U.af d y) = U.af (κ d) (τ₀ y) := fun d y => by
    obtain ⟨z, a, rfl⟩ := s.sur y
    rw [← f d z a, t _ ((kd d _).2 a), t _ a, o.2.1, f _ _ ((K _).2 a)]
  obtain ⟨q, hq⟩ := b7_gal U hv (τ'.trans τ₀.symm) (fun y => τ₀.symm_apply_eq.2 (by
    obtain ⟨a, b, rfl⟩ := hπ.sur y
    refine (o'.1 _).trans ?_
    rw [← n a b, ← c a b, t _ ((G.1 a).2 b), o.1, c _ ((m a).2 b)])) (τ₀.symm_apply_eq.2 (e.trans (t u uR).symm))
  have j : ∀ z, τ' z = U.af (κ q) (τ₀ z) := fun z => by rw [← w, hq]; exact (τ₀.apply_symm_apply _).symm
  refine ⟨κ q, fun d => eq_mul_inv_of_mul_eq (U.inj (RingEquiv.ext fun y => ?_))⟩
  obtain ⟨y, rfl⟩ := τ₀.surjective y
  rw [gal_mul, gal_mul, ← j, ← o'.2.1, j, w]
end
open Cardinal Classical in
theorem b7_of (lf : LF) (sp : TowerReduces) (rp : TowerOverMoreConstants) : B7 := by
  rintro p _ Ω _ _ _ _ t hp ht ha X j ⟨T, u, P, ln, lk, τi, κi, oi, ui, ki⟩ V e m F _ _ _ v he e0 e1 cv
  have h0 : ℵ₀ < #(PadicAlgCl p) := aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)
  obtain ⟨η, -⟩ := emb_card ℚ Ω (PadicAlgCl p) mk_le_aleph0 h0 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ⟮t⟯ Ω).trans (max_le
    ((cardinalMk_adjoin_le ℚ {t}).trans (max_le (max_le (mk_le_aleph0.trans h0.le) (mk_le_aleph0.trans h0.le)) h0.le)) h0.le))
  have : IsLocalHom e := ⟨fun y h => by_contra fun n => h.ne_zero ((he y).2 ((V.valuation_lt_one_iff y).1 n))⟩
  let ι := ResidueField.lift e
  have := DiscVertices.isAlgClosed_residueField_valuationSubring₂ V
  have : CharZero (ResidueField V) := ι.charZero
  let π : Ω → ResidueField V := fun y => if h : y ∈ V then residue V ⟨y, h⟩ else 0
  have pi : ∀ y h, π y = residue V ⟨y, h⟩ := fun y h => dif_pos h
  have ip : ∀ y h, ι (π y) = e ⟨y, h⟩ := fun y h => by rw [pi y h]; exact ResidueField.lift_residue_apply _ _
  have hπ : NodalCurveReduction.IsResidueMap₂ V π := ⟨fun y h z h' => by rw [pi _ h, pi _ h', pi _ (add_mem h h'), ← map_add]; rfl,
    fun y h z h' => by rw [pi _ h, pi _ h', pi _ (mul_mem h h'), ← map_mul]; rfl, fun y h => by rw [pi _ h, DiscVertices.residue_eq_zero_iff_valuation_lt_one₅], fun c => by
      obtain ⟨y, rfl⟩ := residue_surjective c
      exact ⟨y, y.2, pi _ y.2⟩⟩
  have one : ∀ y : V, e y ≠ 0 → V.valuation y = 1 := fun y h => ((V.valuation_le_one y).eq_or_lt).resolve_right (mt (he y).2 h)
  have un : IsIntegralAwayFromCuspsAndP t p V := ⟨one (p * ⟨t, m⟩ * (1 - ⟨t, m⟩)) (by
    rw [map_mul, map_mul, map_sub, map_one, map_natCast]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) e0) (sub_ne_zero.2 e1.symm)), m⟩
  obtain ⟨R, U, r, P₀, g, s, c, l0, f⟩ := sp p Ω X.Q _ T t u P hp ⟨η⟩ ln _ V π ⟨ι⟩ hπ un
  obtain ⟨ε, h, a1, a2, a3, a4, a5, a6, a7, a8⟩ := rp p _ X.Q _ U _ _ P₀ hp ⟨ι⟩ l0 ι F v _ (congrArg _ (ip t m).symm) cv
  have hu : u ∈ fx Ω T.af ⊤ := ln.2.2.2.1.le (mem_adjoin_simple_self _ u)
  have G := (g R).2 rfl
  have mv : ∀ (a : F ≃+* F) σ τ κ, U.LiesOverWithActionFixing σ τ κ ∅ → (∀ z, ε (τ z) = a (ε z)) → AbsoluteGenusZero.N.CarriesFunctionTo a (fun s => κ (h s)) h := fun a σ τ κ o b y y' n =>
    U.inj (RingEquiv.ext fun z => ε.injective (by
      obtain ⟨z, rfl⟩ := τ.surjective z
      rw [a3, b, n, ← a3, ← b, o.2.1]))
  refine ⟨h, a4, a5, a6, a7, fun a => ⟨fun b b' => ?_, fun γ b b' => ?_⟩⟩
  · obtain ⟨τ, κ, o, n⟩ := a8 a (RingEquiv.refl _) (fun c => by rw [b]; rfl) rfl (.inr b')
    have G' := b7_inv G (one ⟨t, m⟩ e0)
    have u1 : R.valuation u = 1 := by simpa using G.2 0 (zero_mem _)
    have u0 : u ≠ 0 := by rintro rfl; simp at u1
    have uR := (R.valuation_le_one_iff _).1 u1.le
    have r0 : r u ≠ 0 := fun z => u1.not_lt ((s.ker u uR).1 z)
    obtain ⟨q, hq⟩ := b7_key hπ hu g s c l0.2.2.2.1 f oi o (fun _ => .rfl) (fun _ _ => rfl) (ui ▸ G') (ε.injective (by
      have := s.mul (algebraMap Ω _ t / u) ((R.valuation_le_one_iff _).1 (by simpa only [map_zero, sub_zero] using (G'.2 0 (zero_mem _)).le)) u uR
      rw [div_mul_cancel₀ _ u0, c t m] at this
      rw [n, ui, ← div_eq_of_eq_mul r0 this, map_div₀, a2, a1, b', ip t m]))
    exact ⟨q, fun y y' z => (mv _ _ τ κ o n y y' z).trans (by simp only [hq, ki])⟩
  · have K : PreservesValuationSubring₃ γ.toRingEquiv V := fun x => ⟨fun a => by_contra fun n => by
      have l : V.valuation x⁻¹ < 1 := valuation_lt_one_iff_zero_or_inv_not_mem.2 (.inr (by rwa [inv_inv]))
      obtain ⟨i, z⟩ := b' ⟨_, (V.valuation_le_one_iff _).1 l.le⟩
      rw [(he ⟨x⁻¹, _⟩).2 l, map_zero, he, valuation_lt_one_iff_zero_or_inv_not_mem] at z
      simp only [map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at z
      exact z.elim (fun e => n (e ▸ zero_mem _)) (· a), fun a => (b' ⟨x, a⟩).1⟩
    have gt : γ.toRingEquiv t = t := γ.commutes (AdjoinSimple.gen ℚ t)
    obtain ⟨σ, hσ⟩ := exists_residue_ringAut_of_preserves hπ _ K
    obtain ⟨τ, κ, o, n⟩ := a8 a σ (fun y => by
      obtain ⟨y, i, rfl⟩ := hπ.sur y
      rw [hσ y i, ip y i, ip _ ((K y).2 i)]
      exact (b' ⟨y, i⟩).2.symm) (by rw [hσ t m, gt]) (.inl b)
    obtain ⟨τ₁, κ₁, o₁, -⟩ := ((lf p Ω X.Q _ T t u P hp ⟨η⟩ ln).1 _ gt).1
    have tu := o₁.2.2 u (Finset.mem_singleton_self u)
    obtain ⟨q, hq⟩ := b7_key hπ hu g s c l0.2.2.2.1 f o₁ o K (fun y i => (hσ y i).symm) (tu.symm ▸ G) (ε.injective (by rw [n, tu, a1, b]))
    obtain ⟨d, d1, d2⟩ := lk γ τ₁ κ₁ o₁
    refine ⟨X.A.N.j q * d, by rw [map_mul, (X.A.N.ex _).2 ⟨q, rfl⟩, one_mul, d1], fun y y' z => (congrArg X.A.N.j (mv _ _ τ κ o n y y' z)).trans ?_⟩
    simp only [hq, map_mul, map_inv, d2, mul_inv_rev, mul_assoc]
end ProPGrothendieck.FourPuncturedLine.G
