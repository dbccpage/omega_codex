import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.PairingVanishing

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
section
open ProPGrothendieck.SO.M Filter Topology AbsoluteGrothendieck.SecondMomentDistributions MulAction
open ProPGrothendieck.MarkedSurfaceGroups (MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem pairing_sum_eq_zero_of_relator_eq_one {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) (l : SO.M.MarkedLevel M) (W : Subgroup M.Y.Q) [W.Normal] (o : IsOpen (W : Set M.Y.Q)) (e : W.comap M.i = l.O.toSubgroup) : ∃ ρ : W →* l.Y.Q, Continuous ρ ∧
    (∀ (u : l.O.toSubgroup) (w : W), w.1 = M.i u → ρ w = l.q u) ∧ (∀ d z (w : W), w.1 = d * M.i' z * d⁻¹ → ρ w = 1) ∧ ∀ (f : l.Y.Q → ℤ_[p]) (m : M.Y.Q → ℤ_[p]), IsZeroExtendedHom ⊤ f → IsZeroExtendedHom W m → (∀ z, m (M.i z) = 0) →
      ∀ h (a b : Fin h → W), ProPGrothendieck.rel a b = 1 → ∑ i, (f (ρ (a i)) * m (b i) - f (ρ (b i)) * m (a i)) = 0 := by
  have := QuotientGroup.discreteTopology o
  have : MeasureValuedCocycles.Pf l.Y.Q := {}
  have ci := M.dbl.2.2.1
  let S : M.Y.Q ⧸ W → Prop := fun x => ∃ z, (M.i z : M.Y.Q ⧸ W) = x
  have S1 : ∀ z x, S x → S (M.i z • x) := by rintro z _ ⟨y, rfl⟩; exact ⟨z * y, by rw [map_mul]; rfl⟩
  have S2 : ∀ z x, S ((M.i z)⁻¹ • x) ↔ S x := fun z x => ⟨fun h => by simpa using S1 z _ h, map_inv M.i z ▸ S1 _ x⟩
  have : ∀ y : M.Q, ∃ σ : _ → M.Q, ∀ x, S x → (M.i (σ x) : M.Y.Q ⧸ W) = x ∧ σ ((M.i y)⁻¹ • x) * (σ x)⁻¹ ∈ Subgroup.zpowers y := fun y => by
    let R := orbitRel ((Subgroup.zpowers y).map M.i) (M.Y.Q ⧸ W)
    choose! s hs using fun x (h : S x) => h
    choose g g1 g2 using fun x => (Quotient.mk_out' (s₁ := R) x).elim fun ⟨_, g, a, rfl⟩ b => (⟨g, a, b⟩ : ∃ g ∈ Subgroup.zpowers y, M.i g • x = (Quotient.mk'' x : Quotient R).out)
    refine ⟨fun x => (g x)⁻¹ * s (Quotient.mk'' x : Quotient R).out, fun x h => ⟨?_, ?_⟩⟩
    · rw [map_mul, map_inv]
      exact inv_smul_eq_iff.2 ((hs _ (g2 x ▸ S1 _ x h)).trans (g2 x).symm)
    · beta_reduce
      rw [show (Quotient.mk'' ((M.i y)⁻¹ • x) : Quotient R) = Quotient.mk'' x from Quotient.sound' ⟨(⟨_, y, Subgroup.mem_zpowers y, rfl⟩ : Subgroup.map _ _)⁻¹, rfl⟩]
      simpa [mul_assoc] using mul_mem (inv_mem (g1 _)) (g1 x)
  choose σ hσ using fun k => this (M.x k)
  have mO : ∀ k k' g x, S x → (σ k x)⁻¹ * g * σ k' ((M.i g)⁻¹ • x) ∈ l.O.toSubgroup := fun k k' g x h => e.le (show M.i _ ∈ W by
    rw [mul_assoc, map_mul, map_inv, map_mul, ← QuotientGroup.eq, (hσ k x h).1]
    exact ((congrArg (M.i g • ·) (hσ k' _ ((S2 g x).2 h)).1).trans (smul_inv_smul _ _)).symm)
  let v k k' g x := if h : S x then l.q ⟨_, mO k k' g x h⟩ else 1
  have v1 : ∀ k k' k'' g h x, v k k'' (g * h) x = v k k' g x * v k' k'' h ((M.i g)⁻¹ • x) := fun k k' k'' g h x => by
    by_cases s : S x
    · simp only [v, dif_pos s, dif_pos ((S2 g x).2 s), ← map_mul l.q]
      exact congrArg _ (Subtype.ext (by simp [mul_assoc, mul_smul]))
    · simp only [v, dif_neg s, dif_neg (mt (S2 g x).1 s), one_mul]
  have v2 : ∀ k x, v k k (M.x k) x = 1 := fun k x => dite_eq_right_iff.2 fun s => l.ker.ge (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 ⟨_, .inr ⟨k, (σ k x)⁻¹, rfl⟩, subset_closure
    ((mul_mem (Subgroup.mem_zpowers _) (hσ k x s).2).imp fun n w => by simp only [conj_zpow, w]; simp [mul_assoc])⟩)
  obtain ⟨c, c1, c2, c3, c4⟩ := gl_up M (C.proP_surfaceGroup l.Y) ⟨1, by simp, by simp, by simp, by simp⟩ (fun _ => continuous_const) (v M.o M.o) (fun k => v M.o k 1) (continuous_pi fun x => by
      by_cases s : S x
      · simp only [v, dif_pos s]
        exact l.con.comp (((continuous_const_mul _).mul ((continuous_of_discreteTopology (f := σ M.o)).comp (ci.inv.smul continuous_const))).subtype_mk fun g => mO _ _ g x s)
      · simp only [v, dif_neg s]; exact continuous_const) (fun g h x => (v1 _ _ _ g h x).trans (mul_one _).symm) (fun _ _ _ => rfl) (funext fun x => by simpa using v1 M.o M.o M.o 1 1 x)
    fun k x => congrArg (· * 1) ((v1 _ _ _ _ _ _).symm.trans <| show v M.o k (M.x k * 1) x = v M.o k 1 x by rw [mul_one, ← one_mul (M.x k), v1 _ k, v2, mul_one])
  replace c2 : ∀ g h x, c (g * h) x = c g x * c h (g⁻¹ • x) := fun g h x => (c2 g h x).trans (mul_one _)
  have c0 : ∀ x, c 1 x = 1 := fun x => by simpa using c2 1 1 x
  have fx : ∀ w ∈ W, w⁻¹ • (1 : M.Y.Q ⧸ W) = 1 := fun w m => (QuotientGroup.eq_one_iff _).2 (mul_mem (inv_mem m) (one_mem W))
  have s1 : S 1 := ⟨1, by simp⟩
  let r : l.O.toSubgroup := ⟨σ M.o 1, e.le ((QuotientGroup.eq_one_iff (M.i _)).1 (hσ M.o _ s1).1)⟩
  refine ⟨(MulAut.conj (l.q r)).toMonoidHom.comp (.mk' (fun w => c w 1) fun x y => (c2 x y 1).trans (by rw [fx _ x.2])), show Continuous fun w : W => l.q r * c w 1 * (l.q r)⁻¹ by fun_prop, fun u w k => ?_, fun d z w k => ?_,
    fun f m hf hm m0 h a b k => ?_⟩
  · show l.q r * c w 1 * (l.q r)⁻¹ = _
    simp only [k, (c3 _).1, v, dif_pos s1, ← map_inv l.q, ← map_mul l.q]
    exact congrArg _ (Subtype.ext (by simp [r, fx _ (k ▸ w.2), mul_assoc]))
  · have := c2 w d 1
    rw [fx _ w.2, k, inv_mul_cancel_right, c2, (c3 z).2, Pi.one_apply, mul_one, right_eq_mul, ← k] at this
    exact (map_eq_one_iff _ (MulAut.conj _).injective).2 this
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  have fa := fun x y => hf.2.2 x trivial y trivial
  have f1 : f 1 = 0 := by simpa using fa 1 1
  let s x : M.Y.Q := if S x then M.i (σ M.o x) else x.out
  have s2 : ∀ x, (s x : M.Y.Q ⧸ W) = x := fun x => by by_cases t : S x <;> simp [s, t, hσ]
  have s3 : ∀ g x, (s x)⁻¹ * g * s (g⁻¹ • x) ∈ W := fun g x => by rw [mul_assoc, ← QuotientGroup.eq, s2]; exact ((congrArg (g • ·) (s2 _)).trans (smul_inv_smul _ _)).symm
  let μ g x := m ((s x)⁻¹ * g * s (g⁻¹ • x))
  have μ1 : ∀ g h x, μ (g * h) x = μ g x + μ h (g⁻¹ • x) := fun g h x => Eq.trans (congrArg m (by simp [mul_assoc, mul_smul])) (hm.2.2 _ (s3 g x) _ (s3 h _))
  have μ0 : ∀ x, μ 1 x = 0 := fun x => by simpa using μ1 1 1 x
  have μ2 : ∀ k g z x, f (v M.o k g x) * μ (M.i z) ((M.i g)⁻¹ • x) = 0 := fun k g z x => by
    by_cases t : S x
    · simp only [μ, s, S2, t, if_true]; rw [← map_inv M.i (σ _ _), ← map_mul, ← map_mul, m0, mul_zero]
    · simp only [v, dif_neg t, f1, zero_mul]
  have cμ : Continuous fun z : M.Y.Q × _ => μ z.1 z.2 := have : Continuous s := continuous_of_discreteTopology; hm.1.comp (by fun_prop)
  obtain ⟨H, -, H1, -⟩ := gl_up M (A := Multiplicative ℤ_[p]) proP_multiplicative_padicInt₃ ⟨fun g h x => .ofAdd (f (c g x) * μ h (g⁻¹ • x)), fun _ _ _ _ => mul_comm _ _, by simp [c0, f1], by simp [μ0], fun g h k x => by
      simp only [← ofAdd_add, c2, fa, μ1, mul_inv_rev, mul_smul]; congr 1; ring⟩ (fun x => (hf.1.comp ((continuous_apply x).comp (c1.comp continuous_fst))).mul (cμ.comp (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))))
    1 (fun k x => .ofAdd (f (c (M.t k) x) * μ (M.t k) x)) continuous_const (fun g h x => by simp [(c3 g).1, μ2]) (fun g h x => by simp [(c3 g).2, f1]) (funext fun x => by simp [M.dbl.2.2.2.2.2.2.2.1, μ0]) fun k x => by
      have t := mul_eq_of_eq_mul_inv (M.dbl.2.2.2.2.2.2.2.2.1 k)
      have i := congrArg (fun g => f (c g x)) t
      have j := congrArg (μ · x) t
      have q := μ2 k 1 (M.x k) x
      simp only [c2, fa, μ1, (c3 _).2, Pi.one_apply, f1, map_one, inv_one, one_smul, ← c4] at i j q
      simp only [Pi.one_apply, one_mul, ← ofAdd_add]
      congr 1
      linear_combination μ (M.t k) ((M.i (M.x k))⁻¹ • x) * i + f (c (M.t k) x) * j - q
  have w1 : s 1 ∈ W := (QuotientGroup.eq_one_iff _).1 (s2 1)
  have := fun h => primitive_surfaceRelation_eq_sum (h := h) (f := fun w : W => f (l.q r * c w 1 * (l.q r)⁻¹)) (m := fun w => m w) (H := fun w => (H w 1).toAdd) (fun x y => by rw [← fa, Subgroup.coe_mul, c2, fx _ x.2]; congr 1; group) (fun x y => by
    have i := fa (l.q r * c x 1 * (l.q r)⁻¹) (l.q r)
    have j := hm.2.2 _ w1 _ (s3 y 1)
    rw [inv_mul_cancel_right, fa, add_comm, add_left_inj] at i
    rw [fx _ y.2, mul_assoc, mul_inv_cancel_left, hm.2.2 _ y.2 _ w1, add_comm, add_right_inj, ← mul_assoc] at j
    rw [← i, j, Subgroup.coe_mul, H1, fx _ x.2]
    simp only [toAdd_mul, toAdd_ofAdd, μ, fx _ x.2, fx _ y.2])
  exact (this h a b).symm.trans (k ▸ this 0 Fin.elim0 Fin.elim0)
end
open ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} {W : Subgroup M.Y.Q} {I : Subgroup M.Y.Q → M.Y.Q → M.Y.Q → ℤ_[p]}
theorem pairing_vanishing_Pz (l : SO.M.MarkedLevel M) (cr : IsOpenCharacteristicSubgroup W) (hW : W.comap M.i = l.O.toSubgroup) {h} {a b : Fin h → W} (s : IsProPSurfaceGroup p a b) (ρ : W →* l.Y.Q) (c : Continuous ρ)
    (r1 : ∀ (u : l.O.toSubgroup) (w : W), w.1 = M.i u → IsConj (l.q u) (ρ w)) 
    (r3 : ∀ (f : l.Y.Q → ℤ_[p]) (m : M.Y.Q → ℤ_[p]), IsZeroExtendedHom ⊤ f → IsZeroExtendedHom W m → (∀ u, m (M.i u) = 0) → ∑ k, (f (ρ (a k)) * m (b k) - f (ρ (b k)) * m (a k)) = 0) (hI : IsIntersectionPairingFamily I) (w : W) (r2 : ρ w = 1) (k : ∀ c ∈ ⋃₀ MarkedSurfaceGroups.In M.x, I W w (M.i c) = 0) (y) : PairingVanishesOn W (M.i y) w := by
  classical
  obtain ⟨J, hJ⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist l.Y
  obtain ⟨g, x, L, t, B⟩ := exists_surface_generators_dual_basis l.Y (U := ⊤) isOpen_univ
  obtain ⟨e, he⟩ := pairing_dual_to_system_form hI cr.1 s
  obtain ⟨e', he'⟩ := pairing_dual_to_system_form hJ isOpen_univ t
  obtain ⟨δ, hδ⟩ := exists_familyForm_eq_mul_of_rel (SurfaceActionWeightCriterion.surfSys_of_sf t) (a := fun k => ρ (a k)) (b := fun k => ρ (b k)) (fun _ => trivial) (fun _ => trivial) ((map_surface_relator₅ ρ a b).trans (by rw [s.2.1, map_one]))
  have pb : ∀ m : l.Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ m → ∃ m', IsZeroExtendedHom W m' ∧ ∀ w : W, m' w = m (ρ w) := fun m o =>
    ⟨_, Ho_indicator_of_isHom cr.1 (l := fun d => if k : d ∈ W then m (ρ ⟨d, k⟩) else 0) ⟨continuousOn_iff_continuous_domRestrict.2 ((o.1.comp c).congr fun w => Eq.symm (by exact dif_pos w.2)), fun u i v j => by
      simp only [dif_pos i, dif_pos j, dif_pos (mul_mem i j)]
      exact (congrArg m (map_mul ρ ⟨u, i⟩ ⟨v, j⟩)).trans (o.2.2 _ trivial _ trivial)⟩, fun w => by simp⟩
  have cj : ∀ m : l.Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ m → ∀ u : l.O.toSubgroup, m (ρ ⟨M.i u, hW.ge u.2⟩) = m (l.q u) := fun m o u => by
    obtain ⟨v, k⟩ := isConj_iff.1 (r1 u ⟨M.i u, hW.ge u.2⟩ rfl)
    have := o.2.2 (v * l.q u * v⁻¹) trivial v trivial
    rw [inv_mul_cancel_right, o.2.2 _ trivial _ trivial, add_comm] at this
    rw [← k, ← add_right_cancel this]
  have key : ∀ w : W, (∀ c ∈ ⋃₀ MarkedSurfaceGroups.In M.x, I W w (M.i c) = 0) → ∃ v, (∀ u : l.O.toSubgroup, J ⊤ v (l.q u) = I W w (M.i u)) ∧ ∀ m, IsZeroExtendedHom ⊤ m → e' * m (ρ w) = e * δ * m v := fun w k => by
    have ho := u_ho hI cr.1 w.2
    obtain ⟨f, f1, f2⟩ := form_descends_to_level_of_marks_eq_zero l hW ho k
    obtain ⟨v, -, rfl⟩ := ((hJ ⊤ isOpen_univ).1 _).1 f1
    refine ⟨v, f2, fun m o => ?_⟩
    obtain ⟨f', g1, g2⟩ := pb _ f1
    obtain ⟨m', m1, m2⟩ := pb _ o
    have u1 := he _ w.2 m' (isHom_of_Ho_of_le m1 le_rfl)
    have u2 := he' v trivial m (isHom_of_Ho_of_le o le_rfl)
    have u3 := hδ _ _ (isHom_of_Ho_of_le f1 le_rfl) (isHom_of_Ho_of_le o le_rfl)
    have u4 := r3 m (I W w - f') o ⟨ho.1.sub g1.1, fun u n => by simp [ho.2.1 u n, g1.2.1 u n], fun u i v j => by simp only [Pi.sub_apply, ho.2.2 u i v j, g1.2.2 u i v j]; ring⟩ fun u => by
      by_cases n : M.i u ∈ W
      · exact sub_eq_zero.2 ((f2 ⟨u, hW.le n⟩).symm.trans ((cj _ f1 ⟨u, hW.le n⟩).symm.trans (g2 ⟨_, n⟩).symm))
      · simp [ho.2.1 _ n, g1.2.1 _ n]
    have u5 : familySymplecticForm (fun i => (a i).1) (fun i => (b i).1) (I W w) m' = familySymplecticForm (fun k => ρ (a k)) (fun k => ρ (b k)) (J ⊤ v) m := by
      rw [← add_zero (familySymplecticForm _ _ (I W w) m'), ← u4]
      simp only [familySymplecticForm, Pi.sub_apply, m2, g2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [u5, u3, m2] at u1
    linear_combination e' * u1 - e * δ * u2
  have d0 : (e * δ : ℤ_[p]) ≠ 0 := fun o => by
    let i : Fin g ⊕ Fin g := .inl ⟨0, by have := t.1; omega⟩
    obtain ⟨u, k⟩ := l.sur (x i)
    obtain ⟨v, -, j⟩ := key ⟨M.i u, hW.ge u.2⟩ fun c j => by simpa using conj_orthogonal_marks hI cr (d := 1) (y := u) (by simpa using hW.ge u.2) j
    have := j _ (B.1 i).1
    rw [o, zero_mul, cj _ (B.1 i).1, k, show L i (x i) = 1 from ((B.1 i).2.2 i).trans (if_pos rfl), mul_one] at this
    exact e'.ne_zero this
  have an := (hJ ⊤ isOpen_univ).2.1
  refine fun i j => (pairing_zero_iff hI cr.1).2 ?_ i j
  · obtain ⟨v, v1, v2⟩ := key w k
    have ho := u_ho (U := ⊤) hJ isOpen_univ (y := l.q ⟨y, hW.le i⟩) trivial
    have := v2 _ ho
    rw [r2, show J ⊤ _ 1 = 0 by simpa using ho.2.2 1 trivial 1 trivial, mul_zero] at this
    rw [(hI W cr.1).2.1, ← v1 ⟨y, hW.le i⟩, an, (mul_eq_zero.1 this.symm).resolve_left d0, neg_zero, neg_zero]
end ProPGrothendieck.SO.SurfaceGraphMultiplier
