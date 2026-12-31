import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Composition
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isWeakBaseChange_refl (A : Isob k) : WBC le_rfl A A := .of_forall fun w => by
  have : fd (le_refl k) w = 1 := by
    have e := absNorm_eq_absNorm_placeUnder_pow (le_refl k) w
    rw [placeUnder_refl₃] at e
    exact (Nat.pow_right_injective e.2 (by simpa using e.1)).symm
  simp [placeUnder_refl₃, this]
theorem small_placeBelow_of_small (h : k ≤ k') {M} {w : Pl k'} : Small M w → Small M (und h w) := fun ⟨p, a, b, c⟩ =>
  ⟨p, a, b, (mem_below _ _ _).2 (by simpa using c)⟩
theorem mem_sup (I : In) {A : Isob k} {v a} (m : a ∈ isobaricSupport A v) : Cu a ∧ dm a ≤ rank A := by
  obtain ⟨π, m1, m2⟩ := Multiset.mem_bind.1 m
  have d := (I.glob k _ π.f v π.2).2.2.2.1
  have p : 0 < dm (localComponentClass π.f v) := d.symm ▸ π.2
  refine ⟨allCuspidal_support p a m2, le_trans ?_ (Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m1))⟩
  exact (Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m2)).trans ((rk_supp p).trans d).le
theorem loop (I : In) (bt : BaseChangeAlongTowers) (tm : Term) (kp : Keep) (dw : WildClassBreaks) (c₀ M N : ℕ)
    (wy : ∀ (k : Fld) [NumberField k] [IsCMField k], Base k → (∀ v : Pl k, Small M v → Split v) →
      ∀ (w : Pl k) (a : Cl (ptV k w)), Split w → Cu a → dm a ≤ c₀ → ∃ (Q : CF k) (Y : Isob k) (z : ℂ) (R : _), Q.rk = N ∧
      Q.f.Unitary ∧ Unit Y ∧ IsWeakTensorProduct₂ (dualI {Q}) {Q} Y ∧ supp (localComponentClass Q.f w) = tw (nu _ z) a ::ₘ R ∧ PS R) (m : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (R S : Finset (Pl k)) (X : Fld) (A : Isob k), Base k →
      (∀ v : Pl k, Small M v → Split v) → Unit A → rank A ≤ c₀ → (∀ v ∈ R, Split v) → Disjoint R S → CSt S →
      FiniteDimensional ℚ X → GalOver k X → (∀ v ∈ R, PS (isobaricSupport A v) ∨ mu (isobaricSupport A v) < m) → Up R S X A fun _ _ _ D => PS D := by
  induction m with
  | zero => exact fun k _ _ R S X A B _ u _ _ _ _ _ _ h => up_refl B.1 u (isWeakBaseChange_refl A) fun v m => (h v m).resolve_right (by simp)
  | succ m ih =>
  intro k _ _ R S X A B sm u rA sR d cS fX gX h
  have ex : ∀ v : Pl k, ∃ (a : Cl (ptV k v)) (D : Isob k), Unit D ∧ (v ∈ R → ¬ PS (isobaricSupport A v) → a ∈ isobaricSupport A v ∧ 1 < dm a ∧
      ∃ (Q : CF k) (Y : Isob k) (z : ℂ) (R : _), D = {Q} + Y ∧ Q.rk = N ∧ Q.f.Unitary ∧ Unit Y ∧ IsWeakTensorProduct₂ (dualI {Q}) {Q} Y ∧
        supp (localComponentClass Q.f v) = tw (nu _ z) a ::ₘ R ∧ PS R) := fun v => by
    by_cases p : v ∈ R ∧ ¬ PS (isobaricSupport A v)
    · obtain ⟨a, ma, da⟩ : ∃ a ∈ isobaricSupport A v, dm a ≠ 1 := by simpa [PS] using p.2
      have c := mem_sup I ma
      obtain ⟨Q, Y, z, R', q1, q2, q3, q4⟩ := wy k B sm v a (sR v p.1) c.1 (c.2.trans rA)
      exact ⟨a, {Q} + Y, (unit_one.2 q2).add q3, fun _ _ => ⟨ma, by have := c.1.pos; omega, Q, Y, z, R', rfl, q1, q2, q3, q4⟩⟩
    · exact ⟨ch 1, 0, by simp [Unit], fun a b => (p ⟨a, b⟩).elim⟩
  choose a D uD hD using ex
  have uP : Unit (A + ∑ v ∈ R, D v) := u.add fun π m => by
    obtain ⟨v, -, m⟩ := Multiset.mem_sum.1 m
    exact uD v π m
  obtain ⟨k', _, _, le, P', a1, a2, a3, a4, a5, a6, a7⟩ := tm k B.1 R S X _ uP sR d cS fX gX (max (N ^ 2) c₀)
  obtain ⟨A', l1, u', e'⟩ := exists_isWeakBaseChange_le I bt B.1 a2 (Multiset.le_add_right _ _) uP a5 a6
  have g := (towerF _ k k' a2).2.2.2
  refine up_trans I a2 fX gX a3 a4 e' (ih k' _ _ _ A' (g.2 B) (fun w s => split_of_split_placeBelow le w (sm _ (small_placeBelow_of_small le s))) u'
    ((((I.wops k k' le A A A' A').2 e').2.1).trans_le rA) (fun w m => split_of_split_placeBelow le w (sR _ (mem_placesOver_finset_iff.1 m)))
    (Finset.disjoint_left.2 fun w a b => Finset.disjoint_left.1 d (mem_placesOver_finset_iff.1 a) (mem_placesOver_finset_iff.1 b)) (conj_stable_placesOver cS)
    inferInstance (g.1 k' X le_rfl inferInstance fX gX a3).1 fun w mw => ?_)
  have mv := mem_placesOver_finset_iff.1 mw
  by_cases p : PS (isobaricSupport A (und le w))
  · exact .inl ((bt.2 k B.1 _ k' le A A' w a2 u u' e').2.1 p)
  obtain ⟨ma, da, Q, Y, z, R', eD, q1, q2, q3, q4, q5, q6⟩ := hD _ mv p
  have lt := (h _ mv).resolve_left p
  obtain ⟨qc, ns⟩ := a7 w mv
  refine .inr (lt_of_lt_of_le ?_ (Nat.lt_succ_iff.1 lt))
  by_cases co : (dm (a (und le w))).Coprime (Ideal.absNorm w.asIdeal)
  · refine (kp k B.1 _ k' le A A' w a2 u u' e' _ ma).resolve_right fun ⟨a', m', d'⟩ => ?_
    have c := mem_sup I ma
    obtain ⟨η, c1, c2, -, c3⟩ := I.tame _ a' (mem_sup I m').1 (d' ▸ da)
      (d' ▸ qc _ (by omega) ((c.2.trans rA).trans (le_max_right _ _)) co)
    rw [ns a' (Multiset.mem_of_le (isobaric_support_mono l1 w) m') η c1 c3, orderOf_one] at c2
    exact Nat.not_prime_one c2
  have lD : D (und le w) ≤ A + ∑ v ∈ R, D v :=
    (Finset.single_le_sum (f := D) (fun _ _ => zero_le) mv).trans (Multiset.le_add_left _ _)
  obtain ⟨Q', l2, uQ, eQ⟩ := exists_isWeakBaseChange_le I bt B.1 a2 ((eD ▸ Multiset.le_add_right {Q} Y : {Q} ≤ D _).trans lD) uP a5 a6
  obtain ⟨Y', l3, uY, eY⟩ := exists_isWeakBaseChange_le I bt B.1 a2 ((eD ▸ Multiset.le_add_left Y {Q} : Y ≤ D _).trans lD) uP a5 a6
  exact dw k B.1 _ k' le A A' w a2 u u' e' Q Y Q' Y' _ z R' q2 q3 q4 q5 q6 ma co uQ uY eQ eY
    (fun c x y => qc c x (y.trans (q1 ▸ le_max_left _ _))) (ns.mono (isobaric_support_mono l2 w)) (ns.mono (isobaric_support_mono l3 w))
theorem hilbertNinetyBaseFields_of_principalSeries (I : In) (bt : BaseChangeAlongTowers) (tm : Term) (kp : Keep) (dw : WildClassBreaks) (wy : WildClassAuxiliaryPair) (hp : HilbertNinetyPrincipalSeries) : HilbertNinetyBaseFields :=
  fun k _ _ B S A cS u sc => by
  obtain ⟨M, N, wy⟩ := wy (rank A)
  refine hp k B.1 S (small_fin k M).toFinset A cS u sc fun k₁ _ _ h A₁ R₁ S₁ X₁ t _ sp u₁ e sR d c fX gX =>
    loop I bt tm kp dw _ M N wy (R₁.sup (fun v => mu (isobaricSupport A₁ v)) + 1) k₁ R₁ S₁ X₁ A₁ ((towerF _ k k₁ t).2.2.2.2 B)
      (fun v s => sp v (by simpa using small_placeBelow_of_small h s)) u₁ ((I.wops k k₁ h A A A₁ A₁).2 e).2.1.le (fun v m => (sR v m).1) d c fX gX
      fun v m => .inr (Nat.lt_succ_of_le (Finset.le_sup (f := fun v => mu (isobaricSupport A₁ v)) m))
end AutomorphicTensorProduct
