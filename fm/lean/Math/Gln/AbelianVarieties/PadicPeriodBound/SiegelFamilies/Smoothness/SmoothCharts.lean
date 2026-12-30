import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.FromDerivations
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.GenericPoints
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.TorsionFree
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.LogarithmicHessian
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.CoordinateDependence

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
namespace E
variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)} {O : Set ℂ} {Z : Lin n g} {c : Fin g → ℕ}
  {n' : ℕ} {r : Fin n' → Fin n} {A : Subring (Tot Φ S → ℂ)} {X : Dat A n' g Φ.ι}

theorem analyticOnNhd_of_regular (h : Φ.Fam l) {f} (hf : f ∈ Φ.Reg) : AnalyticOnNhd ℂ f Φ.T := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact h.an.1
    · exact fun τ t => (K.analyticOnNhd_mvPolynomial_aeval h.chart.1 _ τ t).inv (h.dom.2.2 τ t)
    · exact fun τ t => analyticAt_pi_iff.1 (h.chart.1 τ t) i
  | algebraMap r => exact analyticOnNhd_const
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

def ChartFunctionSubring (h : Φ.Fam l) (S : Set (Fin n → ℂ)) (i : Φ.ι) : Subring (Tot Φ S → ℂ) where
  carrier := {f | ∃ (e : ℕ) (G : Q.DerivationAmbientSpace n g → ℂ), (∀ w : Q.DerivationAmbientSpace n g, w.1 ∈ Φ.T → AnalyticAt ℂ G w) ∧ ∀ w, f w * Φ.Ψ i w.1.2 w.1.1 0 ^ e = G w.1}
  mul_mem' := fun ⟨e, G, a, b⟩ ⟨e', G', a', b'⟩ => ⟨e + e', G * G', fun w t => (a w t).mul (a' w t), fun w => by
    simp only [Pi.mul_apply, ← b, ← b']; ring⟩
  one_mem' := ⟨0, fun _ => 1, fun _ _ => analyticAt_const, by simp⟩
  add_mem' := fun ⟨e, G, a, b⟩ ⟨e', G', a', b'⟩ => ⟨e + e', _, fun w t => ((a w t).mul ((Q.analyticAt_psi_at_origin h t i).pow e')).add ((a' w t).mul ((Q.analyticAt_psi_at_origin h t i).pow e)),
    fun w => by simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← b, ← b']; ring⟩
  zero_mem' := ⟨0, fun _ => 0, fun _ _ => analyticAt_const, by simp⟩
  neg_mem' := fun ⟨e, G, a, b⟩ => ⟨e, -G, fun w t => (a w t).neg, fun w => by simp only [Pi.neg_apply, ← b]; ring⟩

theorem chartRing_le_comap_subtype (h : Φ.Fam l) (m : Model Φ S O r A X) (i) : X.B {i} ≤ (ChartFunctionSubring h S i).comap A.subtype := by
  refine (m.gen.1 _).1.trans_le (Subring.closure_le.2 ?_)
  rintro y (hy | ⟨_, rfl, j, rfl⟩)
  · refine (Subring.closure_le (t := ChartFunctionSubring h S i)).2 ?_ ((P.mem_L m).1 hy)
    rintro _ (⟨c, -, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact ⟨0, fun _ => c, fun _ _ => analyticAt_const, by simp⟩
    · exact ⟨0, fun w => f w.1, fun w t => Q.an1 (analyticOnNhd_of_regular h hf _ t), by simp⟩
  · exact ⟨1, _, fun w t => Q.analyticAt_psi_at_origin h t j, fun w => by
      rw [pow_one]; exact (congrArg (· * _) ((m.val w).1 _ j)).trans (div_mul_cancel₀ _ (w.2.2 _))⟩

def ParameterSetCondition (g : ℕ) (S : Set (Fin n → ℂ)) : Prop := ∀ (T : Type) [Countable T] (f : T → Q.DerivationAmbientSpace n g → ℂ), (∀ t (w : Q.DerivationAmbientSpace n g), w.1 ∈ S → AnalyticAt ℂ (f t) w) →
  (∀ t, ∃ w : Q.DerivationAmbientSpace n g, w.1 ∈ S ∧ f t w ≠ 0) → ∃ w : Q.DerivationAmbientSpace n g, w.1 ∈ S ∧ ∀ t, f t w ≠ 0

theorem base_condition_of_family (h : Φ.Fam l) : ParameterSetCondition g Φ.T := fun T _ f a b =>
  (baire (h.dom.1.prod isOpen_univ) (h.dom.2.1.2.prod isPreconnected_univ) (h.dom.2.1.1.prod Set.univ_nonempty) f (fun t w e => a t w e.1)
    fun t => (b t).imp fun _ e => ⟨⟨e.1, trivial⟩, e.2⟩).imp fun _ e => ⟨e.1.1, e.2⟩

theorem single_point_lemma (z : Fin n → ℂ) : ParameterSetCondition g {z} := fun T _ f a b => by
  obtain ⟨x, -, hx⟩ := baire isOpen_univ isPreconnected_univ Set.univ_nonempty (fun t x => f t (z, x))
    (fun t x _ => AnalyticAt.comp (f := fun x => (z, x)) (a t (z, x) rfl) (analyticAt_const.prod analyticAt_id)) fun t => by
      obtain ⟨⟨_, x⟩, rfl, e⟩ := b t
      exact ⟨x, trivial, e⟩
  exact ⟨(z, x), rfl, hx⟩

theorem gen_pt (hK : Stk) (hS : Std Φ Z c) (h : Φ.Fam l) (hT : S ⊆ Φ.T) (hn : S.Nonempty) (hC : ParameterSetCondition g S) (m : Model Φ S O r A X) (i) [Countable (X.B {i})] :
    ∃ w : Tot Φ S, ∀ f : X.B {i}, f.1.1 w = 0 → f = 0 := by
  choose e G a b using fun f : X.B {i} => chartRing_le_comap_subtype h m i f.2
  obtain ⟨w, hw, k⟩ := hC ({f : X.B {i} // f ≠ 0} ⊕ Φ.ι) (Sum.elim (fun f => G f) fun j w => Φ.Ψ j w.2 w.1 0)
    (Sum.rec (fun f w t => a f w (hT t)) fun j w t => Q.analyticAt_psi_at_origin h (hT t) j) (Sum.rec (fun f => by
      obtain ⟨w, hw⟩ := Function.ne_iff.1 fun e : f.1.1.1 = 0 => f.2 (Subtype.ext (Subtype.ext e))
      exact ⟨w.1, w.2.1, (b f w).symm.trans_ne (mul_ne_zero hw (pow_ne_zero _ (w.2.2 i)))⟩) fun j => by
      obtain ⟨τ, t⟩ := hn
      obtain ⟨v, hv⟩ := P.th_ne hK hS (hT t) j
      obtain ⟨x, rfl⟩ := Q.onto h (hT t) v
      exact ⟨(τ, rc x), t, mul_ne_zero (exp_ne_zero _) (by rw [add_zero]; exact hv)⟩)
  refine ⟨⟨w, hw, fun j => k (.inr j)⟩, fun f z => by_contra fun f0 => k (.inl ⟨f, f0⟩) ?_⟩
  exact (b f ⟨w, hw, fun j => k (.inr j)⟩).symm.trans (mul_eq_zero_of_left z _)

theorem dep_th (hK : Stk) (hS : Std Φ Z c) (h : Φ.Fam l) {z} (hz : z ∈ Φ.T) (t : Fin (g + 2) → Φ.ι) :
    ∃ (Q : MP (Fin (g + 2)) ℂ) (e : ℕ), Q ≠ 0 ∧ (MvPolynomial.rename t Q).IsHomogeneous e ∧ ∀ v, frm Φ z (MvPolynomial.rename t Q) v = 0 := by
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, h0, hν⟩ := hβ z hz
  obtain ⟨Q, q0, ⟨e, he⟩, q1⟩ := H.dep_one (hK.facts g) (hS.sieg z hz).1 (β ∘ t)
  rw [← MvPolynomial.rename_rename, MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff β.injective] at he
  refine ⟨Q, e, q0, he, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := LevelRing.Q.onto h hz v
  refine (P.ev_psi he _ _).1 ?_
  rw [show (fun i => Φ.Ψ i (rc x) z 0) = ν • (Xv (Z z) x ∘ β) from funext fun i => hν i x, hom_smul he, ← MvPolynomial.eval_rename,
    MvPolynomial.rename_rename, q1, mul_zero]

theorem inc {F : Type} [CommRing F] {A A' : Subring F} {T : Subring A} {T' : Subring A'} (h : T.map A.subtype ≤ T'.map A'.subtype) :
    ∃ ρ : T →+* T', ∀ x, (ρ x).1.1 = x.1.1 := by
  let e := T'.equivMapOfInjective A'.subtype A'.subtype_injective
  refine ⟨e.symm.toRingHom.comp ((Subring.inclusion h).comp (T.equivMapOfInjective A.subtype A.subtype_injective).toRingHom), fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

theorem spread {O₀ : Set ℂ} {A₀ : Subring (Tot Φ S → ℂ)} {X₀ : Dat A₀ n' g Φ.ι} (m₀ : Model Φ S O₀ r A₀ X₀) (R₀ : X₀.Rules) [IsNoetherianRing X₀.L]
    (m : Model Φ S O r A X) (R : X.Rules) (h1 : O₀ ⊆ O) (h2 : P.LL Φ S O ≤ P.subringLocalizationNat (P.LL Φ S O₀) (P.invertibleNaturals (P.LL Φ S O)))
    (h3 : ∀ i, ∃ k : ℤ, k.natAbs ∈ P.invertibleNaturals (P.LL Φ S O) ∧ SS m₀.gen.1 R₀ i k) : X.Smo := by
  obtain ⟨ρ, hρ⟩ := inc (T := X₀.L) (T' := X.L) (by rw [m.L_eq, m₀.L_eq]; exact P.baseRing_mono h1)
  have un : ∀ k ∈ P.invertibleNaturals (P.LL Φ S O), IsUnit (k : X.L) := fun k ⟨_, u, a, b⟩ => by
    obtain ⟨y, hy, rfl⟩ := m.L_eq.ge a
    exact IsUnit.of_mul_eq_one_right ⟨y, hy⟩ (Subtype.ext (Subtype.ext b))
  have lc : ∀ x : X.L, ∃ e y, IsUnit (ρ e) ∧ ρ e * x = ρ y := fun x => by
    obtain ⟨k, a, b⟩ := P.mem_subringLocalizationNat.1 (h2 ((P.mem_L m).1 x.2))
    obtain ⟨y, hy, e⟩ := m₀.L_eq.ge b
    exact ⟨k, ⟨y, hy⟩, (map_natCast ρ k).symm ▸ un k a, by rw [map_natCast]; exact Subtype.ext (Subtype.ext (e.symm.trans (hρ ⟨y, hy⟩).symm))⟩
  haveI := tr_noeth ρ lc
  refine smooth_of_charts₂ m.gen.1 R fun i => ?_
  obtain ⟨π, hπ⟩ := inc (T := X₀.B {i}) (T' := X.B {i}) (by
    rw [congrFun (P.B_eq m) _, congrFun (P.B_eq m₀) _]; exact P.chB_mono (P.baseRing_mono h1) _ le_rfl)
  obtain ⟨k, a, b⟩ := h3 i
  letI := al m.gen.1 i
  letI := al m₀.gen.1 i
  have eu : ∀ j, (X₀.u i j).1 = (X.u i j).1 := fun j => funext fun w => ((m₀.val w).1 i j).trans ((m.val w).1 i j).symm
  have ep : ∀ j k, (X₀.ph j k).1 = (X.ph j k).1 := fun j k => funext fun w => ((m₀.val w).2.1 j k).trans ((m.val w).2.1 j k).symm
  unfold SS
  rw [Int.cast_one, Int.cast_one]
  refine transfer ρ lc π (fun x y e => Subtype.ext (Subtype.ext ((hπ x).symm.trans (e ▸ hπ y)))) (fun x => Subtype.ext (Subtype.ext ((hπ _).trans (hρ x).symm)))
    (fun j => Subtype.ext (Subtype.ext ((hπ _).trans (eu j)))) (chartMap_surjective _ i) (fun k j => Subtype.ext (Subtype.ext ((hπ _).trans ?_))) ?_ b.1 b.2.1 b.2.2
  · change (X₀.d (zi k) (X₀.u i j)).1 = (X.d (zi k) (X.u i j)).1
    rw [(R.du i j k).2.1, (R₀.du i j k).2.1]
    change (X₀.u i j).1 * ((X₀.ph j k).1 - (X₀.ph i k).1) = _
    rw [eu, ep, ep]
    rfl
  · have := un _ a
    rcases Int.natAbs_eq k with e | e <;> rw [e]
    · rwa [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast]; exact this.neg

end E
end MumfordTateTateForms.LG.LevelRing
