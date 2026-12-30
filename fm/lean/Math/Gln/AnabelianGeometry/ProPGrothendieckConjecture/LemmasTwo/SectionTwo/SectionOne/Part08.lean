import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Function AbsoluteGrothendieck
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.NodalFibres AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] {k n : ℕ} {x : Fin n → Q} (G : CuspidalGraphOfGroups Q k n)
omit [Fact p.Prime] [TopologicalSpace Q] [Pf Q] in
theorem c1_sum : ∑ v, G.nv v = 2 * k + n := by
  have h := Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
  simpa [Fintype.card_sigma, mul_comm] using h
omit [Fact p.Prime] in
theorem c1_le (st : G.Str p x) (ct : G.Cnt 1) : G.r + 1 ≤ n := by
  have h : ∑ _v : Fin (G.r + 1), 3 ≤ ∑ v, (2 * G.gv v + G.nv v) := Finset.sum_le_sum fun v _ => (st.1 v).2.1.2.1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, c1_sum] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have : (∑ v, G.gv v) + k = 1 + G.r := ct
  omega
variable {G}
theorem c1_one (gd : G.Good p x 1) (n1 : n = 1) (k0 : k ≠ 0) : (∀ v w : Fin (G.r + 1), v = w) ∧ k = 1 ∧ ∀ v, G.gv v = 0 ∧ G.nv v = 3 := by
  have l := c1_le G gd.1 gd.2.2.2.1
  have ct : (∑ v, G.gv v) + k = 1 + G.r := gd.2.2.2.1
  have s := c1_sum G
  refine ⟨fun v w => Fin.ext (by omega), by omega, fun v => ?_⟩
  have a := Finset.single_le_sum (f := G.gv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have b := Finset.single_le_sum (f := G.nv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have c := (gd.1.1 v).2.1.2.1
  omega
theorem c1_two (gd : G.Good p x 1) (n2 : n = 2) (k0 : k ≠ 0) (hz : ¬ ∀ v, G.gv v = 0) : ∃ e s v v', v ≠ v' ∧ (∀ w, w = v ∨ w = v') ∧ (∀ e', e' = e) ∧ G.vx (.inl (e, s)) = v ∧ G.vx (.inl (e, !s)) = v' ∧
    (∀ i, G.vx (.inr i) = v') ∧ G.gv v = 1 ∧ G.nv v = 1 ∧ G.gv v' = 0 ∧ G.nv v' = 3 := by
  classical
  obtain ⟨v, hv⟩ := not_forall.1 hz
  have l := c1_le G gd.1 gd.2.2.2.1
  have ct : (∑ v, G.gv v) + k = 1 + G.r := gd.2.2.2.1
  have s := c1_sum G
  have a := Finset.single_le_sum (f := G.gv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have r1 : G.r = 1 := by omega
  obtain ⟨v', ne, uq⟩ := (Nat.card_eq_two_iff' v).1 (by rw [Nat.card_eq_fintype_card, Fintype.card_fin, r1])
  have al : ∀ w, w = v ∨ w = v' := fun w => or_iff_not_imp_left.2 (uq w)
  have hu : (Finset.univ : Finset (Fin (G.r + 1))) = {v, v'} := by ext w; simpa using al w
  rw [hu, Finset.sum_pair ne.symm] at ct s
  have c := (gd.1.1 v).2.1.2.1
  have c' := (gd.1.1 v').2.1.2.1
  have nv1 : G.nv v = 1 := by omega
  obtain ⟨⟨⟨e, b⟩, hb⟩⟩ := Fintype.card_pos_iff.1 (halfEdgeDegree_pos_of_connected G gd.2.2.1 (by omega) v)
  have uf : ∀ f, G.vx f = v → f = .inl (e, b) := fun f hf => congrArg Subtype.val
    ((Fintype.card_le_one_iff.1 (by rw [← Fintype.card_congr (G.ev v), Fintype.card_fin, nv1])) ⟨f, hf⟩ ⟨_, hb⟩)
  refine ⟨e, b, v, v', ne.symm, al, fun e' => Fin.ext (by have := e'.2; have := e.2; omega), hb, (al _).resolve_left fun o => ?_, fun i => (al _).resolve_left fun o => ?_, by omega, nv1, by omega, by omega⟩
  · have := uf _ o
    simp at this
  · cases uf _ o
theorem c1_lo (S : CuspidalExtension.ProPSurfaceGroup p 1 1 Q) (G : CuspidalGraphOfGroups Q k 1) (gd : G.Good p (fun i => S.c i (ofAdd 1)) 1) {e : Fin k} {s : Bool} {v : Fin (G.r + 1)} [Pf (G.D v)] (al : ∀ w, w = v) (e1 : ∀ e', e' = e)
    {u : Fin (G.r + 1) → ℤ_[p]ˣ} (T : CuspidalExtension.ProPSurfaceGroup p 0 3 (G.D v)) (ε : Fin 3 ≃ {b // G.vx b = v}) (h0 : (ε 0).1 = .inl (e, s)) (h1 : (ε 1).1 = .inl (e, !s)) (h2 : (ε 2).1 = .inr 0)
    (hT : ∀ j, ∃ d ∈ G.D v, MarkedGraphOfGroups.IsPadicPower₄ p (G.y (ε j).1) (u v) (d⁻¹ * (T.c j (ofAdd 1)).1 * d)) :
    ∃ a : Q, AbsoluteGenusZero.IsFreeProPOn p ⊤ ![a, (T.c 1 (ofAdd 1)).1] ∧ (T.c 0 (ofAdd 1)).1 = a * (T.c 1 (ofAdd 1)).1⁻¹ * a⁻¹ ∧ ∀ y, y ∈ ⋃₀ CuspGroups₄ S ↔ ∃ t, IsConj (T.c 2 t).1 y := by
  obtain ⟨t₀, ht⟩ : ∃ t₀, t₀ = if s then (G.t e)⁻¹ else G.t e := ⟨_, rfl⟩
  obtain ⟨d₀, m₀, p0⟩ := hT 0
  obtain ⟨d₁, m₁, p1⟩ := hT 1
  rw [h0] at p0
  rw [h1] at p1
  have pc : ∀ j t, MarkedGraphOfGroups.IsPadicPower₄ p (T.c j (ofAdd 1)).1 t (T.c j (ofAdd t)).1 := fun j t => ⟨(G.D v).subtype.comp (T.c j).toMonoidHom, continuous_subtype_val.comp (T.c j).continuous, rfl, rfl⟩
  have cj : ∀ d x : Q, d * (d⁻¹ * x * d) * d⁻¹ = x := fun d x => by group
  have q : (t₀ * G.y (.inl (e, s)) * t₀⁻¹)⁻¹ = G.y (.inl (e, !s)) := by
    have := eq_inv_of_mul_eq_one_right (gd.1.2.1 e)
    cases s
    · exact ht ▸ this.symm
    · rw [ht, this]; simp [mul_assoc]
  have r := MarkedGraphOfGroups.padicPower_unique p1 (q ▸ MarkedGraphOfGroups.padicPower_inv_inv (MarkedGraphOfGroups.padicPower_conj t₀ p0))
  have c1 : (T.c 1 (ofAdd 1)).1 = d₁ * (t₀ * (d₀⁻¹ * (T.c 0 (ofAdd 1)).1 * d₀) * t₀⁻¹)⁻¹ * d₁⁻¹ := by rw [← r]; group
  have c0 : (T.c 0 (ofAdd 1)).1 = d₀ * t₀⁻¹ * d₁⁻¹ * (T.c 1 (ofAdd 1)).1⁻¹ * (d₀ * t₀⁻¹ * d₁⁻¹)⁻¹ := by rw [c1]; group
  obtain ⟨g', key⟩ : ∃ g, ∀ t, (T.c 2 (ofAdd t)).1 = g * S.c 0 (ofAdd (u v * t)) * g⁻¹ := by
    obtain ⟨d, -, a⟩ := hT 2
    obtain ⟨c, hc⟩ := isConj_iff.1 (gd.2.2.2.2.2.2 0).symm
    replace a := MarkedGraphOfGroups.padicPower_conj d a
    rw [cj, h2, ← hc, show ∀ x : Q, d * (c * x * c⁻¹) * d⁻¹ = d * c * x * (d * c)⁻¹ from fun x => by group] at a
    exact ⟨d * c, fun t => MarkedGraphOfGroups.padicPower_unique (MarkedGraphOfGroups.padicPower_trans a (pc 2 t)) (MarkedGraphOfGroups.padicPower_conj _ ⟨(S.c 0).toMonoidHom, (S.c 0).continuous, rfl, rfl⟩)⟩
  refine ⟨_, AbsoluteGenusZero.freeBasisChange_holds p Q _ _ ⊤ _ _ (isFreeProPOn_top_of_isFreeProPOn (CurveTowers.A.P.isFreeProPOn_of_surfaceGroup_with_cusp (N := 0) S (Fintype.equivOfCardEq (by simp)))) le_rfl (fun _ => trivial) fun t l h => ?_, c0, fun y => ⟨?_, ?_⟩⟩
  · let τ := t.comp Subgroup.topEquiv.symm.toMonoidHom
    have lτ : IsLocallyConstant τ := l.comp_continuous (continuous_id.subtype_mk _)
    have c : IsClosed (τ.ker : Set Q) := lτ.isClosed_fiber 1
    have a : d₀ * t₀⁻¹ * d₁⁻¹ ∈ τ.ker := h 0 _ rfl
    have x1 : (T.c 1 (ofAdd 1)).1 ∈ τ.ker := h 1 _ rfl
    have x0 : (T.c 0 (ofAdd 1)).1 ∈ τ.ker := c0 ▸ mul_mem (mul_mem a (inv_mem x1)) (inv_mem a)
    have x2 : (T.c 2 (ofAdd 1)).1 ∈ τ.ker := by
      have : T.c 0 (ofAdd 1) * (T.c 1 (ofAdd 1) * T.c 2 (ofAdd 1)) = 1 := by simpa [CuspidalExtension.rel, List.ofFn_succ] using T.one
      exact (mul_mem_cancel_left x1).1 ((mul_mem_cancel_left x0).1 ((congrArg (fun z : G.D v => τ z.1) this).trans τ.map_one))
    have dv : ∀ d ∈ G.D v, d ∈ τ.ker := fun d m =>
      mem_closed_subgroup_of_generators_mem₅ T (τ.ker.comap (G.D v).subtype) (c.preimage continuous_subtype_val) (·.elim0) (·.elim0) (fun i => by fin_cases i; exacts [x0, x1, x2]) ⟨d, m⟩
    have t1 : t₀ ∈ τ.ker := inv_mem_iff.1 ((mul_mem_cancel_left (dv _ m₀)).1 ((mul_mem_cancel_right (inv_mem (dv _ m₁))).1 a))
    have te : τ (G.t e) = 1 := by
      cases s
      · exact (show t₀ = G.t e from ht) ▸ t1
      · exact inv_mem_iff.1 ((show t₀ = (G.t e)⁻¹ from ht) ▸ t1 : (G.t e)⁻¹ ∈ τ.ker)
    ext y
    have := gd.2.2.1 (fun _ f => (τ f).toAdd) (fun _ => lτ.comp fun z => z.toAdd) (fun x f d m => by rw [map_mul, show τ d = 1 from dv d (al x ▸ m), mul_one])
      (fun e' f => by rw [e1 e', map_mul, te, mul_one]) v v y 1
    rw [map_one] at this
    exact this
  · rintro ⟨_, rfl | ⟨i, g, rfl⟩, m⟩
    · exact ⟨1, by rw [map_one, m]; exact .refl _⟩
    obtain ⟨t, rfl⟩ := m
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨ofAdd ((u v)⁻¹.1 * t.toAdd), isConj_iff.2 ⟨g * g'⁻¹, ?_⟩⟩
    rw [key, Units.mul_inv_cancel_left, ofAdd_toAdd]
    group
  · rintro ⟨t, c⟩
    obtain ⟨g, rfl⟩ := isConj_iff.1 c
    exact ⟨_, .inr ⟨0, g * g', rfl⟩, _, by rw [show T.c 2 t = T.c 2 (ofAdd t.toAdd) from rfl, key]; beta_reduce; rw [mul_inv_rev]; simp only [mul_assoc]; rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
