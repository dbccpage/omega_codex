import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime] {g n k : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E]
  {X : CuspidalExtension.Mx (cy p K Ω) g n P E} {ι : Ω →+* PadicAlgCl p}
def vertexTripod (G : CuspidalGraphOfGroups P k n) (rg : G.Rig) (v) (hP : Pf (G.D v)) (T : CuspidalExtension.ProPSurfaceGroup p 0 3 (G.D v)) (lc : IsLocalCurveAction X ι (CuspGroups₄ T) Subtype.val) : LocalTripod X ι :=
  { D := G.D v, d1 := inferInstance, d2 := inferInstance, d3 := hP, T := T, i := ⟨(G.D v).subtype, continuous_subtype_val⟩, inj := Subtype.val_injective, lc := lc
    nm := fun q h => ⟨⟨q, inv_mem_iff.1 (rg.1 v v q⁻¹ fun d hd => by
      obtain ⟨d', e⟩ := h ⟨d, hd⟩
      rw [inv_inv]
      exact e ▸ d'.2).2⟩, rfl⟩ }
omit [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] in
theorem mem_procyclic_closure_conj_padicLine_iff (x : Multiplicative ℤ_[p] →ₜ* P) (q y : P) : y ∈ Cyc (q * x (ofAdd 1) * q⁻¹) ↔ ∃ t, q * x t * q⁻¹ = y := by
  have c : Continuous fun t => q * x t * q⁻¹ := by fun_prop
  refine ⟨fun o => Subgroup.topologicalClosure_minimal _ (t := ((MulAut.conj q).toMonoidHom.comp x.toMonoidHom).range) (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range c).isClosed o, ?_⟩
  rintro ⟨t, rfl⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => q * x (ofAdd t) * q⁻¹ ∈ Cyc (q * x (ofAdd 1) * q⁻¹)) t.toAdd ((Subgroup.isClosed_topologicalClosure _).preimage c) fun n => subset_closure ⟨n, ?_⟩
  simp only [zpow_natCast, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
omit [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] in
theorem exists_maxCyc_root (S : CuspidalExtension.ProPSurfaceGroup p g n P) (l : 2 < 2 * g + n) {y : P} (o : y ≠ 1) : ∃ z, MaxCyc z ∧ y ∈ Cyc z ∧ ∀ (c : MulAut P) q, c y ∈ Cyc (q * y * q⁻¹) → c z ∈ Cyc (q * z * q⁻¹) := by
  obtain ⟨x, x1, x2, x3⟩ := finiteOrderExponent_CZ_holds p g n P S y l o
  have m : ∀ a, a ∈ Cyc (x (ofAdd 1)) ↔ Commute a y := fun a => by simpa [x2, eq_comm] using mem_procyclic_closure_conj_padicLine_iff x 1 a
  have cm : ∀ a : P, ∀ b ∈ Cyc a, Commute a b := fun a b o => Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.topologicalClosure_minimal _ (t := Subgroup.centralizer {a})
    (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)) (Set.isClosed_centralizer _) o) |>.symm
  refine ⟨x (ofAdd 1), ⟨fun e => one_ne_zero (α := ℤ_[p]) (x1 (e.trans (map_one x).symm)), fun a h => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ((m a).2 (cm a y (h ((m y).2 rfl))))) (Subgroup.isClosed_topologicalClosure _)⟩,
    (m y).2 rfl, fun c q h => ?_⟩
  obtain ⟨s, e⟩ := (x2 (q⁻¹ * c y * q)).1 (by simpa [mul_assoc] using ((cm _ _ h).symm.conj q⁻¹))
  obtain ⟨t, f⟩ := x3 (q⁻¹ * c (x (ofAdd 1)) * q) s s (by rintro rfl; exact o (by simpa [mul_assoc, inv_mul_eq_one] using e)) (by
    rw [← e, mul_inv_eq_iff_eq_mul]; simpa [mul_assoc] using ((((x2 _).2 ⟨ofAdd 1, rfl⟩).map c).conj q⁻¹).eq)
  exact (mem_procyclic_closure_conj_padicLine_iff x q _).2 ⟨t, by rw [← f]; simp [mul_assoc]⟩
variable {κ₀ : E →* MulAut P} (hκ : ∀ e q, X.j (κ₀ e q) = e * X.j q * e⁻¹)
include hκ
omit [Pf P] in
theorem normalizes_of_mem_iff_action_mem {e : E} {B : Set P} (h : ∀ x, x ∈ B ↔ κ₀ e x ∈ B) : ActionSetCondition X e B := fun x y c => by
  obtain rfl : y = κ₀ e x := X.inj (c.trans (hκ e x).symm)
  exact h x
theorem c1_hull (l : 2 < 2 * g + n) {z : P} (hz : z ∉ ⋃₀ CuspGroups₄ X.S) (ke : ClassPreservedAt X ι z) : ∃ w, MaxCyc w ∧ w ∉ CuspedSurfaceGroupWeights.Cusp (fun i => X.S.c i (ofAdd 1)) ∧ ClassPreservedAt X ι w := by
  have z1 : z ≠ 1 := fun o => hz ⟨{1}, Set.mem_insert _ _, o⟩
  obtain ⟨w, m, zw, h⟩ := exists_maxCyc_root X.S l z1
  refine ⟨w, m, fun ⟨c, t, o⟩ => hz ⟨_, .inr ⟨c, t, rfl⟩, ?_⟩, ?_⟩
  · rw [range_conj_eq_cyc_conj]
    exact cyc_le_cyc_of_mem₄ o zw
  · filter_upwards [ke] with z' a b
    obtain ⟨q, hq⟩ := a b
    rw [← hκ] at hq ⊢
    exact ⟨q, (Subgroup.mem_map_iff_mem X.inj).2 (h _ q ((Subgroup.mem_map_iff_mem X.inj).1 hq))⟩
omit hκ
theorem c1_holds : C1 := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 _ g1 ι z wi hz ke
  subst g1
  obtain ⟨κ₀, hκ, kc, mk⟩ := c0_act X
  obtain ⟨A, k, G, cl, sb, ev, op, jA, mp, gd, rg, nat, ed, kE, lc⟩ := c1_gr X p2 (by omega) hκ kc mk ι wi
  obtain ⟨w, m, c, kw⟩ := c1_hull hκ (by omega) hz ke
  obtain ⟨e₀, -⟩ := (ed w m c).1 kw
  have k0 : k ≠ 0 := fun o => (e₀.cast o).elim0
  have pf : ∀ v, Pf (G.D v) := fun v => by
    have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (gd.1.1 v).1.isCompact
    exact {}
  have pro : ProP p P := fun U o _ => X.S.pro ⟨U, o⟩
  obtain ⟨u, hu⟩ := gd.2.2.2.2.2.1
  refine ⟨fun n1 => ?_, fun n2 => ?_⟩
  · obtain rfl : n = 0 := by omega
    obtain ⟨sv, k1, gn⟩ := c1_one gd rfl k0
    obtain ⟨v, hv⟩ : ∃ v, G.vx (.inr 0) = v := ⟨_, rfl⟩
    have := pf v
    obtain ⟨T, ε, e2, ik, hT⟩ := exists_tripod_marking_with_flag G gd.1 pro hu v (gn v).1 (gn v).2 ⟨.inr 0, hv⟩ 2
    have e1 : ∀ e', e' = e₀ := fun e' => Fin.ext (by have := e'.2; have := e₀.2; omega)
    have nl : ∀ j, j ≠ 2 → ∃ b, (ε j).1 = .inl (e₀, b) := fun j hj => by
      rcases a : (ε j).1 with ⟨e', b⟩ | i
      · exact ⟨b, by rw [e1 e']⟩
      · exact (hj (ε.injective (Subtype.ext (a.trans (by rw [e2, Subsingleton.elim (α := Fin 1) i 0]))))).elim
    obtain ⟨b0, h0⟩ := nl 0 (by decide)
    obtain ⟨b1, h1⟩ := nl 1 (by decide)
    have nb : b1 ≠ b0 := fun o => absurd (ε.injective (Subtype.ext (h1.trans (o ▸ h0.symm)))) (by decide)
    rw [Bool.eq_not.2 nb] at h1
    obtain ⟨a, fe, r, cu⟩ := c1_lo X.S G gd (fun w => sv w v) e1 T ε h0 h1 (congrArg Subtype.val e2) hT
    exact ⟨vertexTripod G rg v (pf v) T (ik ▸ lc v), a, fe, r, cu⟩
  · obtain rfl : n = 1 := by omega
    by_cases hg : ∀ v, G.gv v = 0
    · obtain ⟨e, t, lt, te, tc⟩ := c0_cyc G X.S gd hg
      exact .inl ⟨G.c e, kE e, t, lt, te, tc⟩
    obtain ⟨e, s, v, v', ne, al, e1, hv, hv', lg, g1, n1, g0, n3⟩ := c1_two gd rfl k0 hg
    have := pf v'
    obtain ⟨T, ε, e0, ik, hT⟩ := exists_tripod_marking_with_flag G gd.1 pro hu v' g0 n3 ⟨_, hv'⟩ 0
    obtain ⟨t₀, ht⟩ : ∃ t₀, t₀ = if s then (G.t e)⁻¹ else G.t e := ⟨_, rfl⟩
    obtain ⟨a, b, w', d₀, m₀, fe, r, cu, cb⟩ := exists_tripod_marking_closure_pair_eq_vertex X.S G gd ne al e1 hv hv' lg g1 n1 ht hu T ε e0 hT
    refine .inr ⟨vertexTripod G rg v' (pf v') T (ik ▸ lc v'), a, b, w', fe, r, cu, ?_⟩
    rw [cb]
    filter_upwards [op.mem_nhds ⟨1, one_mem A, rfl⟩] with σ hσ
    obtain ⟨z', hz', rfl⟩ := hσ
    obtain ⟨u', I, na⟩ := nat z' hz'
    obtain ⟨q, q1, q2⟩ := c1_nz G gd.1 gd.2.1 rg ne al e1 hv hv' lg (by omega) (κ₀ z'.1) (kc _) u' I na (fun i => by
      obtain ⟨t, w, a, b⟩ := mp ⟨z', hz'⟩ i
      exact ⟨t, (congrArg Cyc b).trans (MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (MarkedGraphOfGroups.padicPower_conj t a))⟩) ht
    have ka : ∀ x, κ₀ (X.j d₀ * X.j q * z'.1 * (X.j d₀)⁻¹) x = d₀ * (q * κ₀ z'.1 (d₀⁻¹ * x * d₀) * q⁻¹) * d₀⁻¹ := fun x => by
      rw [map_mul, map_mul, map_mul, map_inv, kappa_j_eq_conj₂ hκ, kappa_j_eq_conj₂ hκ]
      simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_inv_apply]
    have dm : ∀ x, x ∈ G.D v' ↔ d₀ * x * d₀⁻¹ ∈ G.D v' := fun x => ⟨fun h => mul_mem (mul_mem m₀ h) (inv_mem m₀), fun h => by
      have := mul_mem (mul_mem (inv_mem m₀) h) m₀
      rwa [show d₀⁻¹ * (d₀ * x * d₀⁻¹) * d₀ = x by group] at this⟩
    have rv : ∀ y, y ∈ Set.range (Subtype.val : G.D v' → P) ↔ y ∈ G.D v' := fun y => ⟨by rintro ⟨d, rfl⟩; exact d.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
    refine ⟨X.j d₀ * X.j q * z'.1 * (X.j d₀)⁻¹, ?_, normalizes_of_mem_iff_action_mem hκ fun x => ?_, normalizes_of_mem_iff_action_mem hκ fun x => ?_⟩
    · have := sb (A.mul_mem (A.mul_mem (A.mul_mem (jA d₀) (jA q)) hz') (A.inv_mem (jA d₀)))
      rwa [show (X.j d₀, (1 : padicAbsGaloisGroup p)) * (X.j q, 1) * z' * (X.j d₀, 1)⁻¹ = (X.j d₀ * X.j q * z'.1 * (X.j d₀)⁻¹, z'.2) from Prod.ext rfl (by simp)] at this
    · rw [ka]
      refine (rv x).trans (Iff.trans ?_ (rv _).symm)
      rw [← dm, ← q1, dm (d₀⁻¹ * x * d₀), show d₀ * (d₀⁻¹ * x * d₀) * d₀⁻¹ = x by group]
    · rw [ka]
      show (d₀ * t₀)⁻¹ * x * (d₀ * t₀) ∈ G.D v ↔ (d₀ * t₀)⁻¹ * _ * (d₀ * t₀) ∈ G.D v
      rw [q2]
      rw [show t₀ * ((d₀ * t₀)⁻¹ * x * (d₀ * t₀)) * t₀⁻¹ = d₀⁻¹ * x * d₀ by group]
      rw [show (d₀ * t₀)⁻¹ * (d₀ * (q * κ₀ z'.1 (d₀⁻¹ * x * d₀) * q⁻¹) * d₀⁻¹) * (d₀ * t₀) = t₀⁻¹ * (q * κ₀ z'.1 (d₀⁻¹ * x * d₀) * q⁻¹) * t₀ by group]
theorem c1_of : C1 := c1_holds
end ProPGrothendieck.MotivicMarkedExtensions.G
