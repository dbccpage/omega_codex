import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.HyperplaneLatticeSpace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.EquivariantBundle
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K Q : Type} [Field K] [NumberField K] [CommGroup Q] {S : Set (Pl K)} {θ : (Af K)ˣ →* Q}

theorem isUnif (v : Pl K) : IsUnif (ev v (unif v).val) := by
  have e : Valued.v (ev v (unif v).val) = WithZero.exp (-1) := (valuation_unif v v).trans (if_pos rfl)
  refine ⟨fun z => by rw [z, map_zero] at e; exact WithZero.exp_ne_zero e.symm, fun x c ne => ?_⟩
  rw [Valued.toNormedField.norm_lt_iff, Valued.toNormedField.norm_le_iff, map_mul, e, WithZero.exp_neg, inv_mul_lt_iff₀' WithZero.exp_pos]
  exact WithZero.lt_mul_exp_iff_le (by simpa)

scoped instance (priority := low) instNontriviallyNormedFieldAdicCompletionRingOfIntegers (v : Pl K) : NontriviallyNormedField (v.adicCompletion K) where
  non_trivial := ⟨(ev v (unif v).val)⁻¹, by rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 (isUnif v).ne)]; simpa only [mul_one, norm_one] using ((isUnif v).lt 1 1 one_ne_zero).2 le_rfl⟩

theorem IsLocalUnitOn.inv {h} (a : IsLocalUnitOn S h) : IsLocalUnitOn S h⁻¹ := fun v m => by simp [a v m]
theorem IsLocalUnitOn.mul {h k} (a : IsLocalUnitOn S h) (b : IsLocalUnitOn S k) : IsLocalUnitOn S (h * k) := fun v m => by simp [a v m, b v m]

theorem IsLocalUnitOn.mem {h} (a : IsLocalUnitOn S h) : dU n S h ∈ cong 1 K (n + 1) := by
  have this {h} (a : IsLocalUnitOn S h) (i j) : (dU n S h).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => by
    rw [val_diagonalUnit₂, dm_eq_diagonal, diagonal_apply, ArtinSoluble.Z.K.Ad.val_eq, ← Valued.toNormedField.norm_le_one_iff]
    by_cases m : v ∈ S <;> split_ifs <;> simp [ev_idem, m, a v, -Valued.toNormedField.norm_le_one_iff]
  exact mem_cong_one.2 ⟨this a, by rw [← map_inv]; exact this a.inv⟩

structure IsFrame (E : Lines (space p n S θ) fun v : S => v.1.adicCompletion K) (s : space p n S θ → GA K (n + 1)) : Prop where
  cont : Continuous s
  smul : ∀ g z, s (((g, 1) : GA K (n + 1) × GA K (n + 1)) • z) = s z
  fix : ∀ h z, s (E.sc h z) = s z
  sc : ∀ t z, (E.sc (fun v => ev v.1 t) z).1 = (z.1.1, (s z).val * dm n S t * (s z)⁻¹.val * z.1.2)
  tri : ∀ (z : space p n S θ) (a : GA K (n + 1)), a = z.1.1 → Tri S ((s z)⁻¹.val * (z.1.2 * a.val))
  reg : ∀ z ∈ E.reg, ∃ g, Tr.Rel S z.1.2 g

variable (p n) in
theorem IsTheta.exists_frame (hθ : IsTheta S θ) : ∃ E s, IsFrame (p := p) (n := n) (S := S) (θ := θ) E s := by
  obtain ⟨r, rc, re⟩ := hθ.exists_sec p n
  obtain ⟨ι, ιc, ιe⟩ := exists_adele hθ.fin
  obtain ⟨σ, hσ⟩ := BorelIwasawa.tower.exists_sec (H := ⟨⟨⟨{g : GA K (n + 1) | Tri S g.val}, Tri.mul⟩, by simp [Tri]⟩, Tri.inv hθ.fin⟩) isClosed_tri
  choose b hb using fun z : space p n S θ => (mem_space (re _)).1 z.2
  obtain ⟨s, se⟩ : ∃ s : space p n S θ → GA K (n + 1), ∀ (z : space p n S θ) (a b : GA K (n + 1)), a = z.1.1 → SameFirstColumns S (z.1.2 * a.val) b → s z = σ b := by
    refine ⟨fun z => σ (b z), fun z a b' e h => ?_⟩
    have t := tri_of_mem_stb (QuotientGroup.eq.1 ((re z.1.1).trans e.symm))
    have : SameFirstColumns S b'.val (b z * ((r z.1.1)⁻¹ * a)) := h.symm.trans (by simpa [SameFirstColumns, mul_assoc] using (hb z).right t)
    have := hσ.inv (b z * ((r z.1.1)⁻¹ * a)) (_ * b') this.tri
    rw [mul_inv_cancel_left, hσ.inv _ _ t] at this; exact this.symm
  have sb (z) := se z _ _ (re _) (hb z)
  have sc : Continuous s := continuous_iff_continuousAt.2 fun z => tendsto_def.2 fun V nh => by
    have : Tendsto (fun k => σ (k * b z)) (𝓝 1) (𝓝 (s z)) := (hσ.cont.comp (by cts [])).tendsto' _ _ (by simp [sb])
    filter_upwards [(Continuous.tendsto (f := fun z : space p n S θ => z.1.2 * (r z.1.1).val) (by cts [rc]) z).eventually
      ((hb z).near hθ.fin (this.eventually_mem nh))] with z' ⟨k, m, _, h⟩
    rwa [← se z' _ _ (re _) h] at m
  have tri (z : space p n S θ) (a : GA K (n + 1)) (e : a = z.1.1) : Tri S ((s z)⁻¹.val * (z.1.2 * a.val)) := by
    obtain ⟨b, h⟩ := (mem_space e).1 z.2
    simpa [se z a b e h, mul_assoc] using Tri.mul (hσ.mem b) h.tri
  obtain ⟨t, tc, te⟩ : ∃ t : space p n S θ → Af K, Continuous t ∧ ∀ z, eL n S * ((s z)⁻¹.val * (z.1.2 * (r z.1.1).val)) = t z • eL n S :=
    ⟨_, Continuous.matrix_elem (A := fun z => (s z)⁻¹.val * (z.1.2 * (r z.1.1).val)) (by cts [rc, sc]) _ _, fun z => (tri z _ (re _)).eq⟩
  have (c : Af K) (z) : ∃ z' : space p n S θ, z'.1 = (z.1.1, z.1.2 + (s z).val * ((c - t z) • eL n S) * (r z.1.1)⁻¹.val) ∧ s z' = s z := by
    have : SameFirstColumns S ((z.1.2 + (s z).val * ((c - t z) • eL n S) * (r z.1.1)⁻¹.val) * (r z.1.1).val) (b z) := .trans (by simp [add_mul, mul_assoc]) (hb z)
    generalize z.1.2 + _ = y at this ⊢
    obtain ⟨z', e⟩ : ∃ z' : space p n S θ, z'.1 = (z.1.1, y) := ⟨⟨(z.1.1, y), r z.1.1, b z, re _, this⟩, rfl⟩
    exact ⟨z', e, (se z' (r z.1.1) (b z) (by rw [e, re]) (by rw [e]; exact this)).trans (sb z).symm⟩
  choose st val fix using this
  have t_st (c z) : t (st c z) • eL n S = c • eL n S := by rw [← te]; simp [val, fix, add_mul, mul_add, te, mul_assoc]; module
  refine ⟨⟨fun z v => ev v.1 (t z), fun c => st (ι c), continuous_pi fun v => (ArtinSoluble.Z.K.Ad.continuous_ev _).comp tc, continuous_induced_rng.2 ?_,
    fun c z => funext fun v => by simp [smul_eL_eq_iff.1 (t_st _ z) v v.2, ιe], fun z => Subtype.ext ?_, fun c c' z => Subtype.ext ?_⟩, s, sc,
    fun g z => (se _ (g * r z.1.1) _ (congrArg (g • ·) (re _)) (by simpa [val_smul, mul_assoc] using hb z)).trans (sb z).symm,
    fun _ _ => fix _ _, fun c z => (val _ _).trans (congrArg _ ?_), tri, fun z reg => ?_⟩
  · simp only [Function.comp_def, Function.uncurry, val]; apply Continuous.prodMk; cts [rc, sc, tc, ιc]
  · rw [val, (smul_eL_eq_iff (t' := 0)).2 (by simp +contextual [ιe])]; simp
  · simp only [val, fix, sub_smul, t_st, mul_sub, sub_mul]; congr 1; abel
  · rw [(smul_eL_eq_iff (t' := (c - 1) * t z)).2 (by simp +contextual [ιe, sub_mul]), ← smul_smul, ← te]
    simp [dm_eq_one_add_smul, add_mul, mul_add, mul_assoc]
  obtain ⟨u, hu⟩ := exists_idele hθ.fin _ reg
  obtain ⟨u', e⟩ := (Tri.inv hθ.fin (hσ.mem (b z))).corner hθ.fin
  refine ((hb z).invertible (u := u' * u) ?_).elim fun g h => ⟨g * (r z.1.1)⁻¹, by simpa using h.mul (r z.1.1)⁻¹⟩
  rw [Units.val_mul, ← smul_smul, ← (smul_eL_eq_iff (t := t z) (t' := u.val)).2 fun v m => hu ⟨v, m⟩, ← te, ← smul_mul_assoc, ← e]
  simp [sb, mul_assoc]

variable (p n S θ) in
def amb : Subgroup (GA K (n + 1)) := cong 1 K (n + 1) ⊓ (hyperplaneStabiliser p n S θ ⊓ MulAction.stabilizer _ (eH n S))

theorem IsFrame.exists_label {E s} (F : IsFrame (p := p) (n := n) (S := S) (θ := θ) E s) (hθ : IsTheta S θ) {U : Subgroup (GA K (n + 1))}
    (op : IsOpen (U : Set (GA K (n + 1)))) (le : amb p n S θ ≤ U) : ∃ ℓ : space p n S θ → GA K (n + 1) ⧸ U,
    (∀ (u : Lines.NormOneTuple _) z, ℓ (E.sc u.1 z) = ℓ z) ∧ ∀ z ∈ E.reg, (∀ g, ℓ (((g, 1) : GA K (n + 1) × GA K (n + 1)) • z) = g • ℓ z) ∧ ∀ᶠ y in 𝓝 z, ℓ y = ℓ z := by
  let L (z : space p n S θ) (a : GA K (n + 1)) := a = z.1.1 ∧ ∃ h, IsLocalUnitOn S h ∧ Tr.Rel S ((s z)⁻¹.val * (z.1.2 * a.val)) (dU n S h)
  have val (z a) (h : L z a) : ((Classical.epsilon (L z) : GA K (n + 1)) : _ ⧸ U) = a := by
    obtain ⟨e', h', u', r'⟩ := Classical.epsilon_spec ⟨a, h⟩
    obtain ⟨e, h, u, r⟩ := h
    generalize Classical.epsilon (L z) = a' at *
    have st := QuotientGroup.eq.1 (e'.trans e.symm)
    have : part S (dU n S h' * (a'⁻¹ * a)) = part S (dU n S h) := part_eq_iff.2 ((r'.mul _).symm.trans (.trans (by simp [mul_assoc]) r))
    rw [map_mul, part_diagonalUnit, part_diagonalUnit, ← eq_inv_mul_iff_mul_eq, ← map_inv, ← map_mul] at this
    refine QuotientGroup.eq.2 (le ⟨?_, st, (mul_eH_eq_of_rel (rel_part _)).symm.trans (by rw [this, val_diagonalUnit₂, dm_mul_eH])⟩)
    rw [← part_mul_compl S (a'⁻¹ * a), this]
    exact mul_mem (u'.inv.mul u).mem (cong_anti (one_dvd p) st.1)
  refine ⟨fun z => (Classical.epsilon (L z) : GA K (n + 1)), fun u z => congrArg (fun P => ((Classical.epsilon P : GA K (n + 1)) : _ ⧸ U)) ?_, fun z reg => ?_⟩
  · have := hθ.fin.fintype
    obtain ⟨k, e⟩ := exists_idele hθ.fin _ u.ne
    have un : IsLocalUnitOn S k := fun v m => e ⟨v, m⟩ ▸ u.2 ⟨v, m⟩
    ext a
    simp only [L, funext e, F.sc, F.fix, mul_assoc, Units.inv_mul_cancel_left, ← val_diagonalUnit₂]
    exact and_congr_right' ⟨fun ⟨h, u, r⟩ => ⟨_, un.inv.mul u, by simpa [-val_diagonalUnit₂] using r.left (dU n S k)⁻¹⟩,
      fun ⟨h, u, r⟩ => ⟨_, un.mul u, by simpa using r.left (dU n S k)⟩⟩
  obtain ⟨r, rc, re⟩ := hθ.exists_sec p n
  obtain ⟨a, ha⟩ : ∃ a, L z a := by
    obtain ⟨g, h⟩ := F.reg z reg
    obtain ⟨g, h⟩ : ∃ g, Tr.Rel S ((s z)⁻¹.val * (z.1.2 * (r z.1.1).val)) (part S g) := ⟨_, ((h.mul _).left _).trans (rel_part _).symm⟩
    obtain ⟨c, e⟩ := ((F.tri z _ (re _)).rel h).corner hθ.fin
    obtain ⟨u, un, t⟩ := hθ.surj (θ c)
    exact ⟨r z.1.1 * ((part S g)⁻¹ * dU n S u), (QuotientGroup.mk_mul_of_mem _ (show _ ∈ hyperplaneStabiliser p n S θ from ⟨mul_mem (inv_mem (Lat.part_mem g)) (dU_mem_lat u), c⁻¹ * u,
      by simp [t, ← mul_assoc, row_inv e, smul_smul]⟩)).trans (re _), u, un, by simpa [mul_assoc] using h.mul ((part S g)⁻¹ * dU n S u)⟩
  simp only [val z a ha]
  obtain ⟨e, h, u, rel⟩ := ha
  refine ⟨fun g => val _ (g * a) ⟨congrArg (g • ·) e, h, u, by simpa [F.smul, val_smul, mul_assoc] using rel⟩, ?_⟩
  obtain ⟨a, ac, ae, rfl⟩ : ∃ f : space p n S θ → GA K (n + 1), Continuous f ∧ (∀ y, f y = y.1.1) ∧ f z = a :=
    ⟨fun y => r y.1.1 * ((r z.1.1)⁻¹ * a), by cts [rc], fun y => (QuotientGroup.mk_mul_of_mem _ (QuotientGroup.eq.1 ((re _).trans e.symm))).trans (re _), by simp⟩
  filter_upwards [(Continuous.tendsto (f := fun y => (dU n S h)⁻¹.val * ((s y)⁻¹.val * (y.1.2 * (a y).val))) (by cts [ac, F.cont]) z).eventually
    (near_rel hθ.fin (rel.left _) ((hθ.near (p := p)).and (op.eventually_mem U.one_mem))),
    (Continuous.tendsto' (f := fun y => (a y)⁻¹ * a z) (by cts [ac]) z 1 (by simp)).eventually (op.eventually_mem U.one_mem)] with y ⟨k, ⟨st, m⟩, _, rel⟩ m'
  rw [inv_mul_cancel, mul_one] at rel
  have st := st (((Tri.of_eq (row_inv (g := dU n S h) eL_mul_dm_eq_smul)).mul (F.tri y _ (ae y))).rel rel)
  rw [val y (a y * k⁻¹) ⟨(QuotientGroup.mk_mul_of_mem _ (inv_mem st)).trans (ae y), h, u, by simpa [mul_assoc, -val_diagonalUnit₂] using (rel.mul k⁻¹).left (dU n S h)⟩,
    QuotientGroup.mk_mul_of_mem _ (inv_mem m), QuotientGroup.eq.2 m']

end ArtinAllFields.Zeta.Pol
