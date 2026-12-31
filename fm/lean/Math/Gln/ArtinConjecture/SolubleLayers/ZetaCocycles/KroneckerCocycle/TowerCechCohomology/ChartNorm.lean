import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.IntegralThetaNorm
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
namespace ArtinSoluble.Z.K.TowerCechCohomology
variable {J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L L' : Submodule ℤ (J → ℂ)} {H : Matrix J J ℂ}
  {θ G : (J → ℂ) → ℂ} {a b : J → ℂ} {U : Set (J → ℂ)}

theorem shift_add (h : IsPol L H) (ha : a ∈ L) (hb : b ∈ L) : shift H a (shift H b θ) = shift H (a + b) θ := by
  rw [shift_shift h.pos.1, h.phase_eq_one ha hb, one_smul]

theorem shift_mem (h : IsPol L H) (le : L' ≤ L) (ha : a ∈ L) (m : θ ∈ theta L' H) : shift H a θ ∈ theta L' H :=
  ⟨Model.analytic_shift m.1, fun b hb => by rw [shift_add h (le hb) ha, add_comm, ← shift_add h ha (le hb), m.2 b hb]⟩

theorem isReg_translate (hU : IsAff L U) (le : L' ≤ L) (e : tors L = tors L') (h : IsReg L' U G) (ha : a ∈ L) :
    IsReg L' U fun z => G (z + a) := by
  obtain ⟨H, hH, f, hf, g, hg, h⟩ := h
  obtain ⟨_ | m, m0, hm⟩ := hH.exists_nsmul hU.choose_spec.1.lat e
  · exact (m0 rfl).elim
  refine ⟨_, hH.nsmul m0, _, shift_mem hm le ha (pow_mem_theta hf _), _,
    shift_mem (θ := f ^ m * g) hm le ha (by rw [succ_nsmul]; exact mul_mem_theta (pow_mem_theta hf m) hg), fun z hz => ?_⟩
  obtain ⟨h0, h⟩ := h _ ((hU.add_mem_iff ha).2 hz)
  simp [shift_apply, h0, h, mul_div_mul_left, pow_succ]

theorem exists_up (c : Chart ι L') (hl : IsLat L) (le : L' ≤ L) (e : tors L = tors L') (st : ∀ x ∈ c.tube, ∀ a ∈ L, x + a ∈ c.tube) :
    ∃ d : Chart ι L, d.gen ⊆ c.gen ∧ d.tube = c.tube := by
  classical
  obtain ⟨m, m0, hm⟩ := c.pol.exists_nsmul hl e
  have hθ := c.int.pow m
  let N := L'.comap L.subtype
  have : Module.Finite ℤ L := .of_fg hl.fg
  have : Finite (L ⧸ N) := Module.finite_of_fg_torsion _ fun x => by
    obtain ⟨a, rfl⟩ := N.mkQ_surjective x
    obtain ⟨k, k0, h⟩ := e.le (mem_tors a.2)
    exact ⟨⟨k, by simpa⟩, (Submodule.Quotient.mk_eq_zero N).2 (show (k : ℤ) • a.1 ∈ L' by rwa [natCast_zsmul])⟩
  have := Fintype.ofFinite (L ⧸ N)
  obtain ⟨u, hu⟩ : ∃ u : L ⧸ N → (J → ℂ) → ℂ, ∀ a, u (N.mkQ a) = shift (m • c.H) a (c.θ ^ m) :=
    ⟨Quotient.lift (fun a : L => shift (m • c.H) a (c.θ ^ m)) fun a b h => by
      have h : a.1 - b.1 ∈ L' := N.quotientRel_def.1 h
      simpa only [hθ.mem.2 _ h, add_sub_cancel] using (shift_add (θ := c.θ ^ m) hm b.2 (le h)).symm, fun _ => rfl⟩
  have nv (a : L) {x} (hx : x ∈ tors L) : ‖ι (normalisedValue (m • c.H) (u (N.mkQ a)) x)‖ = ‖ι (normalisedValue c.H c.θ (x + a))‖ ^ m := by
    rw [hu, Model.norm_map_normalisedValue_shift hm (mem_tors a.2) hx, normalisedValue_pow, map_pow, norm_pow]
  have int : ∀ q, IsInt ι L' (m • c.H) (u q) := N.mkQ_surjective.forall.2 fun a => ⟨hu a ▸ shift_mem hm le a.2 hθ.mem,
    fun x hx => (nv a (e.ge hx)).trans_le (pow_le_one₀ (norm_nonneg _) (c.int.le _ (add_mem_tors hx (e.le (mem_tors a.2)))))⟩
  have pr (s : Finset (L ⧸ N)) (x) : ‖ι (normalisedValue (s.card • m • c.H) (∏ q ∈ s, u q) x)‖ = ∏ q ∈ s, ‖ι (normalisedValue (m • c.H) (u q) x)‖ := by
    induction s using Finset.cons_induction with
    | empty => simp [normalisedValue]
    | cons q s h ih => rw [Finset.card_cons, succ_nsmul', Finset.prod_cons, Finset.prod_cons, normalisedValue_mul, map_mul, norm_mul, ih]
  have h := Model.isInt_prod int .univ
  refine ⟨⟨_, ∏ q, u q, hm.nsmul (Finset.univ_nonempty (α := L ⧸ N)).card_ne_zero, ⟨h.mem.1, fun a ha => ?_⟩, fun x hx => h.le x (e.le hx)⟩,
    fun z hz (h0 : c.θ z = 0) => hz ?_, Set.ext fun x => ⟨fun hx => ⟨e.le hx.1, (c.int.le x (e.le hx.1)).antisymm ?_⟩, fun hx => ⟨e.ge hx.1,
      (pr _ x).trans (Fintype.prod_eq_one _ (N.mkQ_surjective.forall.2 fun a => by rw [nv a (e.ge hx.1), (st x hx a a.2).2, one_pow]))⟩⟩⟩
  · rw [Model.shift_prod']
    exact Fintype.prod_equiv (Equiv.addLeft (N.mkQ ⟨a, ha⟩)) _ _ (N.mkQ_surjective.forall.2 fun b =>
      by simp only [Equiv.coe_addLeft, ← map_add, hu, shift_add hm ha b.2, Submodule.coe_add])
  · exact (Finset.prod_apply z _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (N.mkQ 0)) (by rw [hu]; simp [shift_apply, h0, m0]))
  · have k := (pr _ x).symm.trans hx.2
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (N.mkQ 0)), nv 0 hx.1, Submodule.coe_zero, add_zero] at k
    exact (one_le_pow_iff_of_nonneg (norm_nonneg _) m0).1 (k.ge.trans (mul_le_of_le_one_right (by positivity)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun q _ => (int q).le x (e.le hx.1))))

end ArtinSoluble.Z.K.TowerCechCohomology
