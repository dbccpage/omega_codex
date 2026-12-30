import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits.Projection
import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits.RandomOffsetCarry

noncomputable section
namespace FiniteCoverTheory.Entropy.Offset
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Rules Filter Topology
open scoped BigOperators

variable {L : Lin} [World L] {C : Constants L} (G : Gauss C) {Ω : Type} {α : Type*} {S T V : Finset Reg} {k : State → α} {γ : Gates} {r r' : Reg}
  {x f : State → UnitAddCircle} (B : ℕ)

def dial (r : Reg) : Lens State (ZMod r.1) := (Lens.apply r).trans (.ofEquiv (ZMod.finEquiv r.1).toEquiv)

def offset (r : Reg) (s : State) : UnitAddCircle := ZMod.toAddCircle ((dial r).get s)

theorem dial_iff {s s'} : part {r} s = part {r} s' ↔ (dial r).get s = (dial r).get s' := by simp [part_iff, dial]
theorem depends_dial (r) : DependsOn (dial r).get ({r} : Finset Reg) := fun _ _ e => dial_iff.1 (depends_part _ e)
theorem acts_dial (r a) : ActsOn ({r} : Finset Reg) ((dial r).set a) := ⟨by simp +contextual [dial, -Prod.forall], by simp [dial]⟩

def spare (r : Reg) : Model G (ZMod r.1) := ⟨dial r, _, depends_dial r, acts_dial r⟩

theorem exists_add {h : State → ZMod r.1} (d : DependsOn h S) (n : r ∉ S) : ∃ δ : Gates, ActsOn ↑(S ∪ {r}) δ.1 ∧
    (∀ T : Finset Reg, r ∉ T → ∀ s, ∀ i ∈ T, δ.1 s i = s i) ∧ ∀ s, (dial r).get (δ.1 s) = (dial r).get s + h s := by
  have w {T : Finset Reg} (n : r ∉ T) a s i (m : i ∈ T) := (acts_dial r a).writes s i (by grind)
  have e a s := d (w n a s)
  let δ : Equiv.Perm State := ⟨fun s => (dial r).set ((dial r).get s + h s) s, fun s => (dial r).set ((dial r).get s - h s) s,
    fun s => by simp [e], fun s => by simp [e]⟩
  have a b : ActsOn ↑(S ∪ {r}) _ := (acts_dial r b).mono (by simp)
  have g : ActsOn ↑(S ∪ {r}) δ := ⟨fun s => (a _).writes s, fun e => by
    simpa only [δ, Equiv.coe_fn_mk, Prod.mk.inj (depends_pair d (depends_dial r) e)] using (a _).reads e⟩
  exact ⟨⟨δ, _, g⟩, g, fun T n s => w n _ s, fun s => Lens.get_set ..⟩

def cut (r : Reg) (x : State → UnitAddCircle) : L.SubspaceFlag := proj G {r} fun s => Digit.lead B (x s + offset r s)

theorem depends_lead (d : DependsOn x S) (r) : DependsOn (fun s => Digit.lead B (x s + offset r s)) ↑(S ∪ {r}) :=
  depends_map (depends_pair d (depends_dial r)) fun p => Digit.lead B (p.1 + ZMod.toAddCircle p.2)

theorem on_cut (d : DependsOn x S) (r) : (cut G B r x).In (On (G.sitesOf S) ·) := on_proj G (depends_lead B d r)

theorem gate_inv_smul_cut (d : DependsOn x S) (g : ActsOn T γ.1) (n : r ∉ T) : G.gate γ⁻¹ • cut G B r x = cut G B r fun s => x (γ.1 s) := by
  have D : Disjoint T {r} := by simpa
  rw [cut, gate_inv_smul_proj G (depends_lead B d r) g D]; simp only [cut, offset, dial_iff.1 (part_fix g D _)]

def err (r : Reg) (ε : ℝ) : ℝ := 6 * (B * (ε + (r.1 : ℝ)⁻¹)) ^ (3⁻¹ : ℝ)

theorem d2_proj_le [Fintype Ω] {M : Model G Ω} (w : M.Within T) (n : r ∉ T) (x x' : Ω → UnitAddCircle) {k : Ω → States V}
    (e : ∀ s, k (M.lens.get s) = part V s) : d2 (proj G ({r} ∪ V) fun s => Digit.lead B (x (M.lens.get s) + offset r s))
      (proj G ({r} ∪ V) fun s => Digit.lead B (x' (M.lens.get s) + offset r s)) ≤ err B r (𝔼 ω, dist (x ω) (x' ω)) := by
  have := M.nonempty
  obtain ⟨P, a, b⟩ := w.exists_prod (N := spare G r) ⟨depends_dial r, acts_dial r⟩ (by simpa)
  have g s : P.lens.get s = (M.lens.get s, (dial r).get s) := Prod.ext congr(($a).lens.get s) congr(($b).lens.get s)
  have i s s' : part ({r} ∪ V) s = part ({r} ∪ V) s' ↔ (dial r).get s = (dial r).get s' ∧ part V s = part V s' := by
    simp only [← dial_iff, part_iff, Finset.forall_mem_union]
  refine ((nearest ..).d2_le (nearest ..)).trans (le_trans (le_of_eq ?_) ((P.d2_flag_le_gap ..).trans (sqrt_gap_le B r.1 x x' fun p => (p.2, k p.1))))
  congr 1 <;> exact reading_congr_of_iff G (by simp only [g, i, e, offset, Prod.mk.injEq, implies_true])

theorem d2_cut_proj (d : DependsOn x S) (d' : DependsOn f V) (D : Disjoint S V) (a : r ∉ S) (b : r ∉ V) :
    d2 (cut G B r x) (proj G ({r} ∪ V) fun s => Digit.lead B (x s + f s + offset r s)) ≤ err B r (r.1 : ℝ)⁻¹ := by
  choose j near using Digit.exists_round r.1
  obtain ⟨δ, g, w, e⟩ := exists_add (depends_map d' (-j ·)) b
  have pad s : ∀ i ∈ S ∪ V, padded (S ∪ V) ((S ∪ V).restrict s) i = s i := fun _ => padded_restrict s
  have px s := Prod.mk.inj (depends_pair d d' (pad s))
  have := d2_proj_le G B (within_whole G (S ∪ V)) (r := r) (by simp [a, b]) (fun z => x (padded _ z))
    (fun z => x (padded _ z) + (f (padded _ z) - ZMod.toAddCircle (j (f (padded _ z))))) (k := fun z => part V (padded _ z))
    fun s => part_iff.2 fun i m => pad s i (by simp [m])
  rw [cut, ← proj_union_of_disjoint G (V := V) (depends_lead B d r) (by simp [D, b]),
    ← proj_comp_gate_eq G (depends_lead B (depends_map (depends_pair d d') fun p => p.1 + p.2) r) (g.mono (by simp))]
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · simp only [whole_get, px, offset, e, d (w S a _), d' (w V b _), map_add, map_neg]; congr! 4; abel
  · unfold err; gcongr; exact Finset.expect_le Finset.univ_nonempty fun z _ => by simpa [dist_eq_norm'] using near _

theorem d2_cut_cut (d : DependsOn x S) (a : r ∉ S) (b : r' ∉ S) (n : r ≠ r') :
    d2 (cut G B r x) (cut G B r' x) ≤ err B r (r.1 : ℝ)⁻¹ + err B r' (r'.1 : ℝ)⁻¹ := by
  have o r : DependsOn (offset r) _ := depends_map (depends_dial r) _
  grw [← d2_cut_proj G B d (o r') (by simpa) a (by simpa), ← d2_cut_proj G B d (o r) (by simpa) b (by simpa using n.symm), d2_comm (cut G B r' x)]
  simpa only [Finset.union_comm {r'}, add_right_comm _ (offset r' _)] using d2_triangle ..

theorem cut_add {g : α → UnitAddCircle} (d : DependsOn x S) (d' : DependsOn k V) (D : Disjoint S V) (t : ActsOn T γ.1) (a : r ∉ S) (b : r ∉ V)
    (c : r ∉ T) (H : ∀ s, k (γ.1 s) = k s ∧ x (γ.1 s) = x s + g (k s)) (fine : ∀ s, ∃ j : ZMod r.1, j.toAddCircle = g (k s)) :
    G.gate γ⁻¹ • (cut G B r x + reading G k) = cut G B r x + reading G k := by
  obtain ⟨δ, u, w, e⟩ := exists_add (depends_map d' fun a => invFun ZMod.toAddCircle (g a)) b
  have l := depends_lead B d r
  have z := depends_pair l d'
  have p := proj_pair G l d' (by simp [D, b])
  have F := depends_part {r}
  replace c : Disjoint T {r} := by simpa
  have fix : G.gate δ⁻¹ • (cut G B r x + reading G k + reading G (part {r})) = cut G B r x + reading G k + reading G (part {r}) := by
    have E : Disjoint S (V ∪ {r}) := by simp [D, a]
    rw [(factors_on (apart G E)).add_assoc (on_cut G B d r) (reading_in_on_sitesOf G (d'.mono (by simp))) (reading_in_on_sitesOf G (F.mono (by simp))),
      reading_add_eq_reading_prod G d' F (by simpa), aut_add, gate_inv_smul_eq_of_disjoint G u (on_cut G B d r) E.symm, gate_inv_smul_reading G (depends_pair d' F)]
    exact congrArg _ (reading_congr_of_iff G (by simp +contextual [d' (w V b _), dial_iff, e]))
  rw [cut, ← p] at fix ⊢
  rw [gate_inv_smul_proj G z t c]
  refine (nearest ..).eq (nearest ..).off ?_
  conv_rhs => rw [← gate_inv_smul_proj G z t c, ← gate_inv_smul_seen G z (by simp [part_fix t c]), ← gate_inv_smul_eq_of_disjoint G t (reading_in_on_sitesOf G F) c, ← aut_add, d2_aut,
    ← d2_aut (G.gate δ⁻¹), fix, seen, gate_inv_smul_reading G (depends_pair z F)]
  congr 1
  exact reading_congr_of_iff G (by
    simp +contextual [H, d (w S a _), d' (w V b _), dial_iff, offset, e, dial_iff.1 (part_fix t c _), invFun_eq (fine _), add_assoc, add_comm (g _)])

def reg (n : ℕ) : Reg := (⟨n.factorial, n.factorial_pos⟩, n)

theorem avoids (S : Finset Reg) : ∀ᶠ n in atTop, reg n ∉ S :=
  Nat.cofinite_eq_atTop ▸ (Injective.tendsto_cofinite (f := reg) fun _ _ => congrArg Prod.snd).eventually S.eventually_cofinite_notMem

theorem tendsto_mesh : Tendsto (fun n => ((reg n).1 : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat.comp factorial_tendsto_atTop

theorem tendsto_err {e : ℕ → ℝ} {ε} (t : Tendsto e atTop (𝓝 ε)) : Tendsto (fun n => err B (reg n) (e n)) atTop (𝓝 (6 * (B * ε) ^ (3⁻¹ : ℝ))) := by
  rw [← add_zero ε]; exact (((t.add tendsto_mesh).const_mul _).rpow_const (by simp)).const_mul _

def limit (x : State → UnitAddCircle) : L.SubspaceFlag := Classical.epsilon (Converges (fun n => cut G B (reg n) x) atTop)

theorem converges (d : DependsOn x S) : Converges (fun n => cut G B (reg n) x) atTop (limit G B x) := by
  refine Classical.epsilon_spec (exists_converges fun ε p => ?_)
  obtain ⟨N, h⟩ := eventually_atTop.1 ((avoids S).and ((tendsto_err B tendsto_mesh).eventually_lt_const (u := ε / 2) (by simpa)))
  refine ⟨N, fun n l => ?_⟩
  by_cases e : reg n = reg N
  · simpa [e]
  · exact (d2_cut_cut G B d (h n l).1 (h N le_rfl).1 e).trans_lt (by linarith [(h n l).2, (h N le_rfl).2])

theorem on_limit (d : DependsOn x S) : (limit G B x).In (On (G.sitesOf S) ·) := (converges G B d).isIn (On.closed _ _) (.of_forall fun _ => on_cut G B d _)

theorem limit_add {g : α → UnitAddCircle} (d : DependsOn x S) (d' : DependsOn k V) (D : Disjoint S V) (o : IsOfFinOrder γ)
    (H : ∀ s, k (γ.1 s) = k s ∧ x (γ.1 s) = x s + g (k s)) {t : ℝ} (one : 1 ≤ t) :
    G.gate γ⁻¹ • (limit G B x + t • reading G k) = limit G B x + t • reading G k := by
  obtain ⟨T, u⟩ := γ.2
  have pow (m : ℕ) s : x ((γ ^ m).1 s) = x s + m • g (k s) := by
    induction m generalizing s with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact (ih (γ.1 s)).trans (by rw [(H s).1, (H s).2, succ_nsmul', add_assoc])
  have c := (converges G B d).add (.const (reading G k))
  have e : G.gate γ⁻¹ • (limit G B x + reading G k) = limit G B x + reading G k := Converges.unique (Tendsto.congr' (by
    filter_upwards [avoids S, avoids V, avoids T, eventually_ge_atTop (orderOf γ)] with n a b c l
    rw [cut_add G B d d' D u a b c H fun s => ?_]
    have := pow n.factorial s
    rw [orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial o.orderOf_pos l)] at this
    obtain ⟨j, -, q⟩ := (AddCircle.nsmul_eq_zero_iff n.factorial_pos).1 (left_eq_add.1 this)
    exact ⟨j, by rw [ZMod.toAddCircle_natCast, ← q, mul_one]; rfl⟩) (c.aut (G.gate γ⁻¹))) c
  obtain ⟨t, p, rfl⟩ := exists_nonneg_add_of_le one
  have o := reading_in_on_sitesOf G d'
  rw [Flag.add_smul _ zero_le_one p, Flag.one_smul, ← (factors_on (apart G D)).add_assoc (on_limit G B d) o (o.smul (isLat_class _) _),
    aut_add, e, aut_smul, gate_inv_smul_reading G d']
  simp only [H]

end FiniteCoverTheory.Entropy.Offset
