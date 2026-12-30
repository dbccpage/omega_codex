import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.IwasawaDecomposition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.Modulus
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology Subgroup
open scoped Matrix.Norms.Elementwise
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {U V W : Subgroup (GL (Fin N) K)} {a b : UpperBorel K N}

def delta : UpperBorel K N →* ℂ_[p] := md.comp (∏ i : Fin N, dg (K := K) i ^ (i.rev : ℕ) / dg (K := K) i ^ (i : ℕ))

theorem delta_eq (b : UpperBorel K N) : delta b = ∏ i : Fin N, md (dg i b) ^ (i.rev : ℕ) / md (dg i b) ^ (i : ℕ) := by simp [delta]

def share (U V : Subgroup (GL (Fin N) K)) : ℂ_[p] := U.relIndex (V ⊓ UpperBorel K N) / U.relIndex V

theorem share_ne (o : IsOpen (U : Set (GL (Fin N) K))) (le : V ≤ K0 K N) : share U V ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.2 (relIndex_ne o (inf_le_left.trans le))) (Nat.cast_ne_zero.2 (relIndex_ne o le))

theorem share_mul (h : U ≤ V) (k : V ≤ W) : share U V * share V W = share U W := by
  have := relIndex_inf_mul_relIndex U V (W ⊓ UpperBorel K N)
  rw [← inf_assoc, inf_of_le_left k, inf_of_le_left h] at this
  simp only [share, div_mul_div_comm, ← Nat.cast_mul, this, relIndex_mul_relIndex _ _ _ h k]

theorem relIndex_entries (a r : Fin N → Fin N → K) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1) (hr : ∀ i j, ‖r i j‖ ≤ ρ) (ha : ∀ i j, ρ * ρ ≤ ‖a i j‖)
    (hU : ∀ g, g ∈ U ↔ ∀ i j, ‖(g.1 - 1) i j‖ ≤ ‖a i j‖) (hV : ∀ g, g ∈ V ↔ ∀ i j, ‖(g.1 - 1) i j‖ ≤ ‖r i j‖) :
    U.relIndex V = ∏ i, ∏ j, (ball (a i j)).relIndex (ball (r i j)) := by
  have le : ∀ A : Matrix (Fin N) (Fin N) K, (∀ i j, ‖A i j‖ ≤ ‖r i j‖) → ‖A‖ ≤ ρ := fun A h =>
    (Matrix.norm_le_iff r0).2 fun i j => (h i j).trans (hr i j)
  let e (g : V) (i j) : ball (r i j) := ⟨(g.1.1 - 1) i j, (hV _).1 g.2 i j⟩
  let f : V →* Multiplicative (∀ i j, _ ⧸ (ball (a i j)).addSubgroupOf (ball (r i j))) := .mk' (fun g => .ofAdd fun i j => e g i j) fun g k =>
    congrArg Multiplicative.ofAdd <| funext₂ fun i j => (QuotientAddGroup.eq_iff_sub_mem (y := e g i j + e k i j)).2 <| by
      show ‖(g.1.1 * k.1.1 - 1 - (g.1.1 - 1 + (k.1.1 - 1))) i j‖ ≤ _
      rw [show g.1.1 * k.1.1 - 1 - (g.1.1 - 1 + (k.1.1 - 1)) = (g.1.1 - 1) * (k.1.1 - 1) by noncomm_ring]
      exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans ((mul_le (le _ ((hV _).1 g.2)) (le _ ((hV _).1 k.2))).trans (ha i j))
  have : U.subgroupOf V = f.ker := Subgroup.ext fun g => (hU _).trans
    ⟨fun h => funext₂ fun i j => (QuotientAddGroup.eq_zero_iff (e g i j)).2 (h i j), fun h i j => (QuotientAddGroup.eq_zero_iff (e g i j)).1 (congrFun₂ h i j)⟩
  rw [relIndex, this, index_ker, f.range_eq_top_of_surjective fun x => ?_, card_top]
  · exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_pi.trans (Finset.prod_congr rfl fun _ _ => Nat.card_pi))
  choose y hy using fun i j => QuotientAddGroup.mk_surjective (x.toAdd i j)
  obtain ⟨g, hg⟩ := isUnit_near (B := Matrix.of (fun i j => (y i j).1) + 1) (by rw [add_sub_cancel_right]; exact (le _ fun i j => (y i j).2).trans_lt r1)
  have hg := sub_eq_of_eq_add hg
  exact ⟨⟨g, (hV g).2 (hg ▸ fun i j => (y i j).2)⟩, funext₂ fun i j => (congrArg _ (Subtype.ext (congrFun₂ hg i j))).trans (hy i j)⟩

theorem share_near {r : Kˣ} (r1 : ‖r.1‖ < 1) (u : Fin N → Fin N → Kˣ) (h : ∀ i j, ‖r.1‖ ≤ ‖(u i j).1‖ ∧ ‖(u i j).1‖ ≤ 1)
    (hU : ∀ g, g ∈ U ↔ ∀ i j, ‖(g.1 - 1) i j‖ ≤ ‖(r * u i j).1‖) :
    U ≤ K0 K N ∧ share U (K0 K N) = (∏ i, ∏ j < i, md (u i j)) * share (near K N r.norm_pos r1) (K0 K N) := by
  have le : U ≤ near K N r.norm_pos r1 := fun g m i j => ((hU g).1 m i j).trans ((norm_mul_le_of_le (le_refl ‖r.1‖) (h i j).2).trans (mul_one _).le)
  have ha : ∀ i j, ‖r.1‖ * ‖r.1‖ ≤ ‖(r * u i j).1‖ := fun i j => by rw [Units.val_mul, norm_mul]; gcongr; exact (h i j).1
  refine ⟨le.trans near_le, (share_mul le near_le).symm.trans (congrArg (· * _) ?_)⟩
  rw [share, relIndex_entries (V := near K N r.norm_pos r1) _ (fun _ _ => r) (norm_nonneg _) r1 (fun _ _ => le_rfl) ha hU fun _ => .rfl,
    relIndex_entries _ (fun i j => if j < i then 0 else r.1) (norm_nonneg _) r1 (fun _ _ => by split_ifs <;> simp) ha hU fun g => ?_]
  · simp only [Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.filter_gt_eq_Iio, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> rw [relIndex_ball r (h i j).2] <;> simp [show ball (0 : K) = ⊥ by ext; simp [mem_ball]]
  refine ⟨fun m i j => ?_, fun m => ⟨fun i j => (m i j).trans (by split_ifs <;> simp), fun i j (l : j < i) => by simpa [l, l.ne'] using m i j⟩⟩
  split_ifs with l; exacts [by simp [l.ne', m.2 l], m.1 i j]

def cj (b : UpperBorel K N) (U : Subgroup (GL (Fin N) K)) : Subgroup (GL (Fin N) K) := U.comap (MulAut.conj b.1).toMonoidHom

theorem mem_borelConjugate_iff {g} : g ∈ cj b U ↔ b.1 * g * b.1⁻¹ ∈ U := .rfl

theorem isOpen_borelConjugate (b : UpperBorel K N) (o : IsOpen (U : Set (GL (Fin N) K))) : IsOpen (cj b U : Set (GL (Fin N) K)) :=
  o.preimage (IsTopologicalGroup.continuous_conj b.1)

theorem share_borelConjugate : share (cj b U) (cj b V) = share U V := by
  rw [share, show cj b V ⊓ UpperBorel K N = cj b (V ⊓ UpperBorel K N) from Subgroup.ext fun g => and_congr_right'
    (((UpperBorel K N).mul_mem_cancel_right (inv_mem b.2)).trans ((UpperBorel K N).mul_mem_cancel_left b.2)).symm]
  simp only [cj, relIndex_comap, map_comap_eq_self_of_surjective (f := (MulAut.conj b.1).toMonoidHom) (MulEquiv.surjective _), share]

def Scales (b : UpperBorel K N) : Prop :=
  ∀ U : Subgroup _, IsOpen (U : Set (GL (Fin N) K)) → U ≤ K0 K N → cj b U ≤ K0 K N → share (cj b U) (K0 K N) = delta b * share U (K0 K N)

theorem scales_of (o : IsOpen (U : Set (GL (Fin N) K))) (l : U ≤ K0 K N) (l' : cj b U ≤ K0 K N)
    (e : share (cj b U) (K0 K N) = delta b * share U (K0 K N)) : Scales b := fun V oV m m' => by
  have k : ∀ W, U ⊓ V ≤ W → W ≤ K0 K N → cj b W ≤ K0 K N → (share (cj b (U ⊓ V)) (K0 K N) = delta b * share (U ⊓ V) (K0 K N) ↔
      share (cj b W) (K0 K N) = delta b * share W (K0 K N)) := fun W h l l' => by
    rw [← share_mul h l, ← share_mul (U := cj b (U ⊓ V)) (V := cj b W) (comap_mono h) l', share_borelConjugate, mul_left_comm,
      mul_right_inj' (share_ne (U := U ⊓ V) (o.inter oV) l)]
  exact (k V inf_le_right m m').1 ((k U inf_le_left l l').2 e)

theorem eventually_borelConjugate_le_K0 (b : UpperBorel K N) : ∀ᶠ c in atTop, cj b (CongruenceSubgroupOfDepth K N c) ≤ K0 K N :=
  (eventually_conj b.1⁻¹ 0).mono fun c h g m => by simpa [mul_assoc] using congruenceSubgroupOfDepth_le_K0 (h _ (mem_borelConjugate_iff.1 m))

theorem Scales.mul (h : Scales a) (k : Scales b) : Scales (a * b) := by
  obtain ⟨c, l, m⟩ := ((eventually_borelConjugate_le_K0 a).and (eventually_borelConjugate_le_K0 (a * b))).exists
  refine scales_of isOpen_congruenceSubgroupOfDepth congruenceSubgroupOfDepth_le_K0 m ?_
  rw [show cj (a * b) (CongruenceSubgroupOfDepth K N c) = cj b (cj a (CongruenceSubgroupOfDepth K N c)) by ext; simp [mem_borelConjugate_iff, mul_assoc]] at m ⊢
  rw [k _ (isOpen_borelConjugate a isOpen_congruenceSubgroupOfDepth) l m, h _ isOpen_congruenceSubgroupOfDepth congruenceSubgroupOfDepth_le_K0 l, map_mul]; ring

theorem exists_small (K : PField p) {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 0, P r) : ∃ e : Kˣ, ‖e.1‖ < 1 ∧ P ‖e.1‖ := by
  obtain ⟨x, h, n⟩ := (((tendsto_norm_zero (E := ℚ_[p])).eventually ((eventually_lt_nhds one_pos).and h)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
  rw [← norm_algebraMap' (PadicAlgCl p) x] at h
  exact ⟨.mk0 (algebraMap _ K x) ((map_ne_zero _).2 n), h⟩

theorem scales_tor (d : Fin N → Kˣ) : Scales (tor d) := by
  obtain ⟨e, e1, h⟩ := exists_small K (eventually_all.2 fun i => eventually_all.2 fun j => eventually_le_nhds (d j / d i).norm_pos)
  have nm : ∀ a b : Kˣ, ‖(a * b).1‖ = ‖a.1‖ * ‖b.1‖ := fun a b => norm_mul a.1 b.1
  have le : ∀ a : Kˣ, ‖(a * e).1‖ ≤ ‖a.1‖ := fun a => (nm _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) e1.le)
  have e2 := (le e).trans_lt e1
  let U := near K N (e * e * e).norm_pos ((le _).trans_lt e2)
  obtain ⟨l, s⟩ := share_near (U := U) e2 (fun _ _ => e) (fun _ _ => ⟨le e, e1.le⟩) fun _ => .rfl
  obtain ⟨l', s'⟩ := share_near (U := cj (tor d) U) e2 (fun i j => e * (d j / d i))
    (fun i j => ⟨by rw [nm, nm]; gcongr; exact h i j, by grw [nm, h j i, ← nm]; simp⟩) fun g => mem_borelConjugate_iff.trans <| forall₂_congr fun i j => by
      rw [tor_conj, norm_div, div_le_iff₀ (Units.norm_pos _), ← nm, mul_assoc]
  refine scales_of isOpen_near l l' ?_
  rw [s', s, ← mul_assoc, mul_comm (delta _), delta_eq]
  simp only [map_mul, map_div, Finset.prod_mul_distrib, Finset.prod_div_distrib, diag_torus_apply]
  rw [Finset.prod_comm' (f := fun _ j => md (d j)) (t' := .univ) (s' := fun j : Fin N => .Ioi j) (by simp)]
  simp [Nat.sub_sub, add_comm]

theorem exists_contract (h : ∀ i, dg i b = 1) : ∃ d, (tor d * b * (tor d)⁻¹).1 ∈ K0 K N := by
  obtain ⟨e, e1, sm⟩ := exists_small K ((tendsto_id.const_mul ‖b.1.1 - 1‖).eventually_lt_const (u := 1) (by simp))
  refine ⟨fun i => (e ^ i.1)⁻¹, mem_of_near ((Matrix.norm_lt_iff one_pos).2 fun i j => (congrArg norm (tor_conj _ b.1 i j)).trans_lt ?_)⟩
  obtain l | rfl | l := lt_trichotomy j i
  · simp [b.2 l, l.ne']
  · simp [show b.1.1 j j = 1 from congrArg Units.val (h j)]
  rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, inv_div_inv, inv_div, div_eq_mul_inv, ← pow_sub e (show i.1 ≤ j from l.le), Units.val_pow_eq_pow_val]
  exact (norm_mul_le_of_le (Matrix.norm_entry_le_entrywise_sup_norm _)
    ((norm_pow _ _).trans_le (pow_le_of_le_one (norm_nonneg _) e1.le (by omega)))).trans_lt sm

theorem delta_K0 (h : b.1 ∈ K0 K N) : delta b = 1 := by simp [delta_eq, modulus_eq_one_of_norm_eq_one (norm_diagonal_eq_one_of_mem_K0 h _)]

theorem scales (b : UpperBorel K N) : Scales b := by
  have k : ∀ b : UpperBorel K N, b.1 ∈ K0 K N → Scales b := fun b h =>
    have e : cj b (K0 K N) = K0 K N := Subgroup.ext fun g => ((K0 K N).mul_mem_cancel_right (inv_mem h)).trans ((K0 K N).mul_mem_cancel_left h)
    scales_of isOpen_K0 le_rfl e.le (by rw [e, delta_K0 h, one_mul])
  obtain ⟨d, h⟩ := exists_contract (b := (tor (dg · b))⁻¹ * b) (by simp)
  simpa [mul_assoc] using (((scales_tor (dg · b)).mul (scales_tor d⁻¹)).mul (k _ h)).mul (scales_tor d)

end ArtinSoluble.L.Multivectors.PS
