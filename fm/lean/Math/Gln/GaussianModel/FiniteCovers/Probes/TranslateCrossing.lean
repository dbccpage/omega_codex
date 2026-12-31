import Gln.GaussianModel.FiniteCovers.Probes.Average
import Gln.GaussianModel.FiniteCovers.Probes.TruncatedFlags
import Gln.GaussianModel.FiniteCovers.Probes.Layers.StripHeight

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

structure Plane.Translates (w : ℕ) (v : L.Place) (a : ℝ) (φ β : Z → ℝ) (u : Z) : Prop where
  fibred : Fibred (P.K w) φ w P.IsSubspaceOfW
  fibred' : Fibred (P.K w) β w P.IsSubspaceOfW
  reduced : Fibred (fun φ => redAt v a (P.K w φ)) β w (On P.sitesᶜ ·)
  shift : ∃ c > 0, ∀ z, β (z * u) = c * φ z
  red_le {U} : IsOpen U → redAt v a (P.K w (((· * u) ⁻¹' U).indicator φ)) ≤ redAt v a (P.K w (U.indicator β))

theorem Probes.half_le_log (p : Nat.Primes) : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (by exact_mod_cast p.2.two_le))

theorem Plane.ae_translates {p} (g : p ∈ P.good) : ∀ᵐ v ∂placesOver P.D p, ∀ ⦃w : ℕ⦄ ⦃h h' ℓ : ℝ⦄ (ξ : ℝ) (r : ℕ), h' ∈ Ioo 0 h → ℓ ∈ Icc 0 (1 / 2) → h * ℓ < w →
    P.Translates w v ((h - h') * exp ξ * log p * P.D.ord p v) (strip h ξ ℓ) (strip h' (ξ + r * log p) ℓ) (P.θ (p, v) ^ r) := by
  filter_upwards [P.ae_at g, ae_liesOver P.D p, P.ae_fibred g] with v t o f w h h' ℓ ξ r ⟨p', lt⟩ l m
  have ph := p'.trans lt
  have lp := half_le_log p
  have d := sub_pos.2 lt
  have pa : 0 < (h - h') * exp ξ * log p * P.D.ord p v := by have := o.pos; positivity
  have a := Layers.open_strip (Z := Z) ph.le ξ ℓ
  have b := Layers.open_strip (Z := Z) p'.le (ξ + r * log p) ℓ
  have ma : mass (strip h ξ ℓ : Z → ℝ) < w := by rwa [Layers.mass_strip l.1]
  have mb : mass (strip h' (ξ + r * log p) ℓ : Z → ℝ) < w := by rw [Layers.mass_strip l.1]; exact (mul_le_mul_of_nonneg_right lt.le l.1).trans_lt m
  have e (z : Z) : strip h' (ξ + r * log p) ℓ (z * P.θ (p, v) ^ r) = if ξ < Z.pos z ∧ Z.pos z < ξ + ℓ then h' else 0 := by
    simp [Layers.strip_apply, add_right_comm ξ _ ℓ]
  refine ⟨P.fibred a ma, P.fibred b mb, f (ξ + r * log p) b mb (fun z n => Ioo_subset_Ioo_right (by linarith [l.2]) (indicator_apply_ne_zero.1 n).1) _ pa,
    ⟨h' / h, by positivity, fun z => by rw [e, Layers.strip_apply]; split_ifs <;> simp [ph.ne']⟩, fun {U} u => ?_⟩
  have a' := a.onOpen (u.preimage (continuous_mul_const (P.θ (p, v) ^ r)))
  refine (t.crossing r a' (b.onOpen u) ((integral_mono a'.profile.integrable a.profile.integrable (indicator_le_self' fun z _ => a.nonneg z)).trans_lt ma)
    (mul_pos d (exp_pos ξ)) fun z k => ?_).le o.regular pa
  rw [show P.M.frob = P.θ from rfl] at k ⊢
  have u := (indicator_apply_ne_zero.1 k.ne').1
  rw [indicator_of_mem u, e] at k ⊢
  rw [indicator_of_mem (s := (· * P.θ (p, v) ^ r) ⁻¹' U) (a := z) u, Layers.strip_apply]
  split_ifs at k ⊢ with c
  · rw [← le_sub_iff_add_le', Flow.exp, div_le_iff₀ (exp_pos _)]; gcongr; exact c.1.le
  · exact (k.false).elim

variable {P} {w : ℕ} {v : L.Place} {a b σ e : ℝ} {φ β : Z → ℝ} {u : Z} {M : Marking P} {m m' : Z → L.SubspaceFlag} {N : Z → L.Sub Unit}

theorem CellIn.trunc (c : CellIn P.IsSubspaceOfW m) (b) : CellIn P.IsSubspaceOfW fun z => FlagTruncation.trunc b (m z) := ⟨c.stepwise.comp _, fun z => (c.isIn z).comp (isLat_class _) _⟩

theorem Marking.on_lawSupportedIn_Icc_of_mass_le (M : Marking P) (l : mass M.ψ ≤ b) (w β) : (M.on w β).LawSupportedIn (Icc (-b) b) :=
  (M.on_lawSupportedIn_Icc w β).mono (Icc_subset_Icc (neg_le_neg l) ((mass_nonneg M.profile.profile).trans l))

theorem Marking.mean_on_le (M : Marking P) (m : mass M.ψ < w) (f : Fibred (P.K w) β w P.IsSubspaceOfW) (p : 0 < mass β) : (M.on w β).mean ≤ M.mean := by
  obtain ⟨y, g⟩ := M.eventually_good.exists
  refine g.mean ▸ (integrates_mean _).le (integrates_mean _) fun t => ?_
  have := P.excess_sections_van_le (M.width_pos m) (g.rat t) (g.inW t) (g.regular f.profile.profile) (X := ⊥) (Class.bot _) (Class.bot _)
  rw [bot_sup_eq, excess_bot₂, g.integral f.profile.profile, ← g.apply_K w f.profile.profile] at this
  rw [f.rk_jets_top p, f.rk_top, sub_le_sub_iff_right, Flag.map_apply, rk_jet, sh, f.jetCorank_eq_mass_div₂, div_div_eq_mul_div, div_le_iff₀ p, mul_comm,
    ← y.emb.exc_apply_apply (g.dom_V m t) (g.dom_K w f.profile.profile)]
  exact (mul_le_mul_of_nonneg_left (excess_mono₃ (g.V_le m t) le_rfl) w.cast_nonneg).trans this

theorem Fibred.dist_trunc_le (f : Fibred (P.K w) φ w P.IsSubspaceOfW) (c : CellIn P.IsSubspaceOfW m) (n : ∀ z, ‖m z‖ ^ 2 ≤ σ) (p : 0 < b) :
    dist (cellFlag (P.K w) φ m) (FlagTruncation.trunc b (cellFlag (P.K w) φ m)) ≤ σ / b := by
  refine (FlagTruncation.dist_trunc_le p _).trans (div_le_div_of_nonneg_right ?_ p.le)
  rw [f.norm_cellFlag c]
  obtain z | z := (mass_nonneg f.profile.profile).eq_or_lt
  · simpa [meanOver, ← z] using (sq_nonneg _).trans (n 1)
  · exact meanOver_le f.profile z (c.stepwise.comp (‖·‖ ^ 2)) (.of_forall fun z _ => n z)

namespace Plane.Translates
variable (t : P.Translates w v a φ β u)
include t

theorem mass_pos (p : 0 < mass φ) : 0 < mass β := by
  obtain ⟨c, q, e⟩ := t.shift
  rw [mass, ← integral_mul_right_eq_self β u]; simp only [e, integral_const_mul]; exact mul_pos q p

theorem meanOver_eq (F : Z → ℝ) : meanOver β (fun z => F (z * u⁻¹)) = meanOver φ F := by
  obtain ⟨c, p, e⟩ := t.shift
  rw [meanOver, mass, ← integral_mul_right_eq_self _ u, ← integral_mul_right_eq_self β u]
  simp only [e, mul_inv_cancel_right]; simp only [mul_assoc, integral_const_mul]; exact mul_div_mul_left _ _ p.ne'

theorem red_cellwise (n : Stepwise N) (p : ∀ z, P.IsSubspaceOfW (N z)) :
    redAt v a (cellwise (P.K w) β N) = cellwise (fun φ => redAt v a (P.K w φ)) β fun z => redAt v a (N z) :=
  t.fibred'.map_cellwise n p (isSpec_redMap v a) t.reduced fun z => on_redAt (p z)

theorem cellwise_le (n : Stepwise N) (p : ∀ z, P.IsSubspaceOfW (N z)) : redAt v a (cellwise (P.K w) φ N) ≤ redAt v a (cellwise (P.K w) β fun z => N (z * u⁻¹)) := by
  have n' := n.mul_right u⁻¹
  rw [t.red_cellwise n' fun _ => p _, t.reduced.cellwise_comp n' (redAt v a ·) fun _ => on_redAt (p _), le_glue_iff]
  intro X m
  obtain ⟨z, e⟩ := n'.finite.mem_toFinset.1 m
  have o := isOpen_cellOf (fun z => N (z * u⁻¹)) X
  refine ((redAt v a).mono (t.fibred.cellwise_le n (o.preimage (continuous_mul_const u)) (X := X) fun z m _ => by simpa using eq_of_mem_cellOf m)).trans ?_
  rw [redAt_sup_indep (On.indep (show P.IsSubspaceOfW X from e ▸ p _) (P.on_K ..) disjoint_compl_left)]
  exact sup_le_sup_left (t.red_le o) _

theorem flag_le (c : CellIn P.IsSubspaceOfW m) (s) : redAt v a (cellFlag (P.K w) φ m s).1 ≤ redAt v a (cellFlag (P.K w) β (fun z => m (z * u⁻¹)) s).1 := by
  rw [t.fibred.val_cellFlag c, t.fibred'.val_cellFlag (c.mul_right _)]; exact t.cellwise_le (c.stepwise.comp (· s)) (c.isIn · s)

theorem rk_flag (c : CellIn P.IsSubspaceOfW m) (s) : rk (cellFlag (P.K w) β (fun z => m (z * u⁻¹)) s) = rk (cellFlag (P.K w) φ m s) := by
  have c' := c.mul_right u⁻¹
  rw [t.fibred.cellFlag_apply c, t.fibred'.cellFlag_apply c', rk_jet, rk_jet, t.fibred.sh_cellwise (c.stepwise.comp (· s)) (c.isIn · s),
    t.fibred'.sh_cellwise (c'.stepwise.comp (· s)) (c'.isIn · s)]
  exact t.meanOver_eq fun z => rk (m z s)

theorem abs_trunc (l : mass M.ψ ≤ w) (c : CellIn P.IsSubspaceOfW m) (n : ∀ z, ‖m z‖ ^ 2 ≤ σ) (p : 0 < b) :
    letI red := redJets v a (P.K w β)
    letI F := cellFlag (P.K w) φ m
    letI F' := (cellFlag (P.K w) β fun z => m (z * u⁻¹)).map red
    |pair ((M.on w β).map red) F' - pair (M.on w φ) F - (pair ((M.on w β).map red) (FlagTruncation.trunc b F') - pair (M.on w φ) (FlagTruncation.trunc b F))| ≤ 2 * (w * σ / b) := by
  rw [sub_sub_sub_comm, two_mul, mul_div_assoc]
  refine (abs_sub ..).trans (add_le_add ((abs_pair_sub ((M.on_lawSupportedIn_Icc_of_mass_le l w β).map _) ..).trans (mul_le_mul_of_nonneg_left ?_ w.cast_nonneg))
    ((abs_pair_sub (M.on_lawSupportedIn_Icc_of_mass_le l w φ) ..).trans (mul_le_mul_of_nonneg_left (t.fibred.dist_trunc_le c n p) w.cast_nonneg)))
  rw [FlagTruncation.trunc, ← Flag.map_comp]
  exact ((isSpec_redJets ..).dist_le ..).trans (t.fibred'.dist_trunc_le (c.mul_right _) (fun _ => n _) p)

theorem map_add (c : CellIn P.ConstW m) (c' : CellIn P.ConstW m') : letI red := redJets v a (P.K w β)
    (cellFlag (P.K w) β m + cellFlag (P.K w) β m').map red = (cellFlag (P.K w) β m).map red + (cellFlag (P.K w) β m').map red := by
  refine (isSpec_redJets ..).scales.map_add fun x y => Jets.ext ?_
  have n := c.stepwise.comp (· x)
  have n' := c'.stepwise.comp (· y)
  have p (z) := (c.isIn z x).2
  have p' (z) := (c'.isIn z y).2
  simp only [Jets.val_inf, val_redJets, t.fibred'.val_cellFlag (c.mono fun _ h => h.2), t.fibred'.val_cellFlag (c'.mono fun _ h => h.2)]
  rw [t.fibred'.cellwise_inf n p n' p', t.red_cellwise n p, t.red_cellwise n' p', t.red_cellwise (n.map₂ n' _) fun z => Class.inf _ (p z) (p' z),
    t.reduced.cellwise_inf (n.comp (redAt v a ·)) (fun z => on_redAt (p z)) (n'.comp (redAt v a ·)) fun z => on_redAt (p' z)]
  exact congrArg _ (funext fun z => redAt_inf (P.neutral_of_const (c.isIn z x).1) (P.neutral_of_const (c'.isIn z y).1))

theorem passes (l : mass M.ψ ≤ w) (c : CellIn P.ConstW m) (c' : CellIn P.ConstW m')
    (h : letI red := redJets v a (P.K w β)
      letI D (m : Z → L.SubspaceFlag) := pair ((M.on w β).map red) ((cellFlag (P.K w) β fun z => m (z * u⁻¹)).map red) - pair (M.on w φ) (cellFlag (P.K w) φ m)
      D m' - D m ≤ e) : M.Passes w φ β u m m' e := fun τ δ k p near => by
  have x : CellIn P.IsSubspaceOfW _ := (c.mul_right u⁻¹).mono fun _ h => h.2
  have y : CellIn P.IsSubspaceOfW _ := k.mono fun _ h => h.2
  have i (z) : (m (z * u⁻¹) + τ z).In P.IsSubspaceOfW := fun s =>
    (In.add (P := fun X => On P.sitesᶜ X) (x.isIn z) (y.isIn z) (isLat_class _) (On.closed _ _) s)
  have d := t.fibred'.d2_cellFlag_le ⟨x.stepwise.map₂ y.stepwise _, i⟩ ((c'.mul_right u⁻¹).mono fun _ h => h.2) p (by
    obtain ⟨c, -, e⟩ := t.shift
    filter_upwards [(measurePreserving_mul_right volume u⁻¹).quasiMeasurePreserving.ae near] with z h n
    rw [← inv_mul_cancel_right z u, e] at n
    simpa using h (right_ne_zero_of_mul n))
  have s := isSpec_redJets v a (P.K w β)
  have d := (s.d2_le ..).trans d
  rw [t.fibred'.cellFlag_add x y i, t.map_add (c.mul_right _) k] at d
  have d := (le_of_abs_le (abs_pair_sub_le _ _ ((M.on w β).map (redJets v a _)))).trans
    (mul_le_mul d ((s.norm _).trans_le ((M.norm_on_le w β).trans l)) (Flag.norm_nonneg _) p)
  simp only [Flag.pair_comm _ ((M.on w β).map _)] at d
  linarith [s.pair_le (M.on w β) (cellFlag (P.K w) β τ), le_pair_add_right ((M.on w β).map (redJets v a _))
    ((cellFlag (P.K w) β fun z => m (z * u⁻¹)).map (redJets v a _)) ((cellFlag (P.K w) β τ).map (redJets v a _))]

end Plane.Translates
end FiniteCoverTheory
