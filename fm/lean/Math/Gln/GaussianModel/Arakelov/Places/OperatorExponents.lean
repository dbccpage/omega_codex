import Gln.GaussianModel.Arakelov.Places.SmallHeightOperators
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.UniformiserPowers
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.IntegralOperators

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes
open GaussianVarieties.Pascal (num Ordinary Remote)
open Maass.Reduction.ValuationRanks.Valuations hiding spot exists_value
open Maass.Adic (Scalars HasSize)
open Maass.Remote (rkAt rkAt_eq rkAt_le_card ae_rkAt_zero)
open GaussianFoundations.Motives (HasOrder hasOrder_toReal)
variable [Ground] {s s' : Option Nat.Primes} {v : L.Place} {D E : L.Div} {e e' c : ℝ} {x y : τ → Qbar} {u : L.Map Unit Unit}

theorem spot_eq (s) : spot s = matrices.rat.div (s.bind Maass.Reduction.ValuationRanks.Valuations.spot) := by
  cases s <;> simp [spot, Maass.Reduction.ValuationRanks.Valuations.spot] <;> rfl

theorem spot_nonneg (s) : 0 ≤ spot s := spot_eq s ▸ matrices.rat.div_nonneg _

theorem spot_inf (ne : s ≠ s') : spot s ⊓ spot s' = 0 := by
  rw [spot_eq, spot_eq]
  refine matrices.rat.div_inf ?_
  obtain _ | p := s <;> obtain _ | q := s' <;> simp_all [Maass.Reduction.ValuationRanks.Valuations.spot, Subtype.val_inj]

theorem spot_apply {z} (m : (spot s).1 z ≠ 0) (s') : (spot s').1 z = (if s' = s then 1 else 0) * (spot s).1 z := by
  split; simp [*]
  have : min ((spot s').1 z) ((spot s).1 z) = 0 := congrArg (·.1 z) (spot_inf ‹_›)
  grind

theorem ordinary_induction {P : L.Div → Prop} (mono : ∀ {D E}, P E → D ≤ E → P D) (add : ∀ {D E}, P D → P E → P (D + E)) (one : ∀ s (c : ℝ), P (c • spot s)) :
    Ordinary matrices D → P D
  | ⟨B, _, d, ne, le⟩ => by
    refine mono (add (one none B) ?_) (le.trans_eq (sub_eq_add_neg ..))
    clear le; induction d using induction_on_primes with
    | zero => simp at ne
    | one => simpa using one none 0
    | prime_mul p a prime ih =>
      have e := matrices.size_rat_mul (a := p) (b := a) (mod_cast prime.ne_zero) (mod_cast right_ne_zero_of_mul ne.ne')
      push_cast at e ⊢
      refine mono (add (add (one none (-Real.log p)) (one (some ⟨p, prime⟩) (Real.log p))) (ih (by simp_all))) (le_of_eq ?_)
      rw [e, matrices.size_prime ⟨p, prime⟩]; simp only [spot, Option.elim]; module

theorem exists_le_spot (s) (o : Ordinary matrices D) : ∃ C : ℝ, ∀ z, (spot s).1 z ≠ 0 → D.1 z ≤ C * (spot s).1 z :=
  ordinary_induction (P := fun D => ∃ C : ℝ, ∀ z, (spot s).1 z ≠ 0 → D.1 z ≤ C * (spot s).1 z) (fun ⟨C, h⟩ l => ⟨C, fun z m => (l z).trans (h z m)⟩)
    (fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun z m => (add_le_add (h z m) (h' z m)).trans_eq (add_mul ..).symm⟩)
    (fun s' c => ⟨c * if s' = s then 1 else 0, fun z m => by rw [mul_assoc, ← spot_apply m]; rfl⟩) o

variable (v D) in
def Avoids : Prop := ∃ E ≥ 0, D ≤ E ∧ image v (ideal E) = ⊤

namespace Avoids

theorem mono : Avoids v E → D ≤ E → Avoids v D | ⟨F, p, l, e⟩, k => ⟨F, p, k.trans l, e⟩

theorem add : Avoids v D → Avoids v E → Avoids v (D + E)
  | ⟨F, p, l, e⟩, ⟨F', p', l', e'⟩ => ⟨F + F', add_nonneg p p', add_le_add l l', by
    rw [ideal_add p p', image_mul (v := v) ⟨∅, lies_ideal _, lies_ideal _⟩, e, e', inf_idem]⟩

theorem smul (h : Avoids v D) (p : 0 ≤ D) (c : ℝ) : Avoids v (c • D) := by
  obtain ⟨n, l⟩ := exists_nat_ge c
  refine .mono (E := (n : ℝ) • D) ?_ fun z => mul_le_mul_of_nonneg_right l (p z)
  clear l; induction n with
  | zero => exact h.mono (by simpa)
  | succ n ih => simpa [add_smul] using ih.add h

theorem value (m : u.Mor 0 fun _ => D) : Avoids v D → ∃ u', HasValue (val v) u u'
  | ⟨_, p, l, e⟩ => GaussianVarieties.Pascal.exists_value (m.mono (by simp) fun _ => l) p e

end Avoids

theorem ae_image (p : 0 ≤ D) : ∀ᵐ v : L.Place, rk (image v (ideal D)) = if 0 < order D v then 0 else 1 := by
  filter_upwards [ae_tail_zero (ideal D), law_ideal p] with v zero law
  by_cases h : 0 < order D v <;> simp [Places.tail, law, h, share] at zero ⊢ <;> [simpa using zero.symm; linarith]

theorem ae_avoids : ∀ᵐ v : L.Place, ∀ s, order (spot s) v = 0 → ∀ c : ℝ, Avoids v (c • spot s) :=
  ae_all_iff.2 fun s => (ae_image (spot_nonneg s)).mono fun _ h z => Avoids.smul ⟨_, spot_nonneg s, le_rfl, rk_eq_card.1 (by simp [h, z])⟩ (spot_nonneg s)

theorem ae_remote : ∀ᵐ v : L.Place, (∀ s, order (spot s) v = 0) → Remote matrices v :=
  ae_avoids.mono fun _ h z _ ⟨_, o, m⟩ => (ordinary_induction Avoids.mono .add (fun s => h s (z s)) o).value m

abbrev Over (s : Option Nat.Primes) (v : L.Place) : Prop := 0 < ord (spot s) v

theorem isOpen_over (s) : IsOpen {v | Over s v} := isOpen_iff_eventually.2 fun _ o =>
  ((ENNReal.continuousAt_toReal (ENNReal.toReal_pos_iff.1 o).2.ne).comp (by fun_prop)).eventually_const_lt o

theorem ae_over : ∀ᵐ v : L.Place, ∀ s, Over s v ↔ 0 < order (spot s) v := ae_all_iff.2 fun s => (RankTwoForms.ae_ord_eq_order (spot s)).mono fun _ e => by rw [← e]

theorem Over.avoids (o : Over s v) (l : ∀ z, (spot s).1 z ≠ 0 → D.1 z ≤ 0) : Avoids v D := by
  have : rk (image v (ideal (spot s))) ≤ 0 := le_of_ae_near (f := fun v => rk (image v (ideal (spot s)))) (g := 0) ((isOpen_over s).mem_nhds o)
    (((ae_image (spot_nonneg s)).and ae_over).mono fun v h o => by simp [h.1, (h.2 s).1 o]) (continuous_rk_image _) continuous_const
  have e := congrArg (image v ·) (ideal_inf (le_sup_right (a := D)) (spot_nonneg s))
  rw [show (D ⊔ 0) ⊓ spot s = 0 from Subtype.ext (funext fun z => show min (max (D.1 z) 0) ((spot s).1 z) = 0 by
    have : 0 ≤ (spot s).1 z := spot_nonneg s z; have := l z; grind)] at e
  exact ⟨D ⊔ 0, le_sup_right, le_sup_left, by simpa [rk_eq_zero.1 (this.antisymm (rk_nonneg _))] using e.symm⟩

theorem exists_numbers (s) : ∃ N : Numbers (spot s), ∀ e, ∃ x, matrices.SizeAt (spot s) (e • spot s) x ∧ Scalars.val (N.toFun e)⁻¹ = num matrices x := by
  obtain ⟨p, c, unit⟩ : ∃ p c, c * sizes p (s.bind Maass.Reduction.ValuationRanks.Valuations.spot) = -1 := by
    obtain _ | p := s
    exacts [⟨⟨2, Nat.prime_two⟩, -1, by simp [sizes, Maass.Reduction.ValuationRanks.Valuations.spot]⟩, ⟨p, 1, by simp [sizes, Maass.Reduction.ValuationRanks.Valuations.spot]⟩]
  have size {k t} (h : Exponent p τ k t) {e} (q : t = e * c) : HasSize matrices.rat (s.bind Maass.Reduction.ValuationRanks.Valuations.spot) (Scalars.val (h.act matrices.rat)) (-e) :=
    ⟨matrices.rat.bdl_graph _ h.admissible, _, by simp [q, mul_assoc, unit], matrices.rat.deg_graph _ h.admissible h.sizeLe⟩
  have k {v} (o : Over s v) : HasOrder v (matrices.rat.div (s.bind Maass.Reduction.ValuationRanks.Valuations.spot)) (ord (spot s) v) := by
    rw [← spot_eq]; exact hasOrder_toReal (spot_nonneg s) (ENNReal.toReal_pos_iff.1 o).2.ne
  have whole {j t v} (h : Exponent p τ j t) (o : Over s v) (q : t = 0 * c) : pol (val v) (Scalars.val (h.act matrices.rat)) ≤ 0 := by
    rw [pol_eq, sub_nonpos]
    exact le_of_ae_near (g := fun v => rk ((val v (Scalars.val (h.act matrices.rat)).graph).map .fst)) ((isOpen_over s).mem_nhds o)
      ((ae_rkAt_zero .fst (Scalars.val (h.act matrices.rat)).graph).mono fun w e o => by simpa [e] using ((size h q).rkAt (k o) o le_rfl).1 (by simp))
      continuous_const (by fun_prop)
  have e (t : ℝ) := exponent_floor (τ := τ) p (t * c)
  refine ⟨{ toFun t := (e t).act matrices.rat
            nonneg := spot_nonneg s
            ne_zero t := left_ne_zero_of_mul_eq_one ((e t).act_mul_neg _)
            bdl t := (size (e t) rfl).1
            mul_le o _ _ := by rw [div_eq_mul_inv, ← Exponent.act_neg, ← Exponent.act_add, ← Exponent.act_add]; exact whole _ o (by ring)
            le_mul o _ _ := by rw [div_eq_mul_inv, ← Exponent.act_add, ← Exponent.act_neg, ← Exponent.act_add]; exact whole _ o (by ring)
            order {v t a} o z := ?_ }, fun t => ?_⟩
  · have h := size (e t) rfl; have h' := size (e t).neg (neg_mul ..).symm
    rw [mul_comm]; split_ifs with l
    · exact ((h.rkAt (k o) o z).2 (by simpa)).antisymm (by simp)
    refine ((rkAt_le_card ..).trans (by simp)).antisymm (((h'.rkAt (k o) o z).1 (by simpa using l)).trans_eq ?_)
    rw [rkAt_eq _ _ _ h'.1, rkAt_eq _ _ _ h.1, show (Scalars.val ((e t).neg.act matrices.rat)).graph = (Scalars.val ((e t).act matrices.rat)).graph.relSymm from
      graph_inv (Units.map Scalars.val.toMonoidHom (.mkOfMulEqOne _ _ ((e t).act_mul_neg _))), relSymm, sheaf_comap _ h.1]
    congr 2; ext; rw [mem_map_fst, mem_map_snd]; simp [Lin.Sub.Rel]
  have h := matrices.entries_of_sizeLe (Z := Function.support (spot s).1) (Rat.castHom _) (e t).neg.admissible (e t).neg.sizeLe (x := fun i => (power p _ i () () : ℚ))
    (.of_forall fun _ => ⟨(), (), rfl⟩)
  refine ⟨_, h.mono_on le_rfl fun z m => ?_, (congrArg Scalars.val ((e t).act_neg _)).symm.trans (Frame.act_scalar _ (Rat.castHom _) (e t).neg.admissible (.of_forall fun _ => rfl)).symm⟩
  have (D : GaussianFoundations.Spot ℚ →₀ ℝ) : (matrices.rat.divisor D).1 z = D (s.bind Maass.Reduction.ValuationRanks.Valuations.spot) * (spot s).1 z := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E a b => rw [_root_.map_add, Finsupp.add_apply, add_mul, ← a, ← b]; rfl
    | single w r =>
      rw [show matrices.rat.divisor (.single w r) = r • matrices.rat.div w from Finsupp.linearCombination_single ..]; rw [spot_eq] at m ⊢
      change r * _ = _
      obtain rfl | ne := eq_or_ne w (s.bind Maass.Reduction.ValuationRanks.Valuations.spot); simp
      have : min ((matrices.rat.div w).1 z) ((matrices.rat.div _).1 z) = 0 := congrArg (·.1 z) (matrices.rat.div_inf ne)
      rw [Finsupp.single_eq_of_ne ne.symm]; exact (mul_eq_zero_of_right _ ((min_eq_iff.1 this).resolve_right (m ·.1)).1).trans (zero_mul _).symm
  exact ((this _).trans (congrArg (· * _) (by simp [mul_assoc, unit]))).le

def numbers (s) : Numbers (spot s) := (exists_numbers s).choose
def powers (o : Over s v) : Maass.Reduction.ValuationRanks.Valuations.Powers v := (numbers s).powers o

theorem scalar_smul (z : Scalars L) (u : L.Map Unit Unit) : z • u = Scalars.val z * u := by ext; simp [Maass.Reduction.ValuationRanks.Valuations.smul_def]

theorem r_act (o : Over s v) {M} (𝔉 : Frame matrices M) {a} (h : Entries (matrices.SizeAt (spot s) (-e • spot s)) a) : (powers o).r e (𝔉.act a) ≤ 0 := by
  obtain ⟨x, size, eq⟩ := (exists_numbers s).choose_spec e
  obtain ⟨E, le, size', -⟩ := Entries.exists_size (W := matrices) (Z := Function.support (spot s).1) (a := fun i => (x i • 1) * a i) (D := 0)
    ((GaussianVarieties.Pascal.entries_smul size).mul_of h (by simpa using M.poly) fun _ _ p q => (p.mul q).mono (le_of_eq (by module)))
  obtain ⟨_, value⟩ := (o.avoids le).value (𝔉.mor_act size')
  rw [𝔉.act_mul (GaussianVarieties.Pascal.entries_smul size.adm) h.adm, show _ = num matrices x from 𝔉.scalar_eq _ size.adm, ← eq, ← scalar_smul] at value
  exact value.pol_eq.le

theorem r_mul (o : Over s v) {a b : L.Map Unit Unit} {θ θ'} (h : (powers o).r e a ≤ θ) (k : (powers o).r e' b ≤ θ') (l : c ≤ e + e') : (powers o).r c (a * b) ≤ θ + θ' :=
  ((powers o).r_mono _ l).trans (((powers o).r_comp ..).trans (add_le_add h k))

theorem r_num (o : Over s v) (h : matrices.SizeAt (spot s) D x) (l : ∀ z, (spot s).1 z ≠ 0 → D.1 z ≤ -e * (spot s).1 z) : (powers o).r e (num matrices x) ≤ 0 :=
  r_act o _ (GaussianVarieties.Pascal.entries_smul (h.mono_on le_rfl l))

end Arakelov.Places
