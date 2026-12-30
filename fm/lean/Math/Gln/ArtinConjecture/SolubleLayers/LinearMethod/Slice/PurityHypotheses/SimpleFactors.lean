import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.PurityHypotheses.SlopeConic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.InductiveStep
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BaseField
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.ProductFormula
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Unfolding
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SlicePurityHypotheses
open Function Charts Filter
open G (Spec deg Distinct)
open G.PlaceDescent (mem_prime_symm mem_prime_trans mem_prime_of_le smul_mem_prime)
open G.Can (BundledLayer)
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O ι κ σ : Type} [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe} {W : ι → PlaceAboveAuxiliaryPrime D} {W' : κ → PlaceAboveAuxiliaryPrime D} {π : κ → ι} {B L N : BundledLayer D.toR} {y : Gen X}

lemma galois (le : L.U ≤ B.U) : IsGaloisExt B.U.toSubgroup L.U := ⟨le, fun g h => L.is.conj_mem g (D.mem_Kc.2 (.inl (B.le_K h)))⟩
lemma deg_placeAboveAuxiliaryPrime (L : BundledLayer D.toR) (z : PlaceAboveAuxiliaryPrime D) : deg D.K L.U z.w = deg D.K L.U z.1.w := G.PlaceDescent.deg_prime (galois (B := .K _) L.le_K) (smul_mem_prime z.2.2 _)
lemma deg_mul (le : L.U ≤ B.U) (z : PlaceAboveAuxiliaryPrime D) : deg D.K L.U z.1.w = deg D.K B.U z.1.w * deg B.U L.U z.w := by
  rw [← deg_placeAboveAuxiliaryPrime, ← deg_placeAboveAuxiliaryPrime, G.Artin.deg_tower B.le_K le]
lemma surj {U U'} (o : Above U U' W W' π) (le : U' ≤ U) : Surjective π := fun i =>
  (o.surj i _ ⟨1, one_mem _, one_smul ..⟩).imp fun a h => o.lower _ _ (mem_prime_trans (mem_prime_of_le le h) (o.mem a))

lemma factor (o : Above B.U N.U W W' π) (le : L.U ≤ B.U) (le' : N.U ≤ L.U) :
    ∃ (n : ℕ) (V : Fin n → PlaceAboveAuxiliaryPrime D), ∃ α, ∃ β, Above B.U L.U W V α ∧ Above L.U N.U V W' β ∧ π = α ∘ β := by
  obtain ⟨n, V, α, v⟩ := exists_above (L := .of B) (L' := .of L) le o.lower
  choose β m using fun a => v.surj _ _ (o.mem a)
  obtain rfl : π = α ∘ β := funext fun a => o.lower _ _ (mem_prime_trans (mem_prime_symm (mem_prime_trans (mem_prime_of_le le (m a)) (v.mem _))) (o.mem a))
  exact ⟨n, V, α, β, v, ⟨⟨v.upper, o.upper, m, fun i x h => o.surj _ x (mem_prime_trans (mem_prime_of_le le h) (v.mem i))⟩, fun a => (o.fst a).trans (v.fst _).symm⟩, rfl⟩

variable (M Q y N) in
structure Ok : Prop where
  laws : M.Laws
  reg : M.Reg y.x
  thru : y.x.Thru Q
  top : (⊤ : D.Layer).Splits Q
  unram : UnramOutside D.K N.U y.x.T.S

variable (D) in
abbrev layerOmega : BundledLayer D.toR := ⟨D.Kω, G.step_Kω.1⟩

namespace Ok
variable (k : Ok M Q N y)
include k
lemma mono (le : N.U ≤ L.U) : Ok M Q L y := { k with unram := fun w hw _ h => le (k.unram w hw h) }
lemma atK (b) : At b .K y.x 1 (lnK Q) := at_K (L := layerOmega D) ⟨k.top.1, k.top.2⟩ k.thru b
lemma atN (d : Distinct N.U fun i => (W i).w) (m : ∀ i, (W i).1 ∈ Q) : At false (.of N) y.x 1 W :=
  ⟨nofun, k.unram, (at_L (L := N) (Q := ∅) ⟨by simp, by simp⟩ (fun _ h => by simp at h) k.unram).fin, fun i => k.thru _ (m i), d⟩
lemma one {b F η} (h : At b F y.x η W) (t) : M.A t b F y.x η W ∅ = 1 := k.laws.A_empty y.near h t (k.laws.isUnit k.reg t h)
lemma map {b F} (h : At b F y.x 1 W) (t) : M.A t b F (y.x.map y.V.inc) 1 W = y.V.inc ∘ M.A t b F y.x 1 W :=
  k.laws.A_map y.near h t (k.laws.isUnit k.reg t h) y.V.inc fun _ _ => rfl
end Ok

set_option maxHeartbeats 600000 in
theorem eventually_simple (hM : M.Laws) (am : M.Ample) (s : (⊤ : D.Layer).Splits Q) {i j : Q} (ne : i ≠ j) {U} (is : G.IsLayer D.toR U) :
    ∀ (h : G.IsLayer D.toR U) (κ : Type) [Fintype κ] [DecidableEq κ] (W : κ → PlaceAboveAuxiliaryPrime D) π, Above D.K U (lnK Q) W π → ∀ᶠ y : Gen X in big X, y.x.Thru Q →
      letI a := y.V.inc ∘ M.BaseFieldPolynomials false y.x Q true
      a ∅ = 1 → a {i, j} ≠ a {i} * a {j} → ∃ P, Off a i j P ∧ ∀ u : Q → y.Ω,
        G.ev (y.V.inc ∘ M.A true false (.of ⟨U, h⟩) y.x 1 W) (fun a => u (π a) / deg D.K U (π a).1.w) = G.ev a u * P.eval u := by
  apply G.IsLayer.induction (L := D.K) (.inl rfl) is (BundledLayer.le_K ⟨U, is⟩)
  · intro h κ _ _ W π o
    filter_upwards [hM.eventually_reg am] with y r th _ _
    have k : Ok M Q ⟨_, h⟩ y := ⟨hM, r, th, s, fun _ _ _ h => h.2⟩
    have inj : Injective π := fun a b e => o.upper _ _ (mem_prime_trans (o.mem b) (e ▸ mem_prime_symm (o.mem a)))
    refine ⟨1, by simp [Off], fun u => ?_⟩
    rw [← hM.A_congr y.near (k.atN o.upper fun a => o.fst a ▸ (π a).2) true (η' := 1) (W' := lnK Q ∘ π) (fun _ _ => rfl)
      fun a => ⟨(o.fst a).symm, mem_prime_symm (o.mem a)⟩, ← G.ev_part inj _ fun i n => (n (surj o le_rfl i)).elim]
    simp only [fun v : Place p => (G.PlaceDescent.deg_eq_one (L := D.K) (L' := D.K) (v := v)).2 inf_le_right, Nat.cast_one, div_one, map_one, mul_one]
    exact congrArg (fun a => G.ev (y.V.inc ∘ a) _) (hM.A_comp y.near (k.atK false) true inj)
  intro B L hB _ _ le st ih hL κ _ _ W π o
  obtain ⟨n, V, α, β, v, w, rfl⟩ := factor (B := .K _) (L := ⟨B, hB⟩) (N := ⟨L, hL⟩) o le st.galois.le
  filter_upwards [ih hB _ V α v, hM.eventually_step am (B := ⟨B, hB⟩) (L := ⟨L, hL⟩) st s w (fun a => v.fst a ▸ (α a).2) true] with y ih step th one cp
  obtain ⟨P, P0, hP⟩ := ih th one cp
  obtain ⟨m, b, b1, e, ⟨O, rat, mem, no⟩, -⟩ := step th
  refine ⟨P * ∏ s, scaled (b s) α fun a => (deg D.K B (α a).1.w : y.Ω)⁻¹, ?_, fun u => ?_⟩
  · filter_upwards [P0, eventually_all.2 fun s => off_scaled one ne cp (no _ (Finset.card_pair ne)) (b1 s) (mem s) α fun a => rat (deg D.K B (α a).1.w)] with x f g y z
    rw [map_mul, _root_.map_prod]; exact mul_ne_zero (f y z) (Finset.prod_ne_zero_iff.2 fun s _ => g s y z)
  simp only [map_mul, _root_.map_prod, eval_scaled, ← div_eq_mul_inv]
  refine (e fun a => u (α a) / deg D.K L (α a).1.w).trans ?_
  have d (a) : deg B L (V a).w * (u (α a) / deg D.K L (α a).1.w) = u (α a) / deg D.K B (α a).1.w := by
    have := Nat.cast_ne_zero (R := y.Ω).2 (G.CharacterDominance.deg_ne_zero B L (V a).w)
    rw [← show (V a).1 = (α a).1 from v.fst a, deg_mul (B := ⟨B, hB⟩) (L := ⟨L, hL⟩) st.galois.le]; push_cast; field_simp
  simp only [d]; rw [hP, mul_assoc]
end ArtinSoluble.L.SliceTheory.SlicePurityHypotheses
