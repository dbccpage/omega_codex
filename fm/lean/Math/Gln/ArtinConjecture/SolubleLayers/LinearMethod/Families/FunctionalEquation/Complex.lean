import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactorTwist
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {K : IntermediateField ℚ Qb} [NumberField K] {π π' π₁ : Form} {v : QPlace} {χ ψ : GQ → ℂ_[p]} {S : Set QPlace} {per : ℤ → ℂ_[p]} {a u : ℂ_[p]}
open Complex Polynomial Pointwise

def hol : Submonoid (ℂ → ℂ) where
  carrier := {f | ∀ s, 1 - s ∈ slitPlane → DifferentiableAt ℂ f s}
  one_mem' _ _ := differentiableAt_const _
  mul_mem' a b s h := (a s h).mul (b s h)

theorem mem_hol {f : ℂ → ℂ} (h : Differentiable ℂ f) : f ∈ hol := fun s _ => h s

theorem prod_hol {I : Type} {s : Finset I} {f : I → ℂ → ℂ} (h : ∀ i ∈ s, f i ∈ hol) : (fun z => ∏ i ∈ s, f i z) ∈ hol :=
  Finset.prod_fn s f ▸ prod_mem h

theorem hol_eq {f g} (hf : f ∈ hol) (hg : g ∈ hol) {Z : Set ℂ} (c : Z.Countable) (e : ∀ᶠ s in comap re atTop, s ∉ Z → f s = g s) : f 0 = g 0 := by
  have an {f} (h : f ∈ hol) : AnalyticOnNhd ℂ (f ∘ (1 - ·)) slitPlane :=
    DifferentiableOn.analyticOnNhd (fun z m => ((h _ (by rwa [sub_sub_cancel])).comp z (by fun_prop)).differentiableWithinAt) isOpen_slitPlane
  obtain ⟨r, e⟩ := eventually_atTop.1 (eventually_comap.1 e)
  rw [← sub_self 1]
  have op : IsOpen {z : ℂ | r < (1 - z).re} := isOpen_lt continuous_const (by fun_prop)
  have m : ⟨-r, 1⟩ ∈ {z : ℂ | r < (1 - z).re} := by simp
  have := (((c.preimage (sub_right_injective (b := 1))).insert ⟨-r, 1⟩).dense_compl ℂ).open_subset_closure_inter op m
  refine (an hf).eqOn_of_preconnected_of_mem_closure (an hg) (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.2
    (z₀ := ⟨-r, 1⟩) (.inr one_ne_zero) (_root_.closure_mono ?_ this) one_mem_slitPlane
  exact fun z h => ⟨e _ (le_of_lt h.1) _ rfl (mt .inr h.2), mt .inl h.2⟩

theorem gamInf_hol {Φ} (ty : ArtinGalois.Z.IsType π.G Φ) (c : π.Critical Φ) : ArtinGalois.Z.gamInf π Φ ∈ hol := by
  classical
  have : Finite (GQ ⧸ π.G) := Subgroup.quotient_finite_of_isOpen _ π.K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (GQ ⧸ π.G)
  unfold ArtinGalois.Z.gamInf
  simp only [finprod_eq_prod_of_fintype, finprod_eq_if]
  refine prod_hol fun σ _ => ?_
  split_ifs with h
  swap; exact one_mem _
  refine hol.mul_mem (prod_hol fun k _ => mem_hol ((differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)).const_mul _))
    (prod_hol fun k hk s hs => .const_mul (.mul (.const_mul (.const_cpow (by fun_prop) (by simp)) _) ?_) _)
  refine (differentiableAt_Gamma _ fun m e => ?_).comp s (by fun_prop)
  have := mt (c _ k hk).1 ((ty.1 _).1 h)
  rw [sub_eq_iff_eq_add.1 e] at hs
  have : (m : ℝ) < k := by simpa [mem_slitPlane_iff] using hs
  norm_cast at this; omega

theorem diff_q (x : LocalCorrespondence.LF) : Differentiable ℂ fun s : ℂ => (x.q : ℂ) ^ (-s) := differentiable_neg.const_cpow (.inl (Z.Form.FC.q_ne x))

theorem finite_image_pl (h : Z.IsFinitePlaceSet π.G S) : (π.pl '' S).Finite := C.Zeta.finite_place_image (F := π.K) h.finite

variable (per π) in
def Per : ℂ_[p] := ∏ᶠ σ : GQ ⧸ π.G, ∏ k ∈ π.wt σ.out, per k

variable (B π S per a u) in
def Rel : Prop := ∃ F ∈ hol, ∃ e ∈ hol, Per π per * B.ι (F 0) = a ∧ B.ι (e 0) = u ∧ ∀ᶠ s in comap re atTop, ∀ Y,
  π.bracket S ∅ s = (∏ᶠ w ∈ π.pl '' S, π.gamma w s) * Y → F s = e s * ((∏ᶠ w ∈ π.pl '' {v | v.char = p}, π.gamma w s) * Y)

theorem rel_base (e : S = {v | v.char = p}) (b : π.IsBracket S ∅ (π.bracket S ∅)) : Rel B π S per (NormalizedLValue B per π S) 1 :=
  ⟨_, mem_hol b.1, 1, one_mem _, rfl, B.ι.map_one, .of_forall fun s Y h => by rw [h, e]; exact (one_mul _).symm⟩

theorem cyc_frob {G φ} (ne : v.char ≠ p) : Z.IsFrob G v φ → C.cyc p φ = ((v.char ^ Z.resDeg G v : ℕ) : ℂ_[p])⁻¹ := fun ⟨_, f, f1, f2⟩ => by
  have := Cheb.padicCyclotomicCharacter_inertia ne f2
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  refine eq_inv_of_mul_eq_one_left ?_
  simpa [C.Mix.MixedFunctionalEquation.cyc_eq, ← this, mul_pow] using congrArg (fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] a ^ Z.resDeg G v) (Cheb.padicCyclotomicCharacter_frobenius ne f1)

theorem hasWt_cyc {G : Subgroup GQ} (op : IsOpen (G : Set GQ)) : HasWt B G (C.cyc p) 1 := (C.isAlg_cyc (B := B.toZ)).res le_top op

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
