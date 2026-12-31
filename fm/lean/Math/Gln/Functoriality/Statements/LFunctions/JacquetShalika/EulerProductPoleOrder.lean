import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
import Gln.ForMathlib.Compatibility.Lemmas
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise Topology
noncomputable section
namespace TransferCuspidality
namespace EulerProductOrderOfPole
variable {F : Type} [Field F] [NumberField F]

theorem eulerPolynomial_add₂ (a b : Multiset ℂ) (X : ℂ) : inverseEulerFactor (a + b) X = inverseEulerFactor a X * inverseEulerFactor b X := by
  simp [inverseEulerFactor, Multiset.map_add, Multiset.prod_add]

theorem euler_unique {P : Pl F → ℂ → ℂ} {S : Finset (Pl F)} {x x' : ℝ} {L L' : ℂ → ℂ}
    (h : Euler P S x L) (h' : Euler P S x' L') {s : ℂ} (hs : x < s.re) (hs' : x' < s.re) : L s = L' s :=
  (h s hs).unique (h' s hs')

theorem order_unique {x : Fam F} {S : Finset (Pl F)} {L L' : ℂ → ℂ} (h : IsPartialLFunctionOfSatakeFamily x S L) (h' : IsPartialLFunctionOfSatakeFamily x S L') (s : ℂ) :
    meromorphicOrderAt L s = meromorphicOrderAt L' s := by
  obtain ⟨hm, a, ha⟩ := h
  obtain ⟨hm', a', ha'⟩ := h'
  have hd : Meromorphic (L - L') := fun z => (hm z).sub (hm' z)
  have hc : ∀ᶠ z in 𝓝[≠] (((max a a' + 1 : ℝ) : ℂ)), (L - L') z = 0 := by
    have hU : {z : ℂ | max a a' < z.re} ∈ 𝓝 (((max a a' + 1 : ℝ) : ℂ)) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        show max a a' < (((max a a' + 1 : ℝ) : ℂ)).re
        rw [Complex.ofReal_re]
        linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with z hz
    have hz' : max a a' < z.re := hz
    simp [euler_unique ha ha' (lt_of_le_of_lt (le_max_left _ _) hz') (lt_of_le_of_lt (le_max_right _ _) hz')]
  have h0 : meromorphicOrderAt (L - L') (((max a a' + 1 : ℝ) : ℂ)) = ⊤ := meromorphicOrderAt_eq_top_iff.2 hc
  have hall : meromorphicOrderAt (L - L') s = ⊤ := by
    by_contra hne
    exact hd.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨s, hne⟩ _ h0
  refine meromorphicOrderAt_congr ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 hall] with z hz
  exact sub_eq_zero.1 hz

theorem isPartialLFunction_add {x y : Fam F} {S : Finset (Pl F)} {L L' : ℂ → ℂ} (h : IsPartialLFunctionOfSatakeFamily x S L) (h' : IsPartialLFunctionOfSatakeFamily y S L') :
    IsPartialLFunctionOfSatakeFamily (x + y) S (L * L') := by
  obtain ⟨hm, a, ha⟩ := h
  obtain ⟨hm', a', ha'⟩ := h'
  refine ⟨fun z => (hm z).mul (hm' z), max a a', fun s hs => ?_⟩
  have := (ha s (lt_of_le_of_lt (le_max_left _ _) hs)).mul (ha' s (lt_of_le_of_lt (le_max_right _ _) hs))
  convert this using 1
  · funext v
    simp only [Pi.add_apply, eulerPolynomial_add₂, mul_inv]

theorem isPartialLFunction_congr {x y : Fam F} {S : Finset (Pl F)} {L : ℂ → ℂ} (e : ∀ v ∉ S, x v = y v) (h : IsPartialLFunctionOfSatakeFamily x S L) :
    IsPartialLFunctionOfSatakeFamily y S L := by
  obtain ⟨hm, a, ha⟩ := h
  refine ⟨hm, a, fun s hs => ?_⟩
  have := ha s hs
  convert this using 1
  funext v
  beta_reduce
  rw [e v.1 v.2]

theorem pole_unique {x : Fam F} {m m' : ℕ} (h : Pole x m) (h' : Pole x m') : m = m' := by
  obtain ⟨S, ⟨L, hL, h1, -⟩, ⟨L', hL', h1', -⟩⟩ := (h.and h').exists
  have e := order_unique hL hL' 1
  rw [h1, h1'] at e
  have e' : (-(m : ℤ)) = -(m' : ℤ) := WithTop.coe_injective e
  omega

theorem pole_iso {x y : Fam F} {m : ℕ} (e : Iso x y) (h : Pole x m) : Pole y m := by
  have hfin := Filter.eventually_cofinite.1 e
  filter_upwards [h, eventually_ge_atTop hfin.toFinset] with S hS hT
  obtain ⟨L, hL, h1, h2⟩ := hS
  refine ⟨L, isPartialLFunction_congr (fun v hv => ?_) hL, h1, h2⟩
  by_contra hne
  exact hv (hT (by simpa using hne))

theorem pole_add {x y : Fam F} {m m' : ℕ} (h : Pole x m) (h' : Pole y m') : Pole (x + y) (m + m') := by
  filter_upwards [h, h'] with S hS hS'
  obtain ⟨L, hL, h1, h2⟩ := hS
  obtain ⟨L', hL', h1', h2'⟩ := hS'
  refine ⟨L * L', isPartialLFunction_add hL hL', ?_, fun s hs => ?_⟩
  · rw [meromorphicOrderAt_mul (hL.1 1) (hL'.1 1), h1, h1', ← WithTop.coe_add]
    congr 1
    push_cast
    ring
  · rw [meromorphicOrderAt_mul (hL.1 s) (hL'.1 s)]
    exact add_nonneg (h2 s hs) (h2' s hs)

theorem pole_zero : Pole (0 : Fam F) 0 := by
  have ho : ∀ z : ℂ, meromorphicOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 := fun z => by
    simp [meromorphicOrderAt_const]
  refine Eventually.of_forall fun S => ⟨fun _ => 1, ⟨fun z => analyticAt_const.meromorphicAt, 0, fun s _ => ?_⟩, ?_, fun s _ => ?_⟩
  · convert hasProd_one using 1
    funext v
    simp [inverseEulerFactor]
  · rw [ho]
    simp
  · rw [ho]

theorem poleOrder_eq_of_pole {x : Fam F} {m : ℕ} (h : Pole x m) : pord x = m := by
  have hx : ∃ m, Pole x m := ⟨m, h⟩
  unfold pord
  rw [dif_pos hx]
  exact pole_unique hx.choose_spec h

theorem poleOrder_eq_of_iso {x y : Fam F} (e : Iso x y) : pord x = pord y := by
  by_cases hx : ∃ m, Pole x m
  · obtain ⟨m, hm⟩ := hx
    rw [poleOrder_eq_of_pole hm, poleOrder_eq_of_pole (pole_iso e hm)]
  · have hy : ¬ ∃ m, Pole y m := fun ⟨m, hm⟩ => hx ⟨m, pole_iso (e.mono fun _ h => h.symm) hm⟩
    unfold pord
    rw [dif_neg hx, dif_neg hy]

end EulerProductOrderOfPole

theorem poleOrderCalculus_holds : PoleOrderCalculus := fun _ _ _ =>
  ⟨fun _ _ _ => EulerProductOrderOfPole.pole_unique, fun _ _ _ => EulerProductOrderOfPole.pole_iso, fun _ _ _ _ => EulerProductOrderOfPole.pole_add, EulerProductOrderOfPole.pole_zero,
    fun _ _ => EulerProductOrderOfPole.poleOrder_eq_of_pole, fun _ _ => EulerProductOrderOfPole.poleOrder_eq_of_iso⟩

end TransferCuspidality
