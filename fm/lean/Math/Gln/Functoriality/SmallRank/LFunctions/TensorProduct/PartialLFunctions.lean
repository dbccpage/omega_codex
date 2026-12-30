import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.RamanujanFromBaseChange
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Sl
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction Ar
open BaseChangeAndInduction.SupportCharacterSeparation (ev ev_bind)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {k : Fld} [NumberField k] {n m : ℕ} {S : Finset (Pl k)}
def IsEntirePartialLFunction₄ (S : Finset (Pl k)) (t : Pl k → Multiset ℂ) (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re →
  HasProd (fun v : {v // v ∉ S} => (ev (t v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (L s)
theorem IsEntirePartialLFunction₄.uniq {t t' L L'} (h : IsEntirePartialLFunction₄ S t L) (h' : IsEntirePartialLFunction₄ S t' L') (e : ∀ v ∉ S, t v = t' v) : L = L' :=
  RankinSelbergTheory.C4.ext_lR h.1 h'.1 (ev_lR.2 ⟨1, fun s hs => (h.2 s hs).unique (by
    simpa only [fun v : {v // v ∉ S} => e v.1 v.2] using h'.2 s hs)⟩)
theorem IsEntirePartialLFunction₄.bind {ι : Type} (A : Multiset ι) {t : ι → Pl k → Multiset ℂ} {L : ι → ℂ → ℂ} (h : ∀ a ∈ A, IsEntirePartialLFunction₄ S (t a) (L a)) :
    IsEntirePartialLFunction₄ S (fun v => A.bind (t · v)) fun s => (A.map (L · s)).prod := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨by simp, fun s _ => by simp [ev]⟩
  | cons a A ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b m => h b (by simp [m])
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_bind]
    refine ⟨h1.1.mul h2.1, fun s hs => ?_⟩
    simpa only [ev, Multiset.map_add, Multiset.prod_add, mul_inv] using (h1.2 s hs).mul (h2.2 s hs)
theorem eul_ev (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) : RankinSelbergTheory.eul α β x = ev (tens (ms α) (ms β)) x := by
  simp only [tens, ev_bind, Multiset.map_map, Function.comp_def, RankinSelbergTheory.eul]; simp only [ev, Multiset.map_map]; rfl
theorem sat_on (I : In) (a : CF k) (h : ∀ v ∉ S, (a.f.loc v).Sph) : ∃ α, RankinSelbergTheory.Sat a.f S α := by
  have e : ∀ v, ∃ α : Fin a.rk → ℂ, v ∉ S → HeckeM (a.f.loc v) α := fun v => by
    by_cases s : v ∈ S
    · exact ⟨0, fun h => absurd s h⟩
    · obtain ⟨⟨α, x, -⟩, -⟩ := (I.glob k _ a.f v a.2).2.2.2.2.2.2.2.2.2.1 (h v s)
      exact ⟨α, fun _ => x⟩
  choose α hα using e
  exact ⟨α, hα⟩
theorem pair (I : In) {a b : CF k} (ua : a.f.Unitary) (ub : b.f.Unitary) (ne : a.rk ≠ b.rk) (sa : ∀ v ∉ S, (a.f.loc v).Sph)
    (sb : ∀ v ∉ S, (b.f.loc v).Sph) : ∃ L, IsEntirePartialLFunction₄ S (fun v => tens (sat (a.f.loc v)) (sat (b.f.loc v))) L ∧
    (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧ ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors a.f b.f P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f →
      ∀ s, f s * ∏ v ∈ S, evq v (P v) s = L s := by
  obtain ⟨α, hα⟩ := sat_on I a sa
  obtain ⟨β, hβ⟩ := sat_on I b sb
  obtain ⟨L, d, -, hL, nz⟩ := (I.part k _ _ a.f b.f S α β a.2 b.2 ua ub hα hβ).1 fun t ⟨h, _⟩ => ne h
  refine ⟨L, ⟨d, fun s hs => ?_⟩, nz, fun P Pd ε f J df ⟨x, hf⟩ => congrFun (RankinSelbergTheory.C4.ext_lR
    (df.mul (Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.G.differentiable_evalQPow (x := ptV k v) (P v))) d (ev_lR.2 ⟨max x 1, fun s hs => ?_⟩))⟩
  · convert hL s hs using 3 with v
    simp only []
    rw [eul_ev, sat_of_hecke (hα v.1 v.2), sat_of_hecke (hβ v.1 v.2)]
  · obtain ⟨y, hy, e⟩ := hf s ((le_max_left _ _).trans_lt hs)
    have s1 : 1 < s.re := (le_max_right _ _).trans_lt hs
    have h2 : HasProd ((fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) ∘ ((↑) : ((S : Set (Pl k))ᶜ : Set _) → Pl k)) (L s) := by
      refine (hL s s1).congr_fun fun v => ?_
      obtain ⟨g, gn, G, -⟩ := I.glob k _ a.f v.1 a.2
      obtain ⟨g', gn', -⟩ := I.glob k _ b.f v.1 b.2
      simp only [Function.comp]
      rw [(RankinSelbergTheory.le_unr a.2 b.2 g g' (hα v.1 v.2) (hβ v.1 v.2) G.1 G.2 gn gn' (J v.1)).1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]
    have := hy.unique ((S.hasProd _).mul_compl h2)
    have n0 : ∏ v ∈ S, evq v (P v) s ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ =>
      ((I.exp k _ a.f v a.2 ua).2.1 _ b.f _ _ _ b.2 ub (J v) s s1.le).1
    show f s * _ = _
    rw [e, this, Finset.prod_inv_distrib]
    simp only [Pi.one_apply, evq] at n0 ⊢
    field_simp
theorem ex_S {p : Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ S : Finset (Pl k), ∀ v ∉ S, p v :=
  have fin : {v | ¬ p v}.Finite := h
  ⟨fin.toFinset, fun v hv => by_contra fun c => hv (by simpa using c)⟩
def Van (a b : CF k) (s : ℂ) : Prop := ∃ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors a.f b.f P Pd ε ∧ Differentiable ℂ f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧ f s = 0
theorem not_van (I : In) {a b : CF k} (ua : a.f.Unitary) (ub : b.f.Unitary) (ne : a.rk ≠ b.rk) {s : ℂ} (hs : 1 ≤ s.re) :
    ¬ Van a b s := by
  rintro ⟨P, Pd, ε, f, J, d, l, z⟩
  obtain ⟨S, hS⟩ := ex_S ((sph_ev I {a}).and (sph_ev I {b}))
  obtain ⟨L, -, nz, h⟩ := pair I ua ub ne (fun v m => isobaric_spherical_singleton_iff.1 (hS v m).1) fun v m => isobaric_spherical_singleton_iff.1 (hS v m).2
  exact nz s hs (by rw [← h P Pd ε f J d l s, z, zero_mul])
theorem tens_bind {ι : Type} (A : Multiset ι) (f : ι → Multiset ℂ) (t) : tens (A.bind f) t = A.bind fun a => tens (f a) t :=
  Multiset.bind_assoc
theorem transfer (I : In) {A Y : Isob k} {b c : CF k} (uA : Unit A) (uY : Unit Y) (ub : b.f.Unitary) (uc : c.f.Unitary)
    (nA : ∀ a ∈ A, a.rk ≠ b.rk) (nY : ∀ y ∈ Y, y.rk ≠ c.rk)
    (h : ∀ᶠ v in cofinite, tens (satI A v) (sat (b.f.loc v)) = tens (satI Y v) (sat (c.f.loc v))) {s : ℂ} {a} (ha : a ∈ A)
    (z : Van a b s) : ∃ y ∈ Y, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors y.f c.f P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f →
      f s = 0 ∨ ∃ v, evq v (P v) s = 0 := by
  obtain ⟨S, hS⟩ := ex_S (h.and (((sph_ev I A).and (sph_ev I {b})).and ((sph_ev I Y).and (sph_ev I {c}))))
  choose! L hL using fun a (m : a ∈ A) => pair I (S := S) (uA a m) ub (nA a m) (fun v e => (hS v e).2.1.1 a m)
    fun v e => isobaric_spherical_singleton_iff.1 (hS v e).2.1.2
  choose! M hM using fun a (m : a ∈ Y) => pair I (S := S) (uY a m) uc (nY a m) (fun v e => (hS v e).2.2.1 a m)
    fun v e => isobaric_spherical_singleton_iff.1 (hS v e).2.2.2
  have e := congrFun ((IsEntirePartialLFunction₄.bind A fun a m => (hL a m).1).uniq (IsEntirePartialLFunction₄.bind Y fun a m => (hM a m).1) fun v e => by
    simpa only [satI, tens_bind] using (hS v e).1) s
  obtain ⟨P, Pd, ε, f, J, d, l, z⟩ := z
  have z1 : L a s = 0 := by rw [← (hL a ha).2.2 P Pd ε f J d l s, z, zero_mul]
  rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, z1⟩)] at e
  obtain ⟨y, hy, z2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e.symm)
  refine ⟨y, hy, fun P Pd ε f J d l => ?_⟩
  rw [← (hM y hy).2.2 P Pd ε f J d l s, mul_eq_zero, Finset.prod_eq_zero_iff] at z2
  exact z2.imp id fun ⟨v, _, e⟩ => ⟨v, e⟩
theorem isobaric_satake_twist_eventually_eq (I : In) (χ : Hecke k) (A : Isob k) :
    ∀ᶠ v in cofinite, satI (twI χ A) v = (satI A v).map (· * (χ.loc v (SymplecticTransfer.unif v) : ℂ)) := by
  filter_upwards [sph_ev I A, sph_ev I (twI χ A)] with v s s'
  simp only [satI, twI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a m => BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob a.f a.2 χ (s a m) (s' _ (Multiset.mem_map_of_mem _ m))
theorem tens_comm (s t : Multiset ℂ) : tens s t = tens t s := by
  rw [tens, tens, Multiset.bind_map_comm]
  simp only [mul_comm]
theorem tens_assoc (s t u : Multiset ℂ) : tens (tens s t) u = tens s (tens t u) := by
  simp only [tens, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_assoc]
theorem tens_map (s t : Multiset ℂ) (c : ℂ) : tens (s.map (· * c)) t = (tens s t).map (· * c) := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_right_comm]
end AutomorphicTensorProduct.Sl
