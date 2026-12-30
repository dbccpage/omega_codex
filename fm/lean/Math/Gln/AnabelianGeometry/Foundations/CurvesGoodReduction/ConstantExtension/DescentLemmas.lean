import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DescentOfClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace V

open B

section DescA

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_pos₇ {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.mpr (Voc_unif_ne_zero V ht)

theorem CPDesc_zpow_le {V : HPlace k F} {t : F} (ht : IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₇ ht) ht.1

theorem CPDesc_zpow_inj {V : HPlace k F} {t : F} (ht : IsUnif V t) {m n : ℤ}
    (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n :=
  zpow_right_injective₀ (valuation_uniformizer_pos₇ ht) (ne_of_lt ht.1) h

theorem CPDesc_div_unique (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {D E : HDiv k F}
    (hD : IsDivOf k F f D) (hE : IsDivOf k F f E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact CPDesc_zpow_inj ht ((hD V t ht).symm.trans (hE V t ht))

theorem CPDesc_div_mul {f g : F} {D E : HDiv k F} (hD : IsDivOf k F f D)
    (hE : IsDivOf k F g E) : IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem CPDesc_div_inv {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) :
    IsDivOf k F f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

theorem CPDesc_val_const (V : HPlace k F) (c : k) (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.1.valuation (algebraMap k F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2)

theorem CPDesc_div_const (c : k) (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 := by
  intro V t ht
  rw [Finsupp.zero_apply, zpow_zero]
  exact CPDesc_val_const V c hc

theorem CPDesc_div_one : IsDivOf k F (1 : F) 0 := by
  have h := CPDesc_div_const (F := F) (1 : k) one_ne_zero
  rwa [map_one] at h

theorem CPDesc_div_push (s : ConstantPreservingAut₃ k F) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) :
    IsDivOf k F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)

theorem inL_of_isDivOf_of_neg_le₄ {f : F} {D E : HDiv k F} (hE : IsDivOf k F f E)
    (h : ∀ V, -(D V) ≤ E V) : InL D f := by
  intro V t ht
  rw [hE V t ht, CPDesc_zpow_le ht]
  exact h V

theorem neg_le_of_isDivOf_of_inL (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {D E : HDiv k F}
    (hE : IsDivOf k F f E) (hf : InL D f) (V : HPlace k F) : -(D V) ≤ E V := by
  obtain ⟨t, ht⟩ := hU V
  have h := hf V t ht
  rwa [hE V t ht, CPDesc_zpow_le ht] at h

theorem inL_of_mem_riemannRochSpace₅ {D : HDiv k F} {f : F} (hf : f ∈ LSp D) : InL D f := by
  induction hf using Submodule.span_induction with
  | mem x h => exact h
  | zero =>
    intro V t ht
    rw [map_zero]
    exact zero_le
  | add x y _ _ hx hy =>
    intro V t ht
    exact (Valuation.map_add _ _ _).trans (max_le (hx V t ht) (hy V t ht))
  | smul a x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have h1 : V.1.valuation (algebraMap k F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
    exact (mul_le_of_le_one_left' h1).trans (hx V t ht)

theorem exists_eq_const_of_isDivOf_zero (hL : Module.finrank k (LSp (0 : HDiv k F)) = 1) {f : F}
    (hf : IsDivOf k F f 0) : ∃ c : k, f = algebraMap k F c := by
  have hmem : f ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (inL_of_isDivOf_of_neg_le₄ hf (fun V => by simp))
  have h1mem : (1 : F) ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (inL_of_isDivOf_of_neg_le₄ CPDesc_div_one (fun V => by simp))
  have hnz : (⟨1, h1mem⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).mp hL ⟨f, hmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul, Algebra.smul_def, mul_one] at this
  exact this.symm

theorem functionFieldAut_ext₂ {s r : ConstantPreservingAut₃ k F} (h : s.σ = r.σ) : s = r := by
  cases s; cases r; cases h; rfl

def CPDesc_comp (x y : ConstantPreservingAut₃ k F) : ConstantPreservingAut₃ k F :=
  ⟨y.σ.trans x.σ, fun c => by
      obtain ⟨c1, h1⟩ := y.keep c
      obtain ⟨c2, h2⟩ := x.keep c1
      exact ⟨c2, by simp only [RingEquiv.trans_apply, h1, h2]⟩,
    fun c => by
      obtain ⟨c1, h1⟩ := x.keep_symm c
      obtain ⟨c2, h2⟩ := y.keep_symm c1
      exact ⟨c2, by rw [RingEquiv.symm_trans_apply, h1, h2]⟩⟩

theorem CPDesc_comp_apply (x y : ConstantPreservingAut₃ k F) (f : F) :
    (CPDesc_comp x y).σ f = x.σ (y.σ f) := rfl

def CPDesc_id : ConstantPreservingAut₃ k F := ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem CPDesc_comp_inv (s : ConstantPreservingAut₃ k F) : CPDesc_comp s s.inv = CPDesc_id :=
  functionFieldAut_ext₂ (by ext f; simp [CPDesc_comp, CPDesc_id, ConstantPreservingAut₃.inv])

theorem CPDesc_inv_comp (s : ConstantPreservingAut₃ k F) : CPDesc_comp s.inv s = CPDesc_id :=
  functionFieldAut_ext₂ (by ext f; simp [CPDesc_comp, CPDesc_id, ConstantPreservingAut₃.inv])

theorem CPDesc_comp_assoc (x y z : ConstantPreservingAut₃ k F) :
    CPDesc_comp (CPDesc_comp x y) z = CPDesc_comp x (CPDesc_comp y z) :=
  functionFieldAut_ext₂ (by ext f; rfl)

theorem CPDesc_comp_id (x : ConstantPreservingAut₃ k F) : CPDesc_comp x CPDesc_id = x :=
  functionFieldAut_ext₂ (by ext f; rfl)

noncomputable def CPDesc_tau (s : ConstantPreservingAut₃ k F) (c : k) : k := (s.keep c).choose

theorem CPDesc_tau_spec (s : ConstantPreservingAut₃ k F) (c : k) :
    s.σ (algebraMap k F c) = algebraMap k F (CPDesc_tau s c) := (s.keep c).choose_spec

theorem CPDesc_tau_eq {s : ConstantPreservingAut₃ k F} {c d : k}
    (h : s.σ (algebraMap k F c) = algebraMap k F d) : CPDesc_tau s c = d :=
  (algebraMap k F).injective ((CPDesc_tau_spec s c).symm.trans h)

noncomputable def CPDesc_tauHom (s : ConstantPreservingAut₃ k F) : k →+* k where
  toFun := CPDesc_tau s
  map_one' := CPDesc_tau_eq (by simp)
  map_mul' a b := CPDesc_tau_eq (by simp only [map_mul, CPDesc_tau_spec])
  map_zero' := CPDesc_tau_eq (by simp)
  map_add' a b := CPDesc_tau_eq (by simp only [map_add, CPDesc_tau_spec])

theorem CPDesc_tauHom_apply (s : ConstantPreservingAut₃ k F) (c : k) : CPDesc_tauHom s c = CPDesc_tau s c := rfl

theorem CPDesc_tau_comp (x y : ConstantPreservingAut₃ k F) (c : k) :
    CPDesc_tau (CPDesc_comp x y) c = CPDesc_tau x (CPDesc_tau y c) :=
  CPDesc_tau_eq (by rw [CPDesc_comp_apply, CPDesc_tau_spec, CPDesc_tau_spec])

theorem CPDesc_tau_id (c : k) : CPDesc_tau (CPDesc_id (k := k) (F := F)) c = c :=
  CPDesc_tau_eq rfl

theorem CPDesc_tau_injective (s : ConstantPreservingAut₃ k F) : Function.Injective (CPDesc_tau s) :=
  (CPDesc_tauHom s).injective

theorem CPDesc_push_comp (x y : ConstantPreservingAut₃ k F) (V : HPlace k F) :
    HPlace.push (CPDesc_comp x y) V = HPlace.push x (HPlace.push y V) := by
  apply Subtype.ext
  ext f
  simp [HPlace.push, CPDesc_comp, ValuationSubring.mem_comap]

theorem CPDesc_push_id (V : HPlace k F) : HPlace.push (CPDesc_id (k := k) (F := F)) V = V := by
  apply Subtype.ext
  ext f
  simp [HPlace.push, CPDesc_id, ValuationSubring.mem_comap]

theorem CPDesc_dpush_comp (x y : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push (CPDesc_comp x y) D = HDiv.push x (HDiv.push y D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1

theorem CPDesc_dpush_id (D : HDiv k F) : HDiv.push (CPDesc_id (k := k) (F := F)) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : HPlace.push (CPDesc_id (k := k) (F := F)) = id := funext CPDesc_push_id
  rw [this, Finsupp.mapDomain_id]

end DescA

section DescB

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def CPDesc_Lead (P : HPlace k F) (t : F) (g : F) (c : k) : Prop :=
  c ≠ 0 ∧ ∃ n : ℤ, P.1.valuation (g * t ^ n - algebraMap k F c) < 1

theorem CPDesc_residue (P : HPlace k F) (hP : P.deg = 1) (u : F) (hu : P.1.valuation u ≤ 1) :
    ∃ c : k, P.1.valuation (u - algebraMap k F c) < 1 := by
  have hP' : Module.finrank k (P.ring ⧸ (P.max).comap P.ring.subtype) = 1 := hP
  let one : P.ring := ⟨1, P.1.one_mem⟩
  let uu : P.ring := ⟨u, (P.1.valuation_le_one_iff u).1 hu⟩
  have hnz : (Submodule.Quotient.mk one : P.ring ⧸ (P.max).comap P.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change ¬ P.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).mp hP' (Submodule.Quotient.mk uu)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  change P.1.valuation (c • (1 : F) - u) < 1 at hc
  refine ⟨c, ?_⟩
  rw [Valuation.map_sub_swap, Algebra.algebraMap_eq_smul_one]
  exact hc

theorem CPDesc_lead_val {P : HPlace k F} {t g : F} {c : k} {n : ℤ} (hc : c ≠ 0)
    (h : P.1.valuation (g * t ^ n - algebraMap k F c) < 1) :
    P.1.valuation (g * t ^ n) = 1 := by
  rw [← CPDesc_val_const P c hc]
  apply Valuation.map_eq_of_sub_lt
  rwa [CPDesc_val_const P c hc]

theorem CPDesc_lead_unique {P : HPlace k F} {t : F} (ht : IsUnif P t) {g : F} {c c' : k}
    (h : CPDesc_Lead P t g c) (h' : CPDesc_Lead P t g c') : c = c' := by
  obtain ⟨hc, n, hn⟩ := h
  obtain ⟨hc', n', hn'⟩ := h'
  have e1 := CPDesc_lead_val hc hn
  have e2 := CPDesc_lead_val hc' hn'
  rw [map_mul, map_zpow₀] at e1 e2
  have hg : P.1.valuation g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e1; exact zero_ne_one e1
  have hnn : n = n' := by
    apply CPDesc_zpow_inj ht
    have := e1.trans e2.symm
    exact mul_left_cancel₀ hg this
  subst hnn
  by_contra hne
  have hsub : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have h3 : P.1.valuation (algebraMap k F (c - c')) < 1 := by
    have : algebraMap k F (c - c') =
        (g * t ^ n - algebraMap k F c') - (g * t ^ n - algebraMap k F c) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn' hn)
  rw [CPDesc_val_const P _ hsub] at h3
  exact lt_irrefl _ h3

theorem CPDesc_lead_mul {P : HPlace k F} {t : F} (ht : IsUnif P t) {g h : F} {c d : k}
    (hg : CPDesc_Lead P t g c) (hh : CPDesc_Lead P t h d) : CPDesc_Lead P t (g * h) (c * d) := by
  obtain ⟨hc, n, hn⟩ := hg
  obtain ⟨hd, m, hm⟩ := hh
  refine ⟨mul_ne_zero hc hd, n + m, ?_⟩
  have ht0 : t ≠ 0 := by
    intro h0; apply Voc_unif_ne_zero P ht; rw [h0, map_zero]
  have e : g * h * t ^ (n + m) - algebraMap k F (c * d) =
      (g * t ^ n) * (h * t ^ m - algebraMap k F d) +
        algebraMap k F d * (g * t ^ n - algebraMap k F c) := by
    rw [zpow_add₀ ht0, map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, CPDesc_lead_val hc hn, one_mul]; exact hm
  · rw [map_mul, CPDesc_val_const P d hd, one_mul]; exact hn

theorem CPDesc_lead_const (P : HPlace k F) (t : F) (c : k) (hc : c ≠ 0) :
    CPDesc_Lead P t (algebraMap k F c) c :=
  ⟨hc, 0, by simp⟩

theorem CPDesc_lead_push {P : HPlace k F} {t : F} (s : ConstantPreservingAut₃ k F) (hsP : HPlace.push s P = P)
    (hst : s.σ t = t) {g : F} {c : k} (h : CPDesc_Lead P t g c) :
    CPDesc_Lead P t (s.σ g) (CPDesc_tau s c) := by
  obtain ⟨hc, n, hn⟩ := h
  refine ⟨fun h0 => hc (CPDesc_tau_injective s (h0.trans (CPDesc_tauHom s).map_zero.symm)), n, ?_⟩
  have e : s.σ g * t ^ n - algebraMap k F (CPDesc_tau s c) =
      s.σ (g * t ^ n - algebraMap k F c) := by
    rw [map_sub, map_mul, map_zpow₀, hst, CPDesc_tau_spec]
  rw [e]
  have key := HPlace.push_lt_iff s P (s.σ (g * t ^ n - algebraMap k F c)) 1
  rw [hsP] at key
  rw [← map_one P.1.valuation]
  apply key.2
  simpa using hn

theorem CPDesc_lead_exists {P : HPlace k F} (hP : P.deg = 1) {t : F} (ht : IsUnif P t)
    {g : F} {D : HDiv k F} (hD : IsDivOf k F g D) : ∃ c : k, CPDesc_Lead P t g c := by
  have ht0 : P.1.valuation t ≠ 0 := Voc_unif_ne_zero P ht
  have hv : P.1.valuation (g * t ^ (-(D P))) = 1 := by
    rw [map_mul, map_zpow₀, hD P t ht, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero]
  obtain ⟨c, hc⟩ := CPDesc_residue P hP _ hv.le
  refine ⟨c, ?_, -(D P), hc⟩
  intro h0
  rw [h0, map_zero, sub_zero, hv] at hc
  exact lt_irrefl _ hc

end DescB

section DescC

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem CPDesc_deg_single (Q : HPlace k F) (n : ℤ) (hQ : Q.deg = 1) :
    HDiv.deg (Finsupp.single Q n) = n := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hQ]
  simp

theorem CPDesc_pole (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hDiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hL : Module.finrank k (LSp (0 : HDiv k F)) = 1) {g : ℕ} (hG : IsGenus k F g)
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (Q : HPlace k F) :
    ∃ (h : F) (E : HDiv k F), h ≠ 0 ∧ IsDivOf k F h E ∧ E Q < 0 ∧ ∀ V, V ≠ Q → 0 ≤ E V := by
  set D : HDiv k F := Finsupp.single Q ((g : ℤ) + 1) with hDdef
  obtain ⟨hfd, hge⟩ := hG.1 D
  obtain ⟨hfd0, -⟩ := hG.1 0
  rw [CPDesc_deg_single Q _ (hdeg Q)] at hge
  have hnle : ¬ LSp D ≤ LSp (0 : HDiv k F) := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [hL] at this
    omega
  obtain ⟨h, hhD, hh0⟩ := SetLike.not_le_iff_exists.mp hnle
  have hne : h ≠ 0 := by
    rintro rfl; exact hh0 (Submodule.zero_mem _)
  obtain ⟨E, hE⟩ := hDiv h hne
  have hb := neg_le_of_isDivOf_of_inL hU hE (inL_of_mem_riemannRochSpace₅ hhD)
  refine ⟨h, E, hne, hE, ?_, fun V hV => ?_⟩
  · by_contra hQ
    replace hQ := not_lt.mp hQ
    apply hh0
    apply Submodule.subset_span
    apply inL_of_isDivOf_of_neg_le₄ hE
    intro V
    by_cases hV : V = Q
    · subst hV; simpa using hQ
    · have := hb V
      simpa [hDdef, Finsupp.single_apply, hV, Ne.symm hV] using this
  · have := hb V
    simpa [hDdef, Finsupp.single_apply, hV, Ne.symm hV] using this

theorem CPDesc_fix_place (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {h : F} {E : HDiv k F}
    {Q : HPlace k F} (hE : IsDivOf k F h E) (hQ : E Q < 0) (hV : ∀ V, V ≠ Q → 0 ≤ E V)
    (s : ConstantPreservingAut₃ k F) (hs : s.σ h = h) : HPlace.push s Q = Q := by
  have h1 := CPDesc_div_push s hE
  rw [hs] at h1
  have h2 := CPDesc_div_unique hU h1 hE
  have h3 := HDiv.push_apply s E Q
  rw [h2] at h3
  by_contra hne
  have := hV _ hne
  omega

theorem CPDesc_fix_div (s : ConstantPreservingAut₃ k F) (D : HDiv k F)
    (h : ∀ Q ∈ D.support, HPlace.push s Q = Q) : HDiv.push s D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.mapDomain_congr (g := id) h, Finsupp.mapDomain_id]

end DescC

section DescD

variable {K k F₀ F : Type u} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
  [Algebra k F] [Algebra F₀ F] [Algebra K F₀] [Algebra K F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F]

theorem CPDesc_tau_K (s : ConstantPreservingAut₃ k F) (hs : GaloisFixesBaseFunctionField₂ (F₀ := F₀) s) (b : K) :
    CPDesc_tau s (algebraMap K k b) = algebraMap K k b := by
  apply CPDesc_tau_eq
  rw [← IsScalarTower.algebraMap_apply K k F, IsScalarTower.algebraMap_apply K F₀ F]
  exact hs _

variable (F₀) in
noncomputable def CPDesc_tauAlg (s : ConstantPreservingAut₃ k F) (hs : GaloisFixesBaseFunctionField₂ (F₀ := F₀) s) : k →ₐ[K] k :=
  { CPDesc_tauHom s with commutes' := fun b => CPDesc_tau_K s hs b }

theorem CPDesc_tauAlg_apply (s : ConstantPreservingAut₃ k F) (hs : GaloisFixesBaseFunctionField₂ (F₀ := F₀) s) (c : k) :
    CPDesc_tauAlg (K := K) F₀ s hs c = CPDesc_tau s c := rfl

theorem CPDesc_level (hC : IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) = ⊤)
    (f : F) : ∃ A : Finset k, ∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s →
      (∀ a ∈ A, CPDesc_tau s a = a) → s.σ f = f := by
  let S : Finset k → Subfield F := fun A =>
    Subfield.closure (algebraMap k F '' (A : Set k) ∪ Set.range (algebraMap F₀ F))
  have hmono : Monotone S := fun A B hAB =>
    Subfield.closure_mono
      (Set.union_subset_union_left _ (Set.image_mono (Finset.coe_subset.mpr hAB)))
  have hdir : Directed (· ≤ ·) S := hmono.directed_le
  have htop : f ∈ ⨆ A, S A := by
    have h0 : f ∈ IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) := by
      rw [hC]; trivial
    have h1 : f ∈ (IntermediateField.adjoin k (Set.range (algebraMap F₀ F))).toSubfield := h0
    rw [IntermediateField.adjoin_toSubfield] at h1
    refine (Subfield.closure_le.mpr ?_) h1
    rintro x (⟨c, rfl⟩ | ⟨b, rfl⟩)
    · exact (le_iSup S {c}) (Subfield.subset_closure (Or.inl ⟨c, by simp, rfl⟩))
    · exact (le_iSup S ∅) (Subfield.subset_closure (Or.inr ⟨b, rfl⟩))
  obtain ⟨A, hA⟩ := (Subfield.mem_iSup_of_directed hdir).mp htop
  refine ⟨A, fun s hs hτ => ?_⟩
  have hle : S A ≤ RingHom.eqLocusField (s.σ : F →+* F) (RingHom.id F) := by
    refine Subfield.closure_le.mpr ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨b, rfl⟩)
    · show s.σ (algebraMap k F c) = algebraMap k F c
      rw [CPDesc_tau_spec, hτ c hc]
    · exact hs b
  exact hle hA

theorem CPDesc_finite (hAlg : Algebra.IsAlgebraic K k) (A : Finset k) :
    Set.Finite {φ : A → k | ∃ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s ∧
      ∀ a : A, φ a = CPDesc_tau s a} := by
  refine (Set.Finite.pi (t := fun a : A => (minpoly K (a : k)).rootSet k)
    fun a => Polynomial.rootSet_finite _ _).subset ?_
  rintro φ ⟨s, hs, hφ⟩
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  intro a
  rw [hφ a, Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero (hAlg.isAlgebraic (a : k)).isIntegral, ?_⟩
  have := Polynomial.aeval_algHom_apply (CPDesc_tauAlg (K := K) F₀ s hs) (a : k)
    (minpoly K (a : k))
  rw [minpoly.aeval, map_zero] at this
  exact this

end DescD

section DescE

variable {K k F₀ F : Type u} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
  [Algebra k F] [Algebra F₀ F] [Algebra K F₀] [Algebra K F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F]

theorem CPDesc_gal_comp {x y : ConstantPreservingAut₃ k F} (hx : GaloisFixesBaseFunctionField₂ (F₀ := F₀) x)
    (hy : GaloisFixesBaseFunctionField₂ (F₀ := F₀) y) : GaloisFixesBaseFunctionField₂ (F₀ := F₀) (CPDesc_comp x y) := fun a => by
  rw [CPDesc_comp_apply, hy, hx]

theorem CPDesc_gal_inv {s : ConstantPreservingAut₃ k F} (hs : GaloisFixesBaseFunctionField₂ (F₀ := F₀) s) :
    GaloisFixesBaseFunctionField₂ (F₀ := F₀) s.inv := fun a =>
  (RingEquiv.symm_apply_eq _).mpr (hs a).symm

theorem CPDesc_gal_id : GaloisFixesBaseFunctionField₂ (F₀ := F₀) (CPDesc_id (k := k) (F := F)) := fun _ => rfl

theorem CPDesc_id_comp (x : ConstantPreservingAut₃ k F) : CPDesc_comp CPDesc_id x = x :=
  functionFieldAut_ext₂ (by ext f; rfl)

theorem CPDesc_tau_fix_adjoin {A : Finset k} {n : ConstantPreservingAut₃ k F} (hn : GaloisFixesBaseFunctionField₂ (F₀ := F₀) n)
    (hfix : ∀ a ∈ A, CPDesc_tau n a = a) {m : k} (hm : m ∈ Algebra.adjoin K (A : Set k)) :
    CPDesc_tau n m = m := by
  have hle : Algebra.adjoin K (A : Set k) ≤
      AlgHom.equalizer (CPDesc_tauAlg (K := K) F₀ n hn) (AlgHom.id K k) :=
    Algebra.adjoin_le fun a ha => hfix a ha
  exact hle hm

end DescE

end V
end PadicSections
