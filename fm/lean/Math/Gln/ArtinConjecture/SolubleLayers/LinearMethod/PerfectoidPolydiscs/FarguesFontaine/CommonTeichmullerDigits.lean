import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.TiltPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.Curve
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.QuotientNorm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Zeros
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
open C.Rec
open P.Phase (frobeniusZPow frobenius_frobenius frobeniusIterate_zero frobeniusIterate_natCast frobenius_pow_prime_pow norm_frobeniusIterate pw)
open Tower₄ (TiltCp co)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
open Per

section
variable {I : Type 1} {A : Type*} [CommRing A] {Ω : I → Geo p} (f : ∀ ξ, A →+* (ut U (Ω ξ)).T)

def teich : A →* ∀ ξ, (ut U (Ω ξ)).P.B := MonoidHom.pi fun ξ => (ut U (Ω ξ)).P.tm.toMonoidHom.comp (f ξ).toMonoidHom

def IsFamilyBoundedBy (w : ∀ ξ, (ut U (Ω ξ)).P.B) (a ε : ℝ) : Prop := ∀ ξ, ∀ t ≥ a, (ut U (Ω ξ)).P.N t (w ξ) ≤ ε

variable {w : ∀ ξ, (ut U (Ω ξ)).P.B} (le : ∀ ξ a, ‖f ξ a‖ ≤ 1)

theorem exists_sum (h : w ∈ Algebra.adjoin K (Set.range (teich f))) :
    ∃ (s : Type) (_ : Fintype s) (k : s → K) (b : s → A), ∀ ξ, w ξ = ∑ a : s, k a • (ut U (Ω ξ)).P.tm (f ξ (b a)) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at h
  obtain ⟨k, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  have e := k.support.equivFin.symm
  exact ⟨Fin k.support.card, inferInstance, fun i => k (e i), fun i => e i, fun ξ => by rw [Finsupp.sum, Finset.sum_apply, ← Finset.sum_coe_sort, ← e.sum_comp]; rfl⟩

include le in
theorem bounded {a} (h : ∃ g ∈ Algebra.adjoin K (Set.range (teich f)), IsFamilyBoundedBy (w - g) a 1) : ∃ B > 0, IsFamilyBoundedBy w a B := by
  obtain ⟨g, m, h⟩ := h
  obtain ⟨s, _, k, b, e⟩ := exists_sum f m
  refine ⟨max 1 ‖fun a : s => k a‖, by positivity, fun ξ t l => nle (le_max_of_le_left (h ξ t l)) (le_max_of_le_right ?_)⟩
  refine gaussNorm_le_of_eq (gaussNorm_sum_le₂ (norm_nonneg _) fun a _ => ?_) (e ξ)
  rw [N_smul, NormTeichmuller]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (norm_nonneg _) (le _ _) (Real.exp_pos _).le)).trans (norm_le_pi_norm (fun a : s => k a) a)

def good : Subalgebra K (∀ ξ, (ut U (Ω ξ)).P.B) where
  carrier := {w | ∀ a, ∀ ε > 0, ∃ g ∈ Algebra.adjoin K (Set.range (teich f)), IsFamilyBoundedBy (w - g) a ε}
  algebraMap_mem' k _ _ h := ⟨_, algebraMap_mem _ k, by simp [IsFamilyBoundedBy, h.le]⟩
  add_mem' h k a ε e := by
    obtain ⟨⟨g, m, h⟩, g', m', k⟩ := And.intro (h a ε e) (k a ε e)
    exact ⟨_, add_mem m m', fun ξ t l => gaussNorm_le_of_eq (gaussNorm_add_le₂ (h ξ t l) (k ξ t l)) (add_sub_add_comm ..)⟩
  mul_mem' {u v} h k a ε e := by
    obtain ⟨B, B0, hB⟩ := bounded f le (k a 1 one_pos)
    obtain ⟨g, m, h⟩ := h a _ (div_pos e B0)
    obtain ⟨C, C0, hC⟩ := bounded f le (w := g) (a := a) ⟨g, m, by simp [IsFamilyBoundedBy]⟩
    obtain ⟨g', m', k⟩ := k a _ (div_pos e C0)
    refine ⟨_, mul_mem m m', fun ξ t l => gaussNorm_le_of_eq (gaussNorm_add_le₂ (u := v ξ * (u - g) ξ) (v := g ξ * (v - g') ξ) ?_ ?_) (by simp; ring)⟩ <;> rw [map_mul]
    exacts [(mul_le_mul (hB ξ t l) (h ξ t l) (apply_nonneg _ _) B0.le).trans_eq (mul_div_cancel₀ _ B0.ne'),
      (mul_le_mul (hC ξ t l) (k ξ t l) (apply_nonneg _ _) C0.le).trans_eq (mul_div_cancel₀ _ C0.ne')]

structure IsSrc : Prop where
  le : ∀ ξ a, ‖f ξ a‖ ≤ 1
  char : (p : A) = 0
  root : ∀ a : A, ∃ b, b ^ p = a
  res : ∃ r : LF.O K →+* A, ∀ ξ a, f ξ (r a) = (ut U (Ω ξ)).r a

variable {f} (S : IsSrc f)

theorem IsSrc.digits [Small.{0} A] (h : w ∈ good f S.le) (a) (e : 0 < ε) : ∃ (s : Finset ℤ) (c : ℤ → A), ∀ ξ, ∀ t ≥ a,
    (ut U (Ω ξ)).P.N t (w ξ - ∑ i ∈ s, U.π ^ i • (ut U (Ω ξ)).P.tm (f ξ (c i))) ≤ ε := by
  obtain ⟨g, m, h⟩ := h a ε e
  obtain ⟨s, _, k, b, E⟩ := exists_sum f m
  obtain ⟨r, hr⟩ := S.res
  let j := (Shrink.ringEquiv.{0} A).symm
  obtain ⟨s, c, H⟩ := expand U (by simpa only [map_natCast, map_zero] using congrArg j S.char)
    (j.surjective.forall.2 fun a => let ⟨b, e⟩ := S.root a; ⟨j b, by rw [← e, map_pow]⟩) (j.toRingHom.comp r) k (j ∘ b) e
  exact ⟨s, j.symm ∘ c, fun ξ t l => ntr (h ξ t l) (by
    simpa [E] using H _ _ (ut U (Ω ξ)).P ((f ξ).comp j.symm.toRingHom) (by simp [hr]) (fun _ => S.le ξ _) t)⟩

include S in
theorem IsSrc.exists_eq_frobenius (a : A) (l : ℤ) : ∃ b, ∀ ξ, f ξ b = frobeniusZPow p l (f ξ a) := by
  obtain ⟨m, n, rfl⟩ : ∃ a b : ℕ, l = a + -b := ⟨l.toNat, (-l).toNat, by omega⟩
  obtain ⟨b, rfl⟩ := Function.Surjective.iterate (f := fun a : A => a ^ p) S.root n a
  exact ⟨b ^ p ^ m, fun ξ => by rw [pow_iterate, map_pow, map_pow, ← frobeniusIterate_natCast, ← frobeniusIterate_natCast, frobenius_frobenius, neg_add_cancel_right]⟩

def sec {Ω : Geo p} {j : ℕ} (x : Fin j → (ut U Ω).T) : (ut U Ω).P.B := ∑ c : Fin j, U.π ^ c.1 • (ut U Ω).P.lam j (x c)

theorem IsSrc.sec {j : ℕ} (x : Fin j → A) (h : ∀ c, ∃ ρ < 1, ∀ ξ, ‖f ξ (x c)‖ ≤ ρ) : (fun ξ => sec fun c => f ξ (x c)) ∈ good f S.le := by
  have (c : Fin j) : (fun ξ => (ut U (Ω ξ)).P.lam j (f ξ (x c))) ∈ good f S.le := fun a ε e => by
    obtain ⟨ρ, l, h⟩ := h c
    obtain ⟨s, H⟩ := (lam_uniform (U := U) c.pos.ne' l e a).exists
    choose b hb using S.exists_eq_frobenius (x c)
    refine ⟨∑ i ∈ s, U.π ^ (-(i * j)) • teich f (b (U.f * i)), sum_mem fun _ _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _,
      fun ξ t l => gaussNorm_le_of_eq (H _ _ _ _ (h ξ) t l) ?_⟩
    rw [Pi.sub_apply, Finset.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (U.π ^ (-(i * j)) • (ut U (Ω ξ)).P.tm ·) (hb _ ξ))
  convert sum_mem fun c (_ : c ∈ Finset.univ) => Subalgebra.smul_mem _ (this c) (U.π ^ c.1)
  simp [CoverSections.sec]

end

variable {Ω : Geo p} {φ : Hol D →ₐ[ℂ_[p]] Ω}

theorem l_smul (σ) (k : K) (w) : (ut U Ω).l σ (k • w) = σ k • (ut U Ω).l σ w := by simp only [Algebra.smul_def, map_mul, Untilt.l_const]

structure GeometricPointOver {R : Type} [CommRing R] [Algebra ℂ_[p] R] (Z : Set (Pt p R)) where
  Ω : Geo p
  φ : R →ₐ[ℂ_[p]] Ω
  mem : .of φ ∈ Z

theorem to_spec (h : ρ ∈ Set.Ioo 0 1) {z} (m : z ∈ ball D ρ) : z ∈ spec D := Set.mem_iUnion₂.2 ⟨ρ, h, m⟩

variable (U D) in
theorem src (h : ρ ∈ Set.Ioo 0 1) : IsSrc fun ξ : GeometricPointOver (ball D ρ) => hom U (to_spec h ξ.mem) :=
  ⟨fun ξ a => flat_le ξ.mem (hol a) fun x _ => (hol a).le x, Subtype.ext (funext fun _ => CharP.cast_eq_zero (TiltCp p) p),
    fun a => ⟨⟨_, (hol a).frob (-1)⟩, Subtype.ext (funext fun x => by simpa using frobenius_pow_prime_pow (p := p) (-1) 1 (a.1 x))⟩,
    (exists_rho U D).imp fun _ h _ => h _ _ _⟩

theorem digit_le (σ : C.Rec.Emb p K) {s : Finset ℤ} {c : ℤ → ring K D} (h : ∀ x, D.rad x ≤ ρ → ‖∑ i ∈ s, σ (U.π ^ i) * Tower₄.sharp ((c i).1 x)‖ ≤ ε)
    {i} (m : i ∈ s) {z} (l : D.rad z < ρ) : ‖U.π‖ ^ i * ‖(c i).1 z‖ ≤ ε := not_lt.1 fun n => by
  obtain ⟨x, S, l, n⟩ := ((Tower₄.frequently_scales K (D := D) z).and_eventually (((Tower₄.tendsto_rad z).eventually_lt_const l).and
    ((((hol (c i)).tendsto z).norm.const_mul _).eventually_const_lt n))).exists
  have π0 := pi_pos U
  have pos := pos_of_mul_pos_right (((norm_nonneg _).trans (h x l.le)).trans_lt n) (by positivity)
  have G := Tower₄.generic (p := p) (A := fun i : s => ‖U.π‖ ^ i.1) (a := fun i => ‖(c i).1 x‖) (fun _ => by positivity)
    ((zpow_right_injective₀ π0 U.lt.ne).comp Subtype.val_injective) (fun _ => norm_nonneg _) (fun i => (hol (c i)).le x) one_pos (by simp) (o := ⟨i, m⟩) pos
  have T := ((Real.continuousAt_const_rpow (b := 1) pos.ne').tendsto.const_mul (‖U.π‖ ^ i)).eventually_const_lt (u := ε) (by simpa)
  obtain ⟨e, ⟨y, hy⟩, G, T, e1⟩ := ((S 1 one_pos).and_eventually (G.and ((T.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin))).exists
  refine T.not_ge ((G _ _ (s.hasSum fun i => σ (U.π ^ i) * Tower₄.sharp ((c i).1 y)) fun k => by simp [C.Rec.norm_emb, hy _ (hol (c k))]).trans (h y (le_trans ?_ l.le)))
  rw [Tower₄.rad_eq y]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hy _ (.coord i)).trans_le (le_trans ?_ (Tower₄.co_le x i))
  exact Real.rpow_le_self_of_le_one (norm_nonneg _) (Tower₄.co_lt D x i).le (le_of_lt e1)

structure Rep (w : ∀ Ω : Geo p, (Hol D →ₐ[ℂ_[p]] Ω) → (ut U Ω).P.B) (σ : C.Rec.Emb p K) (g : X → ℂ_[p]) : Prop where
  good : ∀ ρ (h : ρ ∈ Set.Ioo 0 1), (fun ξ : GeometricPointOver (ball D ρ) => w ξ.Ω ξ.φ) ∈ good _ (src U D h).le
  eq : ∀ x, (ut U (PadicComplexField₂ p)).l σ (w _ (Hol.ev D x)) = g x

namespace Rep
variable {v w : ∀ Ω : Geo p, (Hol D →ₐ[ℂ_[p]] Ω) → (ut U Ω).P.B} {σ : C.Rec.Emb p K} {f g : X → ℂ_[p]}

theorem add (h : Rep v σ f) (k : Rep w σ g) : Rep (v + w) σ (f + g) := ⟨fun ρ l => add_mem (h.1 ρ l) (k.1 ρ l), by simp [h.2, k.2]⟩
theorem smul (h : Rep v σ f) (k : K) : Rep (k • v) σ (σ k • f) := ⟨fun ρ l => Subalgebra.smul_mem _ (h.1 ρ l) k, by simp [h.2, l_smul (U := U) (Ω := PadicComplexField₂ p)]⟩

theorem prod {w : κ → ∀ Ω : Geo p, (Hol D →ₐ[ℂ_[p]] Ω) → (ut U Ω).P.B} {g : κ → X → ℂ_[p]} (h : ∀ i, Rep (w i) σ (g i)) :
    Rep (fun Ω φ => ∏ i, w i Ω φ) σ fun x => ∏ i, g i x :=
  ⟨fun ρ l => by simpa only [Finset.prod_fn] using prod_mem fun i (_ : i ∈ Finset.univ) => (h i).1 ρ l, by simp [(h _).2]⟩

theorem approx (h : Rep w σ g) (l : ρ ∈ Set.Ioo 0 1) (e : 0 < ε) : ∃ (s : Finset ℤ) (c : ℤ → ring K D),
    (∀ x, D.rad x ≤ ρ → ‖g x - ∑ i ∈ s, σ (U.π ^ i) * Tower₄.sharp ((c i).1 x) ^ p ^ U.d σ‖ ≤ ε) ∧ ∀ (Ω : Geo p) φ, .of φ ∈ ball D ρ →
      (ut U Ω).P.N (Real.log (p ^ U.d σ)) (w Ω φ - ∑ i ∈ s, U.π ^ i • (ut U Ω).P.tm (flat U φ (c i).1)) ≤ ε := by
  obtain ⟨s, c, H⟩ := (src U D l).digits (h.1 ρ l) (Real.log (p ^ U.d σ)) e
  refine ⟨s, c, fun x m => ?_, fun Ω φ m => H ⟨Ω, φ, m⟩ _ le_rfl⟩
  simpa only [map_sub, map_sum, l_smul (U := U) (Ω := PadicComplexField₂ p), (ut U (PadicComplexField₂ p)).apply_teichmuller, hom_apply, sharp_flat (U := U) (Ω := PadicComplexField₂ p) (hol (c _)), ev_sh (hol (c _)), frobeniusIterate_zero, h.2, smul_eq_mul] using
    ((ut U (PadicComplexField₂ p)).l_le σ _).trans (H ⟨PadicComplexField₂ p, Hol.ev D x, fun _ _ b => b x m⟩ _ le_rfl)

theorem l_eq (h : Rep w σ g) (m : .of φ ∈ spec D) (f) (hf : ∀ x, Hol.ev D x f = g x) : (ut U Ω).l σ (w Ω φ) = φ f := eq_of_forall_dist_le fun ε e => by
  obtain ⟨ρ, l, m⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨s, c, A, B⟩ := h.approx l e
  have A : ‖φ _‖ ≤ _ := m (f - ∑ i ∈ s, σ (U.π ^ i) • sh D 0 (c i).1 ^ p ^ U.d σ) ε (by simpa [ev_sh (hol (c _)), hf] using A)
  rw [dist_eq_norm]
  exact add_le (((ut U Ω).l_le σ _).trans (B Ω φ m)) (neg_le A) _ (by simp [l_smul, Untilt.apply_teichmuller, sharp_flat (hol (c _))])

theorem unique (h : Rep v σ f) (k : Rep w σ g) (q : ∀ x, f x = g x) (m : .of φ ∈ spec D) : v Ω φ = w Ω φ := by
  rw [← sub_eq_zero, ← ((ut U Ω).P.N (Real.log (p ^ U.d σ))).nonpos_iff, sub_eq_add_neg, ← neg_one_smul K]
  refine le_of_forall_gt_imp_ge_of_dense fun ε e => ?_
  obtain ⟨ρ, l, m⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨r, lt, r1⟩ := exists_between l.2
  obtain ⟨s, c, A, B⟩ := (h.add (k.smul (-1))).approx ⟨l.1.trans lt, r1⟩ e
  refine nle (B Ω φ fun f B b => m f B fun x l => b x (l.trans lt.le)) (gaussNorm_sum_le₂ e.le fun i hi => ?_)
  have π0 := zpow_pos (pi_pos U) i
  rw [N_smul, NormTeichmuller, Real.exp_log (by have := hp.out.pos; positivity), ← Nat.cast_pow, Real.rpow_natCast, ← norm_pow,
    ← hom_apply (to_spec l m), ← map_pow, norm_zpow, ← le_div_iff₀' π0]
  exact flat_le m (hol (c i ^ _)) fun x b => (le_div_iff₀' π0).2 (digit_le (c := fun i => c i ^ p ^ U.d σ) σ (by simpa [q] using A) hi (b.trans_lt lt))

end Rep
end ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
