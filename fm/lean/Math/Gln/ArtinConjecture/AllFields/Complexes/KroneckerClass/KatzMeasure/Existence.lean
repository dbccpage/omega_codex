import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.ThetaCocycle
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KroneckerClass
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
variable {E J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] {P : Set (Pl E)} {U : Set (J → Af E)}
  {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p}

theorem general_gl (γ : GL J E) (y) : y ∈ general P (.range γ.val) ↔ act P γ y ∈ Set.univ.pi fun _ => punct P := by
  have dot (j i) : γ.val j ⬝ᵥ (γ⁻¹.val · i) = if j = i then 1 else 0 := congrFun₂ γ.mul_inv j i
  have inj := mulVec_injective_of_isUnit γ.isUnit
  simp only [Set.mem_univ_pi, punct, Set.mem_setOf, smul_eq_mul, act_x, act_l]
  refine ⟨fun h i => ⟨fun z => ?_, h.1 _ ⟨i, rfl⟩⟩, fun h => ⟨Set.forall_mem_range.2 fun i => (h i).2, fun T s ⟨f, f0, k⟩ => ?_⟩⟩
  · obtain ⟨f, k, n⟩ := h.2 (γ.val '' {i}ᶜ) (Set.image_subset_range _ _) ⟨(γ⁻¹.val · i), fun e => by have := dot i i; rw [e] at this; simp at this,
      Set.forall_mem_image.2 fun j n => (dot j i).trans (if_neg n)⟩
    have : f = (γ.val i ⬝ᵥ f) • (γ⁻¹.val · i) := inj <| funext fun j => show γ.val j ⬝ᵥ _ = γ.val j ⬝ᵥ _ by
      rw [dotProduct_smul, dot]; split_ifs with e
      · simp [e]
      · simpa using k _ ⟨j, e, rfl⟩
    exact n (this ▸ (killed P y).smul_mem _ z)
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (inj.ne f0)
    refine ⟨_, fun ξ m => ?_, (h i).1⟩
    obtain ⟨j, rfl⟩ := s m
    exact (dot j i).trans (if_neg fun e => n (by rw [mulVec_zero, ← e]; exact k _ m))

def std (i : J) : Matrix J J ℂ := single i i 1
def mon (r : J → ℕ) : MvPolynomial J ℂ := ∏ i, .X i ^ r i

theorem squareForm_one_eq_std (σ : E →+* ℂ) (i : J) : sqf σ ((1 : Matrix J J E) i) = std i := by
  ext a b; simp only [sqf, std, vecMulVec_apply, Pi.star_apply, Function.comp_apply, one_apply, single_apply, ite_and]; split_ifs <;> simp

theorem form_std (σ : E →+* ℂ) (i : J) : IsForm σ (kr ((1 : Matrix J J E) i)) (std i) := by
  have : Nonempty J := ⟨i⟩
  exact squareForm_one_eq_std σ i ▸ isForm_squareForm σ _

theorem fair_range_kr_one_four [Nonempty J] (t : IsTest (Set.univ.pi fun _ => punct P) U) : IsThetaAdmissible 1 (.range fun i => kr ((1 : Matrix J J E) i)) (four P U) :=
  fair_range_kr_four_of_general (t.mono fun y h => (general_gl 1 y).2 (by rwa [act_one]))

theorem punct_unit {y : Unit → Af E} : y ∈ punct P ↔ y () ∈ punct P := by simp [punct, funext_iff, Unique.exists_iff]

theorem theta_box [Nonempty J] (r : J → ℕ) (j x) : theta X std (mon r) 1 (bx j x) =
    ∏ i, ArtinSoluble.L.Op.ek (sg X) (fun l => schwartz X.conn (fun _ : Unit => x i) j ! fun _ => algebraMap E _ l) (r i) 0 := by
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  open ArtinSoluble.L.Op in
  simp only [theta, ek, gauss, Th.orth_eq, four_box x j.factorial_ne_zero, schwartz_pi x]
  rw [← MeasureTheory.integral_fintype_prod_eq_prod]
  refine congrArg (MeasureTheory.integral _) (funext fun t => ?_)
  rw [Th.gaussAt_frac, ← Th.tsum_pi]
  have e1 : ∀ z : J → ℂ, (of fun i => std i *ᵥ z) = diagonal z := fun z => by
    ext a b; simp [std, single_mulVec, diagonal_apply, Function.update_apply, eq_comm]
  have e2 : ∀ z i, Th.vec std t z i = t i * star z i := fun z i => by
    simp [std, Th.vec, sum_mulVec, single_mulVec, Function.update_apply]
  simp only [Th.term, mon, _root_.map_one, one_mul, e1, det_diagonal, map_prod, dotProduct, ← Finset.sum_neg_distrib, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine tsum_congr fun l => Finset.prod_congr rfl fun i _ => ?_
  simp only [_root_.map_pow, MvPolynomial.eval_X, e2, Pi.star_apply, Function.comp_apply, Complex.star_def, dg, ArtinSoluble.Z.K.Ad.diag_apply]; ring_nf

variable (q : IsQuad X χ)
include q

theorem eq_sigma (σ : X.Φ) : σ.1 = sg X := Finset.mem_singleton.1 (Φ_eq (X := X) q.rank ▸ σ.2)

variable (J) in
def dropΦ : J × X.Φ ≃ J := ⟨Prod.fst, (·, ⟨_, auxElement_mem X⟩), fun a => Prod.ext rfl (Subtype.ext (eq_sigma q a.2).symm), fun _ => rfl⟩

theorem prod_Φ {M : Type} [CommMonoid M] (f : J × X.Φ → M) : ∏ a, f a = ∏ i, f (i, ⟨_, auxElement_mem X⟩) := ((dropΦ J q).symm.prod_comp f).symm

theorem extend_emb (φ : (J → E) → ℂ) (l) : Function.extend (ArtinSoluble.Z.K.emb X.Φ) φ 0 (l ∘ dropΦ J q) = Function.extend (sg X ∘ ·) φ 0 l := by
  have e : ⇑(ArtinSoluble.Z.K.emb X.Φ (n := J)) = (· ∘ dropΦ J q) ∘ (sg X ∘ ·) := funext₂ fun x a => DFunLike.congr_fun (eq_sigma q a.2) _
  have i := (dropΦ J q).surjective.injective_comp_right (γ := ℂ)
  rw [e, (sg X).injective.comp_left.extend_comp i, i.extend_apply]; rfl

open scoped ArtinSoluble.Z.K ComplexOrder

theorem katz_box (x : Unit → Af E) {N : ℕ} (h : N ≠ 0) (e) : gauss (fun _ => 1) (X.frac (schwartz X.conn x N) e) =
    theta X std (mon (e · (sg X))) (mon (e · (ComplexEmbedding.conjugate (sg X)))) (box .univ x (N : E)) := by
  rw [← submatrix_one_equiv (dropΦ Unit q), gauss_reindex _ fun _ => 1, theta, four_box x h]
  refine congrArg₂ _ (by ext; simp [std]) (funext₂ fun l u => ?_)
  rw [CMTypeData.frac, extend_emb q, prod_Φ q, frac, show X.co = dg (J := Unit) from DFunLike.ext _ _ fun l => funext fun i => by simp [CMTypeData.co, q.b]]
  simp [mon, dropΦ, mul_assoc, Function.comp_def]

theorem exists_local {y : Unit → Af E} (h : y ∈ punct X.conn) : ∃ W ∈ 𝓝 y, ∃ m : ArtinSoluble.Z.K.AdelicDistribution E p Unit, ArtinSoluble.Z.K.IsDist m ∧
    ∀ x (N : ℕ), N ≠ 0 → box .univ x (N : E) ⊆ W → ∀ e, m (X.test x N e) = X.per e * X.ι (gauss (fun _ => 1) (X.frac (schwartz X.conn x N) e)) := by
  have (P : Set (Pl E)) (h : idem P * y () ≠ 0) : ∃ w ∈ P, ∃ Z : TopologicalSpace.CompactOpens (Unit → w.adicCompletion E), 0 ∉ Z ∧
      ∀ᶠ x in 𝓝 y, (fun i => ev w (x i)) ∈ Z := by
    obtain ⟨w, n⟩ := not_forall.1 (mt ev_ext h)
    simp [ev_idem] at n
    have : LocallyCompactSpace (w.adicCompletion E) := IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
      (K := (w.adicCompletionIntegers E : Set (w.adicCompletion E))) (isCompact_iff_compactSpace.2 inferInstance)
      ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))
    obtain ⟨Z, t, m⟩ := exists_test (compl_singleton_mem_nhds (x := 0) (y := fun i => ev w (y i)) fun e => n.2 (congrFun e ()))
    exact ⟨w, n.1, ⟨⟨Z, t.1⟩, t.2⟩, fun z => t.3 z rfl, (t.2.preimage (continuous_pi fun i => (continuous_ev w).comp (continuous_apply i))).mem_nhds m⟩
  obtain ⟨w₁, m₁, Z, z₁, n₁⟩ := this _ (punct_unit.1 h).2
  obtain ⟨w₂, m₂, Y, z₂, n₂⟩ := this _ (punct_unit.1 h).1
  obtain ⟨μ, d, -, H⟩ := ArtinSoluble.Z.K.katzCocycle X q.split Unit
    { Γ := Unit, ρ := 1, bounded := ⟨1, by simp [isIntegral_one]⟩, w₁, Z, Z_smul := by simp, Z_zero := z₁, w₂, Y, Y_smul := by simp, Y_zero := z₂
      V := Unit, free := fun _ _ _ => rfl, E := ⊥, E_smul := by simp
      E_miss := fun _ x m => ⟨1, by simp, fun e => z₁ (by rwa [← show x = 0 from funext fun _ => by simpa [dotProduct] using e])⟩ }
    ⟨m₁, fun σ n i => q.split.subset ⟨m₂, σ, n, i⟩, (ne_of_mem_of_not_mem m₂ m₁).symm⟩
  obtain ⟨β, hβ, H⟩ := H (fun _ => 1) ⟨fun _ => .one, by simp⟩
  refine ⟨_, n₁.and n₂, _, d _, fun x N N0 s e => (H x N N0 s e fun _ => ()).trans ?_⟩
  simp [CMTypeData.kron, Set.insert_eq_of_mem m₂, show ArtinSoluble.Z.K.dim E Unit = 1 by simp [ArtinSoluble.Z.K.dim, q.rank], cob, hβ.nil]

open ArtinSoluble.Z.K.Katz (monom test_eq) in
theorem exists_katz : ∃ μ, IsKatz X μ := by
  obtain ⟨ν, d, hν⟩ : ∃ ν : _ → Set (Unit → Af E) → ℂ_[p], (∀ e, IsDist (punct X.conn) (ν e)) ∧
      ∀ x (N : ℕ), N ≠ 0 → ∀ e, X.per e * X.ι (gauss (fun _ => 1) (X.frac (schwartz X.conn x N) e)) = ν e (box .univ x (N : E)) :=
    ⟨_, fun e => ((theta_dist q (form_std _) (fun U t => fair_range_kr_one_four (t.mono fun y h _ _ => punct_unit.1 h))
      (mon (e · (sg X))) (mon (e · (ComplexEmbedding.conjugate (sg X))))).map X.ι.toAddMonoidHom).const_mul (X.per e), fun x N h e => by rw [katz_box q x h]; rfl⟩
  have one : monom X (0 : Unit → _) = 1 := by ext; simp [monom]
  have c (e : Unit → _) : Continuous (monom X e) := by unfold monom; fun_prop
  have loc {y} (h : y ∈ punct X.conn) : ∃ m : ArtinSoluble.Z.K.AdelicDistribution E p Unit, ArtinSoluble.Z.K.IsDist m ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 y, ∀ e, ν e (bx z.1 z.2) = m ((bx z.1 z.2).indicator (monom X e)) := by
    obtain ⟨W, n, m, d, h⟩ := exists_local q h
    exact ⟨m, d, (eventually_sub n).mono fun z s e => by rw [← hν _ _ z.1.factorial_ne_zero, ← h _ _ z.1.factorial_ne_zero s, test_eq _ _ q.split]⟩
  have W (U) (t : IsTest (punct X.conn) U) : ∃ a : Witt p, a = ν 0 U := by
    refine ⟨⟨_, of_boxes (d 0) t (· ∈ Witt p) (zero_mem _) (fun _ _ => add_mem) fun y h => ?_⟩, rfl⟩
    obtain ⟨m, d, h⟩ := loc (t.3 h)
    refine h.mono fun z e => ?_
    rw [e, one]
    exact d.witt _ (continuous_ind (isTest_box₂ le_rfl) continuousOn_const) (.intro (isCompact_box _ _) fun _ n => Set.indicator_of_notMem n _) fun y => by
      by_cases n : y ∈ bx z.1 z.2 <;> simp [n]
  choose! μ hμ using W
  have dμ : IsDist (punct X.conn) μ := fun U V u v e => Subtype.ext (((d 0).congr hμ) U V u v e)
  let i := (Homeomorph.funUnique Unit (Af E)).symm
  refine ⟨fun U => μ (i '' U), integ μ, isDist_integ μ, fun U t => ?_, fun x N N0 s e => ?_⟩
  · rw [← integ_one dμ (t.image i fun a h => punct_unit.2 h), Homeomorph.image_symm]; rfl
  rw [hν x N N0, test_eq _ _ q.split]
  refine integ_eq dμ (d e) (test_box N0 s) (c e).continuousOn fun y hy => ?_
  obtain ⟨m, d, h⟩ := loc (s hy)
  refine Tendsto.congr' ?_ (meas_dens d univ_mem (c e).continuousOn)
  filter_upwards [h, eventually_sub ((isOpen_punct _).mem_nhds (s hy))] with z h s
  rw [hμ _ (isTest_box₂ s), h, h, one]

end ArtinAllFields.Kron.KroneckerKatzMeasure
