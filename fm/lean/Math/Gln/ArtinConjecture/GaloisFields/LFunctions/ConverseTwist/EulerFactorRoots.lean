import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.Defs
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTwistedParameters

theorem card_le_parameterDim₂ {l : SymmetricPowerDeduction.Loc} (hL : l.Laws) (X : l.Par) : Multiset.card X ≤ parameterDim X := by
  unfold parameterDim
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have := (hL.len_pos a.1).trans (hL.len_le a.1)
    omega

theorem dimP_tenP_eq_mul {l : SymmetricPowerDeduction.Loc} (hL : l.Laws) (φ ψ : l.Par) : parameterDim (tenP φ ψ) = parameterDim φ * parameterDim ψ := by
  unfold parameterDim tenP
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  rw [Multiset.map_map]
  exact hL.dimTensor a.1 b.1

theorem parameterDim_dual {l : SymmetricPowerDeduction.Loc} (hL : l.Laws) (φ : l.Par) : parameterDim (dualP φ) = parameterDim φ := by
  unfold parameterDim dualP
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  exact hL.dim_dual a.1

def eulerFactorRoots (x : Pt) (φ : Par x) : Multiset ℂ :=
  (φ.filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((a.2 : ℂ) + (a.1.2 : ℂ) / 2))

theorem q_ne (x : Pt) : (x.q : ℂ) ≠ 0 := by
  have h : GaloisComparison.qq x.k x.P = Ideal.absNorm x.v.asIdeal := by
    simp only [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [x.ov]
  have h2 : Ideal.absNorm x.v.asIdeal ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  show ((GaloisComparison.qq x.k x.P : ℕ) : ℂ) ≠ 0
  rw [h]
  exact_mod_cast h2

theorem prod_filter {α : Type} (p : α → Prop) [DecidablePred p] (f g : α → ℂ) (z : ℂ)
    (hf : ∀ a, f a = if p a then 1 - g a * z else 1) (φ : Multiset α) :
    (φ.map f).prod = (((φ.filter p).map g).map fun b => 1 - b * z).prod := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, hf a]
    by_cases h : p a
    · rw [if_pos h, Multiset.filter_cons_of_pos _ h, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
    · rw [if_neg h, Multiset.filter_cons_of_neg _ h, one_mul]

theorem parameterLFactorInv_alphas (x : Pt) (φ : Par x) (s : ℂ) :
    ParameterLFactorInv (l := locOf x) φ s = ((eulerFactorRoots x φ).map fun a => 1 - a * (x.q : ℂ) ^ (-s)).prod := by
  unfold ParameterLFactorInv eulerFactorRoots
  refine prod_filter (α := IrrF x × ℝ) (fun a => IsUnramifiedIrreducible a.1.1) _ _ _ (fun a => ?_) φ
  show (if IsUnramifiedIrreducible a.1.1 then 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((s + (a.2 : ℂ)) + (a.1.2 : ℂ) / 2)) else 1) = _
  rw [show -((s + (a.2 : ℂ)) + (a.1.2 : ℂ) / 2) = -((a.2 : ℂ) + (a.1.2 : ℂ) / 2) + -s by ring,
    Complex.cpow_add _ _ (q_ne x), mul_assoc]

end ArtinGaloisProofs.ConverseTwistedParameters

namespace ArtinGaloisProofs.ConverseTwistedParameters

theorem q_ge (x : Pt) : (1 : ℝ) ≤ (x.q : ℝ) := by
  have h := q_ne x
  have : x.q ≠ 0 := fun e => h (by rw [e]; simp)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem eulerFactorRoots_norm (x : Pt) (φ : Par x) (hφ : ∀ a ∈ φ, -1 < a.2) :
    ∀ b ∈ eulerFactorRoots x φ, ‖b‖ ≤ (x.q : ℝ) ^ (1 : ℝ) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨ha, hu⟩ := Multiset.mem_filter.1 ha
  have h1 : ‖a.1.1.1 (Phi x.k x.P)‖ = 1 := WeilDeligneTheory.IsUnramifiedIrreducible.norm LocalCoefficients.wlf.weil x hu
  have hq : 0 < x.q := by have := q_ge x; exact_mod_cast (show (0:ℝ) < x.q by linarith)
  rw [norm_mul, h1, one_mul, Complex.norm_natCast_cpow_of_pos hq]
  apply Real.rpow_le_rpow_of_exponent_le (q_ge x)
  have e : (-((a.2 : ℂ) + (a.1.2 : ℂ) / 2)).re = -(a.2 + (a.1.2 : ℝ) / 2) := by simp
  rw [e]
  have := hφ a ha
  have : (0 : ℝ) ≤ (a.1.2 : ℝ) / 2 := by positivity
  linarith

theorem eulerFactorRoots_card (x : Pt) (φ : Par x) : Multiset.card (eulerFactorRoots x φ) ≤ Multiset.card φ := by
  unfold eulerFactorRoots
  rw [Multiset.card_map]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem residueCard_cast_eq₃ {k : Fld} [NumberField k] (u : AutomorphicTensorProduct.Pl k) : (((ptV k u).q : ℕ) : ℂ) = ((SymplecticTransfer.qv u : ℝ) : ℂ) := by
  have h : GaloisComparison.qq (ptV k u).k (ptV k u).P = Ideal.absNorm (ptV k u).v.asIdeal := by
    simp only [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [(ptV k u).ov]
  show ((GaloisComparison.qq (ptV k u).k (ptV k u).P : ℕ) : ℂ) = _
  rw [h]
  simp only [SymplecticTransfer.qv, Complex.ofReal_natCast]
  rfl

theorem eulerFactorsBounded_of_card_le {k : Fld} [NumberField k] (η₀ : TotallyRealAndCMFunctoriality.Fam k) (d : ℕ) (hd : ∀ u, Multiset.card (η₀.fin u) ≤ d)
    (ht : ∀ u, ∀ a ∈ η₀.fin u, -1 < a.2) : ArtinGaloisProofs.ConverseTheoremNiceness.EulerFactorsBounded η₀ := by
  refine ⟨d, 1, by norm_num, fun u => ⟨eulerFactorRoots (ptV k u) (η₀.fin u), (eulerFactorRoots_card _ _).trans (hd u), ?_, ?_⟩⟩
  · intro b hb
    have := eulerFactorRoots_norm (ptV k u) (η₀.fin u) (ht u) b hb
    have e : ((ptV k u).q : ℝ) = SymplecticTransfer.qv u := by exact_mod_cast congrArg Complex.re (residueCard_cast_eq₃ u)
    rwa [e] at this
  · intro s
    show ParameterLFactorInv (l := locOf (ptV k u)) (η₀.fin u) s = _
    rw [parameterLFactorInv_alphas, residueCard_cast_eq₃]

end ArtinGaloisProofs.ConverseTwistedParameters
