import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.RankinSelbergShells
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.TwistsAndDuals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.WhittakerShells
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Injective (Conj conjRep)
open GeneralLinearForms.Pairs.Locality (bar bar_eigen)

namespace ShellInnerProducts
open StandardInductionStep
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {V : Type} [AddCommGroup V] [Module ℂ V] (b : InnerProductSpace.Core ℂ V)

def inn : Conj V →ₗ[ℂ] Module.Dual ℂ V :=
  let _ := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := .ofCore b.toCore
  ⟨⟨fun y => innerₛₗ ℂ (show V from y), map_add _⟩, fun a y => ((innerₛₗ ℂ).map_smulₛₗ (conj a) (show V from y)).trans (by simp)⟩
theorem injective_inn_flip : Function.Injective (inn b).flip := fun _ _ h => Coeffs.eq_of_forall_inner_eq b fun y => by
  rw [← b.conj_inner_symm, ← b.conj_inner_symm _ y]; exact congrArg _ (DFunLike.congr_fun h y)

variable {b} {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) (hb : ∀ h x y, inn b (conjRep π h x) (π h y) = inn b x y)
include c hb
theorem to_model {x : ℝ} {ℓ : compactSpace L f.n →ₗ[ℂ] V} (hℓ : ∀ h φ, ℓ (compactRep L _ h φ) = absDet h x • π h (ℓ φ)) (y : Conj V) :
    ∃ W ∈ whittakerModel (conjRep π) L.ψ⁻¹, ∀ φ, inn b y (ℓ φ) = total L (φ.1 * fun g => absDet g (-x) * W g) := by
  obtain ⟨σ, hσ⟩ := (pairing L f.n).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 pairing_injective)
  let ω := σ ∘ₗ (inn b).compl₂ ℓ
  have R (y) : pairing L _ (ω y) = inn b y ∘ₗ ℓ := by
    obtain ⟨M, hM⟩ := Coeffs.level (s_model K _ _ _ _ _ c).2 y
    obtain ⟨W, hW⟩ := represent (e := .mk0 _ (Coeffs.localComponent_idele_ne_zero M)) (l := inn b y ∘ₗ ℓ) fun k hk φ => by
      rw [LinearMap.comp_apply, hℓ, absDet_unit (degree_eq_zero_of_mem_maximalCompact hk.1), one_smul, LinearMap.comp_apply, ← hb k y (ℓ φ), show conjRep π k y = y from hM k hk]
    rw [show ω y = W from (congrArg σ hW.symm).trans (DFunLike.congr_fun hσ W), hW]
  have E (h y) : ω (conjRep π h y) = absDet h x • move h (ω y) := pairing_injective (LinearMap.ext fun φ => by
    obtain ⟨φ, rfl⟩ := ((compactRep L _).apply_bijective h).2 φ
    simp only [map_smul, LinearMap.smul_apply, pairing_move, R, LinearMap.comp_apply, hℓ, hb])
  refine ⟨_, ⟨LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ ω, y, fun u y hu => ?_, rfl⟩, fun φ => (DFunLike.congr_fun (R y) φ).symm.trans (congrArg (fun W => total L (φ.1 * W)) (funext fun g => ?_))⟩
  · simpa [E, move, absDet_unit (degree_uni hu)] using (ω y).2.1 u 1 hu
  · simp [WeightedShifting.coef, E, move, absDet_neg, absDet_ne_zero]
theorem of_model {W} (hW : W ∈ whittakerModel (conjRep π) L.ψ⁻¹) : ∃ (ℓ : compactSpace L f.n →ₗ[ℂ] V) (y : Conj V),
    (∀ h φ, ℓ (compactRep L _ h φ) = π h (ℓ φ)) ∧ ∀ φ, inn b y (ℓ φ) = total L (φ.1 * W) := by
  obtain ⟨Λ, y, hΛ, rfl⟩ := hW
  have M := s_model K _ _ _ _ _ c
  let ω : Conj V →ₗ[ℂ] whittakerSubmodule f.n L.ψ⁻¹ := (LinearMap.pi fun g => Λ ∘ₗ conjRep π g).codRestrict _ fun y => (Injective.whittaker (Injective.component c M.1) hΛ y).1
  have E (h y) : ω (conjRep π h y) = move h (ω y) := Subtype.ext (funext fun g => congrArg Λ (DFunLike.congr_fun ((conjRep π).map_mul g h) y).symm)
  obtain ⟨σ, hσ⟩ := (inn b).flip.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (injective_inn_flip b))
  let ℓ := σ ∘ₗ (pairing L _ ∘ₗ ω).flip
  have R (φ y) : inn b y (ℓ φ) = pairing L _ (ω y) φ := by
    let l : Module.Dual ℂ V := ⟨⟨fun y => conj (pairing L _ (ω y) φ), fun y z => (congrArg conj (((pairing L _ ∘ₗ ω).flip φ).map_add y z)).trans (map_add _ _ _)⟩, fun a y => by
      rw [Injective.conj_smul a y]; exact (congrArg conj (((pairing L _ ∘ₗ ω).flip φ).map_smul (conj a) y)).trans (by rw [smul_eq_mul, map_mul, conj_conj]; rfl)⟩
    obtain ⟨t, t0, ht⟩ := φ.2.1.2
    obtain ⟨z, hz⟩ := (Coeffs.riesz M.2 b hb l).1 (Subgroup.isOpen_mono (H₁ := congr v f.n t) (H₂ := (MulAction.stabilizer (Module.End ℂ _)ˣ l).comap π.dual.toHomUnits)
      (fun k hk => LinearMap.ext fun y => congrArg conj (by
        rw [← pairing_move k⁻¹ (ω y), ← E k⁻¹ y, show compactRep L _ k⁻¹ φ = φ from Subtype.ext (funext (smoothOfLevel_iff.1 ht _ (inv_mem hk)))]; rfl)) (isOpen_Kl t0))
    have : (pairing L _ ∘ₗ ω).flip φ = (inn b).flip z := LinearMap.ext fun y => (conj_conj _).symm.trans ((congrArg conj (hz y)).trans (b.conj_inner_symm _ _))
    rw [show ℓ φ = z from (congrArg σ this).trans (DFunLike.congr_fun hσ z)]
    exact (DFunLike.congr_fun this y).symm
  refine ⟨ℓ, y, fun h φ => injective_inn_flip b (LinearMap.ext fun y => ?_), fun φ => R φ y⟩
  obtain ⟨y, rfl⟩ := ((conjRep π).apply_bijective h).2 y
  simp only [LinearMap.flip_apply, hb, R, E, pairing_move]

omit hb
theorem equation (F : Factors K) (std : IsStandard L.μ L.ψ) {D} (hD : IsDif D) {h : Form K} {Y} (eh : Eigen h) (lt : f.n < h.n) (hY : IsProduct h f Y) (x : ℝ)
    {d} (hd : d ∈ rankinSelbergData (model h L.ψ) (whittakerModel (conjRep π) L.ψ⁻¹)) : Converges L.μ L.ϖ h.n (d.left lt.le) ∧
    times v (numer v D Y x) (fun k => total L ({g | degree g = k}.indicator (near L _ f.n d.W) * fun g => absDet g x * d.W' g)) =
      times v (denom v Y x) fun k => total L ({g | degree g = k}.indicator (far L _ f.n d.W) * fun g => absDet g x * d.W' g) := by
  have ef := (s_model K _ _ _ _ _ c).1
  obtain ⟨⟨V₁, π₁, c₁, m₁⟩, m⟩ := hd
  have hY' : Has Y (product h (bar f)) := ⟨hY.1, (hY.2.and (TwistAndDualComponents.sat_bar ef)).mono fun u a => by rw [product, ← a.2]; exact a.1⟩
  have r : lr (product h (bar f)) v = lr (systemOf Y) v := by
    rw [(GodementJacquetLocalFactors.free K).2.sum Y _ v hY', (GodementJacquetLocalFactors.free K).2.sum Y (systemOf Y) v ⟨hY.1, (hY.2.and (ArtinMapAndLocalConstantLaws.members hY).2).mono fun u a => (congrArg _ a.2).mp a.1⟩]
  obtain ⟨e, he, H⟩ := (F h (bar f) lt.le eh (bar_eigen ef)).2 Y D v _ _ _ _ _ π₁ _ _ _ hY' hD std L.unif c₁ (Injective.component c ef)
  obtain ⟨G, G', a, a', E⟩ := H.equation d ⟨m₁, m⟩
  rw [r] at a a'
  obtain ⟨y, hy⟩ := GodementJacquetLocalFactors.Model.exists_ne (Injective.component c ef).irr
  have e2 : e * e = 1 := smul_left_injective ℂ hy (by simpa [he, smul_smul] using (DFunLike.congr_fun ((conjRep π).map_mul (-1) (-1)) y).symm)
  have sg (g) : d.W' (g * (-1) ^ (h.n - 1)) = e ^ (h.n - 1) * d.W' g := by
    obtain ⟨⟨Λ, z, -, e'⟩, -⟩ := m
    simp [e', WeightedShifting.coef, show conjRep π (-1) = e • 1 from he, smul_pow]
  have g := shift_mem ((s_laurent K v).mul _ (epsilon_mem Y D) _ a.1) x
  refine ⟨a.2.1, (SeriesExpansions.times_eq (numer_mem _ _ _) g _ (1 / 2 - x) fun s hs => ?_).trans (SeriesExpansions.times_eq (denom_mem _ _) g _ (1 / 2 - x) fun s hs => ?_).symm⟩
  · have : 0 < (s + x).re := by simp [hs]
    exact ⟨_, shells_near lt d x a.2.1 this, by rw [Pi.mul_apply, a.2.2 _ this, numer, mul_assoc]⟩
  · have : 0 < (1 - (s + x)).re := by norm_num [hs]
    refine ⟨_, shells_far lt d x sg a'.2.1 this, ?_⟩
    rw [denom, ← eul_flip, mul_left_comm, ← show G' _ = _ from a'.2.2 _ this, E, ← mul_assoc, ← mul_assoc, ← mul_pow, e2, one_pow, one_mul, Pi.mul_apply]
omit c [AdeleTopologyProperties K] in
theorem times_shell {m} (P) (A : GLv v m → ℂ) (k) (g) : coeff v P (k - degree g) * A g = times v P (fun j => {g | degree g = j}.indicator A) k g := by
  rw [times, Finsupp.sum, Finset.sum_apply, Finset.sum_eq_single (k - degree g) (fun j _ n => by simp [show degree g ≠ k - j by omega]) fun n => by simp [Finsupp.notMem_support_iff.1 n]]
  simp
end ShellInnerProducts
open ShellInnerProducts StandardInductionStep

theorem s_ends [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_ends K := fun k F v L D f x τ std hD S => by
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  obtain ⟨_, -, _, A⟩ := s_laws
  have I := inverts std hD (GodementJacquetLocalFactors.epsilon K ((A K).1 k).2.1.2.1) S
  obtain ⟨π, i, c, S⟩ := S
  obtain ⟨b, -, hb⟩ := (s_coeffs K (s_model K) _ _ _ _ _ c).form
  refine ⟨(inverts_iff L).2 ⟨numer_mem _ _ _, denom_mem _ _, ?_⟩, fun P Q x0 H => ?_, fun h Y eh lt hY => ?_⟩
  · obtain ⟨y, hy⟩ := GodementJacquetLocalFactors.Model.exists_ne c.irr
    exact ⟨inn b y, fun z => hy (b.definite y (DFunLike.congr_fun z y)), fun y => (I y).mono fun r a => a _⟩
  · obtain ⟨p, q, l, l0, H⟩ := (inverts_iff L).1 H
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 l0
    obtain ⟨r, a, a'⟩ := ((I y).and (H y)).exists
    exact x0 ▸ cross (numer_mem _ _ _) (denom_mem _ _) p q hy (a l) a'
  have M := (models K v L std h eh 1)
  simp only [mulShift_one'] at M
  have T {ℓ : (GLv v f.n → ℂ) →ₗ[ℂ] τ.V} {y W W'} (hW : W ∈ model h L.ψ) (e : ∀ φ : compactSpace L f.n, inn b y (ℓ φ) = total L (φ.1 * W')) (P Q k) :
      inn b y (ℓ fun g => coeff v P (k - degree g) * near L f.n f.n W g - coeff v Q (k - degree g) * far L f.n f.n W g) =
        times v P (fun k => total L ({g | degree g = k}.indicator (near L _ f.n W) * W')) k - times v Q (fun k => total L ({g | degree g = k}.indicator (far L _ f.n W) * W')) k := by
    have := (s_shells L _ W (M.2.2 W hW).1).2 f.n ⟨f.pos, lt⟩
    simp only [times_shell, ← Pi.sub_def, map_sub, times_map, fun k => e ⟨_, (this (near L _ f.n) (by simp)).1 k⟩, fun k => e ⟨_, (this (far L _ f.n) (by simp)).1 k⟩]
  refine ⟨⟨numer_mem _ _ _, denom_mem _ _, fun ℓ hℓ W hW k => injective_inn_flip b (LinearMap.ext fun y => ?_)⟩, fun P Q x0 ⟨p, q, H⟩ => ?_⟩
  · obtain ⟨W', m, e⟩ := to_model c hb (ℓ := ℓ ∘ₗ Submodule.subtype _) (fun g φ => (hℓ _ φ.2 g).trans (by rw [S]; rfl)) y
    rw [LinearMap.flip_apply, T hW e, (equation c F std hD eh lt hY (-x) (d := ⟨W, W', 0⟩) ⟨hW, m, .const 0, .zero⟩).2]
    simp
  have ef := (s_model K _ _ _ _ _ c).1
  have M' := (models K v L std _ (bar_eigen ef) (-1))
  simp only [mulShift_neg_one] at M'
  obtain ⟨W, m, n⟩ := M.1
  obtain ⟨W', m', n'⟩ := M'.1
  obtain ⟨d, hd, e⟩ := (monomials K v L _ _ lt.le W W' 0 f.pos (M.2.2 W m).1 (M'.2.2 W' m').1 n n').1
  rw [(M.2.2 W m).2.1 n, show translates W' = _ from ((M'.2.2 W' m').2.1 n').trans (M'.2.1 _ _ _ (Injective.component c ef)).symm] at hd
  obtain ⟨ℓ₀, y, eq, val⟩ := of_model c hb hd.2.1
  obtain ⟨ℓ, rfl⟩ := ℓ₀.exists_extend
  obtain ⟨C, E⟩ := equation c F std hD eh lt hY 0 hd
  have N {P} (p : P ∈ laurent v) := SeriesExpansions.times_eq p p _ 1 fun s hs => ⟨_, shells_near lt d 0 C (by simp [hs]), by simp [e]⟩
  simp only [absDet_zero, one_mul] at E N
  refine (cross (denom_mem _ _) (numer_mem _ _ _) q p one_ne_zero (fun k => by rw [← E, N (numer_mem _ _ _), mul_one]) fun k => ?_).symm
  rw [← N p, mul_one, eq_comm, ← sub_eq_zero, ← T hd.1 val, H ℓ (fun φ a g => (eq g ⟨φ, a⟩).trans (by simp [S, x0, absDet_zero])) _ hd.1, map_zero]

end GeneralLinearForms.Deligne
