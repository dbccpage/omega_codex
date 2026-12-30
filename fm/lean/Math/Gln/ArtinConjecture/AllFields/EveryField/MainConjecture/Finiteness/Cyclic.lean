import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Family
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Polynomial
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (O : Type) [CommRing O] [IsScal p O] {A : Set (Place p)} {S : F.Lev} {i : ℕ} {α : F.G → ZMod (p ^ i)}
  (hα : α ∈ (wildLev F).homs (ZMod (p ^ i))) (triv : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → α g = 0)
include hα triv

theorem isLocPt_diag {C : Type} [CommRing C] [IsCNL C] (pm : (p : C) ∈ maximalIdeal C) {l : Fin (n + 1) → C} (one : ∀ k, l k - 1 ∈ maximalIdeal C)
    (pow : ∀ k, l k ^ p ^ i = 1) : IsLocPt (.std F A) S (diagPt (.std F A) fun k g => l k ^ (α g).val) := by
  have lc : IsLocallyConstant α := (IsLocallyConstant.iff_continuous _).2
    (((wildLev F).mem_homs_iff_continuous (.of_isPGroup (.of_card (n := i) (by simp)))).1 hα).2.1
  have tr (d : Fin (n + 1) → C) : Matrix.diagonal d ∈ Gal.tri n C true := fun a b o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Gal.Out] at o)
  have : CyclicFiniteness.Pre S A 0 (fun g => .diagonal fun k => l k ^ (α g).val) ((Gal.Frame.std F A).o n C).k 0 := by
    refine ⟨pm, fun _ => zero_mem _, fun g => by simp [FlagPathCongruence.MatCongruent, Ideal.Quotient.eq.2 (one _)], fun g h => ?_,
      fun a b => .of_isLocallyConstant (lc.comp fun x => Matrix.diagonal (fun k => l k ^ x.val) a b), fun g m => by simp [CyclicFiniteness.homs_unr (CyclicFiniteness.homs_le hα (Gal.wildLev_le S)) m],
      fun v w g m => by simp [triv _ w g m], Gal.FlagPaths.uni_o _, fun _ _ => rfl, fun _ => rfl, fun _ _ => zero_mem _,
      fun w d => by simp [CyclicFiniteness.homs_unr hα ⟨_, d.not_wild, (Gal.isTau_tau d.not_wild).1.1.1⟩, Gal.orderPolyShift], fun _ _ => rfl⟩
    simp only [Gal.triangularAlgebraMul_eq_mul_of_triangular _ (tr _) (tr _), Matrix.diagonal_mul_diagonal, hα.1, ZMod.val_add, ← pow_eq_pow_mod _ (pow _), pow_add]
  exact this.pt 0 rfl (by simp [Gal.groupLaw₂, Gal.defect_tri _ (tr _) (tr _)]) (fun _ => .const 0) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => zero_mem _

theorem cyclic_eq (hF : F.IsBase (n + 1) A) (dp : S.IsDeep) (onto : α = 0 ∨ Function.Surjective α) : ∃ S₁ ≥ S, S₁.IsDeep ∧ ∀ T ≥ S₁,
    ∀ (Λ C : Type) [CommRing Λ] [IsCNL Λ] [Algebra O Λ] [CommRing C] [IsCNL C] [Algebra O C] (P : GPt F n Λ) (z z₀ : Λ →ₐ[O] C) (s : F.G) (l : Fin (n + 1) → C),
      IsUniv O (.std F A) T P → IsLocalHom z → IsLocalHom z₀ → IsLocPt (.std F A) S (P.map z) → (P.map z).η = 0 →
      (∀ g, α g = 0 → ((P.map z).x g).y = 1) → (α = 0 ∨ α s = 1) → ((P.map z).mat s).charpoly = ∏ k, (X - Polynomial.C (l k)) →
      (∀ k, l k - 1 ∈ maximalIdeal C) → ∏ k, (X - Polynomial.C (l k)) ∣ X ^ p ^ i - 1 → P.map z₀ = diagPt (.std F A) (fun k g => l k ^ (α g).val) →
      ∀ r, ((pointData P).hom O).toRingHom.IsIntegralElem r → z r = z₀ r := by
  obtain ⟨S₁, le, deep, l1, β, hβ⟩ := CyclicFiniteness.exists_isLift hF.f1 dp hα triv onto
  refine ⟨S₁, le, deep, fun T lT Λ C _ _ _ _ _ _ P z z₀ s l U lz lz₀ pt η ker gen cp one dv e₀ r int => ?_⟩
  have sh (t) (y : Gal.Mat n C) : (Gal.toMat t (y - 1)).charpoly = (Gal.toMat t y).charpoly.comp (X + 1) := by
    simpa only [← Gal.Ot.mat_of, map_sub, Gal.Ot.of_one, map_one] using (Gal.toMat t y).charpoly_sub_scalar 1
  have dv' : (∏ k, (X - Polynomial.C (l k))).comp (X + 1) ∣ (X + 1) ^ p ^ i - 1 := by
    simpa only [coe_compRingHom_apply, sub_comp, pow_comp, X_comp, one_comp] using _root_.map_dvd (compRingHom (X + 1)) dv
  have dg (t) : (Gal.toMat t (.diagonal l)).charpoly = ∏ k, (X - Polynomial.C (l k)) := by rw [CyclicFiniteness.toMat_diag, Matrix.charpoly_diagonal]
  rw [GPt.mat] at cp
  refine CyclicFiniteness.eq_of_charpoly hF.f1 l1 deep hα hβ lT U lz lz₀ (Z := ((P.map z).x s).y - 1) (Z' := .diagonal l - 1)
    ⟨⟨pt.1.mono le, pt.2, pt.3⟩, η, fun a b => pt.mem (.y s a b), fun g => ?_, by rwa [sh, cp]⟩ ?_ (by rw [sh, sh, cp, dg]) int
  · rw [map_sub, Gal.Ot.of_one, sub_add_cancel]
    let y := (CyclicFiniteness.gy _).comp (Gal.Univ.hom pt.1.1)
    refine (y.eq_iff.2 (ker _ ((CyclicFiniteness.toHom hα).eq_iff.1 ?_)) : y g = _).trans (map_pow y s _)
    rw [map_pow]
    change α g = (α g).val • α s
    obtain e | e := gen <;> simp [e]
  rw [e₀]
  refine ⟨isLocPt_diag hα triv pt.p_mem one fun k => ?_, rfl, fun a b => ?_, fun g => ?_, by rwa [sh, dg]⟩
  · simpa [sub_eq_zero] using dvd_iff_isRoot.1 ((Finset.dvd_prod_of_mem (fun k => X - Polynomial.C (l k)) (Finset.mem_univ k)).trans dv)
  · obtain rfl | e := eq_or_ne a b
    exacts [by simpa using one a, by simp [e]]
  have tr (d : Fin (n + 1) → C) : Matrix.diagonal d ∈ Gal.tri n C true := fun a b o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Gal.Out] at o)
  rw [map_sub, Gal.Ot.of_one, sub_add_cancel]
  change Matrix.diagonal (fun k => l k ^ (α g).val) = Gal.opow 0 (.diagonal l) (α g).val
  induction (α g).val with
  | zero => simp
  | succ m ih => simp only [Gal.opow_succ, ← ih, Gal.triangularAlgebraMul_eq_mul_of_triangular _ (tr _) (tr _), Matrix.diagonal_mul_diagonal, pow_succ]

end ArtinAllFields.EF.MC.TupleFiniteness
