import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.Subquotients

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
section
variable {R G : Type} [CommRing R] [Group G] (M : FiniteLengthSystem.{0} R) (α : FiniteLengthSystem.Act G M) (ι : Type) [Fintype ι] [Nonempty ι]
def RankNormalisedSubobject : Type := (M.rescale (card ι : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 card_ne_zero))).Sub ι
instance : RkLat (RankNormalisedSubobject M ι) := inferInstanceAs (RkLat ((M.rescale _ _).Sub ι))
def RankNormalisedSubobject.e : RankNormalisedSubobject M ι ≃o M.Sub ι := ⟨Equiv.refl _, Iff.rfl⟩
variable {M ι}
theorem RankNormalisedSubobject.val_e (x : RankNormalisedSubobject M ι) : val x = (card ι : ℝ)⁻¹ * lg (RankNormalisedSubobject.e M ι x) := (length_rescale₂ M _ _ _).trans (by simp; rfl)
theorem RankNormalisedSubobject.mass (m : M.mass = 1) : AbcFoundations.mass (RankNormalisedSubobject M ι) = 1 := by
  rw [AbcFoundations.mass, RankNormalisedSubobject.val_e, OrderIso.map_top, length_top_eq, m, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero)]
def RankNormalisedSubobject.vm (f : M.Sub ι →o M.Sub ι) (h : ∀ x, lg (f x) = lg x) : LengthPreservingMonotoneMap (RankNormalisedSubobject M ι) (RankNormalisedSubobject M ι) :=
  have hv : ∀ x : RankNormalisedSubobject M ι, val (L := RankNormalisedSubobject M ι) (f x) = val x := fun x => (RankNormalisedSubobject.val_e _).trans ((congrArg _ (h x)).trans (RankNormalisedSubobject.val_e _).symm)
  ⟨f, hv, RkLat.eq_top_of_val (hv ⊤).ge⟩
variable (ι)
def RankNormalisedSubobject.rnV (g : G) : LengthPreservingMonotoneMap (RankNormalisedSubobject M ι) (RankNormalisedSubobject M ι) := RankNormalisedSubobject.vm ⟨rnR α g, fun _ _ => Hom.mono _⟩ (α.lg g ι)
def RankNormalisedSubobject.piV (ν : Type) [Fintype ν] [Nonempty ν] : LengthPreservingMonotoneMap (FamT (weightAux ν) ν (RankNormalisedSubobject M ι)) (RankNormalisedSubobject M (ι × ν)) where
  f := ⟨fun x => (RankNormalisedSubobject.e M _).symm (Sub.pi fun q => RankNormalisedSubobject.e M ι (x q)), fun _ _ h => Sub.pi_mono h⟩
  hv x := by
    change val ((RankNormalisedSubobject.e M _).symm _) = (card ν : ℝ)⁻¹ * ∑ q, val (x q)
    simp only [RankNormalisedSubobject.val_e, OrderIso.apply_symm_apply, length_pi₂, ← Finset.mul_sum, card_prod, Nat.cast_mul, mul_inv]; ring
  ht := Sub.pi_top
def RankNormalisedSubobject.grV (d : ι → ℕ) (s : ι → G) : LengthPreservingMonotoneMap (RankNormalisedSubobject M ι) (RankNormalisedSubobject M ι) :=
  if h : ∀ a a', d a = d a' → s a = s a' then RankNormalisedSubobject.vm ⟨gradedTranslateSubmodule α d s, fun _ _ => gradedTranslateSubmodule_mono⟩ fun _ => length_graded_over_ring h else identityValuationMap _
end
variable (b : Base) {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {M : ∀ j, FiniteLengthSystem.{0} (R j)} (α : ∀ j, FiniteLengthSystem.Act (G j) (M j))
  (m : ∀ j, (M j).mass = 1)
include m in
theorem exists_ultraproduct_rankLattice (ι : ExponentialSizeIndexSets b) : ∃ (N : Type) (_ : RkLat N), Nonempty (RkLat.IsUltra b.U (fun j => RankNormalisedSubobject (M j) (ι.ι j)) N) :=
  RkLat.exists_ultra b.U _ 1 fun j => (RankNormalisedSubobject.mass (m j)).le
variable {b}
include m in
theorem ex_op {ι κ : ExponentialSizeIndexSets b} {N N' : Type} [RkLat N] [RkLat N'] (U : RkLat.IsUltra b.U (fun j => RankNormalisedSubobject (M j) (ι.ι j)) N)
    (U' : RkLat.IsUltra b.U (fun j => RankNormalisedSubobject (M j) (κ.ι j)) N') (θ : Mat R κ ι)
    (h : ι.Lil fun j => card (ι.ι j) + card (κ.ι j) - 2 * lg ((⊤ : (M j).Sub _).map (θ j) : (M j).Sub _)) :
    ∃ f : LengthPreservingMonotoneMap N N', ∀ x, f.f (U.cls x) = U'.cls fun j => (RankNormalisedSubobject.e _ _).symm ((RankNormalisedSubobject.e _ _ (x j)).map (θ j)) := by
  have r := fun j => And.intro ((length_map_le₆ (θ j) ⊤).trans (sub_length_le_card (m j) _)) (sub_length_le_card (m j) ((⊤ : (M j).Sub _).map (θ j)))
  have s : ι.Sim κ := ExponentialSizeIndexSets.Lil.abs_le h (.of_forall fun j => by
    have := r j; refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_abs_self _) <;> linarith)
  obtain ⟨f, hf, -⟩ := U.exists_map U' (fun j x => (RankNormalisedSubobject.e _ _).symm ((RankNormalisedSubobject.e _ _ x).map (θ j))) 2 (s.le.mono fun j a =>
    ⟨fun _ _ l => Sub.map_mono _ l, fun x y l => by
      replace l := (RankNormalisedSubobject.e _ _).monotone l
      have d := d1_map (θ j) (RankNormalisedSubobject.e _ _ y) (RankNormalisedSubobject.e _ _ x)
      rw [ValLat.d1_of_le (L := FiniteLengthSystem.Sub (M j) _) (Sub.map_mono (θ j) l), ValLat.d1_of_le l] at d
      simp only [RankNormalisedSubobject.val_e, OrderIso.apply_symm_apply, ← mul_sub, ← mul_assoc]
      refine mul_le_mul ?_ d (sub_nonneg.2 (sub_length_mono (Sub.map_mono _ l))) (by positivity)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (κ.pos j) (ι.pos j)]; linarith [a.2]⟩)
  have hv : ∀ x, val (f x) = val x := U.surj.forall.2 fun x => by
    rw [hf]
    refine sub_eq_zero.1 (tendsto_nhds_unique ((U'.tendsto_val _).sub (U.tendsto_val x)) (squeeze_zero_norm (fun j => ?_) h))
    have := share_le (ι.pos j) (κ.pos j) one_pos (r j).1 (r j).2 (sub_length_nonneg _) ((sub_length_le_card (m j) _).trans_eq (mul_one _).symm) (length_map_le₆ _ _)
      ((length_le_length_map_add_colength (m j) (θ j) (RankNormalisedSubobject.e _ _ (x j))).trans_eq (by rw [mul_one]))
    simpa only [Real.norm_eq_abs, mul_one, RankNormalisedSubobject.val_e, OrderIso.apply_symm_apply] using this
  have q : ∀ {ι : ExponentialSizeIndexSets b} {N : Type} [RkLat N] (U : RkLat.IsUltra b.U (fun j => RankNormalisedSubobject (M j) (ι.ι j)) N), AbcFoundations.mass N = 1 := fun U =>
    tendsto_nhds_unique U.tendsto_mass (tendsto_const_nhds.congr fun j => (RankNormalisedSubobject.mass (m j)).symm)
  exact ⟨⟨f, hv, RkLat.eq_top_of_val ((q U').trans ((hv ⊤).trans (q U)).symm).le⟩, hf⟩
variable (b)
@[reducible] def UltrafilterModuleSystem.of : UltrafilterModuleSystem b R G :=
  letI := fun ι => (exists_ultraproduct_rankLattice b m ι).choose_spec.choose
  { M := M, mass := m, a := α, rk := fun {j _ _ _ _} θ => lg ((⊤ : (M j).Sub _).map θ : (M j).Sub _), rk_eq := fun _ => rfl
    T := fun ι j => RankNormalisedSubobject (M j) (ι.ι j), e := RankNormalisedSubobject.e _ _, val_e := RankNormalisedSubobject.val_e
    mp := fun θ => ⟨fun x => (RankNormalisedSubobject.e _ _).symm ((RankNormalisedSubobject.e _ _ x).map θ), fun _ _ l => Sub.map_mono _ l⟩, e_mp := fun _ _ => rfl
    rnV := fun _ j => RankNormalisedSubobject.rnV (α j) _, e_rn := fun _ _ => rfl, piV := fun _ _ _ => RankNormalisedSubobject.piV _ _, e_pi := fun _ => rfl
    cpV := fun ι ν j s => (RankNormalisedSubobject.piV _ _).comp ((famV (P := fun _ => ν.ι j) (fun _ q => RankNormalisedSubobject.rnV (α j) _ (s q)) 0).comp
      (Gr.diag (fun _ => ν.ι j) (fun _ => RankNormalisedSubobject (M j) (ι.ι j)) 0))
    cp_eq := fun _ _ => rfl
    grV := fun _ j => RankNormalisedSubobject.grV (α j) _, e_gr := fun d s x h => by rw [RankNormalisedSubobject.grV, dif_pos h]; rfl
    N := fun ι => (exists_ultraproduct_rankLattice b m ι).choose, U := fun ι => (exists_ultraproduct_rankLattice b m ι).choose_spec.choose_spec.some
    opV := fun θ h => (ex_op m _ _ θ h).choose, op_cls := fun θ h => (ex_op m _ _ θ h).choose_spec }
def UltrafilterModuleSystem.vm {R' G' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] {b : Base} (S : UltrafilterModuleSystem b R G) (S' : UltrafilterModuleSystem b R' G') {ι : ExponentialSizeIndexSets b} {j : ℕ}
    (r : (S.M j).Sub (ι.ι j) →o (S'.M j).Sub (ι.ι j)) (h : ∀ x, lg (r x) = lg x) : LengthPreservingMonotoneMap (S.T ι j) (S'.T ι j) :=
  have hv : ∀ x, val (S'.e.symm (r (S.e x))) = val x := fun x => by rw [S'.val_e, S.val_e, OrderIso.apply_symm_apply, h]
  ⟨⟨fun x => S'.e.symm (r (S.e x)), fun _ _ l => S'.e.symm.monotone (r.monotone (S.e.monotone l))⟩, hv,
    RkLat.eq_top_of_val (S'.mass_T.trans ((hv ⊤).trans S.mass_T).symm).le⟩

end JetModuleSystems
