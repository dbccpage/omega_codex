import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Numbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.FiniteSubalgebras
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.Tr
open ArtinSoluble.CA RankInduction₂ IsLocalRing Polynomial Function
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p N k : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ : Type} [CommRing W] [CommRing A] [CommRing B]

theorem monic_rootPolynomial [Nontrivial A] (r : Fin (k + 1) → A) : RankInduction₂.Summands₂.Mon k (NumberedRoots.rt r) :=
  have h := (isMonicOfDegree_iff _ _).1 (NumberedRoots.isMonicOfDegree_rt r); ⟨h.1, h.2⟩

theorem eval_mod [Nontrivial A] (r : Fin (k + 1) → A) (P : A[X]) (i) : ∑ j : Fin (k + 1), (P %ₘ NumberedRoots.rt r).coeff j * (r i - 1) ^ j.1 = P.eval (r i - 1) := by
  have z : (NumberedRoots.rt r).eval (r i - 1) = 0 := by rw [NumberedRoots.rt, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [← show (P %ₘ NumberedRoots.rt r).eval (r i - 1) = P.eval (r i - 1) from eval₂_modByMonic_eq_self_of_root z]
  conv_rhs => rw [← (monic_rootPolynomial r).poly_mod P]
  simp [RankInduction₂.poly, eval_finsetSum]

theorem eval_poly (y : Datum N A S) (v x) : (y.poly v).eval x = ∑ j, y.η v j * x ^ j.1 := NumberedRoots.map_poly y (.id A) v x

def part (y : Datum N A S) (e : Fin (k + 1) → Fin N) : Datum (k + 1) A S :=
  ⟨fun i => y.δ (e i), fun v j => (y.poly v %ₘ NumberedRoots.rt fun i => (y.δ (e i) v.φ).1).coeff j, fun v => Sh.esym fun i => (y.δ (e i) v.φ).1⟩

theorem map_η [Nontrivial A] (y : Datum N A S) (e : Fin (k + 1) → Fin N) (f : A →+* B) (v j) :
    f ((part y e).η v j) = ((∑ i, Polynomial.C (f (y.η v i)) * X ^ i.1) %ₘ NumberedRoots.rt fun i => f (y.δ (e i) v.φ).1).coeff j := by
  dsimp only [part]
  rw [← coeff_map, map_modByMonic _ (monic_rootPolynomial _).monic, NumberedRoots.map_rootPolynomial]
  simp [Datum.poly, Polynomial.map_sum]

theorem small_and_numbered_part [IsLocalRing A] {y : Datum N A S} (sm : y.Small) (nb : y.Numbered) (e : Fin (k + 1) → Fin N) : (part y e).Small ∧ (part y e).Numbered := by
  refine ⟨⟨fun _ => sm.δ _, fun v j => (residue_eq_zero_iff _).1 ?_⟩, fun _ => rfl, fun v i => (nb.τ v (e i)).trans ?_⟩
  · have := fun i => (residue_eq_zero_iff _).2 (sm.η v i)
    rw [map_η]; simp [this]
  · rw [eval_poly (part y e)]; exact congrArg _ (eval_mod (fun i => (y.δ (e i) v.φ).1) _ i).symm

theorem inv_chart [IsLocalRing A] (φ τ : Fin (k + 1) → Aˣ) {η : Fin (k + 1) → A} (m : ∀ j, η j ∈ maximalIdeal A) (h : ∀ i, (τ i).1 = 1 + ∑ j, η j * ((φ i).1 - 1) ^ j.1) :
    ∃ θ : Fin (k + 1) → A, (∀ j, θ j ∈ maximalIdeal A) ∧ ∀ i, (τ i)⁻¹.1 = 1 + ∑ j, θ j * ((φ i)⁻¹.1 - 1) ^ j.1 := by
  let R := (aeval (R := A) fun i => (φ i)⁻¹.1 - 1).range
  have mem (x) : x ∈ R ↔ ∃ P : A[X], ∀ i, P.eval ((φ i)⁻¹.1 - 1) = x i := by simp [R, funext_iff]
  clear_value R
  have lo : IsLocalHom (algebraMap R (Fin (k + 1) → A)) :=
    RingHom.IsIntegral.isLocalHom (fun x => (IsIntegral.of_finite A x).tower_top (A := R)) Subtype.val_injective
  have inv (u : Fin (k + 1) → Aˣ) (h : (fun i => (u i).1) ∈ R) : (fun i => (u i)⁻¹.1) ∈ R := by
    obtain ⟨x, e⟩ := (lo.1 ⟨_, h⟩ (Pi.isUnit_iff.2 fun i => (u i).isUnit)).exists_right_inv
    rw [show (fun i => (u i)⁻¹.1) = x.1 from funext fun i => Units.inv_eq_of_mul_eq_one_right (congrArg (·.1 i) e)]; exact x.2
  simp only [mem] at inv
  obtain ⟨P, hP⟩ := inv (fun i => (φ i)⁻¹) ⟨X + 1, by simp⟩
  obtain ⟨Q, hQ⟩ := inv τ ⟨1 + ∑ j, Polynomial.C (η j) * (P - 1) ^ j.1, by simp [eval_finsetSum, hP, h]⟩
  refine ⟨fun j => ((-Q * ∑ j, Polynomial.C (η j) * (P - 1) ^ j.1) %ₘ NumberedRoots.rt fun i => (φ i)⁻¹.1).coeff j, fun j => (residue_eq_zero_iff _).1 ?_, fun i => ?_⟩
  · have := fun i => (residue_eq_zero_iff _).2 (m i)
    rw [← coeff_map, map_modByMonic _ (monic_rootPolynomial _).monic]; simp [Polynomial.map_sum, this]
  · rw [eval_mod (fun i => (φ i)⁻¹.1) _ i]
    simp only [eval_mul, eval_neg, eval_finsetSum, eval_C, eval_pow, eval_sub, eval_one, hP, hQ, inv_inv]
    linear_combination (τ i).inv_mul - (τ i)⁻¹.1 * h i

theorem exists_dual [IsLocalRing A] {y : Datum (k + 1) A S} (sm : y.Small) (nb : y.Numbered) (s : Bool) :
    ∃ z : Datum (k + 1) A S, z.Small ∧ z.Numbered ∧ ∀ i a, z.δ i a = bif s then y.δ i a else (y.δ i.rev a)⁻¹ := by
  cases s; swap
  · exact ⟨y, sm, nb, fun _ _ => rfl⟩
  choose θ m h using fun v : Tame S => inv_chart (fun i => y.δ i.rev v.φ) (fun i => y.δ i.rev v.τ) (sm.η v) fun i => by rw [nb.τ, eval_poly]
  refine ⟨⟨fun i => (y.δ i.rev)⁻¹, θ, fun v => Sh.esym fun i => (y.δ i.rev v.φ)⁻¹.1⟩, ⟨fun i a u => sm.δ i.rev a ?_, m⟩,
    ⟨fun _ => rfl, fun v i => by rw [eval_poly]; exact h v i⟩, fun _ _ => rfl⟩
  simpa [sub_mul] using (u.mul (y.δ i.rev a).isUnit).neg

def HasValuesInSubring (y : Datum N A S) (T : Subring A) : Prop := (∀ i a, (y.δ i a).1 ∈ T) ∧ ∀ v i, y.η v i ∈ T

theorem exists_disc [IsCNL W] [IsCNL A] (c : W →+* A) [IsLocalHom c] (hp : (p : A) ∈ maximalIdeal A) {y : Datum N A S} (sm : y.Small) {T} (h : HasValuesInSubring y T) :
    ∃ (σ : Type) (_ : Finite σ) (s : MvPowerSeries σ W →+* A), IsLocalHom s ∧ (∀ w, s (.C w) = c w) ∧ (∀ k, s (.X k) ∈ T) ∧ HasValuesInSubring y s.range := by
  obtain ⟨t, ht⟩ := ParallelLoci.FiniteHeckeLoci.exists_gens (fun a : S.H => a) hp
  obtain ⟨s, l, hc, x, -⟩ := NumberedRoots.ps_ex c (Sum.elim (fun a : Fin N × t => (y.δ a.1 a.2.1).1 - 1) fun a : Tame S × Fin N => y.η a.1 a.2)
    (Sum.rec (fun _ => sm.δ _ _) fun _ => sm.η _ _)
  refine ⟨_, inferInstance, s, l, hc, fun k => ?_, fun i => ht s ((Units.coeHom A).comp (y.δ i)) (sm.δ i) fun a m => ⟨.X (.inl (i, ⟨a, m⟩)) + 1, ?_⟩,
    fun v i => ⟨_, x (.inr (v, i))⟩⟩
  · rw [x]; cases k; exacts [T.sub_mem (h.1 _ _) T.one_mem, h.2 _ _]
  · rw [s.map_add, s.map_one, x]; exact sub_add_cancel _ _

theorem descend (j : B →+* A) (inj : Injective j) {y : Datum N A S} (sm : y.Small) (nb : y.Numbered) (h : HasValuesInSubring y j.range) :
    ∃ z : Datum N B S, z.Small ∧ z.Numbered ∧ ∀ i a, Units.map j.toMonoidHom (z.δ i a) = y.δ i a := by
  simp only [HasValuesInSubring, RingHom.mem_range] at h
  choose δ hδ using h.1
  choose η hη using h.2
  refine ⟨⟨fun i => MonoidHom.toHomUnits ⟨⟨δ i, inj (by simp [hδ])⟩, fun _ _ => inj (by simp [hδ])⟩, η, fun v => Sh.esym fun i => δ i v.φ⟩,
    ⟨fun i a u => sm.δ i a (by simpa [hδ] using u.map j), fun v i u => sm.η v i (hη v i ▸ u.map j)⟩, ⟨fun _ => rfl, fun v i => inj ?_⟩, fun i a => Units.ext (hδ i a)⟩
  simpa [eval_poly, hδ, hη] using nb.τ v i

theorem mem_range_of_series_generators [IsCNL W] [IsCNL B] [Finite σ] {τ : Type} (G : Ser (OO W) τ →+* B) (lo : IsLocalHom G) (h : OO (MvPowerSeries σ W) →+* B)
    (c : ∀ c : StageIndex₂ → W, h (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = G (algebraMap _ _ (ultraLimitHom W c))) (x : ∀ k, h (RankInduction₂.Fr.const _ (.X k)) ∈ G.range)
    (m : ∀ k, ¬ IsUnit (h (RankInduction₂.Fr.const _ (.X k)))) (a) : h a ∈ G.range := by
  obtain ⟨e, ec, ex⟩ := RankInduction₂.Fr.exists_ser W σ
  simp only [RingHom.mem_range] at x
  choose x hx using x
  obtain ⟨l, hl⟩ := AnalyticLocalRing.ex (O := OO W) x fun k (u : IsUnit _) => m k (hx k ▸ u.map G)
  let _ := (G.comp (algebraMap (OO W) _)).toAlgebra
  have : IsLocalHom (algebraMap (OO W) B) := ⟨fun a u => (AnalyticLocalRing.loc (O := OO W) (B := Ser (OO W) τ)).1 a (lo.1 _ u)⟩
  let G' : Ser (OO W) τ →ₐ[OO W] B := ⟨G, fun _ => rfl⟩
  have : IsLocalHom (G'.comp l) := ⟨fun a u => (Ser.isLocalHom_ser l).1 _ (lo.1 (l a) u)⟩
  have := Ser.hom_ext (G'.comp l) ⟨h.comp e.symm.toRingHom, Sh.Tot.ultralimit_surjective.forall.2 fun w => (congrArg h (e.symm_apply_eq.2 (ec w).symm)).trans (c w)⟩
    fun k => ((congrArg G (hl k)).trans (hx k)).trans (congrArg h (e.eq_symm_apply.2 (ex k)))
  exact ⟨l (e a), (AlgHom.congr_fun this (e a)).trans (congrArg h (e.symm_apply_apply a))⟩

theorem exists_sub [IsScal p W] [IsCNL A] [IsCNL B] (c : W →+* A) (hp : (p : A) ∈ maximalIdeal A) {τ : Type} (G : Ser (OO W) τ →+* B) (lo : IsLocalHom G)
    (f : OO A →+* B) [lf : IsLocalHom f] (sc : ∀ w : StageIndex₂ → W, f (ultraLimitHom _ fun i => c (w i)) = G (algebraMap _ _ (ultraLimitHom W w))) {y : Datum N A S} (sm : y.Small)
    (h : HasValuesInSubring y (G.range.comap (f.comp (RankInduction₂.Fr.const A)))) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (c' : W →+* Λ) (j : Λ →+* A), IsLocalHom j ∧ Injective j ∧
      (∀ w, j (c' w) = c w) ∧ HasValuesInSubring y j.range ∧ ∀ a : StageIndex₂ → Λ, f (ultraLimitHom _ fun i => j (a i)) ∈ G.range := by
  have := NumberedRoots.scal_local c hp
  obtain ⟨σ, _, s, l, hc, x, rg⟩ := exists_disc c hp sm h
  have su := s.rangeRestrict_surjective
  refine ⟨s.range, inferInstance, isCNL_of_surjective_of_nontrivial _ su, s.rangeRestrict.comp MvPowerSeries.C, s.range.subtype,
    ⟨su.forall.2 fun a u => (l.1 a u).map _⟩, Subtype.val_injective, hc, by rwa [Subring.range_subtype], fun a => ?_⟩
  obtain ⟨a, rfl⟩ := su.comp_left a
  obtain ⟨o, ho⟩ := NumberedRoots.exists_ringHom_limO s
  have k (z) : f.comp o (RankInduction₂.Fr.const _ z) = f (RankInduction₂.Fr.const A (s z)) := congrArg f (ho fun _ => z)
  have := mem_range_of_series_generators G lo (f.comp o) (fun w => by simp only [RingHom.comp_apply, ho, comp_apply, hc, sc]) (fun i => by rw [k]; exact x i)
    (fun i u => RankInduction₂.Fr.X_mem i (l.1 _ ((RankInduction₂.Fr.local_const A).1 _ (lf.1 _ (k _ ▸ u))))) (ultraLimitHom _ a)
  rw [RingHom.comp_apply, ho] at this; exact this

theorem local_of_finite [IsLocalRing W] [IsLocalRing A] [IsLocalRing B] {j : W →+* A} (fin : j.Finite) {f : A →+* B} (l : IsLocalHom (f.comp j)) : IsLocalHom f := by
  have := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' j fin.to_isIntegral ((maximalIdeal B).comap f) (by
    rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)
  exact ⟨fun a u => by_contra fun m => (eq_maximalIdeal this).ge m u⟩

open Gal in
theorem charpoly_zero (y : Mat k A) : (toMat 0 y - 1).charpoly = NumberedRoots.rt fun i => y i i := by
  rw [Matrix.charpoly_of_upperTriangular]
  · simp [NumberedRoots.rt, toMat_apply]
  intro i j (l : j < i)
  have : Gal.wt (0 : Fin k → A) i j = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨j, by omega⟩) (if_pos ⟨le_rfl, l⟩)
  simp [toMat_apply, this, l.ne']

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.Tr
