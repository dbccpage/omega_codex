import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.Independence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.CyclicResolutions
namespace ArtinAllFields.EF.RankInduction₂.Ex.GoodMapLemmas
open CategoryTheory IsLocalRing ArtinAllFields.CyclicPatchedModules Set
open ArtinAllFields.CyclicPatchedModules.CommonCurve (IsRes mem_boundaries_bot_iff₃)
open Ideal (span mem_sup_left mem_sup_right)
variable {B B' : Type} [CommRing B] [CommRing B'] {P P' : CyclicPatchedModules.Cx B} {I I' J K : Ideal B} {i j l : ℤ} {n : ℕ} {t : B} {g : Mat P P'}

theorem flat_cancel {ψ : B →+* B'} (fl : ψ.Flat) [IsRegularLocalRing (B ⧸ J)] (ht : t ∉ J) {s : B'} (h : ψ t * s ∈ J.map ψ) : s ∈ J.map ψ := by
  let _ := ψ.toAlgebra
  have : Module.Flat B B' := fl
  have := RegularLocalRings.isDomain (B ⧸ J)
  have r : IsSMulRegular (B ⧸ J) t := fun x y e =>
    mul_left_cancel₀ (a := algebraMap B (B ⧸ J) t) (mt Ideal.Quotient.eq_zero_iff_mem.1 ht) (by simpa only [Algebra.smul_def] using e)
  have r := (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B' J).restrictScalars B).toLinearEquiv.isSMulRegular_congr t).2 (r.lTensor B')
  exact Ideal.Quotient.eq_zero_iff_mem.1 (r.right_eq_zero_of_smul (Ideal.Quotient.eq_zero_iff_mem.2 h))

variable [IsLocalRing B]
local notation "𝔪" => maximalIdeal B

theorem rees {ψ : B →+* B'} (fl : ψ.Flat) {Q : CyclicPatchedModules.Cx B'} (R : IsRes Q j (I.map ψ)) (reg : IsRegularLocalRing (B ⧸ J)) {x : Fin n → B}
    (m : ∀ k, x k ∈ I) (ind : Indep J x) (e : i + n = j) {u : Q.X i →ₗ[B'] B'} (c : IsCocycleModIdeal (J.map ψ) u) {b : B} (hb : b ∉ J ⊔ span (range x))
    (w : Q.X (i + 1) →ₗ[B'] B') (hw : ∀ p, ψ b * u p - w (dif Q i (i + 1) p) ∈ J.map ψ) :
    ∃ w : Q.X (i + 1) →ₗ[B'] B', ∀ p, u p - w (dif Q i (i + 1) p) ∈ J.map ψ := by
  induction n generalizing J i with
  | zero =>
    refine ⟨0, fun p => flat_cancel fl (mt mem_sup_left hb) ?_⟩
    simpa [(R.bd (i + 1) (by omega)).elim (dif Q i (i + 1) p) 0] using hw p
  | succ n ih =>
    obtain ⟨h, H, k, hk⟩ := exists_hom R (Ideal.mem_map_of_mem ψ (m 0)) i
    obtain ⟨c1, c2⟩ := c.step H
    have E : (J ⊔ span {x 0}).map ψ = J.map ψ ⊔ span {ψ (x 0)} := by simp [Ideal.map_sup, Ideal.map_span]
    obtain ⟨w', hw'⟩ := ih (regular_sup (ind.mem 0) ind.head') (fun _ => m _) ind.tail (i := i + 1) (by omega) (E ▸ c2)
      (by rwa [span_succ, ← sup_assoc] at hb) (-w ∘ₗ k) fun p => by
        rw [E, mem_sup]
        refine ⟨w p, ?_⟩
        convert hw (h p) using 1
        simp [hk]; ring
    simp only [E, mem_sup] at hw'
    obtain ⟨s, hs⟩ := R.lift ((J.map ψ).mkQ ∘ₗ LinearMap.mulRight B' (ψ (x 0))) ((J.map ψ).mkQ ∘ₗ (u ∘ₗ h - w' ∘ₗ dif Q _ _)) fun p =>
      (hw' p).imp fun a h => ((Submodule.Quotient.eq _).2 h).symm
    refine ⟨s, fun p => flat_cancel fl (mt mem_sup_left ind.head') ?_⟩
    convert sub_mem (c1 p) ((Submodule.Quotient.eq _).1 (hs (dif Q i (i + 1) p))) using 1
    simp; ring

def NonzeroOnFibreCohomology (u : P.X i →ₗ[B] B) : Prop := ∃ z ∈ cyc P 𝔪 i, u z ∉ 𝔪

variable (R : IsRes P j I)
include R

theorem le_max {z} (h : z ∉ boundary₂ P 𝔪 j) : I ≤ 𝔪 := by
  obtain ⟨ε, v, a⟩ := exists_aug R
  exact le_maximalIdeal fun e => h (bdy_le_bdy_of_le bot_le (a.bot.2 (by simp [e])))

theorem exists_comp_dif_sub_mem_of_not_hit {u : P.X i →ₗ[B] B} (h : ¬ NonzeroOnFibreCohomology u) : ∃ e : P.X (i + 1) →ₗ[B] B, ∀ p, (e ∘ₗ dif P i (i + 1) - u) p ∈ 𝔪 := by
  let N : Submodule B (P.X (i + 1)) := 𝔪 • ⊤
  have : IsSemisimpleModule B (_ ⧸ N) := by
    let _ := Ideal.Quotient.field 𝔪
    exact (Module.isTorsionBySet_quotient_ideal_smul (P.X (i + 1)) 𝔪).isSemisimpleModule_iff.1 inferInstance
  let d := N.mkQ ∘ₗ dif P i (i + 1)
  obtain ⟨e, he⟩ := IsSemisimpleModule.extension_property ((LinearMap.ker d).liftQ d le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) ((LinearMap.ker d).liftQ (Submodule.mkQ 𝔪 ∘ₗ u) fun z hz =>
      (Submodule.Quotient.mk_eq_zero _).2 (by_contra fun n => h ⟨z, (Submodule.Quotient.mk_eq_zero N).1 hz, n⟩))
  obtain ⟨w, hw⟩ := R.lift (Submodule.mkQ 𝔪) (e ∘ₗ N.mkQ) fun _ => Submodule.mkQ_surjective _ _
  exact ⟨w, fun p => (Submodule.Quotient.eq _).1 ((hw _).trans (LinearMap.congr_fun he (Submodule.Quotient.mk p)))⟩

theorem NonzeroOnFibreCohomology.step {u : P.X i →ₗ[B] B} (hit : NonzeroOnFibreCohomology u) (c : IsCocycleModIdeal J u) (m : t ∈ I) (ht : t ∉ J ⊔ 𝔪 ^ 2) :
    ∃ w : P.X (i + 1) →ₗ[B] B, NonzeroOnFibreCohomology w ∧ (∀ p, t * u p - w (dif P i (i + 1) p) ∈ J) ∧ IsCocycleModIdeal (J ⊔ span {t}) w := by
  obtain ⟨h, H, -⟩ := exists_hom R m i
  refine ⟨_, by_contra fun no => ?_, c.step H⟩
  obtain ⟨e, he⟩ := exists_comp_dif_sub_mem_of_not_hit R no
  obtain ⟨z, hz, un⟩ := hit
  have : ∀ y ∈ 𝔪 • (⊤ : Submodule B (P.X (i + 1))), (e ∘ₗ dif P (i + 1) (i + 1 + 1) - u ∘ₗ h) y ∈ J ⊔ 𝔪 ^ 2 := fun y hy =>
    Submodule.smul_induction_on hy (fun a ha y _ => by rw [map_smul]; exact sq ha (he y)) fun _ _ a b => by rw [map_add]; exact add_mem a b
  exact ht (cancel un (by simpa [mul_comm] using sub_mem (mem_sup_left ((c.step H).1 z)) (this _ hz)))

theorem NonzeroOnFibreCohomology.descend {u : P.X i →ₗ[B] B} (hit : NonzeroOnFibreCohomology u) (c : IsCocycleModIdeal J u) {x : Fin n → B} (m : ∀ k, x k ∈ I) (ind : Indep J x) :
    i + n ≤ j ∧ (i + n = j → I ≤ J ⊔ span (range x)) := by
  induction n generalizing J i with
  | zero =>
    obtain ⟨z, -, un⟩ := hit
    refine ⟨not_lt.1 fun h => un (by simp [(R.bd i (by omega)).elim z 0]), fun e t ht => mem_sup_left (cancel un ?_)⟩
    obtain rfl : i = j := by omega
    simpa [mul_comm] using c _ (hasVal_zero R ht z (R.mem_cyc z))
  | succ n ih =>
    obtain ⟨w, hit, -, c⟩ := hit.step R c (m 0) ind.head'
    obtain ⟨a, b⟩ := ih hit c (fun _ => m _) ind.tail
    rw [span_succ, ← sup_assoc]
    exact ⟨by omega, fun _ => b (by omega)⟩

theorem NonzeroOnFibreCohomology.pull (R' : IsRes P' j I') {a i₀ : ℤ} (ch : IsChainMapMod ⊥ a g) (e₀ : i₀ + a = j) {z} (hz : z ∈ cyc P K i₀) (gz : g i₀ j z ∉ boundary₂ P' 𝔪 j)
    {u : P'.X l →ₗ[B] B} (hit : NonzeroOnFibreCohomology u) (c : IsCocycleModIdeal J u) (le : J ≤ 𝔪) {x : Fin n → B} (m : ∀ k, x k ∈ I ⊓ I') (ind : Indep (J ⊔ K) x)
    (e : i + a = l) (e' : l + n = j) : ∃ y ∈ cyc P (span (range x) ⊔ K) i, u (g i l y) ∉ 𝔪 := by
  induction n generalizing J i l with
  | zero =>
    obtain ⟨rfl, rfl⟩ : l = j ∧ i = i₀ := by omega
    obtain ⟨ε, v, A⟩ := exists_aug R'
    have k : ∀ y, u y - ε y * u v ∈ 𝔪 := fun y => le (by simpa using c _ (A.gen y))
    obtain ⟨y, -, un⟩ := hit
    refine ⟨z, cyc_mono le_sup_right hz, fun h => un ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ ?_)).1 (k y))⟩
    exact cancel (mt (A.mem (le_max R' gz)).2 gz) ((Submodule.sub_mem_iff_right _ h).1 (k _))
  | succ n ih =>
    obtain ⟨w, hit, hw, c⟩ := hit.step R' c (m 0).2 (ind.anti (le_sup_of_le_left le_sup_left)).head'
    obtain ⟨y', hy', un⟩ := ih (i := i + 1) hit c (sup_le le ((Ideal.span_singleton_le_iff_mem _).2 (ind.mem 0))) (x := Fin.tail x) (fun _ => m _)
      (by rw [sup_right_comm]; exact ind.tail) (by omega) (by omega)
    obtain ⟨y, hy, H⟩ := exists_lift R (m 0).1 hy'
    refine ⟨y, by rwa [span_succ, sup_assoc], fun h => ind.head (cancel un ?_)⟩
    have l1 : span (range (Fin.tail x)) ⊔ K ≤ J ⊔ K ⊔ span (range (Fin.tail x)) := sup_le le_sup_right (le_sup_of_le_left le_sup_right)
    refine (Submodule.sub_mem_iff_left _ ?_).1 (mem_sup_left (l1 (H (w ∘ₗ g (i + 1) (l + 1)))))
    rw [LinearMap.comp_apply, isCh_comm_differential ch i (i + 1) l (l + 1) (by omega), Units.smul_def, map_zsmul]
    exact zsmul_mem ((Submodule.sub_mem_iff_right _ (sq (ind.mem 0) h)).1 (mem_sup_left (mem_sup_left (mem_sup_left (hw _))))) _

theorem NonzeroOnFibreCohomology.cycle {u : P.X i →ₗ[B] B} (hit : NonzeroOnFibreCohomology u) (c : IsCocycleModIdeal J u) (le : J ≤ 𝔪) {x : Fin n → B} (m : ∀ k, x k ∈ I) (ind : Indep J x) (e : i + n = j) :
    ∃ y ∈ cyc P (span (range x)) i, u y ∉ 𝔪 := by
  obtain ⟨ε, v, A⟩ := exists_aug R
  have l := ((hit.descend R c m ind).2 e).trans (sup_le le (span_le ind.mem))
  have : v ∉ boundary₂ P 𝔪 j := fun h => by simpa using add_mem (l A.one) ((A.mem l).1 h)
  simpa using hit.pull R R (isCh_zero_mat (𝟙 P)) (add_zero j) (R.mem_cyc v) (by simpa) c le (x := x) (by simpa) (by simpa) (add_zero i) e

theorem kos {f : ℕ} {a : Fin (f + 1) → B} {M : Finset (Fin (f + 1)) → Mat P P'} (h : IsKos j a M) {ε : P'.X j →ₗ[B] B} (c : IsCocycleModIdeal I' ε)
    {z} (hz : ε (M ∅ j j z) ∉ 𝔪) {x : Fin n → B} (m : ∀ k, x k ∈ I) (ind : Indep I' x) (e : i + n = j) :
    ∃ J : Finset _, J.card = n ∧ ∃ y ∈ cyc P (span (range x)) i, ε (M J i j y) ∉ 𝔪 := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = j := by omega
    exact ⟨∅, rfl, z, cyc_mono bot_le (R.mem_cyc z), hz⟩
  | succ n ih =>
    obtain ⟨J, cd, y', hy', un⟩ := ih (i := i + 1) (x := Fin.tail x) (fun _ => m _) (ind.tail.anti (le_sup_of_le_left le_sup_left)) (by omega)
    obtain ⟨y, hy, H⟩ := exists_lift R (m 0) hy'
    by_contra! no
    refine ind.head (cancel un ((Submodule.sub_mem_iff_left _ ?_).1 (mem_sup_left (mem_sup_right (H (ε ∘ₗ M J (i + 1) j))))))
    have r : M J (i + 1) j (dif P i (i + 1) y) - ((J.card : ℤ).negOnePow : ℤ) • dif P' (i + J.card) j (M J i _ y) = _ :=
      LinearMap.congr_fun (h.rel J i j (by omega)) y
    rw [LinearMap.comp_apply, sub_eq_iff_eq_add.1 r, map_add, map_zsmul, LinearMap.sum_apply, map_sum]
    refine add_mem (sum_mem fun k hk => ?_) (zsmul_mem (mem_sup_left (mem_sup_left (c.d (by omega) _))) _)
    rw [LinearMap.smul_apply, map_smul]
    exact sq (Ideal.mul_mem_left _ _ (h.mem k)) (no _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hk), cd]) y (by rwa [span_succ]))

end ArtinAllFields.EF.RankInduction₂.Ex.GoodMapLemmas
