import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.Aut

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]

theorem ae_refl (a : Dat F) : EqAtAlmostAllPlaces a a := Eventually.of_forall fun _ _ _ => rfl

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun _ e m hm => (e m hm).symm

theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h, h'] with v e e' m hm using (e m hm).trans (e' m hm)

theorem ae_of_eq {a b : Dat F} (h : a = b) : EqAtAlmostAllPlaces a b := h ▸ ae_refl a

theorem ae_add {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a + b) (a' + b') := by
  filter_upwards [h, h'] with v e e' m hm
  simp [e m hm, e' m hm]

theorem ae_neg {a a' : Dat F} (h : EqAtAlmostAllPlaces a a') : EqAtAlmostAllPlaces (-a) (-a') := by
  filter_upwards [h] with v e m hm
  simp [e m hm]

theorem ae_sub {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a - b) (a' - b') := by
  filter_upwards [h, h'] with v e e' m hm
  simp [e m hm, e' m hm]

theorem ae_mul {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a * b) (a' * b') := by
  filter_upwards [h, h'] with v e e' m hm
  simp [e m hm, e' m hm]

theorem ae_pow {a a' : Dat F} (h : EqAtAlmostAllPlaces a a') (N : ℕ) : EqAtAlmostAllPlaces (a ^ N) (a' ^ N) := by
  filter_upwards [h] with v e m hm
  simp [e m hm]

theorem ae_sum {ι : Type} (s : Finset ι) {a a' : ι → Dat F} (h : ∀ i ∈ s, EqAtAlmostAllPlaces (a i) (a' i)) :
    EqAtAlmostAllPlaces (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  induction s using Finset.induction with
  | empty => exact ae_refl _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ae_add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem res_congr [Algebra F K] {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) h] with w e m hm
  exact e _ (Nat.mul_pos (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w) hm)

theorem ind_congr [Algebra F K] {a b : Dat K} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (ind F a) (ind F b) := by
  filter_upwards [RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) h] with v e m hm
  refine finsum_mem_congr rfl fun w hw => ?_
  show (if _ then _ else _) = (if _ then _ else _)
  split_ifs with hd
  · rw [e w hw _ (Nat.div_pos (Nat.le_of_dvd hm hd) (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w))]
  · rfl

def IsIntegerCombinationOfData (P : RamanujanSelberg.Form F → Prop) (a : Dat F) : Prop := ∃ (r : ℕ) (f : Fin r → RamanujanSelberg.Form F) (n : Fin r → ℤ),
  (∀ i, P (f i)) ∧ EqAtAlmostAllPlaces a (fun v m => ∑ i, (n i : ℂ) * cuspFormDatum (f i) v m)

variable {P Q R : RamanujanSelberg.Form F → Prop} {a b : Dat F}

theorem IsIntegerCombinationOfData.congr (h : IsIntegerCombinationOfData P a) (h' : EqAtAlmostAllPlaces b a) : IsIntegerCombinationOfData P b :=
  let ⟨r, f, n, hf, e⟩ := h
  ⟨r, f, n, hf, ae_trans h' e⟩

theorem IsIntegerCombinationOfData.gen {f : RamanujanSelberg.Form F} (h : P f) (h' : EqAtAlmostAllPlaces a (cuspFormDatum f)) : IsIntegerCombinationOfData P a :=
  ⟨1, fun _ => f, fun _ => 1, fun _ => h, ae_trans h' (ae_of_eq (by funext v m; simp))⟩

theorem IsIntegerCombinationOfData.zero : IsIntegerCombinationOfData P (0 : Dat F) := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ae_of_eq (by funext v m; simp)⟩

theorem IsIntegerCombinationOfData.add (h : IsIntegerCombinationOfData P a) (h' : IsIntegerCombinationOfData P b) : IsIntegerCombinationOfData P (a + b) := by
  obtain ⟨r, f, n, hf, e⟩ := h
  obtain ⟨r', f', n', hf', e'⟩ := h'
  refine ⟨r + r', Fin.append f f', Fin.append n n', fun i => ?_, ae_trans (ae_add e e') (ae_of_eq ?_)⟩
  · induction i using Fin.addCases <;> simp [hf, hf']
  · funext v m
    simp [Fin.sum_univ_add]

theorem IsIntegerCombinationOfData.scale (k : ℤ) (h : IsIntegerCombinationOfData P a) : IsIntegerCombinationOfData P ((k : Dat F) * a) := by
  obtain ⟨r, f, n, hf, e⟩ := h
  refine ⟨r, f, fun i => k * n i, hf, ae_trans (ae_mul (ae_refl _) e) (ae_of_eq ?_)⟩
  funext v m
  simp [Finset.mul_sum, mul_assoc]

theorem IsIntegerCombinationOfData.neg (h : IsIntegerCombinationOfData P a) : IsIntegerCombinationOfData P (-a) := by simpa using h.scale (-1)

theorem IsIntegerCombinationOfData.sub (h : IsIntegerCombinationOfData P a) (h' : IsIntegerCombinationOfData P b) : IsIntegerCombinationOfData P (a - b) := by simpa [sub_eq_add_neg] using h.add h'.neg

theorem IsIntegerCombinationOfData.sum {ι : Type} (s : Finset ι) {u : ι → Dat F} (h : ∀ i ∈ s, IsIntegerCombinationOfData P (u i)) : IsIntegerCombinationOfData P (∑ i ∈ s, u i) := by
  induction s using Finset.induction with
  | empty => exact IsIntegerCombinationOfData.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsIntegerCombinationOfData.mul (hg : ∀ f g, P f → Q g → IsIntegerCombinationOfData R (cuspFormDatum f * cuspFormDatum g)) (h : IsIntegerCombinationOfData P a) (h' : IsIntegerCombinationOfData Q b) : IsIntegerCombinationOfData R (a * b) := by
  obtain ⟨r, f, n, hf, e⟩ := h
  obtain ⟨r', f', n', hf', e'⟩ := h'
  refine IsIntegerCombinationOfData.congr (IsIntegerCombinationOfData.sum Finset.univ fun i _ => IsIntegerCombinationOfData.sum Finset.univ fun j _ =>
    (hg (f i) (f' j) (hf i) (hf' j)).scale (n i * n' j)) (ae_trans (ae_mul e e') (ae_of_eq ?_))
  funext v m
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.intCast_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

def gp [Algebra F M] (g : M ≃ₐ[F] M) (w : RamanujanSelberg.Pl M) : RamanujanSelberg.Pl M where
  asIdeal := g • w.asIdeal
  isPrime := inferInstance
  ne_bot h := w.ne_bot (by simpa using congrArg (fun I : Ideal (𝓞 M) => g⁻¹ • I) h)

section gp
variable [Algebra F M]

theorem galoisPlace_mul (g h : M ≃ₐ[F] M) (w : RamanujanSelberg.Pl M) : gp (g * h) w = gp g (gp h w) :=
  HeightOneSpectrum.ext (mul_smul g h w.asIdeal)

theorem galoisPlace_injective (g : M ≃ₐ[F] M) : Function.Injective (gp g) := fun a b e =>
  HeightOneSpectrum.ext (MulAction.injective g (congrArg HeightOneSpectrum.asIdeal e))

def cj (g : M ≃ₐ[F] M) (b : Dat M) : Dat M := fun w => b (gp g w)

theorem conjDatum_congr_ae (g : M ≃ₐ[F] M) {a b : Dat M} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (cj g a) (cj g b) :=
  (galoisPlace_injective g).tendsto_cofinite.eventually h

theorem conjDatum_conjDatum (g h : M ≃ₐ[F] M) (b : Dat M) : cj g (cj h b) = cj (h * g) b := by
  funext w
  show b (gp h (gp g w)) = b (gp (h * g) w)
  rw [galoisPlace_mul]

theorem conjDatum_one (b : Dat M) : cj (1 : M ≃ₐ[F] M) b = b := by
  funext w
  exact congrArg b (HeightOneSpectrum.ext (one_smul _ w.asIdeal))

instance smulComm : SMulCommClass (M ≃ₐ[F] M) (𝓞 F) (𝓞 M) := ⟨fun g a x => RingOfIntegers.ext (by
  show g (algebraMap F M (a : F) * (x : M)) = algebraMap F M (a : F) * g (x : M)
  rw [map_mul, AlgEquiv.commutes])⟩

theorem under_galoisPlace (g : M ≃ₐ[F] M) (w : RamanujanSelberg.Pl M) : (gp g w).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (w.asIdeal.under_smul (𝓞 F) g)

theorem inertiaDeg_galoisPlace (g : M ≃ₐ[F] M) (w : RamanujanSelberg.Pl M) :
    (gp g w).asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_smul _ _ _

theorem conjDatum_res (g : M ≃ₐ[F] M) (a : Dat F) : cj g (res M a) = res M a := by
  funext w m
  simp only [cj, res, under_galoisPlace, inertiaDeg_galoisPlace]

theorem exists_galoisPlace_eq_of_under_eq [IsGalois F M] {w w' : RamanujanSelberg.Pl M} (h : w.under (𝓞 F) = w'.under (𝓞 F)) :
    ∃ g : M ≃ₐ[F] M, gp g w = w' := by
  have : IsGaloisGroup (M ≃ₐ[F] M) (𝓞 F) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ (𝓞 F) (𝓞 M) F M
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 M) (M ≃ₐ[F] M) w.asIdeal w'.asIdeal
    (congrArg HeightOneSpectrum.asIdeal h)
  exact ⟨g, HeightOneSpectrum.ext hg.symm⟩

theorem orbit_sum [IsGalois F M] (w : RamanujanSelberg.Pl M)
    (hu : ∀ w' : RamanujanSelberg.Pl M, w'.under (𝓞 F) = w.under (𝓞 F) → w'.asIdeal.ramificationIdx (𝓞 F) = 1)
    (Φ : RamanujanSelberg.Pl M → ℂ) :
    ∑ g : M ≃ₐ[F] M, Φ (gp g w) = (w.asIdeal.inertiaDeg (𝓞 F) : ℂ) *
      ∑ w' ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) (w.under (𝓞 F))).toFinset, Φ w' := by
  set S := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) (w.under (𝓞 F))).toFinset with hS
  have mem : ∀ x, x ∈ S ↔ x.under (𝓞 F) = w.under (𝓞 F) := fun x => Set.Finite.mem_toFinset _
  have orb : ∀ x ∈ S, ∑ g : M ≃ₐ[F] M, Φ (gp g x) = ∑ g : M ≃ₐ[F] M, Φ (gp g w) := by
    intro x hx
    obtain ⟨h, rfl⟩ := exists_galoisPlace_eq_of_under_eq (F := F) ((mem x).1 hx).symm
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by simp [galoisPlace_mul]
  have per : ∀ g : M ≃ₐ[F] M, ∑ x ∈ S, Φ (gp g x) = ∑ x ∈ S, Φ x := by
    intro g
    refine Finset.sum_bij' (fun x _ => gp g x) (fun x _ => gp g⁻¹ x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [mem] at hx ⊢; rwa [under_galoisPlace]
    · intro x hx; rw [mem] at hx ⊢; rwa [under_galoisPlace]
    · intro x _; rw [← galoisPlace_mul, inv_mul_cancel]; exact HeightOneSpectrum.ext (one_smul _ x.asIdeal)
    · intro x _; rw [← galoisPlace_mul, mul_inv_cancel]; exact HeightOneSpectrum.ext (one_smul _ x.asIdeal)
    · intro x _; rfl
  have card : (Fintype.card (M ≃ₐ[F] M) : ℂ) = w.asIdeal.inertiaDeg (𝓞 F) * S.card := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← RamanujanSelberg.CuspFormVectorClauses.sum_f (K := M) (w.under (𝓞 F)) hu]
    rw [Finset.sum_congr (g := fun _ => w.asIdeal.inertiaDeg (𝓞 F)) rfl fun x hx => ?_]
    · simp [hS, mul_comm]
    · obtain ⟨h, rfl⟩ := exists_galoisPlace_eq_of_under_eq (F := F) ((mem x).1 hx).symm
      exact inertiaDeg_galoisPlace h w
  have hne : (S.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨w, (mem w).2 rfl⟩).ne'
  refine mul_left_cancel₀ hne ?_
  calc (S.card : ℂ) * ∑ g : M ≃ₐ[F] M, Φ (gp g w) = ∑ x ∈ S, ∑ g : M ≃ₐ[F] M, Φ (gp g x) := by
        rw [Finset.sum_congr rfl orb]; simp
    _ = ∑ g : M ≃ₐ[F] M, ∑ x ∈ S, Φ x := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ => per g
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]; ring

end gp

section tower
variable [Algebra F K] [Algebra F M] [Algebra K M] [IsScalarTower F K M]

theorem deg_tower (w : RamanujanSelberg.Pl M) : w.asIdeal.inertiaDeg (𝓞 F) =
    (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) :=
  haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  Ideal.inertiaDeg_tower (R := 𝓞 F) (w.under (𝓞 K)).asIdeal w.asIdeal

theorem under_tower (w : RamanujanSelberg.Pl M) : (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.under_under _)

theorem sum_tower (v : RamanujanSelberg.Pl F) (Φ : RamanujanSelberg.Pl M → ℂ) :
    ∑ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset, Φ w =
      ∑ u ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset, ∑ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u).toFinset, Φ w := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨w.under (𝓞 K), by rw [under_tower, h], rfl⟩, fun ⟨u, hu, hw⟩ => by rw [← under_tower (K := K), hw, hu]⟩
  · intro u _ u' _ hne
    refine Finset.disjoint_left.2 fun w h h' => hne ?_
    rw [Set.Finite.mem_toFinset] at h h'
    exact h.symm.trans h'

theorem ind_trans (b : Dat M) : EqAtAlmostAllPlaces (ind F (ind K b)) (ind F b) := by
  refine Eventually.of_forall fun v m hm => ?_
  unfold ind
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v),
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v), sum_tower (K := K) (M := M) v]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u)]
  have hf : 0 < u.asIdeal.inertiaDeg (𝓞 F) := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos u
  by_cases hd : u.asIdeal.inertiaDeg (𝓞 F) ∣ m
  · rw [if_pos hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Set.Finite.mem_toFinset] at hw
    have e : w.under (𝓞 K) = u := hw
    rw [deg_tower (F := F) (K := K) w, e]
    by_cases h2 : w.asIdeal.inertiaDeg (𝓞 K) ∣ m / u.asIdeal.inertiaDeg (𝓞 F)
    · rw [if_pos h2, if_pos ((Nat.dvd_div_iff_mul_dvd hd).1 h2), Nat.div_div_eq_div_mul]
      push_cast; ring
    · rw [if_neg h2, if_neg fun h => h2 ((Nat.dvd_div_iff_mul_dvd hd).2 h), mul_zero]
  · rw [if_neg hd]
    refine (Finset.sum_eq_zero fun w hw => ?_).symm
    rw [Set.Finite.mem_toFinset] at hw
    have e : w.under (𝓞 K) = u := hw
    rw [deg_tower (F := F) (K := K) w, e, if_neg fun h => hd (dvd_trans (dvd_mul_right _ _) h)]

theorem group_sum [IsGalois F M] (c : Dat K) :
    EqAtAlmostAllPlaces (∑ g : M ≃ₐ[F] M, cj g (res M c)) ((Module.finrank K M : Dat M) * res M (ind F c)) := by
  have hF := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := M) (RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) ((RamanujanSelberg.CuspFormVectorClauses.e_ae (F := F) (K := M)).and
    (ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := M) (RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := K) (RamanujanSelberg.CuspFormVectorClauses.e_ae (F := K) (K := M))))))
  filter_upwards [hF] with w hw m hm
  set v := w.under (𝓞 F) with hv
  set f := w.asIdeal.inertiaDeg (𝓞 F) with hf
  have hu : ∀ w' : RamanujanSelberg.Pl M, w'.under (𝓞 F) = v → w'.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w' h => (hw w' h).1
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply]
  rw [show (∑ g : M ≃ₐ[F] M, cj g (res M c) w m) = _ from orbit_sum w hu (fun x => res M c x m),
    sum_tower (K := K) v]
  show _ = _ * ∑ᶠ u ∈ {u : RamanujanSelberg.Pl K | u.under (𝓞 F) = v}, (_ : ℂ)
  rw [
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu' => ?_
  rw [Set.Finite.mem_toFinset] at hu'
  set fu := u.asIdeal.inertiaDeg (𝓞 F) with hfu
  have hfu0 : 0 < fu := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos u
  have hdiv : ∀ x : RamanujanSelberg.Pl M, x.under (𝓞 K) = u → fu * x.asIdeal.inertiaDeg (𝓞 K) = f := by
    intro x hx
    have hxv : x.under (𝓞 F) = v := by rw [← under_tower (K := K), hx]; exact hu'
    obtain ⟨g, rfl⟩ := exists_galoisPlace_eq_of_under_eq (F := F) (hv.symm.trans hxv.symm)
    rw [hf, ← inertiaDeg_galoisPlace g w, deg_tower (F := F) (K := K) (gp g w), hx]
  obtain ⟨x0, hx0⟩ : ∃ x : RamanujanSelberg.Pl M, x.under (𝓞 K) = u := by
    have hs := RamanujanSelberg.CuspFormVectorClauses.sum_f (K := M) u fun x hx => (hw x (by rw [← under_tower (K := K), hx]; exact hu')).2 x rfl
    by_contra hne
    push_neg at hne
    rw [Finset.sum_eq_zero fun x hx => absurd ((Set.Finite.mem_toFinset _).1 hx) (hne x)] at hs
    exact Module.finrank_pos.ne hs
  have d0 := hdiv x0 hx0
  have hd : fu ∣ f * m := dvd_mul_of_dvd_left ⟨_, d0.symm⟩ m
  have hq : f * m / fu = x0.asIdeal.inertiaDeg (𝓞 K) * m := by
    rw [← d0, mul_assoc, Nat.mul_div_cancel_left _ hfu0]
  rw [if_pos hd]
  have hev : ∀ x ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u).toFinset, res M c x m = c u (f * m / fu) ∧
      x.asIdeal.inertiaDeg (𝓞 K) = x0.asIdeal.inertiaDeg (𝓞 K) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have e : x.asIdeal.inertiaDeg (𝓞 K) = x0.asIdeal.inertiaDeg (𝓞 K) :=
      Nat.eq_of_mul_eq_mul_left hfu0 ((hdiv x hx).trans d0.symm)
    refine ⟨?_, e⟩
    show c (x.under (𝓞 K)) _ = _
    rw [show x.under (𝓞 K) = u from hx, e, hq]
  have hx0v : x0.under (𝓞 F) = v := by rw [← under_tower (K := K), hx0]; exact hu'
  have hsum := RamanujanSelberg.CuspFormVectorClauses.sum_f (K := M) u fun x hx => (hw x0 hx0v).2 x (hx.trans hx0.symm)
  rw [Finset.sum_congr rfl fun x hx => (hev x hx).2, Finset.sum_const, smul_eq_mul] at hsum
  rw [Finset.sum_congr rfl fun x hx => (hev x hx).1, Finset.sum_const, nsmul_eq_mul, ← hsum,
    show w.asIdeal.inertiaDeg (𝓞 F) = fu * x0.asIdeal.inertiaDeg (𝓞 K) from d0.symm]
  rw [hq, mul_assoc fu, Nat.mul_div_cancel_left _ hfu0]
  push_cast
  ring

end tower
end ArtinGaloisProofs.InvariantMultiplierVirtual
