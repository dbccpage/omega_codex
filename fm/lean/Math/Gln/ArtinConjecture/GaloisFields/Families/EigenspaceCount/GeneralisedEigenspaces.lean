import Mathlib
set_option autoImplicit false
open Polynomial Module
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums

section gp
variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

def gp (T : End L V) (P : Set L) : Submodule L V := ⨆ a ∈ P, T.maxGenEigenspace a

theorem genEigenspaceSum_mono (T : End L V) {P Q : Set L} (h : P ⊆ Q) : gp T P ≤ gp T Q := biSup_mono h

theorem gp_singleton_eq_maxGenEigenspace (T : End L V) (a : L) : gp T {a} = T.maxGenEigenspace a := by simp [gp]

def eigenvaluePolynomial (s : Finset L) (k : ℕ) : L[X] := ∏ a ∈ s, (X - C a) ^ k

theorem ker_aeval_gpol_eq_iSup (T : End L V) (s : Finset L) (k : ℕ) :
    LinearMap.ker (aeval T (eigenvaluePolynomial s k)) = ⨆ a ∈ s, LinearMap.ker ((T - a • 1) ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eigenvaluePolynomial, Module.End.one_eq_id]
  | insert a s ha ih =>
    have hc : IsCoprime ((X - C a) ^ k) (eigenvaluePolynomial s k) :=
      IsCoprime.prod_right fun b hb => (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 (fun e : a = b => ha (e ▸ hb))).isUnit).pow
    have h := Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hc
    rw [Finset.iSup_insert, ← ih]
    simp only [eigenvaluePolynomial] at h ⊢
    rw [Finset.prod_insert ha, ← h]
    simp [Algebra.algebraMap_eq_smul_one]

theorem mem_genEigenspaceSum_iff (T : End L V) (P : Set L) (x : V) :
    x ∈ gp T P ↔ ∃ (s : Finset L) (k : ℕ), (↑s : Set L) ⊆ P ∧ aeval T (eigenvaluePolynomial s k) x = 0 := by
  classical
  constructor
  · intro h
    rw [gp] at h
    induction h using Submodule.iSup_induction' with
    | mem a y hy =>
      by_cases ha : a ∈ P
      · rw [iSup_pos ha, Module.End.mem_maxGenEigenspace] at hy
        obtain ⟨k, hk⟩ := hy
        refine ⟨{a}, k, by simpa using ha, ?_⟩
        simpa [eigenvaluePolynomial, Algebra.algebraMap_eq_smul_one] using hk
      · rw [iSup_neg ha] at hy
        exact ⟨∅, 0, by simp, by simp [(Submodule.mem_bot L).1 hy]⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨s, k, hs, h1⟩ := hy
      obtain ⟨t, l, ht, h2⟩ := hz
      refine ⟨s ∪ t, k + l, by simp [hs, ht], ?_⟩
      have key : ∀ (u : Finset L) (m : ℕ) (r : V), u ⊆ s ∪ t → m ≤ k + l → aeval T (eigenvaluePolynomial u m) r = 0 →
          aeval T (eigenvaluePolynomial (s ∪ t) (k + l)) r = 0 := by
        intro u m r hu hm hr
        obtain ⟨g, hg⟩ : eigenvaluePolynomial u m ∣ eigenvaluePolynomial (s ∪ t) (k + l) :=
          (Finset.prod_dvd_prod_of_dvd _ _ fun a _ => pow_dvd_pow _ hm).trans (Finset.prod_dvd_prod_of_subset _ _ _ hu)
        rw [hg, mul_comm, map_mul, Module.End.mul_apply, hr, map_zero]
      rw [map_add, key s k y Finset.subset_union_left (by omega) h1, key t l z Finset.subset_union_right (by omega) h2,
        add_zero]
  · rintro ⟨s, k, hs, hk⟩
    rw [← LinearMap.mem_ker, ker_aeval_gpol_eq_iSup] at hk
    refine iSup₂_le (fun a ha => le_trans ?_ (le_iSup₂ (f := fun a (_ : a ∈ P) => T.maxGenEigenspace a) a (hs ha))) hk
    intro y hy
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, hy⟩

theorem isCompl_genEigenspaceSum [IsAlgClosed L] [FiniteDimensional L V] (T : End L V) (P : Set L) : IsCompl (gp T P) (gp T Pᶜ) := by
  constructor
  · exact (Module.End.independent_maxGenEigenspace T).disjoint_biSup_biSup disjoint_compl_right
  · rw [codisjoint_iff, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top T, iSup_le_iff]
    intro a
    by_cases ha : a ∈ P
    · exact le_sup_of_le_left (le_iSup₂ (f := fun a (_ : a ∈ P) => T.maxGenEigenspace a) a ha)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun a (_ : a ∈ Pᶜ) => T.maxGenEigenspace a) a ha)

end gp

section tr
variable {L H C V : Type*} [Field L] [AddCommGroup H] [Module L H] [Field C] [AddCommGroup V] [Module C V]
variable {ι : L ≃+* C} {e : H →+ V} {T : End L H} {S : End C V} {c : C}
variable (he : ∀ (a : L) x, e (a • x) = ι a • e x) (hT : ∀ x, S (e x) = c • e (T x))
include he hT

theorem tr_pow (a : L) (k : ℕ) (x : H) :
    ((S - (c * ι a) • 1) ^ k) (e x) = c ^ k • e (((T - a • 1) ^ k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h1 : (S - (c * ι a) • 1) (e x) = c • e ((T - a • 1) x) := by
      simp [LinearMap.sub_apply, hT, he, map_sub, smul_sub, mul_smul]
    rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih, smul_smul, pow_succ (T - a • 1), Module.End.mul_apply, pow_succ c, mul_comm]

theorem aeval_gpol_image_semilinear [DecidableEq C] (hc : c ≠ 0) (s : Finset L) (k : ℕ) (x : H) :
    aeval S (eigenvaluePolynomial (s.image fun a => c * ι a) k) (e x) = c ^ (k * s.card) • e (aeval T (eigenvaluePolynomial s k) x) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [eigenvaluePolynomial]
  | insert a s ha ih =>
    have hn : c * ι a ∉ s.image fun a => c * ι a := by
      simpa [hc] using ha
    rw [Finset.image_insert, eigenvaluePolynomial, Finset.prod_insert hn, eigenvaluePolynomial, Finset.prod_insert ha, mul_comm, map_mul (aeval S),
      mul_comm ((X - Polynomial.C a) ^ k), map_mul (aeval T), Module.End.mul_apply, Module.End.mul_apply]
    have h1 : aeval S ((X - Polynomial.C (c * ι a)) ^ k) (e x) = c ^ k • e (aeval T ((X - Polynomial.C a) ^ k) x) := by
      simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      exact tr_pow he hT a k x
    refine (congrArg _ h1).trans ?_
    rw [map_smul, ← eigenvaluePolynomial, ih, smul_smul, ← eigenvaluePolynomial, Finset.card_insert_of_notMem ha, mul_add, mul_one, pow_add, mul_comm]

theorem map_mem_genEigenspaceSum (hc : c ≠ 0) {P : Set L} {x : H} (hx : x ∈ gp T P) : e x ∈ gp S ((fun a => c * ι a) '' P) := by
  classical
  obtain ⟨s, k, hs, hk⟩ := (mem_genEigenspaceSum_iff _ _ _).1 hx
  refine (mem_genEigenspaceSum_iff _ _ _).2 ⟨s.image fun a => c * ι a, k, by simpa using Set.image_mono hs, ?_⟩
  rw [aeval_gpol_image_semilinear he hT hc, hk, map_zero, smul_zero]

theorem mem_genEigenspaceSum_iff_map_mem (hc : c ≠ 0) (hinj : Function.Injective e) {P : Set L} {x : H} :
    x ∈ gp T P ↔ e x ∈ gp S ((fun a => c * ι a) '' P) := by
  classical
  refine ⟨map_mem_genEigenspaceSum he hT hc, fun hx => ?_⟩
  obtain ⟨t, k, ht, hk⟩ := (mem_genEigenspaceSum_iff _ _ _).1 hx
  have hi : Function.Injective (fun a : L => c * ι a) := fun a b h => ι.injective (mul_left_cancel₀ hc h)
  obtain ⟨s, hs, rfl⟩ : ∃ s : Finset L, (↑s : Set L) ⊆ P ∧ t = s.image fun a => c * ι a := by
    refine ⟨t.preimage _ hi.injOn, fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, e'⟩ := ht (Finset.mem_preimage.1 ha)
      exact hi e' ▸ hb
    · ext b
      simp only [Finset.mem_image, Finset.mem_preimage]
      exact ⟨fun hb => by obtain ⟨a, -, e'⟩ := ht hb; exact ⟨a, by rw [← e'] at hb; exact hb, e'⟩, fun ⟨a, ha, e'⟩ => e' ▸ ha⟩
  refine (mem_genEigenspaceSum_iff _ _ _).2 ⟨s, k, hs, ?_⟩
  rw [aeval_gpol_image_semilinear he hT hc, smul_eq_zero] at hk
  exact hinj ((hk.resolve_left (pow_ne_zero _ hc)).trans (map_zero e).symm)

end tr

theorem finrank_of_semilinear {L H C V : Type} [Field L] [AddCommGroup H] [Module L H] [Field C] [AddCommGroup V]
    [Module C V] (ι : L ≃+* C) (e : H →+ V) (he : ∀ (a : L) x, e (a • x) = ι a • e x) (hinj : Function.Injective e)
    (A : Submodule L H) (B : Submodule C V) (hB : (B : Set V) = e '' A) : finrank L A = finrank C B := by
  have hm : ∀ x : A, e x ∈ B := fun x => by rw [← SetLike.mem_coe, hB]; exact ⟨x, x.2, rfl⟩
  let g : A →+ B := (e.comp A.subtype.toAddMonoidHom).codRestrict B hm
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ : (y : V) ∈ e '' A := by rw [← hB]; exact y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have h := rank_eq_of_equiv_equiv ι (AddEquiv.ofBijective g hg) ι.bijective fun a x => Subtype.ext (he a x)
  simp [finrank, h]

section tens
variable {W : Type*} [Fintype W] [DecidableEq W] {V : W → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

def upd (w : W) (T : End ℂ (V w)) : End ℂ (⨂[ℂ] w, V w) :=
  PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T)

omit [Fintype W] in
theorem factorEnd_tprod (w : W) (T : End ℂ (V w)) (f : ∀ w, V w) :
    upd w T (PiTensorProduct.tprod ℂ f) = PiTensorProduct.tprod ℂ (Function.update f w (T (f w))) := by
  rw [upd, PiTensorProduct.map_tprod]
  congr 1
  funext u
  by_cases h : u = w
  · subst h; simp
  · simp [h]

omit [Fintype W] in
theorem upd_mem_gp_of_range (w : W) (T π : End ℂ (V w)) (Q : Set ℂ) (hπ : ∀ v, π v ∈ gp T Q) (z : ⨂[ℂ] w, V w) :
    upd w π z ∈ gp (upd w T) Q := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, factorEnd_tprod]
    refine Submodule.smul_mem _ _ ?_
    let j : V w →ₗ[ℂ] ⨂[ℂ] w, V w := (PiTensorProduct.tprod ℂ).toLinearMap f w
    have := map_mem_genEigenspaceSum (ι := RingEquiv.refl ℂ) (e := j.toAddMonoidHom) (T := T) (S := upd w T) (c := 1)
      (fun a x => map_smul j a x) (fun x => ?_) one_ne_zero (hπ (f w))
    · simpa [j] using this
    · simp [j, factorEnd_tprod]
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

omit [Fintype W] in
theorem upd_projection_eq_self_of_mem_gp [∀ w, FiniteDimensional ℂ (V w)] (w : W) (T : End ℂ (V w)) (P : Set ℂ) {y : ⨂[ℂ] w, V w}
    (hy : y ∈ gp (upd w T) P) : upd w ((gp T P).projection (gp T Pᶜ) (isCompl_genEigenspaceSum T P)) y = y := by
  have key := fun Q π => upd_mem_gp_of_range w T π Q
  set p := (gp T P).projection (gp T Pᶜ) (isCompl_genEigenspaceSum T P)
  set p' := (gp T Pᶜ).projection (gp T P) (isCompl_genEigenspaceSum T P).symm
  have hsum : upd w p y + upd w p' y = y := by
    have h1 : p + p' = LinearMap.id := Submodule.projection_add_projection_eq_id _
    rw [← LinearMap.add_apply, upd, upd, ← PiTensorProduct.map_update_add, h1, Function.update_eq_self,
      PiTensorProduct.map_id, LinearMap.id_apply]
  have h0 : upd w p' y ∈ gp (upd w T) P ⊓ gp (upd w T) Pᶜ := by
    refine ⟨?_, key _ _ (fun v => Submodule.projection_apply_mem _ v) y⟩
    rw [eq_sub_of_add_eq' hsum]
    exact sub_mem hy (key _ _ (fun v => Submodule.projection_apply_mem _ v) y)
  have hd : gp (upd w T) P ⊓ gp (upd w T) Pᶜ = ⊥ :=
    ((Module.End.independent_maxGenEigenspace (upd w T)).disjoint_biSup_biSup disjoint_compl_right).eq_bot
  rw [hd] at h0
  rw [(Submodule.mem_bot ℂ).1 h0, add_zero] at hsum
  exact hsum

end tens
end ArtinGaloisProofs.GenEigenspaceTensorSums
