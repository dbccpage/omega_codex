import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.StableSubmodule
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.StableMatrixSubgroup

theorem exists_moves {δ s : Qb} {F : Fld} (hok : Ok δ s F) : ∃ g ∈ Gal (kF δ F), g s ≠ s := by
  have : FiniteDimensional ℚ F := hok.tr.1
  have : NumberField F := ⟨⟩
  have : NumberField.IsTotallyReal F := hok.tr.2
  obtain ⟨d, hd, hδ⟩ := hok.im
  obtain ⟨l, hl, hs⟩ := hok.re
  have sgn : ∀ (g : G) (x : Qb) (q : ℚ), x ^ 2 = (q : Qb) → g x = x ∨ g x = -x := fun g x q h => by
    have h2 : (g x) ^ 2 = x ^ 2 := by rw [← map_pow, h, map_ratCast]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  have hs' : ∀ g : G, g s = s ∨ g s = -s := fun g => sgn g s l hs
  have hδ' : ∀ g : G, g δ = δ ∨ g δ = -δ := fun g => sgn g δ (-d) (by rw [hδ]; push_cast; rfl)
  by_contra hno
  push Not at hno
  have hfix : ∀ g ∈ Gal F, g δ = δ → g s = s := by
    intro g hg hgd
    refine hno g ?_
    have : kF δ F ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine sup_le ?_ (IntermediateField.adjoin_le_iff.2 ?_)
      · rw [IntermediateField.le_iff_le, Subgroup.zpowers_le]; exact hg
      · intro x hx
        rw [Set.mem_singleton_iff] at hx; subst hx
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        intro f hf
        exact (show Subgroup.zpowers g ≤ MulAction.stabilizer G x from Subgroup.zpowers_le.2 hgd) hf
    exact Subgroup.zpowers_le.1 ((IntermediateField.le_iff_le _ _).1 this)
  obtain ⟨g₀, hg₀, h0⟩ : ∃ g ∈ Gal F, g s ≠ s := by
    by_contra h
    push Not at h
    apply hok.out
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
    exact h
  have h0s : g₀ s = -s := (hs' g₀).resolve_left h0
  have h0d : g₀ δ = -δ := (hδ' g₀).resolve_left fun h => h0 (hfix g₀ hg₀ h)
  have hmem : s * δ ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [map_mul]
    rcases hδ' g with h | h
    · rw [h, hfix g hg h]
    · have hh : g₀ (g s) = s := by
        have := hfix (g₀ * g) ((Gal F).mul_mem hg₀ hg) (by rw [AlgEquiv.mul_apply, h, map_neg, h0d, neg_neg])
        rwa [AlgEquiv.mul_apply] at this
      rcases hs' g with h' | h'
      · rw [h', h0s] at hh; exact absurd (h0s.trans hh) h0
      · rw [h, h', neg_mul_neg]
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
  let φ := w.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
  have he : (⟨s * δ, hmem⟩ : F) ^ 2 = ((-(l * d) : ℚ) : F) := Subtype.ext (by
    push_cast; rw [mul_pow, hs, hδ]; ring)
  have hφ := congrArg φ he
  rw [map_pow, map_ratCast] at hφ
  push_cast at hφ
  have : (0 : ℝ) < (l : ℝ) * d := mul_pos (by exact_mod_cast hl) (by exact_mod_cast hd)
  nlinarith [sq_nonneg (φ ⟨s * δ, hmem⟩)]

section
variable {n : ℕ} {B : Type} [CommRing B]

theorem cube_zero {J : Ideal B} (hJ : ∀ x : B, x - 1 ∈ J → IsUnit x) {D : Matrix (Fin n) (Fin n) B}
    (h3 : D * D * D = D) (hD : ∀ i j, D i j ∈ J) : D = 0 := by
  have hu : IsUnit (1 - D * D) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine hJ _ (Ideal.Quotient.eq.1 ?_)
    rw [RingHom.map_det, map_one]
    have : (Ideal.Quotient.mk J).mapMatrix D = 0 := by
      ext i j; simpa using Ideal.Quotient.eq_zero_iff_mem.2 (hD i j)
    rw [map_sub, map_mul, this, map_one, zero_mul, sub_zero, Matrix.det_one]
  refine hu.mul_right_eq_zero.1 ?_
  rw [sub_mul, one_mul, h3, sub_self]

theorem idem_eq {J : Ideal B} (hJ : ∀ x : B, x - 1 ∈ J → IsUnit x) {e f : Matrix (Fin n) (Fin n) B}
    (he : e * e = e) (hf : f * f = f) (hc : e * f = f * e) (hd : ∀ i j, e i j - f i j ∈ J) : e = f := by
  refine sub_eq_zero.1 (cube_zero hJ ?_ hd)
  have h1 : e * f * e = e * f := by rw [mul_assoc, ← hc, ← mul_assoc, he]
  have h2 : e * f * f = e * f := by rw [mul_assoc, hf]
  simp only [sub_mul, mul_sub, he, hf, ← hc, h1, h2]
  abel
end

theorem card_lt {p : ℕ} (hp : 7 ≤ p) :
    0 < (Finset.univ.filter fun i : Fin p => ¬ i.val ≤ p / 2).card ∧
      (Finset.univ.filter fun i : Fin p => ¬ i.val ≤ p / 2).card < p := by
  constructor
  · exact Finset.card_pos.2 ⟨⟨p - 1, by omega⟩, by simp; omega⟩
  · refine (Finset.card_lt_univ_of_notMem (x := ⟨0, by omega⟩) (by simp)).trans_le ?_
    simp

theorem unit_cast {p k : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [IsLocalRing A]
    (hp : (p : A) ∈ IsLocalRing.maximalIdeal A) (h0 : 0 < k) (h1 : k < p) : IsUnit (k : A) := by
  have hc : Nat.Coprime k p := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun h =>
    absurd (Nat.le_of_dvd h0 h) (by omega)).symm
  obtain ⟨a, b, h⟩ := (Int.isCoprime_iff_nat_coprime (a := (k : ℤ)) (b := (p : ℤ))).2 (by simpa using hc)
  have h' := congrArg (fun t : ℤ => (t : A)) h
  push_cast at h'
  by_contra hk
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 (h' ▸
    add_mem (Ideal.mul_mem_left _ _ hk) (Ideal.mul_mem_left _ _ hp)))


end ArtinGaloisProofs.StableMatrixSubgroup

namespace ArtinGalois.DeformationLinkStatements
open ArtinGaloisProofs.StableMatrixSubgroup

theorem n_b62_holds : N_b62 := by
  intro hPF p _ δ s F A _ I r ν h7 hok hcpl hl hev hone hspan
  have := hcpl.loc
  have hloc := IsLocalRing.ringJacobson_eq_maximalIdeal (R := A)
  set J := IsLocalRing.maximalIdeal A with hJdef
  have hpJ : (p : A) ∈ J := hloc ▸ hcpl.ch
  set H := Gal (kF δ F) with hH
  have hHF : H ≤ Gal F := IntermediateField.fixingSubgroup_antitone le_sup_left
  have hchi : ∀ g ∈ H, chi δ g = 1 := by
    intro g hg
    have hm : δ ∈ kF δ F := (le_sup_right : _ ≤ kF δ F) (IntermediateField.mem_adjoin_simple_self ℚ δ)
    exact if_pos ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg δ hm)
  have hmul : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b := fun a ha b hb => by
    rw [hl.hom a (hHF ha) b (hHF hb), th, if_pos (hchi a ha)]
  have h1 : r 1 = 1 := mul_left_cancel (a := r 1) (by rw [← hmul 1 H.one_mem 1 H.one_mem, one_mul, mul_one])
  set S := Submodule.span A (InvolutionProjectors H r) with hS
  have hconj : ∀ g ∈ H, ∀ M ∈ S, (r g).val * M * ((r g)⁻¹).val ∈ S := by
    intro g hg M hM
    induction hM using Submodule.span_induction with
    | mem e he =>
      obtain ⟨h, hh, hsq, hne, h2⟩ := he
      have hgi : r g⁻¹ = (r g)⁻¹ := eq_inv_of_mul_eq_one_right (by
        rw [← hmul g hg g⁻¹ (H.inv_mem hg), mul_inv_cancel, h1])
      have hr : r (g * h * g⁻¹) = r g * r h * (r g)⁻¹ := by
        rw [hmul _ (H.mul_mem hg hh) _ (H.inv_mem hg), hmul g hg h hh, hgi]
      refine Submodule.subset_span ⟨g * h * g⁻¹, H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), ?_, ?_, ?_⟩
      · rw [hr, show r g * r h * (r g)⁻¹ * (r g * r h * (r g)⁻¹) = r g * (r h * r h) * (r g)⁻¹ by group,
          hsq, mul_one, mul_inv_cancel]
      · rw [hr]
        exact fun e => hne (conj_eq_one_iff.1 e)
      · rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2, mul_sub, sub_mul, mul_one, Units.mul_inv, hr,
          Units.val_mul, Units.val_mul]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact S.smul_mem a hx
  have hI : I ≤ J := IsLocalRing.le_maximalIdeal fun hT => by
    obtain ⟨g, -, hg⟩ := hone (-1) fun i j => hT ▸ Submodule.mem_top
    rw [add_neg_cancel] at hg
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    exact (r g).ne_zero hg
  obtain ⟨g₀, hg₀, hg₀s⟩ := exists_moves hok
  obtain ⟨hex, -, -⟩ := hPF p δ s F A r h7 hok hcpl hl
  obtain ⟨e, heP, ⟨hee, -, hecong⟩, -⟩ := hex g₀ hg₀ hg₀s
  rw [hloc] at hecong
  have h1J : ∀ x : A, x - 1 ∈ J → IsUnit x := fun x hx => by
    by_contra hu
    have h1 : (1 : A) ∈ J := by simpa using sub_mem (show x ∈ J from hu) hx
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  set E : Matrix (Fin p) (Fin p) A := eb p A with hEdef
  have hEdg : E = dg fun i : Fin p => i.val ≤ p / 2 := by
    ext i j; by_cases hij : i = j <;> simp [hEdef, eb, dg, hij]
  have hEE : E * E = E := by
    rw [hEdef, eb, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  set P := e * E + (1 - e) * (1 - E) with hPdef
  have hPu : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hm : (Ideal.Quotient.mk J).mapMatrix e = (Ideal.Quotient.mk J).mapMatrix E := by
      ext i j; exact Ideal.Quotient.eq.2 (hecong i j)
    have : (Ideal.Quotient.mk J).mapMatrix P = 1 := by
      simp only [hPdef, map_add, map_mul, map_sub, map_one, hm, sub_mul, mul_sub, one_mul, mul_one]
      rw [← map_mul, hEE]; abel
    have hd : P.det - 1 ∈ J := Ideal.Quotient.eq.1 (by rw [RingHom.map_det, this, Matrix.det_one, map_one])
    exact h1J _ hd
  obtain ⟨u, hu⟩ := hPu
  have hPE : u.val * E * (u⁻¹).val = e := by
    rw [Units.mul_inv_eq_iff_eq_mul, hu, hPdef]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hEE]
    simp only [← mul_assoc, hee]
    abel
  let L := (LinearMap.mulLeft A u.val).comp (LinearMap.mulRight A (u⁻¹).val)
  have hLS : ∀ M, L M = u.val * M * (u⁻¹).val := fun M => by simp [L, mul_assoc]
  set S' := S.comap L with hS'
  have hcl : ∀ (M Z : Matrix (Fin p) (Fin p) A), (∀ i j, Z i j ∈ I) → ∀ i j, (M * Z) i j ∈ I :=
    fun M Z hZ i j => by rw [Matrix.mul_apply]; exact I.sum_mem fun k _ => I.mul_mem_left _ (hZ k j)
  have hcr : ∀ (M Z : Matrix (Fin p) (Fin p) A), (∀ i j, Z i j ∈ I) → ∀ i j, (Z * M) i j ∈ I :=
    fun M Z hZ i j => by rw [Matrix.mul_apply]; exact I.sum_mem fun k _ => I.mul_mem_right _ (hZ i k)
  have hst : Stab I S' := by
    intro Y hY hY2 M hM
    rw [hS', Submodule.mem_comap, hLS] at hM ⊢
    obtain ⟨g, hg, hgv⟩ := hone (u.val * Y * (u⁻¹).val) (hcr _ _ (hcl _ _ hY))
    have hi : ((r g)⁻¹).val = 1 - u.val * Y * (u⁻¹).val := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hgv, show (1 + u.val * Y * (u⁻¹).val) * (1 - u.val * Y * (u⁻¹).val)
        = 1 - u.val * (Y * Y) * (u⁻¹).val by
          simp only [add_mul, mul_sub, one_mul, mul_one, mul_assoc, Units.inv_mul_cancel_left]; abel,
        hY2, mul_zero, zero_mul, sub_zero]
    have := hconj g hg _ hM
    rw [hgv, hi] at this
    convert this using 1
    simp only [add_mul, mul_sub, mul_add, sub_mul, one_mul, mul_one, mul_assoc, Units.inv_mul_cancel_left]
  have hE' : dg (fun i : Fin p => i.val ≤ p / 2) ∈ S' := by
    rw [← hEdg, hS', Submodule.mem_comap, hLS, hPE]; exact Submodule.subset_span heP
  have hsq : ∀ X : Matrix (Fin p) (Fin p) A, (∀ i j, X i j ∈ I * I) → X ∈ S := by
    intro X hX
    have hcl2 : ∀ i j, ((u⁻¹).val * X * u.val) i j ∈ I * I := fun i j => by
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (by
        rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hX m k))
    have := sq_mem hst hE' (by convert unit_cast hpJ (card_lt h7).1 (card_lt h7).2)
      (a := (⟨0, by omega⟩ : Fin p)) (b := ⟨p - 1, by omega⟩) (Nat.zero_le _) (by simp; omega) _ hcl2
    rw [hS', Submodule.mem_comap, hLS] at this
    simpa [mul_assoc] using this
  set f := Ideal.Quotient.mk I with hf
  have h2u : IsUnit (2 : A) := by simpa using unit_cast (k := 2) hpJ (by norm_num) (by omega)
  set J' := J.map f with hJ'
  have hmem : ∀ a, f a ∈ J' → a ∈ J := fun a ha => by
    have h' : a ∈ J ⊔ I := (Ideal.mem_quotient_iff_mem_sup).1 ha
    rwa [sup_eq_left.2 hI] at h'
  have hJu : ∀ x : A ⧸ I, x - 1 ∈ J' → IsUnit x := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_one f, ← map_sub] at hx
    exact (h1J _ (hmem _ hx)).map f
  have h2' : IsUnit (2 : A ⧸ I) := map_ofNat f 2 ▸ h2u.map f
  have hlift : ∀ Xb ∈ Submodule.span (A ⧸ I) (InvolutionProjectors H (push f r)), ∃ X ∈ S, f.mapMatrix X = Xb := by
    intro Xb hXb
    induction hXb using Submodule.span_induction with
    | mem e' he' =>
      obtain ⟨g, hg, hsq', hne, h2⟩ := he'
      set σ := f.mapMatrix (r g).val with hσ
      have hv : (push f r g).val = σ := rfl
      rw [hv] at h2
      have hσσ : σ * σ = 1 := by rw [← hv, ← Units.val_mul, hsq', Units.val_one]
      have hred := hl.red g (hHF hg)
      rw [hloc] at hred
      have hgs : g s ≠ s := by
        intro hgs
        apply hne
        have hσ1 : σ = 1 := by
          have hsm : ∀ i j, (σ - 1) i j ∈ J' := fun i j => by
            have hh := hred i j
            rw [show sg p A (chi s g) = 1 by simp [sg, chi, hgs]] at hh
            have := Ideal.mem_map_of_mem f hh
            by_cases hij : i = j <;> simpa [hσ, Matrix.one_apply, hij] using this
          set D := σ - 1 with hD
          have hDD : D * D = (-2 : A ⧸ I) • D := by
            simp only [hD, sub_mul, mul_sub, hσσ, one_mul, mul_one]; module
          obtain ⟨c, hc⟩ := h2'.exists_left_inv
          have h3 : (c • D) * (c • D) * (c • D) = c • D := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, hDD, smul_smul]
            congr 1
            linear_combination (c * (c * 2) + c) * hc
          have h0 := cube_zero hJu h3 fun i j => J'.mul_mem_left c (hsm i j)
          have h0' : D = 0 := by
            have := congrArg ((2 : A ⧸ I) • ·) h0
            simpa [smul_smul, mul_comm 2 c, hc] using this
          exact sub_eq_zero.1 h0'
        exact Units.ext hσ1
      obtain ⟨e₁, he₁P, ⟨he₁, hcomm, hcong⟩, -⟩ := hex g hg hgs
      rw [hloc] at hcong
      refine ⟨e₁, Submodule.subset_span he₁P, ?_⟩
      have hc' : f.mapMatrix e₁ * σ = σ * f.mapMatrix e₁ := by rw [hσ, ← map_mul, hcomm.eq, map_mul]
      refine idem_eq hJu (by rw [← map_mul, he₁]) ?_ ?_ fun i j => ?_
      · refine h2'.smul_left_cancel.1 (h2'.smul_left_cancel.1 ?_)
        rw [show (2 : A ⧸ I) • (2 : A ⧸ I) • (e' * e') = ((2 : A ⧸ I) • e') * ((2 : A ⧸ I) • e') by
          rw [Matrix.smul_mul, Matrix.mul_smul], h2, sub_mul, mul_sub, mul_sub, hσσ, one_mul, one_mul, mul_one]
        module
      · refine h2'.smul_left_cancel.1 ?_
        rw [← Matrix.mul_smul, ← Matrix.smul_mul, h2, mul_sub, sub_mul, mul_one, one_mul, hc']
      · have hh := hred i j
        rw [show chi s g = -1 from if_neg hgs] at hh
        have hsgn : sg p A (-1) i j = (1 : Matrix (Fin p) (Fin p) A) i j - 2 * eb p A i j := by
          by_cases hij : i = j
          · subst hij
            by_cases hq : (i : ℕ) ≤ p / 2 <;> simp [sg, eb, hq]
            ring
          · simp [sg, eb, hij]
        rw [hsgn] at hh
        have h4 := congrFun (congrFun h2 i) j
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h4
        have h5 : (2 : A ⧸ I) * (f.mapMatrix e₁ i j - e' i j)
            = f ((r g).val i j - ((1 : Matrix (Fin p) (Fin p) A) i j - 2 * eb p A i j) + 2 * (e₁ i j - eb p A i j)) := by
          rw [mul_sub, h4]
          by_cases hij : i = j <;>
            (simp [hσ, Matrix.one_apply, hij, map_sub, map_add, map_mul, map_ofNat]; ring)
        have h6 := Ideal.mem_map_of_mem f (J.add_mem hh (J.mul_mem_left 2 (hcong i j)))
        rw [← h5] at h6
        exact (Ideal.unit_mul_mem_iff_mem _ h2').1 h6
    | zero => exact ⟨0, S.zero_mem, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨X, hX, rfl⟩ := hx
      obtain ⟨Y, hY, rfl⟩ := hy
      exact ⟨X + Y, S.add_mem hX hY, map_add _ _ _⟩
    | smul a x _ hx =>
      obtain ⟨X, hX, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨b • X, S.smul_mem b hX, by ext i j; simp [f]⟩
  set c : A := (p : A) ^ (ν / 2) with hc
  have hstep : ∀ X : Matrix (Fin p) (Fin p) A, ∃ M ∈ S, ∀ i j, (c • X - M) i j ∈ I := by
    intro X
    obtain ⟨M, hM, hMe⟩ := hlift _ (hspan (f.mapMatrix X))
    refine ⟨M, hM, fun i j => Ideal.Quotient.eq.1 ?_⟩
    have := congrFun (congrFun hMe i) j
    simpa [f, hc, Matrix.smul_apply, map_mul, map_pow] using this.symm
  intro X
  obtain ⟨M, hM, hY⟩ := hstep X
  set Y := c • X - M with hYdef
  have hcY : c • Y ∈ S := by
    rw [Matrix.matrix_eq_sum_single Y, Finset.smul_sum]
    refine S.sum_mem fun i _ => ?_
    rw [Finset.smul_sum]
    refine S.sum_mem fun j _ => ?_
    obtain ⟨M', hM', hY'⟩ := hstep (Matrix.single i j 1)
    have : c • Matrix.single i j (Y i j) = Y i j • M' + Y i j • (c • Matrix.single i j 1 - M') := by
      rw [← smul_add, add_sub_cancel]; simp [Matrix.smul_single, mul_comm]
    rw [this]
    exact S.add_mem (S.smul_mem _ hM') (hsq _ fun a b => Ideal.mul_mem_mul (hY i j) (hY' a b))
  have hν : (p : A) ^ ν = c * c := by
    obtain ⟨m, rfl⟩ := hev
    rw [hc, ← pow_add]; congr 1; omega
  have := S.add_mem hcY (S.smul_mem c hM)
  rw [← smul_add, hYdef, sub_add_cancel, smul_smul, ← hν] at this
  exact this

end ArtinGalois.DeformationLinkStatements
