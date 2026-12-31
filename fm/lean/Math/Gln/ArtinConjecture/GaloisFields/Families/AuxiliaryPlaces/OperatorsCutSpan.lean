import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.ParahoricEigenspace
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43
open ArtinGalois.Fam (gE ringZPow)
open DworkFamily.St (Ql)
variable {x : LocalCorrespondence.LF} {p : ℕ} [Fact p.Prime]

def signedPowerCoefficient (ι : Ql p ≃+* ℂ) (q b j : ℕ) : ℂ :=
  ι ((-1 : Ql p) ^ j * ringZPow (q : Ql p) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ)))

def dP (ι : Ql p ≃+* ℂ) (b j : ℕ) : ℂ := ι ((-1 : Ql p) ^ j * (Nat.choose (b + 1) j : Ql p))

def cM (ι : Ql p ≃+* ℂ) (q j : ℕ) : ℂ := ι ((-1 : Ql p) ^ j * ringZPow (q : Ql p) ((j * (j + 1) / 2 : ℕ) : ℤ))

def binomialCoefficientImage (ι : Ql p ≃+* ℂ) (b j : ℕ) : ℂ := ι (Nat.choose b j : Ql p)

variable (ι : Ql p ≃+* ℂ)

def Cut {V : Type} [AddCommGroup V] [Module ℂ V] (q b : ℕ) (H : ℕ → Module.End ℂ V) : Submodule ℂ V :=
  gE (H (b + 1)) {a | ‖ι.symm a‖ = 1} ⊓
    (⨅ j : Fin (b + 2), gE (signedPowerCoefficient ι q b j.val • H j.val - dP ι b j.val • 1) {a | ‖ι.symm a‖ < 1}) ⊓
    (⨅ j : Fin (b + 1), gE (cM ι q j.val • H (b + 1 + j.val) - binomialCoefficientImage ι b j.val • H (b + 1)) {a | ‖ι.symm a‖ < 1})

theorem cut_map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (j : W →ₗ[ℂ] V) (hj : Function.Injective j) {q b : ℕ} {S : ℕ → Module.End ℂ W} {T : ℕ → Module.End ℂ V}
    (h : ∀ m, m ≤ 2 * b + 1 → ∀ w, T m (j w) = j (S m w)) (w : W) : j w ∈ Cut ι q b T ↔ w ∈ Cut ι q b S := by
  simp only [Cut, Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr (and_congr (gE_map j hj (h _ (by omega)) _ w) (forall_congr' fun k => gE_map j hj (fun u => ?_) _ w))
    (forall_congr' fun k => gE_map j hj (fun u => ?_) _ w)
  · simp [h k.val (by omega) u]
  · simp [h (b + 1 + k.val) (by omega) u, h (b + 1) (by omega) u]

theorem pow_neg_one_sq (j : ℕ) : ((-1 : Ql p) ^ j) * (-1) ^ j = 1 := by
  rw [← mul_pow]; simp

theorem norm_sgn (j : ℕ) : ‖(-1 : Ql p) ^ j‖ = 1 := by simp

theorem normalised_eigenvalue_sub_choose_succ (q b j : ℕ) (a : ℂ) : ι.symm (signedPowerCoefficient ι q b j * a - dP ι b j * 1) =
    (-1) ^ j * (ι.symm (ι (ringZPow (q : Ql p) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ))) * a) -
      (Nat.choose (b + 1) j : Ql p) * 1 ^ j) := by
  simp [signedPowerCoefficient, dP, mul_sub, mul_assoc]

theorem normalised_eigenvalue_sub_choose (q b j : ℕ) (a z : ℂ) (hz : z ≠ 0) : ι.symm (cM ι q j * a - binomialCoefficientImage ι b j * z) =
    ι.symm z * (-1) ^ j * (ι.symm (ι (ringZPow (q : Ql p) ((j * (j + 1) / 2 : ℕ) : ℤ)) * (a / z)) -
      (Nat.choose b j : Ql p) * (-1) ^ j) := by
  have hz' : ι.symm z ≠ 0 := by simpa using hz
  have h1 := pow_neg_one_sq (p := p) j
  simp only [cM, binomialCoefficientImage, map_sub, map_mul, map_div₀, RingEquiv.symm_apply_apply]
  field_simp
  linear_combination ((Nat.choose b j : Ql p) * ι.symm z) * h1

set_option maxHeartbeats 800000 in
theorem selected_span_eq_generalised_eigenvectors (hF : InvertiblePartIsoJacquet) {b : ℕ} (σ : LocalCorrespondence.Irr x (2 * b + 1)) (hg : σ.Generic) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}
    (hχ : IsChi 1 ϖ χ) (hq : ‖ι.symm (x.q : ℂ) - 1‖ < 1) :
    (Cut ι x.q b (EigenspaceHeckeOperator σ (b + 1) hχ le_rfl)).map (EJs σ (b + 1) 1 ϖ χ).subtype =
      Submodule.span ℂ {v | v ∈ InvertiblePartEigenspace σ (b + 1) 1 ϖ χ ∧ ∃ cp cm : ℕ → ℂ,
        RootsCong ι (x.q : ℝ) (b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * b)) cp 1 ∧
        RootsCong ι (x.q : ℝ) b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
        (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (lp j ϖ)) (cp j) v) ∧
        (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (b + 1) ϖ) cz v ∧
          ∀ j, 1 ≤ j → j ≤ b → GEv (hkJ σ (b + 1) χ (lp (b + 1) ϖ * lm (b + 1) j ϖ)) (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1} := by
  set E := EJs σ (b + 1) 1 ϖ χ with hE
  set M := InvertibleEigenSubmodule σ (b + 1) 1 ϖ χ hχ.1 with hM
  let H : ℕ → Module.End ℂ M := HeckeOnInvertiblePart σ (b + 1) hχ le_rfl
  let i0 : M →ₗ[ℂ] E := Submodule.inclusion (MI_le_EJs σ (b + 1) hχ)
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le (MI_le_EJs σ (b + 1) hχ)
  have hmap : ∀ w : M, i0 w ∈ Cut ι x.q b (EigenspaceHeckeOperator σ (b + 1) hχ le_rfl) ↔ w ∈ Cut ι x.q b H :=
    cut_map ι i0 (Submodule.inclusion_injective _) fun m _ w => rfl
  have hqn : ‖(x.q : Ql p)‖ = 1 := by
    rw [map_natCast] at hq
    rw [show (x.q : Ql p) = ((x.q : Ql p) - 1) + 1 by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_one]; exact hq.ne), norm_one, max_eq_right hq.le]
  have hcoP : ∀ j : ℕ, ((((x.q : ℝ) ^ ((j : ℝ) * (j - 1) / 2 - j * b) : ℝ)) : ℂ) =
      ι (ringZPow (x.q : Ql p) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ))) := fun j => rpow_eq_map_integerPower ι x.q _ (triangular_exponent_cast j b)
  have hcoM : ∀ j : ℕ, ((((x.q : ℝ) ^ ((j : ℝ) * (j + 1) / 2) : ℝ)) : ℂ) =
      ι (ringZPow (x.q : Ql p) ((j * (j + 1) / 2 : ℕ) : ℤ)) := fun j => rpow_eq_map_integerPower ι x.q _ (eM_cast j)
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : v.1 ∈ InvertiblePartEigenspace σ (b + 1) 1 ϖ χ := by
      refine unit_le σ (b + 1) hχ le_rfl v ?_
      have hle : gE (EigenspaceHeckeOperator σ (b + 1) hχ le_rfl (b + 1)) {a | ‖ι.symm a‖ = 1} ≤ gE (EigenspaceHeckeOperator σ (b + 1) hχ le_rfl (b + 1)) {a | a ≠ 0} :=
        iSup₂_le fun a ha u hu => mem_gE (by intro e; simp [e] at ha) hu
      exact hle hv.1.1
    let w : M := ⟨v.1, hv'⟩
    have hw : w ∈ Cut ι x.q b H := (hmap w).1 hv
    let κ := ℕ ⊕ (ℕ ⊕ ℕ)
    let T : κ → Module.End ℂ M := Sum.elim H (Sum.elim (fun j => signedPowerCoefficient ι x.q b j • H j - dP ι b j • 1)
      (fun j => cM ι x.q j • H (b + 1 + j) - binomialCoefficientImage ι b j • H (b + 1)))
    let P : κ → Set ℂ := Sum.elim (fun m => if m = b + 1 then {a | ‖ι.symm a‖ = 1} else Set.univ)
      (Sum.elim (fun _ => {a | ‖ι.symm a‖ < 1}) (fun _ => {a | ‖ι.symm a‖ < 1}))
    have hH : ∀ m m', Commute (H m) (H m') := fun m m' => commute_HM_of_generic σ (b + 1) hχ le_rfl hF hg (by omega) m m'
    have hTH : ∀ k m, Commute (T k) (H m) := by
      rintro (l | j | j) m
      · exact hH l m
      · exact ((hH j m).smul_left _).sub_left ((Commute.one_left _).smul_left _)
      · exact ((hH _ m).smul_left _).sub_left ((hH _ m).smul_left _)
    have hc : ∀ k l, Commute (T k) (T l) := by
      rintro k (l | j | j)
      · exact hTH k l
      · exact ((hTH k j).smul_right _).sub_right ((Commute.one_right _).smul_right _)
      · exact ((hTH k _).smul_right _).sub_right ((hTH k _).smul_right _)
    have hinv : ∀ k, ∀ z ∈ Cut ι x.q b H, T k z ∈ Cut ι x.q b H := by
      have hg' : ∀ (S : Module.End ℂ M) (Q : Set ℂ) (k : κ), Commute S (T k) → ∀ z ∈ gE S Q, T k z ∈ gE S Q :=
        fun S Q k h z hz => (iSup₂_le (a := (gE S Q).comap (T k)) fun a ha u hu =>
          mem_gE ha (Module.End.mapsTo_maxGenEigenspace_of_comm h a hu)) hz
      intro k z hz
      simp only [Cut, Submodule.mem_inf, Submodule.mem_iInf] at hz ⊢
      exact ⟨⟨hg' _ _ k (hTH k _).symm z hz.1.1, fun j => hg' _ _ k (hc (Sum.inr (Sum.inl j.val)) k) z (hz.1.2 j)⟩,
        fun j => hg' _ _ k (hc (Sum.inr (Sum.inr j.val)) k) z (hz.2 j)⟩
    let s : Finset κ := (Finset.range (2 * b + 2)).disjSum ((Finset.range (b + 2)).disjSum (Finset.range (b + 1)))
    have hs : ∀ k ∈ s, Cut ι x.q b H ≤ gE (T k) (P k) := by
      intro k hk z hz
      simp only [Cut, Submodule.mem_inf, Submodule.mem_iInf] at hz
      rcases k with m | j | j
      · by_cases hm : m = b + 1
        · subst hm
          simpa [T, P] using hz.1.1
        · have : gE (H m) Set.univ = ⊤ := by
            rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (H m)]
            exact iSup_le fun a u hu => mem_gE (Set.mem_univ a) hu
          simp [T, P, hm, this]
      · exact hz.1.2 ⟨j, Finset.mem_range.1 (Finset.inl_mem_disjSum.1 (Finset.inr_mem_disjSum.1 hk))⟩
      · exact hz.2 ⟨j, Finset.mem_range.1 (Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 hk))⟩
    have hj := joint T hc P s _ hinv hs hw
    show M.subtype w ∈ _
    refine (Submodule.span_le.2 ?_ : Submodule.span ℂ _ ≤ (Submodule.span ℂ _).comap M.subtype) hj
    rintro u ⟨-, hu⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · exact zero_mem _
    refine Submodule.subset_span ⟨u.2, ?_⟩
    have hev : ∀ m ≤ 2 * b + 1, ∃ a : ℂ, (m = b + 1 → ‖ι.symm a‖ = 1) ∧ u ∈ (H m).maxGenEigenspace a := by
      intro m hm
      obtain ⟨a, ha, hu'⟩ := hu (Sum.inl m) (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 (by omega)))
      exact ⟨a, fun e => by simpa [P, e] using ha, hu'⟩
    choose! h hh using hev
    have huniq : ∀ (S : Module.End ℂ M) (a : ℂ) (Q : Set ℂ), u ∈ S.maxGenEigenspace a →
        (∃ a' ∈ Q, u ∈ S.maxGenEigenspace a') → a ∈ Q := fun S a Q h1 ⟨a', ha', h2⟩ => by
      by_contra hn
      exact hu0 (gE_single hn h1 (mem_gE ha' h2))
    have h1 : u ∈ (1 : Module.End ℂ M).maxGenEigenspace 1 := mem_maxGenEigenspace_iff_exists_pow.2 ⟨1, by simp⟩
    have hz : ‖ι.symm (h (b + 1))‖ = 1 := (hh (b + 1) (by omega)).1 rfl
    have hz0 : h (b + 1) ≠ 0 := fun e => by simp [e] at hz
    have hP : ∀ j ≤ b + 1, ‖ι.symm (ι (ringZPow (x.q : Ql p) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ))) * h j) -
        (Nat.choose (b + 1) j : Ql p) * 1 ^ j‖ < 1 := fun j hj => by
      have := huniq _ _ _ (comb (Commute.one_right (H j)) (hh j (by omega)).2 h1 (signedPowerCoefficient ι x.q b j) (dP ι b j))
        (hu (Sum.inr (Sum.inl j)) (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 (by omega)))))
      change ‖ι.symm _‖ < 1 at this
      rwa [normalised_eigenvalue_sub_choose_succ, norm_mul, norm_sgn, one_mul] at this
    have hMc : ∀ j ≤ b, ‖ι.symm (ι (ringZPow (x.q : Ql p) ((j * (j + 1) / 2 : ℕ) : ℤ)) * (h (b + 1 + j) / h (b + 1))) -
        (Nat.choose b j : Ql p) * (-1) ^ j‖ < 1 := fun j hj => by
      have := huniq _ _ _ (comb (hH (b + 1 + j) (b + 1)) (hh (b + 1 + j) (by omega)).2 (hh (b + 1) (by omega)).2
        (cM ι x.q j) (binomialCoefficientImage ι b j)) (hu (Sum.inr (Sum.inr j)) (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 (by omega)))))
      change ‖ι.symm _‖ < 1 at this
      rwa [normalised_eigenvalue_sub_choose ι _ _ _ _ _ hz0, norm_mul, norm_mul, hz, norm_sgn, one_mul, one_mul] at this
    have e0 : h 0 = 1 := by
      have hh0 := (hh 0 (by omega)).2
      rw [show H 0 = 1 from HM_zero_eq_one σ (b + 1) hχ le_rfl] at hh0
      exact huniq _ _ {1} hh0 ⟨1, rfl, h1⟩
    obtain ⟨α, hα, hαe⟩ := roots_of ι (s := 1) (by simp)
      (fun j => ι (ringZPow (x.q : Ql p) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ))) * h j) (by simp [integerPower_eq_zpow, e0]) hP
    obtain ⟨β, hβ, hβe⟩ := roots_of ι (s := (-1 : Ql p)) (by simp)
      (fun j => ι (ringZPow (x.q : Ql p) ((j * (j + 1) / 2 : ℕ) : ℤ)) * (h (b + 1 + j) / h (b + 1))) (by simp [integerPower_eq_zpow, hz0]) hMc
    refine ⟨h, fun j => h (b + 1 + j) / h (b + 1), ⟨α, fun k => by simpa using hα k, fun j hj => ?_⟩,
      ⟨β, fun k => by simpa using hβ k, fun j hj => ?_⟩, fun j _ hj => ?_, ⟨h (b + 1), hz0, ?_, fun j _ hj => ?_⟩, e0,
      by simp [hz0]⟩
    · rw [hαe j hj, mul_assoc, hcoP]
    · rw [hβe j hj, mul_assoc, hcoM]
    · rw [parahoric_hecke_diagonal_eq σ (b + 1) hχ]
      exact (gEv_iff_mem_maxGenEigenspace_HM σ (b + 1) hχ le_rfl j _ u).2 (hh j (by omega)).2
    · exact (genEigenvec_central_iff σ (b + 1) hχ le_rfl _ u).2 (hh (b + 1) (by omega)).2
    · rw [hkJ_lp_mul_lm_eq_HJ σ (b + 1) hχ, mul_div_cancel₀ _ hz0]
      exact (gEv_iff_mem_maxGenEigenspace_HM σ (b + 1) hχ le_rfl (b + 1 + j) _ u).2 (hh _ (by omega)).2
  · rw [Submodule.span_le]
    rintro v ⟨hv, cp, cm, ⟨α, hα, hαe⟩, ⟨β, hβ, hβe⟩, hcp, ⟨cz, hcz, hgz, hcm⟩, hp0, hm0⟩
    let u : M := ⟨v, hv⟩
    refine ⟨i0 u, (hmap u).2 ?_, rfl⟩
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0]; exact zero_mem _
    have h1 : u ∈ (1 : Module.End ℂ M).maxGenEigenspace 1 := mem_maxGenEigenspace_iff_exists_pow.2 ⟨1, by simp⟩
    have hP : ∀ j ≤ b + 1, u ∈ (H j).maxGenEigenspace (cp j) := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · rw [show H 0 = 1 from HM_zero_eq_one σ (b + 1) hχ le_rfl, hp0]; exact h1
      · exact (gEv_iff_mem_maxGenEigenspace_HM σ (b + 1) hχ le_rfl j _ u).1 (by rw [← parahoric_hecke_diagonal_eq σ (b + 1) hχ]; exact hcp j hj' hj)
    have hzu : u ∈ (H (b + 1)).maxGenEigenspace cz := (genEigenvec_central_iff σ (b + 1) hχ le_rfl _ u).1 hgz
    have hMc : ∀ j ≤ b, u ∈ (H (b + 1 + j)).maxGenEigenspace (cz * cm j) := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · rwa [hm0, mul_one]
      · exact (gEv_iff_mem_maxGenEigenspace_HM σ (b + 1) hχ le_rfl _ _ u).1 (by rw [← hkJ_lp_mul_lm_eq_HJ σ (b + 1) hχ]; exact hcm j hj' hj)
    have hcz' : cz = cp (b + 1) := by
      by_contra hn
      exact h0 (gE_single (P := {cp (b + 1)}) hn hzu (mem_gE (Set.mem_singleton _) (hP _ le_rfl)))
    have cong : ∀ {m : ℕ} {γ : Fin m → ℂ} {s : Ql p}, ‖s‖ ≤ 1 → (∀ k, ‖ι.symm (γ k) - s‖ < 1) →
        ∀ j, ‖ι.symm ((Finset.univ.val.map γ).esymm j) - (m.choose j : Ql p) * s ^ j‖ < 1 := by
      intro m γ s hs hγ j
      have := esymm_close hs ((Finset.univ.val.map γ).map ι.symm) (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
        exact hγ k) j
      rw [show ((Finset.univ.val.map γ).map ι.symm).esymm j = ι.symm ((Finset.univ.val.map γ).esymm j) from
        ArtinGaloisProofs.DescendedFormCoefficients.esymm_hom (ι.symm : ℂ →+* Ql p) _ j] at this
      simpa using this
    have hPv : ∀ j ≤ b + 1, ‖ι.symm (ι (ringZPow (x.q : Ql p) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ))) * cp j) -
        (Nat.choose (b + 1) j : Ql p) * 1 ^ j‖ < 1 := fun j hj => by
      have e := hαe j hj
      rw [mul_assoc, hcoP] at e
      rw [mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) e]
      exact cong (by simp) (fun k => by simpa using hα k) j
    have hzn : ‖ι.symm cz‖ = 1 := by
      have := hPv (b + 1) le_rfl
      rw [Nat.choose_self, Nat.cast_one, one_pow, one_mul, map_mul, RingEquiv.symm_apply_apply, ← hcz'] at this
      have e : ‖ringZPow (x.q : Ql p) ((((b + 1) * (b + 1 - 1) / 2 : ℕ) : ℤ) - (((b + 1) * b : ℕ) : ℤ)) * ι.symm cz‖ = 1 := by
        rw [← sub_add_cancel (_ * ι.symm cz) (1 : Ql p), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_one]; exact this.ne), norm_one, max_eq_right this.le]
      rwa [norm_mul, integerPower_eq_zpow, norm_zpow, hqn, one_zpow, one_mul] at e
    simp only [Cut, Submodule.mem_inf, Submodule.mem_iInf]
    refine ⟨⟨mem_gE hzn hzu, fun j => mem_gE ?_ (comb (Commute.one_right (H j.val)) (hP j.val (by omega)) h1 _ _)⟩,
      fun j => mem_gE ?_ (comb (commute_HM_of_generic σ (b + 1) hχ le_rfl hF hg (by omega) _ _) (hMc j.val (by omega)) hzu _ _)⟩
    · show ‖ι.symm _‖ < 1
      rw [normalised_eigenvalue_sub_choose_succ, norm_mul, norm_sgn, one_mul]
      exact hPv j.val (by omega)
    · show ‖ι.symm _‖ < 1
      rw [normalised_eigenvalue_sub_choose ι _ _ _ _ _ hcz, norm_mul, norm_mul, hzn, norm_sgn, one_mul, one_mul, mul_div_cancel_left₀ _ hcz]
      have e := hβe j.val (by omega)
      rw [mul_assoc, hcoM] at e
      rw [mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) e]
      exact cong (by simp) (fun k => by simpa using hβ k) j.val

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
