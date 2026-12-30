import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.Part01
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N N' : B.HDiv ka K} {φ f F u : Fam ka K k → Om}

def ScalarActionSubgroup (φ : Fam ka K k → Om) {x} (ax : IsAdelicFamily x) (nx : φ x ≠ 0) : Subgroup (Fam ka K k) where
  carrier := {y | (∀ V, y V ∈ Kx k V) ∧ ∃ a, ∀ g, IsAdelicFamily g → φ (g * y) = a * φ g}
  one_mem' := ⟨fun _ => one_mem _, 1, by simp⟩
  mul_mem' := fun ⟨p, a, ha⟩ ⟨q, b, hb⟩ => ⟨fun V => mul_mem (p V) (q V), b * a, fun g hg => by
    rw [← mul_assoc, hb _ (adelic_mul hg (ad_of_forall_mem_Kx p)), ha g hg, mul_assoc]⟩
  inv_mem' := fun {y} ⟨p, a, ha⟩ => by
    have e : ∀ g, IsAdelicFamily g → φ g = a * φ (g * y⁻¹) := fun g hg => by
      simpa using ha _ (adelic_mul hg (ad_of_forall_mem_Kx (g := y⁻¹) fun V => inv_mem (p V)))
    have : a ≠ 0 := left_ne_zero_of_mul ((e x ax).symm.trans_ne nx)
    exact ⟨fun V => inv_mem (p V), a⁻¹, fun g hg => by rw [e g hg, inv_mul_cancel_left₀ this]⟩

theorem exists_projection_preserving_eigAt (g0 : G0) (fs : CuspFormsFiniteSupport) (lv : MassLevelChange) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    (h : IsCuspFormWithoutCentralCharacter N φ) (hf : IsFiniteOrderCuspForm N f) {x} (ax : IsAdelicFamily x) (nx : φ x ≠ 0) :
    ∃ F : Fam ka K k → Om, IsFiniteOrderCuspForm N F ∧ (∀ y a, (∀ V, y V ∈ Kx k V) → (∀ g, IsAdelicFamily g → φ (g * y) = a * φ g) → ∀ g, IsAdelicFamily g → a * F (g * y) = F g) ∧
      (∃ c : Om, c ≠ 0 ∧ ∀ d, DegreeClassIntegral N d (φ * F) = c * DegreeClassIntegral N d (φ * f)) ∧ ∀ sq V A, N V = 0 → EigAt sq f V A →
      (∀ t : Kˣ, B.IsUnif V (t : K) → ∀ n, {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | Lo.Len V.1 t c.out n}.Finite) → EigAt sq F V A := by
  have := fr.2.2.1
  have au := isLeftRightInvariantOfLevel_mul (isC0_au_top h) (au_top_of_isFiniteOrderCuspForm hf)
  have hs := finiteSupport_degree_part_cusp_mul g0 fs fr h au
  obtain ⟨g1, gc, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, ri, -, gI⟩ := gN N h.1
  set J := ScalarActionSubgroup φ ax nx
  have le : AdelicCongruenceSubgroup k N ≤ J ∧ (AdelicCongruenceSubgroup k N).relIndex J ≠ 0 := ⟨fun y hy => ⟨fun V => ((gJ y).1 hy V).1, 1, fun g hg => by rw [one_mul, h.2.2.1 _ _ hg ((gJ y).1 hy)]⟩,
    fun e => ri (Subgroup.relIndex_eq_zero_of_le_right (fun y (hy : y ∈ J) => ((gN 0 le_rfl).1 y).2 fun V => cong_zero_of_mem_Kx (hy.1 V)) e)⟩
  have fi := finite_cosets_out_mem_of_relIndex_ne_zero le.2
  have kc : ∀ c ∈ fi.toFinset, c.out ∈ J := fun c hc => fi.mem_toFinset.1 hc
  have ak : ∀ {y : Fam ka K k}, y ∈ J → IsAdelicFamily y := fun a => ad_of_forall_mem_Kx a.1
  have ky : ∀ y ∈ J, ∀ g, IsAdelicFamily g → φ (g * y) = φ (x * y) / φ x * φ g := fun y hy g hg => by
    obtain ⟨a, ha⟩ := hy.2
    rw [ha g hg, ha x ax, mul_div_cancel_right₀ _ nx]
  let F : Fam ka K k → Om := fun g => ∑ c ∈ fi.toFinset, φ (x * c.out) / φ x * f (g * c.out)
  have r : ∀ y a, (∀ V, y V ∈ Kx k V) → (∀ g, IsAdelicFamily g → φ (g * y) = a * φ g) → ∀ g, IsAdelicFamily g → a * F (g * y) = F g := fun y a hy ha g hg => by
    replace hy : y ∈ J := ⟨hy, a, ha⟩
    have iv : IsBiInvariant₂ ⊥ (AdelicCongruenceSubgroup k N) fun u => if IsAdelicFamily u then φ (x * u) / φ x * f (g * u) else 0 := fun u γ hγ w hw => by
      rw [Subgroup.mem_bot.1 hγ, one_mul]
      refine if_ctx_congr ((AdelicSubgroup ka K k).mul_mem_cancel_right (ak (le.1 hw))) (fun a => ?_) fun _ => rfl
      replace hw := (gJ w).1 hw
      rw [← mul_assoc, ← mul_assoc, h.2.2.1 _ _ (adelic_mul ax a) hw, hf.2.2.1 _ _ (adelic_mul hg a) hw]
    have := heckeOperator_translate (p := y) (Y₀ := J) (Y := J) (fun y hy h hh => mul_mem hy (le.1 hh))
      (fun u => (J.mul_mem_cancel_left hy).symm) iv y
    rw [hecke_operator_eq_sum fi, hecke_operator_eq_sum fi, mul_inv_cancel] at this
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun c hc => ?_).trans (this.trans (Finset.sum_congr rfl fun c hc => ?_))
    · rw [if_pos (adelic_mul (ak hy) (ak (kc c hc))), ← mul_assoc x, ← mul_assoc g, ky _ (kc c hc) _ (adelic_mul ax (ak hy)), ha x ax]
      field_simp
    · rw [one_mul, if_pos (ak (kc c hc))]
  have l : ∀ g, IsAdelicFamily g → ∀ γ, F (cst γ * g) = F g := fun g hg γ =>
    Finset.sum_congr rfl fun c hc => by rw [mul_assoc, (isC0_of_isFiniteOrderCuspForm hf).2.1 _ (adelic_mul hg (ak (kc c hc)))]
  have cF : IsFiniteOrderCuspForm N F := by
    refine ⟨hf.1, l, fun g y hg hy => ?_, ?_, fun j a b g hg => ?_⟩
    · simpa using r y 1 (fun V => (hy V).1) (fun g hg => by rw [one_mul, h.2.2.1 _ _ hg hy]) g hg
    · obtain ⟨M, hM, e⟩ := hf.2.2.2.1
      exact ⟨M, hM, fun g z hg hz cz => Finset.sum_congr rfl fun c hc => by rw [mul_assoc, e _ _ (adelic_mul hg (ak (kc c hc))) hz cz]⟩
    · choose! D hD using fun c (hc : c ∈ fi.toFinset) => hf.2.2.2.2 j a b _ (adelic_mul hg (ak (kc c hc)))
      obtain ⟨E, hE⟩ := (fi.toFinset.image D).bddBelow
      refine ⟨E, fun D' hD' R hR nu hn => ?_⟩
      simp only [F, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun c hc => by
        rw [← Finset.mul_sum, hD c hc D' (hD'.trans (hE (Finset.mem_coe.2 (Finset.mem_image_of_mem D hc)))) R hR nu hn, mul_zero]
  refine ⟨F, cF, r, ⟨_, Nat.cast_ne_zero.2 le.2, fun d => ?_⟩, fun sq V A hV hE ht =>
    eigAt_sum_mul hE.1 _ _ _ (fun c hc => heckeEigenAt_translate_integral (isC0_of_isFiniteOrderCuspForm hf) hV hE (kc c hc).1) ht⟩
  have H := (lv _ Om _ _ _ le.1 le.2 _).2 (hs d)
  rw [(gI d _ (isLeftRightInvariantOfLevel_mul (isC0_au_top h) (au_top_of_isFiniteOrderCuspForm cF))).2, (gI d _ au).2, ← H.2, ← ((lv _ Om _ _ _ le.1 le.2 _).1 H.1).2]
  congr 1
  funext g
  rw [hecke_operator_eq_sum fi, cut]
  have e : ∀ c ∈ fi.toFinset, (IsAdelicFamily (g * c.out) ∧ IsDeg (g * c.out) d) ↔ (IsAdelicFamily g ∧ IsDeg g d) := fun c hc =>
    and_congr ((AdelicSubgroup ka K k).mul_mem_cancel_right (ak (kc c hc))) (by rw [isDeg_mul_of_mem_Kx g (kc c hc).1])
  split_ifs with a
  · rw [Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [cut, if_pos ((e c hc).2 a), Pi.mul_apply, ky _ (kc c hc) g a.1]; ring
  · exact (Finset.sum_eq_zero fun c hc => if_neg (mt (e c hc).1 a)).symm
end PadicSections.G.FunctionFieldLanglands.B2
