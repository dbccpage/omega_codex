import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Existence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.ReciprocityLaws
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)


namespace RankOneGammaFactors
open MeasureTheory Polynomial GeneralLinearForms.Main.Top GeneralLinearForms.Link GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.Loc GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.DeepCharacters ArtinMapAndLocalConstantLaws
open scoped ComplexConjugate
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {f : Form K} {v : Pl K} {χ : (Ad K)ˣ →* ℂ}

theorem lr_system [Footing] (h : IsChar χ) (v : Pl K) : lr (system χ) v = if ∃ e, IsUnramifiedWithValueAt χ v e then system χ v else 0 :=
  have ⟨R, L⟩ := s_laws
  have ⟨p, t, hp⟩ := (L.2.choose_spec K).2.1 v
  (s_artin K R p t v L hp).2 χ h

theorem norm_lr_system [Footing] (h : IsChar χ) : ∀ z ∈ lr (system χ) v, ‖z‖ = 1 := fun z m => by
  rw [lr_system h] at m
  split_ifs at m with u
  · obtain ⟨e, he⟩ := u
    obtain ⟨ϖ, hϖ⟩ := Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
    rw [system_eq he, Multiset.mem_singleton] at m
    simpa [m, h.abs] using congrArg norm (he ϖ 1 hϖ).symm
  · simp at m

omit [AdeleTopologyProperties K] in
theorem exists_char (f1 : f.n = 1) : ∃ χ, IsChar χ ∧ ∀ v a, Sat v f.φ a → ∃ z, a = {z} ∧ IsUnramifiedWithValueAt χ v z :=
  have ⟨χ, c, _, s⟩ := (adelic_analysis_character_statement K).1 f
  ⟨χ, c, fun v a h => have ⟨z, e⟩ := Multiset.card_eq_one.1 (h.1.trans f1); ⟨z, e, by simpa [e] using (s v a h).1⟩⟩

theorem norm_lr [Footing] (hf : Eigen f) (f1 : f.n = 1) : ∀ z ∈ lr (FunctorialLifts₂.sat f) v, ‖z‖ = 1 := by
  obtain ⟨χ, c, s⟩ := exists_char f1
  rw [(api K).congr _ (system χ) (hf.mono fun u ⟨a, h⟩ => have ⟨z, e, m⟩ := s u a h; by rw [FunctorialLifts₂.sat_eq h, system_eq m, e])]
  exact norm_lr_system c

theorem loc [Footing] (hf : Eigen f) (f1 : f.n = 1) (v β a w) : IsEps v f β a w ↔ β = lr (FunctorialLifts₂.sat f) v ∧ (a, w) = epsilonExponentAndRootNumber v f := by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨c, P, Q, β, C, j, hG, hR, -, -, ray, hC, h⟩ := s_SelbergMembership_St_loc K v μ f hf
  obtain ⟨e, e2, he⟩ := sgn v hf
  obtain ⟨d, hd, -⟩ := dif (K := K)
  have e1 : ‖e‖ = 1 := norm_eq_one_of_pow_eq_one e2 two_ne_zero
  have := n0 e1
  obtain rfl := lr_eq (api K) hf hG hR h fun z hz => ⟨(ray z hz).1, by
    have := s_WhittakerRays_St_half K v f z (ray z hz)
    rw [ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
    rw [← Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 (ray z hz).1) 2) (one_pos.trans (q1 v)), Real.log_pow]
    push_cast; linarith⟩
  have C0 := norm_pos_iff.2 hC
  have C1 := ofReal_ne_zero.2 C0.ne'
  have ex : IsEps v f _ (epsilonExponentAndRootNumber v f).1 (epsilonExponentAndRootNumber v f).2 := Classical.epsilon_spec (p := fun x : ℤ × ℂ => IsEps v f (lr (FunctorialLifts₂.sat f) v) x.1 x.2)
    ⟨(-j - f.n * d v, ‖C‖ * e / C), isEps (fun z m => ⟨(ray z m).1, (norm_lr hf f1 z m).le⟩) (by simp [e1, hC]) hd hG hR he C0
      (by convert show Rel v P Q _ j C from h using 1; exacts [by ring, by field_simp])⟩
  have u : ∀ β a w, IsEps v f β a w → β = lr (FunctorialLifts₂.sat f) v ∧ (a, w) = (-j - f.n * d v, ‖C‖ * e / C) := fun β a w i => by
    obtain ⟨r, hr, φ, hφ, k⟩ := f4 μ i hf hd
    have w0 := n0 i.2.1
    have r0 := ofReal_ne_zero.2 hr.ne'
    rw [neg_iff hG hR hφ w0 he] at k
    obtain rfl := lr_eq (api K) hf hG hR k fun z hz => ⟨(i.1 z hz).1, (pow_le_one₀ (norm_nonneg _) (i.1 z hz).2).trans_lt (q1 v)⟩
    obtain ⟨rfl, rfl⟩ := k.uniq h (by simp [*]) hC hR.1
    refine ⟨rfl, Prod.ext (by ring) ?_⟩
    simp only [norm_mul, norm_div, e1, i.2.1, norm_real, Real.norm_of_nonneg hr.le, div_one, mul_one]
    field_simp
  exact ⟨fun i => ⟨(u _ _ _ i).1, (u _ _ _ i).2.trans (u _ _ _ ex).2.symm⟩, by rintro ⟨rfl, e⟩; rwa [← e] at ex⟩

theorem solves [Footing] (hf : Eigen f) (f1 : f.n = 1) (v) : IsEps v f (lr (FunctorialLifts₂.sat f) v) (epsilonExponentAndRootNumber v f).1 (epsilonExponentAndRootNumber v f).2 := (loc hf f1 v _ _ _).2 ⟨rfl, rfl⟩

theorem gam_bar [Footing] (hf : Eigen f) (f1 : f.n = 1) (v) {d} (hd : Dif d) :
    Gam v ⟨f.n, f.pos, _, Proofs₂.ConjugateCuspForms.cusp_conj _ f.cusp⟩ ((lr (FunctorialLifts₂.sat f) v).map conj) (-(epsilonExponentAndRootNumber v f).1 - f.n * d v) (epsilonExponentAndRootNumber v f).2 := fun μ _ c P Q hG hR => by
  obtain ⟨r, hr, φ, hφ, k⟩ := f4 μ (solves hf f1 v) hf hd
  have w1 := (solves hf f1 v).2.1
  have := (localEquation_iff_rel hG hR (s_IwahoriForms_St_clB K _ _ _ _ _ _ φ (hf.mono fun v ⟨a, h⟩ => ⟨a, h, Proofs₂.ConjugateCuspForms.sat_conj v _ a h⟩) hφ) (by simpa using n0 w1)).1 k.bar
  rw [← inv_eq_conj w1, div_inv_eq_mul, conj_ofReal, neg_add'] at this
  exact ⟨r, hr, this⟩

variable (K) in
open GammaMultiplicativity in
theorem twist [Footing] : ∃ g : ind.DirichletCharacterFamily, ∀ M₁ S (f : Form K) a d, f.n = 1 → DeepCharacters.IsPlacesOverModulus M₁ S → Par f S a → Dif d → (∀ v ∉ S, d v = 0) →
    ind.Fam M₁ S a (lr (FunctorialLifts₂.sat f)) (fun u => (epsilonExponentAndRootNumber u f).2) (fun u => (epsilonExponentAndRootNumber u f).1 + f.n * d u) g (Module.finrank ℚ K) := by
  obtain ⟨g, gj⟩ := explicitGodementJacquetStep_holds s_side s_lift K
  refine ⟨fun M j χ => conj (g M j χ), fun M₁ S f a d f1 ex par hd d0 => ?_⟩
  have ei : ∀ {f : Form K} {a}, Par f S a → Eigen f := fun h => S.eventually_cofinite_notMem.mono fun v hv => ⟨_, h v hv⟩
  let f' : Form K := ⟨f.n, f.pos, _, Proofs₂.ConjugateCuspForms.cusp_conj _ f.cusp⟩
  have par' : Par f' S fun u => (a u).map conj := fun v hv => Proofs₂.ConjugateCuspForms.sat_conj v _ _ (par v hv)
  choose μ hμ using fun u => (s_GodementJacquet_St_lcF K u).2.1
  choose c P Q _ _ _ hG hR _ using fun u => s_SelbergMembership_St_loc K u (μ u) f' (ei par')
  choose r r0 hr using fun u => gam_bar (ei par) f1 u hd (μ u) _ _ _ (hG u) (hR u)
  obtain ⟨A, B, dA, A0, h⟩ := gj M₁ S f' _ d μ c P Q ex par' hd d0 hμ fun u _ => ⟨hG u, hR u⟩
  refine ⟨_, fun s => conj (B (conj s)), (ent dA A0 one_ne_zero).1, (ent dA A0 one_ne_zero).2, fun M T dv eT => ?_⟩
  obtain ⟨ω, ω1, h⟩ := h M T dv eT
  refine ⟨conj ω, by simpa, h.mono fun j h χ hχ => ?_⟩
  obtain ⟨Z, ρ, σ, dZ, Z0, ρ0, h⟩ := h χ hχ
  have e0 := fun u (hu : u ∈ S \ T) => dirichletValue_ne_zero eT χ (Finset.mem_sdiff.1 hu).2
  have R0 : 0 < ∏ u ∈ S \ T, r u := Finset.prod_pos fun u _ => r0 u
  have R1 := ofReal_ne_zero.2 R0.ne'
  choose! τ hτ using fun u hu => Loc.far u ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (e0 u hu))).not.2 (hR u).1)
  obtain ⟨t, ht⟩ := (Finset.image τ (S \ T)).bddAbove
  refine ⟨_, ρ / ∏ u ∈ S \ T, r u, max σ t, (ent dZ Z0 R1).1, (ent dZ Z0 R1).2, div_pos ρ0 R0, fun s hs => ?_⟩
  obtain ⟨l, l', l0, l1, h1, h2, h3, h4⟩ := h (conj s) (max_lt_iff.1 hs).1
  refine ⟨conj l, conj l', by simpa, by simpa, LR_conj h1, ?_, ?_, ?_⟩
  · rw [show iv (fun u => (a u).map conj) = fun u => (iv a u).map conj from _root_.funext fun u => by simp [iv]] at h2
    simpa only [Pi.inv_def, map_inv₀] using LR_conj h2
  · have q0 : ∏ u ∈ S \ T, conj ((Q u).eval (dc χ u * qs u (conj s))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => by
      simpa using hτ u hu (conj s) ((ht (Finset.mem_image_of_mem τ hu)).trans_lt (max_lt_iff.1 hs).2)
    have k := Finset.prod_congr rfl fun u hu => show ((epsilonExponentAndRootNumber u f).2 * (conj (dc χ u) * qs u s) ^ ((epsilonExponentAndRootNumber u f).1 + f.n * d u) * eulerFactorPolynomial (lr (FunctorialLifts₂.sat f) u) (conj (dc χ u) * qs u s)) *
        conj ((P u).eval (dc χ u * qs u (conj s))) = r u * conj ((Q u).eval (dc χ u * qs u (conj s))) * eul' u (lr (FunctorialLifts₂.sat f) u) (conj (dc χ u) * qs u s) by
      have X0 := mul_ne_zero (e0 u hu) (residueCpow_ne_zero (v := u) (conj s))
      have w1 := (solves (ei par) f1 u).2.1
      have w0 := n0 w1
      have i := congrArg conj (hr u _ X0)
      rw [← conj_conj (qs u s), ← residueCpow_conj, ← map_mul]
      generalize dc χ u * qs u (conj s) = Y at *
      simp only [map_mul, ← eul_conj, ← eul'_conj, Multiset.map_map, Function.comp_def, conj_conj, Multiset.map_id', map_zpow₀, map_inv₀, conj_ofReal, ← neg_add', _root_.zpow_neg, ← inv_eq_conj w1] at i
      have := zpow_ne_zero ((epsilonExponentAndRootNumber u f).1 + f.n * d u) ((_root_.map_ne_zero conj).2 X0)
      field_simp at i
      linear_combination i
    have h3 := congrArg conj h3
    rw [Finset.prod_mul_distrib, eq_comm, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← ofReal_prod] at k
    simp only [map_mul, map_prod] at h3
    apply mul_left_cancel₀ q0
    rw [mul_left_comm, ← mul_div_assoc, h3, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← k]
    field_simp
  · have := congrArg conj h4
    simp only [map_sub, map_one, map_mul, map_pow, conj_ofReal, ← Complex.exp_conj, conj_conj, f', f1, pow_one, Nat.cast_one, mul_one] at this ⊢
    rw [this, ofReal_div]; ring

end RankOneGammaFactors
end GeneralLinearForms.Deligne
