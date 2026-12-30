import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.GenericCuspidalSystem
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

namespace CuspidalSystemBaseChange
variable {K : Type} [Field K] [NumberField K]

theorem rk_pos {α : Sys K} {d : ℕ} (i : Irr α) (k : HasRank₃ d α) : 0 < d := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  have k' : ∀ᶠ v in cofinite, (α v).card = 0 := k
  exact one_ne_zero (Pair.unique i (hasDirichletMean_zero_of_eventually_zero (k'.mono fun v hv => by simp [tr, Multiset.card_eq_zero.1 hv])))

variable [IsGalois ℚ K]

theorem inside_ind {ρ : Sys K} {c : Sys ℚ} (h : Inside ρ (res K c)) : Inside (res K (inductionToRat ρ)) (res K c) := by
  have Gl := Main.Top.separating_hecke_characters_galois_statement ℚ K
  have h' := (degs K).up _ ((degs K).down _ h)
  refine (h'.and (Descent.chi K).2.1).mono fun v hv p z hz => ?_
  rw [hv.2, Multiset.mem_sum] at hz
  obtain ⟨σ, -, hz⟩ := hz
  obtain ⟨u1, u2, -⟩ := Gl.under σ v
  have u3 : (Hk.gal σ v).asIdeal.inertiaDeg (𝓞 ℚ) = v.asIdeal.inertiaDeg (𝓞 ℚ) := u2
  have p1 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := p
  have y := hv.1 _ u1 (u3.trans p1) hz
  rw [res, u1, u3] at y
  exact y

theorem rk_ind_pos {ρ : Sys K} {d : ℕ} (i : Irr ρ) (k : HasRank₃ d (res K (inductionToRat ρ))) : 0 < d := by
  have Gl := Main.Top.separating_hecke_characters_galois_statement ℚ K
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  refine (rk_pos (d := 0) i ((Filter.Eventually.and k (Descent.chi K).2.1).mono fun v hv => ?_)).ne rfl
  have h1 := Multiset.card_eq_zero.1 hv.1
  rw [hv.2, Finset.sum_eq_zero_iff] at h1
  have h2 := h1 1 (Finset.mem_univ _)
  rw [Gl.one] at h2
  exact Multiset.card_eq_zero.2 h2

theorem high {R : Cls} (Kt : ParameterClassHypotheses R) (le : Module.finrank ℚ K ≤ 2) (es : ∀ S (f : Form K) c, 3 ≤ f.n → Par f S c → ∃ α, R K α ∧ Irr α ∧ Inside α c)
    {n : ℕ} (hn : 3 ≤ n) : ∃ h, ∀ w S (c : Sys ℚ), Inert K w → w ∉ S → IsUnimodularCuspidalOff S c → HasRank₃ n c → Gen h (c w) →
      ∃ γ, R ℚ γ ∧ Irr γ ∧ HasRank₃ n γ ∧ HasPositiveUpperDirichletMean fun v => tr γ v * conj (tr c v) := by
  have P := Kt.pre
  have A := Kt.alg
  have I := Kt.ex.1 K
  obtain ⟨ε, e0, dn⟩ := Kt.down n 2
  obtain ⟨h, dim⟩ := Kt.dim n (by omega) 4 ε e0
  obtain ⟨M, L, co⟩ := Kt.dir
  refine ⟨2 * h + 2, fun w S c iw hw hc kc g => ?_⟩
  have ic := irr_inert Kt.unr Kt.ex le iw hw hc (gen_mono g (Nat.le_add_left _ _))
  obtain ⟨T, hT, gv⟩ := exists_cuspidal_res_and_generic Kt.unr Kt.ex K le hw hc ic (gen_mono g (Nat.le_add_right _ _))
  obtain ⟨f, hf⟩ := hT.1
  have fn : f.n = n := rk_unique (α := res K c) ((ev_notMem T).mono fun v hv => (hf v hv).1) (rk_res kc)
  obtain ⟨α, rα, iα, sα⟩ := es T f _ (hn.trans_eq fn.symm) hf
  have rβ := P.induce K α rα
  have rA := P.restrict K _ rβ
  obtain ⟨d, hd⟩ := exists_hasRank_of_tempered ((A K).tm _ rA)
  obtain ⟨m, hm⟩ := (A K).ip _ _ rA rA
  have m4 : m ≤ 4 := (norm_res_ind P A I rα iα hm).trans (Nat.pow_le_pow_left le 2)
  have wd : IsWeaklyAutomorphic (dt (res K (inductionToRat α))) := by
    rw [det_res_eq_res_det]
    exact I.up _ (Kt.chars.2 _ ((A ℚ).dt _ rβ)).1
  obtain ⟨ρ, rρ, kρ, near⟩ := dim K T _ _ d m hT (rk_res kc) gv rA hd (rk_ind_pos iα hd) hm m4 wd (inside_ind sα)
  obtain ⟨θ, k, rθ, iθ, kθ, nθ, cθ⟩ := dn K c ρ M le hc.tm kc ic rρ kρ near L
  have k2 : k ^ 2 ≤ 2 * 1 := (norm_res P A I rθ nθ (b := 1) (by rw [Nat.cast_one]; exact iθ)).trans (Nat.mul_le_mul_right 1 le)
  have k0 : 0 < k := Nat.pos_of_mul_pos_right (rk_pos iθ kθ)
  obtain rfl : k = 1 := by nlinarith
  rw [one_mul] at kθ
  exact ⟨θ, rθ, iθ, kθ, co _ (Pair.bounded_mul_conj (bd (A ℚ) rθ) ((auxiliary_assembly_step_holds ℚ).tm _ hc.tm)) (e0.trans_le cθ)⟩

end CuspidalSystemBaseChange

theorem s_high : St_high := by
  intro R Kt n hn
  have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  exact CuspidalSystemBaseChange.high (K := GaussianRationalField) Kt CuspidalSystemBaseChange.finrank_gaussian_field_le_two Kt.es hn

end UnramifiedPlaces.PotentialAutomorphy
