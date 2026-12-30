import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.CMCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate ComplexOrder

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Descent
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
namespace Family
variable {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ)

theorem ind_eq (v : Pl ℚ) : ∃ T : Finset (Pl K), ∀ e, inductionToRat (ch e) v = ∑ w ∈ T, Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)) (e w) := by
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) v
  exact ⟨T, fun e => by simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset, ch, Multiset.singleton_bind]⟩

theorem mod_one (a v) : ∀ z ∈ inductionToRat (ch (kap φ a)) v, ‖z‖ = 1 := fun z hz => by
  obtain ⟨T, hT⟩ := ind_eq (K := K) v
  obtain ⟨w, -, h⟩ := Multiset.mem_sum.1 (hT _ ▸ hz)
  have f0 := ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1
  have := kap_norm φ a w
  rwa [← (Polynomial.mem_nthRoots f0).1 h, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne'] at this

theorem square {x : ℂ} (h : ‖x‖ = 1) (N m : ℕ) : 0 ≤ ∑ a ∈ Finset.range N, ∑ a' ∈ Finset.range N, (x ^ (a - a' : ℤ)) ^ m := by
  have := mul_star_self_nonneg (∑ a ∈ Finset.range N, (x ^ a) ^ m)
  rw [star_sum, Finset.sum_mul_sum] at this
  refine this.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_)
  rw [zpow_sub₀ (norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)), star_pow, star_pow, star_def, ← inv_eq_conj h, ← mul_pow, inv_pow, zpow_natCast, zpow_natCast, div_eq_mul_inv]

theorem ind_pos (N j : ℕ) (v) : 0 ≤ ∑ a ∈ Finset.range N, ∑ a' ∈ Finset.range N, FunctorialLifts₂.ps j (inductionToRat (ch (kap φ (a - a'))) v) := by
  obtain rfl | hj := j.eq_zero_or_pos
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by simp [FunctorialLifts₂.ps]
  obtain ⟨T, hT⟩ := ind_eq (K := K) v
  simp only [hT, FunctorialLifts₂.ps, Proofs₂.ExactTransferIsobaricSums.multiset_map_sum_distrib, Multiset.sum_sum, fun w z => eisenstein_sums_aux_two _ _ z ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1 hj, Finset.sum_comm (t := T)]
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · simp only [← Finset.mul_sum]
    exact mul_nonneg (Nat.cast_nonneg _) (square (X_norm φ w.ne_bot) _ _)
  · simp

theorem single {S : Finset (Pl K)} {γ : Sys K} {r} {c : Fin r → Sys K} {n} (h : Fam S γ c n) (p : 0 < ∑ i, n i) (h1 : HasMeanInnerProduct (tr γ) (tr γ) 1) : IsCuspidalSystemOfRank S (∑ i, n i) γ := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero p.ne'
  have cu (i) : IsUnimodularCuspidalOff S (c i) := let ⟨f, _, p⟩ := h.1 i; ⟨⟨f, p⟩, fun v hv => unr K f v _ (p v hv)⟩
  have cd (v) (hv : v ∉ S) : ((∑ l ∈ Finset.univ.erase i, c l) v).card = ∑ l ∈ Finset.univ.erase i, n l := by
    rw [Finset.sum_apply, Multiset.card_sum]
    exact Finset.sum_congr rfl fun l _ => let ⟨_, e, p⟩ := h.1 l; (p v hv).1.trans e
  have e (v) (hv : v ∉ S) : γ v = c i v + (∑ l ∈ Finset.univ.erase i, c l) v := by
    rw [h.2 v hv, Finset.sum_apply, Finset.add_sum_erase _ (c · v) (Finset.mem_univ i)]
  obtain ⟨v, hv, z⟩ := ((ev_notMem S).and ((Part.two (cu i).wa ((was K).sum _ _ c fun l _ => (cu l).wa) ((ev_notMem S).mono e) h1).resolve_left (Part.ne (cu i)))).exists
  have z0 : ∑ l ∈ Finset.univ.erase i, n l = 0 := by rw [← cd v hv, z]; rfl
  obtain ⟨f, f1, f2⟩ := h.1 i
  refine ⟨f, by rw [← Finset.add_sum_erase _ n (Finset.mem_univ i), z0, f1, add_zero], fun u hu => ?_⟩
  rw [e u hu, Multiset.card_eq_zero.1 ((cd u hu).trans z0), add_zero]
  exact f2 u hu

variable [IsCMField K]

theorem rk (a) : IsCuspidalSystemOfRank ∅ 1 (ch (kap φ a)) := (isCharacter_kap_exponent φ a).imp fun _ h => ⟨h.1, fun v _ => h.2.1 v⟩
theorem cuspCondition₂ (a) : IsUnimodularCuspidalOff ∅ (ch (kap φ a)) := ⟨(rk φ a).imp fun _ h => h.2, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ kap_norm φ a v⟩

theorem wa (hQ : AutomorphyOverRat) (a) : IsWeaklyAutomorphic (inductionToRat (ch (kap φ a))) := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  have P := s_pre L Θ hE
  refine hQ L Θ hE _ (P.induce K _ (P.congr K _ _ (P.twist K _ _ (P.restrict K _ P.one) (cuspCondition₂ φ a).1) (.of_forall fun v => ?_)))
  simp [tw, res, SatakeSystemBackground.one, ch]

theorem inf {a} (w : IsWeaklyAutomorphic (inductionToRat (ch (kap φ a)))) : ∃ L, HasIsobaricInfinitesimalCharacter₂ (inductionToRat (ch (kap φ a))) L ∧ ∀ τ, Module.finrank ℚ K ≤ (L τ).count 0 + 2 := by
  obtain ⟨Y, hY⟩ := (was ℚ).toI _ w
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one ℚ).2.2.1 Y _ hY
  obtain ⟨θ, -, h1, h2⟩ := isCharacter_kap_exponent φ a
  have := Proofs₂.ExactTransfers_hlI.sums s_Ra_adelesLocallyCompact numberFieldPlaces_aux_holds deepCharacters_dch_holds s_CayleyRelation_godementJacquetTestFunction euler_product_functions_far_right s_CayleyRelation_St_rel
    s_CayleyRelation_St_key s_CayleyRelation_St_sets s_WhittakerExponentBound_St_cL s_WhittakerExponentBound_St_cIv global_archimedean_vectors_aux_three
    s_RankinSelbergIntegrals_St_herm weak_induction_has_no_shift θ (ch (kap φ a)) _ (.of_forall h1) h2 L hL
  exact ⟨L, hL, fun τ => by rw [← Fintype.sum_subsingleton L τ, this]; exact ex_count φ a⟩

attribute [local irreducible] kap in
theorem inner_induced_self_eq_one [IsGalois ℚ K] {a} (ha : a ≠ 0) (w : IsWeaklyAutomorphic (inductionToRat (ch (kap φ a)))) : HasMeanInnerProduct (tr (inductionToRat (ch (kap φ a)))) (tr (inductionToRat (ch (kap φ a)))) 1 := by
  obtain ⟨n, hn⟩ := (waP ℚ _ _ w w).1
  have M := auxiliary_assembly_step_holds K
  have c : cj (inductionToRat (ch (kap φ a))) = inductionToRat (cj (ch (kap φ a))) := funext fun v => (s_InducedParameters_St_prj ℚ K v _).2.2.1.symm
  obtain ⟨α, hα⟩ : ∃ α : Sys K, α = fun v => ten (ch (kap φ a) v) (res K (cj (inductionToRat (ch (kap φ a)))) v) := ⟨_, rfl⟩
  have e : ∀ᶠ v in cofinite, α v = ∑ σ : Gal(K/ℚ), {kap φ a v * conj (kap (φ.comp σ) a v)} := (chi K).2.1.mono fun v hv => by
    simp only [hα, c, hv, ten, ch, cj, Multiset.singleton_bind, Multiset.map_singleton, Proofs₂.ExactTransferIsobaricSums.multiset_map_sum_distrib, kap_gal]
  have t : Tm α := ⟨∑ _ : Gal(K/ℚ), 1, e.mono fun v hv => ⟨by rw [hv, Multiset.card_sum]; simp only [Multiset.card_singleton], fun z hz => by
    obtain ⟨σ, -, h⟩ := Multiset.mem_sum.1 (Multiset.mem_of_le hv.le hz)
    rw [Multiset.mem_singleton.1 h, norm_mul, norm_conj, kap_norm, kap_norm, one_mul]⟩⟩
  have m1 := (indM K α α t).1 n (by
    refine (congrArg (HasDirichletMean₂ · (n : ℂ)) (funext fun v => ?_)).mpr hn
    rw [← Uniq.trace_tensor_conj, hα]
    refine congrArg Multiset.sum ((s_InducedParameters_St_prj ℚ K v _).1 _ fun h => ?_)
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    simpa [(map_eq_zero _).1 e] using mod_one φ a v z hz)
  have m0 (σ : Gal(K/ℚ)) : HasDirichletMean₂ (fun v => kap φ a v * conj (kap (φ.comp σ) a v)) (if σ = 1 then 1 else 0) := by
    have := IsUnimodularCuspidalOff.ip M (cuspCondition₂ φ a) (cuspCondition₂ (φ.comp σ) a)
    simp only [HasMeanInnerProduct, tr, ch, Multiset.sum_singleton] at this
    convert this using 2
    exact ⟨fun h v _ => congrArg (fun ψ => ch (kap ψ a) v) (RingHom.ext fun _ => by simp [h]), fun g => gal_ne φ ha (.of_forall fun v => g v (by simp))⟩
  have m2 := M.sum _ Finset.univ _ _ fun σ _ => ⟨⟨1, fun v => by simp [kap_norm]⟩, m0 σ⟩
  have m3 := M.ae _ (∑ σ : Gal(K/ℚ), fun v => kap φ a v * conj (kap (φ.comp σ) a v)) _ (M.tm _ t) (e.mono fun v hv => by
    simp only [tr, hv, Multiset.sum_sum, Finset.sum_apply, Multiset.sum_singleton]) m1
  have u {f : Pl K → ℂ} {c d} (h : HasDirichletMean₂ f c) (h' : HasDirichletMean₂ f d) : c = d := tendsto_nhds_unique h h'
  rwa [u m3 m2, Fintype.sum_ite_eq'] at hn

theorem main [IsGalois ℚ K] (he : St_euler) (hu : St_unr) (hl : LocalFactorsProductInduction) (hQ : AutomorphyOverRat) {M : ℕ} (hM : Module.finrank ℚ K = M + 2) :
    ∃ P₀, Family M P₀ fun a => inductionToRat (ch (kap φ a)) := by
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨P₀, hP, -⟩ := number_field_places_third_quadratic_statement ℚ (discr K) (Int.cast_ne_zero.2 (discr_ne_zero K))
  have cd (a v) (hv : v ∉ P₀) : (inductionToRat (ch (kap φ a)) v).card = M + 2 :=
    (((s_InducedParameters_St_prj ℚ K v _).2.2.2.2 1 fun _ _ => rfl).2.2 (mt (hP v).2 hv)).trans (by rw [mul_one, hM])
  refine ⟨P₀, fun a v hv => ⟨(cd a v hv).le, mod_one φ a v⟩, fun N j v _ => ind_pos φ N j v, fun a ha => ⟨?_, ?_⟩, fun P _ j hj => ?_⟩
  · have w := wa φ hQ a
    have l : lr (inductionToRat (ch (kap φ a))) = inductionToRat (ch (kap φ a)) := ((hl K ∅ 1 _ (rk φ a)).2 w).trans (congrArg _ (funext fun v => by
      obtain ⟨f, -, hf⟩ := rk φ a
      have s (x) : RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, fun _ => f, 0⟩ x (ch (kap φ a) x) := ⟨fun _ => _, fun _ => hf x (by simp), by simp⟩
      exact ((s_lr K (unr K)).sat _ _ ⟨fun _ => rfl, .of_forall s⟩).2 v _ (s v)))
    obtain ⟨Y, hY, -⟩ := (s_lr ℚ (unr ℚ)).full _ w
    obtain ⟨v, hv, b, b1, b2⟩ := ((ev_notMem P₀).and hY.2).exists
    have r : M + 2 = Y.rank := by
      rw [← cd a v hv, b2, Multiset.card_sum]
      exact Finset.sum_congr rfl fun i _ => (Multiset.card_map _ _).trans (b1 i).1
    obtain ⟨c, hc⟩ := hu ℚ P₀ Y _ hY fun v hv => by rw [l]; exact ⟨(cd a v hv).trans r, mod_one φ a v⟩
    rw [l] at hc
    exact r ▸ single hc (r ▸ M.succ.succ_pos : 0 < Y.rank) (inner_induced_self_eq_one φ ha w)
  · exact (inf φ (wa φ hQ a)).imp fun L h => ⟨h.1, fun τ => by have := h.2 τ; omega⟩
  · obtain ⟨S, hS⟩ := (numberFieldPlaces_aux_holds ℚ K).1 P
    refine (kap_size φ S j (by omega)).imp fun C h a ha => (h a ha).imp fun Λ g => ⟨⟨g.1.1, (he K P S 1 _ hS (fun v _ => ?_) Λ).1 g.1.2⟩, hM ▸ g.2⟩
    exact ⟨le_rfl, (cuspCondition₂ φ a).2 v (by simp)⟩

end Family

theorem s_family : St_family := fun he hu hl hQ => frequently_atTop.2 fun N => by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (N + 3)
  have : NeZero p := ⟨pp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  have := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p, rfl, by omega⟩
  have := IsCyclotomicExtension.isGalois {p} ℚ (CyclotomicField p ℚ)
  obtain ⟨P₀, h⟩ := Family.main (K := CyclotomicField p ℚ) (Classical.arbitrary _) he hu hl hQ (M := p - 3) (by
    rw [IsCyclotomicExtension.finrank (n := p) _ (Polynomial.cyclotomic.irreducible_rat pp.pos), Nat.totient_prime pp]; omega)
  exact ⟨p - 3, by omega, P₀, _, h⟩

end GeneralLinearForms.NoTransfers
