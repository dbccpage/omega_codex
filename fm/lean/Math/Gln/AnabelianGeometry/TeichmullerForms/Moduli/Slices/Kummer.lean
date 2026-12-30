import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.ChartMaps
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ChartExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Hurwitz Slices Function

namespace Slice
variable {k A R : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] {g : ℕ} {G G' : Type}
  [Group G] [Fintype G] [Group G'] [Fintype G'] {π : G' →* G} (S : Slice k g G)

theorem exists_isFlow_of_isQuotient [IsDomain A] {V : Chart k g G' S.n} {ρ : V.A →ₐ[k] A} {φ : S.A →ₐ[k] A}
    (h : (S.fibre φ).IsQuotient π (V.fibre ρ)) (hφ : ∀ i, φ (S.coordinate i) ≠ 0) {δ : Derivation k A A}
    (hδ : ∀ e, ρ (V.parameter e) ∣ δ (ρ (V.parameter e))) (c : Fin (3 * g - 3) → A)
    (hc : ∀ j, δ (φ (S.coordinate j)) = c j * φ (S.logFactor j)) : ∃ p, IsFlow (V.fibre ρ) δ p ∧
      ∀ j, pairing p (comap π (Series.map (φ : S.A →+* A) (S.frame j))) = Fintype.card G' * c j := by
  let := ratAlgebra k A
  obtain ⟨p, hp⟩ : ∃ p, IsFlow (V.fibre ρ) δ p := by
    have (l : V.Index) : ρ (V.logFactor l) ∣ δ (ρ (V.coordinate l)) := by
      obtain _ | _ | e := l <;> simp [Chart.logFactor, Chart.coordinate, hδ]
    choose c hc using this
    exact ⟨_, V.isFlow_fibre ρ c fun l => (hc l).trans (mul_comm ..)⟩
  refine ⟨p, hp, fun j => ?_⟩
  have h₁ := hp.quotient h
  have h₂ : IsFlow (S.fibre φ) δ _ := (isFlow_map_iff _).2
    (lifts_sum S.isFlow _ c (S.tangent_eq_sum (t := φ) ((IsTangent.derivation δ).comp φ) hc))
  have hq := S.map_frame_mem_quadratic φ j
  rw [fibre_eq_chart_fibre] at h₁ h₂ hq
  rw [pairing_comap h.1, pairing_congr (S.chart.isStable_fibre_map _).toIsAdmissible
    (S.chart.dvd_sub_of_isFlow (fun e => by simpa [S.coordinate_node] using hφ (S.node e)) h₁ h₂) hq.1.1, pairing_sum_frame,
    ← mul_assoc, ← Nat.cast_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← π.ker.card_mul_index,
    Subgroup.index_ker, π.range_eq_top_of_surjective h.1, Subgroup.card_top]

theorem exists_transversal (V : Chart k g G' S.n) {ψ : S.chart.A →ₐ[k] V.A} (h : (S.chart.fibre ψ).IsQuotient π V.cover)
    {κ : S.A →ₐ[k] R} (hκ : (κ : S.A →+* R).Etale) {t : R →ₐ[k] k} (ht : ∀ a, t (κ (S.restrict a)) = V.centre (ψ a))
    {ι : Fin V.nodes ↪ Fin S.chart.nodes} (hι : ∀ e, V.centre (ψ (S.chart.parameter e)) = 0 → ∃ e', ι e' = e)
    {r : Fin (3 * g - 3) → ℕ} (hr₀ : ∀ i, r i ≠ 0) (hr₁ : ∀ i, (¬∃ e, S.node (ι e) = i) → r i = 1)
    (hr : ∀ e, ψ (S.chart.parameter (ι e)) = V.parameter e ^ r (S.node (ι e))) {y : S.chart.Index → V.A}
    (hy : IsCoordinates k y) (hy₀ : ∀ e, y (.inr (.inr (ι e))) = V.parameter e)
    (hy₁ : ∀ l, (¬∃ e, .inr (.inr (ι e)) = l) → y l = ψ (S.chart.coordinate l)) :
    ∃ (T : V.Transversal) (φ : R →ₐ[k] T.A), T.centre.comp φ = t ∧ (φ.comp κ).comp S.restrict = T.restrict.comp ψ ∧
      (∀ e, T.node e = S.node (ι e)) ∧ ∀ i, φ (κ (S.coordinate i)) = T.coordinate i ^ r i := by
  let b (i) := if ∃ e, S.node (ι e) = i then 1 else S.logFactor i
  have h₀ (e) : t (κ (S.coordinate (S.node (ι e)))) = 0 := by simp [S.coordinate_node, ht, hr, V.centre_parameter, hr₀]
  have inj : Injective fun e => (.inr (.inr (ι e)) : S.chart.Index) := fun _ _ h => by simpa using h
  obtain ⟨A, _, _, _, u, x, φ, ρ, hx, hφ, hρ, hb, hφx, hρx, e⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A)
      (_ : Algebra k A) (u : A →ₐ[k] k) (x : Fin (3 * g - 3) → A) (φ : R →ₐ[k] A) (ρ : V.A →ₐ[k] A), IsCoordinates k x ∧
      u.comp φ = t ∧ u.comp ρ = V.centre ∧ IsUnit (φ (∏ i, κ (b i))) ∧ (∀ i, φ (κ (S.coordinate i)) = x i ^ r i) ∧
      (∀ e, x (S.node (ι e)) = ρ (V.parameter e)) ∧ (φ.comp κ).comp S.restrict = ρ.comp ψ := by
    obtain ⟨N, φ, -, hb, hφ, hφx⟩ := (S.isCoordinates_coordinate.comp hκ).exists_isDomain (isCoordinates_X k (Fin (3 * g - 3))) t
      (MvPolynomial.aeval fun i => t (κ (S.coordinate i))) (z := fun i => .X i ^ r i) (a := ∏ i, κ (b i)) (fun i => by
        obtain ⟨e, rfl⟩ | hi := em (∃ e, S.node (ι e) = i)
        · simp [h₀, hr₀]
        · simp [hr₁ i hi]) (by
        refine map_prod t _ _ ▸ Finset.prod_ne_zero_iff.2 fun i _ => ?_
        simp only [b, logFactor]
        split_ifs with h₁ h₂ <;> try simp
        obtain ⟨e, rfl⟩ := h₂
        rw [S.coordinate_node, ht]
        exact fun h => h₁ (by simpa using hι e h))
    replace hφ (a) : N.point (φ a) = t a := congr($hφ a)
    have hx := (isCoordinates_X k _).comp N.etale
    obtain ⟨N', ρ, _, -, hρ, hρy⟩ := hy.exists_isDomain hx V.centre N.point (a := 1)
      (z := extend (fun e => .inr (.inr (ι e))) (fun e => N.hom (.X (S.node (ι e)))) fun l => φ (κ (S.restrict (S.chart.coordinate l))))
      (fun l => by
        obtain ⟨e, rfl⟩ | hl := em (∃ e, .inr (.inr (ι e)) = l)
        · simp [inj.extend_apply, h₀, hy₀, V.centre_parameter]
        · rw [extend_apply' _ _ _ hl, hφ, ht, hy₁ l hl]) (by simp)
    have hρx (e) : N'.hom (N.hom (.X (S.node (ι e)))) = ρ (V.parameter e) := by rw [← hy₀, hρy, inj.extend_apply]
    refine ⟨N'.B, inferInstance, ‹_›, inferInstance, N'.point, _, N'.hom.comp φ, ρ, hx.comp N'.etale, by ext; simp [hφ], hρ,
      hb.map N'.hom, by simp [hφx], hρx, S.chart.isCoordinates_coordinate.hom_ext (fun l => ?_) N'.point ?_⟩
    · obtain ⟨e, rfl⟩ | hl := em (∃ e, .inr (.inr (ι e)) = l)
      · simp [Chart.coordinate, ← S.coordinate_node, hφx, hr, hρx]
      · simp only [AlgHom.comp_apply, ← hy₁ l hl, hρy, extend_apply' _ _ _ hl]
    · ext; simp [hφ, ht, ← hρ]
  have hQ : (S.fibre (φ.comp κ)).IsQuotient π (V.fibre ρ) := by
    let := ratAlgebra k V.A
    rw [fibre_eq_chart_fibre, e, Chart.fibre, AlgHom.comp_toRingHom, ← Cover.map_map]
    exact h.map _
  rw [map_prod, IsUnit.prod_univ_iff] at hb
  have (i : Fin (3 * g - 3)) : ∃ c : Aˣ, c * φ (κ (b i)) = r i := ⟨(isUnit_natCast k (hr₀ i)).unit * (hb i).unit⁻¹, by simp [mul_assoc]⟩
  choose c hc using this
  refine ⟨⟨A, u, ρ, hρ, x, hx, ι.trans S.node, hρx, fun j => (↑(c j)⁻¹ : A) • _,
    fun j => Submodule.smul_mem _ _ (comap_mem_quadratic hQ (S.map_frame_mem_quadratic _ j)), fun i => ?_⟩, φ, hφ, e,
    fun _ => rfl, hφx⟩
  obtain ⟨δ, hδ⟩ := hx.exists_derivation fun j => if i = j then if ∃ e, S.node (ι e) = i then x i else 1 else 0
  obtain ⟨p, hp, hf⟩ := S.exists_isFlow_of_isQuotient hQ (fun i => (hφx i).trans_ne (pow_ne_zero _ (hx.algebraicIndependent.ne_zero i)))
    (δ := δ) (fun e => by
      rw [← hρx, hδ]
      by_cases hi : i = S.node (ι e) <;> simp [hi]) (fun j => if i = j then c j else 0) fun j => by
      obtain rfl | hj := eq_or_ne i j
      swap
      · simp [hφx, hδ, hj]
      have := hc i
      obtain ⟨e, rfl⟩ | hi := em (∃ e, S.node (ι e) = i)
      · simp [b] at this
        simp [hφx, hδ, logFactor, this, pow_sub_one_mul (hr₀ _)]
      · simp only [b, hi, ↓reduceIte] at this
        simp [hφx, hδ, this, hr₁ i hi, hi]
  refine ⟨δ, p, hp, fun j => ⟨hδ j, ?_⟩⟩
  rw [map_smul, hf]
  simp [mul_comm (Fintype.card G' : A)]

variable [IsAlgClosed k]

theorem exists_refinement {κ : S.A →ₐ[k] R} (hκ : (κ : S.A →+* R).Etale) (t : R →ₐ[k] k) :
    ∃ (V : Chart k g G S.n) (T : V.Transversal) (φ : R →ₐ[k] T.A), (φ : R →+* T.A).Etale ∧ T.centre.comp φ = t ∧
      T.slice.cover = S.fibre (φ.comp κ) ∧ ∀ i, φ (κ (S.coordinate i)) = T.coordinate i := by
  obtain ⟨V, ψ, hψ, ht, hV⟩ := S.chart.exists_refinement (.id k _) (.of_bijective bijective_id) ((t.comp κ).comp S.restrict)
  have h : (S.chart.fibre ψ).IsQuotient (.id G) V.cover := ⟨surjective_id, hV ▸ rfl⟩
  have hy := S.chart.isCoordinates_coordinate.comp hψ
  obtain ⟨ι, r, ζ, hζ, hι, -, -, hr⟩ := Chart.exists_embedding_nodes h
  have h₁ (e) : r e = 1 := by
    obtain ⟨D, hD⟩ := hy.exists_derivation 1
    have := congrArg V.centre (hD (.inr (.inr (ι e))))
    rw [show ψ (S.chart.coordinate (.inr (.inr (ι e)))) = _ from hr e] at this
    generalize r e = m at this
    obtain _ | _ | m := m <;> simp [V.centre_parameter] at this ⊢
  simp only [h₁, pow_one] at hr
  obtain ⟨T, φ, hφ, e, -, hx⟩ := S.exists_transversal (V.rescale hζ) (ψ := ψ) h hκ (t := t) (fun a => congr($ht a).symm) hι
    (r := fun _ => 1) (by simp) (by simp) (by simpa using hr) hy hr fun _ _ => rfl
  simp only [pow_one] at hx
  refine ⟨_, T, φ, (S.isCoordinates_coordinate.comp hκ).etale (by simpa only [hx] using T.etale), hφ, ?_, hx⟩
  rw [fibre_eq_chart_fibre, e]
  exact congr(Cover.map $hV (T.restrict : V.A →+* T.A)).trans (Cover.map_map ..)

theorem exists_kummer (O : Trait k) {η : S.A →ₐ[k] O.O} (hη : O.special.comp η = S.centre) {W : Cover G' S.n O.O} {Δ : O.O[X]}
    (hW : W.IsStable g Δ) (hΔ : (Δ.map (algebraMap O.O O.K)).Separable) (h : (S.fibre η).IsQuotient π W) :
    ∃ (V : Chart k g G' S.n) (T : V.Transversal) (φ : S.A →ₐ[k] T.A) (θ : T.A →ₐ[k] O.O) (ε : Fin S.chart.nodes ≃ Fin V.nodes)
      (r : Fin (3 * g - 3) → ℕ), O.special.comp θ = T.centre ∧ θ.comp φ = η ∧ T.slice.fibre θ = W ∧
      (S.fibre φ).IsQuotient π T.slice.cover ∧ (∀ i, φ (S.coordinate i) = T.coordinate i ^ r i) ∧
      (∀ i ∉ Set.range S.node, r i = 1) ∧ ∀ l, T.node (ε l) = S.node l ∧ V.index (ε l) = S.chart.index l * r (S.node l) := by
  have unique {B : Type} [CommRing B] {W₁ W₂ : Cover G S.n B} {W} (h₁ : W₁.IsQuotient π W) (h₂ : W₂.IsQuotient π W) : W₁ = W₂ :=
    Cover.ext (h₁.2.trans h₂.2.symm)
  have map {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {f : S.chart.A →ₐ[k] A} {W}
      (h : (S.chart.fibre f).IsQuotient π W) (φ : A →ₐ[k] B) : (S.chart.fibre (φ.comp f)).IsQuotient π (W.map (φ : A →+* B)) := by
    let := ratAlgebra k A
    have := h.map (φ : A →+* B)
    rwa [Cover.map_map] at this
  rw [fibre_eq_chart_fibre] at h
  have hc : O.special.comp (η.comp S.restrict) = S.chart.centre := by rw [← S.centre_restrict, ← hη]; rfl
  obtain ⟨V, ψ, hψ, hQ, hV⟩ : ∃ (V : Chart k g G' S.n) (ψ : S.chart.A →ₐ[k] V.A), V.centre.comp ψ = S.chart.centre ∧
      (S.chart.fibre ψ).IsQuotient π V.cover ∧ V.fibre V.centre = W.map (O.special : O.O →+* k) := by
    obtain ⟨U, hU⟩ := exists_chart _ (IsFractionRing.injective O.O O.K) hW hΔ O.special
    let := ratAlgebra k U.A
    obtain ⟨W₀, h₀⟩ := U.cover.exists_isQuotient h.1
    obtain ⟨B, _, _, φ, ψ, s, hφ, hs, hψ, e⟩ := S.chart.exists_etale_lift W₀ U.centre S.chart.centre
      (unique (hc ▸ map h O.special) (hU ▸ h₀.map _))
    obtain ⟨V, χ, -, rfl, hV⟩ := U.exists_refinement φ hφ s
    refine ⟨V, χ.comp ψ, hψ, ?_, by rw [← hU, ← hs, Chart.fibre, hV, Cover.map_map]; rfl⟩
    have := map (e ▸ h₀.map (φ : U.A →+* B)) χ
    rw [Cover.map_map] at this
    rwa [hV]
  obtain ⟨χ, hχ, rfl⟩ := V.exists_trait_lift O W V.centre hV
  have hχψ : χ.comp ψ = η.comp S.restrict :=
    eq_of_map_eq S.chart.isUniversal (unique (map hQ χ) h) O.special (by rw [hc, ← hψ, ← hχ]; rfl)
  have hψ' (a) : V.centre (ψ a) = S.chart.centre a := congr($hψ a)
  obtain ⟨σ, hσ⟩ := Chart.exists_equiv_simple hQ hψ
  obtain ⟨ι, m, ζ, hζ, hι, ha, hm, hs⟩ := Chart.exists_embedding_nodes hQ
  obtain ⟨ε, rfl⟩ : ∃ ε : _ ≃ _, ε.symm.toEmbedding = ι :=
    ⟨(ι.equivOfSurjective fun e => hι e ((hψ' _).trans (S.chart.centre_parameter e))).symm, rfl⟩
  rw [ε.surjective.forall] at ha hm hs
  simp only [Equiv.coe_toEmbedding, ε.symm_apply_apply] at ha hm hs
  obtain ⟨r, hr, hr₁⟩ : ∃ r : _ → ℕ, (∀ e, r (S.node e) = m (ε e)) ∧ ∀ i, (¬∃ e, S.node e = i) → r i = 1 :=
    ⟨extend S.node _ 1, S.node.injective.extend_apply _ _, extend_apply' _ _⟩
  have hr₀ (i) : r i ≠ 0 := by
    obtain ⟨e, rfl⟩ | hi := em (∃ e, S.node e = i)
    · exact hr e ▸ right_ne_zero_of_mul (hm e ▸ (V.index_pos _).ne')
    · simp [hr₁ i hi]
  have hy := (V.rescale hζ).isCoordinates_coordinate.of_equiv (σ.sumCongr (ε.sumCongr ε))
    (y := Sum.elim (fun j => ψ (S.chart.branchPoint j)) (Sum.elim (fun e => ψ (S.chart.nodePoint e)) fun e => ζ (ε e) • V.parameter (ε e)))
    fun l => ⟨1, one_ne_zero, by obtain _ | _ | _ := l <;> simp [Chart.coordinate, hσ, ha]⟩
  obtain ⟨T, φ, hφ, e, hn, hx⟩ := S.exists_transversal (V.rescale hζ) (ψ := ψ) hQ (κ := .id k _) (.of_bijective bijective_id)
    (t := S.centre) (fun a => (hψ' a).symm ▸ congr($S.centre_restrict a)) hι hr₀
    (fun i hi => hr₁ i (mt ε.symm.surjective.exists.1 hi)) (by simp [hs, hr]) hy (by simp) (by
      rintro (_ | _ | e) h
      exacts [rfl, rfl, (h ⟨ε e, by simp⟩).elim])
  replace hn (l) : T.node (ε l) = S.node l := by simpa using hn (ε l)
  simp only [AlgHom.comp_id, AlgHom.id_apply] at e hx
  have hT (l) : T.coordinate (S.node l) = T.restrict (ζ (ε l) • V.parameter (ε l)) := hn l ▸ T.coordinate_node _
  obtain ⟨θ, hθ, hθx⟩ := T.etale.exists_trait_lift O T.centre
    (z := extend S.node (fun l => χ (ζ (ε l) • V.parameter (ε l))) fun i => η (S.coordinate i)) fun i => by
      obtain ⟨l, rfl⟩ | hi := em (∃ e, S.node e = i)
      · rw [S.node.injective.extend_apply, hT]
        exact congr($(hχ.trans T.centre_restrict.symm) _)
      · rw [extend_apply' _ _ _ hi]
        simpa [hx, hr₁ i hi] using congr($(hη.trans hφ.symm) (S.coordinate i))
  have hθφ : θ.comp φ = η := S.isCoordinates_coordinate.hom_ext (fun i => by
    rw [AlgHom.comp_apply, hx, map_pow, hθx]
    obtain ⟨l, rfl⟩ | hi := em (∃ e, S.node e = i)
    · rw [S.node.injective.extend_apply, hr, ← map_pow, ← hs, S.coordinate_node]
      exact congr($hχψ _)
    · rw [extend_apply' _ _ _ hi, hr₁ i hi, pow_one]) O.special (by rw [hη, ← hφ, ← hθ]; rfl)
  have hθχ : θ.comp T.restrict = χ := hy.hom_ext (by
    have : (θ.comp T.restrict).comp ψ = χ.comp ψ := by rw [AlgHom.comp_assoc, ← e, hχψ, ← hθφ]; rfl
    rintro (_ | _ | l)
    iterate 2 exact congr($this _)
    exact (congrArg θ (hT l).symm).trans ((hθx _).trans (S.node.injective.extend_apply ..))) O.special
    (by rw [← AlgHom.comp_assoc, hθ, hχ]; exact T.centre_restrict)
  refine ⟨_, T, φ, θ, ε, r, hθ, hθφ, hθχ ▸ Cover.map_map .., ?_, hx, hr₁, fun l => ⟨hn l, hr l ▸ hm l⟩⟩
  rw [fibre_eq_chart_fibre, e]
  exact map hQ T.restrict

end Slice
end MainClauses.AnabelianReciprocity.Forms.Moduli
