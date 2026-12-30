import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Comultiplication
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Line
open Filter IsLocalRing Function
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {G H Λ R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]
  [IsFiniteZpModule p H] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H}
  [IsAdicComplete (maximalIdeal Λ) Λ]

theorem exists_const (hD : E.D = ⊤) (hi : Injective E.ℓ) {u v : E.𝔸 Λ} (v0 : v ≠ 0)
    (h : algebraMap _ _ v * E.comul Λ u = algebraMap _ _ u * E.comul Λ v) :
    ∃ a b : Λ, b ≠ 0 ∧ u * algebraMap Λ _ b = v * algebraMap Λ _ a := by
  obtain ⟨j, K, hj⟩ : ∃ (j : Iwasawa Λ E.D₀ →+* Iwasawa Λ G) (_ : Bdry.Coord (E.I Λ) (E.T Λ) j), ∀ s, j s = algebraMap Λ _ (aug Λ _ s) :=
    ⟨_, E.coord Λ hD, iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p Λ) (F' := (algebraMap Λ _).comp (aug Λ _).toRingHom) (by simp) (by simp)
      fun d => by simp [(map_eq_one_iff _ hi).1 d.2.2]⟩
  obtain ⟨w, wA, wl, wc⟩ : ∃ w : Iwasawa Λ G →+* PowerSeries (Iwasawa Λ G), (∀ a, w (algebraMap Λ _ a) = .C (algebraMap Λ _ a)) ∧ IsLocalHom w ∧
      ∀ n a, PowerSeries.coeff n (w a) = j (K.co n a) := by
    have : IsLocalHom j := ⟨fun s => by rw [hj, Iwasawa.isUnit_iff, Iwasawa.isUnit_iff s, AlgHom.commutes]; exact id⟩
    refine ⟨(PowerSeries.map j).comp K.Φ, fun a => ?_, inferInstance, by simp [K.co_nat]⟩
    rw [show algebraMap Λ _ a = j (algebraMap Λ _ a) by simp [hj]]; simp [K.Φ_j]
  have pm : (p : PowerSeries (Iwasawa Λ G)) ∈ maximalIdeal _ := map_natCast w p ▸ map_nonunit w _ (PComplete.mem_maximalIdeal p _)
  have gm (g : G) : Iwasawa.of Λ g - 1 ∈ maximalIdeal _ := (maximalIdeal_eq (p := p)).ge (of_sub_one_mem_adicIdeal _ g)
  have wm g : w (Iwasawa.of Λ g) - 1 ∈ maximalIdeal _ := by simpa only [map_sub, map_one] using map_nonunit w _ (gm g)
  obtain ⟨W, WA, WG⟩ := exists_ringHom (G := G) PowerSeries.C _ pm
    (PowerSeries.C.toMonoidHom.comp ((Iwasawa.of Λ).comp invMonoidHom) * w.toMonoidHom.comp (Iwasawa.of Λ)) fun g => by
      have : PowerSeries.C (Iwasawa.of Λ g⁻¹) - 1 ∈ maximalIdeal _ := fun h => gm g⁻¹ (by simpa using h.map PowerSeries.constantCoeff)
      simpa only [one_mul] using! Ideal.mul_sub_mul_mem _ this (wm g)
  have hW := ringHom_ext' (p := p) _ (F := w) (F' := W.comp (comul₀ G Λ)) pm wm (by simp [wA, WA]) fun g => by
    simp [WA, WG, ← mul_assoc, ← PowerSeries.C.map_mul, ← (Iwasawa.of Λ).map_mul, -map_mul, W.map_mul]
  obtain ⟨n, hn⟩ := not_forall.1 (mt K.eq_zero v0)
  refine ⟨aug Λ _ (K.coeff n u), aug Λ _ (K.coeff n v), fun e => hn (PowerSeries.C_injective (by rw [← K.Φ_j, hj, e]; simp)), ?_⟩
  simp only [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), ← hj]
  refine sub_eq_zero.1 (Adic.eq_zero (E.𝕀 Λ) fun k => ?_)
  obtain ⟨B, _, q, hq⟩ : ∃ (B : Type) (_ : CommRing B) (q : E.𝔸 Λ →+* B), RingHom.ker q = E.𝕀 Λ ^ k := ⟨_, inferInstance, _, Ideal.mk_ker⟩
  have eI : E.𝕀 Λ = (maximalIdeal Λ).map (algebraMap Λ _) := by
    rw [IsScalarTower.algebraMap_eq Λ (Iwasawa Λ G), ← Ideal.map_map]
    exact congrArg (Ideal.map _) (sup_eq_left.2 (augIdeal_le.2 fun d h => by simp [(map_eq_one_iff _ hi).1 h.2]))
  have le : E.𝕀 Λ ^ k ≤ RingHom.ker ((mapCoeff G q).comp (E.comul Λ)) := by
    rw [eI, ← Ideal.map_pow] at hq ⊢
    refine Ideal.map_le_iff_le_comap.2 fun a h => ?_
    have := hq.ge (Ideal.mem_map_of_mem _ h)
    simp only [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ)] at this ⊢
    simp [comul_algebraMap, this]
  have ap (x : E.𝔸 Λ) : ∀ᶠ i : ℕ in atTop, ∃ a : Iwasawa Λ G, q x = q (algebraMap _ _ a) * q (Bdry.inv _ _ ^ i) ∧
      mapCoeff G q (E.comul Λ x) = mapCoeff G (q.comp (algebraMap _ _)) (comul₀ G Λ a) * mapCoeff G q (E.comul Λ (Bdry.inv _ _ ^ i)) ∧
      q (algebraMap _ _ (j (K.coeff n x))) = q (algebraMap _ _ (j (K.co (n + i) a))) := by
    obtain ⟨a, i, h⟩ := Bdry.approx x k
    filter_upwards [eventually_ge_atTop i] with l e
    rw [← Bdry.term_eq a e] at h
    generalize E.T Λ ^ (l - i) * a = a at h
    refine ⟨a, ((RingHom.sub_mem_ker_iff _).1 (hq.ge h)).trans (map_mul ..), ?_, ?_⟩
    · simpa only [RingHom.comp_apply, map_mul, comul_algebraMap, mapCoeff_mapCoeff] using (RingHom.sub_mem_ker_iff _).1 (le h)
    have := Ideal.mem_map_of_mem j (K.coeff_mem h n)
    rw [Ideal.map_pow, ← K.I_eq, map_sub, K.coeff_term, map_sub] at this
    rw [← RingHom.sub_mem_ker_iff, hq, ← map_sub]; exact Bdry.algebraMap_mem_iff.2 this
  obtain ⟨i, ⟨a, a1, a2, a3⟩, b, b1, b2, b3⟩ := ((ap u).and (ap v)).exists
  rw [← hq, RingHom.sub_mem_ker_iff, map_mul, map_mul, a1, b1, a3, b3]
  rcases lt_or_ge (n + i) 0 with e | e
  · simp only [K.co_neg e, map_zero, mul_zero]
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le e
  have un := (Bdry.isUnit_inv (I := E.I Λ) (T := E.T Λ)).pow i
  have h := congrArg (mapCoeff G q) h
  simp only [map_mul, mapCoeff_algebraMap, a1, b1, a2, b2] at h
  have h1 : algebraMap _ _ b * comul₀ G Λ a - algebraMap _ _ a * comul₀ G Λ b ∈ RingHom.ker (mapCoeff G (q.comp (algebraMap (Iwasawa Λ G) _))) := by
    simp only [RingHom.sub_mem_ker_iff, map_mul, mapCoeff_algebraMap, RingHom.comp_apply]
    exact (((un.map q).map (algebraMap B (Iwasawa B G))).mul ((un.map (E.comul Λ)).map (mapCoeff G q))).mul_left_cancel (by linear_combination h)
  rw [ker_mapCoeff _ (Ideal.fg_of_isNoetherianRing _)] at h1
  have := congrArg (PowerSeries.coeff m) ((RingHom.sub_mem_ker_iff ((PowerSeries.map (q.comp (algebraMap _ _))).comp W)).1
    (Ideal.map_le_iff_le_comap.2 (fun c (h : q (algebraMap _ _ c) = 0) => by simp [WA, h]) h1))
  simp only [hW, RingHom.comp_apply] at wc
  simp only [RingHom.comp_apply, W.map_mul, PowerSeries.coeff_map, WA, PowerSeries.coeff_C_mul, wc] at this
  simp only [map_mul] at this
  rw [e]; linear_combination -q (Bdry.inv _ _ ^ i) * this

variable {P Γ : Type} [Group P] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {EΓ : Edge p Γ}

variable (Λ) in
theorem exists_embed_line (hD : ∀ g, ∃ n : ℕ, g ^ p ^ n ∈ EΓ.D) (top : E.D = ⊤) (a : P →* G) (b : P →* Γ) (sa : Surjective a) (sb : Surjective b)
    (e : ∀ g, E.ℓ (a g) = EΓ.ℓ (b g)) : ∃ (φ : Γ →ₜ* G) (h : EΓ.IsHom E φ), (∀ g, E.ℓ (φ g) = EΓ.ℓ g) ∧ (∀ g, a g = 1 → φ (b g) = 1) ∧
      RingHom.ker (map h (.id Λ)) = (augIdeal Λ {g | EΓ.ℓ g = 1}).map (algebraMap (Iwasawa Λ Γ) _) ∧
      ∀ u ∈ Set.range (map h (.id Λ)), ∀ v ∈ Set.range (map h (.id Λ)), v ≠ 0 → algebraMap _ _ v * E.comul Λ u = algebraMap _ _ u * E.comul Λ v →
        ∃ a b : Λ, b ≠ 0 ∧ u * algebraMap Λ _ b = v * algebraMap Λ _ a := by
  obtain ⟨Z, _, _, _, EZ, r, hr, sr, tZ, iZ, eZ, ker⟩ := EΓ.exists_line Λ hD
  have one g (h : a g = 1) : r (b g) = 1 := iZ (by rw [eZ, ← e, h, map_one, map_one])
  obtain ⟨s, hs⟩ : ∃ s : G →ₜ* Z, ∀ g, EZ.ℓ (s g) = E.ℓ g := by
    obtain ⟨s, hs⟩ := exists_descend a sa (r.toMonoidHom.comp b) one
    exact ⟨⟨s, IsFiniteZpModule.continuous (p := p) s⟩, sa.forall.2 fun g => (congrArg EZ.ℓ (hs g)).trans ((eZ _).trans (e g).symm)⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Z →ₜ* G, ∀ z, E.ℓ (σ z) = EZ.ℓ z := by
    obtain ⟨g, hg⟩ := sr.comp sb EZ.γ
    have k : E.ℓ (a g) = EZ.ℓ EZ.γ := by rw [e, ← eZ, ← hg]; rfl
    obtain ⟨σ, -, h⟩ := exists_γ_pow ⟨E.ℓ, E.D, E.zpFinite, a g, top ▸ trivial, k ▸ EZ.ℓ_γ, fun d _ => by rw [k, ← hs]; exact EZ.norm_le _ (tZ ▸ trivial)⟩
    refine ⟨σ.comp (EZ.ℓ₁ tZ), fun z => Multiplicative.toAdd.injective ((h (EZ.ℓ₁ tZ z).toAdd).trans ?_)⟩
    rw [coe_ℓ₁, k]; exact div_mul_cancel₀ _ EZ.ℓ_γ
  have h1 : E.IsHom EZ s := ⟨fun _ _ => tZ ▸ trivial, by simp [hs]⟩
  have h2 : EZ.IsHom E σ := ⟨fun _ _ => top ▸ trivial, by simp [hσ]⟩
  have h3 : EΓ.IsHom E (σ.comp r) := ⟨fun _ _ => top ▸ trivial, by simp [hσ, eZ]⟩
  have inv : LeftInverse (map h1 (.id Λ)) (map h2 (.id Λ)) := fun x => by
    have := map_map (.id Λ) h2 h1 (.id Λ)
    rw [show s.comp σ = .id Z from DFunLike.ext _ _ fun z => iZ ((hs _).trans (hσ z))] at this
    exact (this EZ.isHom_id x).trans (EZ.spec_id x)
  refine ⟨_, h3, by simp [hσ, eZ], fun g h => by simp [one g h], ?_⟩
  rw [show map h3 (.id Λ) = (map h2 (.id Λ)).comp (map hr (.id Λ)) from RingHom.ext fun x => (map_map (.id Λ) hr h2 (.id Λ) h3 x).symm]
  refine ⟨(RingHom.ker_comp_of_injective _ inv.injective).trans ker, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ v0 h
  have h := congrArg (fun x => mapCoeff Z (map h1 (.id Λ)) (push _ s x)) h
  simp only [map_mul, ← comul_map, AlgHom.commutes, mapCoeff_algebraMap, RingHom.comp_apply, inv _] at h
  obtain ⟨x, y, y0, h⟩ := EZ.exists_const tZ iZ (fun e => v0 (by rw [RingHom.comp_apply, e, map_zero])) h
  exact ⟨x, y, y0, by simpa only [map_mul, h2.map_coeff, RingHom.comp_apply] using congrArg (map h2 (.id Λ)) h⟩

theorem exists_torus [IsDomain R] [CharZero Λ] (x : E.𝔸 Λ →+* R) (hl : ∀ g, x (E.univ Λ g) = 1 → E.ℓ g = 1)
    (hk : RingHom.ker x = (augIdeal Λ {g | x (E.univ Λ g) = 1}).map (algebraMap (Iwasawa Λ G) _)) :
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (_ : IsMulTorsionFree H) (E' : Edge p H) (φ : G →ₜ* H)
      (h : E.IsHom E' φ), Surjective φ ∧ E'.D = ⊤ ∧ (∀ g, E'.ℓ (φ g) = E.ℓ g) ∧ (∀ g, φ g = 1 ↔ x (E.univ Λ g) = 1) ∧
      ∀ f, map h (.id Λ) f = 0 ↔ x f = 0 := by
  obtain ⟨H, _, _, _, φ, s, k⟩ : ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (φ : G →ₜ* H), Surjective φ ∧
      ∀ g, φ g = 1 ↔ x (E.univ Λ g) = 1 := by
    have := (Subgroup.closure {g | x (E.univ Λ g) = 1}).isClosed_topologicalClosure
    refine ⟨G ⧸ (Subgroup.closure {g | x (E.univ Λ g) = 1}).topologicalClosure, inferInstance, inferInstance, inferInstance,
      ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩, QuotientGroup.mk_surjective,
      fun g => (QuotientGroup.eq_one_iff g).trans ⟨fun h => ?_, fun h => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)⟩⟩
    rw [← augIdeal_topologicalClosure (p := p)] at hk
    simpa [sub_eq_zero, coe_univ] using hk.ge (Ideal.mem_map_of_mem _ (of_sub_one_mem_augIdeal h))
  obtain ⟨E', e, m⟩ := E.exists_quot s fun g h => hl g ((k g).1 h)
  have h : E.IsHom E' φ := ⟨fun d h => (m _).2 ⟨d, h, rfl⟩, by simp [e]⟩
  have h' : E.IsHom E'.top φ := ⟨fun _ _ => trivial, h.ker⟩
  have z := (h.surjective_ker Λ s fun x h => ⟨0, by simpa using (m x).1 h⟩).2
  simp only [k, ← hk, SetLike.ext_iff, RingHom.mem_ker] at z
  refine ⟨H, _, _, ‹_›, .of_not_isOfFinOrder (s.forall.2 fun g g1 o => ?_), E'.top, φ, h', s, rfl, e, k, fun f => ?_⟩
  · obtain ⟨n, n0, o⟩ := o.exists_pow_eq_one
    have z a : push Λ φ a = 0 ↔ x (algebraMap _ _ a) = 0 := by
      rw [← z, map_algebraMap, map_eq_zero_iff _ E'.algebraMap_injective, mapCoeff_id]
    have := (z (Iwasawa.of Λ g ^ n - 1)).1 (by rw [← map_pow, map_sub, push_of, map_pow, o]; simp)
    rw [← mul_geom_sum, map_mul, map_mul] at this
    have := (z _).2 ((mul_eq_zero.1 this).resolve_left (by simpa [sub_eq_zero, k, coe_univ] using g1))
    simpa [n0.ne'] using congrArg (aug Λ H) this
  · rw [show map h' (.id Λ) f = _ from (map_map (.id Λ) h E'.isHom_top (.id Λ) h' f).symm, map_eq_zero_iff _ (map_id_injective Λ _), z]

theorem exists_untwist (χ : G →* Iwasawa Λ G) (h : ∀ g, χ g - 1 ∈ E.I Λ) : ∃ (W : Iwasawa (E.𝔸 Λ) G →+* Iwasawa (E.𝔸 Λ) G)
    (W₀ : Iwasawa (Iwasawa Λ G) G →+* Iwasawa (Iwasawa Λ G) G), (∀ a : E.𝔸 Λ, W (algebraMap _ _ a) = algebraMap _ _ a) ∧
    (∀ a : Iwasawa Λ G, W₀ (algebraMap _ _ a) = algebraMap _ _ a) ∧ (∀ g, W₀ (Iwasawa.of _ g) = algebraMap _ _ (χ g) * Iwasawa.of _ g) ∧
    ∀ y, W (mapCoeff G (algebraMap _ _) y) = mapCoeff G (algebraMap _ _) (W₀ y) := by
  have ex {A : Type} [CommRing A] [PComplete p A] (J : Ideal A) [IsAdicComplete J A] (hJ : (p : A) ∈ J) (χ : G →* A) (h : ∀ g, χ g - 1 ∈ J) :
      ∃ W : Iwasawa A G →+* Iwasawa A G, (∀ a : A, W (algebraMap _ _ a) = algebraMap _ _ a) ∧ ∀ g, W (Iwasawa.of _ g) = algebraMap _ _ (χ g) * Iwasawa.of _ g :=
    have := Iwasawa.isAdicComplete (G := G) J hJ
    exists_ringHom (algebraMap A _) (adicIdeal G J) ((mem_adicIdeal J _).2 (by simpa)) ((algebraMap A _).toMonoidHom.comp χ * Iwasawa.of A)
      fun g => (mem_adicIdeal J _).2 (by simpa using h g)
  have pI : (p : E.𝔸 Λ) ∈ E.𝕀 Λ := map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (E.natCast_mem_I (Λ := Λ))
  obtain ⟨W₀, a, b⟩ := ex _ (PComplete.mem_maximalIdeal p _) χ fun g => le_maximalIdeal (E.isPrimary_I Λ).ne_top (h g)
  obtain ⟨W, c, d⟩ := ex _ pI ((algebraMap _ _).toMonoidHom.comp χ) fun g => by simpa using (Bdry.algebraMap_mem_ideal (T := E.T Λ)).2 (h g)
  exact ⟨W, W₀, c, a, b, iwasawa_hom_ext _ pI (F := W.comp (mapCoeff G (algebraMap _ _))) (F' := (mapCoeff G (algebraMap _ _)).comp W₀)
    (fun g => by simpa [b] using (Bdry.algebraMap_mem_ideal (T := E.T Λ)).2 (h g)) (by simp [a, c]) (by simp [b, d])⟩

variable {E} (a : P →* G) (b : P →* Γ) (sa : Surjective a) (κ : P → Λ) (F : E.𝔸 Λ →+* Iwasawa (EΓ.𝔸 Λ) G)
  (h0 : ∃ F₀ : Iwasawa Λ G →+* Iwasawa (Iwasawa Λ Γ) G, ∀ a, F (algebraMap _ _ a) = mapCoeff G (algebraMap _ _) (F₀ a))
  (h1 : ∀ a, F (algebraMap Λ _ a) = algebraMap _ _ (algebraMap Λ (EΓ.𝔸 Λ) a))
  (h2 : ∀ g, F (E.univ Λ (a g)) = algebraMap (EΓ.𝔸 Λ) _ (algebraMap Λ _ (κ g) * (EΓ.univ Λ (b g)).1) * Iwasawa.of _ (a g))
include sa h0 h1 h2

theorem exists_to_comul (h : E.IsHom E' φ) {ψ : Γ →ₜ* H} (j : EΓ.IsHom E' ψ) (s : Surjective φ) (top : E'.D = ⊤)
    (hl : ∀ g, E'.ℓ (ψ (b g)) = E'.ℓ (φ (a g))) (one : ∀ g, φ (a g) = 1 → κ g = 1 ∧ ψ (b g) = 1) :
    ∃ W : Iwasawa (E'.𝔸 Λ) H →+* Iwasawa (E'.𝔸 Λ) H, (∀ a : E'.𝔸 Λ, W (algebraMap _ _ a) = algebraMap _ _ a) ∧
      ∀ f, E'.comul Λ (map h (.id Λ) f) = W (mapCoeff H (map j (.id Λ)) (push _ φ (F f))) := by
  obtain ⟨F₀, e⟩ := h0
  have inj := mapCoeff_injective (G := G) (EΓ.algebraMap_injective (Λ := Λ))
  have k1 c : F₀ (algebraMap Λ _ c) = algebraMap _ _ (algebraMap Λ (Iwasawa Λ Γ) c) := inj <| by
    rw [← e, mapCoeff_algebraMap, ← IsScalarTower.algebraMap_apply, h1, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ Γ)]
  have k2 g : F₀ (Iwasawa.of Λ (a g)) = algebraMap _ _ (algebraMap Λ _ (κ g) * Iwasawa.of Λ (b g)) * Iwasawa.of _ (a g) := inj <| by
    rw [← e, ← coe_univ, h2, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ Γ)]; simp [coe_univ]
  have km g : κ g - 1 ∈ maximalIdeal Λ := by
    let f := (aug Λ Γ).toRingHom.comp ((aug _ G).toRingHom.comp F₀)
    have : IsLocalHom f := .of_surjective f fun c => ⟨algebraMap Λ _ c, by simp [f, k1]⟩
    simpa [f, k2] using map_nonunit f _ ((maximalIdeal_eq (p := p)).ge (of_sub_one_mem_adicIdeal _ (a g)))
  obtain ⟨c, hc⟩ := exists_descend (φ.toMonoidHom.comp a) (s.comp sa)
    (((push Λ ψ).toRingHom.comp ((aug _ G).toRingHom.comp F₀)).toMonoidHom.comp ((Iwasawa.of Λ).comp a)).toHomUnits
    fun g h => Units.ext (by simp [k2, one g h])
  have hc g : (c (φ (a g))).1 = push Λ ψ (algebraMap Λ _ (κ g) * Iwasawa.of Λ (b g)) := (congrArg Units.val (hc g)).trans (by simp [k2])
  obtain ⟨W, W₀, w1, w2, w3, w4⟩ := E'.exists_untwist ((Units.coeHom _).comp c⁻¹ * Iwasawa.of Λ) <| (s.comp sa).forall.2 fun g => by
    change (c (φ (a g)))⁻¹.1 * Iwasawa.of Λ (φ (a g)) - 1 ∈ _
    rw [← map_inv, ← map_inv, ← map_inv, hc, map_mul, AlgHom.commutes, push_of, mul_assoc, ← map_mul, ← one_mul 1]
    exact Ideal.mul_sub_mul_mem _ (by simpa using E'.algebraMap_mem_I (km g⁻¹)) (E'.of_sub_one_mem_I Λ (top ▸ trivial) (by simp [hl]))
  refine ⟨W, w1, comul_map_eq h (W.comp ((mapCoeff H (map j (.id Λ))).comp ((push _ φ).toRingHom.comp F)))
    (W₀.comp ((mapCoeff H (push Λ ψ).toRingHom).comp ((push _ φ).toRingHom.comp F₀))) (fun a => ?_) (by simp [k1, w2]) (sa.forall.2 fun g => ?_)⟩
  · simp only [RingHom.comp_apply, e, ← w4, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_mapCoeff, mapCoeff_mapCoeff]
    congr 3; exact RingHom.ext (by simp)
  · have hc := (hc g).symm
    have k2 := k2 g
    generalize algebraMap Λ _ (κ g) * Iwasawa.of Λ (b g) = y at hc k2
    have := congrArg (algebraMap _ (Iwasawa (Iwasawa Λ H) H)) (c (φ (a g))).mul_inv
    rw [map_mul] at this
    simp [k2, hc, w2, w3, ← mul_assoc, this]

theorem exists_expand [IsDomain Λ] [CharZero Λ] [IsDomain R] {k : Type} [Field k] (sb : Surjective b) (hD : ∀ g, ∃ n : ℕ, g ^ p ^ n ∈ EΓ.D)
    (e : ∀ g, E.ℓ (a g) = EΓ.ℓ (b g)) (x : E.𝔸 Λ →+* R) (hl : ∀ g, x (E.univ Λ g) = 1 → E.ℓ g = 1)
    (hk : RingHom.ker x = (augIdeal Λ {g | x (E.univ Λ g) = 1}).map (algebraMap (Iwasawa Λ G) _)) (i : EΓ.𝔸 Λ →+* k)
    (hi : RingHom.ker i = (augIdeal Λ {g | EΓ.ℓ g = 1}).map (algebraMap (Iwasawa Λ Γ) _)) :
    ∃ (n : ℕ) (η : G →* (MvPowerSeries (Fin n) Λ)ˣ) (X : Iwasawa (EΓ.𝔸 Λ) G →ₐ[EΓ.𝔸 Λ] MvPowerSeries (Fin n) (EΓ.𝔸 Λ)),
      (∀ g, (η g).1.constantCoeff = 1 ∧ X (Iwasawa.of _ g) = (η g).1.map (algebraMap _ _)) ∧ (∀ g, η (a g) = 1 ↔ x (E.univ Λ (a g)) = 1) ∧
      ((∀ g, x (E.univ Λ (a g)) = 1 → κ g = 1) → (∀ f, (X (F f)).map i = 0 ↔ x f = 0) ∧
        ∀ (c : k) f g, x g ≠ 0 → c • (X (F g)).map i = (X (F f)).map i → ∃ u v : Λ, v ≠ 0 ∧ c * i (algebraMap _ _ v) = i (algebraMap _ _ u)) := by
  obtain ⟨H, _, _, _, _, E', φ, h, s, top, el, kφ, z⟩ := E.exists_torus x hl hk
  obtain ⟨n, ⟨B⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := H)
  refine ⟨n, ((coords Λ B).toRingHom.toMonoidHom.comp ((Iwasawa.of Λ).comp φ.toMonoidHom)).toHomUnits, (coords _ B).toAlgHom.comp (push _ φ),
    by simp [constantCoeff_coords, ← coords_mapCoeff], fun g => ?_, fun κ1 => ?_⟩
  · rw [← kφ, Units.ext_iff]; simp [map_eq_one_iff _ (of_injective (p := p) (A := Λ) (G := H))]
  obtain ⟨ψ, j, lψ, one, kj, const⟩ := E'.exists_embed_line Λ hD top (φ.toMonoidHom.comp a) b (s.comp sa) sb fun g => (el _).trans (e g)
  obtain ⟨W, w1, w2⟩ := exists_to_comul a b sa κ F h0 h1 h2 h j s top (fun g => by rw [lψ, el, e]) fun g h => ⟨κ1 g ((kφ _).1 h), one g h⟩
  have jc := j.map_coeff (Λ := Λ)
  have ju := j.map_coe_univ (Λ := Λ)
  generalize map j (.id Λ) = J at kj const w2 jc ju
  generalize map h (.id Λ) = π at z w2
  have ij y : i y = 0 ↔ J y = 0 := SetLike.ext_iff.1 (hi.trans kj.symm) y
  have key y : ((coords _ B).toAlgHom.comp (push _ φ) y).map i = 0 ↔ mapCoeff H J (push _ φ y) = 0 := by
    rw [← map_eq_zero_iff _ (coords (E'.𝔸 Λ) B).injective, coords_mapCoeff]; simp [MvPowerSeries.ext_iff, ij]
  generalize (coords (EΓ.𝔸 Λ) B).toAlgHom.comp (push _ φ) = X at key
  have inj f : (X (F f)).map i = 0 ↔ x f = 0 := by
    refine (key _).trans ⟨fun h => (z f).1 ?_, fun h => ?_⟩
    · rw [← E'.aug_comul (π f), w2, h, map_zero, map_zero]
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker ((mapCoeff H J).comp ((push _ φ).toRingHom.comp F)))).2
      (augIdeal_le.2 (sa.forall.2 fun g h => ?_)) (hk.le h)
    rw [Ideal.mem_comap, map_sub, ← coe_univ, RingHom.sub_mem_ker_iff, RingHom.comp_apply, RingHom.comp_apply, h2]
    simp [-coe_univ, κ1 g h, ju, (kφ _).2 h, one g ((kφ _).2 h)]
  refine ⟨inj, fun c f g g0 eq => ?_⟩
  obtain ⟨u, v, v0, uv⟩ : ∃ u v, i v ≠ 0 ∧ c * i v = i u := by
    obtain ⟨m, hm⟩ := not_forall.1 (mt MvPowerSeries.ext (mt (inj g).1 g0))
    exact ⟨_, _, hm, congrArg (MvPowerSeries.coeff m) eq⟩
  have e1 := congrArg W ((key (algebraMap _ _ v * F f - algebraMap _ _ u * F g)).1 (by
    simp only [map_sub, map_mul, AlgHom.commutes, ← eq, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.map_C, ← uv, MvPowerSeries.smul_eq_C_mul]; ring))
  simp only [map_sub, map_mul, AlgHom.commutes, mapCoeff_algebraMap, w1, ← w2, map_zero] at e1
  have e2 := congrArg (fun y => E'.comul Λ (aug _ H y)) e1
  simp only [map_sub, map_mul, AlgHom.commutes, aug_comul, map_zero, Algebra.algebraMap_self_apply] at e2
  obtain ⟨α, β, β0, e3⟩ := const _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ (mt (ij v).2 v0) <| mul_left_cancel₀ (a := E'.comul Λ (π g))
    (fun h => g0 ((z g).1 (by rw [← E'.aug_comul (π g), h, map_zero])))
    (by linear_combination E'.comul Λ (J v) * e1 - algebraMap _ (Iwasawa (E'.𝔸 Λ) H) (J v) * e2)
  have := (ij (u * algebraMap Λ _ β - v * algebraMap Λ _ α)).2 (by rw [map_sub, map_mul, map_mul, jc, jc, e3, sub_self])
  rw [map_sub, map_mul, map_mul, ← uv] at this
  exact ⟨α, β, β0, mul_left_cancel₀ v0 (by linear_combination this)⟩

end ArtinSoluble.L.Edge
