import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.CuspOrbits
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierStatements
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspSequence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open MulAction Subgroup Module LObject LObject.Cusp

variable {K Q : Type} [Field K] [Group Q] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]

abbrev CoverCusps {n : ℕ} (c : Fin n → Q) := Σ i, Q ⧸ zpowers (c i)

theorem smul_cusp_eq {n : ℕ} {c : Fin n → Q} {i : Fin n} {q s t : Q} (k : ℤ)
    (h : c i ^ k = t⁻¹ * (q * s)) : q • (⟨i, s⟩ : CoverCusps c) = ⟨i, t⟩ :=
  Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 (mem_zpowers_iff.2 ⟨k, h⟩)).symm)

theorem H1_withCusps_empty (Y : X.Level) : (Y.withCusps ∅).H1 ℓ = cohomology Y ℓ :=
  Submodule.ext fun _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ ⟨_, h, _⟩ => h.elim⟩⟩

theorem finrank_H1_add_card [Finite Q] (p : Presentation X) (hn : 0 < p.n) (Y : X.Level)
    [FiniteDimensional ℚ_[ℓ] (cohomology Y ℓ)] {φ : X.Δ →* Q} (hφ : Function.Surjective φ)
    (H : Subgroup Q) (hY : ∀ x : X.Δ, x.1 ∈ Y.R ↔ φ x ∈ H) :
    finrank ℚ_[ℓ] (Y.H1 ℓ) + Nat.card (orbitRel.Quotient H (CoverCusps (φ ∘ p.c))) =
      finrank ℚ_[ℓ] (cohomology Y ℓ) + 1 := by
  let Ω := orbitRel.Quotient H (CoverCusps (φ ∘ p.c))
  let _ := Fintype.ofFinite Ω
  let _ := Fintype.ofFinite (X.Δ ⧸ (cover Y).toSubgroup)
  obtain ⟨m, h0, hm⟩ := exists_forall_zpow_mem (ℓ := ℓ) (cover Y).toSubgroup
  let π (i : Fin p.n) (d : X.Δ) : Ω := ⟦⟨i, QuotientGroup.mk (φ d)⁻¹⟩⟧
  have hπ (i j d d') : π i d = π j d' ↔ i = j ∧ ∃ k : ℤ, φ (d⁻¹ * p.c i ^ k * d') ∈ H := by
    rw [Quotient.eq, orbitRel_apply]
    refine ⟨fun ⟨h, hh⟩ => ?_, ?_⟩
    · obtain ⟨rfl, hh⟩ := Sigma.mk.inj hh
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (QuotientGroup.eq.1 (eq_of_heq hh).symm)
      replace hk : φ (p.c j) ^ k = (φ d)⁻¹⁻¹ * (h.1 * (φ d')⁻¹) := hk
      exact ⟨rfl, k, by simp [hk]⟩
    · rintro ⟨rfl, k, hk⟩
      exact ⟨⟨_, hk⟩, smul_cusp_eq (q := φ _) k (by simp)⟩
  have onto (C : Ω) : ∃ i d, π i d = C := by
    obtain ⟨i, ⟨q⟩⟩ := C
    obtain ⟨d, rfl⟩ := hφ q
    exact ⟨i, d⁻¹, by simp only [π, map_inv, inv_inv]; rfl⟩
  have hout (i) (d : X.Δ) : π i (d : X.Δ ⧸ (cover Y).toSubgroup).out = π i d :=
    (hπ ..).2 ⟨rfl, 0, (hY _).1 (by
      rw [zpow_zero, mul_one]
      exact (QuotientGroup.eq (s := (cover Y).toSubgroup)).1 (QuotientGroup.out_eq' _))⟩
  choose index path hpath using onto
  let res : cohomology Y ℓ →ₗ[ℚ_[ℓ]] Ω → ℚ_[ℓ] :=
    { toFun f C := extension hm f.1 ((path C)⁻¹ * p.c (index C) * path C)
      map_add' _ _ := funext fun _ => add_div _ _ _
      map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _ }
  have hres (f : cohomology Y ℓ) (i d) : res f (π i d) = extension hm f.1 (d⁻¹ * p.c i * d) := by
    obtain ⟨hi, k, hk⟩ := (hπ ..).1 (hpath (π i d))
    rw [← (isAdditiveOn_extension hm f.2).map_conj ((hY _).2 hk)]
    exact congrArg (extension hm f.1) (by rw [hi]; group)
  obtain ⟨l, hl⟩ : ∃ l : Dual ℚ_[ℓ] (Ω → ℚ_[ℓ]),
      ∀ u, l u = ∑ i, ∑ s : X.Δ ⧸ (cover Y).toSubgroup, u (π i s.out) :=
    ⟨∑ i, ∑ s : X.Δ ⧸ (cover Y).toSubgroup, .proj (π i s.out), by simp⟩
  have hker : (LinearMap.ker res).map (cohomology Y ℓ).subtype = Y.H1 ℓ := by
    ext f
    rw [mem_H1_iff p hm h0]
    refine ⟨?_, fun h => ⟨⟨f, h.1⟩, funext fun C => h.2 _ ⟨_, _, rfl⟩, rfl⟩⟩
    rintro ⟨f, hf, rfl⟩
    refine ⟨f.2, ?_⟩
    rintro _ ⟨i, d, rfl⟩
    exact (hres f i d).symm.trans (congrFun hf _)
  have him : LinearMap.range res = LinearMap.ker l := by
    ext u
    rw [LinearMap.mem_ker, hl]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨f, rfl⟩
      simp only [hres]
      exact (isAdditiveOn_extension hm f.2).sum_loops p.isPresentation.1
    · obtain ⟨ψ, hψ, hv⟩ := exists_isAdditiveOn p.isPresentation (U := (cover Y).toSubgroup)
        (cover Y).isOpen (fun i s => u (π i s.out)) (fun i s => QuotientGroup.induction_on s fun d => by
          rw [MulAction.Quotient.smul_mk, hout, hout]
          exact congrArg u ((hπ ..).2 ⟨rfl, 1, by simp⟩)) h
      obtain ⟨f, hf, rfl⟩ := exists_extension_eq hm h0 hψ
      exact ⟨⟨f, hf⟩, funext fun C => (hv _ _).trans (by rw [hout, hpath])⟩
  have hl0 : l ≠ 0 := fun h => by simpa [hl, hn.ne'] using LinearMap.congr_fun h 1
  have h1 := Dual.finrank_ker_add_one_of_ne_zero hl0
  have h2 := res.finrank_range_add_finrank_ker
  rw [him] at h2
  rw [finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card] at h1
  rw [← hker, Submodule.finrank_map_subtype_eq, ← h1]
  omega

theorem isClosed_cuspidal (p : Presentation X) : IsClosed X.cuspidal := by
  have : X.cuspidal = ⋃ i, (fun z : X.Δ × X.E => z.1 * z.2 * z.1.1⁻¹) ''
      Set.univ ×ˢ (procyclicClosure (p.c i) : Set X.E) := by
    have h (i) (d : X.Δ) : (zpowers (d * p.c i * d⁻¹).1).topologicalClosure =
        (procyclicClosure (p.c i)).map (MulAut.conj d.1).toMonoidHom := procyclicClosure_conjNormal d.1 (p.c i)
    ext x
    simp only [Extension.cuspidal, p.cuspGroups, h, Set.mem_iUnion]
    exact ⟨by rintro ⟨_, ⟨i, d, rfl⟩, y, hy, rfl⟩; exact ⟨i, (d, y), ⟨trivial, hy⟩, rfl⟩,
      fun ⟨i, (d, y), hy, h⟩ => ⟨_, ⟨i, d, rfl⟩, y, hy.2, h⟩⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod
    (isClosed_topologicalClosure _).isCompact).image (by fun_prop)).isClosed

theorem nonempty_fixedBy_iff (p : Presentation X) {φ : X.Δ →* Q} (hφ : Function.Surjective φ)
    (hc : IsLocallyConstant φ) (q : Q) :
    (fixedBy (CoverCusps (φ ∘ p.c)) q).Nonempty ↔ ∃ x : X.Δ, x.1 ∈ X.cuspidal ∧ φ x = q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, ⟨s⟩⟩, h⟩
    obtain ⟨d, rfl⟩ := hφ s
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h).2).symm)
    replace hk : φ (p.c i) ^ k = (φ d)⁻¹ * (q * φ d) := hk
    exact ⟨(d * p.c i * d⁻¹) ^ k, ⟨_, p.cuspGroups.ge ⟨i, d, rfl⟩, subset_closure ⟨k, rfl⟩⟩,
      by simp [hk]⟩
  · rintro ⟨x, ⟨I, hI, hx⟩, rfl⟩
    obtain ⟨i, d, rfl⟩ := p.cuspGroups.le hI
    replace hx := (mem_closure_iff_isPower 2).2 ((mem_procyclicClosure 2).1 hx)
    let s : CoverCusps (φ ∘ p.c) := ⟨i, QuotientGroup.mk (φ d)⟩
    refine ⟨s, Layers.Cusps.closure_zpowers_le (H := (stabilizer Q s).comap φ)
      (isClosed_of_isOpen _ (hc (stabilizer Q s : Set Q))) ?_ hx⟩
    exact smul_cusp_eq 1 (by simp)

theorem cuspidal_subset_of_finrank_eq [NumberField K] {C : Set (Subgroup X.E)} (p : Presentation X)
    (p' : Presentation (X.withCusps C)) (hn : 0 < p.n) (hn' : 0 < p'.n)
    (hfin : ∀ Y : X.Level, Nonempty ((Y.withCusps ∅).Layer ℓ))
    (h : ∀ Y : X.Level, finrank ℚ_[ℓ] ((Y.withCusps C).H1 ℓ) = finrank ℚ_[ℓ] (Y.H1 ℓ)) {x : X.Δ}
    (hx : x.1 ∈ (X.withCusps C).cuspidal) : x.1 ∈ X.cuspidal := by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := {y : X.Δ | (x * y).1 ∉ X.cuspidal})
    ((isClosed_cuspidal p).isOpen_compl.preimage (f := fun y : X.Δ => (x * y).1) (by fun_prop))
    (by simpa using hne)
  let φ := QuotientGroup.mk' N.toSubgroup
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have := QuotientGroup.discreteTopology (N := N.toSubgroup) N.isOpen
  have hc : IsLocallyConstant φ := fun s => (isOpen_discrete s).preimage QuotientGroup.continuous_mk
  have hcard := card_fixedBy_eq (S := CoverCusps (φ ∘ p'.c)) (T := CoverCusps (φ ∘ p.c))
    (fun H => ?_) (φ x)
  · have := ((nonempty_fixedBy_iff p' hφ hc _).2 ⟨x, hx, rfl⟩).to_subtype
    obtain ⟨y, hy, hxy⟩ := (nonempty_fixedBy_iff p hφ hc _).1
      (Set.nonempty_coe_sort.1 (Nat.card_pos_iff.1 (hcard ▸ Nat.card_pos)).1)
    exact hN (QuotientGroup.eq.1 hxy.symm) (by rwa [mul_inv_cancel_left])
  · obtain ⟨Y, hY⟩ := X.exists_level_geom ⟨H.comap φ, hc H.carrier⟩
    have fin : FiniteDimensional ℚ_[ℓ] (cohomology Y ℓ) :=
      H1_withCusps_empty (ℓ := ℓ) Y ▸ Module.Finite.of_basis (hfin Y).some.basis
    have : FiniteDimensional ℚ_[ℓ] (cohomology (Y.withCusps C) ℓ) := fin
    have h' := finrank_H1_add_card (ℓ := ℓ) p' hn' (Y.withCusps C) hφ H hY
    rw [h] at h'
    exact Nat.add_left_cancel (h'.trans (finrank_H1_add_card p hn Y hφ H hY).symm)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
