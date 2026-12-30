import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem comp_elim_eq_lineToConf (j : Qb →+* ℂ) (u : Qb) (x : PuncturedLine a01) (hx : x.1 = j u) :
    (j ∘ fun o : Option (Fin 2) => o.elim u ![0, 1]) = (lineToConf a01 x).1 := by
  funext o
  rcases o with _ | i
  · exact hx.symm
  · fin_cases i
    · exact map_zero j
    · exact map_one j

private theorem exists_embedding_pt_eq_inc_pair (j σ : Qb →+* ℂ) (u : Qb) (x y : PuncturedLine a01) (hx : x.1 = j u)
    (hy : y.1 = σ u) :
    ∃ a : Option (Fin 2) ↪ Qb, pt j a = inc a01 x ∧ pt σ a = inc a01 y := by
  have hi : Function.Injective fun o : Option (Fin 2) => o.elim u ![0, 1] := by
    apply Function.Injective.of_comp (f := j)
    rw [comp_elim_eq_lineToConf j u x hx]
    exact (lineToConf a01 x).2
  exact ⟨⟨_, hi⟩, congrArg mk (Subtype.ext (comp_elim_eq_lineToConf j u x hx)),
    congrArg mk (Subtype.ext (comp_elim_eq_lineToConf σ u y hy))⟩

theorem galoisAuxiliaryImplication_holds : galoisAuxiliaryImplication := by
  intro hNL hHM hLIM hTR j σ B E τ t F b hP hT hτ hE hb
  obtain ⟨k, hki, hik⟩ : ∃ k : C(M (Option (Fin 2)), PuncturedLine a01),
      (∀ x, k (inc a01 x) = x) ∧ ∀ y, inc a01 (k y) = y :=
    ⟨⟨(IsHomeomorph.homeomorph _ hHM).symm, (IsHomeomorph.homeomorph _ hHM).symm.continuous⟩,
      fun x => (IsHomeomorph.homeomorph _ hHM).symm_apply_apply x,
      fun y => (IsHomeomorph.homeomorph _ hHM).apply_symm_apply y⟩
  have hg : ∀ g, profinitePathMap (inc a01) (profinitePathMap k g) = g := fun g => by
    rw [← profinitePathMap_comp, show (inc a01).comp k = ContinuousMap.id _ from ContinuousMap.ext hik,
      gmap_id_apply]
  have hbj : b.1 = j (1 / 2) := by rw [hb, map_div₀, map_one, map_ofNat]
  have htb : t b = b := Subtype.ext (by
    rw [hE.2.1, hb, map_div₀, map_one, map_ofNat])
  have hD : ∀ (u v : Qb) (x y : PuncturedLine a01), x.1 = j u → y.1 = j v → ∀ g ∈ P x y,
      profinitePathMap k (E _ (profinitePathMap (inc a01) g)) ∈ P (t x) (t y) := by
    intro u v x y hx hy g hg
    obtain ⟨a, a1, a2⟩ := exists_embedding_pt_eq_inc_pair j σ u x (t x) hx (by rw [hE.2.1, hx, hτ])
    obtain ⟨c, c1, c2⟩ := exists_embedding_pt_eq_inc_pair j σ v y (t y) hy (by rw [hE.2.1, hy, hτ])
    have h := (hP.bij _ a c).mapsTo
    rw [a1, a2, c1, c2] at h
    have h2 := P.map k (h (P.map (inc a01) hg))
    rwa [hki, hki] at h2
  obtain ⟨c, hc, h⟩ := hLIM (G (PuncturedLine a01)) (G (PuncturedLine a01)) (P b b) (P b b)
    (fun g c => c * F g.1 * c⁻¹) (fun g => {profinitePathMap k (E _ (profinitePathMap (inc a01) g.1))})
    (P.compact b b) (fun g => by fun_prop) (fun g => isClosed_singleton) (by
      intro Γ _ _ _ _ ρ
      obtain ⟨u, x, hx, hρ⟩ := hTR j σ B E τ t F hP hT hτ hE Γ ρ
      have hpc : PathConnectedSpace (PuncturedLine a01) := (hNL _ hE.1).2
      obtain ⟨δ, hδ⟩ : ∃ δ, δ ∈ P b x := ⟨_, cls_mem (PathConnectedSpace.somePath b x)⟩
      have h1 := hD _ _ b x hbj hx δ hδ
      have h2 : F δ ∈ P (t b) (t x) := (hE.2.2 b x δ hδ).1
      rw [htb] at h1 h2
      refine ⟨_, P.mul (P.inv h1) h2, fun g => ⟨_, rfl, ?_⟩⟩
      have h3 := hρ _ (P.mul (P.mul hδ g.2) (P.inv hδ)) _ (hg _).symm
      simp only [map_mul, map_inv] at h3 ⊢
      rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at h3
      rw [h3]
      group)
  refine ⟨c, hc, fun g hg' => ?_⟩
  have h4 : c * F g * c⁻¹ = profinitePathMap k (E _ (profinitePathMap (inc a01) g)) := h ⟨g, hg'⟩
  rw [h4, hg]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
