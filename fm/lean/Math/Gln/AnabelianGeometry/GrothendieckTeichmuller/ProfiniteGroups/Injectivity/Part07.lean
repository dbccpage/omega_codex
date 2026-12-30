import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part08

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.TowerInjectivity
open K

theorem i3_holds : I3 := by
  intro B wn st co i1 i2 I _ h3 a β0 h0
  have nt : Nontrivial I := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨c, T, hc, hT, hcT, hg⟩ := st I h3 a
  have fix : ∀ β, Hy a β → ∀ v, β (c v) = c v → ∀ d ∈ ProfiniteFundamentalGroup a, Commute d (c v) → β d = d := by
    intro β h v e d hd hdc
    obtain ⟨p, hp, p1, H⟩ := i1 B wn st I h3 a β h v _ (hc v)
    have e1 := H _ (hc v).mem (Commute.refl _)
    rw [e] at e1
    obtain ⟨n, rfl⟩ := (B.cx I v a _ (hc v)).2.1 p hp (eq_mul_inv_iff_mul_eq.1 e1).symm p1
    rw [H d hd hdc, ← (commute_profinitePow_right hdc n).eq]; group
  have step : ∀ β, Hy a β → ∀ v w, v ≠ w → β (c v) = c v → ∃ n, ∀ i, i ≠ w →
      β (c i) = zp (c v) n * c i * (zp (c v) n)⁻¹ := by
    intro β h v w hvw e
    obtain ⟨p, hp, p1, H⟩ := i2 B wn st i1 I h3 a β h w
    set j := (Function.Embedding.subtype (· ≠ w)).optionMap with hj
    have hb := (hc v).fg j
    have es : j ⁻¹' {none, some v} = {none, some ⟨v, hvw⟩} := by
      ext (_ | ⟨u, hu⟩) <;> simp [hj]
    rw [es] at hb
    have e1 := H _ (hc v).mem
    rw [e, map_mul, map_mul, map_inv] at e1
    have p2 : profinitePathMap (fg .some) (profinitePathMap (fg j) p) = 1 := by
      rw [← profinitePathMap_comp, ← fg_trans]
      have : Function.Embedding.some.trans j = (Function.Embedding.subtype (· ≠ w)).trans .some := by
        ext u; rfl
      rw [this, fg_trans, profinitePathMap_comp, p1, map_one]
    obtain ⟨n, hn⟩ := (B.cx _ _ _ _ hb).2.1 _ (ProfiniteFundamentalGroup.map _ hp) (eq_mul_inv_iff_mul_eq.1 e1).symm p2
    refine ⟨n, fun i hi => ?_⟩
    have zm : zp (c v) n ∈ ProfiniteFundamentalGroup a := profinitePow_mem_of_isClosed _ (ProfiniteFundamentalGroup.closed a) (hc v).mem n
    have eT : β (T w) = T w := fix β h v e _ (hT w).mem (hcT v w hvw).symm
    have c1 : Commute (β (c i)) (T w) := by
      have : β (c i) * β (T w) = β (T w) * β (c i) := by
        rw [← h.mul _ (hc i).mem _ (hT w).mem, ← h.mul _ (hT w).mem _ (hc i).mem, (hcT i w hi).eq]
      rwa [eT] at this
    have c2 : Commute (zp (c v) n) (T w) := (commute_profinitePow_right (hcT v w hvw).symm n).symm
    rw [← mul_inv_eq_one]
    refine co B I h3 w a _ (hT w) _ (mul_mem (h.maps (hc i).mem)
      (inv_mem (mul_mem (mul_mem zm (hc i).mem) (inv_mem zm))))
      (c1.mul_left ((c2.mul_left (hcT i w hi)).mul_left c2.inv_left).inv_left) ?_ ?_
    · simp only [map_mul, map_inv, h.bel _ (hc i).mem, (hc i).one B]; group
    · rw [← hj, map_mul, H _ (hc i).mem]
      simp only [map_mul, map_inv]
      rw [map_profinitePow, ← hn]; group
  obtain ⟨v, v', w, h1, h2, h4⟩ : ∃ v v' w : I, v ≠ v' ∧ v ≠ w ∧ v' ≠ w := by
    have := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at h3
    exact Fintype.two_lt_card_iff.1 h3
  obtain ⟨p, hp, p1, H⟩ := i1 B wn st I h3 a β0 h0 v _ (hc v)
  have hA := h0.conj hp p1
  have eA : p⁻¹ * β0 (c v) * p = c v := by rw [H _ (hc v).mem (Commute.refl _)]; group
  obtain ⟨n, hn⟩ := step _ hA v w h2 eA
  have zm : zp (c v) n ∈ ProfiniteFundamentalGroup a := profinitePow_mem_of_isClosed _ (ProfiniteFundamentalGroup.closed a) (hc v).mem n
  have h := hA.conj zm (by rw [map_profinitePow, (hc v).one B, one_profinitePow])
  set β := fun g => (zp (c v) n)⁻¹ * (p⁻¹ * β0 g * p) * zp (c v) n with hβ
  have e1 : β (c v) = c v := by simp only [hβ]; rw [hn v h2]; group
  have e2 : β (c v') = c v' := by simp only [hβ]; rw [hn v' h4]; group
  obtain ⟨k, hk⟩ := step β h v v' h1 e1
  obtain ⟨k', hk'⟩ := step β h v' v h1.symm e2
  have all : ∀ i, β (c i) = c i := by
    intro i
    by_cases a1 : i = v
    · rw [a1, e1]
    by_cases a2 : i = v'
    · rw [a2, e2]
    have e := (hk i a2).symm.trans (hk' i a1)
    obtain ⟨l, hl⟩ := (B.cx I i a _ (hc i)).2.1 ((zp (c v') k')⁻¹ * zp (c v) k)
      (mul_mem (inv_mem (profinitePow_mem_of_isClosed _ (ProfiniteFundamentalGroup.closed a) (hc v').mem _)) (profinitePow_mem_of_isClosed _ (ProfiniteFundamentalGroup.closed a) (hc v).mem _))
      (by calc _ = (zp (c v') k')⁻¹ * (zp (c v) k * c i * (zp (c v) k)⁻¹) * zp (c v) k := by group
          _ = _ := by rw [e]; group)
      (by rw [map_mul, map_inv, map_profinitePow, map_profinitePow, (hc v).one B, (hc v').one B, one_profinitePow, one_profinitePow]; group)
    obtain ⟨χ, hχ⟩ := wn I v
    have := congrArg χ hl
    rw [map_mul, map_inv, map_profinitePow, map_profinitePow, map_profinitePow, (hχ _ _ _ (hc v)).1 rfl, (hχ _ _ _ (hc v')).2 h1.symm,
      (hχ _ _ _ (hc i)).2 a1, one_profinitePow, one_profinitePow, inv_one, one_mul] at this
    have k1 : k = 1 := (generator_profinitePow k).symm.trans this
    rw [hk i a2, k1, profinitePow_one]; group
  refine ⟨p * zp (c v) n, mul_mem hp zm, fun g hg' => ?_⟩
  obtain ⟨q, hq, q1, d, hd, hdc, rfl⟩ := (hc v).split B hg'
  have f1 : β q = q := h.gen (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _)
    (by rintro _ ⟨l, rfl⟩; exact ⟨(hc l).mem, all l⟩) q (hg q hq q1)
  have f2 : β (q * d) = q * d := by rw [h.mul q hq d hd, f1, fix β h v e1 d hd hdc]
  calc β0 (q * d) = p * zp (c v) n * β (q * d) * (p * zp (c v) n)⁻¹ := by simp only [hβ]; group
    _ = _ := by rw [f2]

end PadicSections.GrothendieckTeichmullerTheory.TowerInjectivity
