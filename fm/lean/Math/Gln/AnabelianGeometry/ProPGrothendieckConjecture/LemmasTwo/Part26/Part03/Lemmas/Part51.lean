import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
section
variable {P E E' G : Type} [Group P] [Group E] [Group E'] [Group G]
def sameImageAndAction (j : P →* E) (π : E →* G) (k : P →* E') (π' : E' →* G) (e' : E') (e : E) : Prop :=
  π e = π' e' ∧ ∀ y, ∃ z, j z = e * j y * e⁻¹ ∧ k z = e' * k y * e'⁻¹
variable {j : P →* E} {π : E →* G} {k : P →* E'} {π' : E' →* G}

theorem gm_mul {a' b' : E'} {a b : E} (ha : sameImageAndAction j π k π' a' a) (hb : sameImageAndAction j π k π' b' b) : sameImageAndAction j π k π' (a' * b') (a * b) := by
  refine ⟨by rw [map_mul, map_mul, ha.1, hb.1], fun y => ?_⟩
  obtain ⟨z, h1, h2⟩ := hb.2 y
  obtain ⟨w, h3, h4⟩ := ha.2 z
  exact ⟨w, by rw [h3, h1]; group, by rw [h4, h2]; group⟩

theorem gm_uniq (hc : Subgroup.center P = ⊥) (hj : Function.Injective j) (hk : Function.Injective k) (hx : π.ker = j.range)
    {e' : E'} {a b : E} (ha : sameImageAndAction j π k π' e' a) (hb : sameImageAndAction j π k π' e' b) : a = b := by
  have h0 : b⁻¹ * a ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, ha.1, hb.1, inv_mul_cancel]
  rw [hx] at h0
  obtain ⟨q, hq⟩ := h0
  have hq1 : q ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨z, h1, h2⟩ := ha.2 y
    obtain ⟨w, h3, h4⟩ := hb.2 y
    have hz : z = w := hk (h2.trans h4.symm)
    subst hz
    apply hj
    rw [map_mul, map_mul, hq]
    have h5 := h1.symm.trans h3
    calc j y * (b⁻¹ * a) = b⁻¹ * (b * j y * b⁻¹) * a := by group
      _ = b⁻¹ * (a * j y * a⁻¹) * a := by rw [h5]
      _ = b⁻¹ * a * j y := by group
  rw [hc, Subgroup.mem_bot] at hq1
  rw [hq1, map_one] at hq
  exact (inv_mul_eq_one.1 hq.symm).symm

theorem gm_conj (hx : π.ker = j.range) (e : E) (y : P) : ∃ z, j z = e * j y * e⁻¹ := by
  have h1 : j y ∈ π.ker := by rw [hx]; exact ⟨y, rfl⟩
  have h2 : e * j y * e⁻¹ ∈ π.ker := (MonoidHom.normal_ker π).conj_mem _ h1 e
  rw [hx] at h2
  exact h2

theorem gm_one (hx : π.ker = j.range) (y : P) : π (j y) = 1 := by
  have h1 : j y ∈ π.ker := by rw [hx]; exact ⟨y, rfl⟩
  exact h1

theorem gm_map [TopologicalSpace P] [CompactSpace P] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] [TopologicalSpace G] [T2Space G]
    (hc : Subgroup.center P = ⊥) (hj : Function.Injective j) (hk : Function.Injective k) (hx : π.ker = j.range) (hx' : ∀ y, π' (k y) = 1)
    (cj : Continuous j) (ck : Continuous k) (cp : Continuous π) (cp' : Continuous π') (sp : Function.Surjective π')
    (ex : ∀ e', ∃ e, sameImageAndAction j π k π' e' e) :
    ∃ β : E' →* E, Continuous β ∧ Function.Surjective β ∧ (∀ y, β (k y) = j y) ∧ ∀ e', π (β e') = π' e' := by
  choose f hf using ex
  let β : E' →* E := MonoidHom.mk' f fun a b => gm_uniq hc hj hk hx (hf _) (gm_mul (hf a) (hf b))
  have hb : ∀ y, β (k y) = j y := fun y => gm_uniq hc hj hk hx (hf _)
    ⟨by rw [gm_one hx, hx'], fun u => ⟨y * u * y⁻¹, by simp, by simp⟩⟩
  refine ⟨β, ?_, fun e => ?_, hb, fun e' => (hf e').1⟩
  · have hg : Function.graph f = {x : E' × E | π x.2 = π' x.1} ∩
        ⋂ y, (fun x : E' × E => (x.2 * j y * x.2⁻¹, x.1 * k y * x.1⁻¹)) ⁻¹' Set.range fun z => (j z, k z) := by
      ext ⟨e', e⟩
      simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_range, Prod.mk.injEq]
      exact ⟨fun h => h ▸ hf e', fun h => gm_uniq hc hj hk hx (hf _) h⟩
    have hcl : IsClosed (Function.graph f) := by
      rw [hg]
      refine (isClosed_eq (cp.comp continuous_snd) (cp'.comp continuous_fst)).inter (isClosed_iInter fun y => ?_)
      exact (isCompact_range (cj.prodMk ck)).isClosed.preimage (by fun_prop)
    refine continuous_iff_isClosed.2 fun S hS => ?_
    have h1 : β ⁻¹' S = Prod.fst '' ((Function.graph f : Set (E' × E)) ∩ Prod.snd ⁻¹' S) := by
      ext e'
      exact ⟨fun h => ⟨(e', f e'), ⟨rfl, h⟩, rfl⟩, fun ⟨⟨u, v⟩, ⟨h2, h3⟩, h4⟩ => by
        have h5 : f u = v := h2
        have h6 : u = e' := h4
        have h7 : v ∈ S := h3
        rw [← h5, h6] at h7
        exact h7⟩
    rw [h1]
    exact isClosedMap_fst_of_compactSpace _ (hcl.inter (hS.preimage continuous_snd))
  · obtain ⟨e', he⟩ := sp (π e)
    have h0 : e * (f e')⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, (hf e').1, he, mul_inv_cancel]
    rw [hx] at h0
    obtain ⟨q, hq⟩ := h0
    refine ⟨k q * e', ?_⟩
    rw [map_mul, hb, hq]
    exact inv_mul_cancel_right e _
end

theorem gm_holds : SecondProLGroupStatement := by
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π ⟨cj, hj, cp, sp, hx⟩ E' _ _ _ j' π' ⟨cj', hj', cp', sp', hx'⟩ α p hc ho
    ⟨Ω, _, _, _, M, C, θ, h, i, ⟨m1, m2, m3, m4, m5, m6⟩, ci, si, hi, hθ⟩
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have : T2Space (κ ≃ₐ[K] κ) := krullTopology_t2
  let a : P →* P := α.toMulEquiv.toMonoidHom
  let b : P →* P := α.symm.toMulEquiv.toMonoidHom
  have ha : ∀ y, a y = α y := fun _ => rfl
  have hb : ∀ y, b y = α.symm y := fun _ => rfl
  have ex : ∀ e', ∃ e, sameImageAndAction j π (j'.comp a) π' e' e := by
    intro e'
    obtain ⟨e, he⟩ := sp (π' e')
    obtain ⟨q, hq⟩ := ho e e' he
    refine ⟨j (b q) * e, by rw [map_mul, gm_one hx, one_mul, he], fun y => ?_⟩
    obtain ⟨z, hz⟩ := gm_conj hx e y
    obtain ⟨w, hw⟩ := gm_conj hx' e' (α y)
    have h1 := hq y z w hz hw
    rw [Subgroup.mem_bot, inv_mul_eq_one] at h1
    refine ⟨b q * z * (b q)⁻¹, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hz]; group
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ha y, ← hw, ← h1, map_mul a, map_mul a, map_inv a, ha, ha, hb, α.apply_symm_apply]
  obtain ⟨β, cb, sb, hb1, hb2⟩ := gm_map (k := j'.comp a) hc hj (hj'.comp α.injective) hx (fun y => gm_one hx' _) cj
    (cj'.comp α.continuous) cp cp' sp' ex
  have ib : Function.Injective b := α.symm.injective
  refine ⟨Ω, _, _, inferInstance, M, C, θ, b.comp h, β.comp i, ⟨m1, α.symm.continuous.comp m2, α.symm.surjective.comp m3, ?_, m5, ?_⟩,
    cb.comp ci, sb.comp si, fun s => ?_, fun s y => ?_⟩
  · rw [← m4]
    ext s
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact map_eq_one_iff b ib
  · have h1 : ({{1}} : Set (Set P)) = (Set.image b) '' {{1}} := by simp
    rw [h1, m6]
    ext H
    simp only [Set.mem_image, Set.mem_ofPred_eq, MonoidHom.coe_comp, Set.image_comp]
    exact ⟨fun ⟨_, ⟨V, h2, h3⟩, h4⟩ => ⟨V, h2, by rw [← h4, h3]⟩, fun ⟨V, h2, h3⟩ => ⟨_, ⟨V, h2, rfl⟩, h3.symm⟩⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hi, ← hb1, MonoidHom.comp_apply, ha, hb, α.apply_symm_apply]
  · rw [MonoidHom.comp_apply, hb2, hθ]
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
