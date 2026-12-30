import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Characters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.IsCharacterOn

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A]
  {K D : Subgroup G} {χ ψ : G → A}

theorem zero (K : Subgroup G) : IsCharacterOn K (0 : G → A) := ⟨continuousOn_const, by simp⟩

theorem comap {G' : Type} [Group G'] [TopologicalSpace G'] (h : IsCharacterOn K χ) {f : G' →* G}
    (hf : Continuous f) : IsCharacterOn (K.comap f) fun g => χ (f g) :=
  ⟨h.continuousOn.comp hf.continuousOn fun _ h => h, fun ha hb => by
    rw [f.map_mul, h.map_mul ha hb]⟩

variable [IsTopologicalGroup G] [DiscreteTopology A]

theorem conj_sub [hK : K.Normal] (h : IsCharacterOn K χ) (g : G) :
    IsCharacterOn K fun a => χ (g * a * g⁻¹) - χ a := by
  have h' : IsCharacterOn K fun a => χ (g * a * g⁻¹) :=
    (h.comap (f := (MulAut.conj g).toMonoidHom)
      (show Continuous fun a => g * a * g⁻¹ by fun_prop)).mono fun a ha => hK.conj_mem a ha g
  exact ⟨h'.continuousOn.sub h.continuousOn, fun ha hb => by
    rw [h'.map_mul ha hb, h.map_mul ha hb, add_sub_add_comm]⟩

variable [CompactSpace G] [T2Space G]

theorem exists_sup [hn : K.Normal] (hχ : IsCharacterOn K χ) (hψ : IsCharacterOn D ψ)
    (hK : IsClosed (K : Set G)) (hD : IsClosed (D : Set G))
    (hconj : ∀ g, ∀ a ∈ K, χ (g * a * g⁻¹) = χ a) (h : ∀ a ∈ K, a ∈ D → χ a = ψ a) :
    ∃ θ, IsCharacterOn (K ⊔ D) θ ∧ (∀ a ∈ K, θ a = χ a) ∧ ∀ d ∈ D, θ d = ψ d := by
  have hmem (g : G) (hg : g ∈ K ⊔ D) := Subgroup.mem_sup_of_normal_left.1 hg
  obtain ⟨θ, hθ⟩ : ∃ θ : G → A, ∀ a ∈ K, ∀ d ∈ D, θ (a * d) = χ a + ψ d := by
    choose! b hb e he hbe using hmem
    refine ⟨fun g => χ (b g) + ψ (e g), fun a ha d hd => ?_⟩
    have hg := Subgroup.mul_mem_sup ha hd
    have eq : a⁻¹ * b (a * d) = d * (e (a * d))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, hbe _ hg, inv_mul_cancel_left]
    have := h _ (mul_mem (inv_mem ha) (hb _ hg)) (eq ▸ mul_mem hd (inv_mem (he _ hg)))
    rw [hχ.map_mul (inv_mem ha) (hb _ hg), eq, hψ.map_mul hd (inv_mem (he _ hg)), hχ.map_inv ha,
      hψ.map_inv (he _ hg), neg_add_eq_iff_eq_add] at this
    simp [this, add_assoc]
  refine ⟨θ, ⟨continuousOn_iff_isClosed.2 fun C hC => ?_, fun hg hg' => ?_⟩,
    fun a ha => by simpa [hψ.map_one] using hθ a ha 1 D.one_mem,
    fun d hd => by simpa [hχ.map_one] using hθ 1 K.one_mem d hd⟩
  · have hc : ContinuousOn (fun x : G × G => χ x.1 + ψ x.2) ((K : Set G) ×ˢ (D : Set G)) :=
      (hχ.continuousOn.comp continuousOn_fst fun _ h => h.1).add
        (hψ.continuousOn.comp continuousOn_snd fun _ h => h.2)
    refine ⟨_, continuous_mul.isClosedMap _ (hc.preimage_isClosed_of_isClosed (hK.prod hD) hC),
      Set.ext fun g => and_congr_left fun hg => ⟨fun hgC => ?_, ?_⟩⟩
    · obtain ⟨a, ha, d, hd, rfl⟩ := hmem g hg
      exact ⟨(a, d), ⟨⟨ha, hd⟩, by simpa [hθ a ha d hd] using hgC⟩, rfl⟩
    · rintro ⟨⟨a, d⟩, ⟨⟨ha, hd⟩, hx⟩, rfl⟩
      simpa [hθ a ha d hd] using hx
  · obtain ⟨a, ha, d, hd, rfl⟩ := hmem _ hg
    obtain ⟨b, hb, e, he, rfl⟩ := hmem _ hg'
    rw [show a * d * (b * e) = a * (d * b * d⁻¹) * (d * e) by group,
      hθ _ (mul_mem ha (hn.conj_mem b hb d)) _ (mul_mem hd he), hθ a ha d hd, hθ b hb e he,
      hχ.map_mul ha (hn.conj_mem b hb d), hconj d b hb, hψ.map_mul hd he, add_add_add_comm]

theorem exists_isOpen [TotallyDisconnectedSpace G] (hψ : IsCharacterOn D ψ)
    (hD : IsClosed (D : Set G)) : ∃ (H : Subgroup G) (θ : G → A),
      D ≤ H ∧ IsOpen (H : Set G) ∧ IsCharacterOn H θ ∧ ∀ d ∈ D, θ d = ψ d := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hψ.continuousOn.preimage_isClosed_of_isClosed hD (isClosed_discrete {0}ᶜ)).isOpen_compl
    fun h => h.2 hψ.map_one
  obtain ⟨θ, hθ, -, h⟩ := (zero N.toSubgroup).exists_sup hψ N.isClosed hD (fun _ _ _ => rfl)
    fun a ha hd => by_contra fun h => hN ha ⟨hd, Ne.symm h⟩
  exact ⟨_, θ, le_sup_right, Subgroup.isOpen_mono le_sup_left N.isOpen, hθ, h⟩

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.IsCharacterOn
