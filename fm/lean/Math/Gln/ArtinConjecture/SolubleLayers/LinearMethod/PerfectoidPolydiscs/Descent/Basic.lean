import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S}
namespace Desc
omit [TopologicalSpace Γ] in
theorem act_act (x : Pt p S) (a b : Γ) : (x.comap (ρ a)).comap (ρ b) = x.comap (ρ (a * b)) := by rw [map_mul]; rfl
omit [TopologicalSpace Γ] in
theorem act_one (x : Pt p S) : x.comap (ρ 1) = x := by rw [map_one]; rfl
theorem act_base (h : IsCover ρ f Z' Z) (x : Pt p S) (γ) : (x.comap (ρ γ)).comap f = x.comap f := by rw [Pt.comap_comap, h.fix]

theorem continuousOn [IsTopologicalGroup Γ] (h : IsAction ρ Z') {V} (le : V ⊆ Z') (c : IsCompact V) :
    ContinuousOn (fun z : Γ × Pt p S => z.2.comap (ρ z.1)) (.univ ×ˢ V) := by
  rintro ⟨γ, x⟩ -
  refine Pt.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun s => ?_)
  refine ((((Pt.continuous_val (ρ γ s)).comp continuous_snd).tendsto (γ, x)).mono_left nhdsWithin_le_nhds).congr_dist
    (Metric.tendsto_nhds.2 fun ε e => ?_)
  have t : Tendsto (fun z : Γ × Pt p S => z.1 * γ⁻¹) (𝓝 (γ, x)) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [nhdsWithin_le_nhds (t.eventually (h.cont V le c (ρ γ s) ε e)), self_mem_nhdsWithin] with z l m
  have l := l z.2 m.2
  rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel_right, map_sub_rev] at l
  simpa [Real.dist_eq] using (abs_sub_map_le_sub z.2 _ _).trans_lt l
end Desc
open Desc

theorem IsCover.fibre (h : IsCover ρ f Z' Z) {x y : Pt p S} (hx : x ∈ Z') (hy : y ∈ Z') (e : x.comap f = y.comap f) :
    ∃ γ, x.comap (ρ γ) = y := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  obtain ⟨Ω', i, ψ, n, rfl, c⟩ := Pt.exists_lift (φ.comp f) y e.symm
  have q : Pt.of φ = .of (i.comp φ) := Pt.ext fun _ => (n _).symm
  obtain ⟨γ, k, -⟩ := h.orbit Ω' (i.comp φ) ψ (q ▸ hx) hy c.symm
  exact ⟨γ, by rw [q, Pt.comap_of, k]⟩

theorem IsCover.openIn (h : IsCover ρ f Z' Z) {U : Set (Pt p S)} (hU : OpenIn U Z') : OpenIn (Pt.comap f '' U) Z := by
  obtain ⟨O, o, rfl⟩ := hU
  refine ⟨interior {x | x ∈ Z → x ∈ Pt.comap f '' (Z' ∩ O)}, isOpen_interior, Set.Subset.antisymm ?_ fun x m => interior_subset m.2 m.1⟩
  rintro _ ⟨y, m, rfl⟩
  obtain ⟨V, le, c, n⟩ := h.base _ (h.maps m.1)
  obtain ⟨V', le', c', s⟩ := h.compact V le c
  have cl := ((c'.diff (isOpen_iUnion fun γ => o.preimage (Pt.continuous_comap (ρ γ)))).image (Pt.continuous_comap f)).isClosed
  refine ⟨h.maps m.1, mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [mem_nhdsWithin_iff_eventually.1 n, cl.compl_mem_nhds (x := y.comap f) fun ⟨z, k, e⟩ => by
    obtain ⟨γ, rfl⟩ := h.fibre (le' k.1) m.1 e
    exact k.2 (Set.mem_iUnion.2 ⟨γ, m.2⟩)] with x a b hx
  obtain ⟨z, k, rfl⟩ := s (a hx)
  obtain ⟨γ, l⟩ := Set.mem_iUnion.1 (by_contra fun n => b ⟨z, ⟨k, n⟩, rfl⟩)
  exact ⟨_, ⟨h.stable γ (le' k), l⟩, act_base h _ _⟩

theorem Desc.isSpace (h : IsProper f Z' Z) (hZ : IsSpace Z) : IsSpace Z' := fun y m => by
  obtain ⟨V, le, c, n⟩ := hZ _ (h.maps m)
  exact ⟨_, Set.inter_subset_left, h.compact V le c, inter_mem self_mem_nhdsWithin
    ((Pt.continuous_comap f).continuousWithinAt.tendsto_nhdsWithin h.maps n)⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ]
theorem IsCover.isProper (h : IsCover ρ f Z' Z) : IsProper f Z' Z := ⟨h.maps, fun V le c => by
  obtain ⟨V', le', c', s⟩ := h.compact V le c
  convert ((isCompact_univ.prod c').image_of_continuousOn (Desc.continuousOn h.toIsAction le' c')).inter_right
    (c.isClosed.preimage (Pt.continuous_comap f)) using 1
  refine Set.ext fun y => and_congr_left fun m => ⟨fun k => ?_, ?_⟩
  · obtain ⟨x, a, b⟩ := s m
    obtain ⟨γ, e⟩ := h.fibre (le' a) k b
    exact ⟨(γ, x), ⟨trivial, a⟩, e⟩
  · rintro ⟨z, k, rfl⟩; exact h.stable _ (le' k.2)⟩

theorem Desc.isCover (a : IsAction ρ Z') (h : IsProper f Z' Z) (hZ : IsSpace Z) (fix : ∀ γ, (ρ γ).comp f = f)
    (lift : ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∃ ψ : S →ₐ[ℂ_[p]] Ω, .of ψ ∈ Z' ∧ ψ.comp f = φ)
    (orbit : ∀ (Ω : Geo p) (ψ ψ' : S →ₐ[ℂ_[p]] Ω), .of ψ ∈ Z' → .of ψ' ∈ Z' → ψ.comp f = ψ'.comp f → ∃! γ, ψ.comp (ρ γ) = ψ') :
    IsCover ρ f Z' Z := by
  refine ⟨a, isSpace h hZ, hZ, h.maps, fix, fun V le c => ?_, fun V le c => ⟨_, Set.inter_subset_left, h.compact V le c, fun x m => ?_⟩, lift, orbit⟩
  · convert ((isCompact_univ.prod c).of_isClosed_subset ((Desc.continuousOn a le c).preimage_isClosed_of_isClosed
      (isClosed_univ.prod c.isClosed) c.isClosed) Set.inter_subset_left).image continuous_fst using 1
    ext; simp
  · obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨ψ, k, rfl⟩ := lift Ω φ (le m)
    exact ⟨_, ⟨k, m⟩, rfl⟩

variable {A B : Type} [CommRing A] [Algebra ℂ_[p] A] [CommRing B] [Algebra ℂ_[p] B]
theorem IsCover.baseChange (h : IsCover ρ f Z' Z) (e : R →ₐ[ℂ_[p]] A) {W : Set (Pt p A)} (hW : IsSpace W) (maps : Set.MapsTo (Pt.comap e) W Z)
    (i : A →ₐ[ℂ_[p]] B) (j : S →ₐ[ℂ_[p]] B) (ρ' : Γ →* B →ₐ[ℂ_[p]] B) (hi : ∀ γ a, ρ' γ (i a) = i a) (hj : ∀ γ s, ρ' γ (j s) = j (ρ γ s))
    (gen : ∀ P : B → Prop, (∀ a s, P (i a * j s)) → (∀ a b, P a → P b → P (a + b)) → ∀ b, P b)
    (glue : ∀ (Ω : Geo p) (α : A →ₐ[ℂ_[p]] Ω) (β : S →ₐ[ℂ_[p]] Ω), β.comp f = α.comp e → ∃ ψ : B →ₐ[ℂ_[p]] Ω, ψ.comp i = α ∧ ψ.comp j = β) :
    IsCover ρ' i {z | (z.comap i ∈ W ∧ z.comap j ∈ Z') ∧ ∀ r, z (i (e r) - j (f r)) = 0} W := by
  refine isCover ⟨fun γ z m => ⟨⟨?_, ?_⟩, fun r => ?_⟩, fun V le c => gen _ (fun a s ε pos => ?_) fun a b u v ε pos => ?_⟩
    ⟨fun _ m => m.1.1, fun V le c => ?_⟩ hW (fun γ => AlgHom.ext (hi γ)) (fun Ω α m => ?_) fun Ω ψ ψ' m m' q => ?_
  · convert m.1.1 using 1; ext; simp [hi]
  · convert h.stable γ m.1.2 using 1; ext; simp [hj]
  · rw [Pt.comap_apply, map_sub, hi, hj, ← (ρ γ).comp_apply, h.fix]; exact m.2 r
  · obtain ⟨M, b⟩ := c.bddAbove_image (Pt.continuous_val (i a)).continuousOn
    obtain ⟨d, d0, l⟩ := exists_pos_mul_lt pos M
    filter_upwards [h.cont _ (Set.image_subset_iff.2 fun _ m => (le m).1.2) (c.image (Pt.continuous_comap j)) s d d0] with γ k z m
    rw [map_mul, hi, hj, ← mul_sub, ← map_sub, map_mul]
    exact (mul_le_mul_of_nonneg (b ⟨z, m, rfl⟩) (k _ ⟨z, m, rfl⟩).le (z.nonneg _) d0.le).trans_lt l
  · filter_upwards [u ε pos, v ε pos] with γ u v z m
    rw [map_add, add_sub_add_comm]
    exact (z.add_le _ _).trans_lt (max_lt (u z m) (v z m))
  · have c' := h.isProper.compact _ (maps.mono_left le).image_subset (c.image (Pt.continuous_comap e))
    have : ∀ b, ∃ M, ∀ z : Pt p B, z ∈ Pt.comap i ⁻¹' V ∩ Pt.comap j ⁻¹' above f Z' (Pt.comap e '' V) → z b ≤ M := by
      refine gen _ (fun a s => ?_) fun a b ⟨_, u⟩ ⟨_, v⟩ => ⟨_, fun z m => (z.add_le _ _).trans (max_le_max (u z m) (v z m))⟩
      obtain ⟨M, u⟩ := c.bddAbove_image (Pt.continuous_val a).continuousOn
      obtain ⟨N, v⟩ := c'.bddAbove_image (Pt.continuous_val s).continuousOn
      exact ⟨M * N, fun z m => (map_mul z _ _).trans_le (mul_le_mul (u ⟨_, m.1, rfl⟩) (v ⟨_, m.2, rfl⟩) (z.nonneg _) ((z.nonneg _).trans (u ⟨_, m.1, rfl⟩)))⟩
    choose M b using this
    convert ((Pt.isCompact_le M).of_isClosed_subset ((c.isClosed.preimage (Pt.continuous_comap i)).inter (c'.isClosed.preimage (Pt.continuous_comap j)))
      fun z m a => b a z m).inter_right (isClosed_iInter fun r => isClosed_eq (Pt.continuous_val (i (e r) - j (f r))) (continuous_const (y := 0))) using 1
    refine Set.ext fun z => ⟨fun m => ⟨⟨m.2, m.1.1.2, _, m.2, Pt.ext fun r => ?_⟩, Set.mem_iInter.2 m.1.2⟩,
      fun m => ⟨⟨⟨le m.1.1, m.1.2.1⟩, by simpa using m.2⟩, m.1.1⟩⟩
    exact eq_of_abs_sub_nonpos ((abs_sub_map_le_sub z _ _).trans (m.1.2 r).le)
  · obtain ⟨β, k, q⟩ := h.lift Ω (α.comp e) (maps m)
    obtain ⟨ψ, rfl, rfl⟩ := glue Ω α β q
    exact ⟨ψ, ⟨⟨m, k⟩, fun r => by simpa [sub_eq_zero] using (AlgHom.congr_fun q r).symm⟩, rfl⟩
  · have a := m.2
    have a' := m'.2
    simp only [Pt.of_apply, norm_eq_zero, map_sub, sub_eq_zero] at a a'
    obtain ⟨γ, k, u⟩ := h.orbit Ω (ψ.comp j) (ψ'.comp j) m.1.2 m'.1.2 (AlgHom.ext fun r => (a r).symm.trans ((AlgHom.congr_fun q _).trans (a' r)))
    refine ⟨γ, AlgHom.ext (gen _ (fun a s => ?_) fun a b u v => by simp only [map_add, u, v]), fun δ k => u δ (AlgHom.ext fun s => by simp [← k, hj])⟩
    simp only [map_mul, AlgHom.comp_apply, hi, hj]
    exact congrArg₂ _ (AlgHom.congr_fun q a) (AlgHom.congr_fun k s)
end ArtinSoluble.L.BerkovichSpaces
