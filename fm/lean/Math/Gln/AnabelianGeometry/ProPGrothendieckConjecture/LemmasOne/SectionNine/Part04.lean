import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function Filter ProPGrothendieck.AbsoluteGenusZero.N
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (ro ro_apply_eq_sum PeriodsOfPower P2 Cov qb disjoint_periods_ker_funLeft exists_ro_comp_injective_and_spanning not_linearIndependent_logarithms det_pi_comp_proj comp_mem_map_lcomp_span cov_pi exists_quaternion_algHom_smul_mem_range comp_eq_comp_of_mem_span comp_proj_mem_span_lq eq_zero_of_ro_comp_pi_eq_zero linearIndependent_sigma_eval exists_linearIndependent_sum_comp_proj)
open scoped Quaternion
theorem eq_smul_of_eventually_sub_mem_range {K Z W G : Type} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W] {𝓕 : Filter G} {g : G → End K Z} {π : Z ≃ₗ[K] Z} {c : ℤ} {ι : W →ₗ[K] Z}
    (c2 : ∀ e, (∀ᶠ σ in 𝓕, g σ e = e) → e = 0) (b4 : ∀ v, π (ι v) = c • ι v) {z : Z} (h : ∀ᶠ σ in 𝓕, g σ z - z ∈ LinearMap.range ι ∧ π (g σ z) = g σ (π z)) : π z = c • z :=
  sub_eq_zero.1 (c2 _ (h.mono fun σ ⟨⟨w, e⟩, f⟩ => by
    rw [map_sub, map_zsmul, ← f, sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← smul_sub, ← e, b4]))
set_option maxHeartbeats 400000 in
theorem exists_lattice_count_abstract_modules {p : ℕ} [Fact p.Prime] {k R C E G : Type} [Field k] [CommRing R] [Algebra k R] [Field C] [Algebra k C] [Algebra ℚ_[p] C] [AddCommGroup E] [Module ℚ_[p] E] {m n : ℤ}
    {φ : ℍ[ℚ_[p], m, 0, n] →ₐ[ℚ_[p]] End ℚ_[p] E} {lg : E →+ R} {q : ℍ[ℚ_[p], m, 0, n]} {𝓕 : Filter G} {t : G → End ℚ_[p] E} {I : Fin 2 → End ℚ_[p] E} {P : G → Prop} {χ : G → C}
    {A : Type} [Fintype A] {V Z Γ : A → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ_[p] (V x)] [∀ x, FiniteDimensional ℚ_[p] (V x)] [∀ x, AddCommGroup (Z x)] [∀ x, Module ℚ_[p] (Z x)]
    {g : ∀ x, G → End ℚ_[p] (V x)} {gZ : ∀ x, G → End ℚ_[p] (Z x)} {LG : ∀ x, Γ x → Z x →+ R} {L : ∀ x, AddSubgroup (Z x →ₗ[ℚ_[p]] E)} {π : ∀ x, Z x ≃ₗ[ℚ_[p]] Z x} {c : ℤ} {ι' : ∀ x, V x →ₗ[ℚ_[p]] Z x} {d : A → ℕ}
    {Z₀ Γ₀ : Type} [AddCommGroup Z₀] [Module ℚ_[p] Z₀] {g₀ : G → End ℚ_[p] Z₀} {LG₀ : Γ₀ → Z₀ →+ R} {L₀ : AddSubgroup (Z₀ →ₗ[ℚ_[p]] E)} {π₀ : Z₀ ≃ₗ[ℚ_[p]] Z₀} {N : ℕ} {ι : (∀ x, V x) →ₗ[ℚ_[p]] Fin N → Z₀}
    (hP : ∀ᶠ σ in 𝓕, P σ) (m0 : m ≠ 0) (n0 : n ≠ 0) (hm : I 0 * I 0 = m) (hn : I 1 * I 1 = n) (ac : I 0 * I 1 = -(I 1 * I 0)) (hφ : ∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c)
    (hu : ∀ c : Fin 4 → ℤ, c ≠ 0 → IsUnit (c 0 • 1 + c 1 • I 0 + c 2 • I 1 + c 3 • (I 0 * I 1))) (tφ : ∀ σ, P σ → ∀ x, Commute (t σ) (φ x)) (inf : ¬ FiniteDimensional ℚ_[p] E) (θ : R →ₐ[k] C)
    (c2 : ∀ e, (∀ᶠ σ in 𝓕, t σ e = e) → e = 0) (c2' : ∀ x e, (∀ᶠ σ in 𝓕, gZ x σ e = e) → e = 0)
    (cv : ∀ x, Cov k φ lg q 𝓕 t (gZ x) (LG x) (L x) (fun z => π x z = c • z) ∧ ∀ j ∈ L x, (∀ i, I i ∘ₗ j ∈ L x) ∧ (∀ σ, P σ → j ∘ₗ gZ x σ = t σ ∘ₗ j) ∧ (j ≠ 0 → ∀ x, lg ∘ φ x ∈ P2 k φ lg q))
    (c0 : Cov k φ lg q 𝓕 t g₀ LG₀ L₀ (fun z => π₀ z = c • z) ∧ ∀ j ∈ L₀, (∀ i, I i ∘ₗ j ∈ L₀) ∧ (∀ σ, P σ → j ∘ₗ g₀ σ = t σ ∘ₗ j) ∧ (j ≠ 0 → ∀ x, lg ∘ φ x ∈ P2 k φ lg q))
    (per : (∀ x, lg ∘ φ x ∈ P2 k φ lg q) → finrank ℚ_[p] (∀ x, V x) = 2 * Fintype.card (Σ x, Fin (d x)) →
      (∀ σ, P σ → algebraMap _ C (LinearMap.det (LinearMap.pi fun x => g x σ ∘ₗ .proj x : End ℚ_[p] (∀ x, V x))) = χ σ ^ Fintype.card (Σ x, Fin (d x))) →
      ∀ j : (∀ x, V x) →ₗ[ℚ_[p]] (Σ x, Fin (d x)) → E, (∀ σ, P σ → ∀ v s, j ((LinearMap.pi fun x => g x σ ∘ₗ .proj x : End ℚ_[p] (∀ x, V x)) v) s = t σ (j v s)) → (∀ r, ro φ r ∘ₗ j = 0 → r = 0) →
        Disjoint (PeriodsOfPower k (Σ x, Fin (d x)) φ lg q) (LinearMap.funLeft k R j).ker ∧
          (∀ w : Option (Σ x, Fin (d x)) → (∀ x, V x) → R, (∀ s, w s ∈ (PeriodsOfPower k (Σ x, Fin (d x)) φ lg q).map (LinearMap.funLeft k R j) ∧ ∀ v, θ (w s v) = 0) → ¬ LinearIndependent k w) ∧
          ∀ y : (∀ x, V x) →ₗ[ℚ_[p]] E, (∀ σ, P σ → y ∘ₗ (LinearMap.pi fun x => g x σ ∘ₗ .proj x : End ℚ_[p] (∀ x, V x)) = t σ ∘ₗ y) → ∃ r, y = ro φ r ∘ₗ j)
    (b2 : ∀ x, finrank ℚ_[p] (V x) = 2 * d x) (b3 : ∀ x σ, P σ → algebraMap _ C (g x σ).det = χ σ ^ d x ∧ ι' x ∘ₗ g x σ = gZ x σ ∘ₗ ι' x) (b4 : ∀ x v, π x (ι' x v) = c • ι' x v ∧ ∀ γ, θ (LG x γ (ι' x v)) = 0)
    (T : ∀ x, Submodule ℚ_[p] (Z x)) (T1 : ∀ x, FiniteDimensional ℚ_[p] (T x)) (T2 : ∀ x z, (∀ γ, θ (LG x γ z) = 0) → z ∈ T x) (b6 : ∀ x, ∃ j : Fin (4 * d x) → L x, LinearIndependent ℚ_[p] fun q => (j q).1 ∘ₗ ι' x)
    (b7 : ∀ x, ∀ j : Fin (4 * d x + 1) → L x, ¬ LinearIndependent ℤ fun q => (j q).1 ∘ₗ ι' x) (pp : ∀ x, Fin (d x) → Γ x) (b8 : ∀ x, LinearIndependent k fun t => ⇑((LG x (pp x t)).comp (ι' x).toAddMonoidHom))
    (pt : ∃ D ≠ (0 : C), ∀ x (y : Fin (d x) → k), ∃ z, (∀ᶠ σ in 𝓕, gZ x σ z - z ∈ LinearMap.range (ι' x) ∧ π x (gZ x σ z) = gZ x σ (π x z)) ∧ ∀ t, θ (LG x (pp x t) z) = y t • D) (ii : Injective ι)
    (hι : ∀ v i, (π₀ (ι v i) = c • ι v i ∧ ∀ γ, θ (LG₀ γ (ι v i)) = 0) ∧ ∀ σ, P σ → ι (fun x => g x σ (v x)) i = g₀ σ (ι v i))
    (pr : ∀ z : Fin N → Z₀, (∀ i γ, θ (LG₀ γ (z i)) = 0) → (∀ᶠ σ in 𝓕, g₀ σ ∘ z - z ∈ LinearMap.range ι) → z ∈ LinearMap.range ι) :
    ∃ j : Fin (4 * ∑ x, d x) → Fin N → L₀, LinearIndependent ℚ_[p] fun q => ∑ i, (j q i).1 ∘ₗ .proj i ∘ₗ ι := by
  have cs : ∑ x, d x = Fintype.card (Σ x, Fin (d x)) := by simp
  rw [cs]
  obtain e | ⟨⟨x₀, s₀⟩⟩ := isEmpty_or_nonempty (Σ x, Fin (d x))
  · rw [Fintype.card_eq_zero]; exact ⟨Fin.elim0, linearIndependent_empty_type (ι := Fin 0)⟩
  obtain ⟨c1, c3⟩ := c0
  have p0 : ∀ x, lg ∘ φ x ∈ P2 k φ lg q := (b6 x₀).elim fun j o => ((cv x₀).2 _ (j ⟨0, by have := s₀.2; omega⟩).2).2.2 fun u => o.ne_zero _ (by rw [u]; exact LinearMap.zero_comp _)
  choose β d1 d2 _ using fun x => exists_ro_comp_injective_and_spanning hm hn ac hu hφ (L x) (fun j o => ((cv x).2 j o).1) (ι' x) (b6 x) (b7 x)
  replace d1 := fun x s => Submodule.span_le_restrictScalars (RationalSubfieldOfPadics p) ℚ_[p] _ (d1 x s)
  have ji := eq_zero_of_ro_comp_pi_eq_zero (j := fun x => β x ∘ₗ ι' x) d2
  have ie (x σ o v) : ι' x (g x σ v) = gZ x σ (ι' x v) := LinearMap.congr_fun (b3 x σ o).2 v
  obtain ⟨dj, bd, rw⟩ := per p0 (by rw [finrank_pi_fintype, ← cs, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => b2 x)
    (fun σ o => by rw [det_pi_comp_proj, map_prod, ← cs, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun x _ => (b3 x σ o).1) (LinearMap.pi fun s => .proj s.2 ∘ₗ (β s.1 ∘ₗ ι' s.1) ∘ₗ LinearMap.proj (φ := V) s.1)
    (fun σ o v s => (congrArg (fun z => β s.1 z s.2) (ie s.1 σ o (v s.1))).trans (LinearMap.congr_fun (comp_eq_comp_of_mem_span (fun y u => ((cv s.1).2 y u).2.1 σ o) _ (d1 s.1 s.2)) (ι' s.1 (v s.1)))) ji
  have : FiniteDimensional ℚ_[p] (Submodule.pi Set.univ T) := Module.Finite.iff_fg.2 (Submodule.fg_pi fun x => Module.Finite.iff_fg.1 (T1 x))
  let ιp : (∀ x, V x) →ₗ[ℚ_[p]] ∀ x, Z x := .pi fun x => ι' x ∘ₗ LinearMap.proj (φ := V) x
  let bp : (∀ x, Z x) →ₗ[ℚ_[p]] (Σ x, Fin (d x)) → E := .pi fun s => LinearMap.proj (φ := fun _ => E) s.2 ∘ₗ β s.1 ∘ₗ LinearMap.proj (φ := Z) s.1
  have k0 := comp_mem_map_lcomp_span (j := _) (ι := ιp) (ι' := ι) p0 (hP.mono tφ) (Int.cast_ne_zero.2 m0) (Int.cast_ne_zero.2 n0) inf θ c2 (cov_pi fun x => (cv x).1) (cov_pi fun _ : Fin N => c1) (ji := ji) (dj := dj) (bd := bd)
  refine exists_linearIndependent_sum_comp_proj ji (k0 ?_ ?_ bp (LinearMap.ext fun v => funext fun s => rfl) (fun s => comp_proj_mem_span_lq (L := fun x => (L x : Set (Z x →ₗ[ℚ_[p]] E))) (x := s.1) (d1 s.1 s.2))
    (hP.mono fun σ o => ⟨comp_eq_comp_of_mem_span ?_, fun v => ⟨fun x => g x σ (v x), funext fun x => ie x σ o (v x)⟩⟩)
    (fun v => ⟨fun x => (b4 x (v x)).1, fun γ => (b4 γ.1 (v γ.1)).2 γ.2⟩) (fun v => ⟨fun i => (hι v i).1.1, fun γ => (hι v γ.1).1.2 γ.2⟩) (Submodule.pi Set.univ T) (fun z o x _ => T2 x (z x) fun γ => o ⟨x, γ⟩) (fun s => ⟨s.1, pp s.1 s.2⟩)
    (linearIndependent_sigma_eval (w := fun x t => (LG x (pp x t)).comp (ι' x).toAddMonoidHom) b8) (fun y => ?_) ii ?_ fun z o => pr z fun i γ => o ⟨i, γ⟩)
  · rintro _ ⟨x, y, o, rfl⟩
    exact rw _ fun σ u => LinearMap.ext fun v => (congrArg y (ie x σ u (v x))).trans (LinearMap.congr_fun (((cv x).2 y o).2.1 σ u) (ι' x (v x)))
  · rintro _ ⟨x, y, o, rfl⟩
    exact rw _ fun σ u => LinearMap.ext fun v => (congrArg y ((hι v x).2 σ u)).trans (LinearMap.congr_fun ((c3 y o).2.1 σ u) (ι v x))
  · rintro _ ⟨x, y, u, rfl⟩
    exact LinearMap.ext fun v => LinearMap.congr_fun (((cv x).2 y u).2.1 σ o) (v x)
  · obtain ⟨D, D0, h⟩ := pt
    choose z z1 z2 using fun x => h x fun t => y ⟨x, t⟩
    refine ⟨D, D0, z, fun x => eq_smul_of_eventually_sub_mem_range (c2' x) (fun v => (b4 x v).1) (z1 x), (eventually_all.2 z1).mono fun σ u => ?_, fun s => z2 s.1 s.2⟩
    choose w e using fun x => (u x).1
    exact ⟨w, funext e⟩
  rintro x _ ⟨i, y, o, rfl⟩
  exact comp_proj_mem_span_lq (L := fun _ : Fin N => (L₀ : Set (Z₀ →ₗ[ℚ_[p]] E))) (x := i) (((exists_quaternion_algHom_smul_mem_range hφ).2.2.1 _ (fun y o => (c3 y o).1) y o).2 x)
end ProPGrothendieck.ProPGrothendieckLemmas.L
