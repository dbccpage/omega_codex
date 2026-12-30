import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.AdditiveIndependence
namespace ArtinSoluble.Density

variable {κ G : Type} [Field κ] [Group G] {H : Subgroup G}

section one
variable {V W : Type} [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
  {ρ : Representation κ G V} {π : Representation κ G W}

theorem asAlgebraHom_surjective (hρ : Submodule.span κ (Set.range ρ) = ⊤) :
    Function.Surjective ρ.asAlgebraHom := by
  refine (LinearMap.range_eq_top (f := ρ.asAlgebraHom.toLinearMap)).1 (top_le_iff.1 ?_)
  rw [← hρ, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact ⟨MonoidAlgebra.of κ G g, by simp⟩

theorem orbit_surjective (hρ : Submodule.span κ (Set.range ρ) = ⊤) {v : V} (hv : v ≠ 0) (w : V) :
    ∃ x, ρ.asAlgebraHom x v = w := by
  obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one κ hv
  obtain ⟨x, hx⟩ := asAlgebraHom_surjective hρ (m.smulRight w)
  exact ⟨x, by simp [hx, hm]⟩

theorem exists_equiv (hρ : Submodule.span κ (Set.range ρ) = ⊤) (hπ : Submodule.span κ (Set.range π) = ⊤)
    {v : V} {w : W} (hw : w ≠ 0) (h : ∀ x, ρ.asAlgebraHom x v = 0 → π.asAlgebraHom x w = 0) :
    ∃ f : V ≃ₗ[κ] W, ∀ g v, f (ρ g v) = π g (f v) := by
  have hv : v ≠ 0 := by rintro rfl; simpa [hw] using h 1
  obtain ⟨s, hs⟩ := (LinearMap.applyₗ v ∘ₗ ρ.asAlgebraHom.toLinearMap).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (orbit_surjective hρ hv))
  have hs' (u) : ρ.asAlgebraHom (s u) v = u := congr($hs u)
  let f := LinearMap.applyₗ w ∘ₗ π.asAlgebraHom.toLinearMap ∘ₗ s
  have hf (x) : f (ρ.asAlgebraHom x v) = π.asAlgebraHom x w := by
    simpa [f, hs', sub_eq_zero] using h (s (ρ.asAlgebraHom x v) - x)
  have hf' (x u) : f (ρ.asAlgebraHom x u) = π.asAlgebraHom x (f u) := by
    obtain ⟨y, rfl⟩ := orbit_surjective hρ hv u
    simpa [hf] using hf (x * y)
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun u hu => ?_, fun u => ?_⟩,
    fun g u => show f _ = π g (f u) by simpa using hf' (MonoidAlgebra.of κ G g) u⟩
  · by_contra h0
    obtain ⟨x, hx⟩ := orbit_surjective hρ h0 v
    have h1 : f v = w := by simpa using hf 1
    exact hw (by rw [← h1, ← hx, hf', hu, map_zero])
  · obtain ⟨x, rfl⟩ := orbit_surjective hπ hw u
    exact ⟨_, hf x⟩

theorem SahLemmaHypotheses.comp (S : SahLemmaHypotheses ρ H) (θ : G ≃* G) (hθ : ∀ γ, θ γ ∈ H ↔ γ ∈ H) :
    SahLemmaHypotheses (ρ.comp θ.toMonoidHom) H where
  normal := S.normal
  trivial γ hγ := S.trivial _ ((hθ γ).2 hγ)
  span_eq_top := by rw [← S.span_eq_top, ← θ.surjective.range_comp ρ]; rfl
  central := by
    obtain ⟨z, hz, hu⟩ := S.central
    exact ⟨θ.symm z, fun g => (hθ _).1 (by simpa using hz (θ g)), by simpa using hu⟩

end one

variable {ι : Type} [Finite ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module κ (V i)]
  {ρ : ∀ i, Representation κ G (V i)} {J K : ι → Type} [∀ i, Fintype (J i)] [∀ i, Finite (K i)]

omit [Finite ι] in
theorem FrobeniusFree.of_scalar {z : G} {ζ : κ} (h0 : ζ ≠ 0) (hζ : ¬ IsOfFinOrder ζ)
    (hz : ∀ i, (∀ v, ρ i z v = ζ • v) ∨ ∀ v, ρ i z v = ζ⁻¹ • v) : FrobeniusFree ρ := by
  intro hp
  lift ζ to κˣ using h0.isUnit
  have this (i) : ∃ e : ℤ, e.natAbs = 1 ∧ ∀ v, ρ i z v = ((ζ ^ e : κˣ) : κ) • v := by
    rcases hz i with h | h
    exacts [⟨1, rfl, by simpa using h⟩, ⟨-1, rfl, by simpa using h⟩]
  choose e he hz using this
  refine ⟨z, _, hz, fun i j a ha h => ?_⟩
  rw [← Units.val_pow_eq_pow_val, Units.val_inj, ← zpow_natCast, ← zpow_mul] at h
  have := congrArg Int.natAbs
    (injective_zpow_iff_not_isOfFinOrder.2 (fun h => hζ ((Units.coeHom κ).isOfFinOrder h)) h)
  rw [Int.natAbs_mul, he, he, one_mul, Int.natAbs_natCast, Nat.pow_eq_one] at this
  exact this.elim CharP.ringChar_ne_one (by omega)

theorem linearIndependent_components (hn : H.Normal) (hρ : ∀ i, Submodule.span κ (Set.range (ρ i)) = ⊤)
    (hd : Distinct ρ) (h : ∀ i, J i → G → V i)
    (he : ∀ i j g, ∀ γ ∈ H, h i j (g * γ * g⁻¹) = ρ i g (h i j γ))
    (hind : ∀ i (c : J i → κ), (∀ γ ∈ H, ∑ j, c j • h i j γ = 0) → c = 0)
    (ℓ : ∀ i, K i → V i →ₗ[κ] κ) (hℓ : ∀ i, LinearIndependent κ (ℓ i)) :
    LinearIndependent κ fun (s : Σ i, J i × K i) (γ : H) => ℓ s.1 s.2.2 (h s.1 s.2.1 γ) := by
  classical
  have := Fintype.ofFinite ι
  have _ (i) := Fintype.ofFinite (K i)
  refine Fintype.linearIndependent_iff.2 ?_
  rintro c hc ⟨i, j, k⟩
  refine congrFun (hind i (fun j => c ⟨i, j, k⟩) fun γ hγ => ?_) j
  let u (i k) := ∑ j, c ⟨i, j, k⟩ • h i j γ
  have rel (x) : ∑ i, ∑ k, ℓ i k ((ρ i).asAlgebraHom x (u i k)) = 0 := by
    induction x using MonoidAlgebra.induction_on
    next g => simpa [u, Fintype.sum_sigma, Fintype.sum_prod_type_right, he _ _ _ _ hγ] using
        congr($hc ⟨_, hn.conj_mem γ hγ g⟩)
    next hx hy => simp [Finset.sum_add_distrib, hx, hy]
    next hx => simp [← Finset.mul_sum, hx]
  change u i k = 0
  by_contra h0
  have kill (s : Finset (Σ i, K i)) : ∃ x, (ρ i).asAlgebraHom x (u i k) ≠ 0 ∧
      ∀ t ∈ s, t.1 ≠ i → (ρ t.1).asAlgebraHom x (u t.1 t.2) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simpa, by simp⟩
    | insert t s _ ih =>
      obtain ⟨x, hx, hs⟩ := ih
      obtain ⟨y, hy, hy'⟩ : ∃ y, (t.1 ≠ i → (ρ t.1).asAlgebraHom y ((ρ t.1).asAlgebraHom x (u t.1 t.2)) = 0) ∧
          (ρ i).asAlgebraHom y ((ρ i).asAlgebraHom x (u i k)) ≠ 0 := by
        by_contra! hc
        obtain ⟨f, hf⟩ := exists_equiv (hρ t.1) (hρ i) hx fun y hy => hc y fun _ => hy
        exact hx (by simpa using hc 1 fun h => (h (hd _ _ f hf)).elim)
      exact ⟨y * x, by simpa, Finset.forall_mem_insert _ _ _ |>.2
        ⟨by simpa using hy, fun t ht hi => by simp [hs t ht hi]⟩⟩
  obtain ⟨x, hx, hs⟩ := kill .univ
  refine hx ((Module.forall_dual_apply_eq_zero_iff κ _).1 fun m => ?_)
  refine Fintype.linearIndependent_iff.1 (hℓ i) (fun k => m ((ρ i).asAlgebraHom x (u i k)))
    (LinearMap.ext fun v => ?_) k
  obtain ⟨y, hy⟩ := asAlgebraHom_surjective (hρ i) (m.smulRight v)
  have := rel (y * x)
  rw [Fintype.sum_eq_single i fun i' hi => Finset.sum_eq_zero fun k _ => by
    simp [hs ⟨i', k⟩ (Finset.mem_univ _) hi]] at this
  simpa [hy] using this

theorem density (hn : H.Normal) (hρ : ∀ i, Submodule.span κ (Set.range (ρ i)) = ⊤)
    (hd : Distinct ρ) (hf : FrobeniusFree ρ) (h : ∀ i, J i → G → V i)
    (ha : ∀ i j, ∀ γ ∈ H, ∀ δ ∈ H, h i j (γ * δ) = h i j γ + h i j δ)
    (he : ∀ i j g, ∀ γ ∈ H, h i j (g * γ * g⁻¹) = ρ i g (h i j γ))
    (hind : ∀ i (c : J i → κ), (∀ γ ∈ H, ∑ j, c j • h i j γ = 0) → c = 0)
    (ℓ : ∀ i, K i → V i →ₗ[κ] κ) (hℓ : ∀ i, LinearIndependent κ (ℓ i)) (c : (Σ i, J i × K i) → κ)
    {P : MvPolynomial (Σ i, J i × K i) κ} (hP : P ≠ 0) :
    ∃ γ ∈ H, P.eval (fun s => ℓ s.1 s.2.2 (h s.1 s.2.1 γ) + c s) ≠ 0 := by
  obtain ⟨γ, hγ⟩ := Additive.exists_eval_ne_zero
    (fun (s : Σ i, J i × K i) (γ : H) => ℓ s.1 s.2.2 (h s.1 s.2.1 γ))
    (fun s x y => by simp [ha _ _ _ x.2 _ y.2])
    (linearIndependent_components hn hρ hd h he hind ℓ hℓ) (fun hp => by
      obtain ⟨z, ζ, hz, hζ⟩ := hf hp
      exact ⟨fun γ => ⟨_, hn.conj_mem γ γ.2 z⟩, fun s => ζ s.1,
        fun s γ => by simp [he _ _ _ _ γ.2, hz], fun s t => hζ s.1 t.1⟩) c hP
  exact ⟨γ, γ.2, hγ⟩

theorem density_classes (S : ∀ i, SahLemmaHypotheses (ρ i) H) (hd : Distinct ρ) (hf : FrobeniusFree ρ)
    (h : ∀ i, J i → G → V i) (hh : ∀ i j a b, h i j (a * b) = h i j a + ρ i a (h i j b))
    (hind : ∀ i (c : J i → κ), (∃ v, ∀ g, ∑ j, c j • h i j g = ρ i g v - v) → c = 0)
    (ℓ : ∀ i, K i → V i →ₗ[κ] κ) (hℓ : ∀ i, LinearIndependent κ (ℓ i)) (c : (Σ i, J i × K i) → κ)
    {P : MvPolynomial (Σ i, J i × K i) κ} (hP : P ≠ 0) :
    ∃ γ ∈ H, P.eval (fun s => ℓ s.1 s.2.2 (h s.1 s.2.1 γ) + c s) ≠ 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective _ P
    exact ⟨1, one_mem _, by simpa using hP⟩
  refine density (S i).normal (fun i => (S i).span_eq_top) hd hf h
    (fun i j γ hγ δ _ => (S i).cocycle_mul (hh i j) hγ δ)
    (fun i j g γ hγ => cocycle_conj (hh i j) ((S i).trivial γ hγ) g) (fun i c hc => ?_) ℓ hℓ c hP
  obtain ⟨z, hz, hu⟩ := (S i).central
  exact hind i c (sah_cocycle_eq_coboundary (S i).trivial hz hu (fun a b => by simp [hh, Finset.sum_add_distrib]) hc)

theorem exists_eval_ne_zero (S : ∀ i, SahLemmaHypotheses (ρ i) H) (hd : Distinct ρ) (hf : FrobeniusFree ρ)
    (h : ∀ i, J i → G → V i) (hh : ∀ i j a b, h i j (a * b) = h i j a + ρ i a (h i j b))
    (hind : ∀ i (c : J i → κ), (∃ v, ∀ g, ∑ j, c j • h i j g = ρ i g v - v) → c = 0)
    (ℓ : ∀ i, K i → V i →ₗ[κ] κ) (hℓ : ∀ i, LinearIndependent κ (ℓ i)) (g : G)
    {P : MvPolynomial (Σ i, J i × K i) κ} (hP : P ≠ 0) :
    ∃ γ ∈ H, P.eval (fun s => ℓ s.1 s.2.2 (h s.1 s.2.1 (γ * g))) ≠ 0 := by
  obtain ⟨γ, hγ, e⟩ := density_classes S hd hf h hh hind ℓ hℓ (fun s => ℓ s.1 s.2.2 (h s.1 s.2.1 g)) hP
  exact ⟨γ, hγ, by simpa only [fun i j => (S i).cocycle_mul (hh i j) hγ, map_add] using e⟩

theorem exists_eval_line_ne_zero (S : ∀ i, SahLemmaHypotheses (ρ i) H) (hd : Distinct ρ) (hf : FrobeniusFree ρ)
    (h : ∀ i, J i → G → V i) (hh : ∀ i j a b, h i j (a * b) = h i j a + ρ i a (h i j b))
    (hind : ∀ i (c : J i → κ), (∃ v, ∀ g, ∑ j, c j • h i j g = ρ i g v - v) → c = 0)
    (ℓ : ∀ i, V i →ₗ[κ] κ) (hℓ : ∀ i, ℓ i ≠ 0) (g : G)
    {P : MvPolynomial (Σ i, J i) κ} (hP : P ≠ 0) :
    ∃ γ ∈ H, P.eval (fun s => ℓ s.1 (h s.1 s.2 (γ * g))) ≠ 0 := by
  obtain ⟨γ, hγ, e⟩ := exists_eval_ne_zero (K := fun _ => Unit) S hd hf h hh hind (fun i _ => ℓ i)
    (fun i => linearIndependent_unique_iff.2 (hℓ i)) g (P := P.rename fun s => ⟨s.1, s.2, ()⟩)
    ((map_ne_zero_iff _ (MvPolynomial.rename_injective _
      (Function.LeftInverse.injective (g := fun s => ⟨s.1, s.2.1⟩) fun _ => rfl))).2 hP)
  exact ⟨γ, hγ, by rwa [MvPolynomial.eval_rename] at e⟩

def withConj (ρ : ∀ i, Representation κ G (V i)) (θ : G ≃* G) (i : ι × Bool) :
    Representation κ G (V i.1) := (ρ i.1).comp (cond i.2 θ (MulEquiv.refl G)).toMonoidHom

theorem exists_eval_inert_ne_zero (S : ∀ i, SahLemmaHypotheses (ρ i) H) (θ : G ≃* G) (hθ : ∀ γ, θ γ ∈ H ↔ γ ∈ H)
    (hd : Distinct (withConj ρ θ)) (hf : FrobeniusFree (withConj ρ θ))
    (h : ∀ i, J i → G → V i) (hh : ∀ i j a b, h i j (a * b) = h i j a + ρ i a (h i j b))
    (hind : ∀ i (c : J i → κ), (∃ v, ∀ g, ∑ j, c j • h i j g = ρ i g v - v) → c = 0)
    (ℓ : ∀ i, K i → V i →ₗ[κ] κ) (hℓ : ∀ i, LinearIndependent κ (ℓ i)) (g₂ : G)
    {P : MvPolynomial (Σ i, J i × K i) κ} (hP : P ≠ 0) :
    ∃ γ ∈ H, P.eval (fun s => ℓ s.1 s.2.2 (h s.1 s.2.1 (γ * θ γ * g₂))) ≠ 0 := by
  let t (b : Bool) := cond b θ (MulEquiv.refl G)
  let B : MvPolynomial (Σ i, J i × K i) κ →ₐ[κ] MvPolynomial (Σ i : ι × Bool, J i.1 × K i.1) κ :=
    MvPolynomial.aeval fun s => .X ⟨(s.1, false), s.2⟩ + .X ⟨(s.1, true), s.2⟩
  have hB : (MvPolynomial.aeval fun s : Σ i : ι × Bool, J i.1 × K i.1 =>
      cond s.1.2 0 (.X ⟨s.1.1, s.2⟩)).comp B = .id κ (MvPolynomial (Σ i, J i × K i) κ) :=
    MvPolynomial.algHom_ext fun s => by simp [B]
  obtain ⟨γ, hγ, e⟩ := density_classes (H := H) (J := fun i : ι × Bool => J i.1) (K := fun i => K i.1)
    (fun i => (S i.1).comp (t i.2) (by cases i.2; exacts [fun _ => Iff.rfl, hθ])) hd hf
    (fun i j g => h i.1 j (t i.2 g)) (fun i j a b => by simp [hh])
    (fun i c ⟨v, hv⟩ => hind i.1 c ⟨v, (t i.2).surjective.forall.2 hv⟩) (fun i => ℓ i.1) (fun i => hℓ i.1)
    (fun s => cond s.1.2 (ℓ s.1.1 s.2.2 (h s.1.1 s.2.1 g₂)) 0) (P := B P)
    (fun h0 => hP (by simpa [h0] using congr($hB P).symm))
  refine ⟨γ, hγ, ?_⟩
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply] at e
  simpa [t, mul_assoc, fun i j => (S i).cocycle_mul (hh i j) hγ,
    fun i j => (S i).cocycle_mul (hh i j) ((hθ γ).2 hγ)] using e

end ArtinSoluble.Density
