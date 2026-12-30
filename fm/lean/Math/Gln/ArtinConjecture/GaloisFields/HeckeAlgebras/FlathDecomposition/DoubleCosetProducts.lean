import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.FlathSmoothSpan
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalHeckeOperator
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeLocalProducts

section abs
variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ G E) {ι : Type} {H : ι → Type} [∀ w, Group (H w)] (j : ∀ w, H w →* G)
  (U : ∀ w, Subgroup (H w))

def prodL (l : List (Σ w, H w)) : G := (l.map fun p => j p.1 p.2).prod

theorem dbl_apply {w : ι} (t : H w) (hf : (MulAction.orbit (U w) (t : H w ⧸ U w)).Finite) (v : E) :
    ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t) v = ∑ h ∈ hf.toFinset, ρ (j w (Quotient.out h)) v := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Representation.asAlgebraHom_single, one_smul]

theorem out_mem {w : ι} (t : H w) (h : H w ⧸ U w) (hh : h ∈ MulAction.orbit (U w) (t : H w ⧸ U w)) :
    ∃ u ∈ U w, ∃ u' ∈ U w, Quotient.out h = u * t * u' := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := hh
  refine ⟨u, hu, (u * t)⁻¹ * Quotient.out ((⟨u, hu⟩ : U w) • (t : H w ⧸ U w)), ?_, by group⟩
  apply QuotientGroup.eq.1
  rw [QuotientGroup.out_eq']
  rfl

end abs
section abs2
variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ G E) {ι : Type} {H : ι → Type} [∀ w, Group (H w)] (j : ∀ w, H w →* G)
  (U : ∀ w, Subgroup (H w))

theorem inner_fix (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {g : G} {z : E} (hz : ρ g z = z) (y : E) :
    ⟪z, ρ g y⟫_ℂ = ⟪z, y⟫_ℂ := by
  conv_lhs => rw [← hz]
  exact hu g z y

theorem term_eq (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {w : ι} (t : H w) {z v : E}
    (hz : ∀ u ∈ U w, ρ (j w u) z = z) (hv : ∀ u ∈ U w, ρ (j w u) v = v) (h : H w ⧸ U w)
    (hh : h ∈ MulAction.orbit (U w) (t : H w ⧸ U w)) :
    ⟪z, ρ (j w (Quotient.out h)) v⟫_ℂ = ⟪z, ρ (j w t) v⟫_ℂ := by
  obtain ⟨u, hu1, u', hu', e⟩ := out_mem U t h hh
  rw [e, map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv u' hu',
    inner_fix ρ hu (hz u hu1)]

theorem card_eq (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {w : ι} (t : H w)
    (hf : (MulAction.orbit (U w) (t : H w ⧸ U w)).Finite) {z v : E}
    (hz : ∀ u ∈ U w, ρ (j w u) z = z) (hv : ∀ u ∈ U w, ρ (j w u) v = v) :
    ⟪z, ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t) v⟫_ℂ = (hf.toFinset.card : ℂ) * ⟪z, ρ (j w t) v⟫_ℂ := by
  rw [dbl_apply ρ j U t hf, inner_sum,
    Finset.sum_congr rfl (fun h hh => term_eq ρ j U hu t hz hv h (hf.mem_toFinset.1 hh)), Finset.sum_const,
    nsmul_eq_mul]

theorem dbl_comm {w : ι} (t : H w) (hf : (MulAction.orbit (U w) (t : H w ⧸ U w)).Finite) {g : G}
    (hc : ∀ h, Commute (j w h) g) (x : E) :
    ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t) (ρ g x) = ρ g (ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t) x) := by
  rw [dbl_apply ρ j U t hf, dbl_apply ρ j U t hf, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Module.End.mul_apply, ← map_mul, (hc _).eq, map_mul, Module.End.mul_apply]

theorem main (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (K : Subgroup G) (P Q : Submodule ℂ E)
    [FiniteDimensional ℂ P]
    (hPK : ∀ x ∈ P, ∀ k ∈ K, ρ k x = x) (hPQ : P ≤ Q) (hQP : ∀ v ∈ Q, (∀ k ∈ K, ρ k v = v) → v ∈ P)
    (hQs : ∀ g, ∀ x ∈ Q, ρ g x ∈ Q)
    (hirr : ∀ W ≤ Q, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = Q)
    (hUK : ∀ w, ∀ u ∈ U w, j w u ∈ K)
    (hcomm : ∀ w w', w ≠ w' → ∀ a b, Commute (j w a) (j w' b))
    (hfin : ∀ w (t : H w), (MulAction.orbit (U w) (t : H w ⧸ U w)).Finite)
    (hfac : ∀ k ∈ K, ∀ w, ∃ u ∈ U w, k * (j w u)⁻¹ ∈ K ∧ ∀ h, Commute (k * (j w u)⁻¹) (j w h))
    (hdec : ∀ g, ∃ l : List (Σ w, H w), l.Pairwise (fun p q => p.1 ≠ q.1) ∧ ∃ k ∈ K, g = prodL j l * k)
    (L : Submodule ℂ P)
    (hL : ∀ w (t : H w), ∀ z ∈ L, ∀ z' : P, (z' : E) = ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t) z → z' ∈ L) :
    L = ⊥ ∨ L = ⊤ := by
  have dbl_mem : ∀ w (t : H w), ∀ x ∈ P, ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) t) x ∈ P := by
    intro w t x hx
    apply hQP
    · rw [dbl_apply ρ j U t (hfin w t)]
      exact Submodule.sum_mem _ fun h _ => hQs _ _ (hPQ hx)
    · intro k hk
      obtain ⟨u, hu1, hk', hc⟩ := hfac k hk w
      have e : k = (k * (j w u)⁻¹) * j w u := by group
      rw [e, map_mul, Module.End.mul_apply, dbl_apply ρ j U t (hfin w t)]
      have := ArtinGaloisProofs.FlathFixedSpaces.orbit_sum_fixed (ρ.comp (j w)) (U w) t (hfin w t) x
        (fun k hk => hPK x hx _ (hUK w k hk)) u hu1
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Module.End.mul_apply, ← map_mul, (hc _).eq, map_mul, Module.End.mul_apply, hPK x hx _ hk']
  by_cases hL0 : L = ⊥
  · exact Or.inl hL0
  right
  obtain ⟨x0, hx0L, hx0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  rw [eq_top_iff]
  intro y _
  set L' : Submodule ℂ E := L.map P.subtype with hL'
  have hL'P : ∀ x ∈ L', x ∈ P := by
    intro x hx
    obtain ⟨x1, -, rfl⟩ := Submodule.mem_map.1 hx
    exact x1.2
  obtain ⟨a, ha, z, hz, hyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := L') (y : E)
  have hzP : z ∈ P := by
    have e : z = (y : E) - a := by rw [hyz]; abel
    rw [e]
    exact sub_mem y.2 (hL'P a ha)
  have hz0 : ∀ x ∈ L', ⟪z, x⟫_ℂ = 0 := fun x hx => Submodule.inner_left_of_mem_orthogonal hx hz
  have claim : ∀ l : List (Σ w, H w), l.Pairwise (fun p q => p.1 ≠ q.1) → ∀ x ∈ L',
      ⟪z, ρ (prodL j l) x⟫_ℂ = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ x hx
      simp only [prodL, List.map_nil, List.prod_nil, map_one, Module.End.one_apply]
      exact hz0 x hx
    | cons p l ih =>
      intro hp x hx
      rw [List.pairwise_cons] at hp
      obtain ⟨w, a'⟩ := p
      have hcl : ∀ h : H w, Commute (j w h) (prodL j l) := fun h => Commute.list_prod_right _ _ (by
        intro b hb
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        exact hcomm w q.1 (hp.1 q hq) h q.2)
      have hxP := hL'P x hx
      have hv : ∀ u ∈ U w, ρ (j w u) (ρ (prodL j l) x) = ρ (prodL j l) x := by
        intro u hu1
        rw [← Module.End.mul_apply, ← map_mul, (hcl u).eq, map_mul, Module.End.mul_apply,
          hPK _ hxP _ (hUK w u hu1)]
      have hzU : ∀ u ∈ U w, ρ (j w u) z = z := fun u hu1 => hPK z hzP _ (hUK w u hu1)
      have key := card_eq ρ j U hu a' (hfin w a') hzU hv
      rw [dbl_comm ρ j U a' (hfin w a') hcl] at key
      have h3 : ρ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (j w) (U w) a') x ∈ L' := by
        obtain ⟨x1, hx1, rfl⟩ := Submodule.mem_map.1 hx
        have hm := dbl_mem w a' x1 x1.2
        exact Submodule.mem_map.2 ⟨⟨_, hm⟩, hL w a' x1 hx1 ⟨_, hm⟩ rfl, rfl⟩
      rw [ih hp.2 _ h3] at key
      have hc0 : ((hfin w a').toFinset.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
        ⟨(a' : H w ⧸ U w), (hfin w a').mem_toFinset.2 (MulAction.mem_orbit_self _)⟩)
      have e : prodL j (⟨w, a'⟩ :: l) = j w a' * prodL j l := by simp [prodL]
      rw [e, map_mul, Module.End.mul_apply]
      exact (mul_eq_zero.1 key.symm).resolve_left hc0
  let W : Submodule ℂ E := Submodule.span ℂ {v | ∃ g, ∃ x ∈ L', v = ρ g x}
  have hWQ : W ≤ Q := Submodule.span_le.2 (by
    rintro _ ⟨g, x, hx, rfl⟩
    exact hQs g x (hPQ (hL'P x hx)))
  have hWs : ∀ g, ∀ x ∈ W, ρ g x ∈ W := by
    intro g x hx
    have : W.map (ρ g) ≤ W := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨g', x', hx', rfl⟩, rfl⟩
      exact ⟨g * g', x', hx', by rw [map_mul, Module.End.mul_apply]⟩
    exact this (Submodule.mem_map_of_mem hx)
  have hW0 : W ≠ ⊥ := by
    intro h0
    have hm : ((x0 : P) : E) ∈ W := Submodule.subset_span ⟨1, (x0 : E), Submodule.mem_map_of_mem hx0L, by simp⟩
    rw [h0, Submodule.mem_bot] at hm
    exact hx0ne (Subtype.ext hm)
  have hWQ' := (hirr W hWQ hWs).resolve_left hW0
  have hzW : W ≤ (ℂ ∙ z)ᗮ := Submodule.span_le.2 (by
    rintro _ ⟨g, x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨l, hl, k, hk, rfl⟩ := hdec g
    rw [map_mul, Module.End.mul_apply, hPK x (hL'P x hx) k hk]
    exact claim l hl x hx)
  have hzz : z ∈ (ℂ ∙ z)ᗮ := hzW (hWQ' ▸ hPQ hzP)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hzz
  obtain ⟨a0, ha0, rfl⟩ := Submodule.mem_map.1 ha
  have : y = a0 := Subtype.ext (by rw [hyz, hzz, add_zero]; rfl)
  rw [this]
  exact ha0

end abs2
end ArtinGaloisProofs.HeckeLocalProducts
