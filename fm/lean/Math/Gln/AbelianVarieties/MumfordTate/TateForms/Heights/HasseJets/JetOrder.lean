import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.Defs

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU

theorem coeff_mul_eq_zero_of_degree_lt_add {V R : Type} [CommRing R] (m n : ℕ) (a b : MvPolynomial V R)
    (ha : ∀ α : V →₀ ℕ, α.degree < m → a.coeff α = 0)
    (hb : ∀ α : V →₀ ℕ, α.degree < n → b.coeff α = 0) :
    ∀ α : V →₀ ℕ, α.degree < m + n → (a * b).coeff α = 0 := by
  classical
  intro α hα
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  replace hp : p.1 + p.2 = α := by simpa using hp
  have h5 := map_add (Finsupp.degree (R := ℕ) (σ := V)) p.1 p.2
  rw [hp] at h5
  by_cases h1 : p.1.degree < m
  · rw [ha _ h1, zero_mul]
  · rw [hb p.2 (by omega), mul_zero]

def jetOrderIdeal (V R : Type) [CommRing R] (i : ℕ) : Ideal (MvPolynomial V R) where
  carrier := {h | ∀ α : V →₀ ℕ, α.degree < i → h.coeff α = 0}
  add_mem' := by
    intro a b ha hb α hα
    simp [ha α hα, hb α hα]
  zero_mem' := fun α _ => by simp
  smul_mem' := by
    intro c h hh α hα
    have := coeff_mul_eq_zero_of_degree_lt_add 0 i c h (fun β hβ => absurd hβ (Nat.not_lt_zero _)) hh α (by omega)
    simpa [smul_eq_mul] using this

theorem mem_jetOrderIdeal_iff {V R : Type} [CommRing R] (i : ℕ) (h : MvPolynomial V R) :
    h ∈ jetOrderIdeal V R i ↔ ∀ α : V →₀ ℕ, α.degree < i → h.coeff α = 0 := Iff.rfl

theorem ker_constantCoeff_pow_jetOrder (V R : Type) [CommRing R] (i : ℕ) :
    RingHom.ker (constantCoeff (σ := V) (R := R)) ^ i ≤ jetOrderIdeal V R i := by
  induction i with
  | zero => intro h _; exact (mem_jetOrderIdeal_iff 0 h).2 fun α hα => absurd hα (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    refine (mem_jetOrderIdeal_iff _ _).2 (coeff_mul_eq_zero_of_degree_lt_add n 1 a b ((mem_jetOrderIdeal_iff _ _).1 (ih ha)) ?_)
    intro β hβ
    have : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
    subst this
    have hb' := RingHom.mem_ker.1 hb
    exact hb'

theorem map_intCast_mem_ker_aeval_pow_jet : ∀ (V K S : Type) [CommRing K] [CommRing S] [Algebra K S] (w : V → S) (i : ℕ) (g : MvPolynomial V ℤ),
    map (Int.castRingHom K) g ∈ RingHom.ker (aeval (R := K) w).toRingHom ^ i → Van w i g := by
  intro V K S _ _ _ w i g hg α hα
  let Ψ : MvPolynomial V K →ₐ[K] MvPolynomial V S := aeval (fun u => C (w u) + X u)
  have hc : (constantCoeff : MvPolynomial V S →+* S).comp Ψ.toRingHom = (aeval (R := K) w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Ψ, MvPolynomial.algebraMap_apply]
    · intro u; simp [Ψ]
  have hker : Ideal.map Ψ.toRingHom (RingHom.ker (aeval (R := K) w).toRingHom) ≤
      RingHom.ker (constantCoeff (σ := V) (R := S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro h hh
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hc]
    exact RingHom.mem_ker.1 hh
  have hmem : Ψ.toRingHom (map (Int.castRingHom K) g) ∈ jetOrderIdeal V S i := by
    apply ker_constantCoeff_pow_jetOrder V S i
    have := Ideal.mem_map_of_mem Ψ.toRingHom hg
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hker i this
  have e : Ψ.toRingHom.comp (map (Int.castRingHom K)) =
      (map (aeval (R := ℤ) w).toRingHom).comp
        (aeval (R := ℤ) (fun u => (C (X u) + X u : MvPolynomial V (MvPolynomial V ℤ)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Ψ]
    · intro u; simp [Ψ]
  have h2 := (mem_jetOrderIdeal_iff _ _).1 hmem α hα
  rw [← RingHom.comp_apply, e, RingHom.comp_apply, coeff_map] at h2
  exact h2

theorem sub_hasseDeriv_taylor_sum_mem_pow : ∀ (V A : Type) [Fintype V] [DecidableEq V] [CommRing A] (𝔪 : Ideal A) (x y : V → A) (i : ℕ) (g : MvPolynomial V ℤ), (∀ u, x u - y u ∈ 𝔪) →
    aeval x g - ∑ α : V → Fin i, (if ∑ u, (α u : ℕ) < i then aeval y (hd (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)) g) * ∏ u, (x u - y u) ^ (α u : ℕ) else 0) ∈ 𝔪 ^ i := by
  intro V A _ _ _ 𝔪 x y i g hxy
  classical
  set G := aeval (R := ℤ) (fun u => (C (X u) + X u : MvPolynomial V (MvPolynomial V ℤ))) g with hG
  set t : (V →₀ ℕ) → A := fun d => aeval y (G.coeff d) * ∏ u, (x u - y u) ^ d u with ht
  have h1 : aeval x g = eval₂ (aeval y).toRingHom (fun u => x u - y u) G := by
    have e : (aeval (R := ℤ) x).toRingHom = (eval₂Hom (aeval (R := ℤ) y).toRingHom (fun u => x u - y u)).comp
        (aeval (R := ℤ) (fun u => (C (X u) + X u : MvPolynomial V (MvPolynomial V ℤ)))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro u; simp
    exact RingHom.congr_fun e g
  have h2 : eval₂ (aeval y).toRingHom (fun u => x u - y u) G = ∑ d ∈ G.support, t d := by
    rw [eval₂_eq']; rfl
  let F : (V → Fin i) → (V →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)
  have hF : Function.Injective F := by
    intro a b hab
    funext u
    have := congrArg (fun d : V →₀ ℕ => d u) hab
    simp [F] at this
    exact Fin.ext this
  let U := (Finset.univ : Finset (V → Fin i)).image F
  have h3 : ∑ α : V → Fin i, (if ∑ u, (α u : ℕ) < i then aeval y (hd (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)) g) * ∏ u, (x u - y u) ^ (α u : ℕ) else 0)
      = ∑ d ∈ U.filter (fun d => d.degree < i), t d := by
    rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h => hF h)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [F, t, hd, G, Finsupp.degree_eq_sum]
  have h4 : aeval x g = ∑ d ∈ U.filter (fun d => d.degree < i), t d +
      ∑ d ∈ (G.support ∪ U).filter (fun d => ¬ d.degree < i), t d := by
    rw [h1, h2, Finset.sum_subset (Finset.subset_union_left) ?_,
      ← Finset.sum_filter_add_sum_filter_not _ (fun d => d.degree < i)]
    · congr 1
      refine (Finset.sum_subset ?_ ?_).symm
      · intro d hd
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨Finset.mem_union_right _ hd.1, hd.2⟩
      · intro d hd hdU
        exfalso
        rw [Finset.mem_filter] at hd
        apply hdU
        rw [Finset.mem_filter]
        refine ⟨?_, hd.2⟩
        rw [Finset.mem_image]
        refine ⟨fun u => ⟨d u, lt_of_le_of_lt (Finsupp.le_degree u d) hd.2⟩, Finset.mem_univ _, ?_⟩
        ext u
        simp [F]
    · intro d _ hd
      simp [t, notMem_support_iff.1 hd]
  rw [h3, h4, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hdeg := (Finset.mem_filter.1 hd).2
  refine Ideal.mul_mem_left _ _ ?_
  have hp : ∏ u, (x u - y u) ^ d u ∈ ∏ u : V, 𝔪 ^ d u :=
    Ideal.prod_mem_prod fun u _ => Ideal.pow_mem_pow (hxy u) _
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at hp
  exact Ideal.pow_le_pow_right (not_lt.1 hdeg) hp

theorem jetProperty_holds : JetProperty := by
  unfold JetProperty
  exact ⟨map_intCast_mem_ker_aeval_pow_jet, sub_hasseDeriv_taylor_sum_mem_pow⟩

end MumfordTateTateForms.LU
