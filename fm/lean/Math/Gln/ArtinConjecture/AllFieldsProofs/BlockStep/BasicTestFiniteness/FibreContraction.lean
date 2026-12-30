import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.BasicTestFiniteness

theorem pow_eq_zero_of_smul {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] (I : Ideal R) (ν : Module.End R Q)
    (h : ∀ q, ν q ∈ (I • ⊤ : Submodule R Q)) (N : ℕ) (hN : I ^ N = ⊥) : ν ^ N = 0 := by
  have key (i : ℕ) (q : Q) : (ν ^ i) q ∈ (I ^ i • ⊤ : Submodule R Q) := by
    induction i generalizing q with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' ν i, Module.End.mul_apply, pow_succ I i, mul_smul]
      exact Submodule.smul_induction_on (ih q) (fun r hr y _ => by rw [map_smul]; exact Submodule.smul_mem_smul hr (h y))
        fun _ _ u v => by rw [map_add]; exact add_mem u v
  ext q
  simpa [hN] using key N q

theorem exists_contraction_of_nil {R P Q T : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup T] [Module R T] (d' : P →ₗ[R] Q) (d : Q →ₗ[R] T) (dd : d ∘ₗ d' = 0) (s : Q →ₗ[R] P) (t : T →ₗ[R] Q)
    (N : ℕ) (nil : (1 - (d' ∘ₗ s + t ∘ₗ d) : Module.End R Q) ^ N = 0) :
    ∃ (a : Q →ₗ[R] P) (b : T →ₗ[R] Q), d' ∘ₗ a + b ∘ₗ d = LinearMap.id := by
  set u : Module.End R Q := d' ∘ₗ s + t ∘ₗ d
  set w : Module.End R Q := ∑ i ∈ Finset.range N, (1 - u) ^ i
  set wT : Module.End R T := ∑ i ∈ Finset.range N, (1 - d ∘ₗ t) ^ i
  have comm1 : d ∘ₗ (1 - u) = (1 - d ∘ₗ t) ∘ₗ d := by
    apply LinearMap.ext; intro q
    have : d (d' (s q)) = 0 := LinearMap.congr_fun dd (s q)
    simp [u, this]
  have comm (i : ℕ) : d ∘ₗ ((1 - u) ^ i) = ((1 - d ∘ₗ t) ^ i) ∘ₗ d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, pow_succ]
      change d ∘ₗ (((1 - u) ^ i) ∘ₗ (1 - u)) = (((1 - d ∘ₗ t) ^ i) ∘ₗ (1 - d ∘ₗ t)) ∘ₗ d
      rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, comm1, LinearMap.comp_assoc]
  have cw : d ∘ₗ w = wT ∘ₗ d := by
    ext q
    simp only [LinearMap.comp_apply, w, wT, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simpa using LinearMap.congr_fun (comm i) q
  refine ⟨s ∘ₗ w, t ∘ₗ wT, ?_⟩
  have g : u * w = 1 := by
    have := mul_neg_geom_sum (1 - u) N
    rw [nil, sub_zero, sub_sub_cancel] at this
    exact this
  rw [LinearMap.comp_assoc, ← cw, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.add_comp]
  exact g

theorem exists_split_of_exact {k U V W : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : U →ₗ[k] V) (g : V →ₗ[k] W) (gf : ∀ u, g (f u) = 0)
    (ex : ∀ v, g v = 0 → ∃ u, f u = v) : ∃ (s : V →ₗ[k] U) (t : W →ₗ[k] V), f ∘ₗ s + t ∘ₗ g = LinearMap.id := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  have inj : LinearMap.ker (g ∘ₗ C.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have m : (c : V) ∈ LinearMap.ker g ⊓ C := ⟨hc, c.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at m
    exact Subtype.ext m
  obtain ⟨t₀, ht₀⟩ := (g ∘ₗ C.subtype).exists_leftInverse_of_injective inj
  let fK : U →ₗ[k] LinearMap.ker g := f.codRestrict (LinearMap.ker g) gf
  have su : LinearMap.range fK = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨u, hu⟩ := ex v v.2
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨σ, hσ⟩ := fK.exists_rightInverse_of_surjective su
  let e := (Submodule.prodEquivOfIsCompl (LinearMap.ker g) C hC).symm
  have sum (v : V) : ((e v).1 : V) + ((e v).2 : V) = v := by
    rw [← Submodule.coe_prodEquivOfIsCompl' (LinearMap.ker g) C hC (e v)]
    exact (Submodule.prodEquivOfIsCompl (LinearMap.ker g) C hC).apply_symm_apply v
  refine ⟨σ ∘ₗ LinearMap.fst k _ _ ∘ₗ e.toLinearMap, C.subtype ∘ₗ t₀, ?_⟩
  ext v
  have e1 : f (σ (e v).1) = ((e v).1 : V) := congrArg Subtype.val (LinearMap.congr_fun hσ _)
  have e2 : g v = (g ∘ₗ C.subtype) (e v).2 := by
    conv_lhs => rw [← sum v]
    simp
  have e3 : t₀ (g v) = (e v).2 := by
    rw [e2]; exact LinearMap.congr_fun ht₀ _
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, LinearMap.fst_apply,
    Submodule.subtype_apply]
  rw [e1, e3]
  exact sum v

end ArtinAllFieldsProofs.BasicTestFiniteness
