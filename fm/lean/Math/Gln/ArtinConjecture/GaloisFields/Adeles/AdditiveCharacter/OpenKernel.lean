import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.ArchimedeanApproximation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterLocal
variable {k : Type} [Field k] [NumberField k] {ψ : AddChar (AdeleRing (𝓞 k) k) Circle}

theorem ev_single [DecidableEq (AdelicSymplecticBasics.Pl k)] (v u : AdelicSymplecticBasics.Pl k) (y : v.adicCompletion k) :
    AutomorphicRepresentationsGL.ev u (RestrictedProduct.single (fun w : AdelicSymplecticBasics.Pl k => w.adicCompletionIntegers k) v y) =
      Pi.single (M := fun w : AdelicSymplecticBasics.Pl k => w.adicCompletion k) v y u := rfl

def mk (y : InfiniteAdeleRing k) (e : FiniteAdeleRing (𝓞 k) k) : AdeleRing (𝓞 k) k := (y, e)
theorem mk_add (y y' : InfiniteAdeleRing k) (e e' : FiniteAdeleRing (𝓞 k) k) :
    mk y e + mk y' e' = mk (y + y') (e + e') := rfl
theorem mk_zero : mk (0 : InfiniteAdeleRing k) (0 : FiniteAdeleRing (𝓞 k) k) = 0 := rfl
theorem mk_nsmul (n : ℕ) (y : InfiniteAdeleRing k) (e : FiniteAdeleRing (𝓞 k) k) : n • mk y e = mk (n • y) (n • e) := by
  induction n with
  | zero => simp only [zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, ih, mk_add, succ_nsmul, succ_nsmul]
theorem mk_alg (a : k) : algebraMap k (AdeleRing (𝓞 k) k) a =
    mk (algebraMap k (InfiniteAdeleRing k) a) (algebraMap k (FiniteAdeleRing (𝓞 k) k) a) := rfl
theorem mk_eta (x : AdeleRing (𝓞 k) k) : mk x.1 x.2 = x := rfl

theorem split (y : InfiniteAdeleRing k) (e : FiniteAdeleRing (𝓞 k) k) : ψ (mk y e) = ψ (mk y 0) * ψ (mk 0 e) := by
  rw [← AddChar.map_add_eq_mul, mk_add, add_zero, zero_add]

theorem circ_cont : Continuous (fun z : Circle => (z : ℂ)) := by
  fun_prop

theorem triv_of_pow (x : AdeleRing (𝓞 k) k) (h : ∀ n : ℕ, ‖((ψ (n • x) : Circle) : ℂ) - 1‖ < 1) : ψ x = 1 := by
  have := AdelicSymplecticBasics.no_small (z := ((ψ x : Circle) : ℂ)) (Circle.norm_coe _) fun n => by
    have := h n
    rwa [AddChar.map_nsmul_eq_pow, Circle.coe_pow] at this
  exact Circle.coe_eq_one.1 this

theorem nsmul_le {v : AdelicSymplecticBasics.Pl k} {y : v.adicCompletion k} {r : ℝ} (hr : 0 ≤ r) (h : ‖y‖ ≤ r) (n : ℕ) :
    ‖n • y‖ ≤ r := by
  induction n with
  | zero => simpa using hr
  | succ n ih => rw [succ_nsmul]; exact SymplecticTransfer.norm_add_le_of_le_local ih h

theorem exists_c (hc : Continuous ψ) : ∃ c : ℕ, c ≠ 0 ∧ ∀ e : AutomorphicRepresentationsGL.FiniteAdeles₄ k,
    (∀ u, ‖AutomorphicRepresentationsGL.ev u e‖ ≤ ‖AdelicSymplecticBasics.toV u (c : k)‖) → ψ (mk 0 e) = 1 := by
  have hm : Continuous fun e : AutomorphicRepresentationsGL.FiniteAdeles₄ k => mk (0 : InfiniteAdeleRing k) e :=
    show Continuous fun e : AutomorphicRepresentationsGL.FiniteAdeles₄ k => (((0 : InfiniteAdeleRing k), e) : InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k) from
      continuous_const.prodMk continuous_id
  have hcont : Continuous fun e : AutomorphicRepresentationsGL.FiniteAdeles₄ k => ‖((ψ (mk 0 e) : Circle) : ℂ) - 1‖ :=
    ((circ_cont.comp (hc.comp hm)).sub continuous_const).norm
  have hN : {e : AutomorphicRepresentationsGL.FiniteAdeles₄ k | ‖((ψ (mk 0 e) : Circle) : ℂ) - 1‖ < 1} ∈ 𝓝 0 := by
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    simp [mk_zero]
  obtain ⟨c, c0, hcN⟩ := QuaternionJacquetLanglands.QuaternionWeakApproximation.nb0 hN
  refine ⟨c, c0, fun e he => triv_of_pow _ fun n => ?_⟩
  rw [mk_nsmul, smul_zero]
  exact hcN (n • e) fun u => by rw [map_nsmul]; exact nsmul_le (norm_nonneg _) (he u) n

theorem key (hc : Continuous ψ) (hk : ∀ a : k, ψ (algebraMap k (AdeleRing (𝓞 k) k) a) = 1)
    (H : ∀ δ > (0 : ℝ), ∃ α : k, α ≠ 0 ∧ (∀ w : InfinitePlace k, w α < δ) ∧
      ∀ s : 𝓞 k, ψ (mk 0 (algebraMap k (FiniteAdeleRing (𝓞 k) k) (α * s))) = 1) : ψ = 1 := by
  have halg : ∀ a : k, ψ (mk (algebraMap k (InfiniteAdeleRing k) a) 0) *
      ψ (mk 0 (algebraMap k (FiniteAdeleRing (𝓞 k) k) a)) = 1 := fun a => by
    rw [← split, ← mk_alg, hk]
  have hinf : ∀ y : InfiniteAdeleRing k, ψ (mk y 0) = 1 := by
    have hm : Continuous fun y : InfiniteAdeleRing k => mk y (0 : FiniteAdeleRing (𝓞 k) k) :=
      show Continuous fun y => ((y, (0 : FiniteAdeleRing (𝓞 k) k)) : InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k) from
        continuous_id.prodMk continuous_const
    have hD : IsClosed {y : InfiniteAdeleRing k | ψ (mk y 0) = 1} := isClosed_eq (hc.comp hm) continuous_const
    obtain ⟨C, hC, hcov⟩ := coverI (k := k)
    intro y
    have hy : y ∈ closure {y : InfiniteAdeleRing k | ψ (mk y 0) = 1} := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨δ, hδ, hbox⟩ := box hU
      obtain ⟨α, α0, hα, hαs⟩ := H (δ / (C + 1)) (by positivity)
      let z : InfiniteAdeleRing k := fun w => y w * (algebraMap k (InfiniteAdeleRing k) α w)⁻¹
      obtain ⟨s, hs⟩ := hcov z
      refine ⟨algebraMap k (InfiniteAdeleRing k) (α * s), hbox _ fun w => ?_, ?_⟩
      · have hαw : algebraMap k (InfiniteAdeleRing k) α w ≠ 0 := by
          rw [← norm_pos_iff, norm_alg]; exact InfinitePlace.pos_iff.2 α0
        have e : algebraMap k (InfiniteAdeleRing k) (α * s) w - y w =
            algebraMap k (InfiniteAdeleRing k) α w * (algebraMap k (InfiniteAdeleRing k) (s : k) w - z w) := by
          rw [map_mul]
          show algebraMap k (InfiniteAdeleRing k) α w * algebraMap k (InfiniteAdeleRing k) (s : k) w - y w = _
          simp only [z]
          field_simp
        rw [e, norm_mul, norm_alg, norm_sub_rev]
        calc w α * ‖z w - algebraMap k (InfiniteAdeleRing k) (s : k) w‖ ≤ δ / (C + 1) * C :=
              mul_le_mul (hα w).le (hs w) (norm_nonneg _) (by positivity)
          _ < δ := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      · show ψ (mk (algebraMap k (InfiniteAdeleRing k) (α * s)) 0) = 1
        have := halg (α * s)
        rwa [hαs s, mul_one] at this
    exact hD.closure_subset hy
  have hfin : ∀ e : FiniteAdeleRing (𝓞 k) k, ψ (mk 0 e) = 1 := by
    obtain ⟨c, c0, hc'⟩ := exists_c hc
    intro e
    have hn : ∀ u : AdelicSymplecticBasics.Pl k, 0 < ‖AdelicSymplecticBasics.toV u (c : k)‖ := fun u =>
      norm_pos_iff.2 ((map_ne_zero _).2 (by exact_mod_cast c0))
    let ci : AutomorphicRepresentationsGL.FiniteAdeles₄ k := algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) (c : k)⁻¹
    have ho : IsOpen {f : AutomorphicRepresentationsGL.FiniteAdeles₄ k | ci * (e - f) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k} :=
      AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_const.sub continuous_id))
    obtain ⟨β, hβ⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open ho ⟨e, by simp [zero_mem]⟩
    have hm' : ∀ u, ‖AutomorphicRepresentationsGL.ev u (e - algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) β)‖ ≤ ‖AdelicSymplecticBasics.toV u (c : k)‖ := fun u => by
      have := (AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 hβ) u
      rwa [map_mul, AutomorphicRepresentationsGL.ev_alg, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ (hn u), mul_one] at this
    have h1 := hc' _ hm'
    have h2 := halg β
    rw [hinf, one_mul] at h2
    have : mk (0 : InfiniteAdeleRing k) e = mk 0 (e - algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) β) + mk 0 (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) β) := by
      rw [mk_add, add_zero, sub_add_cancel]
    rw [this, AddChar.map_add_eq_mul, h1, h2, one_mul]
  refine DFunLike.ext _ _ fun x => ?_
  rw [← mk_eta x, split, hinf, hfin, one_mul, AddChar.one_apply]

end ArtinGaloisProofs.AdditiveCharacterLocal
