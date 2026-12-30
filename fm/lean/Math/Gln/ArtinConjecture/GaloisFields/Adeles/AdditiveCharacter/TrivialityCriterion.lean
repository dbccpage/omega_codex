import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.nondeg
variable {K : Type} [Field K] [NumberField K]

theorem inf_norm (w : InfinitePlace K) (a : K) : ‖(algebraMap K (InfiniteAdeleRing K) a) w‖ = w a := by
  simp only [InfiniteAdeleRing.algebraMap_apply, InfinitePlace.Completion.norm_ofCompletion,
    UniformSpace.Completion.norm_coe]
  exact WithAbs.norm_toAbs_eq _ _

theorem inf_nat (w : InfinitePlace K) (n : ℕ) : w (n : K) = n := by
  rw [← InfinitePlace.norm_embedding_eq w, map_natCast, Complex.norm_natCast]

theorem tendsto_mul_cpt {X : Type} [CommRing X] [TopologicalSpace X] [IsTopologicalRing X] {C : Set X}
    (hC : IsCompact C) {β d : ℕ → X} (hβ : Tendsto β atTop (𝓝 0)) (hd : ∀ k, d k ∈ C) :
    Tendsto (fun k => β k * d k) atTop (𝓝 0) := by
  intro U hU
  have h : ∀ᶠ x in 𝓝 (0 : X), ∀ y ∈ C, x * y ∈ U := hC.eventually_forall_of_forall_eventually fun y _ => by
    have t : Tendsto (fun z : X × X => z.1 * z.2) (𝓝 (0, y)) (𝓝 0) := by
      simpa using (continuous_mul.tendsto ((0 : X), y))
    exact t hU
  exact Filter.mem_map.2 ((hβ.eventually h).mono fun k hk => hk _ (hd k))

def mk (x : InfiniteAdeleRing K) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : RamanujanSelberg.Ad K := ((x, y) : InfiniteAdeleRing K × AutomorphicRepresentationsGL.FiniteAdeles₄ K)
@[simp] theorem mk_fst (x : InfiniteAdeleRing K) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : (mk x y).1 = x := rfl
@[simp] theorem mk_snd (x : InfiniteAdeleRing K) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : (mk x y).2 = y := rfl
@[simp] theorem fst_mul (a b : RamanujanSelberg.Ad K) : (a * b).1 = a.1 * b.1 := rfl
@[simp] theorem snd_mul (a b : RamanujanSelberg.Ad K) : (a * b).2 = a.2 * b.2 := rfl
@[simp] theorem fst_sub (a b : RamanujanSelberg.Ad K) : (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem snd_sub (a b : RamanujanSelberg.Ad K) : (a - b).2 = a.2 - b.2 := rfl
@[simp] theorem fst_one : (1 : RamanujanSelberg.Ad K).1 = 1 := rfl
@[simp] theorem snd_one : (1 : RamanujanSelberg.Ad K).2 = 1 := rfl
@[simp] theorem fst_zero : (0 : RamanujanSelberg.Ad K).1 = 0 := rfl
@[simp] theorem snd_zero : (0 : RamanujanSelberg.Ad K).2 = 0 := rfl
@[simp] theorem fst_alg (a : K) : (algebraMap K (RamanujanSelberg.Ad K) a).1 = algebraMap K (InfiniteAdeleRing K) a := rfl
@[simp] theorem snd_alg (a : K) : (algebraMap K (RamanujanSelberg.Ad K) a).2 = algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) a := rfl

theorem ad_ext {a b : RamanujanSelberg.Ad K} (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := Prod.ext h1 h2

theorem ad_tendsto {s : ℕ → RamanujanSelberg.Ad K} (h1 : Tendsto (fun k => (s k).1) atTop (𝓝 0))
    (h2 : Tendsto (fun k => (s k).2) atTop (𝓝 0)) : Tendsto s atTop (𝓝 0) :=
  h1.prodMk_nhds h2

theorem finiteAdele_tendsto_zero_of_forall_tendsto {s : ℕ → AutomorphicRepresentationsGL.FiniteAdeles₄ K} (h1 : ∀ k, s k ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K)
    (h2 : ∀ v, Tendsto (fun k => AutomorphicRepresentationsGL.ev v (s k)) atTop (𝓝 0)) : Tendsto s atTop (𝓝 0) :=
  AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall h1) fun y _ hy => AutomorphicRepresentationsGL.ext_ev fun v => by
    have a := hy.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
    rw [map_zero]
    exact eq_of_nhds_neBot (a.clusterPt.mono (h2 v))

theorem crit (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (hc : Continuous Ψ) (hK : ∀ k : K, Ψ (algebraMap K _ k) = 1)
    (e : RamanujanSelberg.Ad K) (he : ∀ c, Ψ (e * c) = 1) (α : ℕ → K) (h0 : ∀ k, α k ≠ 0)
    (ht : Tendsto (fun k => (1 - e) * algebraMap K (RamanujanSelberg.Ad K) (α k)) atTop (𝓝 0)) (a : RamanujanSelberg.Ad K) : Ψ a = 1 := by
  obtain ⟨C, hC, hDC⟩ := GT.San.D0_compact (K := K)
  choose c hc' using fun k => GT.San.exists_rep (K := K) (algebraMap K (RamanujanSelberg.Ad K) (α k)⁻¹ * a)
  let d := fun k => algebraMap K (RamanujanSelberg.Ad K) (c k) + algebraMap K (RamanujanSelberg.Ad K) (α k)⁻¹ * a
  have key : ∀ k, Ψ ((1 - e) * algebraMap K _ (α k) * d k) = Ψ a := fun k => by
    have h1 : algebraMap K (RamanujanSelberg.Ad K) (α k) * d k = algebraMap K _ (α k * c k) + a := by
      simp only [d, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (h0 k), map_one, one_mul]
    have h2 : (1 - e) * algebraMap K _ (α k) * d k =
        algebraMap K _ (α k * c k) + a + -(e * (algebraMap K _ (α k) * d k)) := by
      rw [← h1]; ring
    rw [h2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hK, ← mul_neg, he, one_mul, mul_one]
  have lim := (hc.tendsto 0).comp (tendsto_mul_cpt hC ht (fun k => hDC (hc' k)))
  have e2 : (Ψ ∘ fun k => (1 - e) * algebraMap K (RamanujanSelberg.Ad K) (α k) * d k) = fun _ => Ψ a := funext key
  rw [e2, AddChar.map_zero_eq_one] at lim
  exact tendsto_const_nhds_iff.1 lim

end ArtinGaloisProofs.nondeg
