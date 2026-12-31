import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.IntegerAction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.AffineCharts
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.TorsionPointNorm
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ}

theorem IsConn.congr (hL : X.IsLevel L) (c : Chart X.ι L) {x y : n → k} (h : X.IsConn L (y - x)) (hx : emb X.Φ x ∈ c.tube) :
    emb X.Φ y ∈ c.tube ∧ ∀ G, c.IsFn G → ‖X.ι (G (emb X.Φ y) - G (emb X.Φ x))‖ < 1 := by
  have := Classical.decEq n
  have := ResidueDiscFormalGroup.gd X hL.lat hL.tors
  have h := (ResidueDiscFormalGroup.conn_iff X hL).2 h
  exact ⟨by simpa using ResidueDiscFormalGroup.add_tube hx h, fun G f => by simpa using ResidueDiscFormalGroup.fn_close f hx h⟩

theorem exists_chart (hL : X.IsLevel L) (A B : Finset (n → k)) (S : Finset (n × X.Φ → ℂ))
    (hA : ∀ a ∈ A, ∀ b ∈ B, ¬ X.IsConn L (a - b)) (hS : ∀ z ∈ S, ∀ b ∈ B, z - emb X.Φ b ∉ L) :
    ∃ c : Chart X.ι L, (∀ a ∈ A, emb X.Φ a ∈ c.tube) ∧ (∀ z ∈ S, z ∈ c.gen) ∧ ∀ b ∈ B, emb X.Φ b ∉ c.gen := by
  have := Classical.decEq n
  have := ResidueDiscFormalGroup.gd X hL.lat hL.tors
  have := ResidueDiscFormalGroup.exists_avoid (ι := X.ι) (L := L) (A.image (emb X.Φ)) (B.image (emb X.Φ)) S (by simp [hL.tors, M])
  simp only [Finset.forall_mem_image, ← map_sub, ResidueDiscFormalGroup.conn_iff X hL] at this
  exact this hA hS

structure Params where
  c : Chart X.ι (stdLat X.Φ Unit)
  zero_mem : 0 ∈ c.tube
  t : X.Φ → (Unit × X.Φ → ℂ) → ℂ
  isFn : ∀ σ, c.IsFn (t σ)
  zeros : ∀ z ∈ c.gen, (∀ σ, t σ z = 0) ↔ z ∈ stdLat X.Φ Unit
  disc : ∀ x, emb X.Φ x ∈ c.tube → ((∀ σ, ‖X.ι (t σ (emb X.Φ x))‖ < 1) ↔ X.IsConn (stdLat X.Φ Unit) x)
  onto : ∀ u : X.Φ → ℂ, (∀ σ, ‖X.ι (u σ)‖ < 1) → ∃ z ∈ c.gen, ∀ σ, t σ z = u σ
  ω : X.Φ → ℂ
  ω_ne : ∀ σ, ω σ ≠ 0
  deriv : ∀ σ v, fderiv ℂ (t σ) 0 v = ω σ * v ((), σ)
  span : ∀ (n : Type) [Fintype n] (c' : Chart X.ι (stdLat X.Φ n)), (∀ z ∈ c'.gen, ∀ i, (fun a => z (i, a.2)) ∈ c.gen) →
    (∀ z ∈ c'.tube, ∀ i, (fun a => z (i, a.2)) ∈ c.tube) → 0 ∈ c'.tube → ∀ G, c'.IsFn G →
    ∃ g : n × X.Φ → _, (∀ a, c'.IsFn (g a)) ∧ ∀ z ∈ c'.gen, G z = G 0 + ∑ a, g a z * t a.2 fun b => z (a.1, b.2)

theorem nonempty_params : Nonempty X.Params := by
  choose t ω reg zero ne d le using ResidueDiscFormalGroup.exists_eigen X
  have key (n : Type) [Fintype n] [DecidableEq n] : ResidueDiscFormalGroup.Coords X.ι (stdLat X.Φ n) fun a z => t a.2 (ResidueDiscFormalGroup.prj X a.1 z) := by
    refine ⟨fun a => (reg _).pull _ (ResidueDiscFormalGroup.prj_mem X _), by simp [zero], fun {G} aG => ⟨fun a => ⟨ResidueDiscFormalGroup.dd G a / ω a.2, ?_⟩, ?_⟩⟩
    · have := le a.2 _ (aG.pull _ (ResidueDiscFormalGroup.inc_mem X a.1))
      rw [ResidueDiscFormalGroup.differentialAtZero_comp_linearMap aG, show ResidueDiscFormalGroup.inc X a.1 (Pi.single ((), a.2) 1) = Pi.single a 1 by ext; simp [ResidueDiscFormalGroup.inc_apply, Pi.single_apply, Prod.ext_iff, ite_and]] at this
      show ‖X.ι _‖ ≤ 1
      simpa using div_le_one_of_le₀ this (norm_nonneg _)
    · have (a b : n × X.Φ) : ResidueDiscFormalGroup.dd (fun z => t a.2 (ResidueDiscFormalGroup.prj X a.1 z)) b = if a = b then ω a.2 else 0 := by
        rw [ResidueDiscFormalGroup.differentialAtZero_comp_linearMap (reg _), d]; simp [ResidueDiscFormalGroup.prj, Pi.single_apply]
      ext; simp [vecMul, dotProduct, this, ne]
  have one : ResidueDiscFormalGroup.Coords X.ι (stdLat X.Φ Unit) fun a => t a.2 := key Unit
  obtain ⟨c, c0, den, zeros, disc⟩ := one.exists_chart
  refine ⟨c, c0, t, fun σ => (den ((), σ)).isFn, fun z hz => ⟨fun h => zeros z hz fun _ => h _, fun h σ => ((reg σ).1.eq (by simpa)).trans (zero σ)⟩,
    fun x hx => .trans ⟨fun h => disc _ hx fun _ => h _, fun h σ => by simpa [zero] using (reg σ).close h⟩ (ResidueDiscFormalGroup.conn_iff X X.isLevel_std),
    fun u hu => (one.onto c0 (fun a => (den a).isFn) (u ·.2) fun _ => hu _).imp fun z h => ⟨h.1, fun σ => h.2 ((), σ)⟩,
    ω, ne, fun σ v => by simp [ResidueDiscFormalGroup.fderiv_eq, d], fun n _ c' g tb c0 => ?_⟩
  have := Classical.decEq n
  refine (key n).fn_span c0 (fun a => ResidueDiscFormalGroup.fn_comp (den ((), a.2)) c' _ (ResidueDiscFormalGroup.prj_mem X a.1) (g · · a.1) (tb · · a.1)) (fun z hz h => ?_) fun z hz h => ?_
  · exact ResidueDiscFormalGroup.sum_inc X z ▸ sum_mem fun i _ => ResidueDiscFormalGroup.inc_mem X i _ (zeros _ (g z hz i) fun a => h (i, a.2))
  · exact ResidueDiscFormalGroup.sum_inc X z ▸ sum_mem fun i _ => ResidueDiscFormalGroup.conn_map _ (ResidueDiscFormalGroup.inc_mem X i) (disc _ (tb z hz i) fun a => h (i, a.2))

theorem norm_trace_le (c : Chart X.ι (stdLat X.Φ n)) (hG : c.IsFn G) {a : 𝓞 k} (ha : a ≠ 0) {x : n → k}
    (hx : emb X.Φ x ∈ c.tube) (s : Finset (n → k))
    (h1 : ∀ y ∈ s, X.IsConn (stdLat X.Φ n) y ∧ emb X.Φ ((a : k) • y) ∈ stdLat X.Φ n)
    (h2 : ∀ y, X.IsConn (stdLat X.Φ n) y → emb X.Φ ((a : k) • y) ∈ stdLat X.Φ n →
      ∃! y', y' ∈ s ∧ emb X.Φ (y - y') ∈ stdLat X.Φ n) :
    ‖X.ι (∑ y ∈ s, G (emb X.Φ (x + y)))‖ ≤ ∏ b : n × X.Φ, ‖X.ι (b.2.1 a)‖ := by
  have := Classical.decEq n
  simp only [← ResidueDiscFormalGroup.conn_iff X X.isLevel_std] at h1 h2
  refine le_of_eq_of_le ?_ (ResidueDiscFormalGroup.trace_act X ha (fun y : s => y.1) (fun y => (h1 y y.2).symm) (fun y a b => ?_) (ResidueDiscFormalGroup.at_ind hG hx).zero)
  · rw [← s.sum_coe_sort]; congr! 3 with y
    rw [map_add, add_comm _ (emb X.Φ x), indicator_of_mem (c.tube_subset_gen (ResidueDiscFormalGroup.add_tube hx (h1 y y.2).1))]
  · obtain ⟨z, h, u⟩ := h2 y b a
    exact ⟨⟨z, h.1⟩, h.2, fun w k => Subtype.ext (u w ⟨w.2, k⟩)⟩

theorem norm_le_of_disc (hL : X.IsLevel L) (c : Chart X.ι L) (hG : IsReg L c.gen G) {x : n → k} (hx : emb X.Φ x ∈ c.tube)
    {r : ℝ} (h : ∀ y, X.IsConn L y → ‖X.ι (G (emb X.Φ (x + y)))‖ ≤ r) : ∀ z ∈ c.tube, ‖X.ι (G z)‖ ≤ r := by
  have := Classical.decEq n
  have := ResidueDiscFormalGroup.gd X hL.lat hL.tors
  obtain ⟨L₁, E, _, hE⟩ := ResidueDiscFormalGroup.exists_square X hL
  refine ResidueDiscFormalGroup.le_of_disc E hE c hG hx fun y hy => ?_
  obtain ⟨y, rfl⟩ := hL.tors.le (ResidueDiscFormalGroup.conn_tors hy)
  simpa using h y ((ResidueDiscFormalGroup.conn_iff X hL).1 hy)

end ArtinSoluble.Z.K.CMTypeData
