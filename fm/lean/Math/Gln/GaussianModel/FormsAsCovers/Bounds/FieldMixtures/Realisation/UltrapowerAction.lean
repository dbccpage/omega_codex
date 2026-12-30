import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Realisation.PermutationConjugation

namespace FormsAsCovers.Bound.Field.Realise

open GaussianFoundations GaussianFoundations.Laurent Filter Tuples.Stab Lin.Sub
open RamanujanBound.DeFinettiTheory (moved stable stable_graph)
open QuaternionForms (NRing)

variable {K 𝔄 : Type} [OpField K] [NRing 𝔄] {N M : Lin} [Ranked N] [Ranked M]

theorem norm_conj (u : (Op N)ˣ) (x : Op N) : ‖u * x * u⁻¹.1‖ = ‖x‖ :=
  (Hall.IsRank.mid ..).antisymm (le_of_eq_of_le (by simp [mul_assoc]) (Hall.IsRank.mid u⁻¹.1 _ u))

omit [Ranked N] in
theorem stable_iff_eq {w : Op N} {X : N.Sub (Unit ⊕ Unit)} : stable w X ↔
    X.comap .fst ⊓ w.graph.comap (.pull (Sum.map .inl .inl)) ⊓ w.graph.comap (.pull (Sum.map .inr .inr)) ⊓ X.comap .snd =
      X.comap .fst ⊓ w.graph.comap (.pull (Sum.map .inl .inl)) ⊓ w.graph.comap (.pull (Sum.map .inr .inr)) := by
  rw [inf_eq_left]
  refine ⟨fun h v ⟨⟨m, a⟩, b⟩ => mem_comap.2 ?_, fun h v m => by simpa using @h (Sum.elim v fun k => w (v k)) (by simpa [Hall.Leibniz.mem_graph] using m)⟩
  convert h _ m using 1; ext (_ | _); exacts [(Hall.Leibniz.mem_graph.1 a).symm, (Hall.Leibniz.mem_graph.1 b).symm]

theorem Orders.exists_field (O : Orders N M) {ρ : 𝔄 →+* Op N} (W : Words K 𝔄) (h : Multiplies (‖ρ ·‖)) :
    ∃ (R : Type) (_ : OpField R) (T : 𝔄 →+* R) (M' : Lin) (_ : Ranked M') (σ : R →+* Op M') (d : Op M →+* Op M'),
      (∀ (g : Laurent.Sym) x, T (g • x) = g • T x) ∧ (∀ x, ‖d x‖ = ‖x‖) ∧ (∀ a, σ (T a) = d (O.act ρ id a)) ∧
      ∀ {S : Set Site}, S.Countable → ∀ w, (∀ a, Lies Sᶜ a → Commute w (O.act ρ id a)) → (∀ π, (moved π).Finite → moved π ⊆ Sᶜ → Commute w (O.τ π)) →
        ∀ x, Lies Sᶜ x → Commute (d w) (σ x) := by
  let Z := O.register W h
  let ψ : O.ops ρ .univ →+* Op M := (Pi.evalRingHom (fun _ : Laurent.Sym => Op M) 1).comp (Subring.subtype _)
  obtain ⟨F, _, β, smul, norm, swaps, gen⟩ := Z.exists_field ψ fun _ => rfl
  obtain ⟨i, -⟩ := (roomy_opField (Op (lin K))).exists_emb (.id _) (β.comp (Z.const.comp (ofOp K).toRingHom)) (RamanujanBound.norm_action _) fun P h => mem_of_graphs h
  obtain ⟨φ, q⟩ := Z.roomy.exists_emb β ψ (fun b => (norm b).symm) gen
  obtain ⟨L, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => F
  have := Ultra.complete Λ
  have := products_ultra Λ fun _ => ⟨fun ι _ _ => ((Products.out (L := lin K)).packings ι).elim fun Φ h => ⟨i Φ, isPacking_map h.1 i.toHom, trivial⟩, swaps⟩
  let Λ' := ultra (hyperfilter ℕ) fun _ => M
  obtain ⟨σ, lim⟩ := Λ.exists_emb Λ' (fun _ => φ) fun _ => trivial
  let γ := (Op.mapHom Λ.diag.toHom).comp β
  have graph (b) : (γ b).graph = Λ.lim fun _ => (β b).graph := by simp [γ, Ultra.diag_apply]
  have γs (g : Laurent.Sym) (b) : γ (g • b) = g • γ b := Op.graph_inj.1 (by simp [graph, smul])
  refine ⟨Op L, inferInstance, γ.comp (O.incl ρ), _, inferInstance, Op.mapHom σ.toHom, Op.mapHom Λ'.diag.toHom,
    fun g x => (congrArg γ (Subtype.ext (O.shift_word ..).symm)).trans (γs g (O.incl ρ x)), by simp [← Op.rk_range], fun a => Op.graph_inj.1 ?_,
    fun {S} c w words perms x l => ?_⟩
  · rw [← show ψ (O.incl ρ a) = _ from O.word_one ρ a]; simp [graph, lim, Ultra.diag_apply, q]
  let P : Class F := ⟨fun X => ∃ U : Set Site, U.Countable ∧ ∀ g : Laurent.Sym, (∀ s ∈ U, g s ∉ S) → stable w (φ (perm g X)), ⟨∅, by simp⟩,
    fun ⟨_, c, h⟩ ⟨_, c', k⟩ => ⟨_, c.union c', fun g n => by
      simp only [Hom.map_inf]; exact (stable w).inf (h g fun s m => n s (.inl m)) (k g fun s m => n s (.inr m))⟩,
    fun ⟨U, c, h⟩ => ⟨U, c, fun g n => by simp only [Hom.map_map]; exact (stable w).map (h g n)⟩,
    fun ⟨U, c, h⟩ => ⟨U, c, fun g n => by simp only [Hom.map_comap]; exact (stable w).comap (h g n)⟩⟩
  obtain ⟨X, e⟩ : ∃ X, Λ.lim X = x.graph := Λ.surjective x.graph
  choose U cU kept using fun n => gen P (fun b => (Z.exists_ops b).imp fun U h => ⟨h.1, fun g n => by
    rw [← Op.graph_smul, ← smul, ← q, stable_graph]
    exact mem_of (ops_mono (Set.image_subset_iff.2 n : _ ⊆ Sᶜ) (shift_mem h.2 g)) ((Subring.centralizer {w}).comap (Pi.evalRingHom (fun _ : Laurent.Sym => Op M) 1))
      (fun a l _ e => by simpa [show _ = w from e] using (words a l).eq) (fun π p l _ e => e ▸ perms π p l) w rfl⟩) (X n)
  obtain ⟨V, sub, cV, fix⟩ := l
  obtain ⟨g, f, d⟩ := exists_copy cV ((Set.countable_iUnion cU).mono Set.sdiff_subset) c (T := (⋃ n, U n) \ V) Set.disjoint_sdiff_right
  have := congrArg Λ'.lim <| funext fun n => stable_iff_eq.1 <| kept n g fun s m t => by
    by_cases u : s ∈ V; exacts [sub u (f s u ▸ t), Set.disjoint_left.1 d t ⟨s, ⟨Set.mem_iUnion.2 ⟨n, m⟩, u⟩, rfl⟩]
  rw [← stable_graph, ← fix g f, show (Op.mapHom σ.toHom (g • x)).graph = Λ'.lim fun n => φ (perm g (X n)) by rw [← lim] <;> simp [e], stable_iff_eq]
  simpa [-inf_eq_left, Ultra.diag_apply] using this

end FormsAsCovers.Bound.Field.Realise
