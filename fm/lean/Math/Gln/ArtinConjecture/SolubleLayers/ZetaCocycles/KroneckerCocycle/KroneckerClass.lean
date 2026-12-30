import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Residue
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GeneralisedLimit
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.MixedPlaces
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
open Join
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]

def Join.Boxes (G : Config k n) : Type := {q : (n → Af k) × ℕ // q.2 ≠ 0 ∧ box univ q.1 (q.2 : k) ⊆ G.supp}

theorem Join.not_box [IsEmpty n] (G : Config k n) (x) (m : k) : ¬ box univ x m ⊆ G.supp :=
  fun h => G.Z_zero (h (a := 0) isEmptyElim).1

theorem Join.exists_system [Nonempty n] (G : Config k n) (hG : G.Fits X) {P : Set (Pl k)} (hP : P ⊆ X.conn) :
    ∃ (I : Type) (l : Filter I) (M : Limit p l) (Z : I → Set (n → Af k)) (μ : I → List G.V → _), (∀ i, X.IsFin (Z i)) ∧
      (∀ i s, X.IsResidue (Z i) (μ i s)) ∧ (∀ q : Boxes G, ∀ᶠ i in l, coset (insert G.w₂ P) q.1.1 q.1.2 ⊆ Z i) ∧
      ∀ X', X.Same X' → ∃ t : I → List G.V → _, (∀ i s, X'.HasValues (Z i) (μ i s) (t i s)) ∧ (∀ i s, G.Bdry s → t i s = 0) ∧
        ∀ H : G.V → _, IsMetric (X'.gl.comp G.ρ) H → ∃ β, IsCochain (X'.gl.comp G.ρ) β ∧ ∀ (q : Boxes G) e v,
          (M.Λ fun i => X'.per e * t i (.ofFn v) (X'.frac (schwartz (insert G.w₂ P) q.1.1 q.1.2) e)) =
            X'.per e * X'.kron H β v (X'.frac (schwartz (insert G.w₂ P) q.1.1 q.1.2) e) := by
  classical
  obtain ⟨M⟩ := nonempty_limit (p := p) (l := (atTop : Filter (Finset (Boxes G))))
  have sw (q : Boxes G) := isSchwartz_schwartz (insert G.w₂ P) q.1.1 q.2.1
  have ex (i : Finset (Boxes G)) : ∃ S : Frame X G, ∀ q ∈ i, coset (insert G.w₂ P) q.1.1 q.1.2 ⊆ S.Z := by
    refine (Join.exists_frame X G hG (i.isCompact_biUnion fun q _ => (sw q).1)).imp fun S h q hq x hx => h x (mem_biUnion hq hx) ?_
    have : pr G.w₁ (q.1.1 + idem {G.w₁} • (x - q.1.1)) ∈ G.Z := (Set.mem_of_subset_of_mem q.2.2 (a := q.1.1 + idem {G.w₁} • (x - q.1.1)) fun j w _ => by
      change Valued.v (pr w (q.1.1 + idem {G.w₁} • (x - q.1.1) - q.1.1) j) ≤ _
      rw [add_sub_cancel_left, placeProj_idem_smul]; split_ifs with h
      · obtain rfl := h; exact hx.1 j _ fun h => h.elim hG.2.2 fun h => hG.1 (hP h)
      · simp).1
    simpa [placeProj_idem_smul] using this
  choose S hS using ex
  choose μ μ1 _ μ2 using fun i => (S i).residue
  have evt (q : Boxes G) : ∀ᶠ i : Finset _ in atTop, q ∈ i := (eventually_ge_atTop {q}).mono (by simp)
  refine ⟨_, _, M, _, μ, fun i => (S i).fin, μ1, fun q => (evt q).mono fun i => hS i q, fun X' h => ?_⟩
  choose t t1 t2 t3 using fun i => μ2 i X' h
  refine ⟨t, t1, t2, fun H hH => ?_⟩
  choose β b1 b2 using fun i => t3 i H hH i (fun q => schwartz (insert G.w₂ P) q.1.1.1 q.1.1.2) fun q =>
    ⟨⟨(sw q).2.2.const, (sw q).2.2.compact, fun x hx => (sw q).2.2.zero x fun h => hx (hS i q q.2 h)⟩,
      fourierSupp_schwartz (mem_insert _ _) q.1.2.1 fun y hy => (q.1.2.2 hy).2⟩
  refine ⟨fun s => ⟨⟨fun α => M.Λ fun i => β i s α, fun α α' => by rw [← map_add]; congr 1; ext; simp⟩,
    fun a α => by dsimp only; rw [← map_smul]; congr 1; ext i; exact (β i s).map_smulₛₗ a α⟩,
    ⟨LinearMap.ext fun α => M.const (by simp [fun i => (b1 i).nil]), fun γ s α => congrArg M.Λ (funext fun i => (b1 i).smul γ s α)⟩, fun q e v => ?_⟩
  refine (M.Λ.map_smul (X'.per e) _).trans (congrArg (X'.per e * ·) ?_)
  simp only [CMTypeData.kron, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← map_cob M.Λ, ← sub_eq_iff_eq_add, ← map_sub]
  exact M.const ((evt q).mono fun i hi => by rw [Pi.sub_apply, cob_apply, sub_eq_iff_eq_add]; exact b2 i ⟨q, hi⟩ e v)

theorem katzCocycle (hX : X.mixed = ∅) : KatzCocycle X := fun n _ _ G hG => by
  have z : IsDist (0 : AdelicDistribution k p n) := ⟨fun f _ _ r h => by simpa using (norm_nonneg _).trans (h 0), fun _ _ _ _ => zero_mem _⟩
  cases isEmpty_or_nonempty n
  · exact ⟨0, fun _ => z, fun _ _ => rfl, fun _ _ => ⟨0, ⟨rfl, fun _ _ _ => rfl⟩, fun _ _ _ h => (not_box G _ _ h).elim⟩⟩
  obtain ⟨I, l, M, Z, μ, fin, res, evt, h⟩ := exists_system X G hG subset_rfl
  obtain ⟨t, t1, t2, t3⟩ := h X ⟨rfl, rfl, rfl, fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl⟩
  choose ν ν1 ν2 using fun i s => local_katz X hX (fin i) (res i s) (t1 i s) hG.2.1
  have := Classical.decPred G.Bdry
  refine ⟨fun s => M.dist fun i => if G.Bdry s then 0 else ν i s, fun s => M.isDist fun i => by split_ifs; exacts [z, ν1 i s],
    fun s b => LinearMap.ext fun f => M.const (by simp [b]), fun H hH => (t3 H hH).imp fun β => .imp_right fun h x m hm hx e v => ?_⟩
  rw [← h ⟨(x, m), hm, hx⟩, Limit.dist_apply, ← sub_eq_zero, ← map_sub]
  refine M.const ((evt ⟨(x, m), hm, hx⟩).mono fun i hi => sub_eq_zero.2 ?_)
  dsimp only; split_ifs with b
  exacts [by simp [t2 _ _ b], ν2 i _ x m hm hi e]

open ArtinSoluble.P in
theorem flipCocycle {X : CMTypeData k p} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C} {f : ℕ} {κ : Type}
    [Field κ] [Fintype κ] [CharP κ p] (T : FlipDat X B f) (L : Cover B f κ) : ∃ cs, FlipCocycle T L cs := by
  obtain ⟨cs, same, loc⟩ := local_flip T L
  refine ⟨cs, fun n _ _ => ?_⟩
  have z : IsDist (0 : AdelicDistribution k p n) := ⟨fun f _ _ r h => by simpa using (norm_nonneg _).trans (h 0), fun _ _ _ _ => zero_mem _⟩
  cases isEmpty_or_nonempty n
  · exact ⟨1, fun G _ => ⟨0, fun _ _ => z, fun _ _ => rfl, fun _ _ _ => ⟨0, ⟨rfl, fun _ _ _ => rfl⟩, fun _ _ _ h => (not_box G _ _ h).elim⟩⟩⟩
  refine (loc n).imp fun sg loc G hG => ?_
  obtain ⟨I, l, M, Z, μ, fin, res, evt, h⟩ := exists_system _ G hG (P := X.conn) fun w ⟨σ, hσ, e⟩ => by
    have mem {σ} (hσ : σ ∈ X.Φ) (ne : σ ≠ T.τ true 0) : σ ∈ (T.cm cs 0).Φ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, iff_of_true hσ ⟨ne, fun e => (X.type σ).1 (e ▸ T.mem 0) hσ⟩⟩
    obtain rfl | ne := eq_or_ne σ (T.τ true 0)
    · refine ⟨_, mem (T.mem 1) fun e => ?_, fun x => (e x).trans ?_⟩
      · have := Nat.le_of_dvd one_pos (Nat.modEq_zero_iff_dvd.1 ((T.eq_iff _ _).1 e)); have := L.two_le; omega
      · rw [← T.norm_c, ← B.norm_ς, ← T.succ, T.norm_c]; rfl
    · exact ⟨σ, mem hσ ne, e⟩
  choose ν ν1 ν2 using fun i s => loc _ (fin i) _ (res i s) _ hG.2.1
  have := Classical.decPred G.Bdry; have := B.complete
  have d (s : List G.V) (α i) : IsDist (if G.Bdry s then 0 else ν i s α) := by split_ifs; exacts [z, ν1 i s α]
  refine ⟨_, fun s α => M.isDist (d s α), fun s b => funext fun α => LinearMap.ext fun f => M.const (by simp [b]), fun r H hH => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := h _ (same r)
  refine (t3 H hH).imp fun β => .imp_right fun h x m hm hx s hs e v => ?_
  rw [← h ⟨(x, m), hm, hx⟩, FlipDat.value, ← smul_mul_assoc]
  refine M.tsum T.c T.norm_c (T.tendsto_cofinite_zero_locFn L r s x hm _ _) (fun _ => d _ _) (CMTypeData.continuous_test _ x hm e) ((evt ⟨(x, m), hm, hx⟩).mono fun i hi => ?_)
  split_ifs with b
  · simp [t2 _ _ b]
  · rw [smul_mul_assoc]; exact ν2 i _ r _ (t1 i _) x m hm hi s hs e

end ArtinSoluble.Z.K
