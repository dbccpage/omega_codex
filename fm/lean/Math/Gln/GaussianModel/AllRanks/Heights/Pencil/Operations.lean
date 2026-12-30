import Gln.GaussianModel.AllRanks.Heights.Pencil.Defs
import Gln.GaussianModel.AllRanks.AmbientModel.MonomialModel

noncomputable section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Reduction Lin.Sub Filter Topology Finset

open Maass RankTwoForms.Planes in
theorem RankTwoForms.Planes.Acts.kernel_eq_model {τ : Scale} {Q : Width τ} {R} {k : Lin} [Ranked k] [PolyClosed R] [Q.Linear] (𝒜 : Acts Q R k) {w c ε}
    (p : Powers R c) : 𝒜.kernel Unit w c ε = 𝒜.model w {()} (fun _ => c) fun _ => ε := by
  ext; rw [𝒜.mem_model_iff (by simpa) (by simp)]; simp [Acts.kernel]

namespace Grand.Pencil.Line
variable {k : Lin} [Tensor k] {P P' ι : Type} [Finite ι] {T T' : Set Site} {D D' h h' : ℝ}

abbrev restrict (Λ : Line k P) (e : P' ↪ P) : Line k P' :=
  ⟨Λ.Ω, Λ.emb, Λ.neutral, fun c => Λ.div (e c), fun _ => Λ.div_nonneg _, fun _ => Λ.divisorDegree_div _, fun _ _ n => Λ.disjoint (e.injective.ne n)⟩

namespace Member
variable {Λ : Line k P} {Z : P → k.Sub ι} {Y : Λ.Ω.Sub ι}

protected theorem restrict (m : Λ.Member T D h Z Y) (e : P' ↪ P) : (Λ.restrict e).Member T D h (fun c => Z (e c)) Y :=
  ⟨m.on, fun _ => m.on_value _, m.bdl, m.ht_le, m.nonneg, fun _ => m.near _⟩

theorem sup_const {Z : P → k.Sub Unit} {Y X} (m : Λ.Member T D h Z Y) (o : On T' X) (d : Disjoint T T') :
    Λ.Member (T ∪ T') D h (fun c => Z c ⊔ X) (Y ⊔ Λ.emb X) := by
  simpa using (m.mono Set.subset_union_left le_rfl le_rfl).sup (.const (On.mono o Set.subset_union_right)) fun c => by
    have i : Indep Y (Λ.emb X) := by sites [m.on, Λ.emb.on o]
    have j : Indep (Z c) X := by sites [m.on_value c]
    have a := rk_sup_add_inf Y (Λ.emb X)
    rw [i.rk_inf, Emb.rk_eq, m.rk_eq c] at a
    linarith [j.rk_inf, rk_sup_add_inf (Z c) X]

protected theorem inf {Z' Y'} (m : Λ.Member T D h Z Y) (m' : Λ.Member T D' h' Z' Y') (e : ∀ c, rk (Z c ⊓ Z' c) ≤ max (rk (Z c) + rk (Z' c) - Nat.card ι) 0) :
    Λ.Member T (D + D') (h + h') (fun c => Z c ⊓ Z' c) (Y ⊓ Y') := by
  refine ⟨Class.inf _ m.on m'.on, fun c => Class.inf _ (m.on_value c) (m'.on_value c), Class.inf _ m.bdl m'.bdl,
    (ht_inf_le m.bdl m'.bdl).trans (add_le_add m.ht_le m'.ht_le), add_nonneg m.nonneg m'.nonneg, fun c θ p => ?_⟩
  have key (A B : (Red (θ • Λ.div c)).Sub ι) : dist A B = 2 * exc A B + rk B - rk A := by rw [dist_eq_excess_add_excess, exc, exc, sup_comm]; ring
  have a := m.dist_le c p
  have b := m'.dist_le c p
  have l := (e c).trans (max_le (by linarith [m.rk_eq c, m'.rk_eq c, rk_sup_add_inf Y Y', rk_le_card (Y ⊔ Y')]) (rk_nonneg (Y ⊓ Y')))
  rw [distAt_eq (Λ.posDiv c p)]
  simp only [key, Spec.rk_eq, Emb.rk_eq, m.rk_eq c, m'.rk_eq c] at a b ⊢
  grw [Hom.map_inf, red_inf (Λ.neutral _) (Λ.neutral _), (red (θ • Λ.div c)).inf_le, excess_inf_inf]
  linarith

protected theorem image (m : Λ.Member T D h Z Y) {u : k.Map ι ι} (o : (On T).HasMap u) (i : Function.Injective u) :
    Λ.Member T D h (fun c => u.image (Z c)) ((Λ.emb u.graph).relImage Y) := by
  have n := Λ.neutral u.graph
  have all (X) : X ∈ Set.Icc ((Λ.emb u.graph).comap .inl) ((Λ.emb u.graph).map .fst) := by
    rw [← Hom.map_comap, ← Hom.map_map, u.graph_total, show u.graph.comap .inl = ⊥ by ext; simp [← relPreimage_bot, map_eq_zero_iff _ i]]; simp
  refine ⟨Class.relImage _ (Λ.emb.on o) m.on, fun c => Class.relImage _ o (m.on_value c), Class.relImage _ n.1 m.bdl,
    (ht_relImage_le n.1 m.bdl).trans (by linarith [n.2, m.ht_le]), m.nonneg, fun c θ p => ?_⟩
  rw [Lin.Map.image, Hom.map_relImage, distAt_relImage (Λ.posDiv c p) n (all _) (all _)]; exact m.near c p

end Member
end Grand.Pencil.Line
