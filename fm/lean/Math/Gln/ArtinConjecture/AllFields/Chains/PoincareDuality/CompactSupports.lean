import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Subdivision
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.ConvexSupports
noncomputable section
open Filter Topology
namespace ArtinAllFields.Ch.PD
variable {Γ V M : Type} [Group Γ] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : Set V} [MulAction Γ X] {D n : ℕ} {B : Set X}

namespace Loc
open ArtinSoluble.Z.K Set

def supp (B : Set X) : AddSubgroup (List X → ℤ) := van fun s => Miss (Subtype.val '' B) (s.map Subtype.val)

theorem mem_supp {α} : α ∈ supp B ↔ CochainSupportedOn B α := forall_congr' fun s => by
  have : {x | x ∈ s.map Subtype.val} = Subtype.val '' {x | x ∈ s} := Set.ext fun _ => List.mem_map
  rw [Ne, not_imp_comm]
  simp only [Miss, this]
  exact imp_congr_left ⟨fun h ⟨p, a, b⟩ => h p b ⟨p, a, rfl⟩, by rintro h _ b ⟨p, a, rfl⟩; exact h ⟨p, a, b⟩⟩

theorem supp_mono {B' : Set X} (h : B ⊆ B') : supp B ≤ supp B' := fun _ a s m => a s fun x k c => m x k (image_mono h c)

variable (X) in
def cpt : AddSubgroup (List X → ℤ) where
  carrier := {α | ∃ B, IsCompact B ∧ α ∈ supp B}
  zero_mem' := ⟨∅, isCompact_empty, zero_mem _⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.union a', add_mem (supp_mono subset_union_left b) (supp_mono subset_union_right b')⟩
  neg_mem' := by simp

theorem mem_cpt {α} : α ∈ cpt X ↔ Cpt α := exists_congr fun _ => and_congr_right' mem_supp

theorem exists_gen_supp (op : IsOpen X) (cv : Convex ℝ X) (p : X) : ∃ θ : List X → ℤ, (∀ s, θ s ≠ 0 → s.length = Module.finrank ℝ V + 1) ∧
    ∀ B, IsCompact B → Cvx B → p ∈ B → Gen (supp B) θ := by
  obtain ⟨θ, len, g⟩ := exists_gen p.1 (Module.finrank ℝ V) ⊥ (by simp)
  let f : (List V → ℤ) →+ List X → ℤ := .mk' (fun α s => α (s.map Subtype.val)) fun _ _ => rfl
  refine ⟨f θ, fun s => not_imp_comm.1 fun l => len _ (by simpa), fun B cp c m => ?_⟩
  have cp := cp.image continuous_subtype_val
  have g := g _ cp c ⟨p, m, rfl⟩
  simp only [Submodule.bot_coe, add_singleton, add_zero, image_id'] at g
  have inj : Function.Injective (List.map (Subtype.val : X → V)) := List.map_injective_iff.2 Subtype.val_injective
  have im : supp B = (van (Miss (Subtype.val '' B))).map f := by
    refine le_antisymm (fun α a => ⟨Function.extend (List.map Subtype.val) α 0, fun s k => ?_, funext (inj.extend_apply _ _)⟩) ?_
    swap
    · by_cases e : ∃ t : List X, t.map Subtype.val = s
      · obtain ⟨t, rfl⟩ := e
        rw [inj.extend_apply, a t k]
      · exact Function.extend_apply' _ _ _ e
    · rintro _ ⟨α, a, rfl⟩ s
      exact a _
  have ker : f.ker = van fun s => ∀ x ∈ s, x ∈ X := by
    refine le_antisymm (fun α a s k => ?_) fun α a => funext fun s => a _ (List.forall_mem_map.2 fun x _ => x.2)
    lift s to List X using k
    exact congrFun a s
  rw [im]
  refine g.map f (fun α => funext fun s => (cob_map _ _ _).symm) (van_stable miss_face) ?_
  rw [ker, van_inf]
  exact isAcyclicSubcomplex_vanishing_miss_or_subset op cv cp.isClosed (by simp)

theorem gen_cpt (op : IsOpen X) (cv : Convex ℝ X) {p : X} {θ} (g : ∀ B, IsCompact B → Cvx B → p ∈ B → Gen (supp B) θ) : Gen (cpt X) θ := by
  have (α) (m : α ∈ cpt X) : ∃ A ≤ cpt X, α ∈ A ∧ Gen A θ := by
    obtain ⟨B, cp, m⟩ := m
    obtain ⟨K, a, b, c, d⟩ := exists_convex op cv ((cp.insert p).image continuous_subtype_val) (Subtype.coe_image_subset _ _)
    obtain ⟨K, rfl⟩ : ∃ K' : Set X, Subtype.val '' K' = K := ⟨Subtype.val ⁻¹' K, by simpa⟩
    rw [image_subset_image_iff Subtype.val_injective, insert_subset_iff] at c
    have a := Subtype.isCompact_iff.2 a
    exact ⟨supp K, fun _ m => ⟨K, a, m⟩, supp_mono c.2 m, g K a b c.1⟩
  choose A le mem g using this
  exact ⟨le _ _ (g 0 (zero_mem _)).mem, (g 0 (zero_mem _)).closed,
    fun α m c => let ⟨n, β, k, e⟩ := (g α m).span α (mem α m) c; ⟨n, β, le _ _ k, e⟩, fun n β m => (g β m).free n β (mem β m)⟩

end Loc

open Loc ArtinSoluble.Z.K in
theorem nonempty_orient (op : IsOpen X) (cv : Convex ℝ X) : Nonempty (Orient X (Module.finrank ℝ V)) := by
  have empty (B : Set X) (α) (h : CochainSupportedOn B α) (e : ¬ B.Nonempty) : ∃ β, CochainSupportedOn B β ∧ cob β = α :=
    ⟨0, mem_supp.1 (zero_mem _), funext fun s => cob_zero.trans (by_contra fun k => e ((h s (Ne.symm k)).imp fun _ => And.left))⟩
  obtain e | ⟨⟨o⟩⟩ := isEmpty_or_nonempty X
  · exact ⟨0, e.elim, e.elim, e.elim, e.elim, e.elim, by simp, by simp, fun B α _ _ h _ _ => empty B α h fun ⟨p, _⟩ => e.false p⟩
  choose θ len g using exists_gen_supp op cv
  have G (p) := gen_cpt op cv (g p)
  choose! tr b mem eq using (G o).span
  have val (α) (ha : α ∈ cpt X) (n : ℤ) (β) (hb : β ∈ cpt X) (e : cobHom β = α - n • θ o) : tr α = n := by
    have c : cobHom α = 0 := by rw [← eq_sub_iff_add_eq.1 e, map_add, dd, map_zsmul, (G o).closed]; simp
    exact sub_eq_zero.1 ((G o).free _ (β - b α) (sub_mem hb (mem α ha c)) (by rw [map_sub, e, eq α ha c]; module))
  choose u β hβ e using fun p => (G p).span _ (G o).mem (G o).closed
  refine ⟨tr, fun p => u p • θ p, fun p => mem_supp.1 (zsmul_mem (g p {p} isCompact_singleton (by simp [Cvx]) rfl).mem _),
    fun p => by rw [← cobHom_apply, map_zsmul, (G p).closed, smul_zero], fun p s h => len p s (right_ne_zero_of_mul h),
    fun p => val _ (zsmul_mem (G p).mem _) _ _ (neg_mem (hβ p)) (by rw [map_neg, e]; module), fun α α' m m' c c' => ?_,
    fun α m => ?_, fun B α cp c m cl z => ?_⟩
  · rw [← mem_cpt] at m m'
    exact val _ (sub_mem m m') _ _ (sub_mem (mem α m c) (mem α' m' c')) (by rw [map_sub, eq α m c, eq α' m' c']; module)
  · obtain ⟨B, cp, k⟩ := mem_cpt.2 m
    exact val _ ⟨B, cp, van_stable (fun s t u => miss_face _ _ (List.map_subset _ u)) α k⟩ _ α ⟨B, cp, k⟩ (by simp)
  · refine (em B.Nonempty).elim (fun ⟨p, hp⟩ => ?_) (empty B α m)
    rw [← mem_supp] at m
    obtain ⟨n, x, hx, e⟩ := (g p B cp c hp).span α m cl
    obtain rfl := (G p).free n (b α - x) (sub_mem (mem α ⟨B, cp, m⟩ cl) ⟨B, cp, hx⟩) (by rw [map_sub, e, eq α ⟨B, cp, m⟩ cl, z]; module)
    exact ⟨x, mem_supp.1 hx, by simpa using e⟩

end ArtinAllFields.Ch.PD
