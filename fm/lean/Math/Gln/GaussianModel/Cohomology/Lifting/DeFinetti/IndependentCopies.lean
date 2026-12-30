import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.TestValues
import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.IndependentOperators
import Gln.GaussianModel.Cohomology.Rank.Action

noncomputable section
namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Laurent Set Function
open RamanujanBound (copyAlong copyAlong_eq lies_copyAlong)
open TestsBoundedBy (even odd halves)
variable {k R W I Λ N : Type} [Field k] [OpField R] [Algebra k R] [Ring W] [Algebra k W] [Ring N] [Algebra k N]
  (x : I → Finset (R × W)) (r : I → ℝ) (F : Finset I)

variable (k) in
def Solvable : Prop := ∀ (Λ : NeumannAlg k) (j : R →ₐ[k] Λ), Tame j → ∃ (N : NeumannAlg k) (Q : Pairing k Λ W N),
  ∀ i ∈ F, ‖value (x i) (fun a => Q.left (j a)) Q.right‖ = r i

structure Piece (ρ : R →ₐ[k] N) (e : Site ↪ Site) where
  Λ : NeumannAlg k
  P : Pairing k R W Λ
  passes : ∀ i ∈ F, ‖value (x i) P.left P.right‖ = r i
  φ : Λ →ₐ[k] N
  left (a) : φ (P.left a) = ρ (copyAlong e a)
  right (a b) : Commute (ρ a) (φ (P.right b))
  off {a} (z) : Lies (range e)ᶜ a → Commute (ρ a) (φ z)

def offEven (ρ : R →ₐ[k] N) : Subalgebra k N := .centralizer k (range fun a => ρ (copyAlong even a))

theorem mem_offEven {ρ : R →ₐ[k] N} {z} : z ∈ offEven ρ ↔ ∀ a, Commute (ρ (copyAlong even a)) z := forall_mem_range

def oddPart (ρ : R →ₐ[k] N) : R →ₐ[k] offEven ρ :=
  (ρ.comp (copyAlg k R odd)).codRestrict _ fun b => mem_offEven.2 fun a => ((Pairing.sites k R).commute a b).map ρ

variable [Norm N] [Neumann N] [Ring Λ] [Norm Λ] [Neumann Λ] [Algebra k Λ]

theorem exists_commutant (φ : Λ →ₐ[k] N) : ∃ (M N' : NeumannAlg k) (ι : N →ₐ[k] N') (μ : M →ₐ[k] N'),
    (∀ a z, Commute (ι (φ a)) (μ z)) ∧ ∀ z, (∀ a, Commute (φ a) z) → ∃ y, μ y = ι z := by
  obtain ⟨V, ι, ψ, l, r⟩ := Pairing.exists_wild ⟨φ, (Subalgebra.centralizer k (range φ)).val, fun a z => z.2 _ ⟨a, rfl⟩⟩
  exact ⟨V.Λ, V.Joint, ι, V.pair.right, fun a z => (congrArg (Commute · _) (l a)).mpr (V.pair.commute a z),
    fun z h => ⟨_, (r ⟨z, forall_mem_range.2 h⟩).symm⟩⟩

theorem exists_lift (μ : Λ →ₐ[k] N) (β : W →ₐ[k] N) (h : ∀ b, ∃ y, μ y = β b) : ∃ ψ : W →ₐ[k] Λ, ∀ b, μ (ψ b) = β b :=
  let e := AlgEquiv.ofInjective μ (Neumann.injective μ)
  ⟨e.symm.toAlgHom.comp (β.codRestrict _ h), fun b => congrArg Subtype.val (e.apply_symm_apply ⟨_, h b⟩)⟩

variable {x r F} (h : Solvable k x r F)
include h

theorem exists_piece (ρ : R →ₐ[k] N) (e : Site ↪ Site) : ∃ (N' : NeumannAlg k) (χ : offEven ρ →ₐ[k] N') (C : Piece x r F (χ.comp (oddPart ρ)) e),
    ∀ b : offEven ρ, (∀ a, Lies (odd '' (range e)ᶜ)ᶜ a → Commute (ρ a) b) → ∀ z, Commute (χ b) (C.φ z) := by
  obtain ⟨t, ev, od, sub⟩ : ∃ t : Site ↪ Site, even.trans t = even ∧ odd.trans t = e.trans odd ∧ range t ⊆ (odd '' (range e)ᶜ)ᶜ := by
    refine ⟨halves.symm.toEmbedding.trans (((Embedding.refl _).sumMap e).trans halves.toEmbedding), by ext; simp [even], by ext; simp [odd], ?_⟩
    rw [range_subset_iff, halves.surjective.forall]; simpa [odd] using fun b _ n q => n b (Eq.symm q)
  obtain ⟨M, N₁, ι₁, μ₁, c₁, m₁⟩ := exists_commutant (ρ.comp (copyAlg k R t))
  obtain ⟨Λ, N₂, ι₂, μ₂, c₂, m₂⟩ := exists_commutant (ι₁.comp (ρ.comp (copyAlg k R even)))
  obtain ⟨β, hβ⟩ := exists_lift μ₂ (ι₂.comp (ι₁.comp (offEven ρ).val)) fun b => m₂ _ fun a => (mem_offEven.1 b.2 a).map ι₁
  obtain ⟨μ, hμ⟩ := exists_lift μ₂ (ι₂.comp μ₁) fun z => m₂ _ fun a => by simpa [copyAlg_apply, copy_copy, ev] using c₁ (copyAlong even a) z
  obtain ⟨N₃, Q, pass⟩ := h Λ (β.comp (oddPart ρ))
    ⟨N₂, ⟨ι₂.comp (ι₁.comp (ρ.comp (copyAlg k R even))), μ₂, c₂⟩, ι₂.comp (ι₁.comp ρ), Pairing.ext rfl (AlgHom.ext fun _ => hβ _)⟩
  obtain ⟨Λ₀, N₄, ι₄, μ₄, c₄, m₄⟩ := exists_commutant (Q.left.comp μ)
  obtain ⟨l, hl⟩ := exists_lift μ₄ (ι₄.comp (Q.left.comp (β.comp ((oddPart ρ).comp (copyAlg k R e))))) fun a => m₄ _ fun z => by
    refine Commute.map (x := μ z) (y := β (oddPart ρ (copyAlong e a))) (.of_map (Neumann.injective μ₂) ?_) Q.left
    rw [hμ, hβ]
    simpa [oddPart, copyAlg_apply, copy_copy, od] using (c₁ (copyAlong odd a) z).symm.map ι₂
  obtain ⟨w, hw⟩ := exists_lift μ₄ (ι₄.comp Q.right) fun b => m₄ _ fun z => Q.commute ..
  have key (b : offEven ρ) (c : ∀ a, Lies (odd '' (range e)ᶜ)ᶜ a → Commute (ρ a) b) (z) : Commute (ι₄ (Q.left (β b))) (μ₄ z) := by
    obtain ⟨y, q⟩ := m₁ b fun a => c _ ((lies_copyAlong t a).mono sub)
    rw [show β b = μ y from Neumann.injective μ₂ (by simp [hβ, hμ, q])]; exact c₄ y z
  have comm (a b) : Commute (ι₄ (Q.left a)) (μ₄ (w b)) := by rw [hw]; exact (Q.commute a b).map ι₄
  refine ⟨N₄, ι₄.comp (Q.left.comp β), ⟨Λ₀, ⟨l, w, fun a b => .of_map (Neumann.injective μ₄) (by rw [hl]; exact comm ..)⟩, fun i m => ?_, μ₄, hl,
    fun _ _ => comm .., fun z o => key _ (fun _ n => (n.apart (lies_copy odd o) disjoint_compl_left).commute.map ρ) z⟩, key⟩
  refine .trans ?_ ((norm_value_copy (Q.comap (β.comp (oddPart ρ)) (.id k W)) e _).trans (pass i m))
  rw [← Neumann.norm_map μ₄, ← Neumann.norm_map ι₄]; simp only [map_value, hl, hw]; rfl

theorem exists_pieces {n : ℕ} (e : Fin n → Site ↪ Site) (d : Pairwise fun i j => ∀ s t, e i s ≠ e j t) :
    ∃ (N : NeumannAlg k) (ρ : R →ₐ[k] N) (C : ∀ i, Piece x r F ρ (e i)), Pairwise fun i j => ∀ y z, Commute ((C i).φ y) ((C j).φ z) := by
  induction n with
  | zero => exact ⟨.of R, .id k R, (·.elim0), (·.elim0)⟩
  | succ n ih =>
    obtain ⟨N, ρ, C, c⟩ := ih (fun i => (e i.succ).trans odd) fun i j n s t => odd.injective.ne (d (by simpa) s t)
    obtain ⟨N', χ, D, key⟩ := exists_piece h ρ (e 0)
    let φ (i) := (C i).φ.codRestrict (offEven ρ) fun z => mem_offEven.2 fun a => (C i).off z ((lies_copyAlong _ a).mono (by simp [range_subset_iff]))
    have comm {y z : offEven ρ} (c : Commute y.1 z.1) : Commute (χ y) (χ z) := Commute.map (x := y) (y := z) (Subtype.ext c) χ
    replace key (i y) := key (φ i y) fun a o => (C i).off y (o.mono (compl_subset_compl.2 (range_subset_iff.2 fun s =>
      ⟨e i.succ s, fun ⟨t, q⟩ => d i.succ_ne_zero s t q.symm, rfl⟩)))
    refine ⟨N', χ.comp (oddPart ρ), Fin.cases D fun i => ⟨(C i).Λ, (C i).P, (C i).passes, χ.comp (φ i),
      fun a => congrArg χ (Subtype.ext (((C i).left a).trans (congrArg ρ copy_copy.symm))), fun _ _ => comm ((C i).right ..),
      fun z o => comm ((C i).off z ((lies_copy odd o).mono (by simp [subset_def])))⟩, fun i j => ?_⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    exacts [(·.elim rfl), fun _ _ _ => (key ..).symm, fun _ => key _, fun n y z => comm (c (by simpa using n) y z)]

theorem exists_stage (n : ℕ) : ∃ (N : NeumannAlg k) (ρ : R →ₐ[k] N) (w : Fin n → W →ₐ[k] N), (∀ a i b, Commute (ρ a) (w i b)) ∧
    (Pairwise fun i j => ∀ a b, Commute (w i a) (w j b)) ∧ ∀ (t : Set (Leaf x)) (c : Site → Fin n), t.Finite → t.PairwiseDisjoint Leaf.sites →
      t.Pairwise (c ·.site ≠ c ·.site) → (∀ u ∈ t, u.index ∈ F) → Indep t (·.op ρ fun s => w (c s)) (r ·.index) := by
  obtain ⟨e⟩ : Nonempty (Fin n × Site ↪ Site) := (Cardinal.le_def ..).1 <| by
    simpa using Cardinal.mul_le_of_le (Cardinal.aleph0_le_mk Site) ((Cardinal.mk_le_aleph0 (α := Fin n)).trans (Cardinal.aleph0_le_mk _)) le_rfl
  obtain ⟨N, ρ, C, comm⟩ := exists_pieces h (fun i => (Embedding.sectR i _).trans e) fun i j n => by simp [n]
  refine ⟨N, ρ, fun i => (C i).φ.comp (C i).P.right, fun _ i => (C i).right _, fun _ _ n _ _ => comm n .., fun t c fin d inj mem => ?_⟩
  have (s : Site) : ∃ f, ∀ u ∈ t, s ∈ u.sites → f = u.site := by
    by_cases! q : ∃ u ∈ t, s ∈ u.sites
    exacts [q.elim fun u a => ⟨u.site, fun v m n => congrArg _ (d.elim_set a.1 m s a.2 n)⟩, ⟨s, fun u m n => (q u m n).elim⟩]
  choose f colour using this
  have := fin.to_subtype
  obtain ⟨κ, fix, undo⟩ := exists_conj ρ (.trans ⟨fun s => (c (f s), s), fun _ _ => congrArg Prod.snd⟩ e) fun p : Σ u : t, x u.1.index => p.1.1.perm • p.2.1.1
  let D (u : Leaf x) := C (c u.site)
  let φ (u) : (D u).Λ →+* N := κ.comp (D u).φ
  let X (u : Leaf x) := value (x u.index) (fun a => (D u).P.left (u.perm • a)) (D u).P.right
  have eq {u} (m : u ∈ t) : u.op ρ (fun s => (C (c s)).φ.comp (C (c s)).P.right) = φ u (X u) := by
    refine ((map_value (φ u) ..).trans (Finset.sum_congr rfl fun p n => congrArg₂ _ (.trans ?_ (undo ⟨⟨u, m⟩, p, n⟩)) (fix _ ((D u).right · _)))).symm
    exact congrArg κ (((D u).left _).trans (congrArg ρ (copy_congr (u.lies p n) fun s o => congrArg (fun z => e (c z, s)) (colour s u m o).symm)))
  have rank {u} (m : u ∈ t) : ‖X u‖ = r u.index := by
    simpa only [copyAlong_eq (e := u.perm.toEmbedding) (g := u.perm) (Nominal.lies _) fun _ _ => rfl] using
      (norm_value_copy (D u).P u.perm.toEmbedding _).trans ((D u).passes _ (mem u m))
  choose y q using fun u => Neumann.regular (X u)
  refine ⟨fun u => φ u (y u), fun u => .centralizer (range (φ u)), fun m => ?_, fun {u v} m n w => ?_, fun m z => ?_, fun {u _} m z => ?_⟩ <;> rw [eq m]
  · rw [← map_mul, ← map_mul, q]
  · constructor <;> exact forall_mem_range.2 fun _ => (comm (inj n m w.symm) ..).map κ
  · exact ⟨z _ ⟨_, rfl⟩, z _ ⟨_, rfl⟩⟩
  · rw [Neumann.norm_mul_of_commute (φ u) (forall_mem_range.1 z), rank m]

end GaussianCohomology.DeFinettiTheory
