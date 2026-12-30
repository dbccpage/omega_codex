import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison

noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {J ι κ : Type} [Finite ι] [Finite κ]

variable (Ω Ω') in
structure Pairing where
  pairs (ι : Type) [Finite ι] : Set (Ω.Sub ι × Ω'.Sub ι)
  bot {ι : Type} [Finite ι] : (⊥, ⊥) ∈ pairs ι
  inf {ι : Type} [Finite ι] {p q} : p ∈ pairs ι → q ∈ pairs ι → (p.1 ⊓ q.1, p.2 ⊓ q.2) ∈ pairs ι
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {p} : p ∈ pairs ι → (p.1.comap f, p.2.comap f) ∈ pairs κ
  copy {ι : Type} [Finite ι] (g) {p} : p ∈ pairs ι → (perm g p.1, perm g p.2) ∈ pairs ι
  rank {ι : Type} [Finite ι] {p} : p ∈ pairs ι → rk p.1 = rk p.2

omit [Tensor Ω] in
theorem map_inf_eq (f : Mat κ ι) (Z : Ω.Sub κ) (Y : Ω.Sub ι) : Z.map f ⊓ Y = (Z ⊓ Y.comap f).map f := by ext; simp; grind

omit [Tensor Ω] in
theorem comap_map_eq {μ : Type} [Finite μ] (f : Mat κ ι) (g : Mat μ ι) (Z : Ω.Sub κ) :
    (Z.map f).comap g = (Z.comap .fst ⊓ (⊥ : Ω.Sub ι).comap (f.comp .fst - g.comp .snd)).map (.snd : Mat (κ ⊕ μ) μ) := by
  ext x
  simp only [Lin.Sub.mem_comap, Lin.Sub.mem_map]
  refine ⟨fun ⟨z, m, e⟩ => ⟨Sum.elim z x, by simp [m, e], by simp⟩, fun ⟨z, m, e⟩ => ⟨z ∘ .inl, ?_⟩⟩
  subst e
  simpa [sub_eq_zero, Function.comp_def] using m

namespace Pairing
variable (P : Pairing Ω Ω')

def HasImages : Prop := ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {p}, p ∈ P.pairs ι → (p.1.map f, p.2.map f) ∈ P.pairs κ

theorem dist_eq {p q} (a : p ∈ P.pairs ι) (b : q ∈ P.pairs ι) : dist p.1 q.1 = dist p.2 q.2 := by
  simp only [dist_eq_rk]
  linarith [P.rank a, P.rank b, P.rank (P.inf a b), rk_sup_add_inf p.1 q.1, rk_sup_add_inf p.2 q.2]

theorem exists_images : ∃ Q : Pairing Ω Ω', Q.HasImages ∧ ∀ (ι : Type) [Finite ι], P.pairs ι ⊆ Q.pairs ι := by
  let S (ι : Type) [Finite ι] : Set (Ω.Sub ι × Ω'.Sub ι) := {q | ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι), ∃ p ∈ P.pairs κ, (p.1.map f, p.2.map f) = q}
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {p} : p ∈ S ι → (p.1.map f, p.2.map f) ∈ S κ := by
    rintro ⟨_, _, g, p, m, rfl⟩; exact ⟨_, _, f.comp g, p, m, by ext <;> simp⟩
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {p} : p ∈ S ι → (p.1.comap f, p.2.comap f) ∈ S κ := by
    rintro ⟨_, _, g, p, m, rfl⟩
    simp only [comap_map_eq]
    exact ⟨_, _, _, _, P.inf (P.comap _ m) (P.comap _ P.bot), rfl⟩
  have sub (ι : Type) [Finite ι] : P.pairs ι ⊆ S ι := fun p m => ⟨_, _, 1, p, m, by simp⟩
  refine ⟨⟨S, sub _ P.bot, ?_, comap, ?_, ?_⟩, map, sub⟩
  · rintro _ _ _ q ⟨_, _, f, p, m, rfl⟩ n
    obtain ⟨_, _, g, r, n, e⟩ := comap f n
    simp only [map_inf_eq f]
    refine map f (p := (_, _)) ⟨_, _, g, _, P.inf n (P.comap g m), ?_⟩
    simp only [← map_inf_eq, Prod.ext_iff] at e ⊢
    simp only [e, inf_comm, and_self]
  · rintro _ _ g _ ⟨_, _, f, p, m, rfl⟩; exact ⟨_, _, f, _, P.copy g m, by simp⟩
  · rintro _ _ _ ⟨_, _, f, p, m, rfl⟩
    linarith [P.rank m, P.rank (P.inf m (P.comap f P.bot)), rk_exact f p.1, rk_exact f p.2]

def limits : Pairing Ω Ω' where
  pairs ι := closure (P.pairs ι)
  bot := subset_closure P.bot
  inf a b := map_mem_closure₂ (f := fun p q : _ × _ => (p.1 ⊓ q.1, p.2 ⊓ q.2)) (by fun_prop) a b fun _ a _ => P.inf a
  comap f _ a := map_mem_closure (f := fun p : Ω.Sub _ × Ω'.Sub _ => (p.1.comap f, p.2.comap f)) (by fun_prop) a fun _ => P.comap f
  copy g _ a := map_mem_closure (f := fun p : Ω.Sub _ × Ω'.Sub _ => (perm g p.1, perm g p.2)) (by fun_prop) a fun _ => P.copy g
  rank a := closure_minimal (fun _ => P.rank) (isClosed_eq (f := fun p : Ω.Sub _ × Ω'.Sub _ => rk p.1) (by fun_prop) (by fun_prop)) a

variable [Complete Ω] [Complete Ω']

theorem exists_emb : ∃ (F : SubField Ω) (σ : PartialFieldEmb F Ω'), ∀ {ι : Type} [Finite ι], ∀ p ∈ P.pairs ι, F p.1 ∧ σ p.1 = p.2 := by
  obtain ⟨Q, images, sub⟩ := P.exists_images
  have map : Q.limits.HasImages := fun f _ a => map_mem_closure (f := fun p : Ω.Sub _ × Ω'.Sub _ => (p.1.map f, p.2.map f)) (by fun_prop) a fun _ => images f
  let F : SubField Ω :=
    { Mem := fun {ι} _ X => ∃ Y, (X, Y) ∈ Q.limits.pairs ι
      top := fun {ι} _ => ⟨_, by convert Q.limits.comap (0 : Mat ι ι) Q.limits.bot; ext; simp⟩
      inf := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, Q.limits.inf a b⟩
      map := fun ⟨_, a⟩ => ⟨_, map _ a⟩
      comap := fun ⟨_, a⟩ => ⟨_, Q.limits.comap _ a⟩
      perm_mem := fun g _ ⟨_, a⟩ => ⟨_, Q.limits.copy g a⟩
      closed := fun ι _ => by
        have : CompleteSpace (Q.limits.pairs ι) := isClosed_closure.completeSpace_coe
        convert (Isometry.of_dist_eq (f := fun p : Q.limits.pairs ι => p.1.1) fun p q => by
          simp [Subtype.dist_eq, Prod.dist_eq, Q.limits.dist_eq p.2 q.2]).isClosedEmbedding.isClosed_range
        ext; simp }
  let σ {ι : Type} [Finite ι] (X : Ω.Sub ι) := Classical.epsilon fun Y => (X, Y) ∈ Q.limits.pairs ι
  have mem {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : F X) : (X, σ X) ∈ Q.limits.pairs ι := Classical.epsilon_spec h
  have eq {ι : Type} [Finite ι] {X Y} (h : (X, Y) ∈ Q.limits.pairs ι) : σ X = Y := by simpa using (Q.limits.dist_eq (mem ⟨_, h⟩) h).symm
  exact ⟨F, ⟨⟨⟨σ, fun a b => eq (Q.limits.inf (mem a) (mem b)), fun f _ a => eq (map f (mem a)), fun f _ a => eq (Q.limits.comap f (mem a))⟩,
    fun a => (Q.limits.rank (mem a)).symm⟩, fun g _ a => eq (Q.limits.copy g (mem a))⟩, fun p m => ⟨⟨_, subset_closure (sub _ m)⟩, eq (subset_closure (sub _ m))⟩⟩

end Pairing
end FormsAsCovers.Powers.Canonical
