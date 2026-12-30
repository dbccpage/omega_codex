import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Lattice
set_option autoImplicit false
open scoped Classical
open Filter Topology

namespace ArtinGaloisProofs.ContinuousLimitLiftTransfer

theorem los {α : Type} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ s : ℕ → α, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), P m (s m)) :
    ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ a, P m a :=
  (h fun m => Classical.epsilon fun a => ¬ P m a).mono fun m hm a => by
    by_contra k; exact Classical.epsilon_spec (p := fun a => ¬ P m a) ⟨a, k⟩ hm

theorem eventually_forall_of_forall_seq_los {α : Type} [Nonempty α] {P Q : ℕ → α → Prop}
    (h : ∀ s : ℕ → α, (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), Q m (s m)) →
      ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), P m (s m)) :
    ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ a, Q m a → P m a :=
  los fun s => Ultrafilter.eventually_imp.2 (h s)

theorem transfer {Γ X : Type} [Group Γ] (H : Subgroup Γ) (U : ℕ → Subgroup Γ) (B : ℕ)
    (hfin : ∀ m, Finite (Γ ⧸ U m)) (hB : ∀ m, (U m).index ≤ B) (f : (ℕ → Γ) → X)
    (hf : ∀ s t : ℕ → Γ, (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), s m ∈ H) →
      (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), t m ∈ H) →
      (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (s m)⁻¹ * t m ∈ U m) → f s = f t) :
    ∃ σ : ℕ → Γ → X, ∀ s : ℕ → Γ, (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), s m ∈ H) →
      ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), f s = σ m (s m) := by
  let e : ∀ m, Γ ⧸ U m ↪ Fin B := fun m =>
    haveI := hfin m
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hB m))
  let t : Fin B → ℕ → Γ := fun k m =>
    if h : ∃ x ∈ H, e m (x : Γ ⧸ U m) = k then h.choose else 1
  refine ⟨fun m x => f (t (e m (x : Γ ⧸ U m))), fun s hs => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin B, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), e m (s m : Γ ⧸ U m) = k := by
    by_contra hne
    have h1 : ∀ k : Fin B, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), e m (s m : Γ ⧸ U m) ≠ k :=
      fun k => Ultrafilter.eventually_not.2 (not_exists.1 hne k)
    obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h1).exists
    exact hm _ rfl
  have ht : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), t k m ∈ H ∧ (s m)⁻¹ * t k m ∈ U m := by
    filter_upwards [hk, hs] with m hm hsm
    have h : ∃ x ∈ H, e m (x : Γ ⧸ U m) = k := ⟨s m, hsm, hm⟩
    have e1 : t k m = h.choose := dif_pos h
    rw [e1]
    exact ⟨h.choose_spec.1, QuotientGroup.eq.1 ((e m).injective (hm.trans h.choose_spec.2.symm))⟩
  have key : f s = f (t k) := hf s (t k) hs (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2)
  filter_upwards [hk] with m hm
  show f s = f (t (e m (s m : Γ ⧸ U m)))
  rw [hm]; exact key

theorem ker_seq {p : ℕ} {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {K : Subgroup (ArtinSoluble.𝔾 p)}
    (r : ArtinSoluble.MatRep K ι R) (hr : r.Cont R) (j : ℕ) :
    ∃ M : ArtinSoluble.GaloisSeq p, ∀ x (hx : x ∈ K), x ∈ M.field → ∀ a b,
      r ⟨x, hx⟩ a b - (1 : Matrix ι ι R) a b ∈ Ring.jacobson R ^ j := by
  have h1 : ∀ a b, ∀ᶠ y in 𝓝 (1 : K), r y a b - (1 : Matrix ι ι R) a b ∈ Ring.jacobson R ^ j := by
    intro a b
    obtain ⟨N, -, -, hN⟩ := hr a b
    filter_upwards [hN j 1] with y hy
    rw [map_one] at hy
    have : (Ring.jacobson R ^ j • N : Submodule R R) ≤ Ring.jacobson R ^ j := by
      exact Submodule.smul_le.2 fun a ha b _ => (Ring.jacobson R ^ j).mul_mem_right b ha
    exact this hy
  have h2 : ∀ᶠ y in 𝓝 (1 : K), ∀ a b, r y a b - (1 : Matrix ι ι R) a b ∈ Ring.jacobson R ^ j :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 (h1 a)
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype (K : Set (ArtinSoluble.𝔾 p)) 1 _).1 h2
  obtain ⟨M, hM⟩ := ArtinSoluble.GaloisSeq.exists_field_subset (p := p)
    (V := {x | ∀ hx : x ∈ K, ∀ a b, r ⟨x, hx⟩ a b - (1 : Matrix ι ι R) a b ∈ Ring.jacobson R ^ j})
    (Filter.mem_of_superset hu fun x hx hxK => hsub (show (⟨x, hxK⟩ : K) ∈ Subtype.val ⁻¹' u from hx))
  exact ⟨M, fun x hx hxM => hM hxM hx⟩

theorem cast_bij (p : ℕ) [NeZero p] : Function.Bijective (fun a : Fin p => ((a : ℕ) : ZMod p)) := by
  have inj : Function.Injective (fun a : Fin p => ((a : ℕ) : ZMod p)) := by
    intro a b h
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at this
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this)
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp [ZMod.card]⟩

def rd {p : ℕ} {R : Type} (M : Matrix (ZMod p) (ZMod p) R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun a b : Fin p => M (a : ℕ) (b : ℕ)

theorem reindexZMod_mul {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (M N : Matrix (ZMod p) (ZMod p) R) :
    rd (M * N) = rd M * rd N :=
  Matrix.submatrix_mul M N _ _ _ (cast_bij p)

theorem reindexZMod_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] :
    rd (1 : Matrix (ZMod p) (ZMod p) R) = 1 :=
  Matrix.submatrix_one _ (cast_bij p).1

end ArtinGaloisProofs.ContinuousLimitLiftTransfer
