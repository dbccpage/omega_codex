import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.CommutingOperators
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.f7_72
variable {L : Type} [Field L] {W : Type} [AddCommGroup W] [Module L W] {ι ι0 : Type} [Fintype ι] [Fintype ι0]
  [DecidableEq ι] [DecidableEq ι0]

structure Pres (Z Bs : Submodule L (ι → L)) (κ : (ι → L) →ₗ[L] W) : Prop where
  le : Bs ≤ Z
  ker : ∀ x ∈ Z, (κ x = 0 ↔ x ∈ Bs)

def Acts (Z : Submodule L (ι → L)) (κ : (ι → L) →ₗ[L] W) (M : Matrix ι ι L) (E : Module.End L W) : Prop :=
  ∀ x ∈ Z, M *ᵥ x ∈ Z ∧ κ (M *ᵥ x) = E (κ x)

theorem Acts.pow {Z : Submodule L (ι → L)} {κ : (ι → L) →ₗ[L] W} {M : Matrix ι ι L} {E : Module.End L W}
    (h : Acts Z κ M E) (a : L) : ∀ k : ℕ, Acts Z κ ((M - a • 1) ^ k) ((E - a • 1) ^ k) := by
  intro k
  induction k with
  | zero => intro x hx; simp [hx]
  | succ k ih =>
    intro x hx
    have h1 : (M - a • 1) *ᵥ x = M *ᵥ x - a • x := by rw [sub_mulVec, smul_mulVec, one_mulVec]
    have hz : (M - a • 1) *ᵥ x ∈ Z := h1 ▸ sub_mem (h x hx).1 (Submodule.smul_mem _ _ hx)
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ← mulVec_mulVec]; exact (ih _ hz).1
    · rw [pow_succ, pow_succ, ← mulVec_mulVec, (ih _ hz).2, Module.End.mul_apply, h1, map_sub, map_smul, (h x hx).2]
      simp

theorem exists_section {Z : Submodule L (ι → L)} {κ : (ι → L) →ₗ[L] W} {F : Submodule L W}
    (h : ∀ w ∈ F, ∃ x ∈ Z, κ x = w) : ∃ σ : W →ₗ[L] (ι → L), ∀ w ∈ F, σ w ∈ Z ∧ κ (σ w) = w := by
  let q : ↥(Z ⊓ F.comap κ) →ₗ[L] ↥F := (κ.comp (Z ⊓ F.comap κ).subtype).codRestrict F fun x => x.2.2
  have hq : Function.Surjective q := fun w => by
    obtain ⟨x, hx, e⟩ := h w.1 w.2
    exact ⟨⟨x, hx, show κ x ∈ F from e ▸ w.2⟩, Subtype.ext e⟩
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend ((Z ⊓ F.comap κ).subtype.comp r)
  refine ⟨σ, fun w hw => ?_⟩
  have e : σ w = (r ⟨w, hw⟩).1 := LinearMap.congr_fun hσ ⟨w, hw⟩
  rw [e]
  exact ⟨(r ⟨w, hw⟩).2.1, congrArg Subtype.val (LinearMap.congr_fun hr ⟨w, hw⟩)⟩

def Rel (Z : Submodule L (ι → L)) (κ : (ι → L) →ₗ[L] W) (Z0 : Submodule L (ι0 → L)) (κ0 : (ι0 → L) →ₗ[L] W)
    (m : Matrix ι ι L) (m0 : Matrix ι0 ι0 L) : Prop :=
  (∀ x ∈ Z, m *ᵥ x ∈ Z) ∧ (∀ x ∈ Z0, m0 *ᵥ x ∈ Z0) ∧ ∀ x ∈ Z, ∀ x0 ∈ Z0, κ x = κ0 x0 → κ (m *ᵥ x) = κ0 (m0 *ᵥ x0)

variable {Z Bs : Submodule L (ι → L)} {κ : (ι → L) →ₗ[L] W} {Z0 Bs0 : Submodule L (ι0 → L)} {κ0 : (ι0 → L) →ₗ[L] W}

theorem Rel.of_acts {m : Matrix ι ι L} {m0 : Matrix ι0 ι0 L} {E : Module.End L W} (h : Acts Z κ m E)
    (h0 : Acts Z0 κ0 m0 E) : Rel Z κ Z0 κ0 m m0 :=
  ⟨fun x hx => (h x hx).1, fun x hx => (h0 x hx).1, fun x hx x0 hx0 e => by rw [(h x hx).2, (h0 x0 hx0).2, e]⟩

theorem Rel.zero : Rel Z κ Z0 κ0 0 0 :=
  ⟨fun x _ => by simp, fun x _ => by simp, fun x _ x0 _ _ => by simp⟩

theorem Rel.add {m n : Matrix ι ι L} {m0 n0 : Matrix ι0 ι0 L} (h : Rel Z κ Z0 κ0 m m0) (h' : Rel Z κ Z0 κ0 n n0) :
    Rel Z κ Z0 κ0 (m + n) (m0 + n0) :=
  ⟨fun x hx => by rw [add_mulVec]; exact add_mem (h.1 x hx) (h'.1 x hx),
   fun x hx => by rw [add_mulVec]; exact add_mem (h.2.1 x hx) (h'.2.1 x hx),
   fun x hx x0 hx0 e => by rw [add_mulVec, add_mulVec, map_add, map_add, h.2.2 x hx x0 hx0 e, h'.2.2 x hx x0 hx0 e]⟩

theorem Rel.smul (a : L) {m : Matrix ι ι L} {m0 : Matrix ι0 ι0 L} (h : Rel Z κ Z0 κ0 m m0) :
    Rel Z κ Z0 κ0 (a • m) (a • m0) :=
  ⟨fun x hx => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (h.1 x hx),
   fun x hx => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (h.2.1 x hx),
   fun x hx x0 hx0 e => by rw [smul_mulVec, smul_mulVec, map_smul, map_smul, h.2.2 x hx x0 hx0 e]⟩

theorem Rel.mul {m n : Matrix ι ι L} {m0 n0 : Matrix ι0 ι0 L} (h : Rel Z κ Z0 κ0 m m0) (h' : Rel Z κ Z0 κ0 n n0) :
    Rel Z κ Z0 κ0 (m * n) (m0 * n0) :=
  ⟨fun x hx => by rw [← mulVec_mulVec]; exact h.1 _ (h'.1 x hx),
   fun x hx => by rw [← mulVec_mulVec]; exact h.2.1 _ (h'.2.1 x hx),
   fun x hx x0 hx0 e => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact h.2.2 _ (h'.1 x hx) _ (h'.2.1 x0 hx0) (h'.2.2 x hx x0 hx0 e)⟩

theorem Rel.lift {X : Type} {u : X → Matrix ι ι L} {u0 : X → Matrix ι0 ι0 L} (h : ∀ a, Rel Z κ Z0 κ0 (u a) (u0 a))
    (P : FreeAlgebra L X) : Rel Z κ Z0 κ0 (FreeAlgebra.lift L u P) (FreeAlgebra.lift L u0 P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    have h1 : Rel Z κ Z0 κ0 (1 : Matrix ι ι L) (1 : Matrix ι0 ι0 L) :=
      ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx, fun x hx x0 hx0 e => by simpa using e⟩
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact h1.smul r
  | grade1 a => simpa using h a
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add hb

variable (P : Pres Z Bs κ) (P0 : Pres Z0 Bs0 κ0) {F : Submodule L W} {G : Set (ι → L)} {G0 : Set (ι0 → L)}
  (hG : ∀ x, x ∈ G ↔ x ∈ Z ∧ κ x ∈ F) (hG0 : ∀ x, x ∈ G0 ↔ x ∈ Z0 ∧ κ0 x ∈ F)
  (hsur : ∀ w ∈ F, ∃ x ∈ Z, κ x = w) (hsur0 : ∀ w ∈ F, ∃ x ∈ Z0, κ0 x = w)
include P P0 hG hG0 hsur hsur0

theorem span_transfer {X : Type} (u : X → Matrix ι ι L) (u0 : X → Matrix ι0 ι0 L) (h : ∀ a, Rel Z κ Z0 κ0 (u a) (u0 a))
    (hs : ∀ f0 : Module.End L (ι0 → L), (∀ x ∈ G0, f0 x ∈ G0) → (∀ x ∈ Bs0, f0 x ∈ Bs0) →
      ∃ m0 ∈ Submodule.span L (Set.range u0), ∀ x ∈ G0, m0 *ᵥ x - f0 x ∈ Bs0)
    (f : Module.End L (ι → L)) (hfG : ∀ x ∈ G, f x ∈ G) (hfB : ∀ x ∈ Bs, f x ∈ Bs) :
    ∃ m ∈ Submodule.span L (Set.range u), ∀ x ∈ G, m *ᵥ x - f x ∈ Bs := by
  obtain ⟨σ, hσ⟩ := exists_section hsur
  obtain ⟨τ, hτ⟩ := exists_section hsur0
  have hsG : ∀ w ∈ F, σ w ∈ G := fun w hw => (hG _).2 ⟨(hσ w hw).1, by rw [(hσ w hw).2]; exact hw⟩
  obtain ⟨m0, hm0, hm⟩ := hs (τ ∘ₗ κ ∘ₗ f ∘ₗ σ ∘ₗ κ0) (fun x hx => by
    have h1 := ((hG _).1 (hfG _ (hsG _ ((hG0 x).1 hx).2))).2
    exact (hG0 _).2 ⟨(hτ _ h1).1, by simp only [LinearMap.comp_apply]; rw [(hτ _ h1).2]; exact h1⟩) (fun x hx => by
    simp [(P0.ker x (P0.le hx)).2 hx])
  have key : ∀ m0 ∈ Submodule.span L (Set.range u0), ∃ m ∈ Submodule.span L (Set.range u), Rel Z κ Z0 κ0 m m0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨a, rfl⟩ := hz; exact ⟨u a, Submodule.subset_span ⟨a, rfl⟩, h a⟩
    | zero => exact ⟨0, zero_mem _, Rel.zero⟩
    | add z w _ _ hz hw =>
      obtain ⟨m, hm, hr⟩ := hz
      obtain ⟨n, hn, hr'⟩ := hw
      exact ⟨m + n, add_mem hm hn, hr.add hr'⟩
    | smul a z _ hz =>
      obtain ⟨m, hm, hr⟩ := hz
      exact ⟨a • m, Submodule.smul_mem _ _ hm, hr.smul a⟩
  obtain ⟨m, hmS, hr⟩ := key m0 hm0
  refine ⟨m, hmS, fun x hx => ?_⟩
  obtain ⟨hxZ, hxF⟩ := (hG x).1 hx
  obtain ⟨ht, hte⟩ := hτ _ hxF
  have hd : σ (κ x) - x ∈ Bs := (P.ker _ (sub_mem (hσ _ hxF).1 hxZ)).1 (by rw [map_sub, (hσ _ hxF).2, sub_self])
  have hfd := (P.ker _ (P.le (hfB _ hd))).2 (hfB _ hd)
  rw [map_sub, map_sub, sub_eq_zero] at hfd
  have hfσ : f (σ (κ x)) ∈ G := hfG _ (hsG _ hxF)
  have hx0 : τ (κ x) ∈ G0 := (hG0 _).2 ⟨ht, by rw [hte]; exact hxF⟩
  have h2 := hm _ hx0
  have h3 := (P0.ker _ (P0.le h2)).2 h2
  simp only [LinearMap.comp_apply, map_sub, hte] at h3
  rw [(hτ _ ((hG _).1 hfσ).2).2, sub_eq_zero] at h3
  refine (P.ker _ (sub_mem (hr.1 x hxZ) ((hG _).1 (hfG x hx)).1)).1 ?_
  rw [map_sub, hr.2.2 x hxZ _ ht hte.symm, h3, hfd, sub_self]

end ArtinGaloisProofs.f7_72
