import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Triangular
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module
open scoped Classical
theorem mem_coboundaries_iff_exists_mul_sub_one {A U : Type} [CommRing A] [Group U] {θ : U →* A} {c} : c ∈ TwistedCoboundaries θ ↔ ∃ a, ∀ x, c x = a * (θ x - 1) := mem_span_singleton.trans (exists_congr fun _ => eq_comm.trans funext_iff)
section
variable {A U S : Type} [CommRing A] [Group U] [Fintype S] {ρ : U → Matrix S S A} {r : S → ℕ} {o : S} {θ : U →* A} (t : Tri r ρ) (z : r o = 0) (d : ∀ x, ρ x o o = θ x)
include t z d
theorem mem_coboundaries_iff_entry_matrixCoboundary {c} : c ∈ TwistedCoboundaries θ ↔ ∃ b ∈ MatrixCoboundaries₂ ρ, (b · o) = c := by
  have q : ∀ a x, (ρ x *ᵥ a - a) o = a o * (θ x - 1) := fun a x => by rw [Pi.sub_apply, tri_mv t (by omega), d]; ring
  exact mem_coboundaries_iff_exists_mul_sub_one.trans ⟨fun ⟨a, h⟩ => ⟨_, mem_matrixCoboundaries_iff.2 ⟨fun _ => a, fun _ => rfl⟩, funext fun x => (q _ x).trans (h x).symm⟩, fun ⟨b, m, h⟩ => (mem_matrixCoboundaries_iff.1 m).elim fun a e => ⟨a o, fun x => by rw [← h, ← q, ← e]⟩⟩
theorem mem_matrixCoboundaries_of_entry_mem {M : Submodule A (U → S → A)} (l : MatrixCoboundaries₂ ρ ≤ M) (h : ∀ b ∈ M, (b · o) = 0 → b ∈ MatrixCoboundaries₂ ρ) {b} (m : b ∈ M) (c : (b · o) ∈ TwistedCoboundaries θ) : b ∈ MatrixCoboundaries₂ ρ :=
  ((mem_coboundaries_iff_entry_matrixCoboundary t z d).1 c).elim fun a e => (sub_mem_iff_left _ e.1).1 (h _ (sub_mem m (l e.1)) (sub_eq_zero.2 e.2.symm))
end
section
variable {B U S T : Type} [CommRing B] [Fintype S] (ρ : U → Matrix S S B) (y : U) {n : ℕ}
def nq : End B (U → S → B) := (ρ y - 1).det • 1 - (LinearMap.pi fun x => ((ρ x - 1) * (ρ y - 1).adjugate).mulVecLin) ∘ₗ .proj y
theorem nq_eq_zero_of_mem_matrixCoboundaries {b} (m : b ∈ MatrixCoboundaries₂ ρ) : nq ρ y b = 0 := by
  obtain ⟨a, rfl⟩ := m
  funext x
  show (ρ y - 1).det • (ρ x - 1) *ᵥ a - ((ρ x - 1) * _) *ᵥ (ρ y - 1) *ᵥ a = 0
  rw [mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, sub_self]
theorem det_smul_mem_matrixCoboundaries {b} (m : nq ρ y b = 0) : (ρ y - 1).det • b ∈ MatrixCoboundaries₂ ρ := ⟨(ρ y - 1).adjugate *ᵥ b y, funext fun x => by simpa [nq, sub_eq_zero, eq_comm] using congrFun m x⟩
def rla (k : U → U) (a a' : Fin n → B) (M : Type) [AddCommGroup M] [Module B M] : (Fin n → U → M) →ₗ[B] U → M := LinearMap.funLeft B M k ∘ₗ (Fintype.bilinearCombination B B).flip a - (Fintype.bilinearCombination B B).flip a'
theorem relationMap_apply (k : U → U) (a a' : Fin n → B) {M : Type} [AddCommGroup M] [Module B M] (b : Fin n → U → M) : rla k a a' M b = (∑ i, a i • b i) ∘ k - ∑ i, a' i • b i := rfl
def Tq (o : S) (c : Fin n → U → B) (k : T → U → U) (a a' : T → Fin n → B) : ((Fin n → U → S → B) × B) →ₗ[B] (Fin n × U ⊕ T × U × S) → B where
  toFun s := Sum.elim (fun q => s.1 q.1 q.2 o - s.2 * c q.1 q.2) fun q => nq ρ y (rla (k q.1) (a q.1) (a' q.1) _ s.1) q.2.1 q.2.2
  map_add' _ _ := by ext (j | j) <;> simp; ring
  map_smul' _ _ := by ext (j | j) <;> simp; ring
theorem Tq_eq_zero_iff {o c k} {a a' : T → Fin n → B} {s} : Tq ρ y o c k a a' s = 0 ↔ (∀ i, (s.1 i · o) = s.2 • c i) ∧ ∀ t, nq ρ y (rla (k t) (a t) (a' t) _ s.1) = 0 := by simp [Tq, funext_iff, sub_eq_zero]
theorem Tq_map_ringHom {C : Type} [CommRing C] (e : B →+* C) (o c k) (a a' : T → Fin n → B) (s) : Tq (fun x => (ρ x).map e) y o (e ∘ c ·) k (e ∘ a ·) (e ∘ a' ·) (fun i x => e ∘ s.1 i x, e s.2) = e ∘ Tq ρ y o c k a a' s := by
  have q : ∀ x, (ρ x).map e - 1 = e.mapMatrix (ρ x - 1) := fun x => by rw [map_sub, map_one]; rfl
  have w : ∀ b, nq (fun x => (ρ x).map e) y (fun x => e ∘ b x) = fun x => e ∘ nq ρ y b x := fun b => funext₂ fun x T => by
    show ((ρ y).map e - 1).det * _ - ((((ρ x).map e - 1) * ((ρ y).map e - 1).adjugate) *ᵥ _) T = e (_ * _ - (_ *ᵥ _) T)
    rw [q, q, ← RingHom.map_adjugate, ← RingHom.map_det, ← map_mul, map_sub, map_mul e, RingHom.map_mulVec]; rfl
  ext (j | j)
  · simp [Tq]
  exact congrFun₂ ((congrArg _ (funext₂ fun x T => by simp [relationMap_apply])).trans (w _)) _ _
end
theorem map_mem_of_mem_span_of_forall {C E F : Type} [CommRing C] [AddCommGroup E] [Module C E] [AddCommGroup F] [Module C F] {T : Set E} {w} (m : w ∈ span C T) (l : E →ₗ[C] F) (P : Submodule C F) (h : ∀ s ∈ T, l s ∈ P) : l w ∈ P := (span_le (p := P.comap l)).2 h m
def vm {A C U S : Type} [CommRing A] [CommRing C] (e : A →+* C) (M : Submodule A (U → S → A)) : Submodule C (U → S → C) := span C ((fun b x => e ∘ b x) '' (M : Set (U → S → A)))
variable {p : ℕ} [Fact p.Prime] {U V S J : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V] [Fintype S] [Fintype J] {r : S → ℕ} {o : S} {N : Set (U → U)}
section
variable {ρ : U → Matrix S S ℂ_[p]} {θ : S → Pt p U} {Y : Submodule ℂ_[p] (U → ℂ_[p])} (t : Tri r ρ) (d : ∀ x T, ρ x T T = θ T x) (n : ∀ T, θ T ≠ 1) (h : ∀ T ≠ o, HasNoInvariantMap N (θ o) (θ T) Y)
include t d n h
theorem snd_mem_matrixCoboundaries (Γ : Submodule ℂ_[p] ((U → ℂ_[p]) × (U → S → ℂ_[p]))) (a : ∀ c ∈ Y, ∃ b, (c, b) ∈ Γ) (b : ∀ b ∈ MatrixCoboundaries₂ ρ, (0, b) ∈ Γ)
    (c : ∀ w ∈ Γ, w.1 ∈ Y ∧ w.2 ∈ MatrixCocycles₃ ρ ∧ (w.2 · o) ∈ TwistedCoboundaries (θ o) ∧ (w.1 ∈ TwistedCoboundaries (θ o) → w.2 ∈ MatrixCoboundaries₂ ρ) ∧ ∀ k ∈ N, (w.1 ∘ k, w.2 ∘ k) ∈ Γ) : ∀ w ∈ Γ, w.2 ∈ MatrixCoboundaries₂ ρ := by
  have s : ∀ {u v w}, (u, v) ∈ Γ → w ∈ MatrixCoboundaries₂ ρ → (u, v - w) ∈ Γ := fun x y => by simpa using sub_mem x (b _ y)
  suffices H : ∀ m, ∀ v ∈ {v | ∃ u, (u, v) ∈ Γ}, ∃ w ∈ MatrixCoboundaries₂ ρ, ∀ x J, r J < m → RingHom.id _ ((v - w) x J) = 0 from fun w m => (H (Finset.univ.sup r + 1) w.2 ⟨_, m⟩).elim fun v u =>
    sub_eq_zero.1 (funext₂ fun x J => u.2 x J (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ J)))) ▸ u.1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    refine tri_ind t _ _ (fun _ u _ v => u.imp fun _ u => s u v) m fun T l v ⟨u, e⟩ z => ?_
    simp only [d]
    refine mem_coboundaries_iff_exists_mul_sub_one.1 (show (v · T) ∈ _ from ?_)
    obtain rfl | q := eq_or_ne T o
    · exact (c _ e).2.2.1
    let G := Γ ⊓ ⨅ x, ⨅ J, ⨅ _ : r J < r T, LinearMap.ker (.proj J ∘ₗ .proj x ∘ₗ .snd ℂ_[p] _ _)
    have g : ∀ w, w ∈ G ↔ w ∈ Γ ∧ ∀ x J, r J < r T → w.2 x J = 0 := fun w => by simp [G]
    refine h T q (G.map (.prodMap .id (.compLeft (.proj T) U))) (fun y m => (a y m).elim fun v m => (ih _ l v ⟨_, m⟩).elim fun w i => ⟨_, (y, v - w), (g _).2 ⟨s m i.1, i.2⟩, rfl⟩) ?_ _ ⟨(u, v), (g _).2 ⟨e, z⟩, rfl⟩
    rintro _ ⟨w, m, rfl⟩
    obtain ⟨m, z⟩ := (g w).1 m
    exact ⟨(c w m).1, coord_mem_cocycles_of_triangular t (c w m).2.1 (d · T) z, fun y => mem_coboundaries_iff_exists_mul_sub_one.2 ((tri_top t (fun T => by simpa [d] using DFunLike.ne_iff.1 (n T)) ((c w m).2.2.2.1 y) T z).imp fun a e x => (e x).trans (by rw [d])),
      fun k i => ⟨_, (g _).2 ⟨(c w m).2.2.2.2 k i, fun x => z _⟩, rfl⟩⟩
theorem isInvariantSectionGraph_le (z : r o = 0) (f : ∀ k ∈ N, ρ ∘ k = ρ) {M M'} (m : IsInvariantSectionGraph ρ N o Y M) (m' : IsInvariantSectionGraph ρ N o Y M') : M ≤ M' := by
  let π := (LinearMap.proj o : (S → ℂ_[p]) →ₗ[ℂ_[p]] _).compLeft U
  have i := fun {M} (m : IsInvariantSectionGraph ρ N o Y M) {b} => mem_matrixCoboundaries_of_entry_mem t z (d · o) m.1 (fun b u => (m.2.2.2 b u).1) (b := b)
  let Γ := (M.prod M').map (.prod (π ∘ₗ .snd _ _ _) (.fst ℂ_[p] _ _ - .snd _ _ _)) ⊓ (TwistedCoboundaries (θ o)).comap (π ∘ₗ .snd _ _ _)
  have q : ∀ b ∈ M, ∀ b' ∈ M', π b = π b' → (π b', b - b') ∈ Γ := fun b u b' v e => ⟨⟨(b, b'), ⟨u, v⟩, rfl⟩, show π (b - b') ∈ TwistedCoboundaries _ by rw [map_sub, e, sub_self]; exact zero_mem _⟩
  intro b u
  obtain ⟨b', v, e⟩ := (m'.2.2.1 _).1 ((m.2.2.1 _).2 ⟨b, u, rfl⟩)
  refine (sub_mem_iff_left _ v).1 (m'.1 (snd_mem_matrixCoboundaries t d n h Γ (fun c y => ((m.2.2.1 c).1 y).elim fun b u => ((m'.2.2.1 c).1 y).elim fun b' v => ⟨_, (show π b' = c from v.2) ▸ q b u.1 b' v.1 (u.2.trans v.2.symm)⟩)
    (fun b y => ⟨⟨(b, 0), ⟨m.1 y, zero_mem _⟩, by simp⟩, (mem_coboundaries_iff_entry_matrixCoboundary t z (d · o)).2 ⟨b, y, rfl⟩⟩) ?_ _ (q b u b' v e.symm)))
  rintro _ ⟨⟨⟨b, b'⟩, ⟨u, v⟩, rfl⟩, e⟩
  exact ⟨(m'.2.2.1 _).2 ⟨b', v, rfl⟩, sub_mem (m.2.1 u) (m'.2.1 v), e, fun y => sub_mem (i m u (show π b ∈ _ by simpa using (TwistedCoboundaries (θ o)).add_mem (x := π (b - b')) (y := π b') e y)) (i m' v y),
    fun k y => ⟨⟨(b ∘ k, b' ∘ k), ⟨(m.2.2.2 b u).2 k y, (m'.2.2.2 b' v).2 k y⟩, rfl⟩, ((mem_coboundaries_iff_entry_matrixCoboundary t z (d · o)).1 e).elim fun c w => (mem_coboundaries_iff_entry_matrixCoboundary t z (d · o)).2 ⟨c ∘ k, f k y ▸ precomp_mem_matrixCoboundaries k w.1, congrArg (· ∘ k) w.2⟩⟩⟩
end
end ProPGrothendieck.VirtuallySolubleAction
