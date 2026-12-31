import Gln.ArtinConjecture.AllFields.CharacterSpaces.EtaleCoordinates
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.GaloisPoints.JacobianCriterion
namespace ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
open ArtinSoluble CA IsLocalRing Function
variable {p : ℕ} {W R R₀ K ι : Type} [CommRing W] [CommRing R] [CommRing R₀] [Field K] {J L : Ideal R} {f f' : W → R}

structure HomMod (J : Ideal R) (f : W → R) : Prop where
  one : f 1 - 1 ∈ J
  add : ∀ a b, f (a + b) - (f a + f b) ∈ J
  mul : ∀ a b, f (a * b) - f a * f b ∈ J

theorem homMod_iff (q : R →+* R₀) : HomMod (RingHom.ker q) f ↔ ∃ g : W →+* R₀, ∀ a, q (f a) = g a := by
  refine ⟨fun ⟨a, b, c⟩ => ?_, fun ⟨g, e⟩ => by constructor <;> simp [e]⟩
  simp only [RingHom.sub_mem_ker_iff, map_one, map_add, map_mul] at a b c
  exact ⟨.mk' ⟨⟨q ∘ f, a⟩, c⟩ b, fun _ => rfl⟩

theorem HomMod.mono (h : HomMod J f) (l : J ≤ L) : HomMod L f := ⟨l h.1, fun _ _ => l (h.2 _ _), fun _ _ => l (h.3 _ _)⟩
theorem HomMod.inf (h : HomMod J f) (k : HomMod L f) : HomMod (J ⊓ L) f := ⟨⟨h.1, k.1⟩, fun _ _ => ⟨h.2 _ _, k.2 _ _⟩, fun _ _ => ⟨h.3 _ _, k.3 _ _⟩⟩
theorem HomMod.congr (h : HomMod J f) (e : ∀ a, f a - f' a ∈ J) : HomMod J f' := by
  rw [← J.mk_ker, homMod_iff] at h ⊢
  simpa only [fun a => Ideal.Quotient.eq.2 (e a)] using h

variable (p W) in
def Smooth : Prop := ∀ (B : Type) [CommRing B] (N : Ideal B), IsNilpotent (p : B) → IsNilpotent N → ∀ f : W →+* B ⧸ N,
  ∃ g : W →+* B, (Ideal.Quotient.mk N).comp g = f

theorem Smooth.step (h : Smooth p W) (hf : HomMod J f) (sq : J ^ 2 ≤ L) (hp : (p : R) ∈ L.radical) : ∃ f', HomMod L f' ∧ ∀ a, f' a - f a ∈ J := by
  obtain ⟨g, e⟩ := (homMod_iff ((Ideal.Quotient.mk (J.map (Ideal.Quotient.mk L))).comp (Ideal.Quotient.mk L))).1
    (hf.mono fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m))
  obtain ⟨g, rfl⟩ := h _ _ (hp.imp fun k m => by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
    ⟨2, by rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le sq⟩ g
  choose c m e using fun a => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (Ideal.Quotient.eq.1 (e a))
  refine ⟨f - c, ?_, by simpa using m⟩
  simpa using (homMod_iff (f := f - c) (Ideal.Quotient.mk L)).2 ⟨g, by simp [e]⟩

theorem Smooth.lift (h : Smooth p W) [IsCNL R] [CharP K p] [Fintype ι] {q : R →+* R₀} (su : Surjective q) {r : R₀ →+* K} (sr : Surjective r)
    (f₀ : W →+* R₀) (w : ι → W) (ind : ∀ c : ι → K, ∃ D, Sheet.IsDer (r.comp f₀) D ∧ ∀ i, D (w i) = c i) (v : ι → R)
    (hv : ∀ i, q (v i) = f₀ (w i)) : ∃ f : W →+* R, q.comp f = f₀ ∧ ∀ i, f (w i) = v i := by
  classical
  have ker := ker_eq_maximalIdeal (r.comp q) (sr.comp su)
  have jac := maximalIdeal_le_jacobson (⊥ : Ideal R)
  have : IsAdicComplete (maximalIdeal R) R := inferInstance
  generalize maximalIdeal R = 𝔪 at ker jac this
  have mem (a) : a ∈ 𝔪 ↔ r (q a) = 0 := by rw [← ker]; rfl
  choose D hD dw using fun i => ind (Pi.single i 1)
  choose d hd using fun i a => (sr.comp su (D i a) : ∃ x, r (q x) = _)
  simp only [comp] at hd
  let Inv (k : ℕ) (f : W → R) := HomMod (𝔪 ^ (k + 1)) f ∧ (∀ a, q (f a) = f₀ a) ∧ ∀ i, v i - f (w i) ∈ 𝔪 ^ (k + 1)
  have step (k f) : Inv k f → ∃ f', Inv (k + 1) f' ∧ ∀ a, f' a - f a ∈ 𝔪 ^ (k + 1) := by
    rintro ⟨hf, qf, vf⟩
    obtain ⟨g, hg, c⟩ := h.step (L := 𝔪 ^ (k + 2)) (hf.inf ((homMod_iff q).2 ⟨f₀, qf⟩))
      ((Ideal.pow_right_mono inf_le_left 2).trans (by rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega)))
      ⟨_, Ideal.pow_mem_pow (by simp [mem]) _⟩
    have qg (a) : q (g a) = f₀ a := ((RingHom.sub_mem_ker_iff q).1 (c a).2).trans (qf a)
    obtain ⟨e, he⟩ : ∃ e : ι → R, ∀ i, e i = v i - g (w i) := ⟨_, fun _ => rfl⟩
    have me (i) : e i ∈ 𝔪 ^ (k + 1) := by simpa [he] using sub_mem (vf i) (c (w i)).1
    obtain ⟨g', hg'⟩ : ∃ g' : W → R, ∀ a, g' a = g a + ∑ i, d i a * e i := ⟨_, fun _ => rfl⟩
    have qg' (a) : q (g' a) = f₀ a := by simp [hg', he, qg, hv]
    have key {x y : R} (m : x ∈ 𝔪 ^ (k + 2)) (u : ι → R) (hu : ∀ i, r (q (u i)) = 0) (e : y = x + ∑ i, u i * e i) : y ∈ 𝔪 ^ (k + 2) :=
      e ▸ add_mem m (sum_mem fun i _ => by rw [pow_succ']; exact Ideal.mul_mem_mul ((mem _).2 (hu i)) (me i))
    refine ⟨g', ⟨⟨key hg.one (d · 1) (fun i => by rw [hd, (hD i).one]) ?_,
      fun a b => key (hg.add a b) (fun i => d i (a + b) - d i a - d i b) (fun i => by simp [hd, (hD i).add]) ?_,
      fun a b => key (hg.mul a b) (fun i => d i (a * b) - g a * d i b - g' b * d i a) (fun i => by simp [hd, (hD i).mul, qg, qg']) ?_⟩, qg',
      fun l => key (zero_mem _) (fun i => (if l = i then 1 else 0) - d i (w l)) (fun i => by simp [hd, dw, Pi.single_apply]) ?_⟩, fun a => ?_⟩
    iterate 3 (simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hg']; ring)
    · simp [sub_mul, hg', he l, sub_sub]
    · rw [hg', add_sub_right_comm]; exact add_mem (c a).1 (sum_mem fun i _ => Ideal.mul_mem_left _ _ (me i))
  choose! nx hn cn using step
  choose f hf using fun a => su (f₀ a)
  let s (k : ℕ) : W → R := k.rec f nx
  have hs (k) : Inv k (s k) := by
    induction k with
    | zero => exact ⟨by constructor <;> simp [s, mem, hf], hf, by simp [s, mem, hf, hv]⟩
    | succ k ih => exact hn k _ ih
  have le (k : ℕ) := Ideal.pow_le_pow_right (I := 𝔪) k.le_succ
  choose l hl using fun a => AdicCompletionLimits.exists_lim 𝔪 ⊥ (s · a) fun k => Ideal.mem_sup_right (le k (cn k _ (hs k) a))
  simp only [bot_sup_eq] at hl
  have z {x} (m : ∀ k : ℕ, x ∈ 𝔪 ^ k) : x ∈ RingHom.ker (RingHom.id R) := AdicCompletionLimits.mem_of_forall jac fun k => Ideal.mem_sup_right (m k)
  have hom (k) := ((hs k).1.mono (le k)).congr (hl · k)
  obtain ⟨g, e⟩ := (homMod_iff (f := l) _).1 ⟨z fun k => (hom k).1, fun a b => z fun k => (hom k).2 a b, fun a b => z fun k => (hom k).3 a b⟩
  obtain rfl : l = g := funext e
  refine ⟨g, RingHom.ext fun a => .trans ((RingHom.sub_mem_ker_iff q).1 (AdicCompletionLimits.mem_of_forall jac fun k => ?_)).symm (hf a),
    fun i => (sub_eq_zero.1 (z fun k => by simpa using add_mem (le k ((hs k).2.2 i)) (hl (w i) k) : v i - g (w i) ∈ _)).symm⟩
  simpa using Submodule.add_mem_sup ((RingHom.sub_mem_ker_iff q).2 ((hf a).trans ((hs k).2.1 a).symm)) (hl a k)

end ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
