import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Descent
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Surface
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
namespace ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
open ArtinSoluble.CA IsLocalRing
variable {A V C ι : Type} [CommRing A] [CommRing V] [CommRing C] [Fintype ι] {n : ℕ} {τ : Fin (n + 1) → A} {q : A →+* V}

theorem map_init (h : q (τ (.last n)) = 0) : (ideal τ).map q = ideal (q ∘ Fin.init τ) := by
  rw [Box.map_ideal]
  exact le_antisymm (Box.ideal_le.2 (Fin.lastCases (by simp [h]) (Box.mem_ideal (q ∘ Fin.init τ)))) (Box.ideal_le.2 fun i => Box.mem_ideal (q ∘ τ) i.castSucc)

theorem dvd_iff_mem (su : Function.Surjective q) {u a f : A} (k : RingHom.ker q = .span {u}) : q a ∣ q f ↔ f ∈ Ideal.span {a, u} := by
  rw [Ideal.span_insert, ← k, ← Ideal.comap_map_of_surjective' q su, Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem frame_init (h : IsFrame τ) (su : Function.Surjective q) (k : RingHom.ker q = .span {τ (.last n)}) : IsFrame (q ∘ Fin.init τ) :=
  Box.frame_quot h (Fin.castSucc_injective n) q su (by
    rw [k, show (Set.range (@Fin.castSucc n))ᶜ = {.last n} from Set.ext fun i => Fin.exists_castSucc_eq.not_left, Set.image_singleton])

variable [IsNoetherianRing A] [IsLocalRing A] [IsNoetherianRing C] [IsLocalRing C] {c : A →+* C}

theorem prime_of_frame {σ : ι → A} (h : IsFrame σ) (i) : Prime (σ i) :=
  (Ideal.span_singleton_prime (by simpa using Box.frame_notMem h (Set.notMem_empty i))).1 (by simpa using Box.frame_prime h {i})

variable (τ c) in
structure Cmp : Prop where
  frame : IsFrame τ
  max : (ideal τ).map c = maximalIdeal C
  pow : ∀ k : ℕ, (maximalIdeal C ^ k).comap c = ideal τ ^ k ⊔ Ideal.span {τ (.last n)}
  dense : ∀ r, RegAt c (maximalIdeal C) (ideal τ) r

theorem last_le : Ideal.span {τ (.last n)} ≤ ideal τ := (Ideal.span_singleton_le_iff_mem _).2 (Box.mem_ideal _ _)

theorem exists_cmp (h : IsFrame τ) : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (c : A →+* C), Cmp τ c := by
  obtain ⟨V, _, _, _, q, -, su, k⟩ := AdicCompletionLimits.exists_quot (last_le.trans (le_maximalIdeal h.prime.ne_top))
  have fr := frame_init h su k
  have e := map_init (τ := τ) (k.ge (Ideal.mem_span_singleton_self _))
  have := fr.prime
  obtain ⟨C, _, c, H⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion (ideal (q ∘ Fin.init τ)) (ideal (q ∘ Fin.init τ)).primeCompl
  obtain ⟨_, m, cm⟩ := H.isLocalRing le_rfl
  have := H.noetherian
  have : IsAdicComplete (maximalIdeal C) C := m ▸ H.complete
  refine ⟨C, _, {}, c.comp q, h, by rw [← Ideal.map_map, e, m], fun d => ?_, fun r d => ?_⟩
  · rw [← k, ← Ideal.comap_map_of_surjective' q su, ← Ideal.comap_comap, Ideal.map_pow, e, ← m, ← Ideal.map_pow]
    refine congrArg _ (le_antisymm (fun x hx => ?_) Ideal.le_comap_map)
    obtain ⟨s, hs, hx⟩ := CollisionDescent.memAt_of_flat H.flat hx
    exact fr.mem_of_mul_mem (cm ▸ hs) hx
  · obtain ⟨s, hs, a, ha⟩ := H.dense r d
    obtain ⟨s, rfl⟩ := su s
    obtain ⟨a, rfl⟩ := su a
    exact ⟨s, fun u => hs (e.le (Ideal.mem_map_of_mem q u)), a, m ▸ ha⟩

namespace Cmp
variable (h : Cmp τ c)
include h

theorem last : c (τ (.last n)) = 0 := AdicCompletionLimits.mem_of_forall (J := ⊥) (maximalIdeal_le_jacobson _) fun k =>
  Ideal.mem_sup_right ((h.pow k).ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))

theorem comap : (maximalIdeal C).comap c = ideal τ := by simpa only [pow_one, sup_eq_left.2 (last_le (τ := τ))] using h.pow 1

theorem ideal_eq : ideal (c ∘ Fin.init τ) = maximalIdeal C := (map_init h.last).symm.trans h.max

theorem memAt {J : Ideal A} {x} (m : c x ∈ J.map c) : ∃ s ∉ ideal τ, s * x ∈ J ⊔ Ideal.span {τ (.last n)} := by
  have pr := h.frame.prime
  have (k : ℕ) {y} (hy : y ∈ J.map c) : ∃ s ∉ ideal τ, ∃ r ∈ J, c s * y - c r ∈ maximalIdeal C ^ k := by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨r, hr, rfl⟩ := hy; exact ⟨1, Ideal.one_notMem _, r, hr, by simp⟩
    | zero => exact ⟨1, Ideal.one_notMem _, 0, zero_mem _, by simp⟩
    | add y z _ _ u v =>
      obtain ⟨s, hs, r, hr, u⟩ := u
      obtain ⟨s', hs', r', hr', v⟩ := v
      refine ⟨_, pr.mul_notMem hs hs', _, add_mem (J.mul_mem_left s' hr) (J.mul_mem_left s hr'), ?_⟩
      convert add_mem (Ideal.mul_mem_left _ (c s') u) (Ideal.mul_mem_left _ (c s) v) using 1
      simp only [map_mul, map_add]; ring
    | smul a y _ u =>
      obtain ⟨s, hs, r, hr, u⟩ := u
      obtain ⟨s', hs', r', v⟩ := h.dense a k
      refine ⟨_, pr.mul_notMem hs hs', _, J.mul_mem_left r' hr, ?_⟩
      convert add_mem (Ideal.mul_mem_left _ (c r') u) (Ideal.mul_mem_left _ (c s * y) v) using 1
      simp only [map_mul, smul_eq_mul]; ring
  have E := IsLocalization.algebraMap_mem_map_algebraMap_iff (ideal τ).primeCompl (Localization.AtPrime (ideal τ))
  refine (E _ x).1 (AdicCompletionLimits.mem_of_forall (maximalIdeal_le_jacobson _) fun k => ?_)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← Ideal.map_sup, E, sup_right_comm, sup_assoc, ← h.pow]
  obtain ⟨s, hs, r, hr, u⟩ := this k m
  exact ⟨s, hs, Submodule.mem_sup.2 ⟨r, hr, s * x - r, by simpa using u, by ring⟩⟩

theorem facts : IsCoord (c ∘ Fin.init τ) ∧ RingHom.ker c = .span {τ (.last n)} ∧
    ∀ i (k : ℕ) s, c (Fin.init τ i) ^ k ∣ c s ↔ s ∈ Ideal.span {Fin.init τ i ^ k, τ (.last n)} := by
  obtain ⟨V, _, _, _, q, -, su, k⟩ := AdicCompletionLimits.exists_quot (last_le.trans (le_maximalIdeal h.frame.prime.ne_top))
  have fr := frame_init h.frame su k
  have := Box.frame_isDomain fr
  have H (J : Ideal A) (x) (m : c x ∈ J.map c) : ∃ s ∉ ideal (q ∘ Fin.init τ), s * q x ∈ J.map q := by
    obtain ⟨s, hs, m⟩ := h.memAt m
    refine ⟨q s, ?_, by rwa [← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' q su, k]⟩
    rwa [← map_init (k.ge (Ideal.mem_span_singleton_self _)), ← Ideal.mem_comap, Ideal.comap_map_of_surjective' q su, k, sup_eq_left.2 last_le]
  have fc : IsFrame (c ∘ Fin.init τ) := Box.isFrame_of (by rw [h.ideal_eq]; infer_instance) fun d f m => h.ideal_eq.ge fun u => by
    rw [Ideal.unit_mul_mem_iff_mem _ u, ← Box.map_mon, ← Box.map_box] at m
    obtain ⟨s, hs, m⟩ := H _ _ m
    rw [Box.map_mon, Box.map_box] at m
    exact hs (Box.mem_of_mul_mon fr m)
  refine ⟨Surf.isCoord_of_height h.ideal_eq ?_, le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 h.last), fun i d x => ⟨fun m => ?_, fun m => ?_⟩⟩
  · rw [← h.ideal_eq]
    exact le_add_self.trans (Box.frame_height fc Function.injective_id (.id C) (c ∘ Fin.init τ) rfl)
  · obtain ⟨s, hs, m⟩ := H ⊥ x (by simpa using hx)
    rw [Ideal.map_bot] at m
    exact k.le ((mul_eq_zero.1 m).resolve_left fun e => hs (e ▸ zero_mem _))
  · obtain ⟨s, hs, m⟩ := H (.span {Fin.init τ i ^ d}) x (by rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow])
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow] at m
    rw [← dvd_iff_mem su k, map_pow]
    exact (prime_of_frame fr i).pow_dvd_of_dvd_mul_left d (fun u => hs (Ideal.mem_of_dvd _ u (Box.mem_ideal _ i))) m
  · obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 m
    simp [h.last]
end Cmp

theorem ker_of_frame (m : ideal τ = maximalIdeal A) (z : c (τ (.last n)) = 0) (fr : IsFrame (c ∘ Fin.init τ)) : RingHom.ker c = .span {τ (.last n)} ∧
    ∀ i (k : ℕ) s, c (Fin.init τ i) ^ k ∣ c s ↔ s ∈ Ideal.span {Fin.init τ i ^ k, τ (.last n)} := by
  obtain ⟨V, _, _, _, q, -, su, k⟩ := AdicCompletionLimits.exists_quot (last_le.trans m.le)
  obtain ⟨j, rfl⟩ := AdicCompletionLimits.exists_factor (g := c) su (k.trans_le ((Ideal.span_singleton_le_iff_mem _).2 z))
  have e : ideal (q ∘ Fin.init τ) = maximalIdeal V := by
    rw [← map_init (k.ge (Ideal.mem_span_singleton_self _)), m, map_maximalIdeal_of_surjective q su]
  replace fr : IsFrame (j ∘ q ∘ Fin.init τ) := fr
  have le : (ideal (j ∘ q ∘ Fin.init τ)).comap j ≤ maximalIdeal V := le_maximalIdeal (Ideal.comap_ne_top _ fr.prime.ne_top)
  have H (M : Set (Fin n → ℕ)) (x) (hx : j x ∈ (Ideal.span (Box.mon (q ∘ Fin.init τ) '' M)).map j) : x ∈ Ideal.span (Box.mon (q ∘ Fin.init τ) '' M) := by
    refine AdicCompletionLimits.mem_of_forall (maximalIdeal_le_jacobson _) fun d => ?_
    obtain ⟨s, hs, r, hr, u⟩ := RegAt.inAt_monomials fr le (fun y hy _ => ⟨1, Ideal.one_notMem _, y, e.ge (le hy), by simp⟩)
      (x := j x) (fun _ => ⟨1, Ideal.one_notMem _, x, by simp⟩) M hx d
    rw [← map_mul, ← map_sub] at u
    rw [← Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.1 hs), ← e]
    exact Submodule.mem_sup.2 ⟨r, hr, _, RegAux.mem_pow_of_map fr ((le.trans e.ge).antisymm fun _ => Box.map_mem j) u, by ring⟩
  refine ⟨le_antisymm (fun x hx => k.le (by simpa using H ∅ (q x) (by simpa using hx))) ((Ideal.span_singleton_le_iff_mem _).2 z), fun i d x => ?_⟩
  have := H {Pi.single i d} (q x)
  simp only [Ideal.map_span, Set.image_singleton, Box.mon_single, Ideal.mem_span_singleton, map_pow] at this
  rw [← dvd_iff_mem su k, map_pow]
  exact ⟨this, fun u => by simpa using map_dvd j u⟩

end ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
