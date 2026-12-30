import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.JetMatrices
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open Matrix IsLocalRing FlagBlowupChart
variable {Λ D U B X : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing D] [CommRing B] [CommRing X] {S : Eis Λ U} {r h : ℕ} {y ℓ : Fin h → Λ}
  {Z : Set U} {σ : U} {C C' : Matrix (Fin 2) (Fin 2) Λ} {ψ : Λ →+* D} {φ : B →+* X}
local notation "z" => residue Λ
attribute [-simp] residue_eq_zero_iff

variable (S y ℓ Z σ) in
def Hilb : Prop := ∃ (η : Fin h → U) (τ : Fin 3 → U), (∀ i l, z (S.der (η i) (y l)) = if i = l then 1 else 0) ∧ (∀ i, τ i ∈ Z) ∧
  ∑ i, z (S.der (τ 0) (S.dL (η i))) *
    (z (S.der (τ 1) (S.dL σ)) * z (S.der (τ 2) (ℓ i)) - z (S.der (τ 2) (S.dL σ)) * z (S.der (τ 1) (ℓ i))) ≠ 0

theorem Shape.exists_row (H : Shape S y Z σ) (T : Two S C C') (col : ∀ i, C i 0 ∈ ideal y) (hb : Hilb S y ℓ Z σ) (m : ∀ i, z (ℓ i) = 0) :
    ∃ r₀ r₁, ∀ c : Fin h → Λ, ∑ i, c i * y i = r₀ * C 0 0 + r₁ * C 1 0 → ∀ k a, ∑ i, c i * ℓ i - k * S.dL a ∈ S.J ⊔ Ideal.span (S.dL '' Z) → IsUnit k := by
  obtain ⟨η, τ, du, hτ, ne⟩ := hb
  obtain ⟨v, e⟩ := T.exists_L
  refine ⟨v * S.der (τ 0) (C 1 1), -v * S.der (τ 0) (C 0 1), fun c hc k a mem => (residue_ne_zero_iff_isUnit _).1 fun k0 => ne ?_⟩
  have hc (i) : z (S.der (τ 0) (S.dL (η i))) = z (c i) := by
    have := congrArg (fun x => z (S.der (η i) x)) hc
    simp [H.mem, du, T.mem] at this
    simp [this, Eis.dL, e, T.mem, H.tan_col col (hτ _)]; ring
  let θ : Λ →+ ResidueField Λ := .mk' (fun x => z (S.der (τ 1) (S.dL σ)) * z (S.der (τ 2) x) - z (S.der (τ 2) (S.dL σ)) * z (S.der (τ 1) x))
    fun _ _ => by simp only [map_add]; ring
  have mul (c) {x} (h : z x = 0) : θ (c * x) = z c * θ x := by simp [θ, h]; ring
  let K : Ideal Λ := ⟨⟨⟨{x | z x = 0 ∧ θ x = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual [mul]⟩
  have hp : (S.p : Λ) ∈ K := ⟨by simpa using H.p_eq, by simp [θ]⟩
  have le : S.J ⊔ Ideal.span (S.dL '' Z) ≤ K := by
    refine sup_le (ConeAux.J_le.2 ⟨hp, ⟨T.map_L_eq_zero_and_map_dL_eq_zero.1, by simp [θ, ← Eis.dL.eq_1, T.map_L_eq_zero_and_map_dL_eq_zero]⟩, ?_⟩) (Ideal.span_le.2 ?_)
    · obtain ⟨_, _, e⟩ := H.sigma
      exact e ▸ add_mem (K.mul_mem_left _ ⟨T.map_L_eq_zero_and_map_dL_eq_zero.2 _, by simp [θ, mul_comm]⟩) (K.mul_mem_right _ hp)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨T.map_L_eq_zero_and_map_dL_eq_zero.2 _, by simp [θ, Eis.dL, e, T.mem, H.tan_col col (hτ _), H.tan_col col ht]⟩
  have := (le mem).2
  simp only [map_sub, map_sum, mul _ (m _), mul _ (T.map_L_eq_zero_and_map_dL_eq_zero.2 _), k0, zero_mul, sub_zero, ← hc] at this
  exact this

variable (G : S.Germ r (maximalIdeal Λ) ψ φ) {d : D} {b b' : B} {x x' : Λ}

variable (d b x) in
def Lead : Prop := ∃ γ, φ b - G.t * γ ∈ ideal (φ ∘ G.w) ∧ (S.p : D) ∣ G.ρ γ * d - ψ x

variable {G}
theorem Lead.zero : Lead G d 0 0 := ⟨0, by simp⟩
theorem Lead.add : Lead G d b x → Lead G d b' x' → Lead G d (b + b') (x + x') := fun ⟨γ, a, c⟩ ⟨γ', a', c'⟩ =>
  ⟨γ + γ', by convert add_mem a a' using 1; rw [map_add]; ring, by convert c.add c' using 1; simp only [map_add]; ring⟩
theorem Lead.mul (k : B) : Lead G d b x → Lead G d (k * b) (G.π k * x) := fun ⟨γ, a, c⟩ =>
  ⟨φ k * γ, by convert Ideal.mul_mem_left _ (φ k) a using 1; rw [map_mul]; ring, by
    convert c.mul_left (ψ (G.π k)) using 1; simp only [map_mul, G.comm]; ring⟩

theorem Lead.mem (h : Lead G d b x) (m : φ b ∈ ideal (φ ∘ G.w)) : x ∈ S.J := by
  obtain ⟨γ, a, e⟩ := h
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (sub_mem a m)
  have : γ ∈ G.𝔪 := Box.mem_of_sum_eq_zero G.frame (c := vecCons 0 (vecCons γ c)) (by
    simp only [Fin.sum_univ_succ, cons_val_zero, cons_val_succ, hc]; ring) 1
  obtain ⟨s, hs, m⟩ := G.site.generic x ((dvd_sub_right ((G.mem_𝔪_iff.1 this).mul_right d)).1 e)
  exact (Ideal.unit_mul_mem_iff_mem _ (not_not.1 hs)).1 m

variable [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsNoetherianRing X] [IsLocalRing X]
  (ample : S.Ample (maximalIdeal Λ) ψ (G.ρ ∘ G.γ)) (nodal : S.Nodal (maximalIdeal Λ))
include ample nodal

theorem exists_generator {y w : Fin h → B} {C : Matrix (Fin 2) (Fin 2) B} (H : Shape S (G.π ∘ y) Z σ) (T : Two S (C.map G.π) C')
    (col : ∀ i, C i 0 ∈ ideal y) (hb : Hilb S (G.π ∘ y) ℓ Z σ) (m : ∀ i, z (ℓ i) = 0) (lw : ∀ i, Lead G d (w i) (ℓ i))
    (lu : ∀ a, Lead G d (G.u a) (S.dL a)) : ∃ c : Fin h → B, ∑ i, c i * y i ∈ Ideal.span {C 0 0, C 1 0} ∧
      RingHom.ker (G.ρ.comp φ) ≤ Ideal.span (insert (∑ i, c i * w i) (G.u '' Z)) ⊔ (ideal (φ ∘ G.w)).comap φ := by
  have col' (i) : C.map G.π i 0 ∈ ideal (G.π ∘ y) := Box.map_mem G.π (col i)
  obtain ⟨r₀, r₁, R⟩ := G.π_onto.exists₂.1 (H.exists_row T col' hb m)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (add_mem (Ideal.mul_mem_left _ r₀ (col 0)) (Ideal.mul_mem_left _ r₁ (col 1)))
  obtain ⟨a, ha⟩ := H.exists_gen T col'
  have le := Eis.Germ.comap_ker_le rfl ample nodal _ ha
  have L (s : Finset (Fin h)) : Lead G d (∑ i ∈ s, c i * w i) (∑ i ∈ s, G.π (c i) * ℓ i) := by
    induction s using Finset.cons_induction with
    | empty => exact .zero
    | cons i s _ ih => simpa only [Finset.sum_cons] using ((lw i).mul _).add ih
  refine ⟨c, Ideal.mem_span_pair.2 ⟨_, _, hc.symm⟩, le.trans ?_⟩
  specialize L .univ
  generalize ∑ i, c i * w i = t at L
  have : φ t ∈ RingHom.ker G.ρ := by
    obtain ⟨γ, a, -⟩ := L
    rw [G.ker, Box.ideal_cons]; exact Ideal.mem_span_singleton_sup.2 ⟨γ, _, a, by ring⟩
  rw [Set.image_insert_eq] at le ⊢
  obtain ⟨_, hk, g, hg, rfl⟩ := Submodule.mem_sup.1 (@le t this)
  obtain ⟨k, f, hf, rfl⟩ := Ideal.mem_span_insert.1 hk
  obtain ⟨x, hx, L'⟩ : ∃ x ∈ Ideal.span (S.dL '' Z), Lead G d f x := by
    clear * - hf lu
    induction hf using Submodule.span_induction with
    | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact ⟨_, Ideal.subset_span ⟨a, m, rfl⟩, lu a⟩
    | zero => exact ⟨0, zero_mem _, .zero⟩
    | add _ _ _ _ a b => obtain ⟨_, m, l⟩ := a; obtain ⟨_, m', l'⟩ := b; exact ⟨_, add_mem m m', l.add l'⟩
    | smul k _ _ a => obtain ⟨_, m, l⟩ := a; exact ⟨_, Ideal.mul_mem_left _ _ m, l.mul k⟩
  have J := ((L.add ((lu a).mul (-k))).add (L'.mul (-1))).mem (by convert Ideal.mem_comap.1 hg using 2; ring)
  have := IsLocalHom.of_surjective G.π G.π_onto
  have u : IsUnit k := IsUnit.of_map G.π _ (R (G.π ∘ c) (by simpa using congrArg G.π hc) _ a (Submodule.mem_sup.2 ⟨_, J, _, hx, by simp; ring⟩))
  refine sup_le (Ideal.span_le.2 (Set.insert_subset ?_ fun _ m => Ideal.mem_sup_left (Ideal.subset_span (.inr m)))) le_sup_right
  exact (Ideal.unit_mul_mem_iff_mem _ u).1 (Submodule.mem_sup.2 ⟨_, Ideal.mem_span_insert.2 ⟨1, _, neg_mem hf, rfl⟩, _, neg_mem hg, by ring⟩)

theorem memAt_good {𝔤 : Ideal Λ} (good : S.Good 𝔤) {a} (ha : S.dL a ∉ 𝔤) (hb : G.π b ∈ S.J) :
    MemAt (𝔤.comap G.π) (RingHom.ker φ ⊔ Ideal.span {(S.p : B), G.u a} ⊔ ideal G.w) b := by
  have := good.prime
  rw [← ConeAux.mem_loc]
  let g := algebraMap B (Localization.AtPrime (𝔤.comap G.π))
  obtain ⟨N, hN⟩ : ∃ N, RingHom.ker φ ⊔ Ideal.span {(S.p : B), G.u a} ⊔ ideal G.w = N := ⟨_, rfl⟩
  rw [hN]
  have hN {K} (h : N ≤ K) : (RingHom.ker φ ≤ K ∧ (S.p : B) ∈ K ∧ G.u a ∈ K) ∧ ideal G.w ≤ K := by
    rwa [← hN, sup_le_iff, sup_le_iff, Ideal.span_le, Set.pair_subset_iff] at h
  have hu : (ideal G.u).map g ≤ N.map g := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := (ideal G.u).map g) (IsNoetherian.noetherian _) (le_trans ?_ (maximalIdeal_le_jacobson _)) ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono (ideal_le.2 fun c => G.comap_𝔪_le (le_maximalIdeal_of_isPrime _) good.le (G.u_mem_𝔪 c))
    rw [smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, ← sq]
    refine Ideal.map_le_iff_le_comap.2 (ideal_le.2 fun c => ConeAux.mem_loc.2 ?_)
    obtain ⟨k, hk⟩ := G.π_onto (S.dL a)
    obtain ⟨l, hl⟩ := G.π_onto (S.dL c)
    obtain ⟨f, hf, e⟩ := Eis.Germ.exists_eq_of_inAt rfl <| (G.isFun_map (k * G.u c - l * G.u a)).inAt_of_dvd ample (x := G.γ c * φ k - G.γ a * φ l)
      (by convert sub_mem (Ideal.mul_mem_left _ (φ k) (G.lead c)) (Ideal.mul_mem_left _ (φ l) (G.lead a)) using 1; simp only [map_sub, map_mul]; ring)
      (by simpa [G.comm, hk, hl] using G.modp.prop c a)
    obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hN (le_sup_left (b := ideal G.u ^ 2))
    refine ⟨k, by rwa [Ideal.mem_comap, hk], ?_⟩
    convert add_mem (sub_mem (sup_le (Ideal.mul_le_inf.trans (inf_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2 n2))) (sup_le le_sup_right n4) hf)
      (n1 ((RingHom.sub_mem_ker_iff φ).2 e))) (Ideal.mul_mem_left _ l n3) using 1
    ring
  obtain ⟨⟨n1, n2, -⟩, n4⟩ := hN (ConeAux.le_loc (𝔶 := 𝔤.comap G.π))
  have le := Eis.Germ.comap_ker_le rfl ample nodal .univ (by rw [Set.image_univ]; exact le_sup_right)
  rw [Set.image_univ, Eis.Germ.comap_w rfl ample] at le
  obtain ⟨c, _, _, e⟩ := G.π_onto.exists.1 (Submodule.mem_span_triple.1 hb)
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ c n2)).1
    (sup_le (Ideal.map_le_iff_le_comap.1 hu) (sup_le n4 n1) (le (by simp [G.comm, ← e, G.site.mapL, G.site.mapL'])))

end ArtinAllFields.EisensteinContinuation₃.WildCollision
