import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.LeadingCoefficient
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
namespace ArtinAllFields.EisensteinContinuation₃.Eis.Germ
open Matrix IsLocalRing
variable {Λ D U B X : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] {r : ℕ}
  {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D} {φ : B →+* X} (G : S.Germ r 𝔶 ψ φ) {F : X}

theorem isLaw : S.IsLaw 𝔶 ψ (G.ρ ∘ G.γ) :=
  ⟨G.modp, fun k a => by
    simpa [Function.comp_def] using (G.isFun_map (G.u a)).sec_lead (j := 1) (f := G.γ a) (by simpa using G.lead a) k⟩

variable {G}

theorem IsFun.of_pow_mul (j : Fin r) (m : ℕ) (h : G.IsFun (φ (G.w j) ^ m * F)) : G.IsFun F := by
  intro 𝔤 le good
  have := good.prime
  obtain ⟨a, ha⟩ := exists_derivative_L_notMem good
  obtain ⟨X', _, g, fr, l, sm, iff, -⟩ := G.exists_frame le good ha
  have iff := iff ⊤
  simp only [← regAt_iff_inAt] at iff
  have k := (iff _).2 (h 𝔤 le good)
  rw [map_mul, map_pow] at k
  exact (iff _).1 (RegAt.of_pow_mul fr l sm j.succ.succ m k)

theorem IsFun.inAt (h : G.IsFun F) (ample : S.Ample 𝔶 ψ (G.ρ ∘ G.γ)) {m : ℕ}
    (ord : F ∈ Ideal.span {G.t ^ m} ⊔ ideal (φ ∘ G.w)) :
    InAt φ G.𝔪 (𝔶.comap G.π) (ideal G.u ^ m ⊔ ideal G.w) F :=
  (inMod_of_mem ord).inAt h ample le_rfl

theorem IsFun.regAt (h : G.IsFun F) (ample : S.Ample 𝔶 ψ (G.ρ ∘ G.γ)) :
    RegAt φ G.𝔪 (𝔶.comap G.π) F :=
  regAt_iff_inAt.2 <| by simpa using h.inAt ample (m := 0) (by simp)

theorem IsFun.sec {m : ℕ} (h : G.IsFun (G.t ^ m * F)) (k : ℕ) :
    S.Sec 𝔶 ψ k (fun a => G.ρ (G.γ a) ^ m) (G.ρ F) :=
  h.sec_lead (by simp) k

variable (G) in
theorem mem_maximalIdeal_of_mem_𝔪 [IsLocalRing B] {b : B} (h : φ b ∈ G.𝔪) : b ∈ maximalIdeal B :=
  le_maximalIdeal (Ideal.comap_ne_top φ G.frame.prime.ne_top) h

variable [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsLocalRing Λ]
  [IsNoetherianRing X] [IsLocalRing X] (closed : 𝔶 = maximalIdeal Λ) (ample : S.Ample 𝔶 ψ (G.ρ ∘ G.γ))
include closed ample

omit ample in
theorem exists_eq_of_inAt {I : Ideal B} (h : InAt φ G.𝔪 (𝔶.comap G.π) I F) : ∃ b ∈ I, φ b = F := by
  subst closed
  rw [eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective G.π G.π_onto (K := maximalIdeal Λ))] at h
  exact h.exists_eq (Ideal.iInf_pow_eq_bot_of_isLocalRing _ G.frame.prime.ne_top)

theorem IsFun.exists_eq (h : G.IsFun F) {m : ℕ} (ord : F ∈ Ideal.span {G.t ^ m} ⊔ ideal (φ ∘ G.w)) :
    ∃ b ∈ ideal G.u ^ m ⊔ ideal G.w, φ b = F :=
  exists_eq_of_inAt closed (h.inAt ample ord)

theorem comap_w : (ideal (φ ∘ G.w)).comap φ = ideal G.w ⊔ RingHom.ker φ := by
  refine le_antisymm (fun b hb => ?_) (sup_le (fun _ => Box.map_mem φ) (Ideal.ker_le_comap φ))
  obtain ⟨c, hc, e⟩ := exists_eq_of_inAt closed (InMod.inAt_w (G.isFun_map b) ample le_rfl (inMod_of_mem hb))
  exact Submodule.mem_sup.2 ⟨c, hc, b - c, by simp [e], by ring⟩

theorem comap_ker_le (nodal : S.Nodal 𝔶) (V : Set U) (gen : ideal S.dL ≤ S.J ⊔ Ideal.span (S.dL '' V)) :
    RingHom.ker (G.ρ.comp φ) ≤ Ideal.span (G.u '' V) ⊔ (ideal (φ ∘ G.w)).comap φ := by
  set N := Ideal.span (G.u '' V) ⊔ (ideal (φ ∘ G.w)).comap φ
  have hw : ideal G.w ≤ N := le_sup_of_le_right fun _ => Box.map_mem φ
  have hk {b c : B} (e : φ c = φ b) : b - c ∈ N := Ideal.mem_sup_right (by simp [e])
  obtain ⟨𝔤, le, good, -⟩ := nodal.exists_good
  obtain ⟨a₀, ha₀⟩ := exists_derivative_L_notMem good
  have hu : ideal G.u ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) (Box.ideal_le.2 fun a => ?_)
    obtain ⟨j, hj, z, hz, e⟩ := Submodule.mem_sup.1 (Box.ideal_le.1 gen a)
    have pj : (S.p : D) ∣ ψ j := by
      obtain ⟨_, _, _, rfl⟩ := Submodule.mem_span_triple.1 hj
      simp [G.site.mapL, G.site.mapL']
    obtain ⟨b, hb, x, hx, d⟩ : ∃ b ∈ N, ∃ x, φ b - G.t * x ∈ ideal (φ ∘ G.w) ∧
        (S.p : D) ∣ G.ρ x * ψ (S.dL a₀) - G.ρ (G.γ a₀) * ψ z := by
      obtain ⟨n, c, z, rfl⟩ := Submodule.mem_span_set'.1 hz
      choose v hv ev using fun i => (z i).2
      choose l hl using fun i => G.π_onto (c i)
      refine ⟨∑ i, l i * G.u (v i), N.sum_mem fun i _ => N.mul_mem_left _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨_, hv i, rfl⟩)), ∑ i, φ (l i) * G.γ (v i), ?_⟩
      simp only [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, map_mul, smul_eq_mul,
        G.comm, hl, ← ev]
      refine ⟨Ideal.sum_mem _ fun i _ => ?_, Finset.dvd_sum fun i _ => ?_⟩
      · convert Ideal.mul_mem_left _ (φ (l i)) (G.lead (v i)) using 1; ring
      · convert (G.modp.prop (v i) a₀).mul_left (ψ (c i)) using 1; simp only [Function.comp]; ring
    obtain ⟨c, hc, ec⟩ := exists_eq_of_inAt closed <| (G.isFun_map (G.u a - b)).inAt_of_dvd ample (x := G.γ a - x)
      (by convert sub_mem (G.lead a) hx using 1; rw [map_sub]; ring) (by
        refine (G.site.prime.dvd_or_dvd ?_).resolve_right (G.not_dvd_derivative_L le good ha₀)
        convert ((G.modp.prop a a₀).sub d).add (pj.mul_left (G.ρ (G.γ a₀))) using 1
        simp only [← e, map_sub, map_add, Function.comp]; ring)
    rw [show G.u a = G.u a - b - c + b + c by ring]
    refine add_mem (Ideal.mem_sup_left (add_mem (hk ec) hb)) (SetLike.le_def.1 ?_ hc)
    rw [sq]
    refine sup_le (le_sup_of_le_right (Ideal.mul_mono_left ?_))
      (sup_le (le_sup_of_le_right (Ideal.mul_mono_left ?_)) (le_sup_of_le_left hw))
    · exact (Ideal.span_singleton_le_iff_mem _).2 (G.mem_maximalIdeal_of_mem_𝔪 (by simpa using G.p_mem_𝔪))
    · exact Box.ideal_le.2 fun a => G.mem_maximalIdeal_of_mem_𝔪 (G.u_mem_𝔪 a)
  intro b hb
  obtain ⟨c, hc, e⟩ := (G.isFun_map b).exists_eq closed ample (m := 1) (by rwa [pow_one, ← Box.ideal_cons, ← G.ker])
  rw [pow_one] at hc
  simpa using add_mem (hk e) (sup_le hu hw hc)

end ArtinAllFields.EisensteinContinuation₃.Eis.Germ
