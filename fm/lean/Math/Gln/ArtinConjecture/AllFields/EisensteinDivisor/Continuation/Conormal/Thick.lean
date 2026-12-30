import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.LocalHartogs
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
open TrivialisationTwist
namespace ConormalRestriction
variable {Λ₀ Λ Z U : Type} [CommRing Λ₀] [CommRing Λ] [CommRing Z]

structure Pulls (𝓔₀ : Eis Λ₀ U) (𝓔 : Eis Λ U) (l : Λ₀ →+* Λ) : Prop where
  p_eq : 𝓔.p = 𝓔₀.p
  q_eq : 𝓔.q = 𝓔₀.q
  L : 𝓔.L = l 𝓔₀.L
  L' : 𝓔.L' = l 𝓔₀.L'
  der : ∀ a x, (𝓔.p : Λ) ∣ l (𝓔₀.der a x) - 𝓔.der a (l x)

theorem Pulls.plus {𝓔₀ : Eis Λ₀ U} {𝓔 : Eis Λ U} {l} (h : Pulls 𝓔₀ 𝓔 l) : 𝓔.plus = 𝓔₀.plus.map l := by
  simp [Eis.plus, Ideal.map_span, Set.image_pair, h.L, h.L', h.q_eq]

theorem Pulls.J_le {𝓔₀ : Eis Λ₀ U} {𝓔 : Eis Λ U} {l} (h : Pulls 𝓔₀ 𝓔 l) {𝔤 : Ideal Λ} : 𝓔₀.J ≤ 𝔤.comap l ↔ 𝓔.J ≤ 𝔤 := by
  simp [TrivialisationTwist.J_le, h.L, h.L', h.p_eq]

theorem Pulls.good {𝓔₀ : Eis Λ₀ U} {𝓔 : Eis Λ U} {l} (h : Pulls 𝓔₀ 𝓔 l) {𝔤 : Ideal Λ} (pr : 𝔤.IsPrime) :
    𝓔₀.Good (𝔤.comap l) ↔ 𝓔.Good 𝔤 := by
  have k (le : 𝓔.J ≤ 𝔤) (a b : U) : 𝓔₀.dL a * 𝓔₀.der b 𝓔₀.L' - 𝓔₀.dL b * 𝓔₀.der a 𝓔₀.L' ∈ 𝔤.comap l ↔
      𝓔.dL a * 𝓔.der b 𝓔.L' - 𝓔.dL b * 𝓔.der a 𝓔.L' ∈ 𝔤 := by
    have e := fun a x => Ideal.Quotient.eq.2 (𝔤.mem_of_dvd (h.der a x) (TrivialisationTwist.J_le.1 le).1)
    simp only [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem (I := 𝔤), Eis.dL, map_sub, map_mul, e, h.L, h.L']
  exact ⟨fun g => ⟨pr, h.J_le.1 g.le, by simpa only [k (h.J_le.1 g.le)] using g.indep⟩,
    fun g => ⟨inferInstance, h.J_le.2 g.le, by simpa only [k g.le] using g.indep⟩⟩

theorem plus_le (𝓔 : Eis Λ U) (χ : Λ →+* Z) : 𝓔.plus.map χ ≤ Ideal.span {(𝓔.p : Z), χ 𝓔.L} := by
  rw [Eis.plus, Ideal.map_span, Set.image_pair, Ideal.span_le, Set.pair_subset_iff, map_mul, map_natCast]
  exact ⟨Ideal.subset_span (.inr rfl), Ideal.mem_of_dvd _ ((p_dvd_q Z 𝓔).mul_right _) (Ideal.subset_span (.inl rfl))⟩

variable {h : S.HasStep S' ψ} {V : StepUnits h} {𝓔 : Eis Λ S'.U₀} {𝔶 : Ideal Λ} {χ : Λ →+* Z} {W : 𝓔.Twist 𝔶 χ}

variable (V W) in
structure Fits : Prop where
  q : 𝓔.q = F'.q
  g : W.g = V.act
  σ : W.σ = V.σ
  u : W.u = V.u
  e : W.e = V.e

theorem Fits.of_add (fit : Fits V W) {K : Ideal Z} {Γ : S'.H → Z} (add : ∀ a ∈ S'.U, ∀ b ∈ S'.U, Γ (a * b) - Γ a - Γ b ∈ K) :
    𝓔.q * Γ W.σ ∈ K ∧ Γ (W.g W.e) - Γ W.e - 𝓔.q * Γ W.u ∈ K := by
  have k (a b : S'.U₀) (i : ℕ) : Γ (a * b.1 ^ i) - Γ a - i * Γ b ∈ K := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact mem2 ih (add _ (mul_mem a.2.1 (pow_mem b.2.1 i)) _ b.2.1) 1 1 (by rw [pow_succ, ← mul_assoc]; push_cast; ring)
  rw [fit.q, fit.g, fit.σ, fit.u, fit.e, V.act_e]
  exact ⟨mem1 (k V.e V.σ F'.q) (-1) (by rw [V.pow_σ, mul_one]; ring), k ..⟩

theorem seed_comap {σ : Spot Th S j} (e : σ.Seed) :
    ((maximalIdeal e.D).comap e.ψ).comap σ.π = (maximalIdeal e.X).comap e.φ := by
  have := IsLocalHom.of_surjective _ e.onto
  ext x
  exact not_congr ((iff_of_eq (congrArg IsUnit (e.comm x).symm)).trans (isUnit_map_iff e.ρ _))

theorem I_le {σ : Spot Th S j} {K} : σ.I ≤ K ↔ ∀ a ∈ S.U, σ.u j.succ a ∈ K := Sheet.map_globalCharacterIdeal_le_iff

theorem I_le_ker (σ : Spot Th S j) : σ.I ≤ RingHom.ker σ.π := by
  rw [σ.ker]
  exact le_sup_of_le_left (le_sup_of_le_right (Ideal.map_mono (le_sup_of_le_right (le_iSup₂_of_le j.succ le_rfl le_rfl))))

theorem exists_thick (P : Th.ComplexesTheorems) {τ : Spot Th S' j} {e : τ.Seed} (M : e.ThickMoves) {R : Type} [CommRing R] [IsCNL R]
    {f : τ.B →+* R} (flat : f.Flat) (centre : (maximalIdeal R).comap f = (maximalIdeal e.X).comap e.φ) {l} (pull : Pulls τ.eis 𝓔 l)
    {r : R →+* Z} (comm : ∀ b, r (f b) = χ (l (τ.π b))) (fit : Fits V W) (gen : ∀ 𝔤 ≤ 𝔶, 𝓔.Good 𝔤 → e.𝔢 ≤ 𝔤.comap l)
    {g : R →+* R} (gT : Th.T (τ.δ.map f) ≤ (Th.T (τ.δ.map f)).comap g) (gr : ∀ x, r (g x) = W.gZ (r x))
    (gu : ∀ a : S'.U₀, g (f (τ.u j.succ a)) = f (τ.u j.succ (V.act a))) :
    ∃ (a₀ : S'.U₀) (Γ : S'.U₀ → R), W.IsThick (fun a => r (Γ a)) ∧
      ∀ a : S'.U₀, f (τ.u j.succ a) - Γ a * f (τ.u j.succ a₀) ∈ Th.T (τ.δ.map f) := by
  obtain ⟨ann, law, sec⟩ := M R f flat centre _ rfl
  have dL := τ.p_dvd_dL_sub_der_kummerClass P
  generalize τ.θ.L (τ.δ.pull (head S' (j + 1 + 1) _)) = μ at law dL
  generalize Th.T (τ.δ.map f) = N at *
  simp only [Ideal.map_mul, sup_assoc, ← Ideal.sup_mul, ← Ideal.map_sup] at law sec
  have good := e.good P
  rw [← seed_comap] at centre
  have le𝔢 : e.𝔢 ≤ (maximalIdeal e.D).comap e.ψ := Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 (by
    simpa only [Ideal.mem_comap, map_natCast, τ.p_eq] using (J_le.1 good.le).1))
  generalize (maximalIdeal e.D).comap e.ψ = 𝔰 at good centre le𝔢
  obtain ⟨a₀, h₀⟩ := exists_dL_notMem_of_eis_good good
  have hp := (J_le.1 good.le).1
  rw [τ.p_eq] at hp
  have pe := pull.p_eq.trans τ.p_eq
  have nak : τ.I.map f ≤ Ideal.span {f (τ.u j.succ a₀)} ⊔ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
      (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
    obtain ⟨s, hs, x, k⟩ := sec 𝔰 good le𝔢 a₀ h₀ b hb 1
    rw [pow_one] at k
    have u : IsUnit (f s) := not_not.1 fun k => hs (centre.le k)
    have le : (RingHom.ker τ.π ⊔ Ideal.span {(p : τ.B)}).map f ≤ maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap, centre]
      exact sup_le (Ideal.ker_le_comap _) (by simpa using hp)
    rw [Ideal.mem_comap, ← Ideal.mul_unit_mem_iff_mem _ u]
    exact mem2 (sup_le_sup (le_sup_right (a := Ideal.span {f (τ.u j.succ a₀)})) (Ideal.mul_mono_left le) k)
      (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))) 1 (f x)
      (by simp only [map_sub, map_mul]; ring)
  obtain ⟨Q, _, q, hq⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : R →+* Q), ∀ x, x ∈ N ↔ q x = 0 :=
    ⟨_, _, Ideal.Quotient.mk N, fun _ => Ideal.Quotient.eq_zero_iff_mem.symm⟩
  have ex : ∀ z ∈ τ.I.map f, ∃ c, q z = q c * q (f (τ.u j.succ a₀)) := fun z hz => by
    obtain ⟨c, w, hw, rfl⟩ := Ideal.mem_span_singleton_sup.1 (nak hz)
    exact ⟨c, by simp [(hq _).1 hw]⟩
  have uI := (I_le (σ := τ)).1 le_rfl
  have : ∀ a ∈ S'.U, ∃ c, q (f (τ.u j.succ a)) = q c * q (f (τ.u j.succ a₀)) ∧ (a = a₀ → c = 1) := fun a ha => by
    obtain rfl | ne := eq_or_ne a a₀
    · exact ⟨1, by simp⟩
    · exact (ex _ (Ideal.mem_map_of_mem _ (uI a ha))).imp fun _ k => ⟨k, fun e => (ne e).elim⟩
  choose! Γ hΓ one using this
  have k₀ (x : R) (hx : q x * q (f (τ.u j.succ a₀)) = 0) : r x ∈ 𝓔.plus.map χ := by
    refine (Ideal.map_le_iff_le_comap (K := (𝓔.plus.map χ).comap r)).2 (fun b hb => ?_) ((ann x).1 fun b hb => Ideal.mem_sup_left ?_)
    · rw [Ideal.mem_comap, Ideal.mem_comap, comm, pull.plus]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)
    obtain ⟨c, hc⟩ := ex _ (Ideal.mem_map_of_mem _ hb)
    rw [hq, map_mul, hc]; linear_combination q c * hx
  have key {w : τ.B} {z : R} (hz : z ∈ N ⊔ (RingHom.ker τ.π ⊔ Ideal.span {w}).map f * τ.I.map f) (x : R)
      (hx : q z = q x * q (f (τ.u j.succ a₀))) (K : Ideal Z) (le : 𝓔.plus.map χ ≤ K) (hw : r (f w) ∈ K) : r x ∈ K := by
    obtain ⟨z₁, h₁, z₂, h₂, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, hc, e⟩ : ∃ c ∈ K.comap r, q z₂ = q c * q (f (τ.u j.succ a₀)) := by
      refine Submodule.mul_induction_on h₂ (fun a ha b hb => ?_) fun a b ⟨c, hc, e⟩ ⟨d, hd, e'⟩ =>
        ⟨c + d, add_mem hc hd, by simp [e, e', add_mul]⟩
      obtain ⟨c, e⟩ := ex b hb
      refine ⟨a * c, Ideal.mul_mem_right _ _ (Ideal.map_le_iff_le_comap.2 (sup_le (fun b hb => ?_) (by simpa using hw)) ha), by simp [e, mul_assoc]⟩
      simp [comm, RingHom.mem_ker.1 hb]
    rw [map_add, (hq _).1 h₁] at hx
    exact mem2 (le (k₀ (x - c) (by rw [map_sub]; linear_combination e - hx))) hc 1 1 (by simp)
  have add := fit.of_add (K := 𝓔.plus.map χ) (Γ := fun a => r (Γ a)) fun a ha b hb => by
    have e : τ.u j.succ (a * b) = τ.u j.succ a + τ.u j.succ b + τ.u j.succ a * τ.u j.succ b := by
      simp only [Spot.u, map_mul, Units.val_mul]; ring
    have e' := hΓ _ (mul_mem ha hb)
    simp only [e, map_add, map_mul] at e'
    simpa [comm, RingHom.mem_ker.1 (I_le_ker τ (uI b hb))] using k₀ (Γ (a * b) - Γ a - Γ b - Γ a * f (τ.u j.succ b))
      (by simp only [map_sub, map_mul]; linear_combination (1 + q (f (τ.u j.succ b))) * hΓ a ha + hΓ b hb - e')
  replace hΓ := fun a : S'.U₀ => hΓ a a.2.1
  have mem (a : S'.U₀) : f (τ.u j.succ a) - Γ a * f (τ.u j.succ a₀) ∈ N := by rw [hq, map_sub, map_mul, hΓ a, sub_self]
  refine ⟨a₀, fun a => Γ a, ⟨fun a b => ?_, ⟨a₀, by simp [one a₀ a₀.2.1]⟩, fun 𝔤 le gd a ha b k => ?_, add.1, add.2, fun a b => ?_⟩, mem⟩
  · have pm : (p : Z) ∈ Ideal.span {(𝓔.p : Z), χ 𝓔.L} := Ideal.subset_span (.inl (by rw [pe]))
    have d (a : S'.U₀) : χ (𝓔.dL a) - r (f (S'.der μ (S'.kummerClass a))) ∈ Ideal.span {(𝓔.p : Z), χ 𝓔.L} := by
      have h₁ := map_dvd χ (map_dvd l (dL a))
      have h₂ := map_dvd χ (pull.der a τ.eis.L)
      simp only [map_natCast, map_sub, pe, ← pull.L, ← comm] at h₁ h₂
      exact mem1 (Ideal.mem_of_dvd _ (h₁.sub h₂) pm) 1 (by simp [Eis.dL])
    have := key (law a a.2 b b.2) (Γ a * f (S'.der μ (S'.kummerClass b)) - Γ b * f (S'.der μ (S'.kummerClass a)))
      (by simp only [map_sub, map_mul, hΓ a, hΓ b]; ring) _ (plus_le 𝓔 χ) (by simpa using pm)
    exact mem2 this (mem2 (d b) (d a) (r (Γ a)) (-r (Γ b)) rfl) 1 1 (by simp only [map_sub, map_mul]; ring)
  · obtain ⟨s, hs, x, e⟩ := sec _ ((pull.good gd.prime).2 gd) (gen 𝔤 le gd) a (fun k => ha (by
      rw [Eis.dL, pull.L]; exact (Submodule.sub_mem_iff_right 𝔤 k).1 (𝔤.mem_of_dvd (pull.der a _) (J_le.1 gd.le).1))) _ (uI b b.2.1) k
    refine ⟨_, hs, l (τ.π x), ?_⟩
    simp only [← comm]
    rw [← map_mul, ← map_mul, ← map_sub]
    exact key e _ (by simp only [map_sub, map_mul, hΓ a, hΓ b]; ring) _ le_sup_left (Ideal.mem_sup_right (by simp [pe]))
  · have k (a : S'.U₀) : r (Γ (V.act a) - g (Γ a) * Γ (V.act a₀)) ∈ 𝓔.plus.map χ := k₀ _ (by
      have := (hq _).1 (gT (mem a))
      simp only [map_sub, map_mul, gu, hΓ (V.act _)] at this ⊢
      linear_combination this)
    exact mem2 (k b) (k a) (W.gZ (r (Γ a))) (-W.gZ (r (Γ b))) (by simp only [fit.g, map_sub, map_mul, gr]; ring)

end ConormalRestriction
end ArtinAllFields.EisensteinContinuation₃
