import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Surface
namespace ArtinAllFields.EisensteinContinuation₃.Surf
open Matrix IsLocalRing TrivSqZeroExt Box Eis Germ

section
variable {Y A K : Type} [CommRing Y] [CommRing A] [CommRing K]

def dep (Ω : Y →+* DualNumber A) (ξ : Y →+* DualNumber K) (θ : Y) : Subsemiring Y where
  carrier := {f | ∃ d, (Ω f).snd = (Ω d).fst * (Ω θ).snd ∧ (ξ f).snd = (ξ d).fst * (ξ θ).snd}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨d, h⟩ ⟨e, k⟩ => ⟨d + e, by simp [h, k, add_mul]⟩
  mul_mem' := fun {a b} ⟨d, h⟩ ⟨e, k⟩ => ⟨a * e + d * b, by
    simp only [map_mul, map_add, DualNumber.snd_mul, fst_add, fst_mul, h, k]; constructor <;> ring⟩

theorem eq_of_ker {f : Y →+* A} {g : Y →+* K} (le : RingHom.ker f ≤ RingHom.ker g) {a b : Y} (e : f a = f b) :
    g a = g b := (RingHom.sub_mem_ker_iff g).1 (le ((RingHom.sub_mem_ker_iff f).2 e))

theorem snd_eq_zero [IsDomain A] {a x : DualNumber A} (h₁ : a.fst ≠ 0) (h₂ : a.snd = 0) (m : ℕ)
    (h : (a ^ m * x).snd = 0) : x.snd = 0 := by simpa [h₁, h₂] using h

theorem mem_nonZeroDivisors [IsDomain A] {a : DualNumber A} (h : a.fst ≠ 0) : a ∈ nonZeroDivisors _ := by
  refine mem_nonZeroDivisors_iff_left.2 fun x e => ?_
  have : x.fst = 0 := by simpa [h] using congrArg fst e
  exact TrivSqZeroExt.ext this (by simpa [h, this] using congrArg snd e)

theorem ideal_zero (v : Fin 0 → Y) : ideal v = ⊥ := le_bot_iff.1 (ideal_le.2 finZeroElim)

end

variable {Λ D U B X A : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] [CommRing A] [IsDomain A]
  [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsLocalRing Λ]
  [IsNoetherianRing X] [IsLocalRing X] {r h : ℕ} {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D}
  {s : B →+* B} {y : Fin h → B} {I : Ideal B} {C C' : Matrix (Fin 2) (Fin 2) B} {a₁ : U} {φ : B →+* X}

theorem ample {G : S.Germ r 𝔶 ψ φ} (W : G.Wild s y I C C' a₁) : S.Ample 𝔶 ψ (G.ρ ∘ G.γ) :=
  let ⟨_, pos, iso⟩ := W.pos; iso.ample G.site G.isLaw pos.positive

theorem lead_eq {G : S.Germ 0 𝔶 ψ φ} (W : G.Wild s y I C C' a₁) (a : U) : φ (G.u a) = φ (G.u a₁) * G.γ a := by
  have := G.lead a
  rwa [ideal_zero, Ideal.mem_bot, sub_eq_zero, W.t_eq] at this

theorem exists_linear {G : S.Germ r 𝔶 ψ φ} (W : G.Wild s y I C C' a₁) :
    ∃ T ∈ I, I ≤ Ideal.span (insert T {b ∈ I | s b = b}) ⊔ (ideal (φ ∘ G.w)).comap φ ∧
      ∀ b, ∃ a c, s a = a ∧ s c = c ∧ φ b = φ (a + c * T) := by
  obtain ⟨T, hT, -, gen⟩ := W.gen
  have le : I ≤ maximalIdeal B := W.I_le.trans (le_maximalIdeal (RingHom.ker_ne_top _))
  have two : IsUnit (2 : B) := by_contra fun k => by
    have : (S.p : B) ∈ maximalIdeal B := G.mem_maximalIdeal_of_mem_𝔪 (by simpa using G.p_mem_𝔪)
    obtain ⟨n, e⟩ := S.prime.odd_of_ne_two S.odd
    push_cast [e] at this
    exact (Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ (maximalIdeal B) k)).1 this isUnit_one
  refine ⟨T, hT, gen, fun b => ?_⟩
  simp only [← RingHom.sub_mem_ker_iff φ]
  refine linear s W.invol two (le hT) (fun b => W.coll (W.sub_mem b)) (gen.trans ?_) b
  rw [comap_w W.closed (ample W), Ideal.span_insert, sup_assoc, ← sup_assoc _ (ideal G.w)]
  refine sup_le_sup_left (sup_le_sup_right (sup_le ?_ (ideal_le.2 fun j => ?_)) _) _
  · exact Ideal.span_mono fun b hb => ⟨le hb.1, hb.2⟩
  · exact Ideal.subset_span ⟨G.mem_maximalIdeal_of_mem_𝔪 (G.w_le_𝔪 (mem_ideal (φ ∘ G.w) j)), W.w_inv j⟩

theorem early {G : S.Germ r 𝔶 ψ φ} (W : G.Wild s y I C C' a₁) (Ω : B →+* DualNumber A)
    (ker : RingHom.ker φ ≤ RingHom.ker Ω) (coll : ∀ i, (Ω (y i)).fst = 0)
    (inv : ∀ b, s b = b → (Ω b).snd = 0) (𝔞₁ 𝔞₀ : Ideal A) [𝔞₁.IsPrime] [𝔞₀.IsPrime] (le : 𝔞₁ ≤ 𝔞₀)
    (hw : ∀ j, (Ω (G.w j)).fst ∈ 𝔞₁) (ht₁ : (Ω (G.u a₁)).fst ∉ 𝔞₁) (ht₀ : (Ω (G.u a₁)).fst ∈ 𝔞₀)
    (char : (S.p : A) ∉ 𝔞₀) (dvd : ∀ a, (Ω (G.u a)).fst ∈ Ideal.span {(Ω (G.u a₁)).fst} ⊔ 𝔞₁)
    (H : ∀ {X : Type} [CommRing X] [IsNoetherianRing X] [IsLocalRing X] [Algebra B X]
      {G : S.Germ 0 𝔶 ψ (algebraMap B X)}, G.Wild s y I C C' a₁ → ∀ 𝔳 : Ideal (Algebra.adjoin B (Set.range G.γ)),
      𝔳.IsPrime → ideal (vecCons (G.u a₁) y) ≤ 𝔳.under B → (S.p : B) ∉ 𝔳.under B →
      CoordAt 𝔳 (algebraMap B _ ∘ vecCons (G.u a₁) y) ∧
      ∃ 𝔤, S.Good 𝔤 ∧ ∀ b, MemAt 𝔳 (ideal (algebraMap B _ ∘ y)) (algebraMap B _ b) → G.π b ∈ 𝔤) :
    ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ (∀ b ∈ 𝔓, (Ω b).fst = 0) ∧
      ∀ F, Kills φ s 𝔓 F → ∀ j (m : ℕ) f, φ F = φ (G.w j ^ m * f) → (Ω f).snd = 0 := by
  let o : B →+* A := (fstHom A A A).toRingHom.comp Ω
  have ko : RingHom.ker φ ≤ RingHom.ker o := fun b hb => congrArg fst (ker hb)
  have cw := comap_w W.closed (ample W)
  obtain ⟨𝔓, surf, gen⟩ : ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ ∀ b ∈ 𝔓, MemAt (𝔞₁.comap o) (RingHom.ker φ ⊔ ideal y) b := by
    obtain ⟨X', _, _, _, _, G', W', eu, eπ, ek⟩ : ∃ (X' : Type) (_ : CommRing X') (_ : IsNoetherianRing X')
        (_ : IsLocalRing X') (_ : Algebra B X') (G' : S.Germ 0 𝔶 ψ (algebraMap B X')), G'.Wild s y I C C' a₁ ∧
        G'.u = G.u ∧ G'.π = G.π ∧ ∀ b, algebraMap B X' b = 0 ↔ φ b ∈ ideal (φ ∘ G.w) :=
      have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top G.frame.prime.ne_top G.w_le_𝔪)
      ⟨X ⧸ ideal (φ ∘ G.w), inferInstance, inferInstance, .of_surjective' _ Ideal.Quotient.mk_surjective,
        ((Ideal.Quotient.mk _).comp φ).toAlgebra, G.modW, W.modW, rfl, rfl, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
    have ld := lead_eq W'
    have H := H W'
    rw [eu] at ld
    rw [eu, eπ] at H
    let q := Ideal.Quotient.mk 𝔞₁
    obtain ⟨F, hF⟩ := exists_lift ld (q.comp o)
      (fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 ((sup_le (ideal_le.2 hw) (ko.trans (Ideal.ker_le_comap o)) :
        ideal G.w ⊔ RingHom.ker φ ≤ 𝔞₁.comap o) (cw.le ((ek b).1 hb))))
      (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 ht₁))
      fun a => let ⟨c, k⟩ := mem_sup_iff.1 (dvd a); ⟨q c, Ideal.Quotient.eq.2 k⟩
    have : (𝔞₀.map q).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have m₀ (b) : algebraMap B _ b ∈ (𝔞₀.map q).comap F ↔ (Ω b).fst ∈ 𝔞₀ := by
      rw [Ideal.mem_comap, hF]; exact Ideal.mem_quotient_iff_mem le
    have m₁ (b) : algebraMap B _ b ∈ RingHom.ker F ↔ (Ω b).fst ∈ 𝔞₁ := by
      rw [RingHom.mem_ker, hF]; exact Ideal.Quotient.eq_zero_iff_mem
    have ch := mt (m₀ S.p).1 (by simpa)
    obtain ⟨co, good⟩ := H ((𝔞₀.map q).comap F) inferInstance
      (ideal_le.2 (Fin.cases ((m₀ _).2 ht₀) fun i => (m₀ _).2 (by simp [coll]))) ch
    have := RingHom.ker_isPrime F
    obtain ⟨𝔓, -, surf, gen⟩ := G.exists_surface cw (algebraMap B (Algebra.adjoin B (Set.range G'.γ)))
      (fun b => Subtype.ext_iff.trans (ek b)) (birational ld) ch co good (RingHom.ker F) (Ideal.ker_le_comap F)
      (fun i => (m₁ _).2 (by simp [coll])) (mt (m₁ _).1 ht₁)
    exact ⟨𝔓, surf, fun b hb => memAt_mono (gen b hb) fun c => (m₁ c).2⟩
  have := RingHom.ker_isPrime o
  have zero (b) (hb : b ∈ 𝔓) : (Ω b).fst = 0 :=
    mem_of_memAt (𝔮 := RingHom.ker o) (gen b hb) (Ideal.ker_le_comap o) (sup_le ko (ideal_le.2 coll))
  refine ⟨𝔓, surf, zero, ?_⟩
  rintro F ⟨K, _, ξ, kξ, at𝔓, iξ, ⟨b, hb⟩, hF⟩ j m f e
  obtain ⟨T, -, -, lin⟩ := exists_linear W
  rw [eq_of_ker kξ e, map_mul, map_pow] at hF
  have hf := snd_eq_zero (mt (at𝔓 _).1 (surf.w_notMem j)) (iξ _ (W.w_inv j)) m hF
  have hT : (ξ T).snd ≠ 0 := fun k => by
    obtain ⟨a, c, ha, hc, e⟩ := lin b
    simp [eq_of_ker kξ e, iξ a ha, iξ c hc, k] at hb
  obtain ⟨a, c, ha, hc, e⟩ := lin f
  simp [eq_of_ker ker e, inv a ha, inv c hc, zero c (by simpa [eq_of_ker kξ e, iξ a ha, iξ c hc, hT, at𝔓] using hf)]

theorem last [Algebra B X] {G : S.Germ 0 𝔶 ψ (algebraMap B X)} (W : G.Wild s y I C C' a₁)
    (Ω : Algebra.adjoin B (Set.range G.γ) →+* DualNumber A)
    (coll : ∀ i, (Ω (algebraMap B _ (vecCons (G.u a₁) y i))).fst = 0)
    (inv : ∀ b, s b = b → (Ω (algebraMap B _ b)).snd = 0) (char : (S.p : A) ≠ 0)
    (H : ∀ 𝔳 : Ideal (Algebra.adjoin B (Set.range G.γ)),
      𝔳.IsPrime → ideal (vecCons (G.u a₁) y) ≤ 𝔳.under B → (S.p : B) ∉ 𝔳.under B →
      CoordAt 𝔳 (algebraMap B _ ∘ vecCons (G.u a₁) y) ∧
      (∃ 𝔤, S.Good 𝔤 ∧ ∀ b, MemAt 𝔳 (ideal (algebraMap B _ ∘ y)) (algebraMap B _ b) → G.π b ∈ 𝔤) ∧
      ∀ b ∈ I, s b = b → ∀ x : Algebra.adjoin B (Set.range G.γ), algebraMap B X b = G.t * x →
        ∃ c ∉ 𝔳.under B, ∃ c' : B,
          MemAt 𝔳 (ideal (algebraMap B _ ∘ vecCons (G.u a₁) y)) (c • x - algebraMap B _ c')) :
    ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ (∀ b ∈ 𝔓, (Ω (algebraMap B _ b)).fst = 0) ∧
      ∀ F, Kills (algebraMap B X) s 𝔓 F → ∀ (m : ℕ) (f : Algebra.adjoin B (Set.range G.γ)),
        algebraMap B X F = G.t ^ m * f → (Ω f).snd = 0 := by
  have := frame_isDomain G.frame
  have ld := lead_eq W
  let g := algebraMap B (Algebra.adjoin B (Set.range G.γ))
  replace inv : ∀ b, s b = b → (Ω (g b)).snd = 0 := inv
  let o := (fstHom A A A).toRingHom.comp Ω
  have pv := RingHom.ker_isPrime o
  have ch : g S.p ∉ RingHom.ker o := by simpa
  obtain ⟨co, good, ratio⟩ := H (RingHom.ker o) pv (ideal_le.2 coll) ch
  have := co.2.1
  obtain ⟨𝔠, le, pr, mem, -⟩ := exists_prime (τ := g ∘ vecCons (G.u a₁) y) co.2.isFrame (Fin.succ_injective h)
  have tc : g (G.u a₁) ∉ 𝔠 := fun k => by simpa using (mem 0).1 k
  obtain ⟨𝔓, le', surf, -⟩ := G.exists_surface (comap_w W.closed (ample W)) g
    (fun b => by rw [ideal_zero]; exact Subtype.ext_iff) (birational ld) ch co good 𝔠 le
    (fun i => (mem i.succ).2 ⟨i, rfl⟩) tc
  refine ⟨𝔓, surf, fun b hb => le (le' hb), ?_⟩
  rintro F ⟨K, _, ξ, kξ, at𝔓, iξ, ⟨b₀, hb₀⟩, hF⟩ m f e
  obtain ⟨T, hT, gen, lin⟩ := exists_linear W
  replace lin (b) : ∃ a c, s a = a ∧ s c = c ∧ g b = g a + g c * g T :=
    let ⟨a, c, ha, hc, e⟩ := lin b; ⟨a, c, ha, hc, by rw [← map_mul, ← map_add]; exact Subtype.ext e⟩
  have dvd (b) (hb : b ∈ I) : g (G.u a₁) ∣ g b := by
    obtain ⟨c, hc, e⟩ := (G.isFun_map b).exists_eq W.closed (ample W) (m := 1) (by
      rw [pow_one, ← ideal_cons, ← G.ker, RingHom.mem_ker, G.comm, W.I_le hb, map_zero])
    rw [pow_one, ideal_zero, sup_bot_eq] at hc
    rw [← show g c = g b from Subtype.ext e, ← Ideal.mem_span_singleton]
    exact (ideal_le (τ := g ∘ G.u) (I := Ideal.span {g (G.u a₁)})).2 (fun a => Ideal.mem_span_singleton.2
      ⟨⟨G.γ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩, Subtype.ext (ld a)⟩) (Box.map_mem g hc)
  obtain ⟨θ, hθ⟩ := dvd T hT
  have Ωt : Ω (g (G.u a₁)) = 0 := TrivSqZeroExt.ext (coll 0) (inv _ W.t_inv)
  have ΩB (b) : (Ω (g b)).snd = 0 := by
    obtain ⟨a, c, ha, -, e⟩ := lin b
    simp [e, hθ, Ωt, inv a ha]
  have t₁ := mt (at𝔓 _).1 surf.t_notMem
  have unit : IsUnit (ξ (G.u a₁)) := isUnit_iff_isUnit_fst.2 (Ne.isUnit t₁)
  obtain ⟨Ξ, hΞ : ∀ b, Ξ (g b) = ξ b⟩ := exists_lift ld ξ kξ unit.mem_nonZeroDivisors fun _ => unit.dvd
  have div (m : ℕ) {b x} (e : g b = g (G.u a₁) ^ m * x) (z : (ξ b).snd = 0) : (Ξ x).snd = 0 :=
    snd_eq_zero t₁ (iξ _ W.t_inv) m (by rw [← hΞ, ← map_pow, ← map_mul, ← e, hΞ, z])
  have Eθ : θ ∈ dep Ω Ξ θ := ⟨1, by simp⟩
  have E₀ {x} (h₁ : (Ω x).snd = 0) (h₂ : (Ξ x).snd = 0) : x ∈ dep Ω Ξ θ := ⟨0, by simp [h₁, h₂]⟩
  have EB (b) : g b ∈ dep Ω Ξ θ := by
    have k {a} (ha : s a = a) := E₀ (ΩB a) (by rw [hΞ, iξ a ha])
    obtain ⟨a, c, ha, hc, e⟩ := lin b
    rw [e, hθ]
    exact add_mem (k ha) (Subsemiring.mul_mem _ (k hc) (Subsemiring.mul_mem _ (k W.t_inv) Eθ))
  have EI (b) (hb : b ∈ Ideal.span (insert T {b ∈ I | s b = b})) : ∃ x ∈ dep Ω Ξ θ, g b = g (G.u a₁) * x := by
    induction hb using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, mul_zero]⟩
    | add a b _ _ h k =>
      obtain ⟨x, hx, e⟩ := h
      obtain ⟨z, hz, e'⟩ := k
      exact ⟨_, add_mem hx hz, by rw [map_add, e, e', mul_add]⟩
    | smul a b _ h =>
      obtain ⟨x, hx, e⟩ := h
      exact ⟨_, Subsemiring.mul_mem _ (EB a) hx, by rw [smul_eq_mul, map_mul, e, mul_left_comm]⟩
    | mem b hb =>
      obtain rfl | hb := hb
      · exact ⟨θ, Eθ, hθ⟩
      obtain ⟨x, e⟩ := dvd b hb.1
      refine ⟨x, E₀ ?_ (div 1 (by rwa [pow_one]) (iξ b hb.2)), e⟩
      obtain ⟨c, hc, c', z, hz, k⟩ := ratio b hb.1 hb.2 x (by rw [W.t_eq]; exact congrArg Subtype.val e)
      have k := (ideal_le (I := RingHom.ker Ω)).2 (fun i => TrivSqZeroExt.ext (coll i) (ΩB _)) k
      rw [RingHom.mem_ker, map_mul] at k
      have k := (mem_nonZeroDivisors (a := Ω z) hz).1 _ k
      rw [map_sub, sub_eq_zero, Algebra.smul_def, map_mul] at k
      exact snd_eq_zero (a := Ω (g c)) hc (ΩB c) 1 (by rw [pow_one, k, ΩB])
  obtain ⟨d, h₁, h₂⟩ : f ∈ dep Ω Ξ θ := by
    clear e
    obtain ⟨f, hf⟩ := f
    induction hf using Algebra.adjoin_induction with
    | algebraMap b => exact EB b
    | add _ _ _ _ h k => exact Subsemiring.add_mem _ h k
    | mul _ _ _ _ h k => exact Subsemiring.mul_mem _ h k
    | mem _ k =>
      obtain ⟨a, rfl⟩ := k
      obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 (gen (W.u_mem a))
      obtain ⟨x, hx, e'⟩ := EI b hb
      rw [ideal_zero, Ideal.mem_comap, Ideal.mem_bot] at hc
      have : G.γ a = x := mul_left_cancel₀ (a := algebraMap B X (G.u a₁))
        (fun k => surf.t_notMem (surf.le (Ideal.mem_sup_left k)))
        (by rw [← ld, ← e, map_add, hc, add_zero]; exact congrArg Subtype.val e')
      simpa only [this] using hx
  rw [div m (b := F) (x := f) (Subtype.ext (by rw [W.t_eq] at e; exact e)) hF] at h₂
  have hd : (Ξ d).fst = 0 := (mul_eq_zero.1 h₂.symm).resolve_right fun k => by
    obtain ⟨_, -, e⟩ := EB b₀
    exact hb₀ (by rw [← hΞ, e, k, mul_zero])
  obtain ⟨n, b, e : g _ ^ n * d = g b⟩ := birational ld d
  have k : g b ∈ 𝔠 := le' ((at𝔓 b).1 (by rw [← hΞ, ← e, map_mul, fst_mul, hd, mul_zero]))
  rw [← e] at k
  have : (Ω d).fst = 0 := le ((pr.mem_or_mem k).resolve_left fun k => tc (pr.mem_of_pow_mem n k))
  rw [h₁, this, zero_mul]

end ArtinAllFields.EisensteinContinuation₃.Surf
