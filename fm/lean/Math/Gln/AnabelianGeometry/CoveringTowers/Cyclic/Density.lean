import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Weight

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Persistence

variable {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] {p q : ℕ} {σ : S →+* S}

theorem exists_map_smul_mem {Z : Type} [CommRing Z] [IsNoetherianRing Z] [Module.Finite S M]
    (ψ : Z →+* S) (hψ : ψ.Finite) (I : Ideal Z) (W : AddSubgroup M) (hW : ∀ a, ∀ w ∈ W, ψ a • w ∈ W)
    (x : M) (h : ∀ k : ℕ, ∃ s ∉ I, ∃ w ∈ W, ψ s • x - w ∈ I.map ψ ^ k • (⊤ : Submodule S M)) :
    ∃ s ∉ I, ψ s • x ∈ W := by
  let := ψ.toAlgebra
  let := Module.compHom M ψ
  have : Module.Finite Z S := hψ
  have : IsScalarTower Z S M := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Z M := .trans S M
  let W' : Submodule Z M := { W with smul_mem' := fun a w => hW a w }
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (Submodule.span Z {W'.mkQ x})
  obtain ⟨s, hs, w, hw, e⟩ := h (k + 1)
  have e : s • x - w ∈ I ^ (k + 1) • (⊤ : Submodule Z M) := by
    rw [← Submodule.restrictScalars_top Z S M, ← Ideal.smul_restrictScalars, Ideal.map_pow]
    exact e
  have e : W'.mkQ (s • x - w) ∈ I ^ (k + 1) • (⊤ : Submodule Z (M ⧸ W')) :=
    Submodule.smul_top_le_comap_smul_top _ W'.mkQ e
  rw [map_sub, show W'.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero W').2 hw, sub_zero, map_smul] at e
  have e := (hk (k + 1) k.le_succ).le ⟨e, Submodule.mem_span_singleton.2 ⟨s, rfl⟩⟩
  rw [Nat.add_sub_cancel_left, pow_one] at e
  obtain ⟨a, ha, e⟩ := Submodule.mem_smul_span_singleton.1 (Submodule.smul_mono le_rfl inf_le_right e)
  refine ⟨s - a, fun c => hs (by simpa using add_mem c ha), (Submodule.Quotient.mk_eq_zero W').1 ?_⟩
  change W'.mkQ ((s - a) • x) = 0
  rw [map_smul, sub_smul, e, sub_self]

variable (S p q) in
def HasFiniteFrobenius : Prop := ∃ ψ : S →+* S, ψ.Finite ∧ ∀ a, (p : S) ∣ a ^ q - ψ a

theorem HasFiniteFrobenius.pow (h : HasFiniteFrobenius S p q) (j : ℕ) :
    HasFiniteFrobenius S p (q ^ j) := by
  induction j with
  | zero => exact ⟨.id S, .id S, by simp⟩
  | succ j ih =>
    obtain ⟨ψ, hψ, h⟩ := h
    obtain ⟨ψ', hψ', h'⟩ := ih
    refine ⟨ψ.comp ψ', hψ.comp hψ', fun a => ?_⟩
    simpa [pow_succ, pow_mul] using dvd_add ((h' a).trans (sub_dvd_pow_sub_pow _ _ q)) (h (ψ' a))

theorem HasFiniteFrobenius.exists_pow_smul_mem [IsNoetherianRing S] [Module.Finite S M]
    (hS : HasFiniteFrobenius S p q) (Q : Ideal S) (hpQ : (p : S) ∈ Q)
    (W : AddSubgroup M) (hW : ∀ a : S, ∀ w ∈ W, a ^ q • w ∈ W) (hpW : ∀ w, (p : S) • w ∈ W) (x : M)
    (h : ∀ k : ℕ, ∃ s ∉ Q, ∃ w ∈ W, s ^ q • x - w ∈ (Q ^ k ⊔ .span {(p : S)}) • (⊤ : Submodule S M)) :
    ∃ s ∉ Q, s ^ q • x ∈ W := by
  obtain ⟨ψ, hψ, hd⟩ := hS
  choose c hc using hd
  have e (a : S) : ψ a = a ^ q - p * c a := by rw [← hc, sub_sub_cancel]
  have hQψ : Q ≤ (Q.map ψ).radical := fun a ha => ⟨q, by
    rw [sub_eq_iff_eq_add.1 (hc a), ← map_natCast ψ]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem ψ hpQ)) (Ideal.mem_map_of_mem ψ ha)⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hQψ (IsNoetherian.noetherian Q)
  obtain ⟨s, hs, h⟩ := exists_map_smul_mem ψ hψ Q W
    (fun a w hw => by rw [e, sub_smul, mul_smul]; exact sub_mem (hW a w hw) (hpW _)) x fun k => by
      obtain ⟨s, hs, w, hw, h⟩ := h (n * k)
      rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul, pow_mul] at h
      obtain ⟨y, hy, _, ⟨z, -, rfl⟩, h⟩ := Submodule.mem_sup.1 h
      have h : y + (p : S) • z = s ^ q • x - w := h
      refine ⟨s, hs, w + (p : S) • (z - c s • x), add_mem hw (hpW _), ?_⟩
      convert Submodule.smul_mono_left (Ideal.pow_right_mono hn k) hy using 1
      rw [e, eq_sub_of_add_eq h]
      module
  exact ⟨s, hs, by simpa [e, sub_smul, mul_smul] using add_mem h (hpW (c s • x))⟩

theorem exists_separating [hp : Fact p.Prime] (hσ : ∀ a, σ^[p] a = a) (P : Ideal S) [P.IsPrime]
    (hpP : (p : S) ∈ P) (hP : ∃ a, σ a - a ∉ P) (j : ℕ) {i i' : Fin p} (h : i ≠ i') :
    ∃ a, σ^[i] a ^ p ^ j - σ^[i'] a ^ p ^ j ∉ P := by
  let θ (f : S → S ⧸ P) : S → S ⧸ P := f ∘ σ
  have hθ (n : ℕ) (f) : θ^[n] f = f ∘ σ^[n] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hm : Function.minimalPeriod θ (Ideal.Quotient.mk P) = p :=
    Function.minimalPeriod_eq_prime ((hθ _ _).trans (funext fun a => congrArg _ (hσ a)))
      fun c => hP.elim fun a ha => ha (Ideal.Quotient.eq.1 (congrFun c a))
  have : CharP (S ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpP)
  by_contra! c
  refine h (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := θ) (x := Ideal.Quotient.mk P)
    (by simp [hm]) (by simp [hm]) ?_))
  simp only [hθ]
  exact funext fun a => iterateFrobenius_inj (S ⧸ P) p j (by
    simpa [iterateFrobenius_def] using Ideal.Quotient.eq.2 (c a))

theorem exists_pow_smul_mem_of_conjugates {ι : Type} (φ : M ≃+ M)
    (hφ : ∀ (a : S) m, φ (a • m) = σ a • φ m) (hq : 0 < q) (P : Ideal S) [hP : P.IsPrime]
    (hsep : ∀ i i' : Fin p, i ≠ i' → ∃ a, σ^[i] a ^ q - σ^[i'] a ^ q ∉ P)
    (W : AddSubgroup (Fin p × ι → M)) (hW : ∀ a : S, ∀ w ∈ W, a ^ q • w ∈ W)
    (h : ∀ m : ι → M, ∃ s ∉ P, s ^ q • (fun i : Fin p × ι => φ^[i.1] (m i.2)) ∈ W)
    (n : Fin p × ι → M) : ∃ s ∉ P, s ^ q • n ∈ W := by
  let V : AddSubgroup (Fin p × ι → M) :=
    { carrier := {n | ∃ s ∉ P, s ^ q • n ∈ W}
      zero_mem' := ⟨1, P.primeCompl.one_mem, by simp⟩
      neg_mem' := fun ⟨s, hs, h⟩ => ⟨s, hs, by simpa using h⟩
      add_mem' := fun ⟨s, hs, h⟩ ⟨t, ht, k⟩ => ⟨s * t, P.primeCompl.mul_mem hs ht, by
        convert add_mem (hW t _ h) (hW s _ k) using 1
        module⟩ }
  have hV (a : S) {n} : n ∈ V → a ^ q • n ∈ V := fun ⟨s, hs, h⟩ =>
    ⟨s, hs, by rw [smul_comm]; exact hW a _ h⟩
  have hφ' (i : ℕ) (a : S) (m) : φ^[i] (a ^ q • m) = σ^[i] a ^ q • φ^[i] m := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, hφ, map_pow]
  have key (k : Fin p) (t : Finset (Fin p)) (hk : k ∉ t) : ∃ c : Fin p → S, c k ∉ P ∧
      (∀ i ∈ t, c i = 0) ∧ ∀ m : ι → M, (fun i : Fin p × ι => c i.1 • φ^[i.1] (m i.2)) ∈ V := by
    induction t using Finset.induction with
    | empty => exact ⟨1, P.primeCompl.one_mem, by simp, fun m => by
        simp only [Pi.one_apply, one_smul]; exact h m⟩
    | insert l t _ ih =>
      rw [Finset.mem_insert, not_or] at hk
      obtain ⟨c, hc, ht, hm⟩ := ih hk.2
      obtain ⟨a, ha⟩ := hsep k l hk.1
      refine ⟨fun i => (σ^[i] a ^ q - σ^[l] a ^ q) * c i, P.primeCompl.mul_mem ha hc,
        by simp +contextual [ht], fun m => ?_⟩
      convert sub_mem (hm (a ^ q • m)) (hV (σ^[l] a) (hm m)) using 1
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, hφ']
      module
  have e : n = ∑ k : Fin p, fun i => if i.1 = k then n i else 0 := by funext i; simp
  change n ∈ V
  rw [e]
  refine sum_mem fun k _ => ?_
  obtain ⟨c, hc, ht, hm⟩ := key k {k}ᶜ (by simp)
  choose m hn using fun l => φ.surjective.iterate k (c k ^ (q - 1) • n (k, l))
  obtain ⟨s, hs, hw⟩ := hm m
  refine ⟨s * c k, P.primeCompl.mul_mem hs hc, ?_⟩
  rw [mul_pow, mul_smul]
  convert hw using 2
  funext ⟨i, l⟩
  by_cases hi : i = k
  · simp [hi, hn, smul_smul, mul_pow_sub_one hq.ne']
  · simp [hi, ht i (by simpa)]

theorem Approximates.transitive [hp : Fact p.Prime] [IsNoetherianRing S] [Module.Finite S M]
    {φ : M ≃+ M} {R B : Subring (Module.End S M)} {Z : Submonoid S} (A : Approximates p σ φ R Z)
    (hσ : ∀ a, σ^[p] a = a) (hS : HasFiniteFrobenius S p p) {j : ℕ} (hRB : R ≤ B)
    (hB : ∀ a : S, ∀ z ∈ B, a ^ p ^ j • z ∈ B) {P Q : Ideal S} [P.IsPrime] (hPQ : P ≤ Q)
    (hpP : (p : S) ∈ P) (hP : ∃ a, σ a - a ∉ P) (hQ : ∀ a, σ a - a ∈ Q)
    (hZ : ∀ s ∈ Z, ∃ b ∉ Q, s = b ^ p ^ j) {ι : Type} [Fintype ι] {v : ι → M}
    (hv : ∀ n : ι → M, ∃ z ∈ R, ∃ s ∈ Z, ∀ l, z (v l) - s • n l ∈ filtration p σ M 1)
    (n : Fin p × ι → M) :
    ∃ s ∉ P, ∃ z ∈ B, ∃ x : Fin p × ι → M, ∀ i, s ^ p ^ j • n i = z (φ^[i.1] (v i.2)) + (p : S) • x i := by
  classical
  let W : AddSubgroup (Fin p × ι → M) :=
    { carrier := {n | ∃ z ∈ B, ∃ x : Fin p × ι → M, ∀ i, n i = z (φ^[i.1] (v i.2)) + (p : S) • x i}
      zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
      neg_mem' := fun ⟨z, hz, x, h⟩ => ⟨-z, neg_mem hz, -x, fun i => by simp [h, add_comm]⟩
      add_mem' := fun ⟨z, hz, x, h⟩ ⟨z', hz', x', h'⟩ => ⟨z + z', add_mem hz hz', x + x', fun i => by
        simp only [Pi.add_apply, h, h', LinearMap.add_apply]
        module⟩ }
  have hW (a : S) (w) : w ∈ W → a ^ p ^ j • w ∈ W := fun ⟨z, hz, x, h⟩ =>
    ⟨_, hB a z hz, a ^ p ^ j • x, fun i => by
      simp only [Pi.smul_apply, h, LinearMap.smul_apply]
      module⟩
  have hq := pow_pos hp.out.pos j
  refine exists_pow_smul_mem_of_conjugates φ A.semilinear hq P
    (fun _ _ => exists_separating hσ P hpP hP j) W hW (fun m => ?_) n
  refine ((hS.pow j).exists_pow_smul_mem Q (hPQ hpP) W hW (fun w => ⟨0, zero_mem _, w, by simp⟩) _
    fun k => ?_).imp fun s h => ⟨fun c => h.1 (hPQ c), h.2⟩
  obtain ⟨z, hz, s, hs, h⟩ := A.dense hv (k * p) m
  have hφ {x : M} (hx : x ∈ filtration p σ M (k * p)) : φ x ∈ filtration p σ M (k * p) := by
    refine Submodule.smul_induction_on hx (fun a ha x _ => ?_) fun x y hx hy => ?_
    · simpa [A.semilinear] using ((HasWeight.sub ha).mono.add ha).smul_mem (φ x)
    · rw [map_add]; exact add_mem hx hy
  have h (i : ℕ) (l) : s • φ^[i] (m l) - z (φ^[i] (v l)) ∈ filtration p σ M (k * p) := by
    induction i with
    | zero => simpa using neg_mem (h l)
    | succ i ih =>
      simpa only [Function.iterate_succ_apply', map_sub, A.semilinear, A.commute z hz, A.fixed s hs]
        using hφ ih
  obtain ⟨b, hb, rfl⟩ := hZ s hs
  refine ⟨b, hb, fun i => z (φ^[i.1] (v i.2)), ⟨z, hRB hz, 0, by simp⟩,
    Submodule.smul_mono_left (weightIdeal_le hp.out hσ hQ k) ?_⟩
  rw [← Finset.univ_sum_single (_ - _)]
  exact sum_mem fun i _ =>
    Submodule.smul_top_le_comap_smul_top _ (LinearMap.single S (fun _ => M) i) (h i.1 i.2)

theorem exists_pow_smul_mem_of_transitive {κ : Type} [Fintype κ] (hq : 0 < q)
    {B : Subring (Module.End S M)} (hB : ∀ a : S, ∀ z ∈ B, a ^ q • z ∈ B)
    (hpB : ∀ z, (p : S) • z ∈ B) {P : Ideal S} [hP : P.IsPrime] (hpP : (p : S) ∈ P) {t : S} (ht : t ∉ P)
    (f : M →ₗ[S] κ → S) (g : (κ → S) →ₗ[S] M) (hfg : ∀ x, f (g x) = t • x) (hgf : ∀ m, g (f m) = t • m)
    (u : κ → M)
    (h : ∀ n : κ → M, ∃ s ∉ P, ∃ z ∈ B, ∃ x : κ → M, ∀ i, s ^ q • n i = z (u i) + (p : S) • x i)
    (F : Module.End S M) : ∃ s ∉ P, s ^ q • F ∈ B := by
  classical
  let U := LinearMap.toMatrix' (f ∘ₗ Fintype.linearCombination S u)
  have hU : U.det ∉ P := by
    obtain ⟨s, hs, z, -, x, h⟩ := h fun i => g (Pi.single i 1)
    have h0 : (p : S ⧸ P) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpP
    have e : (Ideal.Quotient.mk P).mapMatrix (LinearMap.toMatrix' (f ∘ₗ z ∘ₗ g) * U) =
        Matrix.diagonal fun _ => Ideal.Quotient.mk P (t * (s ^ q * t)) := by
      rw [← LinearMap.toMatrix'_comp]
      ext i k
      by_cases hi : i = k <;> simp [hgf, eq_sub_of_add_eq (h k).symm, hfg, h0, hi]
    intro c
    have e := congrArg Matrix.det e
    rw [← RingHom.map_det, Matrix.det_mul, Ideal.Quotient.eq_zero_iff_mem.2 (P.mul_mem_left _ c),
      Matrix.det_diagonal] at e
    exact Finset.prod_ne_zero_iff.2 (fun _ _ => mt Ideal.Quotient.eq_zero_iff_mem.1
      (P.primeCompl.mul_mem ht (P.primeCompl.mul_mem (P.primeCompl.pow_mem hs q) ht))) e.symm
  let c : M →ₗ[S] κ → S := t • Matrix.toLin' U.adjugate ∘ₗ f
  have hc (m : M) : Fintype.linearCombination S u (c m) = (U.det * t) • m := by
    have e : f (Fintype.linearCombination S u (U.adjugate.mulVec (f m))) = U.det • f m := by
      rw [← LinearMap.comp_apply, ← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa [c, hgf, mul_smul] using congrArg g e
  obtain ⟨s, hs, z, hz, x, h⟩ := h fun i => F (u i)
  have e : (U.det * t) • (s ^ q • F - z) = (p : S) • Fintype.linearCombination S x ∘ₗ c := by
    ext m
    rw [LinearMap.smul_apply, ← map_smul, ← hc]
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, h, add_sub_cancel_left, LinearMap.comp_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  refine ⟨U.det * t * s, P.primeCompl.mul_mem (P.primeCompl.mul_mem hU ht) hs, ?_⟩
  convert add_mem (hB (U.det * t) z hz)
    (hpB ((U.det * t) ^ (q - 1) • Fintype.linearCombination S x ∘ₗ c)) using 1
  rw [smul_comm (p : S), ← e, smul_smul, pow_sub_one_mul hq.ne']
  module

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Persistence
