import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.FreePermutationModules

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.HomologyBoundFreeResolution

open Finsupp

variable {Δ : Type} [Group Δ] {Y Z : Type}

noncomputable def copy (n : ℕ) : ((Z × Δ) →₀ ℤ) →ₗ[ℤ] (((ℕ × Z) × Δ) →₀ ℤ) :=
  lift fun z => single ((n, z), (1 : Δ)) 1

theorem eqv_copy (n : ℕ) : Eqv (copy (Δ := Δ) (Z := Z) n) := eqv_lift _

@[simp]
theorem copy_single (n : ℕ) (z : Z) (h : Δ) (c : ℤ) :
    copy n (single (z, h) c) = single ((n, z), h) c := by
  simp [copy]

noncomputable def fromCopies {W : Type}
    (q : ℕ → ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ)) :
    (((ℕ × Z) × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ) :=
  lift fun p => q p.1 (single (p.2, 1) 1)

theorem fromCopies_copy {W : Type} {q : ℕ → ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ)}
    (hq : ∀ n, Eqv (q n)) (n : ℕ) (m : (Z × Δ) →₀ ℤ) : fromCopies q (copy n m) = q n m := by
  have h : fromCopies q ∘ₗ copy n = q n := by
    refine ((eqv_copy n).comp (eqv_lift _)).ext (hq n) fun z => ?_
    simp [fromCopies]
  exact LinearMap.congr_fun h m

theorem ext_copy {M : Type} [AddCommGroup M] {φ ψ : (((ℕ × Z) × Δ) →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ n m, φ (copy n m) = ψ (copy n m)) : φ = ψ := by
  refine Finsupp.lhom_ext fun p c => ?_
  obtain ⟨⟨n, z⟩, g⟩ := p
  simpa using h n (single (z, g) c)

theorem exists_split (K : Submodule ℤ ((Y × Δ) →₀ ℤ)) [Countable K]
    (hinv : ∀ g, ∀ m ∈ K, act g m ∈ K)
    (hfix : ∀ k ∈ K, ∃ θ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ),
      Eqv θ ∧ (∀ m, θ m ∈ K) ∧ θ k = k) :
    ∃ (p : (((ℕ × Y) × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ)) (s : K →ₗ[ℤ] (((ℕ × Y) × Δ) →₀ ℤ)),
      Eqv p ∧ (∀ m, p m ∈ K) ∧ (∀ k : K, p (s k) = k) ∧
        ∀ g (k : K), s ⟨act g k.1, hinv g k.1 k.2⟩ = act g (s k) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat K
  choose θ hθe hθK hθfix using fun k : K => hfix k.1 k.2
  let step : ℕ → {φ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ) // Eqv φ ∧ ∀ m ∈ K, φ m ∈ K} :=
    fun n => Nat.rec ⟨LinearMap.id, eqv_id, fun _ h => h⟩
      (fun i φ => ⟨φ.1 - θ ⟨φ.1 (enum i).1, φ.2.2 _ (enum i).2⟩ ∘ₗ φ.1,
        φ.2.1.sub (φ.2.1.comp (hθe _)),
        fun m hm => K.sub_mem (φ.2.2 m hm) (hθK _ _)⟩) n
  let φ := fun n => (step n).1
  let t := fun i => θ ⟨φ i (enum i).1, (step i).2.2 _ (enum i).2⟩
  have hsucc : ∀ i, φ (i + 1) = φ i - t i ∘ₗ φ i := fun i => rfl
  have hkill : ∀ i, φ (i + 1) (enum i).1 = 0 := by
    intro i
    rw [hsucc, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    exact (hθfix ⟨φ i (enum i).1, (step i).2.2 _ (enum i).2⟩).symm
  have hstay : ∀ i j, i < j → φ j (enum i).1 = 0 := by
    intro i j hij
    induction hij with
    | refl => exact hkill i
    | step _ ih => rw [hsucc]; simp [ih]
  have hev : ∀ k : K, ∃ N, ∀ n, N ≤ n → φ n k.1 = 0 := fun k => by
    obtain ⟨i, rfl⟩ := henum k
    exact ⟨i + 1, fun n hn => hstay i n hn⟩
  choose N hN using hev
  let s0 : K →ₗ[ℤ] (ℕ →₀ ((Y × Δ) →₀ ℤ)) :=
    { toFun := fun k => onFinset (Finset.range (N k)) (fun n => φ n k.1) fun n hn => by
        rw [Finset.mem_range]
        by_contra h
        exact hn (hN k n (not_lt.1 h))
      map_add' := fun a b => by ext n : 1; simp
      map_smul' := fun c a => by ext n : 1; simp }
  let cp : (ℕ →₀ ((Y × Δ) →₀ ℤ)) →ₗ[ℤ] (((ℕ × Y) × Δ) →₀ ℤ) := Finsupp.lsum ℤ copy
  refine ⟨fromCopies t, cp ∘ₗ s0, eqv_lift _, fun m => ?_, fun k => ?_, fun g k => ?_⟩
  · induction m using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact K.zero_mem
    | add a b ha hb => rw [map_add]; exact K.add_mem ha hb
    | single p c =>
      obtain ⟨⟨n, y⟩, h⟩ := p
      rw [fromCopies, lift_single]
      exact K.smul_mem c (hinv h _ (hθK _ _))
  · have htele : ∀ n, ∑ i ∈ Finset.range n, t i (φ i k.1) = k.1 - φ n k.1 := by
      intro n
      induction n with
      | zero => simp [φ, step]
      | succ n ih => rw [Finset.sum_range_succ, ih, hsucc]; simp only [LinearMap.sub_apply,
          LinearMap.comp_apply]; abel
    have hc : ∀ v : ℕ →₀ ((Y × Δ) →₀ ℤ), fromCopies t (cp v) = v.sum fun i m => t i m := by
      intro v
      simp only [cp, Finsupp.lsum_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => fromCopies_copy (fun n => hθe _) i _
    rw [LinearMap.comp_apply, hc]
    simp only [s0, LinearMap.coe_mk, AddHom.coe_mk]
    rw [onFinset_sum _ (fun a => map_zero _), htele, hN k _ le_rfl, sub_zero]
  · have hs : s0 ⟨act g k.1, hinv g k.1 k.2⟩ = (s0 k).mapRange (act g) (map_zero _) := by
      ext n : 1
      simp only [s0, LinearMap.coe_mk, AddHom.coe_mk, mapRange_apply, onFinset_apply]
      exact (step n).2.1 g k.1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hs]
    generalize s0 k = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mapRange_add, ha, hb]
    | single i m =>
      rw [mapRange_single]
      simp only [cp, Finsupp.lsum_single]
      exact eqv_copy i g m

theorem exists_swindle (K : Submodule ℤ ((Y × Δ) →₀ ℤ)) (hinv : ∀ g, ∀ m ∈ K, act g m ∈ K)
    (p : ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ)) (s : K →ₗ[ℤ] ((Z × Δ) →₀ ℤ)) (hp : Eqv p)
    (hpK : ∀ m, p m ∈ K) (hps : ∀ k : K, p (s k) = k)
    (hs : ∀ g (k : K), s ⟨act g k.1, hinv g k.1 k.2⟩ = act g (s k)) :
    ∃ (A : (((ℕ × Z) × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ))
      (B : (((ℕ × Z) × Δ) →₀ ℤ) →ₗ[ℤ] (((ℕ × Z) × Δ) →₀ ℤ)),
      Eqv A ∧ Eqv B ∧ (∀ w, A w ∈ K) ∧
      (∀ k ∈ K, ∀ v, ∃ w, A w = k ∧ B w = v) ∧
      ∀ w, A w = 0 → B w = 0 → w = 0 := by
  classical
  let e : ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ) := s ∘ₗ p.codRestrict K hpK
  have hpe : ∀ m, p (e m) = p m := fun m => hps _
  have hee : ∀ m, e (e m) = e m := fun m => by
    show s (p.codRestrict K hpK (e m)) = s (p.codRestrict K hpK m)
    exact congrArg s (Subtype.ext (hpe m))
  have hes : ∀ k : K, e (s k) = s k := fun k => congrArg s (Subtype.ext (hps k))
  have he : Eqv e := fun g m => by
    have h1 : p.codRestrict K hpK (act g m) = ⟨act g (p m), hinv g _ (hpK m)⟩ :=
      Subtype.ext (hp g m)
    show s (p.codRestrict K hpK (act g m)) = act g (s (p.codRestrict K hpK m))
    rw [h1]
    exact hs g ⟨p m, hpK m⟩
  let qA : ℕ → ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ) := fun n => if n = 0 then p else 0
  let qB : ℕ → ((Z × Δ) →₀ ℤ) →ₗ[ℤ] (((ℕ × Z) × Δ) →₀ ℤ) := fun n =>
    if n = 0 then copy 0 ∘ₗ (LinearMap.id - e)
    else copy (n - 1) ∘ₗ e + copy n ∘ₗ (LinearMap.id - e)
  let qP : ℕ → ((Z × Δ) →₀ ℤ) →ₗ[ℤ] (((ℕ × Z) × Δ) →₀ ℤ) := fun n =>
    copy n ∘ₗ (LinearMap.id - e) + copy (n + 1) ∘ₗ e
  have hqA : ∀ n, Eqv (qA n) := fun n => by
    simp only [qA]; split_ifs
    · exact hp
    · exact eqv_zero
  have hqB : ∀ n, Eqv (qB n) := fun n => by
    simp only [qB]; split_ifs
    · exact (eqv_id.sub he).comp (eqv_copy _)
    · exact (he.comp (eqv_copy _)).add ((eqv_id.sub he).comp (eqv_copy _))
  have hqP : ∀ n, Eqv (qP n) := fun n =>
    ((eqv_id.sub he).comp (eqv_copy _)).add (he.comp (eqv_copy _))
  let A := fromCopies qA
  let B := fromCopies qB
  let P := fromCopies qP
  have cA : ∀ n m, A (copy n m) = qA n m := fromCopies_copy hqA
  have cB : ∀ n m, B (copy n m) = qB n m := fromCopies_copy hqB
  have cP : ∀ n m, P (copy n m) = qP n m := fromCopies_copy hqP
  have hAK : ∀ w, A w ∈ K := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact K.zero_mem
    | add a b ha hb => rw [map_add]; exact K.add_mem ha hb
    | single q c =>
      obtain ⟨⟨n, z⟩, h⟩ := q
      rw [← copy_single n z h c, cA]
      simp only [qA]; split_ifs
      · exact hpK _
      · exact K.zero_mem
  have hAP : A ∘ₗ P = 0 := ext_copy fun n m => by
    rcases n with _ | n <;> simp [cA, cP, qA, qP, hpe]
  have hBP : B ∘ₗ P = LinearMap.id := ext_copy fun n m => by
    rcases n with _ | n <;> simp [cB, cP, qB, qP, hee]
  have hinvl : copy 0 ∘ₗ s ∘ₗ A.codRestrict K hAK + P ∘ₗ B = LinearMap.id :=
    ext_copy fun n m => by
      show copy 0 (s (A.codRestrict K hAK (copy n m))) + P (B (copy n m)) = copy n m
      rcases n with _ | n
      · have : s (A.codRestrict K hAK (copy 0 m)) = e m :=
          congrArg s (Subtype.ext (by simp [cA, qA]))
        rw [this]
        simp [cB, cP, qB, qP, hee]
      · have : A.codRestrict K hAK (copy (n + 1) m) = 0 :=
          Subtype.ext (by simp [cA, qA])
        rw [this, map_zero, map_zero, zero_add]
        simp [cB, cP, qB, qP, hee]
  refine ⟨A, B, eqv_lift _, eqv_lift _, hAK, fun k hk v => ?_, fun w ha hb => ?_⟩
  · refine ⟨copy 0 (s ⟨k, hk⟩) + P v, ?_, ?_⟩
    · have := LinearMap.congr_fun hAP v
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp [cA, qA, this, hps]
    · have := LinearMap.congr_fun hBP v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simp [cB, qB, this, hes]
  · have := LinearMap.congr_fun hinvl w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [hb, show A.codRestrict K hAK w = 0 from Subtype.ext ha] at this
    simpa using this.symm

end ArtinAllFieldsLemmas.HomologyBoundFreeResolution
