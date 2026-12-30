import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.SetTheoreticLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TameLiftDecompositionGroup
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

section Lin
variable {R D : Type} [CommRing R] [CommRing D] {φ : R →+* D} {K : Ideal R} {l : R → D}

theorem idealLinear_map_zero (h : Smo.Fn φ K l) : l 0 = 0 := by
  have h0 := h.add 0 K.zero_mem 0 K.zero_mem
  rw [add_zero] at h0
  exact (left_eq_add.1 h0)

theorem idealLinear_map_neg (h : Smo.Fn φ K l) {y : R} (hy : y ∈ K) : l (-y) = -l y := by
  have h1 := h.mul (-1) y hy
  rw [neg_one_mul, map_neg, map_one, neg_one_mul] at h1
  exact h1

theorem idealLinear_map_sub (h : Smo.Fn φ K l) {a b : R} (ha : a ∈ K) (hb : b ∈ K) : l (a - b) = l a - l b := by
  rw [sub_eq_add_neg, h.add a ha (-b) (K.neg_mem hb), idealLinear_map_neg h hb, ← sub_eq_add_neg]

theorem idealLinear_map_sum (h : Smo.Fn φ K l) {ι : Type} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ K) :
    l (∑ i ∈ s, f i) = ∑ i ∈ s, l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using idealLinear_map_zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h.add _ (hf a (Finset.mem_insert_self a s)) _ (K.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def EntriesMemIdeal₃ (K : Ideal R) (M : Matrix ι ι R) : Prop := ∀ i j, M i j ∈ K

theorem entriesMemIdeal_add {M N : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (hN : EntriesMemIdeal₃ K N) : EntriesMemIdeal₃ K (M + N) := fun i j => K.add_mem (hM i j) (hN i j)
theorem entriesMemIdeal_sub {M N : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (hN : EntriesMemIdeal₃ K N) : EntriesMemIdeal₃ K (M - N) := fun i j => K.sub_mem (hM i j) (hN i j)
theorem entriesMemIdeal_neg {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) : EntriesMemIdeal₃ K (-M) := fun i j => K.neg_mem (hM i j)
theorem entriesMemIdeal_zero : EntriesMemIdeal₃ K (0 : Matrix ι ι R) := fun _ _ => K.zero_mem
theorem entriesMemIdeal_mul_left (P : Matrix ι ι R) {N : Matrix ι ι R} (hN : EntriesMemIdeal₃ K N) : EntriesMemIdeal₃ K (P * N) := fun i j => by
  rw [Matrix.mul_apply]; exact K.sum_mem fun k _ => K.mul_mem_left _ (hN k j)
theorem entriesMemIdeal_mul_right₂ {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (P : Matrix ι ι R) : EntriesMemIdeal₃ K (M * P) := fun i j => by
  rw [Matrix.mul_apply]; exact K.sum_mem fun k _ => K.mul_mem_right _ (hM i k)
theorem entriesMemIdeal_smul (a : R) {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) : EntriesMemIdeal₃ K (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact K.mul_mem_left _ (hM i j)
theorem entriesMemIdeal_sum {κ : Type} (s : Finset κ) (M : κ → Matrix ι ι R) (hM : ∀ a ∈ s, EntriesMemIdeal₃ K (M a)) : EntriesMemIdeal₃ K (∑ a ∈ s, M a) :=
  fun i j => by rw [Matrix.sum_apply]; exact K.sum_mem fun a ha => hM a ha i j

theorem map_add' (h : Smo.Fn φ K l) {M N : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (hN : EntriesMemIdeal₃ K N) :
    (M + N).map l = M.map l + N.map l := by
  ext i j; simp only [Matrix.map_apply, Matrix.add_apply]; exact h.add _ (hM i j) _ (hN i j)
theorem map_sub' (h : Smo.Fn φ K l) {M N : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (hN : EntriesMemIdeal₃ K N) :
    (M - N).map l = M.map l - N.map l := by
  ext i j; simp only [Matrix.map_apply, Matrix.sub_apply]; exact idealLinear_map_sub h (hM i j) (hN i j)
theorem map_neg' (h : Smo.Fn φ K l) {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) : (-M).map l = -M.map l := by
  ext i j; simp only [Matrix.map_apply, Matrix.neg_apply]; exact idealLinear_map_neg h (hM i j)
theorem map_zero' (h : Smo.Fn φ K l) : (0 : Matrix ι ι R).map l = 0 := by
  ext i j; simp only [Matrix.map_apply, Matrix.zero_apply]; exact idealLinear_map_zero h
theorem map_mul_left' (h : Smo.Fn φ K l) (P : Matrix ι ι R) {N : Matrix ι ι R} (hN : EntriesMemIdeal₃ K N) :
    (P * N).map l = P.map φ * N.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [idealLinear_map_sum h _ _ fun k _ => K.mul_mem_left _ (hN k j)]
  exact Finset.sum_congr rfl fun k _ => h.mul _ _ (hN k j)
theorem map_mul_right' (h : Smo.Fn φ K l) {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (P : Matrix ι ι R) :
    (M * P).map l = M.map l * P.map φ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [idealLinear_map_sum h _ _ fun k _ => K.mul_mem_right _ (hM i k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, h.mul _ _ (hM i k), mul_comm]
theorem map_phi_zero (h : Smo.Fn φ K l) {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) : M.map φ = 0 := by
  ext i j; simp only [Matrix.map_apply, Matrix.zero_apply]; exact h.le _ (hM i j)
theorem map_mul_eq_zero_of_entriesMemIdeal (h : Smo.Fn φ K l) {M N : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) (hN : EntriesMemIdeal₃ K N) : (M * N).map l = 0 := by
  rw [map_mul_right' h hM, map_phi_zero h hN, mul_zero]
theorem map_smul' (h : Smo.Fn φ K l) (a : R) {M : Matrix ι ι R} (hM : EntriesMemIdeal₃ K M) : (a • M).map l = φ a • M.map l := by
  ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]; exact h.mul _ _ (hM i j)
theorem map_sum' (h : Smo.Fn φ K l) {κ : Type} (s : Finset κ) (M : κ → Matrix ι ι R) (hM : ∀ a ∈ s, EntriesMemIdeal₃ K (M a)) :
    (∑ a ∈ s, M a).map l = ∑ a ∈ s, (M a).map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply]
  exact idealLinear_map_sum h _ _ fun a ha => hM a ha i j

theorem map_pow_sub (h : Smo.Fn φ K l) (X : Matrix ι ι R) {Δ : Matrix ι ι R} (hΔ : EntriesMemIdeal₃ K Δ) (i : ℕ) :
    EntriesMemIdeal₃ K ((X + Δ) ^ i - X ^ i) ∧
    ((X + Δ) ^ i - X ^ i).map l = ∑ j ∈ Finset.range i, X.map φ ^ j * Δ.map l * X.map φ ^ (i - 1 - j) := by
  induction i with
  | zero => simpa using ⟨entriesMemIdeal_zero, map_zero' h⟩
  | succ i ih =>
    have he : (X + Δ) ^ (i + 1) - X ^ (i + 1) = ((X + Δ) ^ i - X ^ i) * X + (X + Δ) ^ i * Δ := by
      rw [pow_succ, pow_succ, mul_add, sub_mul]; abel
    have hXD : (X + Δ).map φ = X.map φ := by
      rw [Matrix.map_add (f := φ) (map_add φ), map_phi_zero h hΔ, add_zero]
    rw [he]
    refine ⟨entriesMemIdeal_add (entriesMemIdeal_mul_right₂ ih.1 X) (entriesMemIdeal_mul_left _ hΔ), ?_⟩
    rw [map_add' h (entriesMemIdeal_mul_right₂ ih.1 X) (entriesMemIdeal_mul_left _ hΔ), map_mul_right' h ih.1, ih.2, map_mul_left' h _ hΔ,
      Finset.sum_range_succ, Finset.sum_mul]
    have hp : ((X + Δ) ^ i).map φ = X.map φ ^ i := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hXD]
    rw [hp]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < i := Finset.mem_range.1 hj
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega
    · simp
end Lin

section Main
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem tame_of_lift {D : Setting p} {S : D.K.Lev} (L : Dom E) (c : Cmp D.K n L) (hc : ∀ v, IsLift (c v))
    [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f}
    (ht : Smo.Fn ((Ideal.Quotient.mk (RingHom.ker f)).comp π) (RingHom.ker π) t)
    {x : D.K.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime D.K → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime D.K → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η) (v : TamePrime D.K)
    (y : D.K.G → Mat n (MvPowerSeries (Fin m) L))
    (hyπ : ∀ g ∈ Dec v.1, (y g).map π = (uSol c S).x g)
    (hymul : ∀ g ∈ Dec v.1, ∀ h ∈ Dec v.1, y (g * h) = y g * y h)
    (hτ : tau v.1 ∈ Dec v.1) (hφ : frob v.1 ∈ Dec v.1)
    (comp_eq_chart : y (tau v.1) = 1 + ∑ i, η v i • (y (frob v.1) - 1) ^ i.1)
    (hcont : IsCont (U c S ⧸ RingHom.ker f) (fun g : Dec v.1 => (y ↑g - x ↑g).map t)) :
    ∃ (k : D.K.G → Mat n (U c S ⧸ RingHom.ker f)) (δη : Fin (n + 1) → U c S ⧸ RingHom.ker f),
      IsCont (U c S ⧸ RingHom.ker f) (fun g : Dec v.1 => k ↑g) ∧
      (∀ g h : Dec v.1, (liftProductDefect x ↑g ↑h).map t = k (↑g * ↑h) -
        ((uSol c S).x ↑g).map (Ideal.Quotient.mk (RingHom.ker f)) * k ↑h -
        k ↑g * ((uSol c S).x ↑h).map (Ideal.Quotient.mk (RingHom.ker f))) ∧
      (tameChartDefect x η v).map t + k (tau v.1) - chartLin (((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk (RingHom.ker f)))
        (fun i => Ideal.Quotient.mk (RingHom.ker f) ((uSol c S).η v i)) 0 (k (frob v.1)) = 0 := by
  classical
  set φ := (Ideal.Quotient.mk (RingHom.ker f)).comp π with hφdef
  have hK : ∀ g ∈ Dec v.1, EntriesMemIdeal₃ (RingHom.ker π) (y g - x g) := fun g hg i j => by
    rw [RingHom.mem_ker, Matrix.sub_apply, map_sub]
    have h1 := congrArg (fun M => M i j) (hyπ g hg)
    have h2 := congrArg (fun M => M i j) (hx.x_map g)
    simp only [Matrix.map_apply] at h1 h2
    rw [h1, h2, sub_self]
  have hmapφ : ∀ g ∈ Dec v.1, (y g).map φ = ((uSol c S).x g).map (Ideal.Quotient.mk (RingHom.ker f)) := by
    intro g hg
    rw [hφdef, RingHom.coe_comp, ← Matrix.map_map, hyπ g hg]
  refine ⟨fun g => (y g - x g).map t, 0, hcont, ?_, ?_⟩
  · intro g h
    have hgh : (↑g * ↑h : D.K.G) ∈ Dec v.1 := (Dec v.1).mul_mem g.2 h.2
    have heq : liftProductDefect x ↑g ↑h = (y (↑g * ↑h) - x (↑g * ↑h)) - y ↑g * (y ↑h - x ↑h) - (y ↑g - x ↑g) * y ↑h +
        (y ↑g - x ↑g) * (y ↑h - x ↑h) := by
      unfold liftProductDefect; rw [hymul g g.2 h h.2]; noncomm_ring
    have hA := hK g g.2
    have hB := hK h h.2
    have hC := hK _ hgh
    rw [heq, map_add' ht (entriesMemIdeal_sub (entriesMemIdeal_sub hC (entriesMemIdeal_mul_left _ hB)) (entriesMemIdeal_mul_right₂ hA _)) (entriesMemIdeal_mul_right₂ hA _),
      map_mul_eq_zero_of_entriesMemIdeal ht hA hB, add_zero,
      map_sub' ht (entriesMemIdeal_sub hC (entriesMemIdeal_mul_left _ hB)) (entriesMemIdeal_mul_right₂ hA _),
      map_sub' ht hC (entriesMemIdeal_mul_left _ hB), map_mul_left' ht _ hB, map_mul_right' ht hA,
      hmapφ g g.2, hmapφ h h.2]
  · have hD := hK _ hφ
    have hE := hK _ hτ
    set X := x (frob v.1) - 1 with hX
    set Δ := y (frob v.1) - x (frob v.1) with hΔ
    have hyX : y (frob v.1) - 1 = X + Δ := by rw [hX, hΔ]; abel
    have hdefE : tameChartDefect x η v = -(y (tau v.1) - x (tau v.1)) + ∑ i, η v i • ((X + Δ) ^ i.1 - X ^ i.1) := by
      unfold tameChartDefect
      rw [comp_eq_chart, ← hyX]
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [hX]; abel
    have hps := fun i : Fin (n + 1) => map_pow_sub ht X hD i.1
    have hXφ : X.map φ = ((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk (RingHom.ker f)) - 1 := by
      rw [hX, Matrix.map_sub (f := φ) (map_sub φ), ← hmapφ _ hφ]
      have : (y (frob v.1)).map φ = (x (frob v.1)).map φ := by
        have := map_phi_zero ht hD
        rw [Matrix.map_sub (f := φ) (map_sub φ), sub_eq_zero] at this
        exact this
      rw [this, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have hηφ : ∀ i, φ (η v i) = Ideal.Quotient.mk (RingHom.ker f) ((uSol c S).η v i) := fun i => by
      rw [hφdef, RingHom.comp_apply, hx.η_map]
    rw [hdefE, map_add' ht (entriesMemIdeal_neg hE) (entriesMemIdeal_sum _ _ fun i _ => entriesMemIdeal_smul _ (hps i).1), map_neg' ht hE,
      map_sum' ht _ _ fun i _ => entriesMemIdeal_smul _ (hps i).1]
    simp only [map_smul' ht _ (hps _).1, (hps _).2, hXφ, hηφ, chartLin, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    abel
end Main

section Mem
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁}

theorem frob_mem_dec (v : F.Prime) : frob v ∈ Dec v := by
  classical
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K v.place
  have hex : ∃ g : F.G, Place.IsFrob F.G v.place ↑g := ⟨⟨φ, hφ.1⟩, hφ⟩
  have hs : Place.IsFrob F.G v.place ↑(frob v) := Classical.epsilon_spec hex
  exact Subgroup.mem_subgroupOf.2 hs.mem_D

theorem tau_mem_dec (v : F.Prime) (hv : ¬ Wild v) : tau v ∈ Dec v := by
  classical
  have hex : ∃ g : F.G, Place.IsTau F.G v.place ↑g ∧ (v.place.I ≤ F.G → v.place.tame ↑g = 1) := by
    by_cases hI : v.place.I ≤ F.G
    · obtain ⟨τ, hτI, hτ1⟩ := Place.tame_surjOn hv 1
      refine ⟨⟨τ, hI hτI⟩, ⟨⟨hτI, hI hτI⟩, fun σ _ => ?_⟩, fun _ => hτ1⟩
      rw [hτ1]; exact one_dvd _
    · obtain ⟨τ, hτ⟩ := Place.exists_isTau F.K hv
      exact ⟨⟨τ, hτ.1.2⟩, hτ, fun h => absurd h hI⟩
  have hs := (Classical.epsilon_spec hex).1
  exact Subgroup.mem_subgroupOf.2 (Place.I_le_D _ hs.1.1)
end Mem
end ArtinAllFieldsProofs.TameLiftDecompositionGroup
