import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.CommutativeFamily
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.IdempotentChainMapExistence

section cohom
variable {K T ι : Type} [Field K] [CommRing T] [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
  (Z B : ∀ i, Submodule K (Fin (n i) → K)) (op : T → ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)

structure OpHyp : Prop where
  hZ : ∀ s i, ∀ x ∈ Z i, op s i *ᵥ x ∈ Z i
  hB : ∀ s i, ∀ x ∈ B i, op s i *ᵥ x ∈ B i
  hmul : ∀ s t i, ∀ x ∈ Z i, op (s * t) i *ᵥ x - op s i *ᵥ (op t i *ᵥ x) ∈ B i
  hadd : ∀ s t i, ∀ x ∈ Z i, op (s + t) i *ᵥ x - (op s i *ᵥ x + op t i *ᵥ x) ∈ B i
  hone : ∀ i, ∀ x ∈ Z i, op 1 i *ᵥ x - x ∈ B i

def TotalCycles : Submodule K (∀ i, Fin (n i) → K) := Submodule.pi Set.univ Z
def TotalBoundaries : Submodule K (TotalCycles Z) := (Submodule.pi Set.univ B).comap (TotalCycles Z).subtype
abbrev TotalCohomologyQuotient : Type := (TotalCycles Z) ⧸ TotalBoundaries Z B

variable {Z B op}

def mv (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (w : ∀ i, Fin (n i) → K) : ∀ i, Fin (n i) → K :=
  fun i => M i *ᵥ w i

theorem mv_sub (M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (w : ∀ i, Fin (n i) → K) :
    mv (fun i => M i - N i) w = mv M w - mv N w := by funext i; simp [mv, sub_mulVec]
theorem mv_add (M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (w : ∀ i, Fin (n i) → K) :
    mv (fun i => M i + N i) w = mv M w + mv N w := by funext i; simp [mv, add_mulVec]
theorem mv_smul (k : K) (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (w : ∀ i, Fin (n i) → K) :
    mv (fun i => k • M i) w = k • mv M w := by funext i; simp [mv, smul_mulVec]
theorem mv_mul (M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (w : ∀ i, Fin (n i) → K) :
    mv (fun i => M i * N i) w = mv M (mv N w) := by funext i; simp [mv, mulVec_mulVec]
theorem mv_one (w : ∀ i, Fin (n i) → K) : mv (fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) K)) w = w := by
  funext i; simp [mv]
theorem mv_zero (w : ∀ i, Fin (n i) → K) : mv (fun i => (0 : Matrix (Fin (n i)) (Fin (n i)) K)) w = 0 := by
  funext i; simp [mv]

theorem mem_totalCycles_iff {w : ∀ i, Fin (n i) → K} : w ∈ TotalCycles Z ↔ ∀ i, w i ∈ Z i := by simp [TotalCycles, Submodule.mem_pi]

theorem mk_eq {w w' : TotalCycles Z} (h : ∀ i, (w : ∀ i, Fin (n i) → K) i - (w' : ∀ i, Fin (n i) → K) i ∈ B i) :
    (Submodule.Quotient.mk w : TotalCohomologyQuotient Z B) = Submodule.Quotient.mk w' :=
  (Submodule.Quotient.eq _).2 (by simpa [TotalBoundaries, Submodule.mem_pi] using h)

theorem of_mk_eq {w w' : TotalCycles Z} (h : (Submodule.Quotient.mk w : TotalCohomologyQuotient Z B) = Submodule.Quotient.mk w') (i : ι) :
    (w : ∀ i, Fin (n i) → K) i - (w' : ∀ i, Fin (n i) → K) i ∈ B i := by
  have := (Submodule.Quotient.eq _).1 h
  simp only [TotalBoundaries, Submodule.mem_comap, Submodule.mem_pi] at this
  simpa using this i (Set.mem_univ i)

def Rep (F : Module.End K (TotalCohomologyQuotient Z B)) (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) : Prop :=
  ∀ w : TotalCycles Z, ∃ hw : mv M w ∈ TotalCycles Z, F (Submodule.Quotient.mk w) = Submodule.Quotient.mk ⟨mv M w, hw⟩

def opQ (h : OpHyp Z B op) (s : T) : Module.End K (TotalCohomologyQuotient Z B) :=
  Submodule.mapQ _ _ ((LinearMap.pi fun i => (op s i).mulVecLin.comp (LinearMap.proj i)).restrict
    (p := TotalCycles Z) (q := TotalCycles Z) (fun w hw => mem_totalCycles_iff.2 fun i => h.hZ s i _ (mem_totalCycles_iff.1 hw i))) (fun w hw => by
    simp only [TotalBoundaries, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.coe_subtype] at hw ⊢
    intro i; exact h.hB s i _ (hw i))

theorem rep_op (h : OpHyp Z B op) (s : T) : Rep (opQ h s) (op s) := fun w =>
  ⟨mem_totalCycles_iff.2 fun i => h.hZ s i _ (mem_totalCycles_iff.1 w.2 i), rfl⟩

theorem rep_ext {F G : Module.End K (TotalCohomologyQuotient Z B)} {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K} (hF : Rep F M) (hG : Rep G M) :
    F = G := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨h1, e1⟩ := hF w; obtain ⟨h2, e2⟩ := hG w; rw [e1, e2]

theorem rep_congr {F : Module.End K (TotalCohomologyQuotient Z B)} {M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K} (hF : Rep F M)
    (h : ∀ w : TotalCycles Z, ∀ i, M i *ᵥ (w : ∀ i, Fin (n i) → K) i - N i *ᵥ (w : ∀ i, Fin (n i) → K) i ∈ B i)
    (hN : ∀ w : TotalCycles Z, mv N w ∈ TotalCycles Z) : Rep F N := fun w => by
  obtain ⟨h1, e1⟩ := hF w
  exact ⟨hN w, e1.trans (mk_eq fun i => h w i)⟩

theorem rep_one : Rep (Z := Z) (B := B) 1 (fun i => 1) := fun w =>
  ⟨by rw [mv_one]; exact w.2, by simp only [Module.End.one_apply]; congr 1; ext1; exact (mv_one _).symm⟩

theorem rep_sub {F G : Module.End K (TotalCohomologyQuotient Z B)} {M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K}
    (hF : Rep F M) (hG : Rep G N) : Rep (F - G) (fun i => M i - N i) := fun w => by
  obtain ⟨h1, e1⟩ := hF w; obtain ⟨h2, e2⟩ := hG w
  refine ⟨by rw [mv_sub]; exact (TotalCycles Z).sub_mem h1 h2, ?_⟩
  rw [LinearMap.sub_apply, e1, e2, ← Submodule.Quotient.mk_sub]; congr 1; ext1; exact (mv_sub M N _).symm

theorem rep_add {F G : Module.End K (TotalCohomologyQuotient Z B)} {M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K}
    (hF : Rep F M) (hG : Rep G N) : Rep (F + G) (fun i => M i + N i) := fun w => by
  obtain ⟨h1, e1⟩ := hF w; obtain ⟨h2, e2⟩ := hG w
  refine ⟨by rw [mv_add]; exact (TotalCycles Z).add_mem h1 h2, ?_⟩
  rw [LinearMap.add_apply, e1, e2, ← Submodule.Quotient.mk_add]; congr 1; ext1; exact (mv_add M N _).symm

theorem rep_smul (k : K) {F : Module.End K (TotalCohomologyQuotient Z B)} {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K}
    (hF : Rep F M) : Rep (k • F) (fun i => k • M i) := fun w => by
  obtain ⟨h1, e1⟩ := hF w
  refine ⟨by rw [mv_smul]; exact (TotalCycles Z).smul_mem k h1, ?_⟩
  rw [LinearMap.smul_apply, e1, ← Submodule.Quotient.mk_smul]; congr 1; ext1; exact (mv_smul k M _).symm

theorem rep_mul {F G : Module.End K (TotalCohomologyQuotient Z B)} {M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K}
    (hF : Rep F M) (hG : Rep G N) : Rep (F * G) (fun i => M i * N i) := fun w => by
  obtain ⟨h2, e2⟩ := hG w
  obtain ⟨h1, e1⟩ := hF ⟨_, h2⟩
  refine ⟨by rw [mv_mul]; exact h1, ?_⟩
  rw [Module.End.mul_apply, e2, e1]; congr 1; ext1; exact (mv_mul M N _).symm

theorem rep_zero : Rep (Z := Z) (B := B) 0 (fun i => 0) := fun w =>
  ⟨by rw [mv_zero]; exact (TotalCycles Z).zero_mem, by
    rw [LinearMap.zero_apply, ← Submodule.Quotient.mk_zero]; congr 1; ext1; exact (mv_zero _).symm⟩

theorem rep_pow {F : Module.End K (TotalCohomologyQuotient Z B)} {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K}
    (hF : Rep F M) (p : ℕ) : Rep (F ^ p) (fun i => M i ^ p) := by
  induction p with
  | zero => simpa using (rep_one (Z := Z) (B := B))
  | succ p ih => simpa [pow_succ] using rep_mul ih hF

theorem rep_sum {m : ℕ} {F : Fin m → Module.End K (TotalCohomologyQuotient Z B)} {M : Fin m → ∀ i, Matrix (Fin (n i)) (Fin (n i)) K}
    (hF : ∀ j, Rep (F j) (M j)) : Rep (∑ j, F j) (fun i => ∑ j, M j i) := by
  classical
  have key : ∀ S : Finset (Fin m), Rep (∑ j ∈ S, F j) (fun i => ∑ j ∈ S, M j i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (rep_zero (Z := Z) (B := B))
    | insert a S ha ih => simpa [Finset.sum_insert ha] using rep_add (hF a) ih
  exact key Finset.univ

theorem zero_mem_B (h : OpHyp Z B op) (i : ι) (x) (hx : x ∈ Z i) : op 0 i *ᵥ x ∈ B i := by
  have := h.hadd 0 0 i x hx
  rw [add_zero] at this
  have e2 : op 0 i *ᵥ x - (op 0 i *ᵥ x + op 0 i *ᵥ x) = -(op 0 i *ᵥ x) := by abel
  rw [e2] at this; simpa using (B i).neg_mem this

def TotalCohomologyActionHom (h : OpHyp Z B op) : T →+* Module.End K (TotalCohomologyQuotient Z B) where
  toFun s := opQ h s
  map_one' := rep_ext (rep_op h 1) (rep_congr rep_one
    (fun w i => by simpa [neg_sub] using (B i).neg_mem (h.hone i _ (mem_totalCycles_iff.1 w.2 i))) (fun w => (rep_op h 1 w).1))
  map_mul' s t := rep_ext (rep_op h (s * t)) (rep_congr (rep_mul (rep_op h s) (rep_op h t))
    (fun w i => by simpa [neg_sub, mulVec_mulVec] using (B i).neg_mem (h.hmul s t i _ (mem_totalCycles_iff.1 w.2 i)))
    (fun w => (rep_op h (s * t) w).1))
  map_zero' := rep_ext (rep_op h 0) (rep_congr rep_zero (fun w i => by simpa using (B i).neg_mem (zero_mem_B h i _ (mem_totalCycles_iff.1 w.2 i)))
    (fun w => (rep_op h 0 w).1))
  map_add' s t := rep_ext (rep_op h (s + t)) (rep_congr (rep_add (rep_op h s) (rep_op h t))
    (fun w i => by simpa [neg_sub, add_mulVec] using (B i).neg_mem (h.hadd s t i _ (mem_totalCycles_iff.1 w.2 i)))
    (fun w => (rep_op h (s + t) w).1))

def OneSubEigenDifferenceMatrix (op : T → ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (y : T →+* K) {m : ℕ} (k : Fin m → K) (s : Fin m → T) (i : ι) :
    Matrix (Fin (n i)) (Fin (n i)) K := 1 - ∑ j, k j • (op (s j) i - y (s j) • 1)

theorem idem_cohom (h : OpHyp Z B op) (y : T →+* K) :
    ∃ (m : ℕ) (k : Fin m → K) (s : Fin m → T), ∀ i, ∀ x ∈ Z i,
      OneSubEigenDifferenceMatrix op y k s i *ᵥ x ∈ Z i ∧ OneSubEigenDifferenceMatrix op y k s i *ᵥ (OneSubEigenDifferenceMatrix op y k s i *ᵥ x) - OneSubEigenDifferenceMatrix op y k s i *ᵥ x ∈ B i ∧
      ∀ u, ∃ p : ℕ, (op u i - y u • 1) ^ p *ᵥ (OneSubEigenDifferenceMatrix op y k s i *ᵥ x) ∈ B i := by
  obtain ⟨m, k, s, hid, hnil⟩ := idem_core (TotalCohomologyActionHom h) y
  have hsc : ∀ c : K, Rep (Z := Z) (B := B) (c • 1) (fun i => c • 1) := fun c => rep_smul c rep_one
  have hE : Rep (1 - ∑ j, k j • (TotalCohomologyActionHom h (s j) - y (s j) • 1)) (OneSubEigenDifferenceMatrix op y k s) :=
    rep_sub rep_one (rep_sum fun j => rep_smul _ (rep_sub (rep_op h (s j)) (hsc _)))
  refine ⟨m, k, s, fun i x hx => ?_⟩
  have hw : (Pi.single i x : ∀ i, Fin (n i) → K) ∈ TotalCycles Z := mem_totalCycles_iff.2 fun j => by
    by_cases e : j = i
    · subst e; simpa using hx
    · simp [Pi.single_apply, e, (Z j).zero_mem]
  have hsi : ∀ (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K), mv M (Pi.single i x) i = M i *ᵥ x := fun M => by
    simp [mv]
  obtain ⟨h1, e1⟩ := hE ⟨_, hw⟩
  obtain ⟨h2, e2⟩ := hE ⟨_, h1⟩
  refine ⟨by simpa [hsi] using mem_totalCycles_iff.1 h1 i, ?_, fun u => ?_⟩
  · have := congrArg (fun F => F (Submodule.Quotient.mk (⟨_, hw⟩ : TotalCycles Z))) hid
    simp only [Module.End.mul_apply] at this
    rw [e1, e2] at this
    simpa [mv] using of_mk_eq this i
  · obtain ⟨p, hp⟩ := hnil u
    have hr : Rep ((TotalCohomologyActionHom h u - y u • 1) ^ p) (fun i => (op u i - y u • 1) ^ p) :=
      rep_pow (rep_sub (rep_op h u) (hsc (y u))) p
    obtain ⟨h3, e3⟩ := hr ⟨_, h1⟩
    refine ⟨p, ?_⟩
    have := congrArg (fun F => F (Submodule.Quotient.mk (⟨_, hw⟩ : TotalCycles Z))) hp
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at this
    rw [e1, e3] at this
    have h0 := (Submodule.Quotient.mk_eq_zero _).1 this
    simp only [TotalBoundaries, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.coe_subtype] at h0
    simpa [mv] using h0 i

end cohom
end ArtinGaloisProofs.IdempotentChainMapExistence
