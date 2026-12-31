import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.FrameChanges
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GaloisDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O B R : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing R]
  {S : F.Lev} {j : Fin n} {a b : Fin (n + 1)}

def ee (i k : Fin (n + 1)) : Mat n B := .single i k 1
theorem matrixUnit_apply (i k l m) : (ee i k : Mat n B) l m = if i = l ∧ k = m then 1 else 0 := rfl
theorem orderMul_matrixUnit (t : Fin n → B) (i k l m) : triangularAlgebraMul t (ee i k) (ee l m) = (if k = l then cst t i k m else 0) • ee i m := by
  ext x y
  rw [orderMul_apply, Fintype.sum_eq_single k fun z ne => by simp [matrixUnit_apply, ne.symm]]
  by_cases i = x <;> by_cases m = y <;> simp [matrixUnit_apply, @eq_comm _ l, *]
theorem diag_mul (t : Fin n → B) (d y) : triangularAlgebraMul t (.diagonal d) y = .diagonal d * y := by ext; rw [Matrix.diagonal_mul]; simp [orderMul_apply, Matrix.diagonal_apply]
theorem orderMul_diagonal_matrixUnit (t : Fin n → B) (d i k) : triangularAlgebraMul t (.diagonal d) (ee i k) = d i • ee i k := by
  ext x y; by_cases i = x <;> simp [diag_mul, matrixUnit_apply, *]
theorem omul_ee_diagonal (t : Fin n → B) (d i k) : triangularAlgebraMul t (ee i k) (.diagonal d) = d k • ee i k := by
  ext x y; by_cases k = y <;> simp [orderMul_apply, Matrix.diagonal_apply, matrixUnit_apply, *]

def Adj (j : Fin n) (a b : Fin (n + 1)) : Prop := a.1 = j ∧ b.1 = j + 1 ∨ a.1 = j + 1 ∧ b.1 = j
theorem Adj.ne (h : Adj j a b) : a ≠ b := by unfold Adj at h; omega
theorem Adj.symm (h : Adj j a b) : Adj j b a := by unfold Adj at *; omega
theorem Adj.cst_eq (h : Adj j a b) (t : Fin n → B) : cst t a b a = t j := by
  unfold Adj at h
  exact (Fintype.prod_eq_single j fun k ne => if_neg (by omega)).trans (if_pos (by omega))

def FrameChangeMatrix (a b : Fin (n + 1)) (ϖ w y : B) : Mat n B := (ϖ * y ^ 2) • ee a a + y • ee a b + y ^ 4 • ee b a + (w * y ^ 3) • ee b b
def mat (a b : Fin (n + 1)) (ϖ w y : B) (d : Fin (n + 1) → B) (s : B) : Mat n B := .diagonal d + s • FrameChangeMatrix a b ϖ w y
def mat' (a b : Fin (n + 1)) (ϖ w y : B) (d : Fin (n + 1) → B) (s : B) : Mat n B := .diagonal d + (y ^ 2 * (ϖ + w * y) * s) • ee b b + (y * s) • ee a b

theorem map_matrixUnit (f : B →+* R) (i k l m) : f ((ee i k : Mat n B) l m) = ee i k l m := by simp [matrixUnit_apply]
theorem map_mat (f : B →+* R) (ϖ w y d s) : (mat a b ϖ w y d s).map f = mat a b (f ϖ) (f w) (f y) (fun i => f (d i)) (f s) := by
  ext; simp [mat, FrameChangeMatrix, map_matrixUnit, Matrix.diagonal_apply, apply_ite f]
theorem map_mat' (f : B →+* R) (ϖ w y d s) : (mat' a b ϖ w y d s).map f = mat' a b (f ϖ) (f w) (f y) (fun i => f (d i)) (f s) := by
  ext; simp [mat', map_matrixUnit, Matrix.diagonal_apply, apply_ite f]
theorem mat_zero (ϖ w : B) (d s) : mat a b ϖ w 0 d s = .diagonal d := by simp [mat, FrameChangeMatrix]

theorem Adj.mat_mul (h : Adj j a b) (ϖ w y : B) {d d' : Fin (n + 1) → B} {s s' : B} (e : s = 0 ∧ s' = 0 ∨ d a = d b ∧ d' a = d' b) :
    triangularAlgebraMul (fun _ => ϖ * w) (mat a b ϖ w y d s) (mat a b ϖ w y d' s') = mat a b ϖ w y (fun i => d i * d' i) (d b * s' + s * d' b + y ^ 2 * (ϖ + w * y) * s * s') := by
  rcases e with ⟨rfl, rfl⟩ | ⟨e, e'⟩
  · simp [mat, diag_mul]
  simp only [mat, FrameChangeMatrix, orderMul_add, add_orderMul, smul_orderMul, orderMul_smul, orderMul_matrixUnit, orderMul_diagonal_matrixUnit, omul_ee_diagonal, h.ne, h.ne.symm, h.cst_eq, h.symm.cst_eq, cst_left, cst_right,
    if_true, if_false, e, e']
  rw [diag_mul, Matrix.diagonal_mul_diagonal]
  module

theorem Adj.uni (h : Adj j a b) (z : B) : IsUni (decide (b < a)) (1 + z • ee b a : Mat n B) := by
  have := h.ne
  refine ⟨fun i k o => ?_, fun i => ?_⟩
  · have : i ≠ k ∧ ¬ (b = i ∧ a = k) := by simp only [Out, decide_eq_true_eq] at o; split_ifs at o <;> omega
    simp [matrixUnit_apply, this]
  · simp [matrixUnit_apply, show ¬ (b = i ∧ a = i) by omega]

theorem Adj.mat_conj (h : Adj j a b) {ϖ w y z s : B} {d : Fin (n + 1) → B} (e : s = 0 ∧ z = 0 ∨ d a = d b ∧ y = -(w * z)) {c : El n B} (hc : c.y = mat a b ϖ w y d s) :
    (unipotentConj (fun _ => ϖ * w) (1 + z • ee b a) c).y = mat' a b ϖ w y d s := by
  suffices k : triangularAlgebraMul (fun _ => ϖ * w) (mat a b ϖ w y d s) (1 + z • ee b a) = triangularAlgebraMul (fun _ => ϖ * w) (1 + z • ee b a) (mat' a b ϖ w y d s) by
    have i := congrArg El.y ((h.uni z).uinv fun _ => ϖ * w).2.1
    simp only [unipotentConj, groupMul_y_eq_algebraMul, El.one_y] at i ⊢
    rw [hc, orderMul_assoc, k, ← orderMul_assoc, i, one_orderMul]
  rcases e with ⟨rfl, rfl⟩ | ⟨e, rfl⟩
  · simp [mat, mat']
  simp only [mat, mat', FrameChangeMatrix, orderMul_add, add_orderMul, smul_orderMul, orderMul_smul, orderMul_matrixUnit, orderMul_diagonal_matrixUnit, omul_ee_diagonal, h.ne, h.ne.symm, h.cst_eq, h.symm.cst_eq, cst_left, cst_right,
    if_true, if_false, e, one_orderMul, orderMul_one]
  module

theorem exists_near [Algebra O B] [IsCNL B] [Nontrivial R] (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f] {Q : Sol F n B} (h : IsSol S Q) (κ : B →+* R)
    (e : Q.map κ = ((uS O F n).map f).map κ) : ∃ ρ : 𝒰 O F n →ₐ[O] B, sols O n S ≤ RingHom.ker ρ ∧ (uS O F n).map ρ = Q ∧ ∀ r, κ (f r) = κ (ρ r) := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have near (a) : f (Ser.X O a) - Q.co a ∈ RingHom.ker κ := by
    simpa only [RankInduction₂.Rep.sol_co_map, uS, RankInduction₂.Rep.sol_co_of, RingHom.sub_mem_ker_iff] using congrArg (·.co a) e.symm
  have mem (a) : Q.co a ∈ maximalIdeal B :=
    (Submodule.sub_mem_iff_right _ ((Ser.isLocalHom_iff f).1 ‹_› a)).1 (le_maximalIdeal (RingHom.ker_ne_top κ) (near a))
  have X (a) : Q.hom O (Ser.X O a) = Q.co a := Ser.ev_X mem a
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [X]; exact mem a
  exact ⟨Q.hom O, by rwa [sols_le_ker, Sol.map_hom mem], Sol.map_hom mem,
    fun r => (RingHom.sub_mem_ker_iff κ).1 (Ser.sub_mem _ _ (fun a => by rw [X]; exact near a) r)⟩

def reframe (P : Sol F n B) (k : WildPrime F → Mat n B) : Sol F n B := { P with c := fun u g => unipotentConj P.t (k u) (P.c u g), j := fun u => groupLaw₂ P.t (P.j u) ⟨k u, 0⟩ }

theorem map_reframe (P : Sol F n B) (k) (f : B →+* R) : (reframe P k).map f = reframe (P.map f) fun u => (k u).map f :=
  Sol.ext rfl rfl rfl (funext₂ fun _ _ => map_uconj _ f _ _) rfl rfl
    (funext fun _ => (map_groupMul _ f _ _).trans (congrArg _ (El.ext rfl (funext fun _ => f.map_zero))))
theorem reframe_one (P : Sol F n B) : reframe P (fun _ => 1) = P := Sol.ext rfl rfl rfl (funext₂ fun _ _ => one_unipotentConj _ _) rfl rfl (funext fun _ => groupMul_one _ _)

theorem sol_reframe [IsLocalRing B] {P : Sol F n B} (h : IsSol S P) {k : WildPrime F → Mat n B} {s} (hk : ∀ u, IsUni s (k u)) : IsSol S (reframe P k) := by
  have i (u) := ((hk u).uinv P.t).2
  refine ⟨⟨h.chr, fun u => ?_, fun u g t => ⟨?_, ?_⟩⟩, h.rep, h.unr, h.chart, h.η_zero, fun u g => ?_⟩ <;> simp only [reframe]
  · simpa only [unipotentConj, groupMul_assoc] using LociLemmas.hom_conj (h.comp u) (i u).2 (i u).1
  · simpa [unipotentConj, toMat_orderMul, (h.tors u g t).1] using congrArg (fun x => (toMat P.t x.y).det) (i u).1
  · rw [(hk u).a_unipotentConj]; exact (h.tors u g t).2
  · simp only [unipotentConj, ← groupMul_assoc, h.frame]
    rw [groupMul_assoc _ _ ⟨k u, 0⟩, (i u).2, groupMul_one]

variable (θ : 𝒰 O F n →+* R) (l : sols O n S ≤ RingHom.ker θ)
include l
theorem exists_factor : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : 𝒰 O F n →ₐ[O] B) (κ : B →+* R),
    IsLocalHom f ∧ sols O n S ≤ RingHom.ker f ∧ θ = κ.comp f.toRingHom :=
  have c : IsCNL (𝒰 O F n ⧸ sols O n S) := inferInstance
  have := c.isLocalRing.toNontrivial
  ⟨_, _, _, c, Ideal.Quotient.mkₐ O _, Ideal.Quotient.lift _ θ l, FlaggedLoci.local_mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem.2, rfl⟩

theorem exists_forget (w : ¬ IsUnit (θ (uS O F n).w)) : ∃ π : 𝒰 O F n →+* R, sols O n S ≤ RingHom.ker π ∧ (uS O F n).map π = { (uS O F n).map θ with w := 0 } ∧
    (∀ o, π (algebraMap O _ o) = θ (algebraMap O _ o)) ∧ ∀ I : Ideal R, θ (uS O F n).w ∈ I → I.comap π = I.comap θ := by
  obtain ⟨B, _, _, _, f, κ, _, k, rfl⟩ := exists_factor θ l
  have : Nontrivial (R ⧸ Ideal.span {κ (f (uS O F n).w)}) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top w)
  have h := (sols_le_ker f).1 k
  obtain ⟨ρ, a, b, c⟩ := exists_near f (S := S) (Q := { (uS O F n).map f with w := 0 }) ⟨⟨h.chr, h.comp, h.tors⟩, h.rep, h.unr, h.chart, h.η_zero, h.frame⟩
    ((Ideal.Quotient.mk (.span {κ (f (uS O F n).w)})).comp κ) (Sol.ext (by simp) rfl rfl rfl rfl rfl rfl)
  refine ⟨κ.comp ρ.toRingHom, fun r m => (congrArg κ (a m)).trans κ.map_zero, (congrArg (·.map κ) b).trans (by apply Sol.ext; exacts [κ.map_zero, rfl, rfl, rfl, rfl, rfl, rfl]),
    by simp, fun I m => Ideal.ext fun r => ?_⟩
  simpa using I.sub_mem_iff_left (x := κ (f r)) ((Ideal.span_singleton_le_iff_mem _).2 m (Ideal.Quotient.eq.1 (c r)))

theorem exists_reframe [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (h : Adj j a b) {ζ} (hζ : ζ ∈ maximalIdeal R) (m : WildPrime F → ℕ) :
    ∃ π : 𝒰 O F n →+* R, sols O n S ≤ RingHom.ker π ∧ (uS O F n).map π = reframe ((uS O F n).map θ) (fun u => 1 + (m u * ζ) • ee b a) ∧
      (∀ r, π (data O F n r) = θ (data O F n r)) ∧ (∀ r, π (toRep O F n r) = θ (toRep O F n r)) ∧ ∀ r, residue R (θ r) = residue R (π r) := by
  obtain ⟨B, _, _, _, f, κ, _, k, rfl, z, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : 𝒰 O F n →ₐ[O] B) (κ : B →+* R),
      IsLocalHom f ∧ sols O n S ≤ RingHom.ker f ∧ θ = κ.comp f.toRingHom ∧ ∃ z, κ z = ζ := by
    obtain ⟨B, _, _, _, f, κ, loc, k, rfl⟩ := exists_factor θ l
    obtain ⟨ev, c, x⟩ := Smo.ev κ _ (fun _ : Fin 1 => ζ) fun _ => hζ
    exact ⟨Smo.PS 1 B, _, inferInstance, Smo.isCNL_ps₂, ⟨MvPowerSeries.C.comp f.toRingHom, by simp [MvPowerSeries.algebraMap_apply]⟩, ev,
      ⟨fun r u => loc.1 r (u.map MvPowerSeries.constantCoeff)⟩, fun r m => (congrArg MvPowerSeries.C (k m)).trans (map_zero _), RingHom.ext fun r => (c _).symm, _, x 0⟩
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have mp {R : Type} [CommRing R] (κ : B →+* R) (z : B) : (1 + z • ee b a : Mat n B).map κ = 1 + κ z • ee b a := by ext; simp [map_matrixUnit, Matrix.one_apply]
  obtain ⟨ρ, s, e, c⟩ := exists_near f (sol_reframe ((sols_le_ker f).1 k) fun u => h.uni (m u * z)) ((residue R).comp κ) (by
    simp only [map_reframe, mp, map_mul, RingHom.comp_apply, (residue_eq_zero_iff _).2 hζ, mul_zero, zero_smul, add_zero, reframe_one])
  have ext {σ : Type} (g : Ser O σ →ₐ[O] 𝒰 O F n) (e : ∀ i, ρ (g (Ser.X O i)) = f (g (Ser.X O i))) (r) : κ (ρ (g r)) = κ (f (g r)) :=
    have := RankInduction₂.Rep.local_comp f g
    congrArg κ (AlgHom.congr_fun (Ser.hom_ext (f.comp g) (ρ.comp g) fun i => (e i).symm) r).symm
  refine ⟨κ.comp ρ.toRingHom, fun r m => (congrArg κ (s m)).trans κ.map_zero, (congrArg (·.map κ) e).trans ?_, ext _ fun i => ?_, ext _ fun i => ?_, c⟩
  · simp only [map_reframe, mp, map_mul, map_natCast]; rfl
  · have X (f : 𝒰 O F n →ₐ[O] B) : f (data O F n (Ser.X O i)) = ((uS O F n).map f).dat.co i := by
      rw [show ((uS O F n).map f).dat = _ from Sol.dat_map _ f.toRingHom, ← map_data, RankInduction₂.Rep.dat_co_map, RankInduction₂.Rep.dat_co_map, uT, RankInduction₂.Rep.dat_co_of]; rfl
    rw [X, X, e]; rfl
  · have : ((uS O F n).map ρ).co (.x i.1 i.2) = ((uS O F n).map f).co (.x i.1 i.2) := by rw [e]; rfl
    rw [toRep, Ser.ev_X fun _ => Ser.X_mem _]
    simpa only [RankInduction₂.Rep.sol_co_map, uS, RankInduction₂.Rep.sol_co_of] using this

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
