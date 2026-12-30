import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.NilpotentBases
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.LocallyTrivialClasses
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
open ArtinSoluble ArtinSoluble.CA Function Gal RankInduction₂ IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {J Λ R ι : Type} [Fintype J] {n : ℕ} [CommRing Λ] [IsCNL Λ] [CommRing R] [Algebra Λ R] [Fintype ι] [DecidableEq ι]
  {d : Exp J n} {H : Subgroup (𝔾 p)} {S : D.K.Lev} {P : Pl D J n R}

variable (d H Λ S P) in
structure IsPlainRepresentation : Prop where
  ok : d.Ok
  pm : (p : Λ) ∈ maximalIdeal Λ
  one : P.r 1 = 1
  mul : ∀ g h : ↥(H ⊓ D.E.E), P.r (g * h) = P.mul d (P.r g) (P.r h)
  cont : ∀ i k, IsCont Λ fun g : ↥(H ⊓ D.E.E) => P.r g i k
  unr : ∀ g ∈ inertiaOff (H ⊓ D.E.E) S.set, P.r g = 1

namespace IsPlainRepresentation
variable (h : IsPlainRepresentation Λ d H S P) {F : Frame (Fin (n + 1)) ι} {𝔫 : Submodule R (ScaledMatrixAlgebra h.ok P.t P.l)}
abbrev T := tw h.ok P.t P.l
def r : ↥(H ⊓ D.E.E) →* ScaledMatrixAlgebra h.ok P.t P.l := ⟨⟨fun g => ScaledMatrixAlgebra.of _ _ _ (P.r g), h.one⟩, h.mul⟩

theorem cont_ad (m i k) : IsCont Λ fun g => h.T.co (h.r g⁻¹ * (m * h.r g)) i k := by
  simp only [h.T.mul]
  exact .sum _ fun a _ => .mul (.mul (.const _) ((h.cont i a).comp continuous_inv)) (.sum _ fun b _ => .mul (.const _) (h.cont b k))

theorem split {I} (s : P.Splits d I) : h.T.Split I := fun i m k a b => (h.T.c_eq ..).trans (congrFun₂ (s i m k a b) i k)
theorem across_eq (I) : across I = {m | h.T.co.symm m ∈ h.T.idempotentOffBlockSubmodule I} := Set.ext fun m => by
  refine Iff.trans (exists_congr fun a => forall₃_congr fun i k _ => ?_) (TwistedMatrixAlgebra.mem_idempotentOffBlockSubmodule (T := h.T) (m := h.T.co.symm m)).symm
  by_cases e : i ∈ I <;> simp [TwistedMatrixAlgebra.e, TwistedMatrixAlgebra.dg, Matrix.diagonal_apply, sub_eq_zero, e]

variable (f : F.Fit h.T 𝔫)
def rep : MatRep ↥(H ⊓ D.E.E) ι R := (f.exists_rep h.r (epsChar _ Λ R)).choose
theorem rep_apply (g i j) : h.rep f g i j = epsChar _ Λ R g * F.co h.T j (h.r g⁻¹ * (F.el h.T i * h.r g)) := (f.exists_rep h.r _).choose_spec.1 g i j
theorem model : TwistedMatrixFreeness.Model h.r (epsChar _ Λ R) 𝔫 (h.rep f).lin (F.ev h.T) := (f.exists_rep h.r _).choose_spec.2

theorem isRep : (h.rep f).IsRep Λ S.set := by
  refine ⟨h.pm, fun i j => ?_, fun g i => Matrix.ext_iff_mulVec.2 fun x => (h.model f).ext fun m o => ((h.model f).act g x m o).trans ?_⟩
  · simp only [rep_apply]; exact (isCont_epsChar h.pm).mul (h.cont_ad _ _ _)
  have e : h.r g = 1 := h.unr g i
  obtain ⟨w, n, i⟩ := i
  rw [epsChar_eq_one (Place.eps_eq_one_of_mem_I (fun m => n (S.isLevel.2 m)) i), e, show h.r g⁻¹ = 1 by simpa [e] using can₁ h.r g]; simp

theorem free_iff : P.Free d H Λ S {m | h.T.co.symm m ∈ 𝔫} ↔ Det Λ (h.rep f) S.set (S.set \ pPlaces p) := by
  have M := h.model f
  generalize h.rep f = ρ at M
  let E (x) (z : Mat n R →ₗ[R] R) := ∀ m, h.T.co.symm m ∈ 𝔫 → F.ev h.T x (h.T.co.symm m) = z m
  have vec (z) : ∃ x, E x z := (M.onto (z ∘ₗ h.T.co.toLinearMap)).imp fun _ e _ => e _
  have fn (x) : ∃ z, E x z := ⟨F.ev h.T x ∘ₗ h.T.co.symm.toLinearMap, fun _ _ => rfl⟩
  have ext {x y} : x = y ↔ ∀ m, h.T.co.symm m ∈ 𝔫 → F.ev h.T x (h.T.co.symm m) = F.ev h.T y (h.T.co.symm m) :=
    ⟨fun e _ _ => e ▸ rfl, fun e => M.ext fun m => e (h.T.co m)⟩
  have act {x z} (e : E x z) (g) {m} (o : h.T.co.symm m ∈ 𝔫) : F.ev h.T (ρ.lin g x) (h.T.co.symm m) = P.coadjointTateDual d H Λ g z m :=
    (M.act g x _ o).trans (congrArg (_ * ·) (e (P.mul d (P.r g.1⁻¹) (P.mul d m (P.r g))) (M.stable g _ o)))
  refine Relator.BiTotal.rel_forall (R := fun (y : ↥(H ⊓ D.E.E) → Mat n R →ₗ[R] R) (c : ↥(H ⊓ D.E.E) → ι → R) => ∀ g, E (c g) (y g))
    ⟨fun y => Classical.axiomOfChoice fun g => vec (y g), fun c => Classical.axiomOfChoice fun g => fn (c g)⟩ fun y c e => ?_
  have cob (Q : ↥(H ⊓ D.E.E) → Prop) : (∃ z : Mat n R →ₗ[R] R, ∀ m, h.T.co.symm m ∈ 𝔫 → ∀ g, Q g → y g m = P.coadjointTateDual d H Λ g z m - z m) ↔
      ∃ x, ∀ g, Q g → c g = ρ.lin g x - x := by
    refine Relator.BiTotal.rel_exists (R := fun z x => E x z) ⟨vec, fn⟩ fun z x a => ?_
    refine forall₂_comm.trans (forall₂_congr fun g _ => .trans (forall₂_congr fun m o => ?_) ext.symm)
    rw [map_sub, LinearMap.sub_apply, act a g o, a m o, e g m o]
  refine imp_congr ⟨fun a => ⟨fun g k => ext.2 fun m o => ?_, .pi fun j => ?_, fun g i => ext.2 fun m o => ?_⟩, fun a m o => ⟨?_, fun g k => ?_, fun g i => ?_⟩⟩
    (imp_congr (forall_congr' fun w => (forall₂_congr fun _ _ => cob _).trans and_imp.symm) (by simpa [eq_comm (a := c _)] using cob fun _ => True))
  · rw [map_add, LinearMap.add_apply, act (e k) g o, e _ m o, e _ m o, (a m o).2.1]
  · exact (a _ (f.mem j)).1.congr fun g => (e g _ (f.mem j)).symm.trans (F.eval_basisElement _ _ j)
  · rw [e g m o, (a m o).2.2 g i, map_zero]; rfl
  · exact (a.cont.map (((F.ev h.T).flip (h.T.co.symm m)).restrictScalars Λ)).congr fun g => e g m o
  · rw [← e _ m o, a.mul, map_add, LinearMap.add_apply, act (e k) g o, e g m o]
  · rw [← e g m o, a.unr g i, map_zero]; rfl
end IsPlainRepresentation

variable (d H S) in
structure Fam (P : Pl D J n Λ) : Prop where
  ok : d.Ok
  grp : H = D.K.G ∨ H = D.F
  pm : (p : Λ) ∈ maximalIdeal Λ
  sol : IsPlainSolution d H Λ S P
  res : ∀ g i k, (P.r g - 1) i k ∈ maximalIdeal Λ

theorem pow_mem_L₀ {g} (m : g ∈ D.F) : g ^ D.L₀.toSubgroup.relIndex D.F ∈ D.L₀ :=
  have : (D.L₀.toSubgroup.subgroupOf D.F).Normal := ⟨fun x h g => D.galois.conj_mem g g.2 x h⟩
  (D.L₀.toSubgroup.subgroupOf D.F).pow_index_mem ⟨g, m⟩

namespace Fam
variable {P : Pl D J n Λ} (h : Fam d H S P)
include h
theorem K_le : D.K.G ≤ H ⊓ D.E.E := le_inf (by rcases h.grp with rfl | rfl; exacts [le_rfl, D.K_le_F]) D.K.le
theorem le_F : H ⊓ D.E.E ≤ D.F.toSubgroup := inf_le_left.trans (by rcases h.grp with rfl | rfl; exacts [D.K_le_F, le_rfl])
abbrev fld : LimitField p := ⟨H ⊓ D.E.E, Subgroup.isOpen_mono h.K_le D.K.K.isOpen⟩
theorem complex : TotallyComplex h.fld.toSubgroup := D.complex_k.mono (le_inf h.le_F inf_le_right)
theorem isLevel {A : D.Cls} (l : D.IsLevel A.set S) : IsLevel h.fld S.set := (Setting.Cls.Level.isLevel ⟨S, l⟩).mono h.le_F
theorem isUnit {N : ℕ} (n : ¬ p ∣ N) : IsUnit (N : Λ) := by
  have := (CharP.charP_iff_prime_eq_zero (R := ResidueField Λ) (Fact.out : p.Prime)).2 ((residue_eq_zero_iff _).2 h.pm)
  rwa [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]

def r : ↥(H ⊓ D.E.E) →* ScaledMatrixAlgebra h.ok P.t P.l :=
  ⟨⟨fun g => ScaledMatrixAlgebra.of _ _ _ (P.r g), h.sol.junk 1 (by simp)⟩, fun g k => (h.sol.mul g g.2.1 k k.2.1).trans (congrArg _ (star_of_mem g.2.2))⟩

theorem geom (g : ↥(H ⊓ D.E.E)) (N : ℕ) : ∃ s : Mat n Λ, P.r (g ^ N) - 1 = P.mul d (P.r g - 1) s ∧ s.map (residue Λ) = (N : ResidueField Λ) • 1 := by
  have e : (residue Λ).mapMatrix (P.r g - 1) = 0 := Matrix.ext fun i k => (residue_eq_zero_iff _).2 (h.res g i k)
  rw [map_sub, map_one, sub_eq_zero] at e
  have e : omap _ _ _ (residue Λ) (h.r g) = 1 := e
  exact (⟨∑ i ∈ .range N, h.r g ^ i, by rw [mul_geom_sum, map_pow], by simp [e, Nat.cast_smul_eq_nsmul]⟩ :
    ∃ s, h.r (g ^ N) - 1 = (h.r g - 1) * s ∧ omap _ _ _ (residue Λ) s = (N : ResidueField Λ) • 1)

theorem unr (g) : g ∈ inertiaOff (H ⊓ D.E.E) S.set → P.r g = 1 := fun ⟨w, n, i⟩ => by
  obtain ⟨s, e, r⟩ := h.geom g (D.L₀.toSubgroup.relIndex D.F)
  rw [h.sol.unr ⟨_, D.mem_K _ (pow_mem_L₀ (h.le_F g.2)) (by simp [Place.eps_eq_one_of_mem_I (fun m => n (S.isLevel.2 m)) i])⟩ ⟨w, n, pow_mem i _⟩, sub_self] at e
  have : IsScaledMulUnit d P.t P.l s := h.ok.unit_of_map (residue Λ) ⟨(D.L₀.toSubgroup.relIndex D.F : ResidueField Λ)⁻¹ • 1, by
    rw [r, dmul_smul_left, h.ok.one_mul, smul_inv_smul₀ (by simpa only [map_natCast] using ((h.isUnit D.coprime).map (residue Λ)).ne_zero)]⟩
  exact sub_eq_zero.1 ((((isScaledMulUnit_iff h.ok).1 this).mul_left_eq_zero (a := ScaledMatrixAlgebra.of _ _ _ (P.r g - 1))).1 e.symm)

variable (R) in
theorem rp : IsPlainRepresentation Λ d H S (P.map (algebraMap Λ R)) where
  ok := h.ok
  pm := h.pm
  one := by simp [h.sol.junk 1]
  mul := ((omap _ _ _ (algebraMap Λ R)).toMonoidHom.comp h.r).map_mul
  cont i k := ((h.sol.cont i k).comp (f := fun g : ↥(H ⊓ D.E.E) => ⟨g, g.2.1⟩) (by fun_prop)).algebraMap R
  unr g i := by simp [h.unr g i]

variable (R) in
def φ : ScaledMatrixAlgebra h.ok (P.map (algebraMap Λ Λ)).t (P.map (algebraMap Λ Λ)).l →+* ScaledMatrixAlgebra h.ok (P.map (algebraMap Λ R)).t (P.map (algebraMap Λ R)).l :=
  omap h.ok P.t P.l (algebraMap Λ R)
variable {F : Frame (Fin (n + 1)) ι}
theorem φ_r (g) : h.φ R ((h.rp Λ).r g) = (h.rp R).r g := rfl
omit [Fintype ι] in
theorem map_basisElement (j) : h.φ R (F.el (h.rp Λ).T j) = F.el (h.rp R).T j := (h.rp R).T.ext fun i k => map_intCast (algebraMap Λ R) (F.b j i k)
omit [Fintype ι] in
theorem φ_co (j m) : algebraMap Λ R (F.co (h.rp Λ).T j m) = F.co (h.rp R).T j (h.φ R m) := rfl

theorem base_rep {𝔫 𝔫'} (f : F.Fit (h.rp Λ).T 𝔫) (f' : F.Fit (h.rp R).T 𝔫') : ((h.rp Λ).rep f).base R = (h.rp R).rep f' := by
  ext g i j
  change algebraMap Λ R ((h.rp Λ).rep f g i j) = _
  rw [IsPlainRepresentation.rep_apply, IsPlainRepresentation.rep_apply, map_mul, h.φ_co, (h.φ R).map_mul, (h.φ R).map_mul, φ_r, φ_r, map_basisElement, ← map_epsChar (Algebra.ofId Λ R)]; rfl

theorem exists_neg (e : H = D.F) : ∃ z : ↥(H ⊓ D.E.E), z.1 ∈ D.L₀ ∧ eps p z = -1 ∧ P.r z = 1 := by
  have : CompactSpace ↥(H ⊓ D.E.E) := isCompact_iff_compactSpace.1 h.fld.isClosed.isCompact
  let C (j : ℕ) := {z : ↥(H ⊓ D.E.E) | z.1 ∈ D.L₀ ∧ eps p z = -1 ∧ ∀ i k, (P.r z - 1) i k ∈ maximalIdeal Λ ^ j}
  have cl (j) : IsClosed (C j) := by
    simp only [C, Set.setOf_and, Set.setOf_forall]
    exact (D.L₀.isClosed.preimage continuous_subtype_val).inter ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun k => (((h.rp Λ).cont i k).sub (.const ((1 : Mat n Λ) i k))).isClosed_mem _))
  have ne (j) : (C j).Nonempty := by
    induction j with
    | zero => obtain ⟨z, a, b⟩ := D.eps_onto (-1); exact ⟨⟨z, e ▸ D.L₀_le_k a⟩, a, b, by simp⟩
    | succ j ih =>
      obtain ⟨z, a, b, c⟩ := ih
      obtain ⟨s, e, r⟩ := h.geom z p
      rw [show (p : ResidueField Λ) = 0 from (residue_eq_zero_iff _).2 h.pm, zero_smul] at r
      refine ⟨z ^ p, pow_mem a p, by simp [b, ((Fact.out : p.Prime).odd_of_ne_two D.K.odd).neg_one_pow], fun i k => ?_⟩
      rw [Subgroup.coe_pow, e, Pl.mul, dmul_apply_eq_sum, pow_succ]
      exact sum_mem fun m _ => Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (c i m)) ((residue_eq_zero_iff _).1 (congrFun₂ r m k))
  obtain ⟨z, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun j z m => ⟨m.1, m.2.1, fun i k => Ideal.pow_le_pow_right j.le_succ (m.2.2 i k)⟩) ne (cl 0).isCompact cl
  rw [Set.mem_iInter] at m
  exact ⟨z, (m 0).1, (m 0).2.1, sub_eq_zero.1 (Matrix.ext fun i k =>
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Λ).ne_top).le (Ideal.mem_iInf.2 fun j => (m j).2.2 i k))⟩
end Fam

end ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
