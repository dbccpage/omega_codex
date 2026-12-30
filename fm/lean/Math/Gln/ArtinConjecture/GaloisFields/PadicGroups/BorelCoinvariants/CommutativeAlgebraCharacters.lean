import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.UnipotentCoinvariantsInjective
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
variable {x : LocalCorrespondence.LF} {m n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem emb_one {f : Fin m ↪ Fin n} {g : GL (Fin m) x.K} {P : Fin n → Fin n → x.K → Prop}
    (h1 : ∀ a b, P a b ((1 : Matrix (Fin n) (Fin n) x.K) a b)) (hg : ∀ a b, P (f a) (f b) (g.val a b)) (a b : Fin n) :
    P a b ((emb f g).val a b) := by
  by_cases h : (∃ i, f i = a) ∧ ∃ j, f j = b
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := h; rw [emb_in]; exact hg i j
  · rw [emb_out f g a b h]; exact h1 a b

theorem IsIwahoriMatrix₃.embed {f : Fin m ↪ Fin n} (hf : StrictMono f) {g : GL (Fin m) x.K} (h : IsIwahoriMatrix₃ g.val) : IsIwahoriMatrix₃ (emb f g).val where
  int := emb_one (P := fun _ _ z => Valued.v z ≤ 1) (fun a b => by rw [one_apply]; split_ifs <;> simp) h.int
  low := emb_one (P := fun a b z => b < a → Valued.v z < 1) (fun a b hab => by rw [one_apply_ne hab.ne']; simp)
    fun a b hab => h.low a b (hf.lt_iff_lt.1 hab)
  diagonalUnit₆ a := emb_one (P := fun a b z => a = b → Valued.v z = 1) (fun a b hab => by rw [hab, one_apply_eq]; simp)
    (fun a b hab => by rw [f.injective hab]; exact h.diagonalUnit₆ _) a a rfl

theorem IsUpperUnitriangularMatrix₅.embed {f : Fin m ↪ Fin n} (hf : StrictMono f) {g : GL (Fin m) x.K} (h : IsUpperUnitriangularMatrix₅ g.val) : IsUpperUnitriangularMatrix₅ (emb f g).val :=
  ⟨fun a => emb_one (P := fun a b z => a = b → z = 1) (fun a b hab => by rw [hab, one_apply_eq])
    (fun a b hab => by rw [f.injective hab]; exact h.1 _) a a rfl,
   emb_one (P := fun a b z => b < a → z = 0) (fun a b hab => one_apply_ne hab.ne')
    fun a b hab => h.2 a b (hf.lt_iff_lt.1 hab)⟩

theorem IsUnipotentSmooth.embed {π : GL (Fin n) x.K →* Module.End ℂ V} (h : IsUnipotentSmooth π) {f : Fin m ↪ Fin n} (hf : StrictMono f) :
    IsUnipotentSmooth (π.comp (emb f)) := fun y => by
  obtain ⟨j, hj⟩ := h y
  refine ⟨j, fun g hg hb => hj _ (hg.embed hf) ?_⟩
  exact emb_one (P := fun a b z => a ≠ b → Valued.v z ≤ WithZero.exp (-(j : ℤ)))
    (fun a b hab => by rw [one_apply_ne hab]; simp) fun a b hab => hb a b fun e => hab (by rw [e])

def quoEnd (π : GL (Fin m) x.K →* Module.End ℂ V) (N : Submodule ℂ V) (hN : ∀ g, N ≤ N.comap (π g)) :
    GL (Fin m) x.K →* Module.End ℂ (V ⧸ N) where
  toFun g := N.mapQ N (π g) (hN g)
  map_one' := LinearMap.ext fun z => by obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z; simp
  map_mul' g h := LinearMap.ext fun z => by obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z; simp

def fs (m : ℕ) : Fin m ↪ Fin (m + 1) := Fin.succEmb m

theorem fs_mono : StrictMono (fs m) := fun _ _ h => Fin.succ_lt_succ_iff.2 h

theorem embedding_mul_firstRowUnipotent (h : GL (Fin m) x.K) (u : Fin m → x.K) :
    emb (fs m) h * rw0 u = rw0 (vecMul u (h⁻¹).val) * emb (fs m) h := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  have e00 : (emb (fs m) h).val 0 0 = 1 := by
    rw [emb_out _ _ _ _ (by simp [fs, Fin.succ_ne_zero])]; simp
  have e0s : ∀ j : Fin m, (emb (fs m) h).val 0 j.succ = 0 := fun j => by
    rw [emb_out _ _ _ _ (by simp [fs, Fin.succ_ne_zero])]; simp [(Fin.succ_ne_zero j).symm]
  have es0 : ∀ j : Fin m, (emb (fs m) h).val j.succ 0 = 0 := fun j => by
    rw [emb_out _ _ _ _ (by simp [fs, Fin.succ_ne_zero])]; simp [Fin.succ_ne_zero]
  have ess : ∀ i j : Fin m, (emb (fs m) h).val i.succ j.succ = h.val i j := fun i j => emb_in (fs m) h i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [firstRowUnipotent_zero_succ, firstRowUnipotent_succ, firstRowUnipotent_diag, e00, e0s, es0, ess, (Fin.succ_ne_zero _).symm, eq_comm]
  rename_i b
  have := congrFun (show vecMul (vecMul u (h⁻¹).val) h.val = u by
    rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]) b
  simpa [vecMul, dotProduct, Matrix.GeneralLinearGroup.coe_inv] using this.symm

theorem U_split {g : GL (Fin (m + 1)) x.K} (hg : IsUpperUnitriangularMatrix₅ g.val) :
    ∃ (u : Fin m → x.K) (g' : GL (Fin m) x.K), IsUpperUnitriangularMatrix₅ g'.val ∧ g = rw0 u * emb (fs m) g' := by
  have hi : g.val.submatrix Fin.succ Fin.succ * (g⁻¹).val.submatrix Fin.succ Fin.succ = 1 :=
    Matrix.ext fun a b => by
      have := congrFun (congrFun g.mul_inv a.succ) b.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hg.2 a.succ 0 (Fin.succ_pos _), zero_mul, zero_add] at this
      simpa [Matrix.mul_apply, one_apply] using this
  let g' : GL (Fin m) x.K := ⟨_, _, hi, mul_eq_one_comm.1 hi⟩
  have hU : IsUpperUnitriangularMatrix₅ g'.val := ⟨fun a => hg.1 _, fun a b h => hg.2 _ _ (Fin.succ_lt_succ_iff.2 h)⟩
  refine ⟨vecMul (fun j => g.val 0 j.succ) (g'⁻¹).val, g', hU, ?_⟩
  rw [← embedding_mul_firstRowUnipotent]
  refine Units.ext <| Matrix.ext fun a b => ?_
  have e00 : (emb (fs m) g').val 0 0 = 1 := by
    rw [emb_out _ _ _ _ (by simp [fs, Fin.succ_ne_zero])]; simp
  have e0s : ∀ j : Fin m, (emb (fs m) g').val 0 j.succ = 0 := fun j => by
    rw [emb_out _ _ _ _ (by simp [fs, Fin.succ_ne_zero])]; simp [(Fin.succ_ne_zero j).symm]
  have es0 : ∀ j : Fin m, (emb (fs m) g').val j.succ 0 = 0 := fun j => by
    rw [emb_out _ _ _ _ (by simp [fs, Fin.succ_ne_zero])]; simp [Fin.succ_ne_zero]
  have ess : ∀ i j : Fin m, (emb (fs m) g').val i.succ j.succ = g.val i.succ j.succ := fun i j => emb_in (fs m) g' i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [firstRowUnipotent_zero_succ, firstRowUnipotent_succ, firstRowUnipotent_diag, e00, e0s, es0, ess, hg.1, hg.2, (Fin.succ_ne_zero _).symm, Fin.succ_pos]

theorem eq_zero_of_iwahoriFixed_mem_coinvariantsKer {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : ∀ {m : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : GL (Fin m) x.K →* Module.End ℂ W}, IsUnipotentSmooth π → ∀ {y : W}, Fix π y → y ∈ cvU π → y = 0 := by
  intro m
  induction m with
  | zero =>
    intro W _ _ π _ y _ h
    refine (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_) h)
    rintro _ ⟨g, a, -, rfl⟩
    simp [Units.ext (Subsingleton.elim g.val 1) (u := g) (v := 1)]
  | succ m ih =>
    intro W _ _ π hS y hy h
    set N := Submodule.span ℂ {z | ∃ (w : Fin m → x.K) (a : W), π (rw0 w) a - a = z}
    have hN : ∀ g, N ≤ N.comap ((π.comp (emb (fs m))) g) := fun g => Submodule.span_le.2 <| by
      rintro _ ⟨w, a, rfl⟩
      refine Submodule.subset_span ⟨vecMul w (g⁻¹).val, π (emb (fs m) g) a, ?_⟩
      simp only [map_sub, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul, embedding_mul_firstRowUnipotent]
    refine row_inj hϖ hS hy ((Submodule.Quotient.mk_eq_zero N).1 (ih (π := quoEnd _ N hN) ?_ ?_ ?_))
    · intro z
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨j, hj⟩ := (hS.embed (f := fs m) fs_mono) z
      exact ⟨j, fun g hg hb => congrArg (Submodule.Quotient.mk (p := N)) (hj g hg hb)⟩
    · exact fun g hg => congrArg (Submodule.Quotient.mk (p := N)) (hy _ (hg.embed fs_mono))
    · refine (Submodule.span_le (p := Submodule.comap N.mkQ (cvU (quoEnd _ N hN)))).2 ?_ h
      rintro _ ⟨g, a, hg, rfl⟩
      obtain ⟨u, g', hg', rfl⟩ := U_split hg
      refine Submodule.subset_span ⟨g', N.mkQ a, hg', ?_⟩
      rw [map_sub, map_mul, Module.End.mul_apply]
      refine congrArg (· - N.mkQ a) ((Submodule.Quotient.eq N).2 ?_)
      rw [← neg_mem_iff, neg_sub]
      exact Submodule.subset_span ⟨u, π (emb (fs m) g') a, rfl⟩

section algebra
variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

def CharacterOccursAt (R : Subalgebra ℂ (Module.End ℂ M)) (u : M) (ψ : R →ₐ[ℂ] ℂ) : Prop := ∀ r : R, r.1 u = 0 → ψ r = 0

variable {R : Subalgebra ℂ (Module.End ℂ M)} (hc : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a)
include hc

theorem exists_characterOccursAt {u : M} (hu : u ≠ 0) : ∃ ψ, CharacterOccursAt R u ψ := by
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := fun a b => Subtype.ext (hc _ a.2 _ b.2) }
  let I : Ideal R :=
    { carrier := {r | r.1 u = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp_all
      smul_mem' := fun a b hb => by simp_all }
  have h1 : I ≠ ⊤ := fun e => hu (show (1 : R).1 u = 0 from (e ▸ Submodule.mem_top : (1 : R) ∈ I))
  obtain ⟨P, hP, hI⟩ := I.exists_le_maximal h1
  have : Field (R ⧸ P) := Ideal.Quotient.field P
  have hb : Function.Bijective (algebraMap ℂ (R ⧸ P)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨((AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ P)) hb).symm.toAlgHom).comp (Ideal.Quotient.mkₐ ℂ P), fun r hr => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.2 (hI hr)]

theorem socle {u : M} {ψ : R →ₐ[ℂ] ℂ} (h : CharacterOccursAt R u ψ) :
    ∃ b : R, b.1 u ≠ 0 ∧ ∀ a : R, a.1 (b.1 u) = ψ a • b.1 u := by
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := fun a b => Subtype.ext (hc _ a.2 _ b.2) }
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  let P : Ideal R := RingHom.ker ψ
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := R) (M := R)
    ⟨fun k => OrderDual.toDual (P ^ k), fun a b hab => OrderDual.toDual_le_toDual.2 (Ideal.pow_le_pow_right hab)⟩
  have hst : P ^ N = P • P ^ N := by
    have := hN (N + 1) N.le_succ
    rw [smul_eq_mul, ← pow_succ']; exact this
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P (P ^ N)
    (IsNoetherian.noetherian _) hst.le
  have hru : r.1 u ≠ 0 := fun e => by
    have := h r e
    have h2 : ψ (r - 1) = 0 := hr1
    rw [map_sub, this, map_one] at h2; norm_num at h2
  have hk : ∃ k, ∀ p ∈ P ^ k, (p * r).1 u = 0 := ⟨N, fun p hp => by
    rw [mul_comm, show r * p = 0 from hr p hp]; simp⟩
  have hk0 : Nat.find hk ≠ 0 := fun e => hru <| by
    have := Nat.find_spec hk 1 (by rw [e, pow_zero, Ideal.one_eq_top]; trivial)
    rwa [one_mul] at this
  obtain ⟨k, hk1⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have h' := Nat.find_min hk (show k < Nat.find hk by omega)
  push Not at h'
  obtain ⟨p, hp, hpu⟩ := h'
  refine ⟨p * r, hpu, fun a => ?_⟩
  have hq : a - algebraMap ℂ R (ψ a) ∈ P := by simp [P, RingHom.mem_ker]
  have := Nat.find_spec hk _ (by rw [hk1, pow_succ']; exact Ideal.mul_mem_mul hq hp)
  rw [mul_assoc, Subalgebra.coe_mul, Module.End.mul_apply, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
    LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
  exact this

theorem functional {u : M} {ψ : R →ₐ[ℂ] ℂ} (h : CharacterOccursAt R u ψ) :
    ∃ φ : M →ₗ[ℂ] ℂ, φ ≠ 0 ∧ ∀ (a : R) (z : M), φ (a.1 z) = ψ a * φ z := by
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := fun a b => Subtype.ext (hc _ a.2 _ b.2) }
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  let P : Ideal R := RingHom.ker ψ
  let S : ℕ → Submodule ℂ M := fun k => Submodule.span ℂ {y | ∃ p ∈ P ^ k, ∃ z, (p : R).1 z = y}
  have hne : S 1 ≠ ⊤ := fun e => by
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := R) (M := R)
      ⟨fun k => OrderDual.toDual (P ^ k), fun a b hab => OrderDual.toDual_le_toDual.2 (Ideal.pow_le_pow_right hab)⟩
    have hst : P ^ N ≤ P • P ^ N := by
      rw [smul_eq_mul, ← pow_succ']
      exact le_of_eq (OrderDual.toDual.injective (hN (N + 1) N.le_succ))
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P (P ^ N)
      (IsNoetherian.noetherian _) hst
    have all : ∀ k, S k = ⊤ := fun k => by
      induction k with
      | zero =>
        refine eq_top_iff.2 fun z _ => Submodule.subset_span ⟨1, ?_, z, by simp⟩
        rw [pow_zero, Ideal.one_eq_top]; trivial
      | succ k ih =>
        rw [eq_top_iff, ← ih]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨p, hp, z, rfl⟩
        have hz : z ∈ S 1 := e ▸ Submodule.mem_top
        refine (Submodule.span_le (p := (S (k + 1)).comap p.1)).2 ?_ hz
        rintro _ ⟨q, hq, w, rfl⟩
        rw [pow_one] at hq
        exact Submodule.subset_span ⟨p * q, by rw [pow_succ]; exact Ideal.mul_mem_mul hp hq, w, rfl⟩
    have hu : r.1 u = 0 := by
      have hz : u ∈ S N := all N ▸ Submodule.mem_top
      refine (Submodule.span_le (p := LinearMap.ker r.1)).2 ?_ hz
      rintro _ ⟨p, hp, w, rfl⟩
      have := congrArg (fun a : R => a.1 w) (hr p hp)
      simpa using this
    have h2 : ψ (r - 1) = 0 := hr1
    rw [map_sub, h r hu, map_one] at h2; norm_num at h2
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top (S 1) (lt_top_iff_ne_top.2 hne)
  refine ⟨φ, hφ, fun a z => ?_⟩
  have hq : a - algebraMap ℂ R (ψ a) ∈ P ^ 1 := by simp [P, RingHom.mem_ker]
  have := hle (Submodule.subset_span ⟨_, hq, z, rfl⟩)
  simpa [sub_eq_zero, Module.algebraMap_end_apply] using this

end algebra
end ArtinGaloisProofs.BorelFunctionalGoodOrdering
