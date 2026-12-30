import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionSelmerIdeals
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
namespace ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
open scoped Matrix SelmerMatrixPencil
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {m : ℕ}
  {Λ Λ' D : Type} [CommRing Λ] [CommRing Λ'] [CommRing D] {𝓔 : Eis Λ S.U₀} {𝓔' : Eis Λ' S'.U₀}
  {h : S.HasStep S' ψ} {Pn : Pencil 𝓔 m} {Pn' : Pencil 𝓔' m} {ret : Λ' →+* Λ}

theorem isTriple_iff {f : Λ →+* D} {γ} : Pn.IsTriple f γ ↔
    (∃ a, IsUnit (γ a)) ∧ ∃ Γ, Tri S (f.comp Pn.f) (Pn.M.map (f.comp Pn.f)) False Γ ∧ ∀ a, γ a = Γ a :=
  and_congr_right' ⟨fun ⟨b, c, s, s', e, hb, hc, he, t⟩ => ⟨_, ⟨b, c, s, s', e, hb, hc, he, fun _ => rfl, False.elim⟩, t⟩,
    fun ⟨_, ⟨b, c, s, s', e, hb, hc, he, t, _⟩, t'⟩ => ⟨b, c, s, s', e, hb, hc, he, fun a => (t' a).trans (t a)⟩⟩

theorem isRep_map {A : Type} [CommRing A] {ρ : MatRep F.G (Fin m) A} (hρ : ρ.IsRep A S.set) (z : A →+* D) :
    letI := z.toAlgebra; (ρ.map z).IsRep A S.set := letI := z.toAlgebra; hρ.base D

variable (Pn) in
theorem M₁_map [PComplete p D] (φ : Iwasawa Pn.A S.LevelClassGroup →+* D) (g) : Pn.M₁.map φ g = padicIntHom p D (F.ε g) • Pn.M.map φ g :=
  Matrix.ext fun i j => by
    rw [MatRep.map_apply, Pn.M₁_eq, Matrix.map_apply, Matrix.smul_apply, Algebra.smul_def, map_mul, map_padicIntHom₂, map_padicIntHom₂]; rfl

variable (Pn) in
theorem exists_matrices : ∃ (n : ℕ) (B B₁ : Matrix (Fin n) (Fin n) (Iwasawa Pn.A S.LevelClassGroup)), ∃ w u s u' s',
    Presents (Pn.M.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) B w ∧ ArrowsBy S Pn.M false B u s ∧ ArrowsBy S Pn.M.dual true B₁ u' s' ∧
    ∀ {D : Type} [CommRing D] (z : Iwasawa Pn.A S.LevelClassGroup →+* D), (p : D) = 0 → B₁.map z = (B.map z)ᵀ := by
  obtain ⟨n, B, w, P⟩ := Pn.exists_matrix
  obtain ⟨u, s, a⟩ := exists_arrowsBy Pn.isRep P
  obtain ⟨u', s', a'⟩ := exists_arrowsBy_dual Pn.isRep (ρ₁ := Pn.M₁) (M₁_map Pn (.id _)) (Pn.presents₁ P)
  refine ⟨n, B, _, w, u, s, u', s', P, a, a', fun {D} _ z p0 => Matrix.ext fun i j => show z (B j i + F.q • _) = z (B j i) from ?_⟩
  rw [map_add, map_nsmul, nsmul_eq_mul, show (F.q : D) = 0 from zero_dvd_iff.1 (p0 ▸ Nat.cast_dvd_cast SelmerMatrixPencil.p_dvd_q), zero_mul, add_zero]

variable (h Pn Pn' ret) in
structure IsUnder (φ : Iwasawa Pn'.A S'.LevelClassGroup →+* Iwasawa Pn.A S.LevelClassGroup) : Prop where
  loc : IsLocalHom φ
  fin : φ.Finite
  comm : ret.comp Pn'.f = Pn.f.comp φ
  const : ∀ a, ∃ b, φ (algebraMap Pn'.A _ a) = algebraMap Pn.A _ b
  chr : ∀ g, φ (of Pn'.A (S'.toCl g)) = of Pn.A (S.toCl (Fld.res h.step.le g))
  M : Pn'.M.map φ = Pn.M.res (L := F'.G) h.step.le

theorem exists_under (R : Pencil.IsRes h Pn Pn' ret) : ∃ φ, IsUnder h Pn Pn' ret φ := by
  obtain ⟨c, bij, hρ, comm⟩ := R
  have ev (g) : Cl.map (K := F.G) (L := F'.G) h.step.le h.set_eq.le (S'.toCl g) = S.toCl (Fld.res h.step.le g) := by
    rw [← cl_coe, Cl.map_cl _ _ g.2]; exact cl_of_mem (K := F.G) (h.step.le g.2)
  generalize Cl.map (K := F.G) (L := F'.G) h.step.le h.set_eq.le = ν at ev comm
  have := bij.2.isLocalHom
  have const (a) : mapCoeff S.LevelClassGroup c (push Pn'.A ν (algebraMap Pn'.A _ a)) = algebraMap Pn.A _ (c a) := by simp
  have chr (g) : mapCoeff S.LevelClassGroup c (push Pn'.A ν (of Pn'.A (S'.toCl g))) = of Pn.A (S.toCl (Fld.res h.step.le g)) := by simp [ev]
  refine ⟨(mapCoeff S.LevelClassGroup c).comp (push Pn'.A ν).toRingHom, ⟨fun a u => .of_map (push Pn'.A ν) a (.of_map (mapCoeff S.LevelClassGroup c) _ u)⟩,
    .comp (.of_surjective _ (mapCoeff_surjective bij.2)) (finite_push ν 1 fun b => ?_), RingHom.ext comm, fun a => ⟨_, const a⟩, chr,
    MonoidHom.ext fun g => Matrix.ext fun i j => ?_⟩
  · obtain ⟨g, rfl⟩ := toCl_surjective _ _ b
    refine ⟨S'.toCl ⟨(g ^ p).1, (h.step.ker _).2 (show (h.step.toHom (g ^ p)).toAdd = 0 by simp)⟩, ?_⟩
    rw [ev, pow_one]; exact map_pow S.toCl g p
  · show mapCoeff S.LevelClassGroup c (push Pn'.A ν (Pn'.M g i j)) = Pn.M (Fld.res h.step.le g) i j
    rw [Pn.M_apply, Pn'.M_apply, map_mul, map_mul, const, chr, ← hρ]; rfl

namespace IsUnder
variable {φ : Iwasawa Pn'.A S'.LevelClassGroup →+* Iwasawa Pn.A S.LevelClassGroup} (U : IsUnder h Pn Pn' ret φ)
include U

theorem M₁ : Pn'.M₁.map φ = Pn.M₁.res (L := F'.G) h.step.le := MonoidHom.ext fun g => by
  rw [M₁_map, U.M]; exact (M₁_map Pn (.id _) (Fld.res h.step.le g)).symm

theorem comp (f : Λ →+* D) : (f.comp ret).comp Pn'.f = (f.comp Pn.f).comp φ := congrArg f.comp U.comm

theorem M_map (f : Λ →+* D) : Pn'.M.map ((f.comp ret).comp Pn'.f) = (Pn.M.map (f.comp Pn.f)).comp (Fld.res h.step.le).toMonoidHom := by
  rw [U.comp]; exact congrArg (MatRep.map · (f.comp Pn.f)) U.M

theorem map_selIdeal_eq {ρ : MatRep F'.G (Fin m) (Iwasawa Pn'.A S'.LevelClassGroup)} (hρ : ρ.IsRep (Iwasawa Pn'.A S'.LevelClassGroup) S'.set) :
    (ρ.selmerDetIdeal (Iwasawa Pn'.A S'.LevelClassGroup) S'.set (S'.set \ E.P)).map φ = (ρ.map φ).selmerDetIdeal (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P) :=
  have := U.loc
  ((congrArg (fun Z => (ρ.map φ).selmerDetIdeal (Iwasawa Pn.A S.LevelClassGroup) Z (Z \ E.P)) h.set_eq).trans
    (hρ.selmerDetIdeal_map (.xi F'.le S'.isLevel) φ φ fun _ => rfl)).symm

theorem tri {f : Λ →+* D} {N Γ} (t : Tri S (f.comp Pn.f) (Pn.M.map (f.comp Pn.f)) N Γ) (inert : N → ∀ w ∈ pPlaces p, ¬ BaseChange₃.Van ψ w) :
    Tri S' ((f.comp ret).comp Pn'.f) (Pn'.M.map ((f.comp ret).comp Pn'.f)) N fun a => Γ (S'.mapH S h.step.le a) := by
  have := U.loc
  rw [U.M_map, U.comp]
  refine (t.pull (S' := S') 1 _ (Fld.res h.step.le).toMonoidHom (fun x => show x.1 = _ by simp)
    (fun w => by rw [one_smul]; exact (Set.ext_iff.1 h.set_eq w).symm) (one_mem _) (isRep_map Pn.isRep _) fun n w hw g => ?_).restrict U.fin
  obtain ⟨d, hd, ne⟩ := not_forall₂.1 (inert n w hw)
  refine ⟨⟨(g / d ^ (ψ g / ψ d).val).1, (h.step.ker _).2 (show (h.step.toHom _).toAdd = 0 from ?_)⟩, d ^ (ψ g / ψ d).val,
    w.D.pow_mem hd _, (div_mul_cancel g _).symm⟩
  rw [map_div, map_pow]
  show ψ g - (ψ g / ψ d).val • ψ d = 0
  simp [ne]

theorem isTw {α : Iwasawa Pn.A S.LevelClassGroup →+* D} {d} (t : SelmerMatrixPencil.IsTw ψ α d) (p0 : (p : D) = 0) (x) : d (φ x) = 0 :=
  SelmerMatrixPencil.IsTw.unique (ξ := 0) (z := α.comp φ) (d := fun x => d (φ x)) (d' := 0)
    ⟨⟨fun a b => (congrArg d (φ.map_add a b)).trans (t.der.1 _ _), fun a b => (congrArg d (φ.map_mul a b)).trans (t.der.2.1 _ _), nofun⟩,
      fun a => (U.const a).elim fun b e => (congrArg d e).trans (t.const b),
      fun g => by simp [U.chr, t.chr, (h.step.ker (Fld.res h.step.le g)).1 g.2]⟩ ⟨zero_mem _, fun _ => rfl, by simp⟩ p0 x
end IsUnder

theorem exists_conj (R : Pencil.IsRes h Pn Pn' ret) (V : StepUnits h) {g : Λ' →+* Λ'} (comm : Pn'.f.map g = Pn'.f.pull V.conj.onCl) :
    ∃ (π : Iwasawa Pn'.A S'.LevelClassGroup →+* Iwasawa Pn'.A S'.LevelClassGroup) (Q Q' : Matrix (Fin m) (Fin m) (Iwasawa Pn'.A S'.LevelClassGroup)), IsLocalHom π ∧ π.Finite ∧
      g.comp Pn'.f = Pn'.f.comp π ∧ Q' * Q = 1 ∧ ∀ x, Pn'.M.map π x = Q * Pn'.M (V.conj.onG x) * Q' := by
  obtain ⟨r, hr⟩ : ∃ r : MatRep F.G (Fin m) (Iwasawa Pn'.A S'.LevelClassGroup), ∀ x, (Pn'.ρ x).map (algebraMap Pn'.A _) = r (Fld.res h.step.le x) := by
    obtain ⟨c, bij, hρ, -⟩ := R
    refine ⟨Pn.ρ.map ((algebraMap Pn'.A _).comp (RingEquiv.ofBijective c bij).symm.toRingHom), fun x => ?_⟩
    rw [MatRep.map_apply, ← hρ]
    exact Matrix.ext fun i j => congrArg (algebraMap Pn'.A _) ((RingEquiv.ofBijective c bij).symm_apply_apply (Pn'.ρ x i j)).symm
  refine ⟨(push Pn'.A V.conj.onCl).toRingHom, r V.g⁻¹, r V.g, ⟨fun a => IsUnit.of_map (push Pn'.A V.conj.onCl) a⟩,
    finite_push _ 0 fun b => ⟨_, V.conj.onCl_inv _⟩, comm, by rw [← r.map_mul, mul_inv_cancel, r.map_one], fun x => ?_⟩
  rw [Pn'.M_eq, hr, Matrix.mul_smul, Matrix.smul_mul, ← r.map_mul, ← r.map_mul,
    show Fld.res h.step.le (V.conj.onG x) = V.g * Fld.res h.step.le x * V.g⁻¹ from rfl, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left, ← hr]
  exact Matrix.ext fun i j => by simp [Pn'.M_apply, V.conj.onCl_toCl]

theorem selIdeal_fixed {A : Type} [CommRing A] [IsCNL A] {ρ : MatRep F.G (Fin m) A} (hρ : ρ.IsRep A S.set) {g} (c : S.ConjBy S g)
    (π : A →+* A) [IsLocalHom π] {Q Q' : Matrix (Fin m) (Fin m) A} (inv : Q' * Q = 1) (e : ∀ x, ρ.map π x = Q * ρ (c.onG x) * Q') :
    (ρ.selmerDetIdeal A S.set (S.set \ E.P)).map π = ρ.selmerDetIdeal A S.set (S.set \ E.P) := by
  have hZ := IsBalanced.xi F.le S.isLevel
  have st := (E.isPrimeSet_P le_rfl).stable
  rw [← hρ.selmerDetIdeal_map hZ π π fun _ => rfl, ← Selmer.selIdeal_conj (S := S.set) (S' := S.set) (Z := S.set \ E.P) (Z' := S.set \ E.P) ρ g c.fld c.lev
    fun w => and_congr (c.lev w) (not_congr ⟨fun a => by simpa using st _ (inv_mem c.mem) _ a, st _ c.mem _⟩)]
  refine Selmer.selIdeal_congr F.odd hZ (hρ.localHom π) (hρ.conj g _ fun w => (c.lev w).1) fun x => ?_
  rw [e, Matrix.charpoly_mul_comm, ← mul_assoc, inv, one_mul]; rfl

end ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
