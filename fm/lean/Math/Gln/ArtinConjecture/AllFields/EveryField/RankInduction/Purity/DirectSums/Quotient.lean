import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.BlockDiagonal
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Summands₂
open Ideal.Quotient (mkₐ eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b c k : ℕ} {S : D.K.Lev} {C : Cut n}
  {R B U : Type} [CommRing R] [CommRing B] [Algebra O B] [CommRing U] [Algebra O U] {W : WildPrime D.K → ℕ → Option ℤ}

theorem sub_mat (h : c + k ≤ n) (g i l) : ((uS O D.K n).sub c k).mat g i l = subMap O D.K n c k ((uS O D.K k).mat g i l) := by
  rw [← map_subMap h]; exact (congrFun₂ (map_toMat (uS O D.K k).t (subMap O D.K n c k).toRingHom ((uS O D.K k).x g).y) i l).symm

theorem exists_mat (f : 𝒰 O D.K n →+* R) (h : sols O n S ≤ RingHom.ker f) : ∃ ρ : D.K.G →* Mat n R, (∀ g i l, ρ g i l = f ((uS O D.K n).mat g i l)) ∧
    (∀ g ∈ inertiaOff D.K.G S.set, ρ g = 1) ∧ (IsLocalRing R → IsLocalHom f → ∀ i l, IsCont R fun g => ρ g i l) := by
  have key {Q : Type} [CommRing Q] [IsCNL Q] {P : Sol D.K n Q} (s : IsSol S P) (φ : Q →+* R) : ∃ ρ : D.K.G →* Mat n R, (∀ g, ρ g = (P.map φ).mat g) ∧
      (∀ g ∈ inertiaOff D.K.G S.set, ρ g = 1) ∧ (IsLocalRing R → IsLocalHom φ → ∀ i l, IsCont R fun g => ρ g i l) := by
    refine ⟨⟨⟨fun g => toMat (φ ∘ P.t) ((P.x g).y.map φ), by simp [s.rep.one]⟩, fun _ _ => by simp [s.rep.mul, map_orderMul, toMat_orderMul]⟩, fun _ => rfl,
      fun g a => by simp [s.unr g a], fun _ _ i l => ?_⟩
    have : IsCont R fun g => φ ((P.x g).y i l) := (((s.map φ).rep.cont (.y i l)).add (.const ((1 : Mat n R) i l))).congr fun _ => sub_add_cancel ..
    exact (IsCont.const (wt (φ ∘ P.t) i l)).mul this
  have := Summands₂.mk_local (I := sols O n S) (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  obtain ⟨ρ, e, u, c⟩ := key ((sols_le_ker (mkₐ O (sols O n S))).1 fun _ => eq_zero_iff_mem.2) (Ideal.Quotient.lift _ f h)
  exact ⟨ρ, fun g => congrFun₂ ((e g).trans (map_toMat (uS O D.K n).t f ((uS O D.K n).x g).y).symm), u,
    fun a _ => c a ⟨Ideal.Quotient.mk_surjective.forall.2 fun r u => (IsUnit.of_map f r u).map _⟩⟩

variable (e : C.k' = 0)
include e

theorem quot_tw {ψ : D.K.G → O} (m : ∀ g h, ψ (g * h) = ψ g + ψ h) {δ} (hδ : δ ∈ Tan (.id O (𝒰 O D.K C.k')) ∅)
    (T : (uS O _ C.k').map δ = (uS O _ C.k').tw (algebraMap O _ ∘ ψ)) {x : 𝒰 O D.K n →ₐ[O] U} {s d u} (hd : d ∈ Tan x s) (a : ∀ r, d (subMap O D.K n C.c C.k r) = 0)
    (a' : ∀ r, d (subMap O D.K n C.c' C.k' r) = x u * x (subMap O D.K n C.c' C.k' (δ r))) : ∃ d ∈ Tan x s, ∀ g i l, d (quot O C g i l) = x (ψ g • (u * quot O C g i l)) := by
  have χ (g) : d (((uS O D.K n).sub C.c' C.k').mat g 0 0) = x u * (algebraMap O U (ψ g) * x (((uS O D.K n).sub C.c' C.k').mat g 0 0)) := by
    have T : IsTwistDerivation (dv hδ) (algebraMap O _ ∘ ψ) (uS O _ _) := T
    have : δ ((uS O D.K C.k').mat g 0 0) = algebraMap O _ (ψ g) * (uS O D.K C.k').mat g 0 0 := (HasDerivationWeight.toMat T.t (T.x g).y 0 0).1
    simp only [sub_mat (cut_le' C), a', this, map_mul, AlgHom.commutes]
  have z (g) : ((uS O D.K n).sub C.c' C.k').mat g 0 0 = ((uS O D.K n).sub C.c' 0).mat g 0 0 := congrArg (fun k => ((uS O D.K n).sub C.c' k).mat g 0 0) e
  simp only [z] at χ
  have ρ (g i l) : d (((uS O D.K n).sub C.c C.k).mat g i l) = 0 := by rw [sub_mat (cut_le C), a]
  have inv (g) : ψ g⁻¹ = -ψ g := (MonoidHom.mk' (G := Multiplicative O) ψ m).map_inv g
  refine ⟨(bif C.first then -1 else 1 : U) • d, Submodule.smul_mem _ _ hd, fun g i l => ?_⟩
  rw [map_smul, Algebra.smul_def (ψ g)]
  cases f : C.first <;>
    simp only [quot, f, cond_true, cond_false, LinearMap.smul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, hd.1, ρ, χ, inv, map_neg, map_mul] <;> ring

variable {f : 𝒰 O D.K n →+* R} (h : sols O n S ⊔ tIdeal O D n {C.edge} ≤ RingHom.ker f)
include h

theorem exists_quot : ∃ ρ : D.K.G →* Mat C.k R, (∀ g, ρ g = (quot O C g).map f) ∧
    (∀ g ∈ inertiaOff D.K.G S.set, ρ g = 1) ∧ (IsLocalRing R → IsLocalHom f → ∀ i l, IsCont R fun g => ρ g i l) := by
  have key {c k} (H : Half C c k) := exists_mat (S := S) (f.comp (subMap O D.K n c k).toRingHom) fun r m =>
    have : tIdeal O D n (ends c k) ≤ tIdeal O D n {C.edge} := Ideal.span_mono (Set.image_mono fun j a => H.edge j j.2 a)
    h (sup_le_sup_left this _ (sols_le_summand H.le m))
  have H : Half C C.c' 0 := .inr ⟨rfl, e.symm⟩
  obtain ⟨ρ, e₁, u₁, c₁⟩ := key (half₁ C)
  obtain ⟨χ, e₂, u₂, c₂⟩ := key H
  replace e₁ (g i l) : ρ g i l = f (((uS O D.K n).sub C.c C.k).mat g i l) := by rw [sub_mat (cut_le C)]; exact e₁ g i l
  replace e₂ (g i l) : χ g i l = f (((uS O D.K n).sub C.c' 0).mat g i l) := by rw [sub_mat H.le]; exact e₂ g i l
  have inv {k} {ρ : D.K.G →* Mat k R} {g} (h : ρ g = 1) : ρ g⁻¹ = 1 := ρ.ker.inv_mem h
  have loc (_ : IsLocalHom f) (c k) : IsLocalHom (f.comp (subMap O D.K n c k).toRingHom) := ⟨fun r u => .of_map (subMap O D.K n c k) r (.of_map f _ u)⟩
  cases s : C.first
  · exact ⟨⟨⟨fun g => χ g 0 0 • (ρ g⁻¹).transpose, by simp⟩, fun _ _ => by simp [Matrix.mul_apply, smul_smul, mul_comm]⟩, fun g => by ext; simp [quot, s, e₁, e₂],
      fun g a => by simp [inv (u₁ g a), u₂ g a], fun a b i l => (c₂ a (loc b _ _) 0 0).mul ((c₁ a (loc b _ _) l i).comp continuous_inv)⟩
  · exact ⟨⟨⟨fun g => χ g⁻¹ 0 0 • ρ g, by simp⟩, fun _ _ => by simp [Matrix.mul_apply, smul_smul, mul_comm]⟩, fun g => by ext; simp [quot, s, e₁, e₂],
      fun g a => by simp [inv (u₂ g a), u₁ g a], fun a b i l => ((c₂ a (loc b _ _) 0 0).comp continuous_inv).mul (c₁ a (loc b _ _) i l)⟩

theorem quotRep_eq (ψ : D.K.G →* R) : ∀ g, quotRep C f ψ g = ψ g • (quot O C g).map f := by
  obtain ⟨ρ, a, -⟩ := exists_quot e h
  exact Classical.epsilon_spec (p := fun ρ : MatRep D.K.G (Fin (C.k + 1)) R => ∀ g, ρ g = ψ g • (quot O C g).map f)
    ⟨⟨⟨fun g => ψ g • ρ g, by simp⟩, fun _ _ => by simp [smul_smul, mul_comm]⟩, fun g => congrArg (ψ g • ·) (a g)⟩

theorem quotRep_isRep [IsLocalRing R] [IsLocalHom f] : (quotRep C f 1).IsRep R S.set := by
  obtain ⟨ρ, a, u, c⟩ := exists_quot e h
  rw [show quotRep C f 1 = ρ from MonoidHom.ext fun g => (quotRep_eq e h 1 g).trans ((one_smul R _).trans (a g).symm)]
  have hp : ¬ IsUnit (p : R) := fun u => IsScal.p_mem (O := O) (by
    simpa only [map_natCast] using (IsUnit.of_map f (p : 𝒰 O D.K n) (by rwa [map_natCast])).map (Ser.const O))
  constructor <;> first | exact c ‹_› ‹_› | exact u | exact hp

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
