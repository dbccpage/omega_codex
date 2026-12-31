import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.Sheets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {a : J} {r : Roots O A} {ω : Ideal (PlainUniversalRing O D J n)}

section
variable (ok : d.Ok) (disc : d a = disc n ()) (lt : n < 3 * D.N)
include ok disc lt
theorem isPBase_root (r : Roots O A) : IsPBase d A (rootOf n J r) .univ := (TripodOrigins.root ok disc lt r).1
theorem exists_base (B : Bases O A) (t : ∀ j, .inl j ∈ Q) (ha : .inr a ∉ Q) (sy : Symm d Q) :
    ∃ 𝔶 ≤ rootOf n J B.toRoots, IsPBase d A 𝔶 .univ ∧ (∀ q, parameters₂ (uP O D J n) q ∈ 𝔶 ↔ q ∈ Q) ∧ ∀ (k) (e : Fin (k + 1) → _), IsFigure d Q Q e →
      IsPBase 0 A (𝔶.comap (figureAlgHom O D d Q e)) .univ ∧ IsParallelAkin 0 A (𝔶.comap (figureAlgHom O D d Q e)) (B.pt 0 k) .univ := TripodOrigins.exists_base ok disc lt B t ha sy
end

namespace IsOrigin
variable (o : IsOrigin d r a ω)
include o
theorem eventually_fl_le_comap_toK : ∀ᶠ S in far A, ∀ Z π, fl O S d Z π ≤ ω.comap (toK O D J n) := (TripodOrigins.org o).eventually_fl_le_comap_toK_of_mem.mono fun _ h Z π => h Z π fun b _ => o.l b
theorem good : ∀ᶠ S in far A, ∃ u ∉ ω.comap (toK O D J n), ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d D.K.G S ≤ 𝔮 → u ∉ 𝔮 → Good S d 𝔮 := (TripodOrigins.org o).good
theorem across {k'} {e' : Fin (k' + 1) → Fin (n + 1)} (h : IsFigure d Q Z e) (h' : IsFigure d Q Z e') (co : Bijective (Sum.elim e e')) :
    ∀ᶠ S in far A, ∃ u ∉ ω.comap (toK O D J n), ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d D.K.G S ≤ 𝔮 → u ∉ 𝔮 →
    (∀ q ∈ Z, parameters₂ (uP O D J n) q ∈ 𝔮) → FreeAcross d D.K.G S (.range e') 𝔮 := 
  ((TripodOrigins.org o).across o.disc (o.l a) (.range e')).mono fun _ ⟨u, m, f⟩ => ⟨u, m, fun 𝔮 q l m z => f 𝔮 q l m (TripodOrigins.splits h h' co fun i m => by
    rw [TripodOrigins.atP_eq_map_frac, ← TripodOrigins.comp_prm_eq_prm_map]; exact (Lo.frac_zero 𝔮).2 (z i m))⟩
end IsOrigin

end ArtinAllFields.EF.LocalAtP.TripodSolutions
