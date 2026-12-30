import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.XiDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOne
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LocalConditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B] {V : Values D.B .one}

instance Coef.isCNL_coef_WW (C : Coef p) : CA.IsCNL C.WW := {}

omit [IsIso D.B] in
theorem RankOneConditions.ground {L : LimitField p} (h : D.K1 ≤ L) (k : L ≤ D.K) : CharacterCase.Ground D.B L :=
  ⟨D.isOver fun _ m => D.K_le_kF (k m), fun g e => h (D.K1_fixed g e), fun g m => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, D.eps_K g (k m), map_one, sub_self]⟩

end ArtinSoluble.L.Fam
