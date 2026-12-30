import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
namespace ArtinSoluble.G.Ctx
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L : LimitField p} {χ : C.UnitValuedFunctions} {v : Place p}

theorem IsTwist.deep (h : C.IsTwist L χ) (hv : v ∉ pPlaces p) : C.Unr L χ v ∨ v.IsDeep L := or_iff_not_imp_right.2 fun hd g hg hL => by
  obtain ⟨S, hS, t⟩ := h.torus
  have := ArtinSoluble.C.Lev.zpFinite hS.toIsPrimeSet
  obtain ⟨n, q, -, -, hq⟩ := IsFiniteZpModule.exists_torus (Cl L.toSubgroup S)
  refine t g hL ((hq _).2 (funext fun i => ?_))
  obtain ⟨l, hl⟩ := ArtinSoluble.C.Lev.descend (S := S \ v.prime L) ((IsFiniteZpModule.coord i).comp q) fun u a b => ⟨a, ArtinSoluble.C.Lev.not_mem_prime hv hd b⟩
  rw [cl_of_mem (K := L.toSubgroup) hL]
  exact (hl _).symm.trans (by rw [toCl_inertia (w := v) (fun m => m.2 (v.mem_prime_self _)) hg, map_one]; rfl)

end ArtinSoluble.G.Ctx
