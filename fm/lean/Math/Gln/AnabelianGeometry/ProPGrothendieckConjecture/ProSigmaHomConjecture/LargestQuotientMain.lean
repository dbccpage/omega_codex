import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups

namespace ProPGrothendieck
open IntermediateField
theorem klE {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C P) : NuS L C P = primeSetResidualKernel P (klJ L C) :=
  congrArg sInf (Set.ext fun _ => and_congr_right' (and_congr_right' (and_congr_right' (klI L C))))
theorem kl_main : ProSigmaHomLevels := by
  rintro p _ P K Ω _ _ _ _ _ L M _ h C _ f g d c rfl
  have : Algebra.IsAlgebraic M Ω := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := L) x).tower_top_of_subalgebra_le h⟩
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  have := Ge_normal₃ L
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := C) (fun _ => .rfl) (inclusion h : L →+* M) fun _ => rfl
  obtain ⟨H, o, w⟩ := klO (L := L) g
  replace o : IsOpen (ρ.range : Set (Ge L)) := Subgroup.isOpen_mono (H₁ := H.subgroupOf _) (fun s m => r4 s (w _ m)) (o.preimage continuous_subtype_val)
  simp only [klE]
  refine ⟨klF h g c, ⟨?_⟩, (isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (by rw [primeSetResidualKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1),
    fun t s e => ?_, fun s n => ?_⟩
  · rintro _ ⟨n, m, rfl⟩ s
    exact ⟨_, klA (MulAut.conjNormal s).toMonoidHom (.subtype_mk (by fun_prop : Continuous fun t : Ge L => s * t * s⁻¹) _) (fun _ => klS s rfl) m, rfl⟩
  · obtain rfl : ρ t = s := Subtype.ext (AlgEquiv.ext fun x => (r0 t x).trans (e x).symm)
    exact ⟨klA ρ r1 r3.ge, fun a b => klB ρ r1 r2 o (fun u m => r4 u (b u m)) (fun _ u g => klS g.1 rfl u) r3.le (Set.singleton_subset_iff.2 a)⟩
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, u⟩ := klG f d c s n o
  exact ⟨x, y, fun m => u (by simpa using klA ρ r1 r3.ge m)⟩
end ProPGrothendieck
