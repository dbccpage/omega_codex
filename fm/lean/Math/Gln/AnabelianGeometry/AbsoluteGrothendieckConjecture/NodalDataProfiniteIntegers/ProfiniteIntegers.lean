import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section

theorem isClosed_profiniteIntSubring : IsClosed (ZhS : Set (∀ m : ℕ+, ZMod (m : ℕ))) := by
  have : (ZhS : Set (∀ m : ℕ+, ZMod (m : ℕ))) = ⋂ (m : ℕ+) (m' : ℕ+) (h : (m : ℕ) ∣ (m' : ℕ)),
      {a | ZMod.castHom h (ZMod (m : ℕ)) (a m') = a m} := by
    ext a; simp only [Set.mem_iInter]; rfl
  rw [this]
  refine isClosed_iInter fun m => isClosed_iInter fun m' => isClosed_iInter fun h => isClosed_eq ?_ (continuous_apply m)
  exact (continuous_of_discreteTopology (f := ZMod.castHom h (ZMod (m : ℕ)))).comp (continuous_apply m')

instance zh_compact : CompactSpace ProfiniteInt₂ := isCompact_iff_compactSpace.1 isClosed_profiniteIntSubring.isCompact

def profiniteIntToZMod (m : ℕ+) : ProfiniteInt₂ →+* ZMod (m : ℕ) := (Pi.evalRingHom (fun m : ℕ+ => ZMod (m : ℕ)) m).comp ZhS.subtype
theorem profiniteIntToZMod_apply (m : ℕ+) (a : ProfiniteInt₂) : profiniteIntToZMod m a = a.1 m := rfl
theorem continuous_profiniteIntToZMod (m : ℕ+) : Continuous (profiniteIntToZMod m) := (continuous_apply m).comp continuous_subtype_val
theorem ex_cast (a : ProfiniteInt₂) (m : ℕ+) : ((ex a m : ℕ) : ZMod (m : ℕ)) = profiniteIntToZMod m a := ZMod.natCast_zmod_val _
theorem profiniteInt_ext_toZMod {a b : ProfiniteInt₂} (h : ∀ m : ℕ+, profiniteIntToZMod m a = profiniteIntToZMod m b) : a = b := Subtype.ext (funext h)
theorem continuous_of_continuous_profiniteIntToZMod {X : Type} [TopologicalSpace X] {f : X → ProfiniteInt₂} (h : ∀ m : ℕ+, Continuous fun x => profiniteIntToZMod m (f x)) :
    Continuous f := Continuous.subtype_mk (continuous_pi h) _
theorem isLocallyConstant_profiniteInt_residue (m : ℕ+) : IsLocallyConstant fun a : ProfiniteInt₂ => ex a m :=
  ((IsLocallyConstant.iff_continuous _).2 (continuous_profiniteIntToZMod m)).comp ZMod.val
theorem profiniteInt_residue_modEq_of_dvd (a : ProfiniteInt₂) {m m' : ℕ+} (h : (m : ℕ) ∣ (m' : ℕ)) : ex a m' ≡ ex a m [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, ex_cast, profiniteIntToZMod_apply, ← a.2 m m' h, ZMod.castHom_apply, ex, ZMod.natCast_val]
theorem profiniteInt_residue_modEq_of_toZMod_eq {a : ProfiniteInt₂} {m : ℕ+} {c : ℕ} (h : profiniteIntToZMod m a = c) : ex a m ≡ c [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, ex_cast, h]
theorem profiniteInt_residue_add_modEq (a b : ProfiniteInt₂) (m : ℕ+) : ex (a + b) m ≡ ex a m + ex b m [MOD m] :=
  profiniteInt_residue_modEq_of_toZMod_eq (by rw [map_add, Nat.cast_add, ex_cast, ex_cast])
theorem profiniteInt_residue_mul_modEq (a b : ProfiniteInt₂) (m : ℕ+) : ex (a * b) m ≡ ex a m * ex b m [MOD m] :=
  profiniteInt_residue_modEq_of_toZMod_eq (by rw [map_mul, Nat.cast_mul, ex_cast, ex_cast])
theorem profiniteInt_residue_natCast_modEq (c : ℕ) (m : ℕ+) : ex (c : ProfiniteInt₂) m ≡ c [MOD m] := profiniteInt_residue_modEq_of_toZMod_eq (map_natCast _ _)
theorem profiniteInt_residue_one_modEq (m : ℕ+) : ex 1 m ≡ 1 [MOD m] := profiniteInt_residue_modEq_of_toZMod_eq (by rw [map_one, Nat.cast_one])
theorem exists_profiniteInt_residue_modEq (c : ℕ+ → ℕ) (h : ∀ m m' : ℕ+, (m : ℕ) ∣ (m' : ℕ) → c m' ≡ c m [MOD m]) :
    ∃ a : ProfiniteInt₂, ∀ m : ℕ+, ex a m ≡ c m [MOD m] :=
  ⟨⟨fun m => (c m : ZMod (m : ℕ)), fun m m' hd => by
    rw [map_natCast]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h m m' hd)⟩, fun _ => profiniteInt_residue_modEq_of_toZMod_eq rfl⟩
theorem profiniteInt_eq_of_residue_modEq {a b : ProfiniteInt₂} (h : ∀ m : ℕ+, ex a m ≡ ex b m [MOD m]) : a = b :=
  profiniteInt_ext_toZMod fun m => by rw [← ex_cast, ← ex_cast]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h m)
theorem pow_eq_pow_of_pow_eq_one_of_modEq {G : Type} [Monoid G] {z : G} {m a b : ℕ} (hz : z ^ m = 1) (h : a ≡ b [MOD m]) : z ^ a = z ^ b := by
  rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, pow_add, pow_add, pow_mul, pow_mul, hz, one_pow, one_pow, h]

theorem denseRange_natCast_profiniteInt : DenseRange (Nat.cast : ℕ → ProfiniteInt₂) := by
  intro a
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at ht
  obtain ⟨t', ht', hs⟩ := ht
  rw [nhds_pi, Filter.mem_pi] at ht'
  obtain ⟨I, hI, s, hs1, hs2⟩ := ht'
  refine ⟨(ex a (∏ m ∈ hI.toFinset, m) : ℕ), hs (hs2 fun m hm => ?_), _, rfl⟩
  have hd : (m : ℕ) ∣ ((∏ m ∈ hI.toFinset, m : ℕ+) : ℕ) :=
    PNat.dvd_iff.1 (Finset.dvd_prod_of_mem _ (hI.mem_toFinset.2 hm))
  have : profiniteIntToZMod m (ex a (∏ m ∈ hI.toFinset, m) : ℕ) = a.1 m := by
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 (profiniteInt_residue_modEq_of_dvd a hd), ex_cast, profiniteIntToZMod_apply]
  rw [profiniteIntToZMod_apply] at this
  exact this ▸ mem_of_mem_nhds (hs1 m)

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem profiniteIntHom_natCast (e : Multiplicative ProfiniteInt₂ →* F) (c : ℕ) : e (Multiplicative.ofAdd (c : ProfiniteInt₂)) = e (Multiplicative.ofAdd 1) ^ c := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem profiniteIntHom_ext_of_continuous [T2Space F] (e e' : Multiplicative ProfiniteInt₂ →* F) (he : Continuous e) (he' : Continuous e')
    (h : e (Multiplicative.ofAdd 1) = e' (Multiplicative.ofAdd 1)) (u : Multiplicative ProfiniteInt₂) : e u = e' u :=
  denseRange_natCast_profiniteInt.induction_on (p := fun a => e (Multiplicative.ofAdd a) = e' (Multiplicative.ofAdd a)) u.toAdd
    (isClosed_eq (he.comp continuous_ofAdd) (he'.comp continuous_ofAdd)) fun c => by rw [profiniteIntHom_natCast, profiniteIntHom_natCast, h]
theorem profiniteIntHom_mem_procyclic (e : Multiplicative ProfiniteInt₂ →* F) (he : Continuous e) (u : Multiplicative ProfiniteInt₂) :
    e u ∈ Cyc (e (Multiplicative.ofAdd 1)) :=
  denseRange_natCast_profiniteInt.induction_on (p := fun a => e (Multiplicative.ofAdd a) ∈ Cyc (e (Multiplicative.ofAdd 1))) u.toAdd
    ((Subgroup.isClosed_topologicalClosure _).preimage (he.comp continuous_ofAdd)) fun c => by
      rw [profiniteIntHom_natCast]; exact pow_mem (grp_self _) c
def profiniteIntMulLeft (k : ProfiniteInt₂) : Multiplicative ProfiniteInt₂ →* Multiplicative ProfiniteInt₂ := (AddMonoidHom.mulLeft k).toMultiplicative
theorem profiniteIntMulLeft_cont (k : ProfiniteInt₂) : Continuous (profiniteIntMulLeft k) :=
  continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
