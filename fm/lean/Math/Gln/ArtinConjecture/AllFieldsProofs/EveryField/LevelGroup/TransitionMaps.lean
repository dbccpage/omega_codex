import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Euler
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LevelGroup.RankBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LevelGroupCoordinates
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂ ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T T' : F.Lev}

theorem mk_eq_one {g : T.LevelClassGroup} : ClassGroupModTorsion.mk T g = 1 ↔ IsOfFinOrder g := by
  refine (QuotientGroup.eq_one_iff g).trans ?_
  show g ∈ closure ((CommGroup.torsion T.LevelClassGroup : Subgroup T.LevelClassGroup) : Set T.LevelClassGroup) ↔ _
  rw [(IsFiniteZpModule.isClosed_torsion (p := p) (G := T.LevelClassGroup)).closure_eq]
  rfl

theorem toG_eq_one_iff_isOfFinOrder {g : F.G} : toG T g = 1 ↔ IsOfFinOrder (T.toCl g) := mk_eq_one

theorem exists_lower (le : T ≤ T') : ∃ π : ClassGroupModTorsion T' →ₜ* ClassGroupModTorsion T, ∀ g, π (ClassGroupModTorsion.mk T' g) = ClassGroupModTorsion.mk T (Fld.Lev.lower le g) := by
  obtain ⟨q, hq⟩ : ∃ q : T'.LevelClassGroup →ₜ* ClassGroupModTorsion T, ∀ g, q g = ClassGroupModTorsion.mk T (Fld.Lev.lower le g) := ⟨(ClassGroupModTorsion.mk T).comp (Fld.Lev.lower le), fun _ => rfl⟩
  have h : tor T' ≤ q.toMonoidHom.ker := fun g hg => by
    rw [MonoidHom.mem_ker]
    show q g = 1
    rw [hq, mk_eq_one]
    exact (Fld.Lev.lower le).toMonoidHom.isOfFinOrder (mk_eq_one.1 ((QuotientGroup.eq_one_iff g).2 hg))
  exact ⟨⟨QuotientGroup.lift _ q.toMonoidHom h, q.continuous.quotient_lift _⟩, hq⟩

theorem exists_coords (T : F.Lev) : ∃ r ≥ 2, ∃ c : ClassGroupModTorsion T ≃ₜ* Multiplicative (Fin r → ℤ_[p]), ∀ (A : Type) [CommRing A] [PComplete p A],
    ∃ e : Iwasawa A (ClassGroupModTorsion T) ≃ₐ[A] MvPowerSeries (Fin r) A, ∀ i, e (of A (c.symm (.ofAdd (Pi.single i 1)))) = 1 + .X i := by
  obtain ⟨r, hr, f, hs, hk⟩ := exists_free T
  have h : tor T ≤ f.toMonoidHom.ker := fun g hg => (hk g).2 (mk_eq_one.1 ((QuotientGroup.eq_one_iff g).2 hg))
  let q : ClassGroupModTorsion T →* Multiplicative (Fin r → ℤ_[p]) := QuotientGroup.lift _ f.toMonoidHom h
  have qc : Continuous q := f.continuous.quotient_lift _
  have qb : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_one q).2 fun x hx => ?_, fun a => ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact mk_eq_one.2 ((hk g).1 hx)
    · obtain ⟨g, rfl⟩ := hs a
      exact ⟨ClassGroupModTorsion.mk T g, rfl⟩
  let c : ClassGroupModTorsion T ≃ₜ* Multiplicative (Fin r → ℤ_[p]) :=
    { MulEquiv.ofBijective q qb with
      continuous_toFun := qc
      continuous_invFun := (qc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q qb)).symm.continuous }
  refine ⟨r, hr, c, fun A _ _ => ⟨coords A c, fun i => coords_of_basis c i⟩⟩

theorem not_dvd_push_self (S : F.Lev) (l : S.Large) :
    ¬ (p : Iwasawa ℤ_[p] (ClassGroupModTorsion S)) ∣ push _ (ClassGroupModTorsion.mk S) S.zeta := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := push_surjective (A := ℤ_[p]) (φ := ClassGroupModTorsion.mk S) QuotientGroup.mk_surjective y
  have k : S.zeta - (p : Iwasawa ℤ_[p] S.LevelClassGroup) * x ∈ RingHom.ker (push ℤ_[p] (ClassGroupModTorsion.mk S)).toRingHom := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast]
    exact sub_eq_zero.2 hy
  apply l.l2
  have k' : S.zeta - (p : Iwasawa ℤ_[p] S.LevelClassGroup) * x ∈ tors ℤ_[p] S.LevelClassGroup := by
    rw [tors, show (CommGroup.torsion S.LevelClassGroup : Set S.LevelClassGroup) = {g | ClassGroupModTorsion.mk S g = 1} from Set.ext fun g => mk_eq_one.symm, ← ker_push]
    exact k
  rw [← sub_add_cancel S.zeta ((p : Iwasawa ℤ_[p] S.LevelClassGroup) * x)]
  refine Submodule.mem_sup_left ?_
  exact add_mem (Submodule.mem_sup_right k') (Submodule.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

theorem not_dvd_push (h : IsDeepModulus S T) (l : S.Large) :
    ¬ (p : Iwasawa ℤ_[p] (ClassGroupModTorsion T)) ∣ push _ (ClassGroupModTorsion.mk T) T.zeta := by
  intro hd
  obtain ⟨π, hπ⟩ := exists_lower h.le
  obtain ⟨e, he, sp⟩ := ArtinAllFields.BaseChange₃.exists_euler h.le
  let z : S.Λ →+* Iwasawa (ZMod p) (ClassGroupModTorsion S) :=
    (mapCoeff (ClassGroupModTorsion S) (PadicInt.toZMod (p := p))).comp (push ℤ_[p] (ClassGroupModTorsion.mk S)).toRingHom
  obtain ⟨r, c, hc⟩ := ((exists_coords S).imp fun _ h => h.2)
  obtain ⟨Φ, -⟩ := hc (ZMod p)
  have : IsDomain (Iwasawa (ZMod p) (ClassGroupModTorsion S)) := Φ.toMulEquiv.isDomain
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  have ne : e ∉ RingHom.ker z := by
    refine (sp _ this).2 fun w hw hn hcol => ?_
    obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
    lift φ to F.G using hφ.mem
    have k := (ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers.collides_frob hn hφ).1 hcol
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at k
    refine h.inf w hw hn φ hφ (of_injective (A := ZMod p) (p := p) (?_ : of (ZMod p) (toG S φ) = of (ZMod p) 1))
    rw [map_one, ← k]
    simp [z, toG]
  have key : z (ArtinAllFields.BaseChange₃.down h.le T.zeta) = 0 := by
    have e1 : push ℤ_[p] π (push ℤ_[p] (ClassGroupModTorsion.mk T) T.zeta) = push ℤ_[p] (ClassGroupModTorsion.mk S) (ArtinAllFields.BaseChange₃.down h.le T.zeta) := by
      show _ = push ℤ_[p] (ClassGroupModTorsion.mk S) (push ℤ_[p] (Fld.Lev.lower h.le) T.zeta)
      rw [push_push, push_push]
      exact congrArg (push ℤ_[p] · T.zeta) (ContinuousMonoidHom.ext hπ)
    obtain ⟨y, hy⟩ := hd
    show mapCoeff (ClassGroupModTorsion S) _ (push ℤ_[p] (ClassGroupModTorsion.mk S) _) = 0
    rw [← e1, hy, map_mul, map_natCast, map_mul, map_natCast, ← map_natCast (algebraMap (ZMod p) _), ZMod.natCast_self, map_zero, zero_mul]
  rw [he, map_mul] at key
  have k0 : z S.zeta = 0 := (mul_eq_zero.1 key).resolve_left fun k => ne k
  refine not_dvd_push_self S l ?_
  have : push ℤ_[p] (ClassGroupModTorsion.mk S) S.zeta ∈ RingHom.ker (mapCoeff (ClassGroupModTorsion S) (PadicInt.toZMod (p := p))) := k0
  rw [ker_mapCoeff _ (IsNoetherian.noetherian _), PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.mem_span_singleton] at this
  exact this

end ArtinAllFieldsProofs.LevelGroupCoordinates
