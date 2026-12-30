import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Convergence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open PowerSeries
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O Λ A R R' : Type} [CommRing O] [IsCNL O] [CommRing Λ] [IsCNL Λ] [Algebra O Λ] [CommRing A] [IsCNL A]
  [CommRing R] [IsCNL R] [Algebra O R] [CommRing R'] [IsCNL R'] [Algebra O R'] {S T : F.Lev} {b : Gal.Frame F} {U : GPt F n Λ} {P : Rep p n A} {𝔞 : Ideal A} {X : Set (Place p)}
  {Q : GPt F n A⟦X⟧}

scoped instance completeNoetherianLocal_powerSeries : IsCNL R⟦X⟧ := {}
scoped instance local_series [IsLocalHom (algebraMap O R)] : IsLocalHom (algebraMap O R⟦X⟧) :=
  ⟨fun a h => .of_map (algebraMap O R) a (by simpa only [PowerSeries.algebraMap_apply, constantCoeff_C] using h.map constantCoeff)⟩

theorem map_pow_mem (f : A →+* R) [IsLocalHom f] {e : ℕ} {a} (h : a ∈ maximalIdeal A ^ e) : f a ∈ maximalIdeal R ^ e :=
  Ideal.le_comap_pow f e (Ideal.pow_right_mono (fun a => map_nonunit f a) e h)

omit [IsCNL R] in
theorem coeff_charpoly (f : Λ →+* R) (M : Gal.Mat n Λ) (i) : (M.map f - 1).charpoly.coeff i = f ((M - 1).charpoly.coeff i) := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, Matrix.map_sub f f.map_sub, Matrix.map_one f f.map_zero f.map_one]

omit [IsCNL R] in
theorem pointData_map (f : Λ →+* R) (c) : (pointData (U.map f)).co c = f ((pointData U).co c) := by
  rcases c with (_ | _) | _ | _ <;> simp [pointData, Dat.co, Par.co, coeff_charpoly]

theorem dat_map (f : A →+* R) : (P.map f).dat F = (P.dat F).map f := by
  ext <;> simp [Rep.dat, Rep.map, ← coeff_charpoly, Gal.map_toMat]

theorem co_map (f : A →+* R) (D : Dat F n A) (c) : (D.map f).co c = f (D.co c) := by
  rcases c with (_ | _) | _ | _ <;> simp [Dat.co, Par.co]

theorem pointData_mem (h : IsLocPt b S U) (c) : (pointData U).co c ∈ maximalIdeal Λ := by
  rw [← residue_eq_zero_iff, ← pointData_map]
  replace h := h.map (residue Λ)
  generalize U.map (residue Λ) = V at h
  obtain rfl : V = b.o n _ := V.ofCoord_coord.symm.trans ((congrArg GPt.ofCoord (funext fun c => by simpa [sub_eq_zero] using h.mem c)).trans (b.o n _).ofCoord_coord)
  rcases c with (_ | ⟨v, g, i⟩) | _ | ⟨v, i⟩
  · rfl
  · exact sub_eq_zero.2 ((h.tors v.1 v.2 1 ⟨one_mem _, by rw [Subgroup.coe_one, cl_of_mem (one_mem _)]; exact .one⟩).1 i)
  · rfl
  · simp [pointData, Dat.co, GPt.mat, Gal.Frame.o, i.2.ne]

variable (U Q) in
structure Along (ψ : A →+* R) (z : Λ →ₐ[O] R⟦X⟧) : Prop where
  loc : IsLocalHom z
  eq : U.map z = Q.map (PowerSeries.map ψ)

variable {ψ : A →+* R} {z : Λ →ₐ[O] R⟦X⟧}

theorem Along.map (h : Along U Q ψ z) (f : R →ₐ[O] R') [l : IsLocalHom (f : R →+* R')] : Along U Q (.comp f ψ) ((mapAlgHom f).comp z) :=
  ⟨⟨fun a u => h.loc.1 a (.of_map (PowerSeries.map (f : R →+* R')) _ u)⟩, congrArg (GPt.map · (PowerSeries.map (f : R →+* R'))) h.eq⟩

variable (d : IsDisc P 𝔞 X S Q)
include d

theorem disc_const {e : ℕ} (op : maximalIdeal A ^ e ≤ 𝔞) (c) : ((pointData Q).co c).coeff 0 - (P.dat F).co c ∈ 𝔞 := by
  obtain ⟨m, h⟩ := ((tendsto_add_atTop_nat 1).eventually (d.sum c e)).exists
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_sub_assoc] at h
  exact (𝔞.add_mem_iff_right (sum_mem fun l _ => 𝔞.mul_mem_left _ (d.const c l))).1 (op h)

theorem dat_mem (ne : 𝔞 ≠ ⊤) (c) : (P.dat F).co c ∈ maximalIdeal A :=
  have d' : IsDisc P (maximalIdeal A) X S Q := { d with x := fun _ _ _ _ => le_maximalIdeal ne (d.x ..), const := fun _ _ => le_maximalIdeal ne (d.const ..) }
  (Submodule.sub_mem_iff_right _ (by simpa [isUnit_iff_constantCoeff] using pointData_mem d.pt c)).1 (disc_const d' (pow_one _).le c)

variable [IsLocalHom (algebraMap O R)] [IsLocalHom ψ]

variable (ψ) in
theorem exists_along (u : IsUniv O (.std F X) T U) (l : S ≤ T) : ∃ z : Λ →ₐ[O] R⟦X⟧, Along U Q ψ z :=
  have h := d.pt.map (PowerSeries.map ψ)
  (u.lift _ _ ⟨h.1.mono l, h.2, h.3⟩).exists.imp fun _ h => ⟨h.1, h.2⟩

variable [IsLocalHom (algebraMap O Λ)] (ne : 𝔞 ≠ ⊤) (pt : IsLocPt b T U) (h : Along U Q ψ z)
include ne pt h

theorem Along.near (r) (e : ℕ) : Near (maximalIdeal R ^ e) (z ((pointData U).hom O r)) (((P.dat F).map ψ).hom O r) := by
  have m (c) : ((P.dat F).map ψ).co c ∈ maximalIdeal R := by rw [co_map]; exact map_nonunit ψ _ (dat_mem d ne c)
  have k (c) : z.comp ((pointData U).hom O) (Ser.X O c) = ((pointData Q).co c).map ψ := by
    rw [AlgHom.comp_apply, Dat.hom, Ser.ev_X (pointData_mem pt), ← pointData_map (PowerSeries.map ψ), ← h.eq]; exact (pointData_map z.toRingHom c).symm
  refine near_ser (z.comp ((pointData U).hom O)) _ (fun c l => ?_) (fun c => by rw [Dat.hom, Ser.ev_X m]; exact m c) (fun c => near_of_psum ((d.sum c e).mono fun l s => ?_)) r <;> rw [k]
  · rw [coeff_map]; refine map_nonunit ψ _ ?_
    cases l
    exacts [by simpa [isUnit_iff_constantCoeff] using pointData_mem d.pt c, le_maximalIdeal ne (d.const ..)]
  · rw [Dat.hom, Ser.ev_X m, co_map, psum_map, ← map_sub]; exact map_pow_mem ψ s

theorem Along.ker_le : RingHom.ker ((pointData U).hom O) ≤ RingHom.ker (((P.dat F).map ψ).hom O) := fun r k => eq_zero_of_pow fun e => by
  simpa using (h.near d ne pt r e).unique (b := 0) ⟨0, by simp [RingHom.mem_ker.1 k]⟩

end ArtinAllFields.EF.MC.TupleFiniteness
