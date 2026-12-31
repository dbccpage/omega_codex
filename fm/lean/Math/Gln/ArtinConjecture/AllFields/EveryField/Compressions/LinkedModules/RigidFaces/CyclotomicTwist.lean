import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.RigidMeasureDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.Measures
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open ArtinSoluble Iwasawa BlockStep₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' : Type} [CommRing O] [CommRing O']
open scoped BlockStep₂.Dv

instance : IsMulTorsionFree (ClassGroupModTorsion S) := by
  have (N : Subgroup S.LevelClassGroup) (e : N = CommGroup.torsion S.LevelClassGroup) : IsMulTorsionFree (S.LevelClassGroup ⧸ N) := by subst e; infer_instance
  exact this (tor S) (SetLike.coe_injective (IsFiniteZpModule.isClosed_torsion (G := S.LevelClassGroup)).closure_eq)

theorem ext_integral {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {μ ν : Iwasawa O G} :
    μ = ν ↔ ∀ φ, integral μ φ = integral ν φ := integral_bijective.1.eq_iff.symm.trans DFunLike.ext_iff

theorem cyc_one : Cyc (1 : LocallyConstant (ClassGroupModTorsion S) ℤ) := fun _ _ _ => rfl
@[simp] theorem wt_one (μ : Iwasawa O (ClassGroupModTorsion S)) : wt 1 μ = μ := ext_integral.2 fun _ => by rw [integral_wt, one_mul]
theorem wt_map (f : O →+* O') (ω) (μ : Iwasawa O (ClassGroupModTorsion S)) : wt ω (mapCoeff _ f μ) = mapCoeff _ f (wt ω μ) :=
  ext_integral.2 fun _ => by simp only [integral_wt, Dv.integral_coeff (p := p)]

theorem IsRig.map {Z Y : Iwasawa O (ClassGroupModTorsion S)} (h : IsRig Z Y) (f : O →+* O') : IsRig (mapCoeff _ f Z) (mapCoeff _ f Y) := fun ω c => by
  rw [wt_map, wt_map, ← map_mul, h ω c, map_mul]

variable (S) in
theorem exists_log : ∃ π : ClassGroupModTorsion S →ₜ* Multiplicative ℤ_[p], Function.Surjective π ∧ (∀ g, π (toG S g) = 1 ↔ F.ε g = 1) ∧
    ∀ g, PadicInt.toZMod (π (toG S g)).toAdd = F.σ g := by
  obtain ⟨c, m, su, s, z, -⟩ := F.exists_cyc
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 (m S)
  let π : ClassGroupModTorsion S →* Multiplicative ℤ_[p] := QuotientGroup.lift (tor S) f <| Subgroup.topologicalClosure_minimal _ (fun g h => (f.isOfFinOrder h).eq_one')
    (isClosed_singleton.preimage (IsFiniteZpModule.continuous f))
  simp only [e] at s z
  exact ⟨⟨π, IsFiniteZpModule.continuous π⟩, fun a => (su a.toAdd).elim fun g h => ⟨toG S g, (e g).symm.trans h⟩, z, s⟩

variable (S) in
def lg : ClassGroupModTorsion S →ₜ* Multiplicative ℤ_[p] := (exists_log S).choose

theorem forall_cyc {Φ : LocallyConstant (ClassGroupModTorsion S) ℤ → Prop} : (∀ ω, Cyc ω → Φ ω) ↔ ∀ ω : LocallyConstant _ ℤ, Φ (ω.comap (lg S).toContinuousMap) := by
  obtain ⟨su : Function.Surjective (lg S), z, -⟩ := (exists_log S).choose_spec
  have k (g h) : lg S (toG S g) = lg S (toG S h) ↔ F.ε g = F.ε h := by
    have := z (g / h)
    rwa [map_div, map_div, map_div, div_eq_one, div_eq_one] at this
  refine ⟨fun H ω => H _ fun g h e => congrArg ω ((k g h).2 e), fun H ω c => ?_⟩
  have c : ∀ g h, lg S g = lg S h → ω g = ω h := (toG_surjective S).forall₂.2 fun g h e => c g h ((k g h).1 e)
  have e : (ω ∘ Function.surjInv su) ∘ lg S = ω := funext fun _ => c _ _ (Function.surjInv_eq su _)
  have q := (map_continuous (lg S)).isClosedMap.isQuotientMap (map_continuous _) su
  convert H ⟨ω ∘ Function.surjInv su, (IsLocallyConstant.iff_continuous _).2 (q.continuous_iff.2 (by rw [e]; exact ω.continuous))⟩
  exact DFunLike.coe_injective e.symm

variable [PComplete p O]

def tw : Iwasawa O (ClassGroupModTorsion S) →+* Iwasawa (Iwasawa O (ClassGroupModTorsion S)) (Multiplicative ℤ_[p]) := (push _ (lg S)).toRingHom.comp (Pt.univ O (ClassGroupModTorsion S)).taylor

variable [CA.IsCNL O] {Z Y μ : Iwasawa O (ClassGroupModTorsion S)} {χ : F.G →* Oˣ}

theorem wt_eq (ω) (μ : Iwasawa O (ClassGroupModTorsion S)) : wt ω μ = Dv.wt (fun g => (ω g : O)) μ := ext_integral.2 fun φ => by
  rw [integral_wt, ← (Dv.letter_int _).2, ← (Dv.letter_int _).2, Dv.integ_wt _ (Dv.letter_int _).1 (Dv.letter_int _).1]
  exact congrArg _ (funext fun _ => Int.cast_mul ..)

theorem integral_tw (μ : Iwasawa O (ClassGroupModTorsion S)) (ω) : integral (tw μ) ω = wt (ω.comap (lg S).toContinuousMap) μ := by
  have : IsLocalHom (Pt.univ O (ClassGroupModTorsion S)) := ⟨fun _ h => h⟩
  obtain ⟨l, e⟩ := Dv.letter_int (O := Iwasawa O (ClassGroupModTorsion S)) ω
  rw [← e, wt_eq]
  refine (l.integ_push (lg S) _).trans (((l.comp _).integ_taylor _ μ).trans (congrArg _ (funext fun g => ?_)))
  rw [map_intCast, mul_comm]; rfl

theorem exists_prime (𝔭 : Ideal (Iwasawa O (ClassGroupModTorsion S))) [𝔭.IsPrime] (ch : (p : Iwasawa O (ClassGroupModTorsion S)) ∈ 𝔭) :
    ∃ I : Ideal (Iwasawa O (ClassGroupModTorsion S)), I.IsPrime ∧ ∀ μ, μ ∈ I ↔ ∀ ω, Cyc ω → wt ω μ ∈ 𝔭 := by
  have : PComplete p (_ ⧸ 𝔭) := .of_isNilpotent ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 ch)⟩
  refine ⟨RingHom.ker ((mapCoeff _ (Ideal.Quotient.mk 𝔭)).comp tw), RingHom.ker_isPrime _, fun μ => ?_⟩
  rw [forall_cyc, RingHom.mem_ker, ext_integral]
  simp only [RingHom.comp_apply, Dv.integral_coeff (p := p), integral_tw, Iwasawa.integral_zero, AddMonoidHom.zero_apply, Ideal.Quotient.eq_zero_iff_mem]

theorem isRig_iff : IsRig Z Y ↔ algebraMap _ _ Y * tw Z = algebraMap _ _ Z * tw Y := by
  rw [IsRig, forall_cyc, ext_integral]
  refine forall_congr' fun ω => ?_
  obtain ⟨l, e⟩ := Dv.letter_int (O := Iwasawa O (ClassGroupModTorsion S)) ω
  simp only [← integral_tw, ← e, ← Algebra.smul_def, l.integ_linear.map_smul, smul_eq_mul, mul_comm Y]

theorem IsRig.cancel [IsDomain O] (h : IsRig (Z * μ) (Y * μ)) (ne : μ ≠ 0) : IsRig Z Y := by
  simp only [isRig_iff, map_mul] at h ⊢
  refine mul_right_cancel₀ (b := algebraMap _ _ μ * tw μ) (mul_ne_zero (by simpa) fun e => ne ?_) (by linear_combination h)
  simpa [tw, aug_push, Pt.univ] using congrArg (aug _ _) e

theorem IsRig.shift (h : IsRig Z Y) (l : CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion S => (χ⁻¹ g.out : O)) {e : Iwasawa O (ClassGroupModTorsion S) ≃ₐ[O] Iwasawa O (ClassGroupModTorsion S)} (s : ∀ μ, IsShift χ μ (e μ)) :
    IsRig (e Z) (e Y) := fun ω c => by
  have w := (Dv.letter_int (O := O) ω).1
  have (μ : Iwasawa O (ClassGroupModTorsion S)) : wt ω (e μ) = e (wt ω μ) := Dv.ext_integ fun k hk => by
    rw [s _ _ hk, wt_eq, wt_eq, Dv.integ_wt _ w hk, s _ _ (w.mul hk)]
    first
      | (refine Eq.trans ?_ (Dv.integ_wt _ w (hk.mul l)).symm; exact congrArg _ (funext fun _ => mul_assoc ..))
      | (refine Eq.trans ?_ (Dv.integ_wt _ w (hk.mul l)).symm; congr 1; funext g; exact mul_assoc _ _ _)
      | (refine Eq.trans ?_ (Dv.integ_wt _ w (hk.mul l)).symm; simp only [Pi.mul_def, mul_assoc, MonoidHom.inv_apply])
      | simpa only [Pi.mul_def, mul_assoc, MonoidHom.inv_apply] using (Dv.integ_wt μ w (hk.mul l)).symm
  rw [this, this, ← map_mul, h ω c, map_mul]

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
