import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.CoordinateInverse
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K (padicEmb idem Induces)
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical

namespace ArtinAllFieldsLemmas.FourierVariablePoint
variable {k : Type} [Field k] [NumberField k]

theorem idem_mul_self (P : Set (RamanujanSelberg.Pl k)) : idem P * idem P = idem P :=
  ev_ext fun v => by rw [map_mul, ev_idem]; split_ifs <;> simp

theorem idem_mul_compl (P : Set (RamanujanSelberg.Pl k)) : idem P * idem Pᶜ = 0 :=
  ev_ext fun v => by by_cases h : v ∈ P <;> simp [ev_idem, h]

theorem idem_add_compl (P : Set (RamanujanSelberg.Pl k)) : idem P + idem Pᶜ = 1 :=
  ev_ext fun v => by by_cases h : v ∈ P <;> simp [ev_idem, h]

end ArtinAllFieldsLemmas.FourierVariablePoint

open ArtinAllFieldsLemmas.FourierVariablePoint in
theorem ArtinAllFieldsProofs.Z.X.headPt_holds : ArtinAllFieldsProofs.Z.X.HeadPt := by
  unfold ArtinAllFieldsProofs.Z.X.HeadPt
  intro k K n _ _ _ _ _ _ _ N B P
  obtain ⟨Gd, cd, gd, dg⟩ := exists_inv B.d
  obtain ⟨Gb, cb, gb, bg⟩ := exists_inv B.b
  have ec : above K Pᶜ = (above K P)ᶜ := rfl
  have pt_eq : ∀ x, B.pt P x = lin B.d (idem P • x) + lin B.b (idem Pᶜ • x) := fun x => by
    simp only [lin_smul, up_idem, ec]; rfl
  have cpt : Continuous (B.pt P) := by
    have : Continuous fun x => lin B.d (idem P • x) + lin B.b (idem Pᶜ • x) :=
      ((continuous_lin B.d).comp (continuous_const_smul _)).add ((continuous_lin B.b).comp (continuous_const_smul _))
    exact this.congr fun x => (pt_eq x).symm
  refine ⟨?_, ?_⟩
  · refine (Homeomorph.mk ⟨B.pt P, fun y => idem P • Gd y + idem Pᶜ • Gb y, fun x => ?_, fun y => ?_⟩ cpt
      (show Continuous fun y => idem P • Gd y + idem Pᶜ • Gb y from (cd.const_smul (idem P)).add (cb.const_smul (idem Pᶜ)))).isHomeomorph
    · have hd : idem P • Gd (B.pt P x) = idem P • x := by
        calc idem P • Gd (B.pt P x) = Gd (lin B.d (idem P • Gd (B.pt P x))) := (gd _).symm
          _ = Gd (lin B.d (idem P • x)) := ?_
          _ = idem P • x := gd _
        congr 1
        rw [lin_smul, dg, pt_eq, smul_add, lin_smul, lin_smul, smul_smul, smul_smul, ← up_mul, ← up_mul,
          idem_mul_self, idem_mul_compl, map_zero, zero_smul, add_zero]
      have hb : idem Pᶜ • Gb (B.pt P x) = idem Pᶜ • x := by
        calc idem Pᶜ • Gb (B.pt P x) = Gb (lin B.b (idem Pᶜ • Gb (B.pt P x))) := (gb _).symm
          _ = Gb (lin B.b (idem Pᶜ • x)) := ?_
          _ = idem Pᶜ • x := gb _
        congr 1
        rw [lin_smul, bg, pt_eq, smul_add, lin_smul, lin_smul, smul_smul, smul_smul, ← up_mul, ← up_mul,
          idem_mul_self, mul_comm (idem Pᶜ) (idem P), idem_mul_compl, map_zero, zero_smul, zero_add]
      show idem P • Gd (B.pt P x) + idem Pᶜ • Gb (B.pt P x) = x
      rw [hd, hb, ← add_smul, idem_add_compl, one_smul]
    · show B.pt P (idem P • Gd y + idem Pᶜ • Gb y) = y
      rw [pt_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, idem_mul_self, idem_mul_self,
        mul_comm (idem Pᶜ) (idem P), idem_mul_compl, zero_smul, zero_smul, add_zero, zero_add, lin_smul, lin_smul,
        dg, bg, ← add_smul, up_idem, up_idem, ec, idem_add_compl, one_smul]
  · intro p _ ι σ w hw x r s
    obtain ⟨e, -, he, -, hp⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
    have hl : ∀ b : Module.Basis n k (SquareMatrix₂ N K), e (lin b x r s w) =
        ∑ i, ι (σ (b i r s)) * padicEmb ι (σ.comp (algebraMap k K)) (x i) := fun b => by
      rw [lin_entry]
      show (e.comp (ev w)) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_comm, ← padicEmb_up k K ι σ (x i), hp (up k K (x i))]
      exact congrArg₂ (· * ·) (he _) rfl
    rw [hp]
    show (e.comp (ev w)) (idem (above K P) * lin B.d x r s + idem (above K P)ᶜ * lin B.b x r s) = _
    rw [map_add, map_mul, map_mul, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      ev_idem, ev_idem]
    by_cases h : w ∈ above K P
    · simp only [if_pos h, if_neg (show w ∉ (above K P)ᶜ from fun h' => h' h), map_one, map_zero, one_mul, zero_mul, add_zero]
      exact hl B.d
    · simp only [if_neg h, if_pos (show w ∈ (above K P)ᶜ from h), map_one, map_zero, one_mul, zero_mul, zero_add]
      exact hl B.b
