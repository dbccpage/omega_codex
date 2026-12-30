import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
open ArtinSoluble ArtinSoluble.CA Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (M : Mark D S)

def cc (p : ℕ) (up : Bool) : 𝔾 p := if up then 1 else complexConjugation p

theorem cc_mem_F (up : Bool) : cc p up ∈ D.F := by cases up; exacts [D.c_mem, one_mem _]
theorem cc_inv (up : Bool) : (cc p up)⁻¹ = cc p up := by
  cases up
  · exact inv_eq_of_mul_eq_one_right complexConjugation_sq₂
  · exact inv_one

theorem conj_k {g h : 𝔾 p} (hg : g ∈ D.F) (hh : h ∈ D.k) : g * h * g⁻¹ ∈ D.k := D.galois_k.conj_mem g hg h hh

theorem E_conj_notMem : complexConjugation p ∉ D.E.E := by simpa using D.E.complex 1

theorem exists_std {g : 𝔾 p} (hg : g ∈ D.k) {v v' : QPlace} (h : g • Place.ofQ p v = Place.ofQ p v') :
    ∃ γ : GQ, ofAbsGaloisRat p γ ∈ D.k ∧ ofAbsGaloisRat p γ • Place.ofQ p v = Place.ofQ p v' := by
  have fix : IsFixedField D.k.toSubgroup := fun x hx => D.K_le_k (D.fixed_K x hx)
  refine ⟨toAbsoluteGalois p g, (FixedSeq.ofAbsGaloisRat_mem fix).2 hg, ?_⟩
  have r := (Place.Aux.eq_iff (g := g) (x := 1) (v := fun _ => v) (v' := fun _ => v')).1 (h.trans (one_smul _ _).symm)
  obtain ⟨s, hs, hd⟩ := r
  have hd' := Cheb.toAbsoluteGalois_mem_of_isClosed v.isClosed_D (.of_forall fun _ => le_rfl) hd
  simp only [mul_one, map_mul, map_inv, toAbsGaloisRat_ofSeq] at hd'
  have hv : ulim s • v = v' := by
    obtain ⟨m, hm⟩ := hs.exists
    have c : IsClosed {x : GQ | (s m)⁻¹ * x ∈ v.D} := v.isClosed_D.preimage (continuous_const_mul _)
    have : (s m)⁻¹ * ulim s ∈ v.D := c.mem_of_tendsto (tendsto_ultralimit s) (hs.mono fun k hk => by
      show (s m)⁻¹ * s k ∈ v.D
      rw [QPlace.D, MulAction.mem_stabilizer_iff, mul_smul, hk, inv_smul_eq_iff, hm])
    rw [QPlace.D, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hm] at this
    exact this
  rw [QPlace.D, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hv] at hd'
  show ofSeq p (fun _ => toAbsoluteGalois p g) • Place.ofSeq p _ = _
  rw [Place.ofSeq_smul]
  exact Place.ofSeq_congr (.of_forall fun _ => hd'.symm)

structure Dir (w : Place p) where
  i : M.V
  up : Bool
  g : 𝔾 p
  hg : g ∈ D.k
  eq : w = cc p up • g • M.w i
  std : w ∈ Set.range (Place.ofQ p) → g ∈ Set.range (ofAbsGaloisRat p)

variable {M} {w w' : Place p}

theorem mem_pPlaces (a : Dir M w) : w ∈ pPlaces p := by
  rw [a.eq, Place.smul_mem_pPlaces, Place.smul_mem_pPlaces]; exact a.i |> M.wild.mem

theorem exists_dir (hw : w ∈ pPlaces p) : Nonempty (Dir M w) := by
  obtain ⟨i, f, hf, e⟩ := M.wild.surj w hw
  obtain ⟨up, g, hg, e⟩ : ∃ (up : Bool) (g : 𝔾 p), g ∈ D.k ∧ w = cc p up • g • M.w i := by
    by_cases fE : f ∈ D.E.E
    · exact ⟨true, f, ⟨hf, fE⟩, by simp [cc, e]⟩
    · refine ⟨false, complexConjugation p * f, ⟨mul_mem D.c_mem hf, ?_⟩, ?_⟩
      · exact (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 ⟨fun h => absurd h E_conj_notMem, fun h => absurd h fE⟩
      · simp [cc, ← mul_smul, ← mul_assoc, complexConjugation_sq₂, e]
  by_cases hs : w ∈ Set.range (Place.ofQ p)
  · obtain ⟨v', rfl⟩ := hs
    obtain ⟨v, hv⟩ := M.std i
    obtain ⟨u, hu⟩ : ∃ u, cc p up • Place.ofQ p v' = Place.ofQ p u := by
      cases up
      · exact ⟨Qb.conj • v', Place.ofSeq_smul _ _⟩
      · exact ⟨v', one_smul _ _⟩
    have hgu : g • Place.ofQ p v = Place.ofQ p u := by
      rw [← hu, hv]; conv_rhs => rw [e, ← mul_smul]
      rw [show cc p up * cc p up = 1 by conv_lhs => arg 1; rw [← cc_inv]
                                        exact inv_mul_cancel _, one_smul]
    obtain ⟨γ, hγ, eγ⟩ := exists_std hg hgu
    refine ⟨⟨i, up, ofAbsGaloisRat p γ, hγ, ?_, fun _ => ⟨γ, rfl⟩⟩⟩
    rw [← hv, eγ, ← hu]
    conv_rhs => arg 1; rw [← cc_inv]
    rw [inv_smul_smul]
  · exact ⟨⟨i, up, g, hg, e, fun h => absurd h hs⟩⟩

theorem mem_P_iff (a : Dir M w) : w ∈ D.E.P ↔ a.up = true := by
  obtain ⟨b, hb, e⟩ := M.up a.i
  have gE : a.g ∈ D.E.E := a.hg.2
  have ae := a.eq
  generalize hup : a.up = up at ae ⊢
  rw [ae, ← e, smul_smul, smul_smul, D.E.smul_v_mem_P]
  cases up
  · simp only [cc, Bool.false_eq_true, ↓reduceIte, iff_false]
    exact fun h => E_conj_notMem ((Subgroup.mul_mem_cancel_right _ gE).1 ((Subgroup.mul_mem_cancel_right _ hb).1 h))
  · simp only [cc, ↓reduceIte, one_mul, iff_true]
    exact mul_mem gE hb

def Dir.d (a : Dir M w) (b : Dir M w') (h : 𝔾 p) : 𝔾 p := b.g⁻¹ * ((cc p a.up)⁻¹ * h * cc p a.up) * a.g

theorem mid_mem (up : Bool) {h : 𝔾 p} (hh : h ∈ D.k) : (cc p up)⁻¹ * h * cc p up ∈ D.k := by
  simpa using conj_k (inv_mem (cc_mem_F (D := D) up)) hh

theorem d_mem_k (a : Dir M w) (b : Dir M w') {h : 𝔾 p} (hh : h ∈ D.k) : a.d b h ∈ D.k :=
  mul_mem (mul_mem (inv_mem b.hg) (mid_mem _ hh)) a.hg

theorem trans_eq (a : Dir M w) (b : Dir M w') {h : 𝔾 p} (hh : h ∈ D.k) (e : h • w = w') :
    b.i = a.i ∧ b.up = a.up ∧ a.d b h ∈ (M.w a.i).D ⊓ D.k.toSubgroup := by
  have hE : h ∈ D.E.E := hh.2
  have hup : b.up = a.up := by
    have : w' ∈ D.E.P ↔ w ∈ D.E.P := by
      rw [← e]
      constructor
      · rintro ⟨c, hc, ec⟩; exact ⟨h⁻¹ * c, mul_mem (inv_mem hE) hc, by rw [mul_smul, ec, inv_smul_smul]⟩
      · rintro ⟨c, hc, ec⟩; exact ⟨h * c, mul_mem hE hc, by rw [mul_smul, ec]⟩
    rw [mem_P_iff a, mem_P_iff b] at this
    exact Bool.eq_iff_iff.2 this
  have hd : a.d b h • M.w a.i = M.w b.i := by
    have hb := b.eq
    rw [hup] at hb
    calc a.d b h • M.w a.i = b.g⁻¹ • (cc p a.up)⁻¹ • h • cc p a.up • a.g • M.w a.i := by
          simp only [Dir.d, mul_smul]
      _ = b.g⁻¹ • (cc p a.up)⁻¹ • h • w := by rw [← a.eq]
      _ = b.g⁻¹ • (cc p a.up)⁻¹ • cc p a.up • b.g • M.w b.i := by rw [e, ← hb]
      _ = M.w b.i := by rw [inv_smul_smul, inv_smul_smul]
  have hi := M.wild.inj _ _ _ (d_mem_k a b hh).1 hd
  rw [← hi] at hd
  exact ⟨hi.symm, hup, hd, d_mem_k a b hh⟩

theorem split_K (hw : w ∈ pPlaces p) {g : 𝔾 p} (hg : g ∈ w.D) (gF : g ∈ D.F) : g ∈ D.K.G :=
  D.L_le_K (D.split hw ⟨hg, gF⟩)

theorem eps_conj (x y : 𝔾 p) : eps p (x⁻¹ * y * x) = eps p y := by
  rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

theorem eps_d (a : Dir M w) (h : 𝔾 p) : eps p (a.d a h) = eps p h := by
  rw [Dir.d, eps_conj, eps_conj]

theorem d_mem_I (a : Dir M w) {h : 𝔾 p} (hh : h ∈ w.I) : a.d a h ∈ (M.w a.i).I := by
  rw [a.eq, Place.mem_I_smul, Place.mem_I_smul] at hh
  exact hh

theorem pow_d (a : Dir M w) (h : 𝔾 p) (k : ℕ) : a.d a (h ^ k) = a.d a h ^ k := by
  induction k with
  | zero => simp [Dir.d]
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; simp [Dir.d, mul_assoc]

def Dir.conj (a : Dir M w) : ↥(w.D ⊓ D.K.G) →* ↥((M.w a.i).D ⊓ D.k.toSubgroup) where
  toFun h := ⟨a.d a h, (trans_eq a a (D.K_le_k h.2.2) h.2.1).2.2⟩
  map_one' := Subtype.ext (by simp [Dir.d])
  map_mul' x y := Subtype.ext (by simp [Dir.d, mul_assoc])

theorem continuous_conj (a : Dir M w) : Continuous a.conj := by
  refine Continuous.subtype_mk ?_ _
  simp only [Dir.d]
  fun_prop

end ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
