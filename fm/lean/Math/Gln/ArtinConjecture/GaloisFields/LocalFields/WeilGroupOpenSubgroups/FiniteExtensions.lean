import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.WeilGroupFixer
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.ConjugateRestrictions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

def pi (x : LF) : x.W →* (x.Kb ≃ₐ[x.K] x.Kb) := (MonoidHom.fst _ _).comp x.W.subtype

theorem pi_apply (w : x.W) : pi x w = w.1.1 := rfl

def WeilFixingSubgroup (L : IntermediateField x.K x.Kb) : Subgroup x.W := L.fixingSubgroup.comap (pi x)

theorem mem_weilFixingSubgroup_iff {L : IntermediateField x.K x.Kb} {w : x.W} : w ∈ WeilFixingSubgroup L ↔ ∀ z ∈ L, w.1.1 z = z := by
  rw [WeilFixingSubgroup, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff, pi_apply]

theorem Fx_antitone₂ {L L' : IntermediateField x.K x.Kb} (h : L ≤ L') : WeilFixingSubgroup L' ≤ WeilFixingSubgroup L := fun _ hw =>
  mem_weilFixingSubgroup_iff.2 fun z hz => mem_weilFixingSubgroup_iff.1 hw z (h hz)

section ext
variable {y : LF}

theorem finrank_eq (e : Ext x y) (L : IntermediateField x.K x.Kb)
    (he : ∀ z, z ∈ L ↔ ∃ a : y.K, e.b z = algebraMap _ _ a) : e.deg = Module.finrank x.K L := by
  let _ := e.f.toAlgebra
  let g : y.K →ₐ[x.K] L :=
    { toFun := fun a => ⟨e.b.symm (algebraMap y.K y.Kb a), (he _).2 ⟨a, by simp⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun k => by
        ext
        change e.b.symm (algebraMap y.K y.Kb (e.f k)) = algebraMap x.K x.Kb k
        rw [← e.comm k, RingEquiv.symm_apply_apply] }
  have hb : Function.Bijective g := by
    constructor
    · intro a b h
      have h1 := congrArg (fun t : L => e.b (t : x.Kb)) h
      simp only [g, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingEquiv.apply_symm_apply] at h1
      exact (algebraMap y.K y.Kb).injective h1
    · rintro ⟨z, hz⟩
      obtain ⟨a, ha⟩ := (he z).1 hz
      refine ⟨a, ?_⟩
      ext
      change e.b.symm (algebraMap y.K y.Kb a) = z
      rw [← ha, RingEquiv.symm_apply_apply]
  exact (AlgEquiv.ofBijective g hb).toLinearEquiv.finrank_eq

theorem fix_of_im {e : Ext x y} (L : IntermediateField x.K x.Kb)
    (he : ∀ z, z ∈ L ↔ ∃ a : y.K, e.b z = algebraMap _ _ a) {w : x.W} {w' : y.W} (h : e.Im w' w) :
    w ∈ WeilFixingSubgroup L := by
  refine mem_weilFixingSubgroup_iff.2 fun z hz => ?_
  obtain ⟨a, ha⟩ := (he z).1 hz
  apply e.b.injective
  rw [h z, ha]
  exact w'.1.1.commutes a

end ext

theorem ext_of (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] :
    ∃ (y : LF) (e : Ext x y), e.deg = Module.finrank x.K L ∧
      (∀ z, z ∈ L ↔ ∃ a : y.K, e.b z = algebraMap _ _ a) ∧
      (∀ w : x.W, w ∈ WeilFixingSubgroup L ↔ ∃ w', e.Im w' w) ∧ (WeilFixingSubgroup L).index = Module.finrank x.K L := by
  obtain ⟨y, e, he⟩ := LocalCorrespondence.Fin0.all.2 x L inferInstance
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', hle, hi⟩ := ArtinGaloisProofs.InducedTraceFormula.exists_up M e
  have hfx : ∀ w : x.W, w ∈ WeilFixingSubgroup L ↔ ∃ w', e.Im w' w := fun w => by
    constructor
    · intro hw
      refine (ArtinGaloisProofs.InducedTraceFormula.im_iff e M M' hle hi w).2 (ArtinGaloisProofs.InducedTraceFormula.W_of_fix e M M' hle hi w fun a => ?_)
      have hm : e.b.symm (algebraMap y.K y.Kb a) ∈ L := (he _).2 ⟨a, by simp⟩
      rw [mem_weilFixingSubgroup_iff.1 hw _ hm, RingEquiv.apply_symm_apply]
    · rintro ⟨w', h⟩
      exact fix_of_im L he h
  have hfd := finrank_eq e L he
  refine ⟨y, e, hfd, he, hfx, ?_⟩
  have hx := ArtinGaloisProofs.InducedTraceFormula.weil_group_fixer_holds x y e M M' hle hi
  have hcomap : WeilFixingSubgroup L = ((M'.pt.W).subgroupOf M.pt.W).comap M.θ.toMonoidHom := by
    ext w
    rw [hfx, ArtinGaloisProofs.InducedTraceFormula.im_iff e M M' hle hi w, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    rfl
  rw [hcomap, Subgroup.index_comap_of_surjective _ M.θ.surjective, ← Subgroup.relIndex, ← hx.2.1, hfd]

theorem index_weilFixingSubgroup_eq_finrank (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] :
    (WeilFixingSubgroup L).index = Module.finrank x.K L := by
  obtain ⟨_, _, -, -, -, h⟩ := ext_of L
  exact h

def res (L : IntermediateField x.K x.Kb) [Normal x.K L] : x.W →* (L ≃ₐ[x.K] L) :=
  (AlgEquiv.restrictNormalHom L).comp (pi x)

theorem res_apply (L : IntermediateField x.K x.Kb) [Normal x.K L] (w : x.W) (z : L) :
    ((res L w z : L) : x.Kb) = w.1.1 z :=
  AlgEquiv.restrictNormal_commutes (w.1.1) L z

theorem ker_res (L : IntermediateField x.K x.Kb) [Normal x.K L] : (res L).ker = WeilFixingSubgroup L := by
  ext w
  rw [MonoidHom.mem_ker, mem_weilFixingSubgroup_iff]
  constructor
  · intro h z hz
    have := res_apply L w ⟨z, hz⟩
    rw [h] at this
    exact this.symm
  · intro h
    ext z
    rw [res_apply]
    exact h z z.2

theorem res_surj (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] [IsGalois x.K L] :
    Function.Surjective (res L) := by
  have h1 : Nat.card (res L).range = Nat.card (L ≃ₐ[x.K] L) := by
    rw [← Subgroup.index_ker, ker_res, index_weilFixingSubgroup_eq_finrank, IsGalois.card_aut_eq_finrank]
  have h2 : (res L).range = ⊤ := (Subgroup.card_eq_iff_eq_top _).1 h1
  intro g
  have : g ∈ (res L).range := h2 ▸ Subgroup.mem_top g
  exact this

theorem dvd_deg_of_fix {M : ℕ} (hM : 0 < M) {ζ : x.Kb} (hζ : IsPrimitiveRoot ζ (x.q ^ M - 1)) {w : x.W}
    (h : w.1.1 ζ = ζ) : (M : ℤ) ∣ LF.deg w := by
  have hq := ArtinGaloisProofs.WeilGroupInducedCharacters.q_two x
  have h1 : 1 ≤ x.q ^ M := Nat.one_le_pow _ _ (by omega)
  have hζM : ζ ^ x.q ^ M = ζ := by
    conv_lhs => rw [show x.q ^ M = (x.q ^ M - 1) + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
  have ha := ArtinGaloisProofs.WeilGroupInducedCharacters.act_W x w M hM ζ hζM
  rw [h] at ha
  set k := ((LF.deg w) % (M : ℤ)).toNat with hk
  have hk' : (k : ℤ) = LF.deg w % M := ArtinGaloisProofs.WeilGroupInducedCharacters.tn hM _
  have hkM : k < M := by
    have := Int.emod_lt_of_pos (LF.deg w) (show (0 : ℤ) < M by omega)
    omega
  have h2 : ζ ^ (x.q ^ k - 1) = 1 := by
    have hz : ζ ≠ 0 := hζ.ne_zero (by
      have : x.q ^ 1 < x.q ^ M ∨ M = 1 := by
        rcases Nat.lt_or_ge 1 M with h | h
        · exact Or.inl (Nat.pow_lt_pow_right (by omega) h)
        · right; omega
      rcases this with h | h
      · simp at h; omega
      · subst h; simp; omega)
    have h1k : 1 ≤ x.q ^ k := Nat.one_le_pow _ _ (by omega)
    have : ζ ^ (x.q ^ k - 1) * ζ = ζ := by
      rw [← pow_succ, show x.q ^ k - 1 + 1 = x.q ^ k by omega]; exact ha.symm
    exact mul_right_cancel₀ hz (this.trans (one_mul ζ).symm)
  have h3 := hζ.dvd_of_pow_eq_one _ h2
  have h4 : x.q ^ k - 1 < x.q ^ M - 1 := by
    have := Nat.pow_lt_pow_right (show 1 < x.q by omega) hkM
    have h1k : 1 ≤ x.q ^ k := Nat.one_le_pow _ _ (by omega)
    omega
  have h5 : x.q ^ k - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h3 h4
  have h6 : k = 0 := by
    by_contra hne
    have : x.q ≤ x.q ^ k := Nat.le_self_pow hne _
    omega
  have : LF.deg w % (M : ℤ) = 0 := by rw [← hk', h6]; rfl
  exact Int.dvd_of_emod_eq_zero this

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
