import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.Selmer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Matrix Module Tate
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {G H ι Λ A A' k κ : Type} [CommRing Λ] [CommRing A] [CommRing A']
  [Field k] [Field κ]

def lin (c : Form G ι A) : (G → ι → A) →ₗ[A] A where
  toFun := c.val
  map_add' _ _ := by simp [Form.val, mul_add]
  map_smul' _ _ := by simp [Form.val, Finsupp.mul_sum, mul_left_comm]

theorem map_val (a : A →+* A') (c : Form G ι A) (z) : a (c.val z) = (c.map a).val fun g i => a (z g i) := by
  simp [Form.val, Form.map, Finsupp.sum_mapRange_index, map_finsuppSum]

theorem val_push (φ : G → H) (c : Form G ι A) (z) : (c.push φ).val z = c.val fun g => z (φ g) :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])

theorem loc_mem_D (v : B.PrimesAboveP F.K) (s) : (B.loc F.K v.emb s : 𝔾 p) ∈ (B.place v.emb).D := B.mem_D.2 ⟨_, rfl⟩

theorem exists_inv (v : B.PrimesAboveP F.K) : ∃ e : Loc F.K.toSubgroup (B.place v.emb) ≃* v.K.fixingSubgroup, Continuous e ∧
    ∀ s, toK (e.symm s) = B.loc F.K v.emb s := by
  let m : v.K.fixingSubgroup →* Loc F.K.toSubgroup (B.place v.emb) :=
    .mk' (fun s => ⟨_, loc_mem_D v s, (B.loc F.K v.emb s).2⟩) fun a b => Subtype.ext (map_mul (B.dec v.emb) a.1 b.1)
  let e := MulEquiv.ofBijective m
    ⟨fun a b h => Subtype.ext (B.dec_injective v.emb (show (m a).1 = (m b).1 by rw [h])), fun ⟨g, a, b⟩ => by
      obtain ⟨s, rfl⟩ := B.mem_D.1 a
      exact ⟨⟨s, (B.fixingSubgroup_fld F.K v.emb).ge b⟩, rfl⟩⟩
  have : CompactSpace v.K.fixingSubgroup := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed v.K).isCompact
  exact ⟨e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
    (((B.dec v.emb).continuous.comp continuous_subtype_val).subtype_mk _), fun _ => rfl⟩

def sat (c : Conds B F ι A) : Submodule A (F.K.toSubgroup → ι → A) :=
  ⨅ (v) (i), LinearMap.ker (lin (c v i) ∘ₗ LinearMap.funLeft A _ (B.loc F.K v.emb))

theorem mem_sat {c : Conds B F ι A} {h} : h ∈ sat c ↔ ∀ v i, (c v i).val (fun s => h (B.loc F.K v.emb s)) = 0 := by
  simp only [sat, Submodule.mem_iInf]; rfl

theorem conds_map (a : Λ →+* A) (b : A →+* A') (c : Conds B F ι Λ) : (c.map a).map b = c.map (b.comp a) := by
  ext; rfl

variable [Fintype ι] [DecidableEq ι] {ρ : MatRep F.G ι Λ}

theorem cycles_map {f : Λ →+* A} {c : Conds B F ι A} (h : IsCycles f ρ c) (a : A →+* A') : IsCycles (a.comp f) ρ (c.map a) := fun v i => by
  suffices lin (c.map a v i) ∘ₗ cobd ((cpt ρ v).map (a.comp f)).lin = 0 from LinearMap.congr_fun this
  ext j
  have := congrArg a (h v i (Pi.single j 1))
  rw [map_val, map_zero] at this
  exact (congrArg (c.map a v i).val (by ext g l; simp [Pi.single_apply])).trans this

variable [B.Over F.G] [IsCNL Λ] [PComplete p Λ] [IsCNL A] [Algebra A κ]

theorem balanced_saturation_pPlaces {f : Λ →+* k} (reg : IsReg B f ρ) {c : Conds B F ι k} (hc : ∀ v, IsCond f (cpt ρ v) (c v)) (i : Λ →+* A) [IsLocalHom i]
    (j : k →+* κ) (sq : ∀ x, algebraMap A κ (i x) = j (f x)) {r : MatRep F.K.toSubgroup ι κ} {S} (rep : r.IsRep A S)
    (eq : ∀ (v : B.PrimesAboveP F.K) s, r (B.loc F.K v.emb s) = (cpt ρ v s).map (j.comp f)) : Bal A r (pPlaces p) (sat (c.map j)) := by
  choose e ce he using exists_inv (B := B) (F := F)
  let Φ (v : B.PrimesAboveP F.K) : r.localOneCocycles A (B.place v.emb) →ₗ[κ] Half v × ι → κ :=
    .pi fun a => lin (c.map j v a) ∘ₗ LinearMap.funLeft κ _ (e v).symm ∘ₗ Submodule.subtype _
  refine ⟨fun x => mem_sat.2 fun v a => ?_, _, inferInstance, _, fun v => LinearMap.ker (Φ v), B.isReps F.K, fun v => ?_, fun hh => ?_⟩
  · simp only [cobd_apply, MatRep.lin_apply, eq]; exact cycles_map (fun v => (hc v).cycle) j v a x
  swap
  · simp only [mem_sat, LinearMap.mem_ker, funext_iff, ← he]; rfl
  obtain ⟨fd, dim⟩ := (rep.isTate (B.place v.emb)).finrank_contCocycles
  have surj : Function.Surjective (Φ v) := by
    obtain ⟨z, u⟩ := (hc v).indep
    replace u := u.map j
    rw [j.map_det, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit] at u
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (LinearMap.range_eq_top (f := mulVecLin _)).2 u, range_mulVecLin, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨⟨fun g l => j (f ((z b).1 (e v g) l)), fun g g' => ?_,
      .pi fun l => (((((z b).2.cont.comp (ce v)).apply l).localHom i).algebraMap κ).congr fun _ => sq _, nofun⟩, funext fun a => ?_⟩
    · rw [map_mul, (z b).2.mul, MatRep.lin_apply, MatRep.lin_apply, show r.loc _ g = (cpt ρ v (e v g)).map (j.comp f) by
        rw [← eq, ← he, MulEquiv.symm_apply_apply]; rfl]
      ext; simp [mulVec, dotProduct]
    · exact (congrArg (c.map j v a).val (by ext; simp)).trans (map_val j (c v a) fun g => f ∘ (z b).1 g).symm
  have inv : ((r.tate A).loc (B.place v.emb)).lin.invariants = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    let := j.toAlgebra
    have key : ∀ s, x ᵥ* (cpt ρ v s).map (j.comp f) = j (f (padicIntHom p Λ (fixingCyclotomicCharacter s))) • x := fun s => by
      have : r.tate A (toK ((e v).symm s))⁻¹ *ᵥ x = x := hx ((e v).symm s)⁻¹
      rwa [he, MatRep.tate_apply, inv_inv, eq, smul_mulVec, mulVec_transpose, map_inv, ← Units.smul_def, inv_smul_eq_iff, Units.smul_def,
        epsChar_eq rep.p_mem (i.comp (padicIntHom p Λ)), RingHom.comp_apply, sq, B.coe_loc, B.eps_dec] at this
    refine funext fun a => (forall_dual_apply_eq_zero_iff k _).1 fun l => ?_
    have lj : ∀ a b, l (j a * b) = a * l b := l.map_smul
    simpa using (reg v).two (l ∘ x) (fun s a => by
      simpa [vecMul, dotProduct, sub_eq_zero, mul_comm (x _), mul_comm (l _), lj] using congrArg l (congrFun (key s) a)) a
  have rn := (Φ v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 surj, finrank_top, finrank_fintype_fun_eq_card] at rn
  rw [inv, finrank_bot] at dim
  have half := card_half (ι := ι) v
  conv_rhs at half => rw [show finrank ℚ_[p] v.K = Dual.pDeg F.K (B.place v.emb) by rw [Dual.pDeg, if_pos (B.place_mem _)]; exact B.finrank_fld]
  have := rn.trans dim
  rw [add_mul] at this ⊢
  change 2 * finrank κ (LinearMap.ker (Φ v)) ≤ _
  omega

variable (F) in
theorem even_index : 2 ∣ F.K.toSubgroup.index := E.index_eq ▸ Subgroup.index_dvd_of_le F.le

end ArtinAllFields.EF.MC.Annihilation
