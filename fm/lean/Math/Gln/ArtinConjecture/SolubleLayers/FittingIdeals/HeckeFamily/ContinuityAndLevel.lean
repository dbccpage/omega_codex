import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.GaloisProperties
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Determinant
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.DeformationExtension
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist

namespace ArtinSoluble.R

open IsLocalRing HeckeFamilyGluing Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Family D} {ρ : Det D.GK (ZMod p) Y.𝕋}

theorem HeckeFamilyGluing.cont_of_res {K L : LimitField p} (hL : L.toSubgroup ≤ K.toSubgroup) {A R n : Type} [CommRing A] [CommRing R]
    [Algebra A R] [Fintype n] [DecidableEq n] {r : MatRep K.toSubgroup n R} (h : (r.res hL).Cont A) : r.Cont A := by
  suffices IsCont A r from fun i j => this.map (Matrix.entryLinearMap A R i j)
  obtain ⟨N, hN, h1, h2⟩ := h.isCont
  let U := L.toSubgroup.subgroupOf K
  let P (q : K.toSubgroup ⧸ U) := N.map (LinearMap.mulLeft A (r q.out))
  have dec (t : K.toSubgroup) : ∃ (q : K.toSubgroup ⧸ U) (l : L.toSubgroup), t = q.out * Subgroup.inclusion hL l :=
    ⟨t, ⟨_, (QuotientGroup.eq (s := U)).1 (QuotientGroup.out_eq' (t : _ ⧸ U))⟩, (mul_inv_cancel_left _ _).symm⟩
  refine ⟨⨆ q, P q, Submodule.fg_iSup _ fun _ => hN.map _, fun t => ?_, fun k t => ?_⟩ <;> obtain ⟨q, l, rfl⟩ := dec t
  · exact le_iSup P q ⟨_, h1 l, (map_mul r _ _).symm⟩
  have ho : IsOpenMap fun l : L.toSubgroup => q.out * Subgroup.inclusion hL l :=
    (isOpenMap_mul_left _).comp (L.isOpen.isOpenMap_subtype_val.subtype_mk _)
  refine ho.nhds_le l (Filter.mem_map.2 ((h2 k l).mono fun l' h => ?_))
  simpa [mul_sub] using IsCont.map_mem_smul (LinearMap.mulLeft A (r q.out)) (fun x hx => le_iSup P q ⟨x, hx, rfl⟩) h

theorem HeckeFamilyGluing.ind_apply (g : D.GK) (i j) : Y.ind g i j =
    if i = D.act g j then algebraMap Y.O _ (Y.ψ j g) * Iwasawa.of Y.O (D.ξ j g) else 0 := rfl

theorem HeckeFamilyGluing.irreducibleAt_ind (M : LimitField p) (G₀ : Subgroup D.GK)
    (hG : ∀ g : D.GK, (g : 𝔾 p) ∈ M → eps p g = 1 → g ∈ G₀) (h2 : ∀ i j, ∃ g ∈ G₀, i = D.act g j) :
    (Det.of Y.ind).IrreducibleAt G₀ (RingHom.ker (Iwasawa.mapCoeff D.W (residue Y.O))) := by
  refine irreducibleAt_monomial D (fun j g => algebraMap Y.O _ (Y.ψ j g) * Iwasawa.of Y.O (D.ξ j g)) ind_apply _ _
    (fun _ _ => ((Units.isUnit _).map _).mul ((Group.isUnit _).map _)) (fun i j h => ?_) h2
  obtain ⟨g, h0, h1, h2, h3⟩ := exists_ξ_ne D M h
  refine ⟨⟨g, D.K1_le_K h1⟩, hG _ h0 h2, h1, fun e => h3 (Iwasawa.of_injective (A := ResidueField Y.O) ?_)⟩
  simp only [map_mul, Iwasawa.mapCoeff_algebraMap, Iwasawa.mapCoeff_of] at e
  have e' : residue Y.O (Y.ψ i g) = residue Y.O (Y.ψ j g) := by simpa using congrArg (Iwasawa.aug _ _) e
  rw [e'] at e
  exact (((Units.isUnit _).map _).map _).mul_left_cancel e

instance : Coe (Imports Y) (Hecke Y) :=
  ⟨fun h => ⟨h.H_smul, h.central_cont, h.central_c, h.central_frob, h.axis_local, h.H_axis, h.ψ_cont, h.ψ_c, h.ψ_distinct⟩⟩

theorem Hecke.cont_ind (hY : Hecke Y) : Y.ind.Cont (Iwasawa Y.O D.W) := by
  refine cont_of_res (L := D.K1) D.K1_le_K fun i j => ?_
  refine ((IsCont.const (if i = j then 1 else 0)).mul ((((hY.ψ_cont j).localHom (algebraMap Y.O (Iwasawa Y.O D.W))).comp
    (f := fun g : D.K1.toSubgroup => ⟨g, D.K1_le_K g.2⟩) (by fun_prop)).mul
    (Main.isCont_univChar.comp (D.ξHom j).continuous))).congr fun g => ?_
  rw [boole_mul]
  exact if_congr (Eq.congr_right (D.act_K1 g.2 j).symm) rfl rfl

namespace IsRho

variable (h : IsRho Y ρ) (hY : Hecke Y)
include h hY

theorem map_axis : ρ.map Y.axis = .of Y.ind := by
  have := hY.axis_local
  refine h.map_eq _ ?_ (fun g => ?_) (irreducibleAt_ind ⊤ _ (fun _ _ h => h) (exists_act D))
    fun w φ k => (hY.H_axis w k.notMem φ k.frob).symm
  all_goals simp only [Det.trace_of]
  · exact .sum _ fun k _ => hY.cont_ind k k
  refine trace_monomial D (fun j g => algebraMap Y.O _ (Y.ψ j g) * Iwasawa.of Y.O (D.ξ j g)) ind_apply D.K_le_F rfl
    fun j hj => ?_
  rw [D.coe_conj_complexConjugation, hY.ψ_c j g (D.K_le_kF g.2) hj, D.ξ_c _ _ g.2, mul_mul_mul_comm, ← map_mul, ← map_mul]
  simp

theorem irreducibleAt_𝔓 (M : LimitField p) (G₀ : Subgroup D.GK)
    (hG : ∀ g : D.GK, (g : 𝔾 p) ∈ M → eps p g = 1 → g ∈ G₀) (h2 : ∀ i j, ∃ g ∈ G₀, i = D.act g j) :
    ρ.IrreducibleAt G₀ Y.𝔓 := by
  have := irreducibleAt_ind (Y := Y) M G₀ hG h2
  rwa [← h.map_axis hY, Det.irreducibleAt_map] at this

theorem map_origin : ρ.map Y.origin = .of (Y.seed.res (L := D.K.toSubgroup) D.K_le_kF) := by
  rw [Family.origin, ← Det.map_map, h.map_axis hY, Det.map_of]
  congr 1
  ext g i j
  change Iwasawa.aug _ _ (Y.ind g i j) = if i = D.act g j then (Y.ψ j g).1 else 0
  rw [ind_apply]
  split_ifs <;> simp

theorem irreducibleAt_seed : ρ.IrreducibleAt ⊤ (RingHom.ker Y.origin) := by
  have := irreducibleAt_monomial D (r := Y.seed.res (L := D.K.toSubgroup) D.K_le_kF) (fun j g => (Y.ψ j g).1) (fun _ _ _ => rfl)
    (.id _) ⊤ (fun _ _ => Units.isUnit _)
    (fun i j h => let ⟨g, h1, h2⟩ := hY.ψ_distinct i j h; ⟨⟨g, D.K1_le_K h1⟩, trivial, h1, fun e => h2 (Units.ext e)⟩)
    fun i j => (exists_act D i j).imp fun _ h => ⟨trivial, h.2⟩
  rwa [← h.map_origin hY, Det.irreducibleAt_map] at this

theorem conj {γ : 𝔾 p} (hγ : γ ∈ D.kF) (g) : ρ.poly (D.conjGaloisGroupK γ hγ.1 g) = ρ.poly g := by
  have hF : γ ∈ D.F := hγ.1
  have hK (x) : γ * x * γ⁻¹ ∈ D.K.toSubgroup ↔ x ∈ D.K.toSubgroup :=
    ⟨fun h => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hF) h, D.conj_mem_K hF⟩
  refine congrArg (·.poly g) (Rigid.unique (ρ' := ρ.comp (D.conjGaloisGroupK γ hF).toMonoidHom) (cyc D) h.trace_conjugate_eq_trace_inv (fun g => ?_)
    (h.irreducibleAt_𝔓 hY ⊤ _ (fun _ _ h => h) (exists_act D))
    (eq_of_frob D (h.cont_trace.comp (D.conjGaloisGroupK γ hF).continuous) h.cont_trace fun w φ k => ?_))
  · change ρ.trace (D.conjGaloisGroupK γ hF _) = ρ.trace (D.conjGaloisGroupK γ hF _)
    rw [map_inv, ← h.trace_conjugate_eq_trace_inv, Det.trace, ← ρ.poly_conj _ ⟨_, D.c_central γ hF⟩]
    exact congrArg ρ.trace (Subtype.ext (by simp [mul_assoc]))
  · change ρ.trace (D.conjGaloisGroupK γ hF _) = _
    rw [Det.trace, Det.trace, h.goodFrob k, ← hY.H_smul w k.notMem γ hγ, h.frob (γ • w)
      (fun h => k.notMem (.inr (by simpa using D.R_primeSet.stable γ⁻¹ (inv_mem hF) _ h))) ((D.good_smul hF).2 k.good)
      (k.deep.conj hK) (D.conjGaloisGroupK γ hF φ) (k.frob.conj hK)]

theorem baseChange {D' : Setting p} {Y' : Family D'} {f : Y'.𝕋 →+* Y.𝕋} (b : Y.IsBaseChange Y' f)
    {ρ' : Det D'.GK (ZMod p) Y'.𝕋} (h' : IsRho Y' ρ') : ρ'.map f = ρ.comp (Subgroup.inclusion b.le) := by
  have := b.isLocalHom
  have le : D'.K.toSubgroup ≤ D.K.toSubgroup := b.le
  let ι := Subgroup.inclusion le
  change _ = ρ.comp ι
  obtain ⟨e, he, hΔ⟩ := h.irreducibleAt_𝔓 hY D'.K (D'.cyclotomicCharacterK.ker.map ι) (fun g h1 h2 => ⟨⟨g, h1⟩, h2, rfl⟩) fun i j => by
    obtain ⟨g, hg, e⟩ := exists_act D' i j
    exact ⟨_, ⟨g, hg, rfl⟩, by rw [e, Setting.act, b.ω_eq _ g.2, b.rot_eq _ g.2]; rfl⟩
  choose e' he' hee using he
  obtain rfl := funext hee
  refine Rigid.unique (cyc D') (fun g => ?_) (by simp [h'.trace_conjugate_eq_trace_inv]) (𝔭 := Y.𝔓) ⟨e', he', hΔ⟩ fun g hg => by_contra fun hne => ?_
  · rw [Det.trace_comp, Det.trace_comp, map_inv, ← h.trace_conjugate_eq_trace_inv, eq_comm, Det.trace, ← ρ.poly_conj _ ⟨_, b.c_eq⟩]
    exact congrArg ρ.trace (Subtype.ext (by simp [ι, mul_assoc]))
  have hU : IsOpen {g | f (ρ'.trace g) = ρ.trace (ι g)}ᶜ :=
    ((h'.cont_trace.localHom f).isClosed_eq (h.cont_trace.comp (f := ι) (continuous_inclusion le))).isOpen_compl
  rw [Det.trace_map] at hne
  obtain ⟨_, ⟨x, hx, rfl⟩, h1, h2⟩ := exists_good D (D'.K.isOpen.isOpenMap_subtype_val _ hU) ⟨g, hne, rfl⟩ (le g.2) hg
  obtain ⟨φ, ⟨h3, h4⟩, w, hw, k⟩ := exists_frob D' (S := D.pR)
    ⟨fun g hg => D.isGoodModulus_basePlaces.stable g (le hg), D.isGoodModulus_basePlaces.finite⟩
    (hU.inter (D.isOpen_goodElt.preimage continuous_subtype_val)) (g := x) ⟨hx, h1⟩ h2
  have hs : w.Split D.K D'.K := inf_le_left.trans k.le
  have hφ := (hs.isFrob_iff le).1 k.frob
  refine h3 (?_ : f _ = _)
  rw [Det.trace, Det.trace, h'.goodFrob k, h.frob w (hw ∘ .inr) ((D.good_iff (hw ∘ .inl) hφ).2 h4)
    ((hφ.isDeep_iff (hw ∘ .inl)).2 k.eps) (ι φ) hφ, ← b.H_eq w (not_or.2 ⟨hw, k.notMem⟩) hs]
  simp

theorem familyAxisAndDeterminant_holds : FamilyAxisAndDeterminant Y ρ where
  axis := h.map_axis hY
  conj γ h1 h2 := h.conj hY ⟨h1, h2⟩
  conj_dual γ h1 h2 g := by
    obtain ⟨k, hk, rfl⟩ := exists_mul_c D h1 h2
    rw [← h.polarised, ← h.conj hY hk (D.cK g)]
    exact congrArg _ (Subtype.ext (by change k * D.c * g * (k * D.c)⁻¹ = k * (D.c * g * D.c⁻¹) * k⁻¹; group))
  baseChange _ _ _ b _ h' := h.baseChange hY b h'
  det g := by
    have h0 := eq_of_frob D (a := ρ.det) ((IsCont.const _).mul (h.cont _)) hY.central_cont fun w φ k => by
      rw [Det.det, h.goodFrob k, hY.central_frob w k.notMem φ k.frob, ZMod.card]
    obtain ⟨x, y, e, rfl⟩ := (cyc D).split g
    have h1 := h0 (x * D.cK y⁻¹) (by rw [map_mul, (cyc D).fix, map_inv, e, mul_inv_cancel])
    have h2 : ρ.det (D.cK y⁻¹) = ρ.det y := by rw [Det.det, h.polarised, inv_inv, Det.det]
    rwa [ρ.det_mul, h2, ← ρ.det_mul, map_mul, hY.central_c, map_inv, inv_inv, ← map_mul] at h1

omit hY in
theorem isRep {R : Type} [CommRing R] [Algebra Y.𝕋 R] (hi : (ρ.map (algebraMap Y.𝕋 R)).Irreducible)
    {r : MatRep D.GK (ZMod p) R} (hr : ρ.map (algebraMap Y.𝕋 R) = .of r) :
    r.IsRep Y.𝕋 D.pR ∧ ∀ x : D.GK, (x : 𝔾 p) ∈ D.levelKer D.pR → r x = 1 := by
  rw [hr] at hi
  have ht (g) : (r g).trace = algebraMap _ R (ρ.trace g) := by rw [← Det.trace_map, hr, Det.trace_of]
  have hl (x : D.GK) (hx : (x : 𝔾 p) ∈ D.levelKer D.pR) : r x = 1 := hi.ext fun g => by
    rw [← map_mul, mul_one, ht, ht, Det.trace, h.level g x hx, Det.trace]
  exact ⟨⟨(residue_eq_zero_iff _).1 (by simp), hi.cont ((h.cont_trace.algebraMap R).congr fun g => (ht g).symm),
    fun g hg => hl g (mem_levelKer D hg)⟩, hl⟩

theorem irreducibleAndUnique_of_trace_eq_one (hσ : ρ.trace D.σK = 1) : IrreducibleAndUniqueUpToConjugacy Y ρ where
  irreducible_seed := h.irreducibleAt_seed hY
  irreducible_𝔓 := h.irreducibleAt_𝔓 hY ⊤ _ (fun _ _ h => h) (exists_act D)
  exists_rep R _ _ _ hi := by
    obtain ⟨r, hr⟩ := hi.exists_of_map (isUnit_two Y) (σ := D.σK)
      (fun g => by rw [Det.trace, h.level g (D.σK * D.σK) (N_le_levelKer D D.σ_sq), Det.trace]) hσ
    exact ⟨r, hr, (h.isRep hi hr).1, (h.isRep hi hr).2, fun r' hr' => Det.Irreducible.conj (hr ▸ hi) fun g => by
      rw [← Det.trace_of, ← hr', hr, Det.trace_of]⟩

theorem artinianLocalPoints_of_trace_eq_one (hσ : ρ.trace D.σK = 1) : ArtinianLocalPointsProperty Y ρ := by
  intro A κ _ _ _ _ _ π j hπ hj e
  have : IsLocalHom π := hπ.isLocalHom
  have : CharZero κ := (RingHom.charZero_iff hj).1 inferInstance
  have hi : (ρ.map (algebraMap Y.𝕋 A)).Irreducible := Det.irreducible_iff.2 (Det.irreducibleAt_map.2
    ((h.irreducibleAt_seed hY).mono le_rfl fun a ha => by_contra fun h0 => ha (.of_map π _ (by
      rw [← RingHom.comp_apply, e]; exact ((map_ne_zero_iff j hj).2 h0).isUnit))))
  obtain ⟨s, hs, -⟩ := (h.irreducibleAndUnique_of_trace_eq_one hY hσ).exists_rep A hi
  have le : D.K.toSubgroup ≤ D.kF.toSubgroup := D.K_le_kF
  let K := D.K.toSubgroup.subgroupOf D.kF.toSubgroup
  have : K.Normal := ⟨fun x hx g => D.conj_mem_K g.2.1 hx⟩
  let ι : K ≃* D.GK := Subgroup.subgroupOfEquivOfLe le
  have ht {s : MatRep D.GK (ZMod p) A} (hs : ρ.map (algebraMap Y.𝕋 A) = .of s) (g) :
    (s g).trace = algebraMap _ A (ρ.trace g) := by rw [← Det.trace_map, hs, Det.trace_of]
  have hi' : (Det.of (s.comp ι.toMonoidHom)).Irreducible := fun 𝔪 h𝔪 => by
    obtain ⟨e, -, he⟩ := hs ▸ hi 𝔪 h𝔪
    exact ⟨fun i => ι.symm (e i), fun _ => trivial, he⟩
  obtain ⟨r, r1, r2⟩ := Extend.exists_extension π K hπ hi' (fun g k => (ht hs (D.conjGaloisGroupK g g.2.1 (ι k))).trans (by
    rw [Det.trace, h.conj hY g.2]; exact (ht hs _).symm)) (Y.seed.map j) fun k => by
    rw [MonoidHom.comp_apply, ht hs, ← RingHom.comp_apply, e, RingHom.comp_apply, ← Det.trace_map, h.map_origin hY,
      Det.trace_of]
    exact (AddMonoidHom.map_trace j _).symm
  have hr : ρ.map (algebraMap Y.𝕋 A) = .of (MatRep.res r le) :=
    hs.trans (congrArg (·.comp ι.symm.toMonoidHom) r2.symm)
  rw [← r2] at hi'
  obtain ⟨r3, r4⟩ := h.isRep hi hr
  have hlK : D.levelKer D.pR ≤ D.K := Subgroup.topologicalClosure_minimal _ (sup_le D.N_le_K (ramKer_le _ _)) D.K.isClosed
  refine ⟨r, MonoidHom.ext r1, hr, fun r' h1 h2 => ?_, ⟨r3.p_mem, cont_of_res le r3.cont, fun g ⟨w, hw, hg⟩ =>
    r3.unr ⟨g, D.K1_le_K (D.K1_unram w ⟨hg, g.2.1⟩)⟩ ⟨w, hw, hg⟩⟩, fun x hx => r4 ⟨x, hlK hx⟩ hx, fun γ hγ hE => ?_⟩
  · exact Extend.unique π K hπ hi' (fun k => (ht h2 (ι k)).trans (ht hr (ι k)).symm) isUnit_one fun g => by
      rw [mul_one, one_mul, r1, ← h1]; rfl
  let rc : MatRep D.GkF (ZMod p) A := MatRep.conj r γ fun _ => conj_mem_kF D hγ
  have hd : (Det.of ((MatRep.dual r).comp K.subtype)).Irreducible := fun 𝔪 h𝔪 => by
    obtain ⟨e, -, he⟩ := hi' 𝔪 h𝔪
    refine ⟨fun i => (e i)⁻¹, fun _ => trivial, ?_⟩
    rw [← Matrix.det_transpose]
    convert he using 3
    ext i k
    simp only [Det.gram, Matrix.transpose_apply, Matrix.of_apply, Det.trace_of, MonoidHom.comp_apply, MatRep.dual_apply,
      Matrix.trace_transpose, ← map_inv, mul_inv_rev, inv_inv]
  have hd' := Det.Irreducible.map (ρ := .of (MatRep.dual r))
    (fun 𝔪 h𝔪 => let ⟨e, _, he⟩ := hd 𝔪 h𝔪; ⟨fun i => e i, fun _ => trivial, he⟩) π
  rw [Det.map_of] at hd'
  obtain ⟨P₀, hP₀, h0⟩ := hd'.conj (r' := rc.map π) fun g => by
    change (π.mapMatrix (r ⟨γ * g * γ⁻¹, conj_mem_kF D hγ g.2⟩)).trace = (π.mapMatrix (r g⁻¹)).trace
    obtain ⟨k, hk, ek⟩ := exists_mul_c D hγ hE
    rw [r1, r1, MatRep.map_apply, MatRep.map_apply, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace,
      ← trace_monomial D (r := Y.seed) (fun j g => (Y.ψ j g).1) (fun _ _ _ => rfl) (fun _ h => h.1) (g := g)
        (g' := ⟨_, conj_mem_kF D D.c_mem_F g.2⟩) rfl fun i hi => by simp [hY.ψ_c i g g.2 hi],
      ← Det.trace_of, ← Det.trace_of, eq_comm, Det.trace, ← Det.poly_conj _ _ (⟨k, hk⟩ : D.GkF)]
    exact congrArg (fun x => j ((Det.of Y.seed).trace x)) (Subtype.ext (by simp [ek, mul_assoc]))
  obtain ⟨P, hP, -, h1⟩ := Extend.unique π K hπ (r' := rc) hd (fun k => (ht hr (D.conjGaloisGroupK γ hγ (ι k))).trans (by
    rw [Det.trace, (h.familyAxisAndDeterminant_holds hY).conj_dual γ hγ hE]; exact (ht hr (ι k)⁻¹).symm)) hP₀ h0
  exact ⟨P, hP, fun g g' e => by rw [← h1]; exact congrArg (r · * P) (Subtype.ext e)⟩

theorem irreducibleAndUnique_of_slices (Z : Slices Y) : IrreducibleAndUniqueUpToConjugacy Y ρ := h.irreducibleAndUnique_of_trace_eq_one hY (h.trace_σ Z)
theorem artinianLocalPoints_of_slices (Z : Slices Y) : ArtinianLocalPointsProperty Y ρ := h.artinianLocalPoints_of_trace_eq_one hY (h.trace_σ Z)

end IsRho

end ArtinSoluble.R
