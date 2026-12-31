import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.SplitAbelianExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralCosetSpan
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Y.DihedralFillerTransport
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.hf hiding alpha_deRham not_dvd_card_residualInducedHom_range chi_ex harrisFields_conj_mem_inertia Dat fil_of gen_mul harrisFields_inv_mul_mem_iff harrisFields_intermediate_le_top₂ harrisFields_base_le_intermediate₂ harrisFields_inducing_le_top₂ harrisFields_gal_top_le_gal_base₂ harrisFields_exists_coset_perm₂ exists_harrisFields_sup harrisFields_rep_mem_gal₂ ind indA_mul indA_one ind_diag ind_diag_val residualInducedHom₂ residualInducedHom_range_finite residualInducedHom_range₂ ind_gen ind_hom ind_isInd ind_pol ind_pol_conj ind_rep ind_sep ind_tr ind_val WeightDataAtEll₂ placeRepresentatives_cov placeRepresentatives_inj placeRepresentatives_lT nbar_ex relIndex_local_of_isNonsplitIn inertia_mem_gal_top_of_isNonsplitIn pol_conj pow_mem ram_ex red_diag red_eq red_one theta_ex oddStep_reflTransGen_sup exists_wildCharacter_of_isNonsplitIn wild_of wt_ex θ_conj
open AutomorphyLifting.E AutomorphyLifting.E.HarrisInducedRep AutomorphyLifting.X AutomorphyLifting.X.AbelianExtensionSplitPrimes
variable {l : ℕ} [Fact l.Prime] {c c' : ℕ} {K X L M Mt L₂ : Fld} {σ : Fin c → G}

lemma affUp {L' : Fld} {σ' : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hσ : ∀ j, (σ' j)⁻¹ * σ j ∈ Gal Mt)
    {e : Fin c ≃ ZMod l × ZMod c'} {g u : G} (hu : u ∈ Gal Mt) {s b : ZMod l} {d : ZMod c'}
    (a : ActsAffinelyOnCosets M σ e g s b d) : ActsAffinelyOnCosets (M ⊔ L') σ' e (g * u) s b d := fun i j z => a i j (by
  have MM := Gal_anti (harrisFields_inducing_le_top h)
  have n : (σ j)⁻¹ * u⁻¹ * σ j ∈ Gal Mt := by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j))) _ (inv_mem hu)
  have := mul_mem (mul_mem (mul_mem (inv_mem (MM (hσ i))) (Gal_sup_le_left z)) (MM (hσ j))) (MM n)
  simpa [mul_assoc] using this)

lemma affOf (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
    {e : Fin c ≃ ZMod l × ZMod c'} {g : G} (hg : g ∈ Gal L) {s b : ZMod l} {d : ZMod c'}
    (ha : ActsAffinelyOnCosets M σ e g s b d) : TameTaylorWilesSystems.Aff e (red (ind h hθ) g) s b d := fun i j ne => ha i j (by
  by_contra z
  rw [red_val, ind_val h hθ hg] at ne
  simp only [indA, Matrix.of_apply, if_neg z, map_zero] at ne
  exact ne rfl)

structure DihedralFieldProperties (K X L M Mt L₂ : Fld) (σ : Fin c → G) (e : Fin c ≃ ZMod l × ZMod c') : Prop where
  twr : FieldTower₃ K L
  d1 : LinearlyDisjointFromGalois (kp K) (kp L) X
  d2 : LinearlyDisjointFromGalois K L X
  d3 : LinearlyDisjointFromGalois K Mt X
  har : HarrisFieldsEveryRank c L M Mt L₂ σ
  stp : Step 2 L L₂
  aff : ∀ g ∈ Gal L, ∃ s b d, (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets M σ e g s b d
  exists_reflection₂ : ∀ b d, ∃ g ∈ Gal L ⊓ Gal X, ActsAffinelyOnCosets M σ e g (-1) b d

lemma galOver_sup_harrisField (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (le : K ≤ L) (gX : GalOver (kp K) X) : GalOver (kp L) (X ⊔ Mt) :=
  ⟨((inf_le_left.trans h.le).trans (harrisFields_inducing_le_top h)).trans le_sup_right, fun g hg x hx =>
    mem_Gal_sup.2 ⟨gX.2 g (Gal_anti (hu.totally_real_subfield_mono le) hg) x (Gal_sup_le_left hx), h.nor g hg x (Gal_sup_le_right hx)⟩⟩

theorem dihedralFieldProperties_sup_of_disjoint {e : Fin c ≃ ZMod l × ZMod c'} (F : DihedralFieldProperties K X L M Mt L₂ σ e) {L' : Fld} (tw : FieldTower₃ L L')
    (fd : Fd L') (e1 : LinearlyDisjointFromGalois (kp L) (kp L') (X ⊔ Mt)) (e3 : LinearlyDisjointFromGalois L L' (X ⊔ Mt)) :
    ∃ σ' : Fin c → G, DihedralFieldProperties K X L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ' e ∧
      ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt := by
  have h := F.har
  have le' := hu.le_of_fieldTower₂ tw
  have hd := disj_mono e3 le_sup_right
  obtain ⟨σ', h', hσ⟩ := exists_harrisFieldsEveryRank_sup h fd le' hd
  refine ⟨σ', ⟨F.twr.trans tw, disj_trans F.d1 (disj_mono e1 le_sup_left),
    disj_trans F.d2 (disj_mono e3 le_sup_left), fun g hg => ?_, h', ?_, fun g hg => ?_, fun b d => ?_⟩, hσ⟩
  · obtain ⟨x, hx, m1⟩ := F.d3 g hg
    obtain ⟨y, hy, m2⟩ := e3 x (harrisFields_gal_top_le_gal_base h hx)
    refine ⟨y, mem_Gal_sup.2 ⟨by simpa using mul_mem hx (inv_mem (Gal_sup_le_right m2)), hy⟩, ?_⟩
    simpa [mul_assoc] using mul_mem (Gal_sup_le_left m2) m1
  · have := step_up F.stp h.fdL fd le_rfl le' fun g hg => by
      obtain ⟨x, hx, hm⟩ := hd g hg
      exact ⟨x, by rw [sup_eq_right.2 le']; exact hx, Gal_anti (harrisFields_intermediate_le_top h) hm⟩
    rwa [sup_eq_right.2 le'] at this
  · obtain ⟨s, b, d, hs, a⟩ := F.aff g (Gal_anti le' hg)
    exact ⟨s, b, d, hs, by simpa using affUp h (fun j => (hσ j).2) (one_mem _) a⟩
  · obtain ⟨g, hg, a⟩ := F.exists_reflection₂ b d
    obtain ⟨y, hy, m⟩ := e3 g hg.1
    refine ⟨y, ⟨hy, by simpa using mul_mem (Subgroup.mem_inf.1 hg).2 (inv_mem (Gal_sup_le_left m))⟩, ?_⟩
    simpa using affUp h (fun j => (hσ j).2) (inv_mem (Gal_sup_le_right m)) a

lemma mem_gal_harrisField_iff (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {g : G} (hg : g ∈ Gal L₂) : g ∈ Gal Mt ↔ g ∈ Gal M := by
  rw [h.cap]; exact ⟨fun h => (Subgroup.mem_inf.1 h).1, fun h => Subgroup.mem_inf.2 ⟨h, hg⟩⟩

lemma fdTwo (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : Fd L₂ :=
  h.two.elim (fun ⟨e, _⟩ => e ▸ h.fdL) (fun ⟨s, _⟩ => s.2.1)

theorem harrisFields_change_base (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : HarrisFieldsEveryRank c L₂ Mt Mt L₂ σ := by
  refine ⟨h.pos, fdTwo h, harrisFields_fd_top h, harrisFields_intermediate_le_top h, .inl ⟨rfl, rfl⟩, h.twr,
    (inf_eq_left.2 (Gal_anti (harrisFields_intermediate_le_top h))).symm, h.mem, h.real, fun g hg => ?_,
    fun g hg => h.nor g (Gal_anti (hu.totally_real_subfield_mono (harrisFields_base_le_intermediate h)) hg), h.comm⟩
  have m2 : ∀ j, (σ j)⁻¹ * g ∈ Gal L₂ := fun j => mul_mem (inv_mem (h.mem j).1) hg
  obtain ⟨j, hj, hu⟩ := h.rep g (Gal_anti (harrisFields_base_le_intermediate h) hg)
  exact ⟨j, (mem_gal_harrisField_iff h (m2 j)).2 hj, fun j' hj' => hu j' ((mem_gal_harrisField_iff h (m2 j')).1 hj')⟩

theorem indTwo (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
    (hW : TensorProductLifting.IsInd L M σ θ W) : TensorProductLifting.IsInd L₂ Mt σ θ W := by
  intro g hg i j
  rw [hW g (Gal_anti (harrisFields_base_le_intermediate h) hg) i j]
  have : (σ i)⁻¹ * g * σ j ∈ Gal L₂ := mul_mem (mul_mem (inv_mem (h.mem i).1) hg) (h.mem j).1
  exact if_congr (mem_gal_harrisField_iff h this).symm rfl rfl

theorem datTwo {e : ℕ} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {θ : G → (Ol l)ˣ}
    (d : Dat e K T ψ ∅ L M Mt L₂ σ θ) : Dat e K T ψ ∅ L₂ Mt Mt L₂ σ θ := by
  have h := d.har
  have le := harrisFields_base_le_intermediate h
  have MM := Gal_anti (harrisFields_inducing_le_top h)
  refine ⟨harrisFields_change_base h, d.le.trans le, fun P hP hl g hg => d.ell P hP hl (hu.loc_anti le P hg),
    fun P hP n g hg => d.out P hP n ⟨hg.1, Gal_anti le hg.2⟩, hu.isRep_mono MM d.rep,
    fun s hs sn g hg => d.pol s (Gal_anti (hu.totally_real_subfield_mono (harrisFields_inducing_le_top h)) hs)
      (fun z => sn (hu.cm_key h.fdM (harrisFields_fd_top h) (harrisFields_inducing_le_top h) ⟨hs, z⟩)) g (MM hg),
    fun P hP => hP.elim, fun t ht s hs => ?_⟩
  obtain ⟨π, hπ⟩ := d.lT t ht s hs
  exact ⟨π, fun j g hg => hπ j g ⟨hg.1, Gal_anti le hg.2⟩⟩

theorem filTwo [NumberField M] [NumberField Mt] (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {ι : Ql l ≃+* ℂ} {e : ℕ} {w : LocalLiftingRing.HodgeTateWeightFamily l}
    {θ : G → (Ol l)ˣ} {W W' : Rep c (Ol l)} {χ χt} (f : AuxiliaryInducedCharacterData L M Mt L₂ σ ι e w ∅ θ W χ)
    (f' : AuxiliaryInducedCharacterData L₂ Mt Mt L₂ σ ι e w ∅ θ W' χt) : AuxiliaryInducedCharacterData L₂ Mt Mt L₂ σ ι e w ∅ θ W χt := by
  have le := harrisFields_base_le_intermediate h
  have LL := Gal_anti le
  have f2 := (fdTwo h).1.fd
  have iso : ∀ P, AutomorphyLiftingStatement.Iso (loc L₂ P) (gen W) (gen W) := fun P => ⟨1, fun g _ => by simp⟩
  exact ⟨f'.conjSelfDual₂, f'.att, indTwo h f.ind, hu.isRep_mono LL f.rep,
    fun s hs sn g hg => f.pol s (Gal_anti (hu.totally_real_subfield_mono le) hs)
      (fun z => sn (hu.cm_key h.fdL (fdTwo h) le ⟨hs, z⟩)) g (LL hg),
    f'.polM, f'.inf, f'.auxiliary_property, fun P hP n => ⟨(f'.out P hP n).1, (f'.out P hP n).2.1,
      fun hl g hg => (f.out P hP n).2.2 hl g ⟨hg.1, LL hg.2⟩⟩, fun P hP => hP.elim,
    fun P hP hl => ⟨(f'.ell P hP hl).1,
      PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) f2 (hu.loc_anti le P) (iso P) (f.ell P hP hl).2.1,
      PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) f2 (hu.loc_anti le P) (iso P) (f.ell P hP hl).2.2⟩⟩

lemma trTwo (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
    (htr : ∀ x ∈ Gal L, ∃ y ∈ Gal Mt, y⁻¹ * x ∈ Gal X) (i j : Fin c) :
    ∃ g ∈ Gal L₂ ⊓ Gal X, (red (ind h hθ) g).val j i ≠ 0 ∧
      ∀ j', j' ≠ j → (red (ind h hθ) g).val j' i = 0 := by
  have MtM := Gal_anti (harrisFields_inducing_le_top h)
  have norL : ∀ a ∈ Gal L, ∀ x ∈ Gal Mt, a * x * a⁻¹ ∈ Gal Mt := fun a ha x hx =>
    h.nor a (Gal_anti (inf_le_left : kp L ≤ L) ha) x hx
  obtain ⟨y, hy, hyc⟩ := htr (σ j * (σ i)⁻¹) (mul_mem (harrisFields_rep_mem_gal h j) (inv_mem (harrisFields_rep_mem_gal h i)))
  set g := y⁻¹ * (σ j * (σ i)⁻¹)
  have g2 : g ∈ Gal L₂ := mul_mem (inv_mem (Gal_anti (harrisFields_intermediate_le_top h) hy)) (mul_mem (h.mem j).1 (inv_mem (h.mem i).1))
  have gL : g ∈ Gal L := Gal_anti (harrisFields_base_le_intermediate h) g2
  have e : (σ j)⁻¹ * g * σ i = (σ j)⁻¹ * y⁻¹ * (σ j)⁻¹⁻¹ := by simp only [g]; group
  have m : (σ j)⁻¹ * g * σ i ∈ Gal M := e ▸ MtM (norL _ (inv_mem (harrisFields_rep_mem_gal h j)) _ (inv_mem hy))
  refine ⟨g, ⟨g2, hyc⟩, ?_, fun j' ne => ?_⟩
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply, if_pos m]
    exact res_unit _
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply]
    rw [if_neg, map_zero]
    intro z
    exact ne ((harrisFields_inv_mul_mem_gal_iff h j' j).1 (by
      have e' : (σ j')⁻¹ * σ j = ((σ j')⁻¹ * g * σ i) * ((σ j)⁻¹ * g * σ i)⁻¹ := by group
      rw [e']; exact mul_mem z (inv_mem m)))

theorem sepUp (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {L' Nb : Fld}
    {σ' : Fin c → G} (h' : HarrisFieldsEveryRank c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ') (hθ' : IsHom (Gal (M ⊔ L')) θ)
    (hσ : ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt) {P : Ideal Zb} (hlP : (l : Zb) ∉ P)
    (hw : Wild L M Mt L₂ σ θ P) (pX : Ine P ≤ Gal X)
    (nb : ∀ x ∈ Gal Nb, x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1)
    (dj : LinearlyDisjointFromGalois L L' (X ⊔ Nb)) (i j : Fin c) (ij : i ≠ j) : ∃ y ∈ Gal (Mt ⊔ L') ⊓ Gal X,
      (red (ind h' hθ') y).val i i ≠ (red (ind h' hθ') y).val j j := by
  have MM := Gal_anti (harrisFields_inducing_le_top h)
  have σk : ∀ j, σ j ∈ Gal (kp L) := fun j => Gal_anti (inf_le_left : kp L ≤ L) (harrisFields_rep_mem_gal h j)
  have cj : ∀ j, ∀ x ∈ Gal Mt, (σ j)⁻¹ * x * σ j ∈ Gal M := fun j x hx =>
    MM (by simpa using h.nor _ (inv_mem (σk j)) x hx)
  obtain ⟨x, hx, ne⟩ := ind_sep h hθ hlP hw i j ij
  obtain ⟨y, hy, u⟩ := dj x (harrisFields_gal_top_le_gal_base h hx.2)
  obtain ⟨u1, u2⟩ := nb _ (Gal_sup_le_right u)
  have yM : y ∈ Gal Mt := by simpa using mul_mem (Subgroup.mem_inf.1 hx).2 (inv_mem u1)
  have yX : y ∈ Gal X := by simpa using mul_mem (pX hx.1) (inv_mem (Gal_sup_le_left u))
  have y' : y ∈ Gal (Mt ⊔ L') := mem_Gal_sup.2 ⟨yM, hy⟩
  have key : ∀ a, (red (ind h' hθ') y).val a a = (red (ind h hθ) x).val a a := fun a => by
    rw [red_val, red_val, ind_diag_val h' hθ' y', ind_diag_val h hθ hx.2, if_pos rfl, if_pos rfl,
      show (σ' a)⁻¹ * y * σ' a = ((σ' a)⁻¹ * σ a) * ((σ a)⁻¹ * y * σ a) * ((σ' a)⁻¹ * σ a)⁻¹ by group,
      θ_conj h hθ (MM (hσ a).2) (cj a y yM),
      show (σ a)⁻¹ * x * σ a = ((σ a)⁻¹ * y * σ a) * ((σ a)⁻¹ * (y⁻¹ * x) * σ a) by group,
      hθ _ (cj a y yM) _ (cj a _ u1), Units.val_mul, map_mul]
    have : IsLocalRing.residue (Ol l) (θ ((σ a)⁻¹ * (y⁻¹ * x) * σ a) : Ol l) = 1 :=
      congrArg Units.val (u2 _ (σk a))
    rw [this, mul_one]
  exact ⟨y, ⟨y', yX⟩, by rw [key, key]; exact ne⟩

theorem irreducible_and_dihedral_ind {e : Fin c ≃ ZMod l × ZMod c'} (F : DihedralFieldProperties K X L M Mt L₂ σ e) (nd : ¬ l ∣ c')
    {θ : G → (Ol l)ˣ} (hr : IsRep (Gal M) (c1 θ))
    (sep : ∀ i j, i ≠ j → ∃ y ∈ Gal Mt ⊓ Gal X,
      (red (ind F.har (c1_hom hr)) y).val i i ≠ (red (ind F.har (c1_hom hr)) y).val j j) :
    Irr (Gal L₂ ⊓ Gal X) (red (ind F.har (c1_hom hr))) ∧
      IsDihedralMonomial (Gal L) (Gal L ⊓ Gal X) (red (ind F.har (c1_hom hr))) := by
  have h := F.har
  have hθ := c1_hom hr
  have dg : ∀ x ∈ Gal Mt, ∀ i j, i ≠ j → (red (ind h hθ) x).val i j = 0 := fun x hx i j ij => by
    rw [red_val, ind_diag_val h hθ hx, if_neg ij, map_zero]
  refine ⟨irr_sep (Gal Mt ⊓ Gal X : Subgroup G) (fun x hx => ⟨Gal_anti (harrisFields_intermediate_le_top h) hx.1, hx.2⟩)
    (fun x hx => dg x hx.1) sep (trTwo h hθ fun x hx => F.d3 x (Gal_anti (hu.le_of_fieldTower₂ F.twr) hx)),
    c', e, nd, TensorProductLifting.fin_img h.fdL.1.fd (ind_rep h hθ (c1_cont hr)), fun g hg => ?_, fun b d => ?_, fun i j ij => ?_⟩
  · obtain ⟨s, b, d, hs, a⟩ := F.aff g hg
    exact ⟨s, b, d, hs, affOf h hθ hg a⟩
  · obtain ⟨g, hg, a⟩ := F.exists_reflection₂ b d
    exact ⟨g, hg, affOf h hθ hg.1 a⟩
  · obtain ⟨y, hy, ne⟩ := sep i j ij
    refine ⟨y, ⟨harrisFields_gal_top_le_gal_base h hy.1, hy.2⟩, fun a b nz => ?_, ne⟩
    have ab : a = b := by
      by_contra z
      exact nz (dg y hy.1 a b z)
    subst ab; simp
end AutomorphyLifting.Y.DihedralFillerTransport
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Y.DihedralFillerTransport
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.hf hiding alpha_deRham not_dvd_card_residualInducedHom_range chi_ex harrisFields_conj_mem_inertia Dat fil_of gen_mul harrisFields_inv_mul_mem_iff harrisFields_intermediate_le_top₂ harrisFields_base_le_intermediate₂ harrisFields_inducing_le_top₂ harrisFields_gal_top_le_gal_base₂ harrisFields_exists_coset_perm₂ exists_harrisFields_sup harrisFields_rep_mem_gal₂ ind indA_mul indA_one ind_diag ind_diag_val residualInducedHom₂ residualInducedHom_range_finite residualInducedHom_range₂ ind_gen ind_hom ind_isInd ind_pol ind_pol_conj ind_rep ind_sep ind_tr ind_val WeightDataAtEll₂ placeRepresentatives_cov placeRepresentatives_inj placeRepresentatives_lT nbar_ex relIndex_local_of_isNonsplitIn inertia_mem_gal_top_of_isNonsplitIn pol_conj pow_mem ram_ex red_diag red_eq red_one theta_ex oddStep_reflTransGen_sup exists_wildCharacter_of_isNonsplitIn wild_of wt_ex θ_conj
open AutomorphyLifting.E AutomorphyLifting.E.HarrisInducedRep AutomorphyLifting.X AutomorphyLifting.X.AbelianExtensionSplitPrimes

theorem first {l : ℕ} [Fact l.Prime] {c c' : ℕ} {K X L M Mt L₂ : Fld} {σ : Fin c → G}
    {e : Fin c ≃ ZMod l × ZMod c'} (hFl : PolarisedDeformation.K.Fl) (F : DihedralFieldProperties K X L M Mt L₂ σ e) (fX : FiniteDimensional ℚ X)
    (gX : GalOver (kp K) X) {D : Set (Ideal Zb)} (hD : IsSplitPlaceSetAwayFromEll l K D) (ns : ∀ P ∈ D, IsNonsplitIn L M L₂ σ P)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal Mt) {B : Finset ℕ}
    (hB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal L ≤ Gal Mt) :
    ∃ (L M Mt L₂ : Fld) (σ : Fin c → G), DihedralFieldProperties K X L M Mt L₂ σ e ∧ (∀ P ∈ D, IsNonsplitIn L M L₂ σ P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal Mt) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal Mt := by
  have h := F.har
  have le := hu.le_of_fieldTower₂ F.twr
  have fL := h.fdL.1.fd
  have fMt := (harrisFields_fd_top h).1.fd
  have kk : Gal (kp L) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le)
  obtain ⟨BD, hBD⟩ := hD.fin
  let B' := B ∪ BD ∪ {l}
  let N : Ideal Zb → Fld := fun P => if (l : Zb) ∈ P ∨ P ∈ D then L else Mt
  obtain ⟨L', a1, a2, a3, a4, a5⟩ := exists_disjoint_field_with_local_groups hFl h.fdL (X := X ⊔ Mt) inferInstance (galOver_sup_harrisField h le gX) B' N
    (fun P => by
      have : N P = L ∨ N P = Mt := by simp only [N]; split_ifs <;> simp
      rcases this with q | q <;> rw [q] <;> assumption)
    (fun P g hg x => by
      simp only [N]; split_ifs
      exacts [conj_mem_gal_of_cm₃ h.fdL.1 hg, h.nor g hg x])
    (fun P g hg => by
      have : (l : Zb) ∈ g • P ↔ (l : Zb) ∈ P :=
        ⟨Same.nat (Same.symm ⟨g, hg, rfl⟩), Same.nat ⟨g, hg, rfl⟩⟩
      have z : g • P ∈ D ↔ P ∈ D :=
        ⟨fun q => by simpa using hD.inv _ q _ (inv_mem (kk hg)), fun q => hD.inv _ q _ (kk hg)⟩
      simp only [N, this, z])
  have le' := hu.le_of_fieldTower₂ a1
  have spl : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ P ∈ D) → loc L P ≤ Gal L' := fun P hP q x hx => by
    refine ((a5 P hP (fun o => ?_) x).2 ⟨hx, ?_⟩).2
    · rcases q with q | q
      · exact o l (by simp [B']) Fact.out q
      · exact hBD P q fun p r => o p (by simp [B', r])
    · simp only [N, if_pos q]; exact hx.2
  obtain ⟨σ', F', hσ⟩ := dihedralFieldProperties_sup_of_disjoint F a1 a2 a3 a4
  refine ⟨L', _, _, _, σ', F', fun P hP => ⟨fun g hg => mem_Gal_sup.2 ⟨(ns P hP).1 (hu.loc_anti le' P hg), hg.2⟩,
    fun j => ?_⟩, fun P hP hl g hg => mem_Gal_sup.2 ⟨ell P hP hl hg,
      spl P hP (.inl hl) ⟨hg.1, harrisFields_gal_top_le_gal_base h (ell P hP hl hg)⟩⟩, fun P hP n g hg => mem_Gal_sup.2 ⟨?_, hg.2⟩⟩
  · obtain ⟨g, hg, m⟩ := (ns P hP).2 j
    have s := spl P (hD.max P hP) (.inr hP) hg
    refine ⟨g, ⟨hg.1, s⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem (hσ j).1) s⟩⟩
    simpa [mul_assoc] using mul_mem (Gal_anti (harrisFields_inducing_le_top h) (hσ j).2) m
  · by_cases hl : (l : Zb) ∈ P
    · exact ell P hP hl (mem_local_of_mem_inertia₂ hg.1 (Gal_anti (le.trans le') hg.2))
    by_cases o : Off B' P
    · exact hB P hP (fun p q => o p (by simp [B', q])) ⟨hg.1, Gal_anti le' hg.2⟩
    · have := ((a5 P hP o g).1 (mem_local_of_mem_inertia₂ hg.1 hg.2)).2
      simpa only [N, if_neg (not_or.2 ⟨hl, n⟩)] using this

theorem _root_.AutomorphyLifting.Y.fillD_of_dihedralCyclicFields (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) (hF : AutomorphyLifting.Y.DihedralCyclicFields) : AutomorphyLifting.Y.ExistsDihedralAuxiliaryCharacter := by
  intro l c c' e _ b₀ K X ι T w v ψ l2 hc ok nd hK fX gX rT cov sT wt hψ
  obtain ⟨D, L₀, M₀, Mt₀, L₂₀, σ₀, hD, nD, t0, d1, d2, d3, h₀, s0, aD, ell0, ⟨B, -, hB⟩, E, aff, exists_reflection₂⟩ :=
    hF l c c' K X l2 hc nd hK fX gX
  obtain ⟨L, M, Mt, L₂, σ, F, ns, ellK, out⟩ := first hFl ⟨t0, d1, d2, d3, h₀, s0, aff, exists_reflection₂⟩ fX gX hD
    (fun P hP => ⟨fun g hg => (aD P hP).2.2.1 (hu.loc_anti (hu.le_of_fieldTower₂ t0) P hg), (aD P hP).2.2.2⟩) ell0 hB
  have h := F.har
  have le := hu.le_of_fieldTower₂ F.twr
  have ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt := fun P hP hl g hg =>
    ellK P hP hl (hu.loc_anti le P hg)
  have h0 : IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  have dz : Disjoint D ∅ := Set.disjoint_empty _
  have hp : ∀ P ∈ D, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime c := fun P hP => by
    have := hD.max P hP
    obtain ⟨p, pp, pP⟩ := exists_prime_under P
    refine ⟨p, pp, pP, (Nat.Prime.coprime_iff_not_dvd pp).2 fun q => (aD P hP).1 ?_⟩
    obtain ⟨k, q⟩ := q
    rw [q, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ pP
  have I : ∀ b, WeightDataAtEll e K T (ψ b) (v b) (w b) := fun b =>
    ⟨hK, cov, fun t ht j => ⟨(hψ b t ht j).1, (hψ b t ht j).2.1, (hψ b t ht j).2.2.1⟩, wt b, ok b⟩
  obtain ⟨θ, d, -, uZ, rq⟩ := theta_ex e h hK le hD h0 dz rT cov sT hψ ell out ns hp
  have fMt := (harrisFields_fd_top h).1.fd
  obtain ⟨L', Nb, tw', fd', e1, e2, nb, k1, k2, -, k3, k4⟩ := killZ hFl hLo ι b₀ I d hD h0 dz
    (fun P hP => hP.elim) uZ rq (X := X ⊔ Mt) inferInstance (galOver_sup_harrisField h le gX)
  have le' := hu.le_of_fieldTower₂ tw'
  obtain ⟨σ', F', hσ⟩ := dihedralFieldProperties_sup_of_disjoint F tw' fd' e1 (disj_mono e2 le_sup_left)
  have h' := F'.har
  have lT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t := fun t ht =>
    ⟨rT.1 t ht, (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)⟩
  have d' := fun b => dat_sup_empty_everyRank h' le' hσ k2 lT (d b)
  have nM := hu.nf h'.fdM
  have nMt := hu.nf (harrisFields_fd_top h')
  choose χ hχ using fun b => exists_auxiliaryInducedCharacterData hLo (I b) (d' b) h0 ι fun P hP _ => k4 b P hP
  choose χt hχt using fun b => exists_auxiliaryInducedCharacterData hLo (I b) (datTwo (d' b)) h0 ι fun P hP _ hl g hg =>
    k4 b P hP hl g ⟨hg.1, Gal_anti (harrisFields_inducing_le_top h') hg.2⟩
  refine ⟨L', M ⊔ L', Mt ⊔ L', L₂ ⊔ L', nM, nMt, σ', θ, fun b => ind (d' b).har (c1_hom (d' b).rep), χ, χt,
    F'.twr, F'.d1, F'.d2, F'.d3, h', F'.stp, harrisFields_change_base h',
    fun hb P hP hl g hg => k1 P hP hl hb ⟨hg.1, harrisFields_gal_top_le_gal_base h (ellK P hP hl hg)⟩,
    fun hb P hP hl b g hg => red_one _ _ ((d' true).ell P hP hl hg) fun j =>
      (nb b g (k3 P hP hl hb hg)).2 _ (Gal_anti (inf_le_left.trans le') (hσ j).1),
    fun g hg => red_eq _ _ _ rq hg, fun b => ?_⟩
  obtain ⟨P₀, hP₀⟩ := nD
  have idh := irreducible_and_dihedral_ind F' nd (d' b).rep (sepUp h (c1_hom (d b).rep) h' _ hσ (hD.ne P₀ hP₀) ((d b).wild P₀ hP₀)
    (fun x hx => Gal_sup_le_right ((aD P₀ hP₀).2.1 (Ine_le_Dec P₀ hx))) (nb b)
    (disj_mono e2 (sup_le_sup_right le_sup_left _)))
  refine ⟨hχ b, filTwo h' (hχ b) (hχt b), idh.1, idh.2, fun P hP s hs => ?_⟩
  obtain ⟨π, hπ⟩ := (d' b).lT P hP s hs
  exact ⟨fun j x => θ b ((σ' j)⁻¹ * x * σ' j), π, fun g hg => ind_diag _ _ ((d' b).ell _
    (WeilDeligneTheory.A.max_smul (lT P hP).1 s) (Same.nat ⟨s, hs, rfl⟩ (lT P hP).2) hg), hπ⟩

end AutomorphyLifting.Y.DihedralFillerTransport

end
end
