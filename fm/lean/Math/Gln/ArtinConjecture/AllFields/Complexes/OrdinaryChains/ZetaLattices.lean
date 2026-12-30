import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology
namespace ArtinAllFields.Cx.Tr
open Ch Lc
variable {p N : ℕ} {K : Type} [Field K] [NumberField K] (X : Side p K) {S T : Set (Pl K)} {y : Mat K N N} {g a b : GA K N} {U : Subgroup (GA K N)}

def Rel (S : Set (Pl K)) (y : Mat K N N) (g : GA K N) : Prop := idem S • y = idem S • g.val

def off (S : Set (Pl K)) (U : Subgroup (GA K N)) : Subgroup (GA K N) := U.comap (part Sᶜ)

theorem mem_off : a ∈ off S U ↔ part Sᶜ a ∈ U := Iff.rfl
theorem isOpen_off (h : IsLevelSubgroup p U) : IsOpen (off S U : Set (GA K N)) := h.isOpen.preimage (continuous_part _)

@[scoped simp] theorem part_mix : part S (mix S (a, b)) = part S a := ga_ext fun v => by by_cases v ∈ S <;> simp [*]
@[scoped simp] theorem part_mix' : part Sᶜ (mix S (a, b)) = part Sᶜ b := ga_ext fun v => by by_cases v ∈ S <;> simp [*]

theorem eq_iff (S : Set (Pl K)) : a = b ↔ part S a = part S b ∧ part Sᶜ a = part Sᶜ b :=
  ⟨by simp +contextual, fun h => by rw [← part_mul_compl S a, h.1, h.2, part_mul_compl]⟩

theorem part_mem_off (le : T ⊆ S) : part T a ∈ off S U := by simp [mem_off, part_part, (disjoint_compl_left.mono_right le).inter_eq]

theorem Rel.mul (h : Rel S y g) (a : GA K N) : Rel S (y * a.val) (g * a) := by rw [Rel, ← smul_mul_assoc, h, smul_mul_assoc]; rfl
theorem Rel.left (h : Rel S y g) (a : GA K N) : Rel S (a.val * y) (a * g) := by rw [Rel, ← mul_smul_comm, h, mul_smul_comm]; rfl
theorem Rel.mv (h : Rel S y g) (γ) : Rel S (X.mvMat γ y) (X.emb γ.2 * g * (X.emb γ.1)⁻¹) := (h.left _).mul _
theorem Rel.congr (h : Rel S y g) (e : part S g = part S a) : Rel S y a := h.trans (part_eq_iff.1 e)

theorem Rel.map (h : Rel S y g) {v} (hv : v ∈ S) : y.map (ev v) = g.val.map (ev v) := by
  simpa only [map_idem_smul, hv, if_true] using congrArg (Matrix.map · (ev v)) h

theorem Rel.invOn (h : Rel S y g) : y ∈ invOn N S := fun v hv => by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h.map hv]; exact (isUnits_det_units (evG v g)).ne_zero

open scoped RestrictedProduct in
theorem exists_extend (fin : S.Finite) {Z : Type} [TopologicalSpace Z] (f : Z → ∀ v : Pl K, v.adicCompletion K) (c : ∀ v, Continuous (f · v))
    (one : ∀ z, ∀ v ∉ S, f z v = 1) : ∃ F : Z → Af K, Continuous F ∧ ∀ z v, ev v (F z) = f z v := by
  have le : Filter.cofinite ≤ Filter.principal Sᶜ := by simpa
  let G (z : Z) : Πʳ v : Pl K, [v.adicCompletion K, v.adicCompletionIntegers K]_[.principal Sᶜ] :=
    ⟨f z, Filter.eventually_principal.2 fun v hv => by rw [one z v hv]; exact one_mem _⟩
  have : Continuous G := RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi c)
  exact ⟨fun z => RestrictedProduct.inclusion _ _ le (G z), (RestrictedProduct.continuous_inclusion le).comp this, fun _ _ => rfl⟩

theorem isOpen_invOn (fin : S.Finite) : IsOpen (invOn N S) := by
  simp only [invOn, Set.setOf_forall]
  exact fin.isOpen_biInter fun v _ => isOpen_ne_fun ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_id.matrix_det) continuous_const

theorem exists_lift (fin : S.Finite) : ∃ L : invOn N S → GA K N, Continuous L ∧ ∀ y, Rel S y.1 (L y) := by
  let m (y : invOn N S) : Mat K N N := idem S • y.1 + idem Sᶜ • 1
  have cm : Continuous m := (continuous_subtype_val.const_smul (idem S)).add continuous_const
  have e (y v) : ev v (m y).det = if v ∈ S then ev v y.1.det else 1 := by
    simp only [RingHom.map_det, m, _root_.map_add]
    by_cases v ∈ S <;> simp [map_idem_smul, *]
  have ne (y v) : ev v (m y).det ≠ 0 := by rw [e]; split_ifs with h; exacts [y.2 v h, one_ne_zero]
  obtain ⟨δ, c, hδ⟩ := exists_extend fin (fun y v => (ev v (m y).det)⁻¹)
    (fun v => ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp cm.matrix_det).inv₀ (ne · v)) (by simp +contextual [e])
  have inv (y) : δ y * (m y).det = 1 := ArtinSoluble.Z.K.Ad.ev_ext fun v => by simp [hδ, ne]
  exact ⟨fun y => ⟨m y, δ y • (m y).adjugate, by simp [mul_adjugate, smul_smul, inv], by simp [adjugate_mul, smul_smul, inv]⟩,
    Units.continuous_iff.2 ⟨cm, c.smul cm.matrix_adjugate⟩, fun y => by simp [Rel, m, smul_smul, idem_mul]⟩

theorem isSch_of {V : Type} [AddCommGroup V] (fin : S.Finite) {H : Mat K N N → V} {F : GA K N × Mat K N N → V} (s : IsLocallyConstant F)
    (e : ∀ y g, Rel S y g → H y = F (g, y)) {C C'} (c : IsCompact C) (c' : IsCompact C')
    (su : ∀ y, H y ≠ 0 → ∃ g ∈ C, Rel S y g ∧ idem Sᶜ • y ∈ C') : IsSch (invOn N S) H := by
  let D := (fun x : GA K N × Mat K N N => idem S • x.1.val + idem Sᶜ • x.2) '' C ×ˢ C'
  have cD : IsCompact D := (c.prod c').image ((Units.continuous_val.fst'.const_smul (idem S)).add (continuous_snd.const_smul (idem Sᶜ)))
  have le : D ⊆ invOn N S := by rintro _ ⟨x, -, rfl⟩; exact Rel.invOn (g := x.1) (by simp [Rel, smul_smul, idem_mul])
  have sD : Function.support H ⊆ D := fun y n => by
    obtain ⟨g, hg, r, m⟩ := su y n
    exact ⟨(g, _), ⟨hg, m⟩, by dsimp only; rw [← r, smul_smul, idem_sq, ← add_smul, idem_add_compl, one_smul]⟩
  have z := Function.support_subset_iff'.1 sD
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro cD z, sD.trans le⟩
  by_cases hy : y ∈ D
  · obtain ⟨L, cL, r⟩ := exists_lift (N := N) fin
    have := (s.comp_continuous (cL.prodMk continuous_subtype_val)).eventually_eq ⟨y, le hy⟩
    rw [← (isOpen_invOn fin).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, le hy⟩]
    exact this.mono fun x h => (e _ _ (r x)).trans (h.trans (e _ _ (r _)).symm)
  · filter_upwards [cD.isClosed.compl_mem_nhds hy] with x hx using (z x hx).trans (z y hy).symm

theorem Rel.zetaLattice_eq_smul (h : Rel S y g) (j a) : X.zetaLattice S U j (a, y) = mix S (g⁻¹ * X.emb j.g, a) • (U : Set (GA K N)) := by
  refine Set.ext fun x => exists_congr fun u => and_congr_right' ?_
  dsimp only
  rw [h.mul x, ← part_eq_iff, smul_eq_mul, eq_comm (b := x), eq_iff S (a := x)]
  simp [mul_assoc, eq_inv_mul_iff_mul_eq]

theorem Rel.zlat_mv_eq_latAct (h : Rel S y g) (γ j a) : X.zetaLattice S U (γ.2 • j) (X.mv γ (a, y)) = X.latAct γ.1 (X.zetaLattice S U j (a, y)) := by
  change _ = X.emb γ.1 • X.zetaLattice S U j (a, y)
  rw [Side.mv, (h.mv X γ).zetaLattice_eq_smul, h.zetaLattice_eq_smul, smul_smul, show (γ.2 • j).g = γ.2 * j.g from rfl]
  congr 1
  rw [eq_iff S]; simp [mul_assoc]

theorem Rel.zetaLattice_eq_iff {y₀ g₀} (h₀ : Rel S y₀ g₀) (h : Rel S y g) (lv : IsLevelSubgroup p U) (j a₀ a) : X.zetaLattice S U j (a₀, y₀) = X.zetaLattice S U j (a, y) ↔
    part S ((X.emb j.g)⁻¹ * (g₀ * g⁻¹) * X.emb j.g) ∈ U ∧ a₀⁻¹ * a ∈ off S U := by
  have mem (u) : u ∈ U ↔ part S u ∈ U ∧ part Sᶜ u ∈ U := ⟨fun m => ⟨lv.part _ _ m, lv.part _ _ m⟩, fun m => part_mul_compl S u ▸ U.mul_mem m.1 m.2⟩
  rw [h.zetaLattice_eq_smul, h₀.zetaLattice_eq_smul, leftCoset_eq_iff, mem]
  simp [mem_off, mul_assoc]

variable (S U) in
def fix (s : List (SubspaceFlagVertex K N)) : Subgroup (GA K N) := ⨅ j ∈ s, U.comap ((part S).comp (MulAut.conj (X.emb j.g)).symm.toMonoidHom)

theorem mem_fix {s} : g ∈ fix X S U s ↔ ∀ j ∈ s, part S ((X.emb j.g)⁻¹ * g * X.emb j.g) ∈ U := by simp [fix, Subgroup.mem_iInf]

theorem isOpen_fix (lv : IsLevelSubgroup p U) (s) : IsOpen (fix X S U s : Set (GA K N)) := by
  convert s.finite_toSet.isOpen_biInter fun j _ =>
    lv.isOpen.preimage ((continuous_part S).comp ((continuous_const_mul (X.emb j.g)⁻¹).mul_const (X.emb j.g))) using 1
  ext; simp [mem_fix]

theorem Rel.map_zetaLattice_eq_iff {y₀ g₀} (h₀ : Rel S y₀ g₀) (h : Rel S y g) (lv : IsLevelSubgroup p U) {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) (a₀ a) :
    s.map (X.zetaLattice S U · (a₀, y₀)) = s.map (X.zetaLattice S U · (a, y)) ↔ g₀ * g⁻¹ ∈ fix X S U s ∧ a₀⁻¹ * a ∈ off S U := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s ne
  simp only [List.map_inj_left, h₀.zetaLattice_eq_iff X h lv, mem_fix]
  exact ⟨fun e => ⟨fun j m => (e j m).1, (e j hj).2⟩, fun e j m => ⟨e.1 j m, e.2⟩⟩

variable [Fact p.Prime]

variable (S) in
theorem exists_finset_zetaLattice_orbits (lv : IsLevelSubgroup p U) {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) :
    ∃ T : Finset _, ∀ a y g, Rel S y g → ∃ γ, s.map (fun j => X.latAct γ (X.zetaLattice S U j (a, y))) ∈ T := by
  obtain ⟨T, hT⟩ := X.finite_classes (U := fix X S U s ⊓ off S U) ((isOpen_fix X lv s).inter (isOpen_off lv))
  refine ⟨T.image fun t => s.map (X.zetaLattice S U · (t, t⁻¹.val)), fun a y g h => ?_⟩
  obtain ⟨γ, u, hu, m⟩ := hT (mix S (g⁻¹, a))
  refine ⟨γ, Finset.mem_image.2 ⟨_, m, Eq.symm ?_⟩⟩
  have e (j) : X.latAct γ (X.zetaLattice S U j (a, y)) = X.zetaLattice S U j (X.mv (γ, 1) (a, y)) := by simpa using (h.zlat_mv_eq_latAct X (γ, 1) j a).symm
  simp only [e]
  exact (((h.mv X (γ, 1)).congr (a := (X.emb γ * mix S (g⁻¹, a))⁻¹) (by simp)).map_zetaLattice_eq_iff X (g := _⁻¹) rfl lv ne _ _).2
    ⟨by simpa [mul_assoc] using hu.1, by simpa [mem_off, mul_assoc] using hu.2⟩

theorem Rel.pos_le (h : Rel S (y * a.val) b) {F} (st : X.Stable T F y) {v} (hS : v ∈ S) (hT : v ∈ T) :
    (v ∉ X.P → X.pos F.1 a v ⊆ X.pos F.2 b v) ∧ (v ∈ X.P → X.pos F.2 b v ⊆ X.pos F.1 a v) := by
  have key (x) (m : a.val.map (ev v) *ᵥ x ∈ X.loc F.1 v) : b.val.map (ev v) *ᵥ x ∈ X.loc F.2 v := by
    rw [← h.map hS, Matrix.map_mul, ← mulVec_mulVec]; exact st v hT _ m
  constructor <;> refine fun hv => Finset.map_subset_map.2 fun i => ?_ <;>
    simp only [Finset.mem_filter_univ, hv, not_false_iff, iff_true, not_true, iff_false]
  exacts [Exists.imp fun x => And.imp_left (key x), mt (Exists.imp fun x => And.imp_left (key x))]

theorem Rel.finrank_eq (h : Rel S y g) (lev : IsLev p S) {F} (st : X.Stable S F y) : finrank K F.1 = finrank K F.2 := by
  obtain ⟨⟨v, hv⟩, lt⟩ := X.nonempty
  obtain ⟨w, hw, n⟩ := Set.exists_of_ssubset lt
  have a := Finset.card_le_card (((h.mul 1).pos_le X st (lev.wild hw) (lev.wild hw)).1 n)
  have b := Finset.card_le_card (((h.mul 1).pos_le X st (lev.wild (lt.1 hv)) (lev.wild (lt.1 hv))).2 hv)
  simp only [X.card_pos] at a b
  exact le_antisymm a b

theorem ends_iff {F G : CoordSubspace K N} (e : finrank K F = finrank K G) : (F = ⊥ → G = ⊥) ∧ (F = ⊤ → G = ⊤) :=
  ⟨by rintro rfl; simpa using e.symm, by rintro rfl; exact Submodule.eq_top_of_finrank_eq (by simpa using e.symm)⟩

theorem Rel.alive (h : Rel S (y * a.val) b) (le : T ⊆ S) {A} (hA : X.IsSupp T A) {s : List (SubspaceFlagVertex K N)}
    (ex : ∀ G, Shares (s.map id) G → ∃ F : CoordSubspace K N, X.Allows A F a ∧ finrank K F = finrank K G ∧ X.Stable T (F, G) y) : b ∈ X.alive A s := by
  intro G sh
  obtain ⟨F, al, e, st⟩ := ex G (by simpa)
  refine al.imp (ends_iff e).1 (.imp (ends_iff e).2 fun m => hA _ m _ fun v hv => ?_)
  suffices X.pos F a v = X.pos G b v by simp [this]
  have := h.pos_le X st (le hv) hv
  by_cases hP : v ∈ X.P
  · exact (Finset.eq_of_subset_of_card_le (this.2 hP) (by rw [X.card_pos, X.card_pos]; exact e.le)).symm
  · exact Finset.eq_of_subset_of_card_le (this.1 hP) (by rw [X.card_pos, X.card_pos]; exact e.ge)
end ArtinAllFields.Cx.Tr
