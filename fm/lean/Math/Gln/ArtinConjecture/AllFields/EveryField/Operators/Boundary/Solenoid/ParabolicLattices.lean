import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.DiagonalRetract
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.SchwartzSoft
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
open scoped Classical
open Function Set Filter Topology
namespace ArtinAllFields.EF.Op.Bd.Sol
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Bd.Sol
export ArtinAllFields.EF.Sh.Face (rad_add rad_zero rad_neg rad_injective det_rad split_eq continuous_levi continuous_rad mem_endSub mem_par_end rad_mem_par levi_mem_par
  split_spec split_mul_snd part_levi part_rad nat_levi rat_levi rat_rad emb_levi cls_levi)
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob cob_congr cob_sub cob_map cob_zero cob_apply)
open scoped Pointwise Matrix
variable {p n n' : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (b : Bool)

def toLevi : par (endSub n n' K b) →* GeneralLinearOver K n × GeneralLinearOver K n' := .mk' (fun γ => (split b γ.1).2) fun γ δ => split_mul_snd γ.2 δ.2

def mk (w : Fin n × Fin n' → K) (m : GeneralLinearOver K n × GeneralLinearOver K n') : par (endSub n n' K b) := ⟨rad b w * levi m, (mem_par_end b).2 ⟨w, m, rfl⟩⟩

theorem exists_mk {b} (γ : par (endSub n n' K b)) : ∃ w m, mk b w m = γ := ⟨_, _, Subtype.ext (split_spec γ.2)⟩

@[simp] theorem toLevi_mk (w : Fin n × Fin n' → K) (m) : toLevi b (mk b w m) = m := congrArg Prod.snd (split_eq w m)

theorem part_of {N a : ℕ} {F A B : CoordSubspace K N} {q : par F → GeneralLinearOver K a} {φ : CoordSubspace K N →o CoordSubspace K a} (u : (Fin N → K) →ₗ[K] Fin a → K) (e : ∀ E, φ E = (E ⊓ B).map u)
    (st : B = F ∨ B = ⊤) (ker : ∀ x ∈ B, u x = 0 ↔ x ∈ A) (le : A ≤ B) (su : ∀ y, ∃ x ∈ B, u x = y) (act : ∀ γ : par F, ∀ x ∈ B, u (γ.1.val *ᵥ x) = (q γ).val *ᵥ u x) :
    Part A B q φ := by
  refine ⟨@fun E E' i j l x m => ?_, fun E' => ⟨E'.comap u ⊓ B, ⟨le_inf (fun x m => by simp [(ker x (le m)).2 m]) le, inf_le_right⟩, ?_⟩, fun γ E => ?_⟩
  · rw [e, e] at l
    obtain ⟨y, k, z⟩ := l ⟨x, ⟨m, i.2 m⟩, rfl⟩
    exact (E'.sub_mem_iff_left k.1).1 (j.1 ((ker _ (sub_mem (i.2 m) k.2)).1 (by rw [map_sub, z, sub_self])))
  · rw [e]; exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun x m => m.1.1) fun y m => (su y).imp fun x k => ⟨⟨⟨by simpa [k.2], k.1⟩, k.1⟩, k.2⟩
  have : (Cut.pre γ.1).symm B = B := by obtain rfl | rfl := st; exacts [γ.2, map_top _]
  rw [e, e, show CoordSubspace.move γ.1 E ⊓ B = CoordSubspace.move γ.1 (E ⊓ B) by simp only [Cut.move_eq, OrderIso.map_inf, this]]
  exact SetLike.coe_injective ((image_image _ _ _).trans ((image_congr fun x m => act γ x m.2).trans (image_image (q γ).val.mulVec u _).symm))

open Sh.Face (sp sp_mulVec_eq_toBlocks)

theorem part₁ : Part (if b then ⊥ else endSub n n' K b) (if b then endSub n n' K b else ⊤) (fun γ : par (endSub n n' K b) => (toLevi b γ).1) (pr₁ b) := by
  refine part_of (.fst _ _ _ ∘ₗ sp.toLinearMap) (fun _ => rfl) (by cases b <;> simp) (fun x => ?_) (by cases b <;> simp)
    (fun y => ⟨sp.symm (y, 0), by cases b <;> simp [mem_endSub], by simp⟩) fun γ x => ?_
  · have : x = 0 ↔ (sp x).1 = 0 ∧ (sp x).2 = 0 := sp.map_eq_zero_iff.symm.trans Prod.ext_iff
    cases b <;> simp +contextual [mem_endSub, this]
  · obtain ⟨w, m, rfl⟩ := exists_mk γ
    rw [toLevi_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, sp_mulVec_eq_toBlocks]; cases b <;> simp +contextual [mk, mem_endSub, Matrix.fromBlocks_multiply]

theorem part₂ : Part (if b then endSub n n' K b else ⊥) (if b then ⊤ else endSub n n' K b) (fun γ : par (endSub n n' K b) => (toLevi b γ).2) (pr₂ b) := by
  refine part_of (.snd _ _ _ ∘ₗ sp.toLinearMap) (fun _ => rfl) (by cases b <;> simp) (fun x => ?_) (by cases b <;> simp)
    (fun y => ⟨sp.symm (0, y), by cases b <;> simp [mem_endSub], by simp⟩) fun γ x => ?_
  · have : x = 0 ↔ (sp x).1 = 0 ∧ (sp x).2 = 0 := sp.map_eq_zero_iff.symm.trans Prod.ext_iff
    cases b <;> simp +contextual [mem_endSub, this]
  · obtain ⟨w, m, rfl⟩ := exists_mk γ
    rw [toLevi_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, sp_mulVec_eq_toBlocks]; cases b <;> simp +contextual [mk, mem_endSub, Matrix.fromBlocks_multiply]

theorem frame_mul (γ : par (endSub n n' K b)) (g) : frame b (γ.1 * g) = toLevi b γ * frame b g := by
  rw [frame, toPar_mul γ.2, split_mul_snd γ.2 (toPar_mem _ _)]; rfl

theorem retr_leviFx [NeZero n] [NeZero n'] : Retr (parFib n n' K b) (leviFib n n' K) (toLevi b) (leviFlagPair b) := by
  have f₁ (γ : par (endSub n n' K b)) (g) := congrArg Prod.fst (frame_mul b γ g)
  have f₂ (γ : par (endSub n n' K b)) (g) := congrArg Prod.snd (frame_mul b γ g)
  cases b
  · exact (retr (part₂ false) (part₁ false) (NeZero.pos n') (NeZero.pos n) (add_comm _ _) (window 0 n') (window n' (n + 1)) (fun _ => rfl) (fun _ => rfl)
      (frame false · |>.2) (frame false · |>.1) f₂ f₁).swap
  · exact retr (part₁ true) (part₂ true) (NeZero.pos n) (NeZero.pos n') rfl (window 0 n) (window n (n' + 1)) (fun _ => rfl) (fun _ => rfl)
      (frame true · |>.1) (frame true · |>.2) f₁ f₂

theorem isFund_par [NeZero n] [NeZero n'] :
    (parFib n n' K b).IsFund (dimX K (n + n')) (X.latAct.comp (par _).subtype) X.good fun a => (parFib n n' K b).keep (X.fund (n + n') (n + n') a) :=
  have := X.totallyComplex
  have := NeZero.pos n
  have := NeZero.pos n'
  (X.isFund _ _).cut _ (by split_ifs <;> omega) (by split_ifs <;> omega)

def onLevi : GeneralLinearOver K n × GeneralLinearOver K n' →* Equiv.Perm (LA n n' K) := (MulAction.toPermHom (LA n n' K) (LA n n' K)).comp (X.emb.prodMap X.emb)

def onRad : par (endSub n n' K b) →* Equiv.Perm (Fin n × Fin n' → Af K) :=
  have key (γ : par (endSub n n' K b)) (x : Fin n × Fin n' → Af K) : ∃ y m, rat γ.1 * rad b x = rad b y * levi m := by
    rw [← split_spec γ.2, map_mul, rat_rad, rat_levi, mul_assoc, Sh.Face.levi_rad, ← mul_assoc, ← rad_add]; exact ⟨_, _, rfl⟩
  @MulAction.toPermHom _ _ _
    { smul := fun γ w => (split b (rat γ.1 * rad b w)).1
      one_smul := fun w => show (split b _).1 = _ by simp
      mul_smul := fun γ δ w => show (split b _).1 = (split b (_ * rad b (split b _).1)).1 by
        obtain ⟨y, m, e⟩ := key δ w
        obtain ⟨z, l, k⟩ := key γ y
        rw [Subgroup.coe_mul, map_mul, mul_assoc, e, split_eq, ← mul_assoc, k, mul_assoc, ← map_mul, split_eq, split_eq] }

theorem onRad_apply (γ : par (endSub n n' K b)) (w) : onRad b γ w = (split b (rat γ.1 * rad b w)).1 := rfl

theorem onRad_mk (w : Fin n × Fin n' → K) (m x) : onRad b (mk b w m) x = algebraMap K _ ∘ w + (Sh.Face.rationalToAdelicGLProd (Sh.Face.ad b m)).val *ᵥ x := congrArg Prod.fst (Sh.Face.split_rat w m x)

theorem continuous_onRad (γ : par (endSub n n' K b)) : Continuous (onRad b γ) := by
  obtain ⟨w, m, rfl⟩ := exists_mk γ
  rw [funext (onRad_mk b w m)]; fun_prop

theorem cell_act (γ : par (endSub n n' K b)) (w m) : cell X b (onRad b γ w) (onLevi X (toLevi b γ) m) = X.emb γ.1 * cell X b w m := by
  obtain ⟨x, l, rfl⟩ := exists_mk γ
  rw [onRad_mk, toLevi_mk]; exact (Sh.Face.emb_mul_cell X x l w m).symm

theorem dense_vec : DenseRange fun w : Fin n × Fin n' → K => algebraMap K (Af K) ∘ w := .piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap (k := K)

variable (p) in
theorem test_coset (a : GA K n) : IsTest univ {x : GA K n | x • (cong p K n : Set (GA K n)) = a • (cong p K n : Set (GA K n))} := by
  rw [show {x : GA K n | x • (cong p K n : Set (GA K n)) = a • (cong p K n : Set (GA K n))} = a • (cong p K n : Set (GA K n)) from
    Set.ext fun x => eq_comm.trans ((leftCoset_eq_iff _).trans (mem_leftCoset_iff a).symm)]
  exact ⟨isCompact_cong.smul a, isOpen_cong.smul a, subset_univ _⟩

theorem isLabelling_levi_congruence_cosets : IsProperLabelling (onLevi X) (leviAct X) (X.good ×ˢ X.good) fun m : LA n n' K => (m.1 • (cong p K n : Set (GA K n)), m.2 • (cong p K n' : Set (GA K n'))) := by
  have (N : ℕ) : ∃ C : Set (GA K N), IsCompact C ∧ ∀ a, ∃ γ, X.emb γ * a ∈ C := by
    obtain ⟨T, k⟩ := X.finite_classes (isOpen_cong (p := p) (N := N))
    exact ⟨_, T.finite_toSet.isCompact.mul (isCompact_cong (p := p)), fun a => (k a).imp fun γ ⟨u, i, j⟩ => ⟨_, j, u⁻¹, inv_mem i, mul_inv_cancel_right _ _⟩⟩
  choose C c γ k using this
  refine ⟨fun _ => continuous_const.mul continuous_id, fun _ => ⟨X.coset_good isOpen_cong le_rfl _, X.coset_good isOpen_cong le_rfl _⟩,
    fun _ _ => Prod.ext (mul_smul _ _ _) (mul_smul _ _ _), fun m => ?_, _, (c n).prod (c n'), fun m => ⟨(γ n m.1, γ n' m.2), k _ _, k _ _⟩⟩
  simp only [Prod.mk.injEq]; exact ((test_coset p m.1).prod (test_coset p m.2)).univ

theorem lab_parabolic (x : GA K (n + n')) : IsProperLabelling (tot (toLevi b) (onLevi X) (onRad b)) (X.latAct.comp (par _).subtype) X.good
    fun z : LA n n' K × _ => (cell X b z.2 z.1 * x) • (cong p K (n + n') : Set (GA K (n + n'))) := by
  obtain ⟨C, c, k⟩ := (isLabelling_levi_congruence_cosets (n := n) (n' := n') X).cocpt
  obtain ⟨W, cW, nW⟩ := exists_compact_mem_nhds (0 : Fin n × Fin n' → Af K)
  refine ⟨fun γ => ((isLabelling_levi_congruence_cosets X).cont _).prodMap (continuous_onRad b γ), fun _ => X.coset_good isOpen_cong le_rfl _, fun γ z => ?_, fun z => ?_,
    _, c.prod cW, fun z => ?_⟩
  · exact (congrArg (· • (cong p K (n + n') : Set (GA K (n + n')))) ((congrArg (· * x) (cell_act X b γ z.2 z.1)).trans (mul_assoc _ _ _))).trans (mul_smul _ _ _)
  · have t := test_coset p (cell X b z.2 z.1 * x)
    have ct : Continuous fun z : LA n n' K × (Fin n × Fin n' → Af K) => cell X b z.2 z.1 := by
      have a := (continuous_nat X).comp' ((continuous_rad (n := n) (n' := n') (B := Af K) b).snd' (X := LA n n' K))
      have := a.fun_mul (continuous_levi (n := n) (n' := n') (B := Af K)).fst'
      unfold cell; exact this
    have cl := t.isClopen.preimage (ct.mul_const x)
    obtain ⟨C₁, C₂, c₁, c₂, k⟩ := Sh.Face.par_proper b (t.1.image ((continuous_nat X).comp' (continuous_mul_const x⁻¹)))
    refine ⟨((c₂.image ((continuous_nat X).prodMap (continuous_nat X))).prod c₁).of_isClosed_subset cl.1 fun y m => ?_, cl.2, subset_univ _⟩
    obtain ⟨i, j⟩ := k y.2 (X.nat y.1.1, X.nat y.1.2) ⟨_, m, by simp only [mul_inv_cancel_right]; rw [cell, map_mul, X.nat_nat, nat_levi]⟩
    exact ⟨⟨_, j, by simp only [Prod.map, X.nat_nat]⟩, i⟩
  · obtain ⟨m, i⟩ := k z.1
    obtain ⟨w, j⟩ := ((add_right_surjective ((Sh.Face.rationalToAdelicGLProd (Sh.Face.ad b m)).val *ᵥ z.2)).denseRange.comp dense_vec (by fun_prop)).mem_nhds nW
    exact ⟨mk b w m, show onLevi X (toLevi b _) _ ∈ C by rwa [toLevi_mk], mem_of_eq_of_mem (onRad_mk b w m z.2) j⟩

theorem finite_lattices (x : GA K (n + n')) : ∃ T : Finset (Set (GA K (n + n'))), ∀ w m, ∃ γ : par (endSub n n' K b),
    X.latAct γ.1 ((cell X b w m * x) • (cong p K (n + n') : Set (GA K (n + n')))) ∈ T :=
  ((lab_parabolic X b x).const (1 : ℤ)).fin.imp fun _ k w m => k (m, w) one_ne_zero

end ArtinAllFields.EF.Op.Bd.Sol
