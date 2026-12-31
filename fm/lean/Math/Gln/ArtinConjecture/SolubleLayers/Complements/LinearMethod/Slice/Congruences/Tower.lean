import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.PrimitiveLevel
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.SliceTheory.Inst
open IsLocalRing Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {L L₁ : LimitField p} {S T : Set (Place p)}

variable [D.B.Over L.toSubgroup] [lv : Fact (IsLevel L.toSubgroup S)]

variable (𝒯 : Tower D Λ) [IsIso D.B] [IsDomain Λ] {V : Values D.B D.basic}

variable (hV : V.Laws) (prim : Prim D V (𝒯.forms (Z.reached_K _))) (mu : ∃ ζ : Λ, IsPrimitiveRoot ζ p) (h : G.Reached D.toR L) (hS : D.pR ⊆ S)
include hV prim mu hS

theorem exists_deep (k : IsLevel D.K.toSubgroup S) (b t) : ∃ (T : Set (Place p)) (_ : Fact (IsLevel L.toSubgroup T)),
    S ⊆ T ∧ (∀ w ∈ T \ S, D.Good w ∧ w.IsDeep L) ∧ (𝒯.Θ (z h) V b T t).Primitive := by
  obtain ⟨U, hU, u⟩ := L.exists_level
  obtain ⟨T, f, le, -, good, thr⟩ := prim _ ∅ (k.union (hU.1.mono le_top)) (hS.trans Set.subset_union_left) (isPrimeSet_empty _) (by simp)
  rw [Set.union_subset_iff] at le
  have f' := level_up h.le_K T
  have s : S ⊆ T \ (U \ S) := fun w m => ⟨le.1 m, fun n => n.2 m⟩
  have : Fact (IsLevel L.toSubgroup (T \ (U \ S))) := ⟨f'.1.1.diff ((hU.1.mono le_top).diff lv.1.stable).stable, k.2.trans s⟩
  refine ⟨_, this, s, fun w m => (good w (by grind)).imp_right (·.mono h.le_K), Edge.primitive_of_map _ _ <|
    LevelDescent₂.descend (L := L) (S := T \ (U \ S)) (T := T) (P := fun W _ => ∀ k : T \ (U \ S) ⊆ W, (down D.B (le_refl L) k (.id Λ) (𝒯.Θ (z h) V b W t)).Primitive)
      Set.diff_subset (fun sub => ?_) (fun W W' _ _ k w _ n e ih _ => ?_) subset_rfl⟩
  · exact primitive_down h.le_K sub (by have := k.2; grind)
      (𝒯.through (z h) hV b mu (pReached h) (hS.trans le.1) (fun w n => inf_le_left.trans (u w (mt (@le.2 w) n))) thr t)
  obtain ⟨φ, hφ⟩ := w.exists_isFrob L
  lift φ to L.toSubgroup using hφ.1
  have k' : W ⊆ W' := e ▸ Set.subset_union_left
  have R := hS.trans (s.trans k)
  specialize ih (k.trans k')
  rw [← LevelDescent₂.map_map (isHom_map D.B (le_refl L) k') (isHom_map D.B (le_refl L) k) _ ((toCl_surjective _ _).forall.2 fun g => by simp only [LevelDescent₂.map_toCl]),
    (𝒯.hasΘ (z h) hV b (R.trans k')).norm hV n e hφ (𝒯.hasΘ (z h) hV b R) (𝒯.euler _ b (fun m => n (R (.inl m))) (eulerAt 𝒯 _ (mt (@R w) n)) hφ) k',
    map_mul] at ih
  exact ((Edge.primitive_mul _).1 ih).2

theorem flip [Algebra ℤ_[p] Λ] (H : let H := (𝒯.fam _ (Z.reached_K _)).H;
      ∀ w ∉ D.pR, (H w).coeff 0 = 1 ∧ (H w).natDegree ≤ p ∧ (H w).reflect p = .C ((H w).coeff p) * H (D.c • w))
    (hc : ∀ g ∈ L.toSubgroup, D.c * g * D.c⁻¹ ∈ L.toSubgroup) (cS : ∀ w, D.c • w ∈ S → w ∈ S) (d : G.DeepLevel D.toR D.K S) (b t) :
    letI F := CentralTwist.centre D Λ h.le_K S (𝒯.Θ (z h) V b S t)
    Associated F (Edge.map (isHom_conj_inv D.B D.c hc cS) (.id Λ) F) := by
  obtain ⟨T, _, le, good, pr⟩ := exists_deep 𝒯 hV prim mu h hS d.level b t
  have r (w) (n : w ∉ D.pR) := reflect_pow (Q' := (𝒯.fam L (z h)).H (D.c • w))
    ((Nat.div_ne_zero_iff_of_dvd (w.resDeg_dvd h.le_K)).2 ⟨(w.resDeg_pos _).ne', (w.resDeg_pos _).ne'⟩) (𝒯.roots L (z h) w n) (by
      rw [← Place.Aux.resDeg_conj (K := L.toSubgroup) (L := L.toSubgroup) (Z.conj_mem_iff (L := L) hc),
        ← Place.Aux.resDeg_conj (K := D.K.toSubgroup) (L := D.K.toSubgroup) (Z.conj_mem_iff (L := D.K) fun _ => D.conj_mem_K D.c_mem_F)]
      exact 𝒯.roots L _ _ (mt (D.conjStable_basePlaces.mem_of_c_smul D.isGoodModulus_basePlaces.stable w) n)) (H w n).1 (H w n).2.1 (H w n).2.2
  obtain ⟨u, v, e⟩ := 𝒯.flip_of (z h) hV b hc (h.N_le D.c_sq) (c_notMem_E₀ D) cS hS (fun w m n => (d.deep w m n).mono h.le_K) _
    (CentralTwist.half_mem D Λ h.le_K S) (fun _ => rfl) (fun w n => (r w n).1) (fun w n => (r w n).2) le good pr
  exact (associated_unit_mul_right _ _ ((u.isUnit.map _).mul (v.isUnit.map _))).trans (.of_eq e.symm)

omit hV prim mu hS

section
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra Λ R] [Algebra Λ R'] {P Q F : Bool → R} {m n : ℕ}

end

include hV prim mu hS
variable [D.B.Over L₁.toSubgroup] [Fact (IsLevel L₁.toSubgroup S)] (h₁ : Z.Reached D.toR L₁) (u : UnramOutside L L₁ S)
include u

theorem cong_step (g : IsGaloisExt L.toSubgroup L₁) (deg : L₁.toSubgroup.relIndex L = p) :
    Cong p Λ (𝒯.Θ (z h) V false S) (fun t => down D.B (L := L) (L₁ := L₁) g.le (subset_refl S) (.id Λ) (𝒯.Θ h₁ V false S t)) p := by
  obtain ⟨η, hη, ker⟩ := LevelDescent₂.exists_char mu g deg u
  obtain ⟨b, v, k, e⟩ := 𝒯.artin_p (z h) hV false prim mu (pReached h) h₁ g.le deg η hη ker (𝒯.hasΘ _ hV _ hS) (𝒯.hasΘ _ hV _ hS)
  refine ⟨fun t => Edge.ofD Λ _ (b t), v, ?_, fun t => ?_⟩
  · rw [← map_mul, k]; exact map_coef ..
  rw [e t, ← mul_sub]
  refine .mul_left (dvd_prod_twist mu.choose_spec η hη ((toCl_surjective _ _).forall.2 fun g => ?_) _) _
  have := (η.comp (toCl _ S).toMonoidHom).ker.pow_index_mem g
  rwa [(congrArg Subgroup.index (Subgroup.ext ker : (η.comp (toCl _ S).toMonoidHom).ker = L₁.toSubgroup.subgroupOf L)).trans deg, MonoidHom.mem_ker, map_pow] at this

theorem cong (g : IsGalPExt p L.toSubgroup L₁) : Cong p Λ (𝒯.Θ (z h) V false S)
    (fun t => down D.B (L := L) (L₁ := L₁) g.le (subset_refl S) (.id Λ) (𝒯.Θ h₁ V false S t)) (L₁.toSubgroup.relIndex L) := by
  refine (Z.step_induction (P := fun M => ∃ (r : G.Reached D.toR M) (le : M ≤ L) (_ : D.B.Over M.toSubgroup) (_ : Fact (IsLevel M.toSubgroup S)),
    Cong p Λ (𝒯.Θ (z h) V false S) (fun t => down D.B le (subset_refl S) (.id Λ) (𝒯.Θ (z r) V false S t)) (M.toSubgroup.relIndex L)) g
    ⟨h, le_rfl, inferInstance, lv, 1, 1, by simp, fun t => by simp [LevelDescent₂.down_id]⟩ ?_).2.2.2.2
  rintro M M' a b c ⟨r, le, _, _, ih⟩
  have r' := r.step b c (mt a.trans h₁.2)
  have o := D.isOver (L := M'.toSubgroup) (r'.le_K.trans D.K_le_kF)
  have le' : M' ≤ M := b.le
  have f := level_up le' S
  refine ⟨r', le'.trans le, o, f, ?_⟩
  simp only [← Subgroup.relIndex_mul_relIndex M'.toSubgroup M L b.le le, c, ← LevelDescent₂.down_down le le']
  exact ih.trans ((cong_step 𝒯 hV prim mu r hS (z r') (fun w n x m => a (u w n ⟨m.1, le m.2⟩)) b c).map _ fun _ => map_coef ..)

end ArtinSoluble.L.SliceTheory.Inst
