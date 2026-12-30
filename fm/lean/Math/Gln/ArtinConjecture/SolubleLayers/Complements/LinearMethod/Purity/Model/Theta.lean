import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Theta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ArtinAtP
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
open Fam IsLocalRing
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  (P : Point V 𝔏 ι) {L N : LimitField p} [D.B.Over L.toSubgroup] [D.B.Over N.toSubgroup] (h : P.Ok L.toSubgroup) (b : Bool)

variable [IsIso D.B] {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)]

theorem isΘ : V.IsΘ (P.lim h).forms (Ch.res (br D b) (P.le h)) S (P.Θ h b S) :=
  P.laws.hasΘ_lim _ ((isFix_branchCharacter D b).res _) fun _ => Fam.Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _)

theorem Θ_artin_ω_of (hN : P.Ok N.toSubgroup) {T} [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel N.toSubgroup S)] (lt : N < L) (e : N = L ⊓ D.Kω)
    (sub : S ⊆ T) (prim : ∀ b t, (P.Θ h b T t).Primitive) :
    Sim _ (fun t => ∏ b, P.Θ h b S t) fun t => down D.B lt.le (subset_refl S) (.id _) (P.Θ hN b S t) := by
  have := level_up lt.le T
  have one (b) : Ch.res (br D b) (P.le hN) = 1 := ContinuousMonoidHom.ext fun g => br_eq_one_of_mem D b (e.le g.2).2
  have mem (g) (m : g ∈ L) : g ∈ N ↔ D.ω g = 1 := by simp [e, D.mem_Kω, m, P.le h m]
  obtain ⟨a, m, n⟩ := SetLike.exists_of_lt lt
  have ha := (Int.units_eq_one_or _).resolve_left (mt (mem a m).2 n)
  have k₁ (S) [Fact (IsLevel N.toSubgroup S)] : V.IsΘ (P.lim hN).forms 1 S (P.Θ hN b S) := by rw [← one b]; exact P.isΘ hN b
  have k (S) [Fact (IsLevel L.toSubgroup S)] (b) : V.IsΘ (P.lim h).forms (1 * Ch.res (br D b) (P.le h)) S (P.Θ h b S) := by rw [one_mul]; exact P.isΘ h b
  refine P.laws.isU.artin (.id _) sub lt.le (P.forms_rel h hN (P.bc h hN lt.le)) (μ := fun b => Ch.res (br D b) (P.le h)) (Bool.injective_iff.2 fun q => ?_)
    (Subgroup.relIndex_eq_two_iff.2 ⟨a, m, fun g hg => ?_⟩).symm (fun b => ⟨one b, fun w hw _ k => br_unramifiedOutside D b S w hw _ k⟩) (k S) (k₁ S) (k T) (k₁ T) (.inl prim)
  · have : br D false ⟨a, P.le h m⟩ = br D true ⟨a, P.le h m⟩ := DFunLike.congr_fun q (⟨a, m⟩ : L.toSubgroup)
    rw [Units.ext_iff, branchCharacter_true] at this
    norm_num [ha] at this
  · rcases Int.units_eq_one_or (D.ω g) with q | q <;> simp [mem g hg, mem (g * a) (mul_mem hg m), q, ha]

theorem through [Fact (IsLevel D.K.toSubgroup S)] (u : UnramOutside D.K L S) {Z 𝓛} (k : ∀ b t, Through D Z 𝓛 (P.Θ P.admissible_K b S t)) (t : Bool) :
    Through D Z 𝓛 (down D.B (P.le h) (subset_refl S) (.id _) (P.Θ h b S t)) := by
  induction hn : L.toSubgroup.index using Nat.strong_induction_on generalizing L b t with | _ n ih =>
  obtain rfl | ne := eq_or_ne L D.K
  · rw [LevelDescent₂.down_id]; exact k b t
  obtain ⟨M, r, g, q⟩ := ThetaBaseChange.last_step (P.reach h) (P.K_eq ▸ OpenSubgroup.toSubgroup_injective.ne ne)
  obtain ⟨M, rfl⟩ : ∃ M' : LimitField p, M'.toSubgroup = M := ⟨⟨M, Subgroup.isOpen_mono g.1 L.isOpen⟩, rfl⟩
  have hM := P.admissibleMono h g.1 r
  have lt : L < M := lt_of_le_not_ge g.1 fun l => q.ne_one (Subgroup.relIndex_eq_one.2 l)
  have := P.isOver hM
  have := level_up (P.le hM) S
  replace ih (b t) := ih _ (hn ▸ Subgroup.index_strictAnti (show L.toSubgroup < M from lt)) hM b (fun w n => (u w n).trans g.1) t rfl
  have pr (b t) := Edge.primitive_of_map _ _ (ih b t).primitive
  suffices ∃ Q, Sim _ Q (fun t => down D.B lt.le (subset_refl S) (.id _) (P.Θ h b S t)) ∧ Through D Z 𝓛 (down D.B (P.le hM) (subset_refl S) (.id _) (Q t)) by
    obtain ⟨Q, a, c⟩ := this
    exact c.of_dvd_pow (n := 1) (by rw [pow_one, ← LevelDescent₂.down_down (P.le hM) lt.le]; exact map_dvd _ (a.associated t).symm.dvd)
  obtain deg | e := P.deg_or_ω hM h g q
  · obtain ⟨η, hη, ker⟩ := LevelDescent₂.exists_char (S := S) P.mu ⟨g.1, g.2⟩ deg fun w n g m => u w n ⟨m.1, P.le hM m.2⟩
    refine ⟨_, LevelDescent₂.artin_p P.laws.isU subset_rfl lt.le (P.forms_rel hM h (P.bc hM h lt.le)) deg η hη ker (P.isΘ hM b) (P.isΘ h b) (P.isΘ hM b) (P.isΘ h b) (pr b), ?_⟩
    rw [map_prod]
    exact Finset.prod_induction_nonempty _ _ (fun _ _ => Through.mul) (Finset.nonempty_range_iff.2 (NeZero.ne p)) fun i _ =>
      (ih b t).congr (by rw [← map_sub]; exact (Edge.extends_map _ _).mem (Edge.twist_sub_mem _ _ _ _))
  · refine ⟨_, P.Θ_artin_ω_of hM b h lt e subset_rfl pr, ?_⟩
    rw [Fintype.prod_bool, map_mul]; exact (ih _ t).mul (ih _ t)

variable (hS : D.pR ⊆ S)
include hS

theorem exists_primitive : ∃ (T : _) (_ : Fact (IsLevel D.K.toSubgroup T)) (_ : Fact (IsLevel L.toSubgroup T)), S ⊆ T ∧
    ∀ b t, (P.Θ h b T t).Primitive ∧ (down D.B (P.le h) (subset_refl T) (.id _) (P.Θ h b T t)).Primitive := by
  obtain ⟨U, hU, u⟩ := L.exists_level
  have lv : IsLevel L.toSubgroup S := Fact.out
  obtain ⟨S', l, s⟩ : ∃ S', IsLevel D.K.toSubgroup S' ∧ S ∪ U ⊆ S' :=
    ⟨Place.char ⁻¹' (Place.char '' (S ∪ U)), ⟨⟨fun g _ w m => by rwa [Set.mem_preimage, Place.char_smul],
    .subset (by simp only [Set.image_union]; exact lv.finite.union hU.finite) (Set.image_preimage_subset _ _)⟩,
    fun w m => ⟨w, .inl (lv.2 m), rfl⟩⟩, Set.subset_preimage_image Place.char _⟩
  rw [Set.union_subset_iff] at s
  obtain ⟨T, f, le, -, -, thr⟩ := P.prim S' ∅ l (hS.trans s.1) (isPrimeSet_empty _) (by simp)
  have := level_up (P.le h) T
  refine ⟨T, f, this, s.1.trans le, fun b t => ?_⟩
  have := (P.through h b (fun w n => inf_le_left.trans (u w fun m => n (le (s.2 m)))) thr t).primitive
  exact ⟨Edge.primitive_of_map _ _ this, this⟩

end ArtinSoluble.L.Purity₂.Mod.Point
