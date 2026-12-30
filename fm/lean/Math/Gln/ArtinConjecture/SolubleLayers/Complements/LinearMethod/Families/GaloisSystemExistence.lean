import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Induction
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.RankOne
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open Rep IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]

namespace GalAux
variable {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

section
variable (B : Base p) {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] (i : Λ →+* A) [IsLocalHom i] (le : L₁ ≤ L)
  (ψ : Cl L₁.toSubgroup (pPlaces p) →* Aˣ) (hψ : ∀ g, (ψ g : A) - 1 ∈ maximalIdeal A) (S T : Set (Place p))
  [Fact (IsLevel L.toSubgroup S)] [k : Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L.toSubgroup T)] [k' : Fact (IsLevel L₁.toSubgroup T)]

end

variable (D : Setting p)

end GalAux
open GalAux
variable {D : Setting p} {V : MatRep D.GK (ZMod p) A} {b : Bool} {Θ Θ' : ∀ T [Fact (IsLevel D.K.toSubgroup T)], Bool → (edge D.B D.K T).𝔸 A}

theorem nonempty_galSys [IsIso D.B] {V₁ : Values D.B .one} (hV : V₁.Laws) (std : V₁.IsStd) {𝒞 : Coef p} (i : 𝒞.WW →+* A) [IsLocalHom i]
    (ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* Aˣ) (hψ)
    (sim : ∀ S [Fact (IsLevel D.K.toSubgroup S)], D.pR ⊆ S →
      Sim _ (fun t => induce D.B i (rotationKernelField_le D) ψ hψ (V₁.Θ₁ (RotationKernelField D) 𝒞 (Ch.res (br D b) (rotationKernelField_le _)) S t)) (Θ S))
    (zero : ∀ (g : D.GK) i j, D.act g j ≠ i → V g i j = 0) (corner : ∀ g, V (Subgroup.inclusion (rotationKernelField_le D) g) 0 0 = ψ (toCl _ _ g)) :
    Nonempty (GalSys D V b Θ) := by
  classical
  have l1 : D.K1 ≤ RotationKernelField D := fun g h => ⟨D.K1_le_K h, (D.mem_K1.1 h).2⟩
  have G := RankOneConditions.ground l1 (rotationKernelField_le D)
  obtain ⟨Y⟩ := RankOneConditions.nonempty D.B 𝒞 G.mu
  obtain ⟨s, one, s1, s2⟩ : ∃ s : (RotationKernelField D).toSubgroup →* ℤˣ, (∀ {g}, g.1 ∈ D.K1 → s g = 1) ∧ (∀ g, (Ch.res (br D b) (rotationKernelField_le D) g : ℂ_[p]) = (s g : ℤ)) ∧
      ∀ g, (D.branch A b (Subgroup.inclusion (rotationKernelField_le D) g) : A) = (s g : ℤ) := by
    cases b
    · exact ⟨1, fun _ => rfl, fun _ => Int.cast_one.symm, fun _ => Int.cast_one.symm⟩
    · exact ⟨D.ω.comp (Subgroup.subtype _), fun h => (D.mem_Kω.1 (D.K1_le_Kω h)).2, fun _ => rfl, fun _ => rfl⟩
  have triv (w) (m : w ∈ pPlaces p) (g : (RotationKernelField D).toSubgroup) (h : g.1 ∈ w.D) := one (D.K1_split w m ⟨h, D.K_le_F g.2.1⟩)
  have un (S) : Z.UnrOut S s := fun w _ g h => one (D.K1_unram w ⟨h, D.K_le_F g.2.1⟩)
  have cs : Continuous s := continuous_of_continuousAt_one s <| Filter.EventuallyEq.continuousAt (y := 1) <|
    Filter.mem_of_superset ((D.K1.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem D.K1)) fun _ => one
  suffices H : ∀ S [Fact (IsLevel D.K.toSubgroup S)], _ ∧ _ ∧ _ from
    ⟨fun S _ k => (sites D).chain (edgeRep D V b S) (v := (list D Y k).1)
      (((Y.H (list D Y k).1 _ (toCl _ S)).c (list D Y k).2).mapRange (induce (S := S) D.B i (rotationKernelField_le D) ψ hψ) (RingHom.map_zero _)),
    fun S T _ _ le k => by
      rw [Ind.Sites.chain_map, edgeRep_down]
      refine congrArg _ (Finsupp.ext fun g => ?_)
      simp only [Finsupp.mapRange_apply]
      rw [down_induce]
      exact congrArg _ (Y.map_c _ _ _ _ _ _ _ (by simp) _ _), fun S _ => (H S).1, fun S _ => (H S).2.1, fun S _ => (H S).2.2⟩
  intro S hS
  obtain ⟨J, _, J1, J2⟩ := exists_base D.B i (rotationKernelField_le D) ψ hψ S
  specialize sim S
  generalize induce (S := S) D.B i (rotationKernelField_le D) ψ hψ = F at J1 sim ⊢
  have rep := RankOneConditions.isRep 𝒞.WW cs (un S)
  set ρ := MatRep.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp s * C.universalChar 𝒞.WW (RotationKernelField D).toSubgroup S)
  have ap (g) : ρ.map J g () () = (s g : ℤ) * J (Iwasawa.of _ (toCl _ S g)) := by simp [ρ]
  have ind : Ind.IsInd (sites D).C (D.univ V b S) (ρ.map J) := ⟨fun g i j a => by simp [MatRep.twistBy_apply, zero g i j a], fun l => by
    rw [ap, J2, MatRep.twistBy_apply, mul_left_comm, ← map_intCast (algebraMap A (Iwasawa A (Cl D.K.toSubgroup S))), ← map_mul, ← s2, ← corner]; rfl⟩
  have loc (v) := of_halves (Y.H v _ (toCl _ S)) J F J1 ((ρ.map J).pull ((sites D).γ v).toMonoidHom) fun g => (ap ((sites D).γ v g)).trans (by
    rw [triv _ (D.B.place_mem _) ((sites D).γ v g) ((sites D).δ v g).2.1, γ_eq]; simp)
  have a1 := Ind.Sites.indep (P := sites D) (ind.map (algebraMap _ ((edge D.B D.K S).𝔸 A))) (list D Y) fun v => (loc v).1
  have a2 := Ind.Sites.isVolume (list D Y) ind (rep.localHom J)
    (fun v => (AlgHom.card ..).trans D.B.finrank_fld) (fun v => (loc v).1.cl) fun v => (loc v).2
  refine ⟨a1, a2, fun hR ⟨z, hz⟩ => ?_⟩
  specialize sim (Set.union_subset hS.1.pPlaces_subset hR)
  obtain ⟨Δ, h, X, e⟩ := Y.exists_xi s1 (fun g e => one (D.K1_fixed g e)) triv (un S) hz
  have st := (hS.1.toIsPrimeSet.diff (isLevel_pPlaces D.K.toSubgroup).stable).stable
  obtain ⟨M, hM⟩ := Ind.Sites.exists_model (R := (edge D.B D.K S).𝔸 A) ind hS.1.stable st (fun w _ g h => l1 (D.K1_unram w ⟨h.1, D.K_le_F h.2⟩)) hz
    (C.Gal.IsDet.map h (level_up (rotationKernelField_le D) S).1.toIsPrimeSet (fun g h => st g h.1) rep J J fun _ => rfl) (finCongr (half_eq D))
  have E (t) := (hM (fun i => (Y.e (!t) i).1) _ fun i => (loc _).1.cl (Y.e (!t) i).2.1).trans (c := F (X.val t)) (by
    rw [e, C.Gal.map_app]
    refine congrArg₂ _ (funext fun _ => (J1 _).symm) (funext fun i => ?_)
    simp only [γ_eq]
    exact Finsupp.mapDomain_mapRange _ _ _ _ F.map_add)
  have has : V₁.IsΘ _ _ S (V₁.Θ₁ (RotationKernelField D) 𝒞 (Ch.res (br D b) (rotationKernelField_le _)) S) := hV.hasΘ_lim (S := S) (isLim_triv D.B (RotationKernelField D) 𝒞) ((isFix_branchCharacter D b).res (rotationKernelField_le D)) fun _ => Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _)
  generalize V₁.Θ₁ (RotationKernelField D) 𝒞 (Ch.res (br D b) (rotationKernelField_le _)) S = Θ₁ at has sim
  obtain ⟨u, hu⟩ := std.rankOne_mul G (isPadicAvatar_triv D.B _ 𝒞) has X
  have ⟨β, w, hw, hβ⟩ := sim
  refine ⟨M, Units.map (algebraMap A _).toMonoidHom w * Units.map J.toMonoidHom u, fun t => (sim.associated t).symm.trans
    ((((std.rankOne G (isPadicAvatar_triv D.B _ 𝒞) has X).1 t).map F).trans (.of_eq (E t).symm)),
    .trans ?_ (congrArg _ (Finset.prod_congr rfl fun t _ => (E t).symm))⟩
  rw [Fintype.prod_bool, Fintype.prod_bool, hβ, hβ, mul_mul_mul_comm, ← RingHom.map_mul, hw, ← F.map_mul, hu, F.map_mul, F.map_mul, J1, ← mul_assoc,
    Units.val_mul, RingHom.map_mul]
  exact congrArg (· * _ * _) ((Shear.map_const ..).trans (IsScalarTower.algebraMap_apply A (Iwasawa A (Cl D.K.toSubgroup S)) _ _))

end ArtinSoluble.L.Fam
