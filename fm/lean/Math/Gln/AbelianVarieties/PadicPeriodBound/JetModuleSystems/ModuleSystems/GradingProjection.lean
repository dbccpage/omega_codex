import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.BlockInclusion

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
theorem map_projection_gradedTranslateSubmodule_le_piece {R G ι : Type} [CommRing R] [Group G] [Fintype ι] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M} (d : ι → ℕ) (c : ℕ) (S : M.Sub ι) :
    (gradedTranslateSubmodule α d (fun _ => 1) S).map (pjR R (d · = c)) ≤ pcR d c S := Sub.map_le_iff.2 (iSup_le fun a x hx => Sub.mem_comap.2 (by
  replace hx := (α.one ι _).le hx
  have z := mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hx)
  by_cases e : d a = c
  · convert e ▸ hx
    ext y; rw [act_pjR]; split_ifs with n
    exacts [rfl, (z y (e ▸ n)).symm]
  · convert Submodule.zero_mem _
    ext y; rw [act_pjR]; split_ifs with n
    exacts [z y fun k => e (k.symm.trans n), rfl]))
namespace Dg
variable {b : Base} {R G R' G' O H : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (R' j)] [∀ j, Group (G' j)]
  [∀ j, CommRing (O j)] [∀ j, Group (H j)] {S : UltrafilterModuleSystem b R G} {S' : UltrafilterModuleSystem b R' G'} {f : ∀ j, O j →+* R j} {f' : ∀ j, O j →+* R' j}
  {π : ∀ j, H j →* G j} {π' : ∀ j, H j →* G' j} (D : Dg S S' f f' π π') {j : ℕ}
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem r_top : D.r j ι ⊤ = ⊤ := ValLat.eq_of_le_of_val_le le_top (by rw [val_eq_length, val_eq_length, D.preserves_length, length_top_eq, length_top_eq, S.mass, S'.mass])
theorem r_ite (p : κ → ι → Prop) [∀ a c, Decidable (p a c)] (x) :
    (D.r j ι x).map (fun a c => if p a c then 1 else 0 : Matrix κ ι _) ≤ D.r j κ (x.map (fun a c => if p a c then 1 else 0 : Matrix κ ι _)) := by
  have e : ∀ {k : Type} [CommRing k] (g : O j →+* k), (Matrix.of fun a c => if p a c then 1 else 0).map g = fun a c => if p a c then 1 else 0 :=
    fun g => by ext a c; simp [apply_ite g]
  have := D.r_map j (.of fun a c => if p a c then 1 else 0) x
  rwa [e, e] at this
theorem map_coordinateProjection_le (E : ι → Prop) (x) : (D.r j ι x).map (pjR _ E) ≤ D.r j ι (x.map (pjR _ E)) := D.r_ite (fun a c => a = c ∧ E a) x
theorem r_pi (x : κ → (S.M j).Sub ι) : D.r j _ (Sub.pi x) = Sub.pi fun q => D.r j ι (x q) :=
  (ValLat.eq_of_le_of_val_le (pi_le.2 fun q => (D.r_ite (fun y a => y = (a, q)) _).trans ((D.r j _).monotone (pi_le.1 le_rfl q)))
    (by simp only [val_eq_length, D.preserves_length, length_pi₂, le_refl])).symm
include D in
theorem rk_le (θ : Matrix κ ι (O j)) : S'.rk (θ.map (f' j)) ≤ S.rk (θ.map (f j)) := by
  rw [S.rk_eq, S'.rk_eq, ← D.preserves_length, ← D.r_top]; exact sub_length_mono (D.r_map j θ _)
end
theorem laws : D.Laws where
  lip _ := ⟨LengthPreservingMonotoneMap.lip _, fun x => ⟨(Fil.inner_le_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) x x).2, Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) x⟩, LengthPreservingMonotoneMap.smul _⟩
  ren ι h := fil_eq (S.U ι) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    exact S'.cls_le (.of_forall fun j => by simp only [D.e_v, S.e_rn, S'.e_rn, D.r_act, le_refl])
  cp ι ν ρ := fil_eq (S.U ι) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    exact S'.cls_le (.of_forall fun j => by simp only [D.e_v, S.copies_apply_eq_pi, S'.copies_apply_eq_pi, D.r_pi, D.r_act, le_refl])
  op ι κ θ h := by
    have h' : S.AsymptoticMatrixCondition fun j => (θ j).map (f j) := ExponentialSizeIndexSets.Lil.of_le h (.of_forall fun j => by
      have := S.rk_le ((θ j).map (f j)); have := D.rk_le (θ j); constructor <;> linarith)
    refine ⟨h', fun x => ?_⟩
    rw [S.op_eq h', S'.op_eq h]
    refine (fil_eq (S.U ι) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) (fun x => ?_) x).symm
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    rw [ultraproductMap_class, S.opc h', S'.opc h, ultraproductMap_class]
    exact S'.cls_le (.of_forall fun j => by simp only [D.e_v, S.e_mp, S'.e_mp]; exact D.r_map j _ _)
  tw ι d ρ x k e := by
    conv_rhs => rw [← e]
    refine (fil_eq (S.U ι) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) (LengthPreservingMonotoneMap.comp _ _) (fun x => ?_) x).symm
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine S'.cls_le (.of_forall fun j => ?_)
    rw [S'.e_gr _ _ _ fun a a' e => congrArg (π' j) (k j a a' e), D.e_v, D.e_v, S.e_gr _ _ _ fun a a' e => congrArg (π j) (k j a a' e),
      S.e_gr (d j) ((1 : Rg G ι) j) _ fun _ _ _ => rfl]
    refine iSup_le fun a => le_trans ?_ ((D.r_act j _ (ρ j a) _).ge.trans ((D.r j _).monotone
      (le_grR (α := S.a j) (d := d j) (ρ := fun a => π j (ρ j a)) (S := S.e (x j)) a)))
    exact Hom.mono _ ((Sub.map_mono _ inf_le_left).trans ((D.map_coordinateProjection_le (d j · = d j a) _).trans
      ((D.r j _).monotone (map_projection_gradedTranslateSubmodule_le_piece (α := S.a j) (d j) (d j a) (S.e (x j))))))
  into ι κ 𝒱 x y h c' c l := by
    obtain ⟨u, a, k⟩ := h c' c l
    refine ⟨fun j => (D.v ι j).f (u j), ((um (S.U ι) (S'.U ι) (D.v ι)).f.monotone a).trans_eq (ultraproductMap_class _ _ _ _), le_trans (S'.cls_le (.of_forall fun j => S'.hull_le.2 ?_))
      ((ultraproductMap_class (S.U κ) (S'.U κ) (D.v κ) _).ge.trans ((um (S.U κ) (S'.U κ) (D.v κ)).f.monotone k))⟩
    rintro _ ⟨g, θ, m, rfl⟩
    simp only [D.e_v, ← D.r_act]
    exact (D.r_map j θ _).trans ((D.r j _).monotone (S.le_hull 𝒱 u m))
  pc ι ν x y p := p.map (fun j _ => D.v ι j) (um (S.U _) (S'.U _) (D.v (ι.mul ν))) fun u => (ultraproductMap_class _ _ _ _).trans
    (congrArg (S'.U _).cls (funext fun j => S'.ext' ((D.e_v _).trans ((congrArg _ (S.e_pi' (u j))).trans ((D.r_pi _).trans
      ((S'.e_pi' fun q => (D.v ι j).f (u j q)).trans (congrArg Sub.pi (funext fun q => D.e_v _))).symm)))))
end Dg
theorem gradingProjectionStatement_holds : GradingProjectionStatement := fun D => D.laws

end JetModuleSystems
