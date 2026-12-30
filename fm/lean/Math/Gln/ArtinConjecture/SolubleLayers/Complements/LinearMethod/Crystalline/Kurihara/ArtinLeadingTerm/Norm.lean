import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.ArtinLeadingForms.LevelRaising
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.Root.ArtinLeadingForms
open Lines Filter Topology
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {S T : Lev D.K} {v w : Place p}

variable [Fam.IsIso D.B] (hV : Z.V.Laws)
include hV

theorem Θ_step (h : D.pR ⊆ T.S) (n : w ∉ T.S) (e : S.S = T.S ∪ w.prime D.K) (le : T.S ⊆ S.S) {φ : D.GK} (hφ : w.IsFrob D.K φ) (t) :
    Fam.down D.B le_rfl le (.id Z.Λ) (Z.V.Θ Z.X 1 S.S t) = Fam.eul _ (Z.H w) (toCl _ T.S φ) * Z.V.Θ Z.X 1 T.S t :=
  (Z.carries.has S.S (h.trans le)).norm hV n e hφ (Z.carries.has T.S h) (Z.carries.euler w (mt (h ·) n)) le t

theorem prim_up (h : D.pR ⊆ T.S) (le : T.S ⊆ S.S) (ne : ∀ w ∈ S.S \ T.S, ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ellRestrict D.K φ ≠ 1) {t}
    (pr : (Z.V.Θ Z.X 1 T.S t).Primitive) : (Z.V.Θ Z.X 1 S.S t).Primitive := by
  refine ascend (P := fun S => (Z.V.Θ Z.X 1 S.S t).Primitive) le pr fun U V s w m n e pr => ?_
  obtain ⟨φ, hφ⟩ := w.exists_isFrob D.K
  lift φ to D.K.toSubgroup using hφ.1
  have := (Fam.edge D.B D.K U.S).primitive_mul.2 ⟨primitive_eul _ (Z.carries.euler w (mt (h ·) m.2)).coeff_zero (g := toCl _ U.S φ)
    (by rw [Base.edge_ℓ, Base.HasEll.ellOn_apply]; exact ne w m φ hφ), pr⟩
  rw [← Θ_step Z hV (h.trans s) n e (e ▸ Set.subset_union_left) hφ] at this
  exact Edge.primitive_of_map _ _ this

theorem z_step (h : L.T ⊆ T.S) (n : w ∉ T.S) (e : S.S = T.S ∪ w.prime D.K) (le : T.S ⊆ S.S) {φ : D.GK} (hφ : w.IsFrob D.K φ)
    (ψ : Chars (Cl D.K.toSubgroup T.S) C) {δ} (hδ : δ = Multivectors.blk (Multivectors.base D.basic 1 Z.η) (Multivectors.localToClassGroup D.B D.K T.S) ψ)
    (off : ∀ v i, Blk.Off (δ v i)) : Z.Z.z S.S (ψ.comp (Cl.map le_rfl le)) δ =
      ((Z.H w).map (Z.mv.ι.comp Z.mv.q)).eval (algebraMap C A (ψ (toCl _ _ φ))) • Z.Z.z T.S ψ δ := by
  have sub := (KuriharaTheta.pR_subset_level L).trans h
  have a := KuriharaTheta.wide Z L h
  have b := KuriharaTheta.wide Z L (h.trans le)
  have k := congrArg (Edge.spec _ Z.mv.q) (Θ_step Z hV sub n e le hφ true)
  rw [RingHom.map_mul, Edge.spec_map, ← Z.mv.Θ_eq _ a.sub, ← Z.mv.Θ_eq _ b.sub, Fam.eul, Edge.map_algebraMap, Iwasawa.push_id] at k
  rw [← Z.mv.S₀_eq] at a b
  have pt := Z.Z.point
  generalize hm : Iwasawa.mapCoeff (Cl D.K.toSubgroup T.S) Z.mv.q _ = m at k
  rw [Z.Z.norm a le (pt.hol_ev (p := p) m) ?_ ψ hδ off]
  · congr 1
    rw [← hm, ev_mapCoeff, ← (pt.comp Z.mv.q).evHom_apply (p := p), Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
    congr 1
    exacts [RingHom.ext fun _ => ev_algebraMap .., ev_of ..]
  filter_upwards [Edge.val_map (C := C) _ pt (Fam.isHom_map D.B (le_refl D.K) le) (.id _) ((Z.Z.hasΘ _ b).2 true),
    Edge.val_mul (C := C) _ pt (Bdry.isOver_algebraMap m) ((Z.Z.hasΘ _ a).2 true),
    (Fam.edge D.B D.K T.S).val_algebraMap (C := C) pt] with χ h1 h2 h3
  rw [← h3, ← h2, ← k, h1]; rfl

theorem z_up (h : L.T ⊆ T.S) (le : T.S ⊆ S.S) {l} (tame : IsTame (T := T) l) {χ} (off : ∀ v i, Blk.Off (Z.δ L χ v i))
    (ne : ∀ w ∈ S.S \ T.S, ∀ φ : D.GK, w.IsFrob D.K φ → l (toTorus _ _ φ) ≠ 1) :
    ∀ᶠ ξ in Disc.centre p C, ∀ ψ : Chars (Cl D.K.toSubgroup S.S) C, (∀ g, ψ (toCl _ _ g) = χ (L.tor g) * ξ (l (toTorus _ _ g))) →
      ∃ u, IsUnit u ∧ ∀ x, Z.Z.z S.S ψ (Z.δ L χ) x = u * Z.along L l χ ξ x := by
  let Ψ (ξ : Disc p C) : Chars (Cl D.K.toSubgroup T.S) C := (χ.comp (L.proj T) * ξ.comp l).comp (Torus.ofCl _ _)
  have eΨ (ξ : Disc p C) (g) : Ψ ξ (toCl _ _ g) = χ (L.tor g) * ξ (l (toTorus _ _ g)) := by rw [← KuriharaTheta.proj_apply L h]; rfl
  refine ascend (P := fun S => ∀ᶠ ξ in Disc.centre p C, ∀ ψ : Chars (Cl D.K.toSubgroup S.S) C, (∀ g, ψ (toCl _ _ g) = χ (L.tor g) * ξ (l (toTorus _ _ g))) →
      ∃ u, IsUnit u ∧ ∀ x, Z.Z.z S.S ψ (Z.δ L χ) x = u * Z.along L l χ ξ x) le (.of_forall fun ξ ψ e => ?_) fun U V s w m n eV ih => ?_
  · obtain rfl : ψ = Ψ ξ := DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun g => (e g).trans (eΨ ξ g).symm)
    exact ⟨1, isUnit_one, fun _ => (one_mul _).symm⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob D.K
  lift φ to D.K.toSubgroup using hφ.1
  have sub : U.S ⊆ V.S := eV ▸ Set.subset_union_left
  filter_upwards [ih, eventually_unit (P := (Z.H w).map (Z.mv.ι.comp Z.mv.q))
    (by rw [Polynomial.coeff_map, (Z.carries.euler w fun k => m.2 (h (KuriharaTheta.pR_subset_level L k))).coeff_zero, map_one]) (χ (L.tor φ)) (ne w m φ hφ)] with ξ ih un ψ e
  obtain ⟨θ, eθ⟩ : ∃ θ : Chars (Cl D.K.toSubgroup U.S) C, ∀ g, θ (toCl _ _ g) = χ (L.tor g) * ξ (l (toTorus _ _ g)) :=
    ⟨(Ψ ξ).comp (Cl.map le_rfl s), fun g => (cl_map ..).trans (eΨ ξ g)⟩
  obtain rfl : ψ = θ.comp (Cl.map le_rfl sub) := DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun g => (e g).trans ((cl_map ..).trans (eθ g)).symm)
  obtain ⟨u, hu, k⟩ := ih θ eθ
  refine ⟨_, un.mul hu, fun x => ?_⟩
  rw [z_step Z L hV (h.trans s) n eV sub hφ θ ?_ off, eθ, mul_assoc, ← k]; · rfl
  refine funext₂ fun v i => DFunLike.ext _ _ fun a => congrArg₂ (fun (a : Aˣ) (b : Cˣ) => a * Units.map (algebraMap C A).toMonoidHom b)
    (Z.η_eq v i a).symm ((eθ (D.B.loc D.K v.emb (art _ a))).trans ?_).symm
  rw [tame, map_one, mul_one]; rfl

end ArtinSoluble.L.Crys.Root.ArtinLeadingForms
