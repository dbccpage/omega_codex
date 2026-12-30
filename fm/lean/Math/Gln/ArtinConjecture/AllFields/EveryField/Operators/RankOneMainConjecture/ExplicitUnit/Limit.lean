import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.LimitOfMeasures
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Defs
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open scoped Classical Matrix PowerSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Gal (wildLev)
open scoped An Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {X S T : F.Lev} {R W G H : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing W] [IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
open Pat (OO ultraLimitHom)
variable (hK : IsFixedField F.G) {θ : Sys F W} {Θ : Sys F R} (y : UltraRing W →+* R) [IsLocalHom y]
  (one : ∀ (c : ThetaCoefficientIndex F) c', c.S = T → c.Terms c' → c.of Θ = y (UltraRing.mk fun m => (c' m).of θ))
include hK one

open DeterminantLimit in
theorem measureRingMap_eq_theta_of_isLim {Q} (st : Stages T Q) {a : 𝔸 _ T.LevelClassGroup} (h : IsLim (fun m => θ (Q m)) a) : measureRingMap y a = Θ T := Interpolation₂.amap_eq_amap_of_co_eq (f := y) (f' := .id R) (b := Θ T) (a := a) (fun U g k => by
  obtain ⟨s, e⟩ := (test hK st U).exists_seq g
  have c {R : Type} [CommRing R] [IsCNL R] (a : 𝔸 R T.LevelClassGroup) : co a U g k = co a U (cl _ _ (ofSeq p s)) k :=
    congrArg (fun q => ((Iwasawa.proj U a).coeff q).coeff k) e.symm
  have ker := test_ker hK st U
  generalize test hK st U = τ at ker
  rw [c, c, (h U (fun m => openKernel (τ.f m)) (fun t => ae_iff.2 ((τ.lim' hK t).mono fun m e => by rw [mem_openKernel, ker, e])) s).2]
  refine (one ⟨T, U, _, k⟩ (fun m => ⟨Q m, openKernel (τ.f m), cl _ _ (ofAbsGaloisRat p (s m)), k⟩) rfl ⟨st, fun _ => rfl, fun t => ae_iff.2 ?_⟩).symm
  filter_upwards [τ.lim' hK t, τ.lim' hK s] with m a b
  simp only [ThetaCoefficientIndex.Mem]; rw [mem_openKernel, ker, map_div, map_div, a, b]; rfl) |>.trans <| by
    rw [measureRingMap, show 𝕆.map (.id R) = .id _ from RingHom.ext fun _ => 𝕆.ext fun _ => 𝕆.coeff_map .., mapCoeff_id]

theorem limit (fx : ∀ w ∈ X, w.IsFixed) (ne : (tames X).Nonempty) (le : X ≤ T) {j} {c : Conds B F Unit _} (good : Det.Good t j (1 : MatRep F.G Unit W) c) {b}
    (sel : ∀ S, Mod X S → ∃ u, IsUnit u ∧ θ S = inc W _ u * glob X S b * xi₁ c S) (f : W →+* R) [IsLocalHom f] (hf : y.comp (algebraMap W _) = f) :
    ∃ u, IsUnit u ∧ Θ T = inc R _ u * glob X T (measureRingMap f b) * xi₁ (c.map (measureRingMap f)) T := by
  have s0 : Small X (1 : MatRep F.G Unit W) := ⟨.one (PComplete.mem_maximalIdeal p W), by simp, ne⟩
  have s1 := s0.mono le
  obtain ⟨d, -, hd⟩ := good.xi_eq s0 X
  obtain ⟨Q, st⟩ := exists_stages hK T
  have md := (stages_const hK fx).mod hK st le
  choose! u hu sel using sel
  obtain ⟨v, l1, hv⟩ := exists_isLim_inc hK st fun m => u (Q m)
  obtain ⟨w, hw, l3⟩ := isLim_Xi B t j hK st (x' := fun _ => (1 : MatRep F.G Unit W)) s1 (md.mono fun _ h => s0.mono h.1) (fun s i k e =>
    (DeterminantLimit.ae_iff.1 (DeterminantLimit.ofSeq_mem hK (s := s))).mono fun m h => by simp [MatRep.extZero, h]) (.of_forall fun _ _ => rfl) s0 fx
  have lim : IsLim (fun m => θ (Q m)) _ := DeterminantLimit.lim_congr hK st (DeterminantLimit.lim_mul hK st (DeterminantLimit.lim_mul hK st l1 (DeterminantLimit.lim_glob hK st fx le b)) (DeterminantLimit.lim_mul hK st (DeterminantLimit.lim_glob hK st fx le d) l3))
    (md.mono fun m h => by rw [sel _ h, xi₁, hd _ (s0.mono h.1)])
  obtain ⟨x, hx, e⟩ := Det.xi_hom s1.isRep_universalTwist₂ s1.3 (fun v => (good.glob s1 v).1) _ (Det.measureRingMap_comp_inc f) (Det.universalTwist_map f ..)
  rw [hd T s1, Det.conds_map, show (measureRingMap f).comp (glob (wildLev F) T) = (glob (wildLev F) T).comp (measureRingMap f) from RingHom.ext fun _ => (push_mapCoeff ..).symm,
    ← Det.conds_map, Interpolation₂.one_map, RingHom.map_mul, CoreGluing.MemberSystems.amap_glob_comm] at e
  refine ⟨_, (((hv.2 (md.mono fun _ => hu _)).map (Det.imap T.LevelClassGroup y)).mul (hw.map (Det.imap T.LevelClassGroup y))).mul hx, ?_⟩
  have key {A : Type} [CommRing A] (v w b : A) {d Ξ x ξ : A} (e : d * Ξ = x * ξ) : v * b * (d * (w * Ξ)) = v * w * x * b * ξ := by linear_combination v * w * b * e
  have i (a) : measureRingMap y (inc _ T.LevelClassGroup a) = inc R _ (Det.imap T.LevelClassGroup y a) := RingHom.congr_fun (Det.measureRingMap_comp_inc y) a
  rw [← measureRingMap_eq_theta_of_isLim hK y one st lim]
  simp only [RingHom.map_mul, CoreGluing.MemberSystems.amap_glob_comm, DeterminantLimit.measureRingMap_measureRingMap_of_comp_eq _ y f hf, i]
  exact key _ _ _ e

end ArtinAllFields.EF.MC.ExplicitLocalUnit
