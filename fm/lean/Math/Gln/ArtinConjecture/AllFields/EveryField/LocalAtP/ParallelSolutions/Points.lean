import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open RankInduction₂.Rep (loc_co_map loc_co_of loc_map_of IsProblem ideal)
variable {p : ℕ} [Fact p.Prime] {O B U J : Type} [CommRing O]

instance (priority := 10) Tr.isScal [h : IsCoef p O] : IsScal p O :=
  have : IsDiscreteValuationRing O := ((IsDiscreteValuationRing.TFAE O
    (by simp [isField_iff_maximalIdeal_eq, h.maximalIdeal_eq, NeZero.ne p])).out 1 5).2 (⟨_, h.maximalIdeal_eq⟩ : (maximalIdeal O).IsPrincipal)
  { toIsCNL := h.toIsCNL, p_mem := h.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _) }

variable [IsScal p O] {D : Setting p} {n : ℕ} {d : Exp J n} {H : Subgroup (𝔾 p)} {S : D.K.Lev} [CommRing B] [Algebra O B] [CommRing U] [Algebra O U] [IsLocalRing U]

theorem Pl.uP_mem (f : PlainUniversalRing O D J n →ₐ[O] U) [IsLocalHom f] (a) : ((uP O D J n).map f).co a ∈ maximalIdeal U := by
  rw [co_map, uP, co_of]; exact RankInduction₂.Rep.X_mem f a

theorem Pl.uQ_map_co_mem_maximalIdeal (f : PlainLocalUniversalRing O D J n →ₐ[O] U) [IsLocalHom f] (a) : ((uQ O D J n).map f).co a ∈ maximalIdeal U := by
  rw [loc_co_map, uQ, loc_co_of]; exact RankInduction₂.Rep.X_mem f _

theorem Pl.uP_mem' (a) : (uP O D J n).co a ∈ maximalIdeal _ := by rw [uP, co_of]; exact Ser.X_mem a

variable [AnalyticLocalRing O U]

theorem Pl.map_hom {P : Pl D J n U} (h : ∀ a, P.co a ∈ maximalIdeal U) : (uP O D J n).map (P.hom O) = P :=
  co_inj.2 fun a => by rw [co_map, uP, co_of, hom, Ser.ev_X h]

theorem Pl.hom_map (f : PlainUniversalRing O D J n →ₐ[O] U) [IsLocalHom f] : ((uP O D J n).map f).hom O = f :=
  (Ser.hom_ext f _ fun a => by rw [hom, Ser.ev_X (uP_mem f), co_map, uP, co_of]).symm

variable [Fintype J] (ok : d.Ok)
include ok
namespace Exp.Ok

variable (O S) in
theorem problem (le : D.K.G ≤ H) : IsProblem p fun B _ _ (f : PlainUniversalRing O D J n →ₐ[O] B) => ((uP O D J n).map f).Units d → IsPlainSolution d H B S ((uP O D J n).map f) where
  map {_ _} _ _ _ _ _ _ f g _ h u :=
    have u : ((uP O D J n).map f).Units d :=
      ⟨fun v a => ok.unit_of_map g.toRingHom (u.c v a), fun a => ok.unit_of_map g.toRingHom (u.r a), fun v => ok.unit_of_map g.toRingHom (u.j v)⟩
    ((h u).map ok g.toRingHom (·.localHom _) u.j :)
  sep g s h u := .of_maps ok (fun i => (g i).toRingHom) s.eq s.cont u fun i => h i (u.map (g i).toRingHom :)
  triv f _ z _ := by simpa only [uP, Pl.map_of, z] using IsPlainSolution.zero ok
  rigid := (Tr.rigid_isPlainSolution S ok le).imp fun s r B _ _ _ f ch nil m h => by
    have m (a) : ((uP O D J n).map f).co a ∈ maximalIdeal B := by rw [Pl.co_map, uP, Pl.co_of]; exact m a
    simpa only [uP, Pl.co_map, Pl.co_of] using r B _ ch nil m (h (ok.units m))

variable (O D H) in
theorem problem_loc : IsProblem p fun B _ _ (f : PlainLocalUniversalRing O D J n →ₐ[O] B) =>
    LocUnits d ((uQ O D J n).map f) (fun a => f (Ser.X O (.inr a))) → IsPlainLocalData d H B ((uQ O D J n).map f) fun a => f (Ser.X O (.inr a)) where
  map g _ h u := ((h fun v a => ok.unit_of_map g.toRingHom (u v a)).map ok g.toRingHom (·.localHom _) :)
  sep g s h u := .of_maps ok (fun i => (g i).toRingHom) s.eq s.cont u fun i => h i fun v a => ((u v a).map (g i).toRingHom :)
  triv f _ z _ := by simpa only [uQ, loc_map_of, z] using IsPlainLocalData.zero ok
  rigid := by
    obtain ⟨s, r⟩ := Tr.rigid_isPlainLocalData D H ok
    refine ⟨s.disjSum .univ, fun B _ _ _ f ch nil m h z => Sum.forall.2 ⟨?_, fun a => z _ (by simp)⟩⟩
    have m (a) : ((uQ O D J n).map f).co a ∈ maximalIdeal B := by rw [loc_co_map, uQ, loc_co_of]; exact m _
    have := r B _ ch nil m ⟨_, h (ok.locUnits m)⟩
    simp only [uQ, loc_co_map, loc_co_of] at this
    exact this fun a m => z _ (by simpa using m)

theorem plainSolutionIdeal_def : plainSolutionIdeal O d H S = ideal fun B _ _ f => ((uP O D J n).map f).Units d → IsPlainSolution d H B S ((uP O D J n).map f) := by
  unfold plainSolutionIdeal Ser.cut ideal
  refine iInf_congr fun B => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun f => iInf_congr fun _ => iInf_congr_Prop ?_ fun _ => rfl
  exact ((imp_iff_right (ok.units (Pl.uP_mem f))).trans (by rw [uP, Pl.map_of])).symm

theorem plainLocalIdeal_def : plainLocalIdeal O D d H = ideal fun B _ _ (f : PlainLocalUniversalRing O D J n →ₐ[O] B) =>
    LocUnits d ((uQ O D J n).map f) (fun a => f (Ser.X O (.inr a))) → IsPlainLocalData d H B ((uQ O D J n).map f) fun a => f (Ser.X O (.inr a)) := by
  unfold plainLocalIdeal Ser.cut ideal
  refine iInf_congr fun B => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun f => iInf_congr fun _ => iInf_congr_Prop ?_ fun _ => rfl
  exact ((imp_iff_right (ok.locUnits (Pl.uQ_map_co_mem_maximalIdeal f))).trans (by rw [uQ, loc_map_of])).symm

theorem plainSolutionIdeal_le_comap [IsCNL B] {P : Pl D J n U} (m : ∀ a, P.co a ∈ maximalIdeal U) (f : U →ₐ[O] B) [IsLocalHom f] (s : IsPlainSolution d H B S (P.map f.toRingHom)) :
    plainSolutionIdeal O d H S ≤ (RingHom.ker f).comap (P.hom O) := by
  have l := (Ser.isLocalHom_iff (P.hom O)).2 fun a => by rw [Pl.hom, Ser.ev_X m]; exact m a
  have : IsLocalHom (f.comp (P.hom O)) := ⟨fun a u => l.1 a (u.of_map f _)⟩
  rw [← Pl.map_hom (O := O) m] at s
  exact ok.plainSolutionIdeal_def.trans_le (RankInduction₂.Rep.ideal_le (f.comp (P.hom O)) fun _ => s)

theorem plainSolutionIdeal_le_cut {σ : Type} {Φ} {P : Pl D J n (Ser O σ)} (m : ∀ a, P.co a ∈ maximalIdeal _)
    (s : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f], Ser.cut O Φ ≤ RingHom.ker f → IsPlainSolution d H B S (P.map f.toRingHom)) :
    plainSolutionIdeal O d H S ≤ (Ser.cut O Φ).comap (P.hom O) :=
  Ideal.map_le_iff_le_comap.1 (RankInduction₂.Rep.le_ideal (Φ := fun B _ _ f => Φ B fun i => f (Ser.X O i)) fun B _ _ _ f _ h =>
    Ideal.map_le_iff_le_comap.2 (ok.plainSolutionIdeal_le_comap m f (s B f (RankInduction₂.Rep.ideal_le (Φ := fun B _ _ f => Φ B fun i => f (Ser.X O i)) f h))))

end ArtinAllFields.EF.LocalAtP.Exp.Ok
