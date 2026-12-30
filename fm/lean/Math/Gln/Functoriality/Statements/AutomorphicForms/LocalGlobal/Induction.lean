import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace WeilDeligneDictionary
namespace GlobalInductionFinitePlace
theorem over_mover {x y : WeilDeligneTheory.Pt} {s : CharactersWithLocalConditions.G} (h : WeilDeligneTheory.Ov x y s) : WeilDeligneTheory.Ov x y (WeilDeligneTheory.mv x y) :=
  have H := WeilDeligneTheory.weil.mv x y h.le h.mid.ov
  ⟨h.le, H.1, H.2⟩
theorem cast_sum {ι : Type} [Fintype ι] {x x0 : WeilDeligneTheory.Pt} (h : x = x0) (φ : WeilDeligneTheory.Par x) (ψ : ι → WeilDeligneTheory.Par x) (ψ0 : ι → WeilDeligneTheory.Par x0)
    (H : ∀ i, h ▸ ψ i = ψ0 i) (E : h ▸ φ = ∑ i, ψ0 i) : φ = ∑ i, ψ i := by
  subst h
  exact E.trans (Finset.sum_congr rfl fun i _ => (H i).symm)
theorem cast_ind (hI : Indep) {x x0 y y0 : WeilDeligneTheory.Pt} (h : x = x0) (h' : y = y0) {s : CharactersWithLocalConditions.G} (o : WeilDeligneTheory.Ov x y s) (φ : WeilDeligneTheory.Par y)
    (φ0 : WeilDeligneTheory.Par y0) (E : h' ▸ φ = φ0) : h ▸ AutomorphicRepresentationsGL.indP x y s φ = AutomorphicRepresentationsGL.indP x0 y0 (WeilDeligneTheory.mv x0 y0) φ0 := by
  subst h h' E
  exact congrFun (hI.2.1 x y _ _ o (over_mover o)).2 φ
section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (c : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a))
include c
theorem exists_over_of_compatible_points (hI : Indep) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : Ext (lf v) (lf w)) (he : e.Over) (M : LocalFieldModel (lf v)) (M' : LocalFieldModel (lf w))
    (p : M.pt = ptOf s v) (p' : M'.pt = ptOf σ w) (x : Ext' s M) (x' : Ext' σ M') : ∃ t, LocalCorrespondence.ModelLiesOver e M M' t := by
  obtain ⟨t, ht⟩ := hI.1 (lf w).Kb (e.b.toRingHom.comp M.ι) M'.ι
  have q : M.pt.k = f := by rw [p]; rfl
  have q' : M'.pt.k = k := by rw [p']; rfl
  have le : M.pt.k ≤ M'.pt.k := by rw [q, q']; exact h
  refine ⟨t, le, ?_, ht⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => M'.ι.injective ?_
  have hb : z ∈ f := q ▸ hz
  have h1 := M.alg ⟨z, hz⟩
  have h2 := M'.alg ⟨z, le hz⟩
  rw [x ⟨z, hz⟩ ⟨z, hb⟩ rfl] at h1
  rw [x' ⟨z, le hz⟩ (AutomorphicRepresentationsGL.incl h ⟨z, hb⟩) rfl, c, ← he, ← e.comm, ← h1] at h2
  exact (ht z).symm.trans h2.symm
theorem under_iff (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) : w.under (𝓞 F) = v ↔ AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE s v) (AutomorphicRepresentationsGL.plE σ w) := by
  have key : ∀ a : 𝓞 f, RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) a) =
      algebraMap (𝓞 F) (𝓞 K) (RingOfIntegers.mapRingHom s.toRingHom a) := fun a => RingOfIntegers.ext (c a)
  have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F))) (AutomorphicRepresentationsGL.plE σ w) := by
    refine Ideal.ext fun a => ?_
    rw [Ideal.mem_comap, AutomorphicRepresentationsGL.over_placeTransport σ w, AutomorphicRepresentationsGL.over_placeTransport s _, key]
    exact Iff.rfl
  constructor
  · rintro rfl; exact o
  · intro o'
    exact (AutomorphicRepresentationsGL.plE s).injective (IsDedekindDomain.HeightOneSpectrum.ext (o.symm.trans o'))
theorem indFin_eq (φ' : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u)) (v : RamanujanSelberg.Pl F) [Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}] :
    AutomorphicRepresentationsGL.indFin h φ' (AutomorphicRepresentationsGL.plE s v) = ∑ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v},
      AutomorphicRepresentationsGL.indP (ptOf s v) (ptOf σ w.1) (WeilDeligneTheory.mv (ptOf s v) (ptOf σ w.1)) (φ' (AutomorphicRepresentationsGL.plE σ w.1)) := by
  unfold AutomorphicRepresentationsGL.indFin
  refine (Finset.sum_bij (fun w _ => AutomorphicRepresentationsGL.plE σ w.1) ?_ ?_ ?_ ?_).symm
  · intro w _
    exact (Set.Finite.mem_toFinset _).2 ((under_iff h s σ c v w.1).1 w.2)
  · intro a _ b _ E
    exact Subtype.ext ((AutomorphicRepresentationsGL.plE σ).injective E)
  · intro u hu
    obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective u
    exact ⟨⟨w, (under_iff h s σ c v w).2 ((AutomorphicRepresentationsGL.finite_placeLiesOver h _).mem_toFinset.1 hu)⟩, Finset.mem_univ _, rfl⟩
  · intro w _
    rfl
end
end GlobalInductionFinitePlace
open GlobalInductionFinitePlace in
theorem gInd : LocalModelExistence → Indep → ModelExtensionCompat → LocalCorrespondence.ParameterInductionCompat → CompletionExtensionExistence → GlobalInductionCompat := by
  intro hM hI hO hP _ f k _ _ F K _ _ _ _ _ h s σ c φ' v _ e m n V U hV hU
  obtain ⟨M, p, x⟩ := hM f F s v
  choose M' p' x' using fun w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} => hM k K σ w.1
  choose t ht using fun w => exists_over_of_compatible_points h s σ c hI (e w) (hV w).1 M (M' w) p (p' w) x (x' w)
  refine (hP _ M _ _ e M' t ht m n V U).2 ?_
  refine cast_sum p _ _ _ (fun w => cast_ind hI p (p' w) (hO _ _ _ _ _ _ (ht w)).1 _ _ ((hV w).2 _ (p' w) (x' w))) ?_
  exact (hU M p x).trans (indFin_eq h s σ c φ' v)
end WeilDeligneDictionary
