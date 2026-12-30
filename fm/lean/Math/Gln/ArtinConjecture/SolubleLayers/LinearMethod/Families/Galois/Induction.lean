import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Induction.ShapiroAboveP
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Cycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GeneratorExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.UniformBoundaryCondition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels
noncomputable section
namespace ArtinSoluble.L.Fam
open Rep IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]

namespace GalAux
scoped instance isCNL {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : CA.IsCNL (Iwasawa A G) := {}

variable {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

open Classical in
theorem of_halves {B : Base p} {K : LimitField p} {g : 𝔾 p} {R G : Type} [CommRing R] [Algebra A R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    {Fr : Blk.Frame (B.fld K g)} {D : Blk.Bd Fr} {E : Edge p G} {π} {j : Blk.Unr p →+* Λ} (H : CharacterCase.Halves D E π j)
    (J : Iwasawa Λ G →+* A) [IsLocalHom J] (F : E.𝔸 Λ →+* R) (hF : ∀ a, F (algebraMap _ _ a) = algebraMap A R (J a))
    (ρ : MatRep (B.fld K g).fixingSubgroup Unit A) (hρ : ∀ s, ρ s () () = J (Iwasawa.of Λ (π s))) :
    Ind.Free A (fun s => algebraMap A R (ρ s () ())) (fun σ => (H.c σ).mapRange F F.map_zero) ∧ ∃ d, C.Gal.IsLocDet A ρ d ∧ ∃ u : Aˣ, ∀ s,
      C.Gal.app (algebraMap A R ∘ d) (Option.elim' (.single s 1) fun σ => (H.c σ).mapRange F F.map_zero) = algebraMap A R (u * (ρ s () () - 1)) := by
  obtain ⟨d, hd, u, e⟩ := H.det
  have ap (s) : CharacterCase.locUniv Λ π s () () = Iwasawa.of Λ (π s) := by simp [CharacterCase.locUniv]
  have coc (l) := Ind.mem_cocycleFam_empty_iff.1 (H.memCocycleFam l)
  refine ⟨⟨fun σ => Finset.sum_eq_zero fun s hs => ?_, fun τ => ⟨fun s => ∑ l, F (H.m τ l) * algebraMap A R (J (H.z l s)),
    ⟨fun a b => ?_, .sum _ fun l _ => .mul (.const _) (((coc l).2.localHom J).algebraMap R)⟩, fun σ => ?_⟩⟩, J ∘ d, ?_, Units.map J u, fun s => ?_⟩
  · have : π s = 1 := Abelianization.commutator_subset_ker π.toMonoidHom (H.comm σ s (Finsupp.support_mapRange hs))
    simp [hρ, this]
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hρ]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (coc l).1 a b
    simp only [ap] at this
    simp only [this, map_add, map_mul]; ring
  · simp only [Ind.val_sum, ← hF, Ind.val_map, ← map_mul, ← map_sum]
    exact (congrArg F (H.dual σ τ)).trans (by simp)
  · rw [show ρ = (CharacterCase.locUniv Λ π).map J from MonoidHom.ext fun s => Matrix.ext fun _ _ => (hρ s).trans (congrArg J (ap s).symm)]
    exact CharacterCase.locDet_extend hd J
  · rw [show algebraMap A R ∘ J ∘ d = F ∘ algebraMap _ _ ∘ d from funext fun _ => (hF _).symm, ← Ind.Sites.map_app, e, hF, hρ]; simp

section
variable (B : Base p) {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] (i : Λ →+* A) [IsLocalHom i] (le : L₁ ≤ L)
  (ψ : Cl L₁.toSubgroup (pPlaces p) →* Aˣ) (hψ : ∀ g, (ψ g : A) - 1 ∈ maximalIdeal A) (S T : Set (Place p))
  [Fact (IsLevel L.toSubgroup S)] [k : Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L.toSubgroup T)] [k' : Fact (IsLevel L₁.toSubgroup T)]

theorem exists_base : ∃ J : Iwasawa Λ (Cl L₁.toSubgroup S) →+* Iwasawa A (Cl L.toSubgroup S), IsLocalHom J ∧
    (∀ a, induce (S := S) B i le ψ hψ (algebraMap _ _ a) = algebraMap _ _ (J a)) ∧ ∀ g, J (Iwasawa.of Λ (toCl _ S g)) =
      Iwasawa.of A (toCl _ S (Subgroup.inclusion le g)) * algebraMap A _ (ψ (toCl _ _ g)) := by
  refine ⟨(Iwasawa.push A (Cl.map (K := L.toSubgroup) le (subset_refl S))).toRingHom.comp
    ((Edge.twist₀ (p := p) (ψ.comp (Cl.map le_rfl k.1.pPlaces_subset).toMonoidHom) fun _ => hψ _).comp (Iwasawa.mapCoeff _ i)),
    ⟨fun a u => ?_⟩, fun a => ?_, fun g => ?_⟩
  · exact isUnit_of_map_unit (Iwasawa.mapCoeff _ i) _ ((MulEquiv.isUnit_map (F := _ ≃ₐ[A] _) _).1 ((Iwasawa.isLocalHom_push (A := A) _).1 _ u))
  · simp
  · simp [mul_comm]

theorem down_induce (h : S ⊆ T) (x) :
    down B le_rfl h (.id A) (induce (S := T) B i le ψ hψ x) = induce (S := S) B i le ψ hψ (down B le_rfl h (.id Λ) x) := by
  simp only [induce, RingHom.comp_apply, down]
  rw [Edge.spec_map, Shear.twist_map _ _ (η := ψ.comp (Cl.map le_rfl k'.1.pPlaces_subset).toMonoidHom) (fun _ => hψ _) _
    ((toCl_surjective _ _).forall.2 fun g => by simp)]
  have (M : LimitField p) [B.Over M.toSubgroup] (U) [Fact (IsLevel M.toSubgroup U)] (a : L₁ ≤ M) (b : M ≤ L) (c : S ⊆ U) (d : U ⊆ T) (x) :
      down B b c (.id A) (down B a d (.id A) x) = down B le h (.id A) x := by
    have e : (Cl.map (K := L.toSubgroup) b c).comp (Cl.map (K := M.toSubgroup) a d) = Cl.map le h :=
      ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 fun g => by simp; rfl)
    rw [Edge.map_map _ _ _ _ (e ▸ isHom_map B le h)]; congr 2
  rw [this L T le le_rfl h subset_rfl, this L₁ S le_rfl le subset_rfl h]
end

variable (D : Setting p)

scoped instance act : MulAction D.K.toSubgroup (ZMod p) where
  smul g := D.act g
  one_smul := D.act_one
  mul_smul g h := D.act_mul (D.K_le_F g.2) (D.K_le_F h.2)

def sites : Ind.Sites D.K (RotationKernelField D) (ZMod p) fun v : D.B.PrimesAboveP (RotationKernelField D) => v.K.fixingSubgroup where
  o := 0
  le := rotationKernelField_le D
  mem g := (show D.act g 0 = 0 ↔ D.rot g = 0 by simp [R.Setting.act]).trans (and_iff_right g.2).symm
  trans i := (D.rot_surj (-i)).elim fun g h => ⟨⟨g, D.Kω_le_K h.1⟩, (D.act_Kω h.1 i).trans (by simp [h.2])⟩
  w v := D.B.place v.emb
  reps := D.B.isReps _
  δ v := (CharacterCase.HalfMap.exists_equiv D.B (RotationKernelField D) v.emb).choose
  split _ _ h := ⟨h.2, (D.mem_K1.1 (D.K1_split _ (D.B.place_mem _) ⟨h.1, D.K_le_F h.2⟩)).2⟩

theorem γ_eq (v s) : (sites D).γ v s = D.B.loc (RotationKernelField D) v.emb s := Subtype.ext ((CharacterCase.HalfMap.exists_equiv D.B (RotationKernelField D) v.emb).choose_spec s)

theorem half_eq : half D.K (ZMod p) = (RotationKernelField D).toSubgroup.index / 2 := by
  have : MulAction.IsPretransitive D.K.toSubgroup (ZMod p) := ⟨fun i j =>
    (D.rot_surj (j - i)).elim fun g h => ⟨⟨g, D.Kω_le_K h.1⟩, (D.act_Kω h.1 i).trans (by simp [h.2])⟩⟩
  rw [← Subgroup.relIndex_mul_index (sites D).le, Subgroup.relIndex,
    ← show MulAction.stabilizer _ (0 : ZMod p) = (RotationKernelField D).toSubgroup.subgroupOf D.K.toSubgroup from Subgroup.ext (sites D).mem,
    MulAction.index_stabilizer_of_transitive, half, Nat.card_eq_fintype_card,
    Nat.mul_div_assoc _ (D.B.index_EL_eq_two ▸ Subgroup.index_dvd_of_le (D.isOver D.K_le_kF).1)]

def list {C} (Y : RankOneConditions D.B (RotationKernelField D) C) : Bool × Fin (half D.K (ZMod p)) ≃ Σ v : D.B.PrimesAboveP (RotationKernelField D), Emb p v.K :=
  .ofBijective (fun k => (Y.e (!k.1) (finCongr (half_eq D) k.2)).map id fun _ => Subtype.val) <| by
    have sd {t} (x : Σ v : D.B.PrimesAboveP (RotationKernelField D), cmType v.K t) : side x.2.1 = t := (Finset.mem_filter.1 x.2.2).2
    refine ⟨fun ⟨t, i⟩ ⟨u, j⟩ e => ?_, fun ⟨v, σ⟩ =>
      ⟨(!side σ, (finCongr (half_eq D)).symm ((Y.e (!!side σ)).symm ⟨v, σ, by simp [cmType]⟩)), by simp only [Equiv.apply_symm_apply]; rfl⟩⟩
    obtain rfl : t = u := Bool.not_inj ((sd _).symm.trans ((congrArg (side ·.2) e).trans (sd _)))
    simpa using Function.injective_id.sigma_map (fun _ => Subtype.val_injective) e

end GalAux
open GalAux
variable {D : Setting p} {V : MatRep D.GK (ZMod p) A} {b : Bool} {Θ Θ' : ∀ T [Fact (IsLevel D.K.toSubgroup T)], Bool → (edge D.B D.K T).𝔸 A}

def GalSys.congr (X : GalSys D V b Θ) (e : ∀ S [Fact (IsLevel D.K.toSubgroup S)], D.pR ⊆ S → ∀ t, Θ' S t = Θ S t) : GalSys D V b Θ' :=
  ⟨X.c, X.lower, X.indep, X.volume, fun S k h n => by simpa only [e S (Set.union_subset k.1.pPlaces_subset h)] using X.det S h n⟩

theorem GalSys.isGalois (X : GalSys D V b Θ) : Fam.IsGalois D V b Θ := fun S _ h => ⟨X.c S, X.indep S, fun T _ le n =>
  let ⟨M, _, a, _⟩ := X.det T (h.trans le) n
  ⟨⟨M.z, M.mem, M.n, _, _, M.presents.base_symbol _⟩, X.c T, fun k =>
    ⟨(X.indep T).elim fun _ h => Submodule.subset_span ⟨_, h.1 k⟩, X.lower S T le k⟩, a⟩⟩

variable (D V b) in
theorem edgeRep_down {S T} [Fact (IsLevel D.K.toSubgroup S)] [Fact (IsLevel D.K.toSubgroup T)] (le : S ⊆ T) :
    (edgeRep D V b T).map (down D.B le_rfl le (.id A)) = edgeRep D V b S := MonoidHom.ext fun g => Matrix.ext fun i j => by
  refine (Edge.map_algebraMap ..).trans (congrArg (algebraMap _ _) ?_)
  simp [MatRep.twistBy_apply, -MatRep.twist_apply]

end ArtinSoluble.L.Fam
