import Gln.GaussianModel.FormsAsCovers.Period.Places.OrdinaryPrimes
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ThetaProfileExamples
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ChebotarevCovers

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Graph.Base Filter Topology NumberField LanglandsGroupTheory
open Maass.Legs (Restricts)

variable {L : Lin} [World L] [Arith L] {Y Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y}
  {n : ℕ} [HasField n] (abs : IsAbsolute W) (Λ : Labels W (Fld n))
include abs

theorem exists_restriction (M : Integers.Cover (thetaCode L) Y) (lie : Y.Lie) : ∃ (Y' : GaussianFoundations.Flow) (M' : Integers.Cover (thetaCode L) Y') (Γ : Labels M' (Fld n))
    (q : flow Λ →ₜ* flow Γ), Fast.IsRestriction q ∧ Y'.Lie ∧ M.field ≤ M'.field := by
  obtain ⟨⟨g, res⟩, ⟨U, u, few⟩, V, v, few'⟩ := And.intro (Maass.Legs.exists_restricts W M (abs.le M)) (And.intro lie (lie_ideleClasses (E := Fld n)))
  obtain ⟨Y', M', f, lie', r, ker, field⟩ := Maass.Legs.ReciprocityClassField.ClassField.exists_lie_sub W (inter_mem ((map_continuous g).tendsto' 1 1 (map_one g) u)
    (Λ.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1 : Λ.group)) ((map_continuous Λ.cls).tendsto' 1 1 (map_one _) v)))
  have inside : f.toMonoidHom.ker ≤ Λ.group := fun z m => let ⟨w, _, e⟩ := (ker z m).2; e ▸ w.2
  have opens := MonoidHom.isOpenMap_of_sigmaCompact f.toMonoidHom f.surjective f.continuous
  let π := f.toMonoidHom.subgroupMap Λ.group
  have cont : Continuous π := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have onto := f.toMonoidHom.subgroupMap_surjective Λ.group
  obtain ⟨cls, eq⟩ : ∃ cls : Λ.group.map f.toMonoidHom →* _, ∀ w, cls (π w) = Λ.cls w := ⟨π.liftOfSurjective onto ⟨Λ.cls.toMonoidHom, (Subgroup.map_eq_bot_iff _).1 <|
    few' _ (Set.image_subset_iff.2 fun w m => let ⟨_, k, e⟩ := (ker w (congrArg Subtype.val m)).2; Subtype.ext e ▸ k)⟩,
    π.liftOfRightInverse_comp_apply _ _ _⟩
  have mem {z} : f.toMonoidHom z ∈ Λ.group.map f.toMonoidHom ↔ z ∈ Λ.group := SetLike.ext_iff.1 (Subgroup.comap_map_eq_self inside) z
  refine ⟨Y', M', ⟨Λ.group.map f.toMonoidHom, opens _ Λ.isOpen, (Subgroup.index_map_eq _ f.surjective inside).trans Λ.index, ⟨cls,
    (IsOpenMap.isQuotientMap ((opens.comp Λ.isOpen.isOpenMap_subtype_val).subtype_mk _) cont onto).continuous_iff.2 ((map_continuous Λ.cls).congr (eq · |>.symm))⟩, ?_⟩,
    ⟨π, cont⟩, ⟨_, r, fun _ => rfl⟩, lie', fun _ _ X m => field (abs.le M m) fun z e => ?_⟩
  · filter_upwards [Λ.cycles, (IsMorphism.of_restricts r).frobenius (.id Y') lie'] with p h conj θ k
    obtain ⟨x, e : f.toMonoidHom _ = x * θ * x⁻¹⟩ := conj θ _ k (isFrobenius_frob W p)
    obtain ⟨s, b, t⟩ := h _ (isFrobenius_frob W p)
    obtain ⟨x, rfl⟩ : ∃ y, f.toMonoidHom y = x := f.surjective x
    refine ⟨fun 𝔭 => f.toMonoidHom (x⁻¹ * s 𝔭), ⟨fun i j h => b.1 (QuotientGroup.eq.2 (mem.1 (Set.mem_of_eq_of_mem ?_ (QuotientGroup.eq.1 h)))),
      QuotientGroup.mk_surjective.forall.2 <| (show Function.Surjective f.toMonoidHom from f.surjective).forall.2 fun z =>
        (b.2 ↑(x * z)).imp fun i h => QuotientGroup.eq.2 (Set.mem_of_eq_of_mem ?_ (mem.2 (QuotientGroup.eq.1 h)))⟩,
      fun 𝔭 => (t 𝔭).elim fun w k => ⟨π w, (congrArg f.toMonoidHom k.1).trans ?_, (eq w).trans k.2⟩⟩
    all_goals simp only [map_mul, map_inv, map_pow, e, conj_pow]; group
  rw [← res.act_eq z m, show g z = 1 from (Subgroup.map_eq_bot_iff _).1 (few (f.toMonoidHom.ker.map g.toMonoidHom)
    (Set.image_subset_iff.2 fun z m => (ker z m).1)) e, M.act.one_apply m]

variable [Graph.IsGauss (Fld n)] [Subsingleton (InfinitePlace (Fld n))] {Λ}

theorem group_eq_fixing (true : Λ.IsTrue (Fast.ordinary L n)) {Γ : Labels M (Fld n)} {q : flow Λ →ₜ* flow Γ} (r : Fast.IsRestriction q) :
    ∃ le : legField L n ≤ M.field, Γ.group = fixing le := by
  obtain ⟨f, r, e⟩ := r
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have sub : Λ.group ≤ Γ.group.comap f.1 := fun z m => show f (Fast.incl Λ ⟨z, m⟩) ∈ Γ.group from e _ ▸ (q _).2
  have eq := sub.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne ((Subgroup.index_comap_of_surjective _ r.surjective).trans (Γ.index.trans Λ.index.symm))
  have leg {ι : Type} [Finite ι] {X : L.Sub ι} := (Fast.legField_iff (X := X) abs true).1
  have le : legField L n ≤ M.field := fun _ _ _ m => W.galExt.intermediate (rich (thetaCode L).constants_le) M.le r.le (leg m).1 fun g k =>
    (leg m).2 g (eq.ge (show f g ∈ Γ.group from M.faithful (f g) ((r.pos_eq _).trans g.2) (fun _ _ _ m => (r.act_eq _ m).trans (k _ _ m)) ▸ one_mem _)) g.2
  refine ⟨le, SetLike.ext fun u => ?_⟩
  rw [← Y.real_mul_phase u, mul_mem_cancel_left (RayClassTheory.real_mem Γ.isOpen _), mul_mem_cancel_left (real_mem (isClopen_fixing le) _)]
  obtain ⟨g, k⟩ := r.surjective (Y.phase u)
  have z : Z.pos g = 0 := by rw [← r.pos_eq, k, Y.pos_phase]
  have iff {ι : Type} [Finite ι] {X : L.Sub ι} (m : legField L n X) : M.act (f g) X = Grand.frob L (Y.pos (f g)) X ↔ W.act g X = X := by
    rw [r.act_eq g (le m), r.pos_eq, z, (closedFlow L).zero (legField_le_closure L n m)]
  rw [← k]
  exact ⟨fun m _ _ _ l => (iff l).2 ((leg l).2 g (eq.ge m) z), fun m => sub <|
    Fast.mem_group (g := g) (Maass.Legs.factors (matrices L) (fun _ => by rw [thetaCode, Arith.primes_eq]) _) true (Fast.normal_group Λ) z
      fun 𝔭 t p ε q => (Fast.exists_zeros 𝔭 t p ε q).imp fun _ => .imp_right fun l => ⟨(leg l).1, (iff l).1 (m l)⟩⟩

end FormsAsCovers.Cover
