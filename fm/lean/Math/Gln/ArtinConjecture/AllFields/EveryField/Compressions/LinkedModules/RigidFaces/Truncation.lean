import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.NumberedFrameDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.TruncationCharacterRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Numberings
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n}
  [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (ν : NumberedSplittingAlgebra (𝔱.fr n S))

namespace Tr
open ArtinSoluble.CA
open Pat (ultraLimitHom StageIndex₂)
open scoped ArtinAllFields.EF.RankInduction₂.Fr
variable {Λ O : Type} [CommRing Λ] [IsCNL Λ] [CommRing O] [IsCNL O]

theorem exists_rings {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] Λ] [Algebra W₀ Λ] [Algebra ℤ_[p] O] [Algebra W₀ O] (hp : ¬ IsUnit (p : O)) (j : Λ →+* O) [IsLocalHom j]
    (c : ∀ w, j (algebraMap W₀ Λ w) = algebraMap W₀ O w) (dp : S.IsDeep) {z : Sh.Datum n Λ S} (sm : z.Small) (nb : z.Numbered) :
    ∃ (𝔯 : BlockStep₂.Rings p W₀) (φ : 𝔯.Hom (.ofSt W₀ O hp)) (y : Sh.Datum n (Sh.StageRingProduct 𝔯.R) S), y.Ok ∧ y.Numbered ∧ (y.map φ.sq).δ = (z.map j).st.δ ∧
      ∀ a, ∃ x : StageIndex₂ → Λ, φ.f a = ultraLimitHom O fun i => j (x i) := by
  have h : ¬ IsUnit (p : Λ) := fun u => hp (map_natCast j p ▸ u.map j)
  obtain ⟨o, ho⟩ := NumberedRoots.exists_ringHom_limO j
  let st (m) : Sh.TruncatedStageRing Λ m →+* Sh.TruncatedStageRing O m := Ideal.quotientMap _ j ((Ideal.pow_right_mono (map_nonunit j) _).trans (Ideal.le_comap_pow ..))
  exact ⟨.ofSt W₀ Λ h, ⟨fun i => ⟨st i.1, fun w => congrArg (algebraMap O (Sh.TruncatedStageRing O i.1)) (c w)⟩, o,
    (Sh.red_surjective Λ).forall.2 fun x => ((congrArg o (Sh.lim_red Λ x)).trans (ho x)).trans (Sh.lim_red O _).symm⟩,
    z.st, sm.ok dp h, NumberedRootTwist.numbered_map nb _, rfl, Sh.Tot.ultralimit_surjective.forall.2 fun x => ⟨x, ho x⟩⟩

omit [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] in
theorem diag (g : 𝒰 W D.K n →+* O) [lo : IsLocalHom g] (le : (zeroSetCondition D b .univ).diag.all W n S ≤ RingHom.ker g) :
    ((uS W D.K n).map g).t = 0 ∧ rel₀ W n S ≤ RingHom.ker (g.comp (data W D.K n).toRingHom) ∧
    ∃ δ, Numbers S ((uT W D.K n).map (g.comp (data W D.K n).toRingHom)) δ ∧ ∀ i a x, S.art a = S.toCl x → (δ i a).1 = g (((uS W D.K n).x x).y i i) := by
  let _ := (g.comp (algebraMap W _)).toAlgebra
  let f : 𝒰 W D.K n →ₐ[W] O := ⟨g, fun _ => rfl⟩
  have : IsLocalHom f := ⟨lo.1⟩
  have := RankInduction₂.Rep.local_comp f (data W D.K n)
  have s : IsSol S ((uS W D.K n).map g) := (sols_le_ker f).1 (le_sup_left.trans le)
  have z {r} (h : (zeroSetCondition D b .univ).diag.Eqn W (uS W D.K n).toLoc r) : g r = 0 := le (Ideal.mem_sup_right (Ideal.subset_span h))
  have t : ((uS W D.K n).map g).t = 0 := funext fun j => z (.zero j trivial)
  obtain ⟨χ, e, nb, -⟩ := EndLemmas.diag_sol (EndLemmas.p_mem g lo) s (fun a => by rw [RankInduction₂.Rep.sol_co_map]; exact map_nonunit g _ (RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal a)) t
    fun v a i => (RingHom.sub_mem_ker_iff g).1 (z (.chr v a i))
  have r : (∀ v i, RankInduction₂.IsChar fun a => ((uS W D.K n).map g).dat.δ v a i) ∧ ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, ((uS W D.K n).map g).dat.η v i = 0 :=
    ⟨s.chr, fun v h => congrFun (s.η_zero v h)⟩
  rw [Sol.dat_map, ← map_data] at nb r
  exact ⟨t, (rel₀_le_ker (f.comp (data W D.K n))).2 r, _, nb, fun i a x k => (congrArg (fun c => (χ i c).1) k).trans (e i x)⟩

omit [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] in
theorem part_in {c k} (h : c + k ≤ n) (g : 𝒰 W D.K n →+* O) [IsLocalHom g] (t : ((uS W D.K n).map g).t = 0) {y : Sh.Datum (n + 1) Λ S} (f : Λ →+* O)
    (δ : ∀ i a x, S.art a = S.toCl x → f (y.δ i a).1 = g (((uS W D.K n).x x).y i i)) (η : ∀ v i, f (y.η v i) = g ((uS W D.K n).η ⟨v.1.1, v.2⟩ i)) :
    Tr.HasValuesInSubring (Tr.part y (RankInduction₂.sh c (k := k))) ((g.comp (subMap W D.K n c k).toRingHom).range.comap f) := by
  have e := (congrArg (Sol.map g) (map_subMap (O := W) (D := D) h)).trans (Summands₂.sub_map g _)
  refine ⟨fun i a => ⟨((uS W D.K k).x (S.out (S.art a))).y i i, (congrArg (fun P => (P.x (S.out (S.art a))).y i i) e).trans (δ (RankInduction₂.sh c i) a _ (S.toCl_out _).symm).symm⟩,
    fun v j => ⟨(uS W D.K k).η ⟨v.1.1, v.2⟩ j, (congrArg (·.η ⟨v.1.1, v.2⟩ j) e).trans ?_⟩⟩
  have φ (i) := δ i v.φ (frob v.1.1) (S.artin_loc (S.mem_primes.1 v.1.2) _ (frob_mem _))
  have z : blockParameter₂ c k (0 : Fin n → O) = 0 := funext fun _ => by simp [blockParameter₂]
  simp only [map_η, φ, η, Sol.sub, t, z, Tr.charpoly_zero]; rfl
end Tr

open scoped ArtinAllFields.EF.RankInduction₂.Fr in
theorem exists_trunc (dp : S.IsDeep) (hS : S.Large) (e : C.k' = 0) {O : Type} [CommRing O] [IsDomain O] [ArtinSoluble.CA.IsCNL O] (g : 𝒰 (OO W) D.K n →+* O) [IsLocalHom g]
    (le : (zeroSetCondition D b .univ).diag.all (OO W) n S ≤ RingHom.ker g) : ∃ f : OO ν.Λ →+* O, IsLocalHom f ∧ (∀ a, f (ν.oo a) = g (data (OO W) D.K n ((𝔱.fr n S).ι a))) ∧
    (∀ i a, (ν.y.st.map (f.comp (Sh.lim _))).δ i a = g (((uS (OO W) D.K n).x (S.out (S.art a))).y i i)) ∧
    ∃ (𝔯 : BlockStep₂.Rings p 𝔷.W₀) (φ : 𝔯.Hom (𝔷.rings ν)) (y : Sh.Datum n (Sh.StageRingProduct 𝔯.R) S), y.Ok ∧ y.Numbered ∧ (y.map φ.sq).δ = Fin.init (ν.orientedCharacters C) ∧
      ∀ a, ∃ r, f (φ.f a) = g (C.constituentSubMap (OO W) D.K r) := by
  obtain ⟨t, rel, δ, nb, hδ⟩ := Tr.diag g le
  have lo {σ : Type} (j : Ser (OO W) σ →ₐ[OO W] 𝒰 (OO W) D.K n) : IsLocalHom (g.comp j.toRingHom) := ⟨fun a u => (Ser.isLocalHom_ser j).1 _ (IsUnit.of_map g (j a) u)⟩
  have := lo (data (OO W) D.K n)
  obtain ⟨f, ⟨ov, fδ⟩, -⟩ := ν.exists_point dp rel nb
  have := Sh.SolutionCorrespondence.local_ι (𝔱.fr n S)
  have lf : IsLocalHom f := Tr.local_of_finite (ν.ok dp).2.1 (by rw [ov]; infer_instance)
  replace ov (a) : f (ν.oo a) = g (data (OO W) D.K n ((𝔱.fr n S).ι a)) := RingHom.congr_fun ov a
  replace hδ (i a x k) := (fδ i a).trans (hδ i a x k)
  refine ⟨f, lf, ov, fun i a => (congrArg f (NumberedRoots.lim_const (ν.y.δ i a).1)).trans (hδ i a _ (S.toCl_out _).symm), ?_⟩
  have mem := Tr.part_in (Summands₂.cut_le C) g t (y := ν.y) (f.comp (RankInduction₂.Fr.const _)) hδ fun v i => by
    rw [ν.η_eq, RingHom.comp_apply, ← ν.oo_const_eq_const_algebraMap, ov]
    exact congrArg g ((congrArg _ ((𝔱.fr n S).η v i)).trans (congrArg (·.η ⟨v.1.1, v.2⟩ i) (map_data (O := OO W) (F := D.K) (n := n))))
  obtain ⟨sm, nb⟩ := Tr.small_and_numbered_part ν.small ν.nb (RankInduction₂.sh C.c (k := C.k))
  obtain ⟨Λ, _, _, c, j, _, inj, hc, rg, all⟩ := Tr.exists_sub (algebraMap W ν.Λ) ν.not_isUnit_p _ (lo (C.constituentSubMap (OO W) D.K)) f (fun w => by
    have := ov (Pat.ultraLimitHom _ (MvPowerSeries.C ∘ w))
    rw [(𝔱.fr n S).scalar, AlgHom.commutes, ν.oo_limO_eq_limO_algebraMap] at this
    simp only [IsScalarTower.algebraMap_apply W (𝔱.fr n S).Λ ν.Λ]
    exact this.trans (congrArg g ((C.constituentSubMap (OO W) D.K).commutes _).symm)) sm mem
  obtain ⟨y, sm, nb, hy⟩ := Tr.descend j inj sm nb rg
  obtain ⟨z, sm, nb, hz⟩ := Tr.exists_dual sm nb C.first
  let _ := (c.comp (algebraMap ℤ_[p] W)).toAlgebra
  let _ := (c.comp (algebraMap 𝔷.W₀ W)).toAlgebra
  let _ := Algebra.compHom ν.Λ (algebraMap 𝔷.W₀ W)
  obtain ⟨𝔯, φ, x, ok, nb, hx, su⟩ := Tr.exists_rings (W₀ := 𝔷.W₀) ν.not_isUnit_p j (fun _ => hc _) dp sm nb
  obtain ⟨k, k', s, sum⟩ := C
  obtain rfl : k' = 0 := e
  obtain rfl : k + 1 = n := sum
  refine ⟨𝔯, φ, x, ok, nb, hx.trans (funext fun (i : Fin (k + 1)) => MonoidHom.ext fun a => ?_), fun a => ?_⟩
  · show Units.map _ (Units.map j.toMonoidHom (z.δ i a)) = _
    rw [hz]
    cases s
    · have : (RankInduction₂.sh 1 i.rev : Fin (k + 1 + 1)) = i.castSucc.rev := Fin.ext (by
        rw [Summands₂.sh_val (by omega), Fin.val_rev, Fin.val_rev, Fin.val_castSucc]; omega)
      rw [cond_false, MonoidHom.map_inv, hy]
      exact congrArg (fun i => (ν.y.st.δ i a)⁻¹) this
    · have : (RankInduction₂.sh 0 i : Fin (k + 1 + 1)) = i.castSucc := Fin.ext ((Summands₂.sh_val (by omega) i).trans (Nat.zero_add _))
      rw [cond_true, hy]
      exact congrArg (ν.y.st.δ · a) this
  · obtain ⟨x, e⟩ := su a
    exact (all x).imp fun _ k => (congrArg f e).trans k.symm

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
