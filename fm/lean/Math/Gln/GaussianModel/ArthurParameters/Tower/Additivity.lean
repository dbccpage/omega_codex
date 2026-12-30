import Gln.GaussianModel.ArthurParameters.Tower.ModuleBundleProduct

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Axes Pairing Descent Spectator Function
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {G B σ B₀ σ₀ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  [Ring B₀] [SetLike σ₀ B₀] [AddSubgroupClass σ₀ B₀] {𝒜₀ : G → σ₀} [GradedRing 𝒜₀] {R : Type} [Ring R] {k : Type} [Field k] {q r : ℕ}

namespace Acts

variable [BigLength R] {𝔅 : (base k q).Alg} {𝔸₀ : Axes 𝒜₀ r} {𝔸 : Axes 𝒜 r} (S : Acts 𝔅 𝔸₀ 𝔸) (W : Bundle 𝔅)

theorem isExt {U V W : Bundle 𝔅} (h : U.IsExt V W) (E : 𝔸.Large R) : IsExt ((S.times R U).obj E) ((S.times R V).obj E) ((S.times R W).obj E) := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  obtain ⟨K, i, charts⟩ : ∃ (K : GradedComplex 𝒜 R) (_ : E ≅ (𝔸.Q R).obj K), ∀ n, (Set.MapsTo (column (F := Tot (K.X n)) (f.map S.β)) (S.sections U (K.X n)) (S.sections V (K.X n)) ∧
      Set.MapsTo (column (F := Tot (K.X n)) (g.map S.β)) (S.sections V (K.X n)) (S.sections W (K.X n))) ∧
      (∀ x ∈ S.sections U (K.X n), column (g.map S.β) (column (f.map S.β) x) = 0 ∧ (column (f.map S.β) x = 0 → x = 0)) ∧
      (∀ y ∈ S.sections V (K.X n), column (g.map S.β) y = 0 → ∃ x ∈ S.sections U (K.X n), column (f.map S.β) x = y) ∧
      ∀ y ∈ S.sections W (K.X n), ∃ x ∈ S.sections V (K.X n), column (g.map S.β) x = y := by
    obtain ⟨K, rfl⟩ := E.exists_Q
    refine ⟨(𝔸.cech R).obj K, asIso ((𝔸.Q R).map ((𝔸.toCech R).app K)), fun n => ?_⟩
    obtain ⟨ι, _, N, p, s, total, inv⟩ := 𝔸.exists_charts K n
    have sum {κ : Type} (x : κ → Tot _) : ∑ l, Tot.map (s l) ∘ Tot.map (p l) ∘ x = x := funext fun b => by
      have := (map_sum (AddMonoidHom.mk' Tot.map Tot.map_add') (fun l => p l ≫ s l) .univ).symm.trans (congrArg Tot.map total)
      simpa using congr($this (x b))
    replace h l : Set.BijOn (column (f.map S.β)) (S.sections U (N l)) {x | x ∈ S.sections V (N l) ∧ column (g.map S.β) x = 0} ∧
        column (F := Tot (N l)) (g.map S.β) '' S.sections V (N l) = S.sections W (N l) := by
      obtain ⟨i, inv⟩ := inv l
      obtain ⟨j, y, -, e⟩ := S.divides i
      have bij := (inverts_iff (𝔸.mem i)).1 inv
      have : Bijective fun t : Tot (N l) => S.β (coord 𝔅 j) • t := ⟨fun s t w => bij.1 (by dsimp only at w ⊢; rw [e, mul_smul, mul_smul, w]),
        fun t => let ⟨s, w⟩ := bij.2 t; ⟨S.ring y • s, by rw [← w]; simp only [e, (S.comm ..).eq, mul_smul]⟩⟩
      exact @h (Tot (N l)) _ (.compHom _ S.β) j this
    refine ⟨⟨fun x m => ?_, fun x m => ?_⟩, fun x m => ⟨?_, fun z => ?_⟩, fun y m z => ?_, fun y m => ?_⟩
    · rw [← sum (column _ x)]; exact sum_mem fun l _ => map_mem (column_map _ (p l) x ▸ ((h l).1.1 (map_mem m _)).1) _
    · rw [← sum (column _ x)]; exact sum_mem fun l _ => map_mem (column_map _ (p l) x ▸ (h l).2.le ⟨_, map_mem m _, rfl⟩) _
    · rw [← sum (column _ (column _ x))]
      exact Finset.sum_eq_zero fun l _ => by rw [← column_map _ (p l), ← column_map _ (p l), ((h l).1.1 (map_mem m _)).2]; ext; simp
    · rw [← sum x]
      exact Finset.sum_eq_zero fun l _ => by rw [(h l).1.injOn (map_mem m (p l)) (zero_mem _) (by rw [column_map, z]; ext; simp)]; ext; simp
    · choose x hx e using fun l => (h l).1.surjOn ⟨map_mem m (p l), by rw [column_map, z]; ext; simp⟩
      exact ⟨_, sum_mem (t := .univ) fun l _ => map_mem (hx l) (s l), by simp only [column_sum, column_map, e, sum]⟩
    · choose x hx e using fun l => (h l).2.ge (map_mem m (p l))
      exact ⟨_, sum_mem (t := .univ) fun l _ => map_mem (hx l) (s l), by simp only [column_sum, column_map, e, sum]⟩
  have key (U V : Bundle 𝔅) (f : Matrix V.ι U.ι 𝔅.B) (hf : ∀ a b, f a b ∈ 𝔅.deg (V.twist - U.twist : ℤ))
      (maps : ∀ n, Set.MapsTo (column (F := Tot (K.X n)) (f.map S.β)) (S.sections U (K.X n)) (S.sections V (K.X n))) :
      ∃ u : ((S.timesF R U).mapHomologicalComplex _).obj K ⟶ ((S.timesF R V).mapHomologicalComplex _).obj K,
        ∀ n a m, (S.concrete R V).val (K.X n) a ((u.f n).app a m) = column (f.map S.β) ((S.concrete R U).val (K.X n) a m) := by
    choose u hu using fun n => (S.concrete R U).exists_hom (S.concrete R V) (f.map S.β) (fun a b => map_sub S.τ _ _ ▸ S.β_mem (hf a b))
      (fun _ _ _ => S.comm ..) (maps n)
    exact ⟨⟨u, fun i j _ => (S.concrete R V).hom_ext (f := u i ≫ (S.timesF R V).map (K.d i j)) (g := (S.timesF R U).map (K.d i j) ≫ u j) fun a m => by
      simp [hu, Concrete.map, column_map]⟩, hu⟩
  obtain ⟨⟨u, hu⟩, v, hv⟩ := And.intro (key U V f hf (charts · |>.1.1)) (key V W g hg (charts · |>.1.2))
  have zero n a m : (v.f n).app a ((u.f n).app a m) = 0 :=
    (S.concrete R W).injective (K.X n) a (((hv ..).trans (hu n a m ▸ ((charts n).2.1 _ ((S.concrete R U).mem m).2).1)).trans (map_zero _).symm)
  refine (𝔸₀.isTri_Q (S := .mk u v (HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext (zero n a))))
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => .mk' ((GrMod.exact_iff _).2 fun a => (ShortComplex.moduleCat_exact_iff _).2 fun m z => ?_)
    ((GrMod.mono_iff _).2 fun a => (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun m z => ?_))
    ((GrMod.epi_iff _).2 fun a => (ModuleCat.epi_iff_surjective _).2 fun m => ?_))).isExt.of_iso ((model ..).on i).symm ((model ..).on i).symm ((model ..).on i).symm
  all_goals
   have part {U V : Bundle 𝔅} {f : Matrix V.ι U.ι 𝔅.B} (hf : ∀ a b, f a b ∈ 𝔅.deg (V.twist - U.twist : ℤ)) {x} (m : x ∈ S.sections U (K.X n))
      (d : HasDeg (a + S.τ V.twist) (column (f.map S.β) x)) : ∃ m, column (f.map S.β) ((S.concrete R U).val (K.X n) a m) = column (f.map S.β) x := by
    have proj {ν : Type} {f : Matrix ν U.ι B} {g c} (hf : ∀ a b, f a b ∈ 𝒜 g) (e : g + (a + S.τ U.twist) = c) b :
        column f (fun i => Tot.of _ (a + S.τ U.twist) (Tot.part _ _ (x i))) b = Tot.of _ c (Tot.part _ _ (column f x b)) := by
      simp only [column, map_sum, Tot.of_part_smul (hf _ _) e]
    refine (((S.concrete R U).range (x := fun i => Tot.of _ (a + S.τ U.twist) (Tot.part _ _ (x i)))).2 ⟨fun _ => ⟨_, rfl⟩, fun i => funext fun b => ?_⟩).imp
      fun _ e => funext fun b => ?_
    · rw [proj (f := (U.e i).map S.β) (fun a b => S.β_mem (U.mem i a b)) rfl, m i]
      exact Tot.of_part_smul (S.β_mem (coord_pow_mem ..)) rfl _
    · obtain ⟨t, ht⟩ := d b
      rw [e, proj (f := f.map S.β) (c := a + S.τ V.twist) (fun a b => S.β_mem (hf a b)) (by rw [map_sub]; abel), ← ht, Tot.part_of]
  · obtain ⟨x, hx, e⟩ := (charts n).2.2.1 _ ((S.concrete R V).mem m).2 ((hv n a m).symm.trans ((congrArg _ z).trans (map_zero _)))
    exact (part hf hx (e ▸ ((S.concrete R V).mem m).1)).imp fun t ht => (S.concrete R V).injective (K.X n) a ((hu n a t).trans (ht.trans e))
  · exact (S.concrete R U).injective (K.X n) a ((((charts n).2.1 _ ((S.concrete R U).mem m).2).2
      ((hu n a m).symm.trans ((congrArg _ z).trans (map_zero _)))).trans (map_zero _).symm)
  · obtain ⟨x, hx, e⟩ := (charts n).2.2.2 _ ((S.concrete R W).mem m).2
    exact (part hg hx (e ▸ ((S.concrete R W).mem m).1)).imp fun t ht => (S.concrete R W).injective (K.X n) a ((hv n a t).trans (ht.trans e))

theorem off_times {g : G} {x : Subring.center B₀} {y : Subring.center B} (m : x.1 ∈ 𝒜₀ g) (e : S.ring x = y)
    (central : ∀ x ∈ Subring.center B₀, S.ring x ∈ Subring.center B) {E : 𝔸.Large R} (h : Off y E) : Off x ((S.times R W).obj E) := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  refine (off_Q (K := ((S.timesF R W).mapHomologicalComplex _).obj K) fun i j => ?_).of_iso ((deriveQ 𝔸 𝔸₀ (S.timesF R W)).app K).symm
  let φ : Fibred 𝔸₀ 𝔸 := ⟨.id G, S.ring, S.mem, central, fun i => ⟨i, 1, by simp [S.ring_x]⟩⟩
  have mem : (x * 𝔸₀.cen i).1 ∈ 𝒜₀ _ := SetLike.mul_mem_graded m (𝔸₀.mem i)
  have within : Serre.Within (faint 𝒜 R (φ.ring (x * 𝔸₀.cen i).1)) K := fun j => by simpa [φ, e, S.ring_x] using h K (.refl _) i j
  replace within := (within.map (GrMod.twistF 𝒜 _ (S.τ W.twist)) (P' := faint 𝒜 R (φ.ring (x * 𝔸₀.cen i).1)) fun M h =>
    Faint.of_maps (ι := Unit) (fun _ => h) (fun _ => (Tot.untwist M _).toLinearMap) fun t z => (z ()).imp fun n z =>
      (Tot.untwist M _).injective (by simpa using z)).map (φ.res R) (φ.faint_res mem) j
  obtain ⟨u, v, total⟩ := S.exists_factor R W le_rfl i
  let L := ((S.timesF R W).mapHomologicalComplex (.up ℤ)).obj K
  let H := HomologicalComplex.homologyFunctor (GrMod 𝒜₀ (ModuleCat.{0} R)) (.up ℤ) j
  let t : L ⟶ (twistComplex 𝒜₀ R (W.c • 𝔸₀.h)).obj L := ((toTwistF 𝒜₀ _ (𝔸₀.cen i ^ W.c) (W.c • 𝔸₀.h)).mapHomologicalComplex _).app L
  obtain ⟨L', u, v, within, total⟩ : ∃ (L' : _) (u : W.ι → (L ⟶ L')) (v : W.ι → _), faint 𝒜₀ R (x * 𝔸₀.x i) (H.obj L') ∧ t = ∑ b, u b ≫ v b :=
    ⟨_, fun b => ((u b).mapHomologicalComplex _).app K, fun b => ((v b).mapHomologicalComplex _).app K, within, HomologicalComplex.hom_ext _ _ fun n =>
      (total (K.X n)).symm.trans ((HomologicalComplex.eval _ _ n).map_sum
        (fun b => ((u b).mapHomologicalComplex _).app K ≫ ((v b).mapHomologicalComplex _).app K) _).symm⟩
  have pow : (𝔸₀.cen i ^ W.c).1 ∈ 𝒜₀ (W.c • 𝔸₀.h) := SetLike.pow_mem_graded _ (𝔸₀.mem i)
  have iso : Serre.IsoMod (nilp R (𝔸₀.x i)) t := Serre.isoMod_of_terms fun n =>
    ⟨nilp_kernel _ fun m z => ⟨W.c, (Tot.untwist_toTwist pow m).symm.trans ((congrArg _ z).trans (map_zero _))⟩, nilp_cokernel _ fun m =>
      ⟨W.c, Tot.untwist (L.X n) _ m, (Tot.untwist (L.X n) _).injective ((Tot.untwist_smul ..).trans (Tot.untwist_toTwist pow _).symm)⟩⟩
  refine Faint.of_maps (fun _ => within) (fun b => Tot.map (H.map (u b))) fun (m : Tot (H.obj L)) z => ?_
  choose n z using z
  obtain ⟨s, hs⟩ := (exact_iff_tot _).1 (ShortComplex.exact_kernel (H.map t)) ((x * 𝔸₀.x i) ^ (∑ b, n b) • m) (by
    change Tot.map (H.map t) _ = 0
    rw [total, H.map_sum]
    refine (tot_sum _ _).trans (Finset.sum_eq_zero fun b _ => ?_)
    obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum_of_canonicallyOrdered (f := n) (Finset.mem_univ b))
    rw [H.map_comp, Tot.map_comp, LinearMap.comp_apply, Tot.map_smul, e, pow_add, mul_smul]
    exact (congrArg _ ((congrArg _ (z b)).trans (smul_zero _))).trans (map_zero _))
  obtain ⟨l, z⟩ := nilp_iff.1 (iso j).1 s
  refine ⟨l + ∑ b, n b, ?_⟩
  have := ((Tot.map_smul (kernel.ι (H.map t)) _ s).symm.trans (congrArg _ z)).trans (map_zero _)
  change (x * 𝔸₀.x i) ^ (l + ∑ b, n b) • m = 0
  rw [pow_add, mul_smul, (center_commute x _).mul_pow l, mul_smul]
  exact (congrArg _ ((congrArg _ hs).symm.trans this)).trans (smul_zero _)

end Acts

end

end ArthurParameters.Tower
