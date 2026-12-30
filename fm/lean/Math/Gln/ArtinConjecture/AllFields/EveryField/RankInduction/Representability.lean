import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
open scoped ArtinAllFields.EF.RankInduction₂.Rep
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {D : Setting p} {n : ℕ} {S T : F.Lev}
  {B B' : Type} [CommRing B] [CommRing B'] [Algebra O B]

theorem Rep.universalSolution_coord_mem_maximalIdeal (a) : (uS O F n).co a ∈ maximalIdeal _ := by rw [uS, Rep.sol_co_of]; exact Ser.X_mem a
theorem Rep.local_comp {σ : Type} [Algebra O B'] (f : B →ₐ[O] B') (g : Ser O σ →ₐ[O] B) [IsLocalHom f] [IsLocalHom g] : IsLocalHom (f.comp g) :=
  ⟨fun x u => (u.of_map f (g x)).of_map g x⟩

section
variable [IsLocalRing B] [AnalyticLocalRing O B]
theorem Loc.map_hom {P : Loc F n B} (h : ∀ a, P.co a ∈ maximalIdeal B) : (uL O F n).map (P.hom O) = P := by
  simp only [uL, Rep.loc_map_of, Loc.hom, Ser.ev_X h, Rep.loc_of_co]
theorem Sol.map_hom {P : Sol F n B} (h : ∀ a, P.co a ∈ maximalIdeal B) : (uS O F n).map (P.hom O) = P := by
  simp only [uS, Rep.sol_map_of, Sol.hom, Ser.ev_X h, Rep.sol_of_co]
theorem Dat.map_hom {P : Dat F n B} (h : ∀ a, P.co a ∈ maximalIdeal B) : (uT O F n).map (P.hom O) = P := by
  simp only [uT, Rep.dat_map_of, Dat.hom, Ser.ev_X h, Rep.dat_of_co]
theorem Blk.map_hom {P : Blk D B} (h : ∀ a, P.co a ∈ maximalIdeal B) : (uB O D).map (P.hom O) = P := by
  simp only [uB, Rep.blk_map_of, Blk.hom, Ser.ev_X h, Rep.blk_of_co]
theorem Loc.hom_map (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] : ((uL O F n).map f).hom O = f := by
  rw [uL, Rep.loc_map_of, Loc.hom, funext (Rep.loc_co_of _)]; exact (Ser.hom_ext f _ fun i => (Ser.ev_X (Rep.X_mem f) i).symm).symm
theorem Sol.hom_map (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f] : ((uS O F n).map f).hom O = f := by
  rw [uS, Rep.sol_map_of, Sol.hom, funext (Rep.sol_co_of _)]; exact (Ser.hom_ext f _ fun i => (Ser.ev_X (Rep.X_mem f) i).symm).symm
theorem Dat.hom_map (f : 𝕋 O F n →ₐ[O] B) [IsLocalHom f] : ((uT O F n).map f).hom O = f := by
  rw [uT, Rep.dat_map_of, Dat.hom, funext (Rep.dat_co_of _)]; exact (Ser.hom_ext f _ fun i => (Ser.ev_X (Rep.X_mem f) i).symm).symm
theorem Blk.hom_map (f : 𝔹 O D →ₐ[O] B) [IsLocalHom f] : ((uB O D).map f).hom O = f := by
  rw [uB, Rep.blk_map_of, Blk.hom, funext (Rep.blk_co_of _)]; exact (Ser.hom_ext f _ fun i => (Ser.ev_X (Rep.X_mem f) i).symm).symm
end
theorem map_toLoc : (uL O F n).map (toLoc O F n) = (uS O F n).toLoc := Loc.map_hom fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)
theorem map_data : (uT O F n).map (data O F n) = (uS O F n).dat := Dat.map_hom (Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal)
theorem map_blockMap {b} (h : b + 2 * D.b ≤ n) : (uB O D).map (blockMap O D n b) = (uS O D.K n).block D b := 
  Blk.map_hom (Rep.block_mem D (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) h)
theorem Sol.dat_map (P : Sol F n B) (f : B →+* B') : (P.map f).dat = P.dat.map f := Rep.dat_map P f
theorem Cond.map_ideal [Algebra O B'] (𝔠 : Cond F) (P : Loc F n B) (f : B →ₐ[O] B') : (𝔠.ideal O P).map f = 𝔠.ideal O (P.map f) := by
  refine (Ideal.map_span ..).trans (congrArg _ (subset_antisymm (Set.image_subset_iff.2 fun r h => ?_) fun r h => ?_))
  · cases h with
    | w => simpa [epow] using (.w : 𝔠.Eqn O (P.map f) _)
    | tri v g i k a => simpa [epow] using (.tri v g i k a : 𝔠.Eqn O (P.map f) _)
    | chr v g i => simpa [epow] using (.chr v g i : 𝔠.Eqn O (P.map f) _)
    | tors v g j a => simpa [epow] using (.tors v g j a : 𝔠.Eqn O (P.map f) _)
    | wt v g i k a b => simpa [epow] using (.wt v g i k a b : 𝔠.Eqn O (P.map f) _)
    | zero j a => simpa [epow] using (.zero j a : 𝔠.Eqn O (P.map f) _)
    | cut v g i k a => simpa [epow] using (.cut v g i k a : 𝔠.Eqn O (P.map f) _)
    | half v g i k a b => simpa [epow] using (.half v g i k a b : 𝔠.Eqn O (P.map f) _)
    | tie v g i k a => simpa [epow] using (.tie v g i k a : 𝔠.Eqn O (P.map f) _)
    | modp c a b => simpa [epow] using (.modp c a b : 𝔠.Eqn O (P.map f) _)
  · cases h with
    | w => exact ⟨_, .w, by simp [epow]⟩
    | tri v g i k a => exact ⟨_, .tri v g i k a, by simp [epow]⟩
    | chr v g i => exact ⟨_, .chr v g i, by simp [epow]⟩
    | tors v g j a => exact ⟨_, .tors v g j a, by simp [epow]⟩
    | wt v g i k a b => exact ⟨_, .wt v g i k a b, by simp [epow]⟩
    | zero j a => exact ⟨_, .zero j a, by simp [epow]⟩
    | cut v g i k a => exact ⟨_, .cut v g i k a, by simp [epow]⟩
    | half v g i k a b => exact ⟨_, .half v g i k a b, by simp [epow]⟩
    | tie v g i k a => exact ⟨_, .tie v g i k a, by simp [epow]⟩
    | modp c a b => exact ⟨_, .modp c a b, by simp [epow]⟩
theorem IsSol.map [IsLocalRing B] [IsLocalRing B'] {P : Sol F n B} (h : IsSol S P) (f : B →+* B') [IsLocalHom f] : IsSol S (P.map f) := Rep.sol_map f h

instance : IsCNL (𝕃 O F n ⧸ locs O F n) := by rw [Rep.locs_eq_ideal_isLoc]; exact (Rep.problem_loc n F O).universal.1
instance : IsCNL (𝒰 O F n ⧸ sols O n S) := by rw [Rep.sols_def]; exact (Rep.problem_sol n S O).universal.1
instance : IsCNL (𝔹 O D ⧸ blks O D) := (Rep.problem_blk D O).universal.1
section
variable [IsCNL B]
theorem locs_le_ker_iff_isLoc (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] : locs O F n ≤ RingHom.ker f ↔ IsLoc ((uL O F n).map f) := by
  rw [Rep.locs_eq_ideal_isLoc, (Rep.problem_loc n F O).le_ker]
theorem sols_le_ker (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f] : sols O n S ≤ RingHom.ker f ↔ IsSol S ((uS O F n).map f) := by
  rw [Rep.sols_def, (Rep.problem_sol n S O).le_ker]
theorem blks_le_ker_iff_isBlk (f : 𝔹 O D →ₐ[O] B) [IsLocalHom f] : blks O D ≤ RingHom.ker f ↔ IsBlk O ((uB O D).map f) := (Rep.problem_blk D O).le_ker f
theorem rel₀_le_ker (f : 𝕋 O F n →ₐ[O] B) [IsLocalHom f] : rel₀ O n S ≤ RingHom.ker f ↔
    (∀ v i, IsChar fun g => f ((uT O F n).δ v g i)) ∧ ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, f ((uT O F n).η v i) = 0 := by
  have e : rel₀ O n S = Rep.ideal fun _ _ _ f => (∀ v i, IsChar fun g => f ((uT O F n).δ v g i)) ∧ ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, f ((uT O F n).η v i) = 0 := by
    simp only [rel₀, uT, Dat.of, Par.of, map_add, map_one, funext_iff]; rfl
  rw [e]
  refine ⟨fun l => ⟨?_, fun v a i => l ?_⟩, fun h => Rep.ideal_le f h⟩; swap
  · simp only [Ideal.mem_iInf]; exact fun _ _ _ _ _ _ h => h.2 v a i
  obtain ⟨ι, hι⟩ := AnalyticLocalRing.ex (O := O) (fun a : PCo F n => Ser.X O (TCo.par a)) fun _ => Ser.X_mem _
  have k v g i : (uT O F n).δ v g i = ι (1 + Ser.X O (.δ v g i)) := by rw [map_add, map_one, hι]; rfl
  simp only [k] at l ⊢
  have := Rep.local_comp f ι
  refine (Rep.problem_par n F O).of_le (f.comp ι) fun x m => l (x := ι x) ?_
  simp only [Ideal.mem_iInf] at m ⊢
  exact fun B _ _ c g _ h => m B _ _ c (g.comp ι) (Rep.local_comp g ι) h.1
theorem IsSol.pKer {P : Sol F n B} (h : IsSol S P) (hp : (p : B) ∈ maximalIdeal B) (m : ∀ a, P.co a ∈ maximalIdeal B) {g : F.G}
    (hg : ↑g ∈ EisensteinLadder.pKer S) : P.x g = 1 := Rep.eq_one.2 fun a => Rep.krull fun r => by
  let f := Ideal.Quotient.mk (maximalIdeal B ^ (r + 1))
  have k := h.map f
  have e := Rep.galPExt (Rep.nil_quot le_rfl) k.rep (map_nonunit f _ hp) fun g a => by rw [Sol.map_x, Rep.val_map]; exact map_nonunit f _ (m (.x g a))
  have := (Subgroup.mem_map_iff_mem F.G.subtype_injective).1 (Subgroup.mem_sInf.1 hg _ ⟨e, fun w hw g m => ⟨⟨g, m.2⟩, k.unr _ ⟨w, hw, m.1⟩, rfl⟩⟩)
  exact (Rep.val_map f _ a).symm.trans (Rep.eq_one.1 this a)
end
theorem localIdeal_le_comap_solutionIdeal : locs O F n ≤ (sols O n S).comap (toLoc O F n) := by
  rw [← Ideal.map_le_iff_le_comap, Rep.sols_def]
  refine Rep.le_ideal fun B _ _ _ f _ h => Ideal.map_le_iff_le_comap.2 ?_
  have := Rep.local_comp f (toLoc O F n)
  have h := h.1
  rw [Sol.map_toLoc, ← map_toLoc] at h
  exact (locs_le_ker_iff_isLoc (f.comp (toLoc O F n))).2 h
theorem sols_anti (h : S ≤ T) : sols O n T ≤ sols O n S := by
  rw [Rep.sols_def n S]; exact Rep.le_ideal fun B _ _ _ f _ k => (sols_le_ker f).2 (Rep.sol_mono k h)
theorem sols_eq (h : S.DeepLE T) : sols O n S = sols O n T ⊔ ⨆ (v : TamePrime F) (_ : v.1 ∈ T.primes) (_ : v.1 ∉ S.primes),
    .span (Set.range ((uS O F n).η v) ∪ Set.range ((uS O F n).x (tau v.1)).e) := by
  generalize hK : sols O n T ⊔ _ = K
  have key {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f] : K ≤ RingHom.ker f ↔ IsSol S ((uS O F n).map f) := by
    simp only [← hK, sup_le_iff, sols_le_ker, iSup_le_iff, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff]
    exact ⟨fun k => Rep.sol_lower k.1 h fun v a b => ⟨funext (k.2 v a b).1, funext (k.2 v a b).2⟩, fun k => ⟨Rep.sol_mono k h.le, fun v _ s =>
      ⟨congrFun (k.η_zero v s), congrFun (congrArg El.e (k.unr (tau v.1) ⟨v.1.place, mt S.mem_primes.2 s, (isTau_tau v.2).1.1.1⟩))⟩⟩⟩
  have le : K ≤ sols O n S := by rw [Rep.sols_def]; exact Rep.le_ideal fun B _ _ _ f _ => (key f).2
  have : Fact (K ≠ ⊤) := ⟨ne_top_of_le_ne_top (Ideal.Quotient.nontrivial_iff.1 (IsCNL.isLocalRing (R := _ ⧸ sols O n S)).1) le⟩
  have := isCNL_of_surjective_of_nontrivial _ (factor_surjective (le_sup_left.trans hK.le))
  exact le.antisymm' <| ((sols_le_ker (mkₐ O K)).2 ((key _).1 Ideal.mk_ker.ge)).trans Ideal.mk_ker.le

end ArtinAllFields.EF.RankInduction₂
