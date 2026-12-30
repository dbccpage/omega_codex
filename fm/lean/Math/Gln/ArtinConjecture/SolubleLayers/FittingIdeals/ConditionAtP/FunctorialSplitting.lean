import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.Retraction
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.Devissage
namespace ArtinSoluble.R.Local
open DiscreteCohomology Lift Function
variable {G : Type} [Group G] {K U : Subgroup G} {C : Type} [CommRing C] {J 𝔫 : Ideal C}

structure Act (K : Subgroup G) (F : Fn C) where
  ρ (E : Type) [AddCommGroup E] [Module C E] : Representation C K (F.obj E)
  nat {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E'] (f : E →ₗ[C] E') (g : K)
    (x : F.obj E) : F.map f (ρ E g x) = ρ E' g (F.map f x)

variable {V M Q : Fn C}

@[reducible] def coker (α : V.Hom M) : Fn C where
  obj E _ _ := ModuleCat.of C (M.obj E ⧸ LinearMap.range (α.app E))
  map :=
    { toFun f := Submodule.mapQ _ _ (M.map f) (by rintro _ ⟨x, rfl⟩; exact ⟨_, α.nat f x⟩)
      map_add' f g := by ext; simp
      map_smul' a f := by ext; simp }
  map_id := by rintro _ _ _ ⟨x⟩; exact congrArg Submodule.Quotient.mk (M.map_id x)
  map_map f g := by rintro ⟨x⟩; exact congrArg Submodule.Quotient.mk (M.map_map f g x)

theorem coker_map (α : V.Hom M) {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
    (f : E →ₗ[C] E') (x : M.obj E) : (coker α).map f (Submodule.mkQ _ x) = Submodule.mkQ _ (M.map f x) := rfl

theorem coker_isExact (α : V.Hom M) (hV : V.IsExact J 𝔫) (hM : M.IsExact J 𝔫)
    (inj : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills J E → Injective (α.app E)) :
    (coker α).IsExact J 𝔫 where
  half f g k hf hg e x h := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((coker_map α g x).symm.trans h)
    obtain ⟨y, rfl⟩ := hV.epi g k hg y
    obtain ⟨z, hz⟩ := hM.half f g k hf hg e (x - α.app _ y) (by rw [map_sub, ← α.nat, hy, sub_self])
    exact ⟨Submodule.mkQ _ z, by rw [coker_map, hz]; simp⟩
  epi f k hf x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨x, rfl⟩ := hM.epi f k hf x
    exact ⟨Submodule.mkQ _ x, rfl⟩
  mono f k hf := by
    rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((coker_map α f x).symm.trans h)
    obtain ⟨z, rfl⟩ := hV.half f _ k hf (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f) y
      (inj _ (k.of_surjective _ (Submodule.mkQ_surjective _)) (by
        rw [α.nat, hy, M.map_map, LinearMap.range_mkQ_comp]; simp))
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, hM.mono f k hf (by rw [← α.nat, hy])⟩
  finitary ι x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨s, hs⟩ := hM.finitary ι x
    exact ⟨s, (map_sum _ _ _).symm.trans (congrArg (Submodule.mkQ _) hs)⟩

theorem nsmul_obj {q : ℕ} (hq : (q : C) ∈ J) (F : Fn C) {E : Type} [AddCommGroup E] [Module C E] (k : Kills J E)
    (x : F.obj E) : q • x = 0 := by
  have : (q : C) • (LinearMap.id : E →ₗ[C] E) = 0 := LinearMap.ext (k _ hq)
  have := congrArg (F.map · x) this
  simp only [map_smul, LinearMap.smul_apply, F.map_id, map_zero, LinearMap.zero_apply] at this
  rwa [Nat.cast_smul_eq_nsmul] at this

section
variable {A B : Type} [AddCommGroup A] [Module C A] [AddCommGroup B] [Module C B] {ρ : Representation C K A}
  {σ : Representation C K B} {f : A →ₗ[C] B}

theorem map_mem_aug (hf : ∀ g x, f (ρ g x) = σ g (f x)) : aug ρ U ≤ (aug σ U).comap f :=
  Submodule.span_le.2 (by rintro _ ⟨g, hg, m, rfl⟩; exact Submodule.subset_span ⟨g, hg, f m, by simp [hf]⟩)

theorem aug_le_map (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hs : Surjective f) : aug σ U ≤ (aug ρ U).map f :=
  Submodule.span_le.2 (by
    rintro _ ⟨g, hg, m, rfl⟩
    obtain ⟨m, rfl⟩ := hs m
    exact ⟨_, Submodule.subset_span ⟨g, hg, m, rfl⟩, by simp [hf]⟩)
end

theorem Act.short (A : Act K Q) (hQ : Q.IsExact J 𝔫) {E' E E'' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E']
    [Module C E'] [AddCommGroup E''] [Module C E''] {f : E' →ₗ[C] E} {g : E →ₗ[C] E''} (k : Kills J E)
    (hf : Injective f) (hg : Surjective g) (e : Exact f g) : Short (A.ρ E') (A.ρ E) (A.ρ E'') (Q.map f) (Q.map g) :=
  ⟨hQ.mono f k hf, fun x => ⟨hQ.half f g k hf hg e x, by
    rintro ⟨y, rfl⟩; simp [Q.map_map, e.linearMap_comp_eq_zero]⟩, hQ.epi g k hg, A.nat f, A.nat g⟩

variable {n q : ℕ}

theorem Act.mem_aug (A : Act K Q) (hn : 𝔫 ^ n ≤ J) (hJ : J ≤ 𝔫) (hQ : Q.IsExact J 𝔫)
    (h0 : ∀ x, x ∈ aug (A.ρ (C ⧸ 𝔫)) U) (E : Type) [AddCommGroup E] [Module C E] (k : Kills J E) :
    ∀ x, x ∈ aug (A.ρ E) U := by
  refine devissage hn (fun E _ _ => ∀ x, x ∈ aug (A.ρ E) U) ?_ ?_ ?_ E k
  · intro ι x
    obtain ⟨s, hs⟩ := hQ.finitary ι x
    rw [← hs]; exact sum_mem fun i _ => map_mem_aug (A.nat _) (h0 _)
  · intro E E' _ _ _ _ f hf k h x
    obtain ⟨x, rfl⟩ := hQ.epi f (k.anti hJ) hf x
    exact map_mem_aug (A.nat _) (h _)
  · intro E _ _ N k h1 h2 x
    have S := A.short hQ k N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    obtain ⟨y, hy, e⟩ := aug_le_map S.π_comm S.surj (h2 (Q.map N.mkQ x))
    obtain ⟨z, hz⟩ := (S.exact (x - y)).1 (by simp [e])
    rw [← sub_add_cancel x y, ← hz]
    exact add_mem (map_mem_aug S.i_comm (h1 z)) hy

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem Act.h1 (A : Act K Q) (hn : 𝔫 ^ n ≤ J) (hJ : J ≤ 𝔫) (hQ : Q.IsExact J 𝔫) (hq : (q : C) ∈ J)
    (hU : IsDual K U q) (sm : ∀ (E : Type) [AddCommGroup E] [Module C E], Smooth (A.ρ E))
    (h0 : ∀ x, x ∈ aug (A.ρ (C ⧸ 𝔫)) U) (h1 : Z1 (A.ρ (C ⧸ 𝔫)) U ≤ B1 (A.ρ (C ⧸ 𝔫)) U)
    (E : Type) [AddCommGroup E] [Module C E] (k : Kills J E) : Z1 (A.ρ E) U ≤ B1 (A.ρ E) U := by
  refine devissage hn (fun E _ _ => Z1 (A.ρ E) U ≤ B1 (A.ρ E) U) ?_ ?_ ?_ E k
  · intro ι x hx
    choose s hs using hQ.finitary ι
    classical
    obtain ⟨t, ht⟩ := ((finite_values hx.1).image s).bddAbove
    obtain ⟨m, hm⟩ := Submodule.sum_mem _ (t := t) fun i _ =>
      map_B1 (A.nat (Finsupp.lsingle i)) (h1 (map_mem_Z1 (A.nat (Finsupp.lapply i)) hx))
    refine ⟨m, fun g hg => Eq.trans ((hs _).symm.trans ?_) (hm g hg)⟩
    rw [Finset.sum_apply]
    refine Finset.sum_subset (ht ⟨_, ⟨g, hg, rfl⟩, rfl⟩) fun j _ hj => ?_
    have : Q.map (Finsupp.lapply j) (x g) = 0 := by
      rw [← hs (x g), map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Q.map_map, Finsupp.lapply_comp_lsingle_of_ne _ _ (by rintro rfl; exact hj hi)]; simp
    rw [this, map_zero]
  · intro E E' _ _ _ _ f hf k h x hx
    have k' := (k.anti hJ).sub (LinearMap.ker f)
    have S := A.short hQ (k.anti hJ) (Submodule.injective_subtype _) hf (LinearMap.exact_subtype_ker_map f)
    obtain ⟨z, hz, H⟩ := S.exists_obstruction (sm _) hx
    obtain ⟨y, hy, e⟩ := H U le_rfl (hU.detect _ _ _ (sm _) (nsmul_obj hq Q k') z hz
      fun _ _ => A.mem_aug hn hJ hQ h0 _ k' _)
    simpa only [e] using map_B1 S.π_comm (h hy)
  · intro E _ _ N k
    exact (A.short hQ k N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)).h1 (sm _)

def Act.coker (AV : Act K V) (AM : Act K M) (α : V.Hom M)
    (hα : ∀ (E : Type) [AddCommGroup E] [Module C E] g x, α.app E (AV.ρ E g x) = AM.ρ E g (α.app E x)) :
    Act K (coker α) where
  ρ E _ _ := (AM.ρ E).quotient (LinearMap.range (α.app E)) (by rintro g _ ⟨x, rfl⟩; exact ⟨_, hα E g x⟩)
  nat f g := by rintro ⟨x⟩; exact congrArg Submodule.Quotient.mk (AM.nat f g x)

variable {AV : Act K V} {AM : Act K M} {α : V.Hom M}
  (hα : ∀ (E : Type) [AddCommGroup E] [Module C E] g x, α.app E (AV.ρ E g x) = AM.ρ E g (α.app E x))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem short_coker {E : Type} [AddCommGroup E] [Module C E] (inj : Injective (α.app E)) :
    Short (AV.ρ E) (AM.ρ E) ((AV.coker AM α hα).ρ E) (α.app E) (Submodule.mkQ _) :=
  ⟨inj, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _, hα E, fun _ _ => rfl⟩

theorem isCompl_aug {p : ℕ} [Fact p.Prime] [NeZero q] {P D L : Subgroup G} (hn : 𝔫 ^ n ≤ J) (hJ : J ≤ 𝔫)
    (hV : V.IsExact J 𝔫) (hM : M.IsExact J 𝔫) (hp : (p : C) ∈ 𝔫) (hq : (q : C) ∈ J)
    (inj : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills J E → Injective (α.app E))
    (hDP : D ⊓ K ≤ P) (hL : IsGalPExt p P L) (dual : ∀ L', IsGalPExt p P L' → L' ≤ L → IsDual K (D ⊓ L') q)
    (sm : ∀ (E : Type) [AddCommGroup E] [Module C E] x, ∃ L, IsGalPExt p P L ∧ x ∈ Z0 (AM.ρ E) L)
    (h1 : Z1 ((AV.coker AM α hα).ρ (C ⧸ 𝔫)) D ≤ B1 ((AV.coker AM α hα).ρ (C ⧸ 𝔫)) D)
    (E : Type) [AddCommGroup E] [Module C E] (k : Kills J E) (htriv : TrivialOn (AV.ρ E) L) :
    IsCompl (LinearMap.range (α.app E)) (aug (AM.ρ E) (D ⊓ L)) := by
  have S := short_coker hα (inj E k)
  have smQ : ∀ (E : Type) [AddCommGroup E] [Module C E] x, ∃ L, IsGalPExt p P L ∧
      x ∈ Z0 ((AV.coker AM α hα).ρ E) L := by
    rintro E _ _ ⟨x⟩
    obtain ⟨L, hL, h⟩ := sm E x
    exact ⟨L, hL, fun g hg => congrArg Submodule.Quotient.mk (h g hg)⟩
  have smooth : ∀ {W : Type} [AddCommGroup W] [Module C W] {ρ : Representation C K W},
      (∀ x, ∃ L, IsGalPExt p P L ∧ x ∈ Z0 ρ L) → Smooth ρ := fun h x => by
    obtain ⟨L, hL, h⟩ := h x
    obtain ⟨O, hO⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      ⟨L.isClosed_of_isOpen hL.isOpen, hL.isOpen⟩ L.one_mem
    exact ⟨O, fun g hg => h g (hO hg)⟩
  generalize AV.coker AM α hα = A at h1 S smQ
  have hQ := coker_isExact α hV hM inj
  have h1' := fun L (hL : IsGalPExt p P L) => h1_inf hDP hL (nsmul_obj hp (coker α) (kills_quot 𝔫)) (smQ _) h1
  have h0 : ∀ x, x ∈ aug (A.ρ (C ⧸ 𝔫)) (D ⊓ L) := fun x => by
    obtain ⟨L', hL', h⟩ := smQ _ x
    obtain ⟨g, hg, e⟩ := (dual _ (hL.inf hL') inf_le_left).exists_sub
      (nsmul_obj hq (coker α) ((kills_quot 𝔫).anti hJ)) (h1' _ (hL.inf hL')) (x := x) fun g hg => h g hg.2.2
    exact Submodule.subset_span ⟨g, ⟨hg.1, hg.2.1⟩, e⟩
  have hU := dual L hL le_rfl
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    rw [hU.eq_zero_of_mem_aug S (smooth (sm E)) (nsmul_obj hq M k) (fun g hg => htriv g hg.2)
      (A.h1 hn hJ hQ hq hU (fun E _ _ => smooth (smQ E)) h0 (h1' L hL) E k) hx, map_zero]
  · rw [codisjoint_iff, ← Submodule.map_mkQ_eq_top, eq_top_iff]
    exact fun x _ => aug_le_map S.π_comm S.surj (A.mem_aug hn hJ hQ h0 E k x)

end ArtinSoluble.R.Local
