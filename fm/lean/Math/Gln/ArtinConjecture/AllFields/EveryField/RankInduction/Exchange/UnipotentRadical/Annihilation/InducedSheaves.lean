import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.SheafEigenvectors
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactInduction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open Filter Topology Function Sh _root_.ArtinAllFields.Cx
variable {R G H Q ι W : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [Group Q] [AddCommGroup W] [Module R W]

theorem finsupp_smul_top {I : Ideal R} {x : ι →₀ W} : x ∈ I • (⊤ : Submodule R _) ↔ ∀ i, x i ∈ I • (⊤ : Submodule R W) :=
  ⟨fun h i => Submodule.smul_top_le_comap_smul_top I (Finsupp.lapply i) h,
    fun h => x.sum_single ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_top_le_comap_smul_top I (Finsupp.lsingle i) (h i)⟩

theorem mem_mult {q : R} {x : W} : x ∈ Ideal.span {q} • (⊤ : Submodule R W) ↔ ∃ v, x = q • v := by
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, eq_comm]

section
variable (𝔅 : Set (G × H × R)) {V : Rep.{0} R H} (𝒦 : Set (Submodule R V))

structure IsCut : Prop extends IsSheaf V.ρ 𝒦 where
  op : ∃ c : V → V → V, (∀ y, c 0 y = 0) ∧ (∀ r : R, IsUnit r → ∀ g x y, r • V.ρ g (c x y) = c (r • V.ρ g x) (r • V.ρ g y)) ∧
    ∀ x y, ∀ k ∈ 𝒦, c x y - (if y ∈ k then x else 0) ∈ k

variable (V) in
theorem isCut_base (I : Ideal R) : IsCut {(I • ⊤ : Submodule R V)} :=
  have st (g x) : V.ρ g x ∈ (I • ⊤ : Submodule R V) ↔ x ∈ (I • ⊤ : Submodule R V) :=
    ⟨fun h => by simpa using Submodule.smul_top_le_comap_smul_top I (V.ρ g⁻¹) h, (Submodule.smul_top_le_comap_smul_top I (V.ρ g) ·)⟩
  ⟨⟨fun g => forall_eq.2 (Submodule.ext (st g)), fun x y => ⟨if y ∈ (I • ⊤ : Submodule R V) then x else 0, by simp⟩, fun _ _ h => by simpa using h⟩,
    fun x y => if y ∈ (I • ⊤ : Submodule R V) then x else 0, by simp, fun r u g x y => by simp only [Submodule.smul_mem_iff_of_isUnit _ u, st]; split_ifs <;> simp, by simp⟩

def pt (g : G) (k : Submodule R V) : Submodule R (indSub 𝔅 V) := k.comap (LinearMap.proj g ∘ₗ (indSub 𝔅 V).subtype)

theorem mem_pt {g} {k : Submodule R V} {f} : f ∈ pt 𝔅 g k ↔ f.1 g ∈ k := .rfl

variable {𝔅 𝒦} (h : IsCut 𝒦) (un : ∀ b ∈ 𝔅, IsUnit b.2.2)
include h un

theorem IsCut.ind_op (Z : Set G) : ∃ c : indSub 𝔅 V → indSub 𝔅 V → indSub 𝔅 V, (∀ y, c 0 y = 0) ∧
    (∀ r : R, IsUnit r → ∀ g x y, r • indRho 𝔅 V g (c x y) = c (r • indRho 𝔅 V g x) (r • indRho 𝔅 V g y)) ∧
    ∀ x y, ∀ k ∈ Set.image2 (pt 𝔅) Z 𝒦, c x y - (if y ∈ k then x else 0) ∈ k := by
  obtain ⟨c, z, e, s⟩ := h.op
  refine ⟨fun x y => ⟨fun g => c (x.1 g) (y.1 g), fun b m g => by simp only [e _ (un b m), x.2.1 b m, y.2.1 b m], (x.2.2.1.and y.2.2.1).mono fun _ k g => by simp only [k.1, k.2],
    x.2.2.2.imp fun C k => ⟨k.1, fun g n => by simp only [k.2 g n, z]⟩⟩, fun _ => Subtype.ext (funext fun _ => z _),
    fun r u g x y => Subtype.ext (funext fun a => by simpa using e r u 1 (x.1 (g⁻¹ * a)) (y.1 (g⁻¹ * a))), fun x y => Set.forall_mem_image2.2 fun g _ k m => ?_⟩
  have := s (x.1 g) (y.1 g) k m
  simp only [mem_pt]
  split_ifs at this ⊢ <;> exact this

theorem IsCut.sheaf {Z : Set G} (cl : IsClosed Z) (right : ∀ g ∈ Z, ∀ b ∈ 𝔅, g * b.1 ∈ Z) (j : Q →* G) (left : ∀ q, ∀ g ∈ Z, (j q)⁻¹ * g ∈ Z) :
    IsSheaf ((indRho 𝔅 V).comp j) (Set.image2 (pt 𝔅) Z 𝒦) where
  move q := Set.forall_mem_image2.2 fun g z k m => ⟨_, left q g z, k, m, rfl⟩
  cut x y := (h.ind_op un Z).elim fun c k => ⟨c x y, k.2.2 x y⟩
  compact x := by
    simp only [Set.forall_mem_image2, mem_pt]
    intro mo ex
    obtain ⟨C, c, su⟩ := (x 0).2.2.2
    refine (c.elim_directed_cover (fun n => (x n).1 ⁻¹' {v | ∀ k ∈ 𝒦, v ∈ k} ∪ Zᶜ) (fun n => (Cx.Ind.lc_of_smooth (x n).2.2.1 _).union cl.isOpen_compl)
      (fun g _ => Set.mem_iUnion.2 ((em (g ∈ Z)).elim (fun z => (h.compact _ (mo g z) (ex g z)).imp fun _ => .inl) fun z => ⟨0, .inr z⟩))
      (Monotone.directed_le fun _ _ l g o => (em (g ∈ Z)).imp_left fun z k m => mo g z k m l (o.resolve_right (· z) k m))).imp fun n cov g z k m => ?_
    by_cases! o : ∀ b ∈ 𝔅, g * b.1 ∉ C
    · exact mo g z k m n.zero_le (by simp [su g o])
    obtain ⟨b, r, o⟩ := o
    rw [← (x n).2.1 b r]
    exact k.smul_mem _ ((cov o).resolve_right (· (right g z b r)) _ (h.move _ k m))

theorem IsCut.ind : IsCut (V := (Sh.ind 𝔅).obj V) (Set.image2 (pt 𝔅) .univ 𝒦) := ⟨h.sheaf un isClosed_univ (by simp) (.id G) (by simp), h.ind_op un _⟩
end

theorem exists_res' [T2Space G] {U : ℕ → Subgroup G} (t : Cx.Ind.Tower U) {𝔅 : Set (G × H × R)} {V : Rep.{0} R H} {C D Z : Set G} (cD : IsCompact D) (oD : IsOpen D) (lD : C ⊆ D)
    (E : indSub 𝔅 V ≃ₗ[R] LocallyConstant C V) (hE : ∀ f c, E f c = f.1 c) (right : ∀ g ∈ Z, ∀ b ∈ 𝔅, g * b.1 ∈ Z) (meets : ∀ g, ∃ b ∈ 𝔅, g * b.1 ∈ C) :
    ∃ (ι : Type) (res : indSub 𝔅 V →ₗ[R] ι →₀ V), Surjective res ∧ ∀ (I : Ideal R) f, res f ∈ I • (⊤ : Submodule R (ι →₀ V)) ↔ ∀ g ∈ Z, f.1 g ∈ I • (⊤ : Submodule R V) := by
  obtain ⟨ι, e, ie, -, bas⟩ := t.exists_basis (R := R) (H := ⊥) (χ := 1) isClosed_singleton .one ∅ (C ∩ Z)
  have (f : indSub 𝔅 V) : ∃ w : ι →₀ V, ∀ a ∈ C ∩ Z, Cx.Ind.comb e w a = f.1 a :=
    ((bas V).2 (D.indicator f.1) ⟨by simp, (LocallyConstant.indicator ⟨_, Cx.Ind.lc_of_smooth f.2.2.1⟩ ⟨cD.isClosed, oD⟩).2, D, cD,
      fun a n => ⟨1, by simpa using Set.mem_of_indicator_ne_zero n⟩⟩ (by simp)).imp fun w k a m => (k a m).trans (Set.indicator_of_mem (lD m.1) _)
  choose r hr using this
  have ex {f : indSub 𝔅 V} {w : ι →₀ V} (k : ∀ a ∈ C ∩ Z, f.1 a = Cx.Ind.comb e w a) : r f = w := sub_eq_zero.1 ((bas V).1 _ fun a m => by simp [hr f a m, k a m])
  refine ⟨ι, ⟨⟨r, fun _ _ => ex fun a m => by simp [hr _ a m]⟩, fun _ _ => ex fun a m => by simp [hr _ a m]⟩, fun w => ?_, fun I f => ?_⟩
  · have : IsLocallyConstant (Cx.Ind.comb e w) := by
      induction w using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact .const 0
      | add _ _ a b => rw [map_add]; exact a.add b
      | single i v => rw [show Cx.Ind.comb e (.single i v) = fun a => e i a • v by ext; simp]; exact (ie i).lc.comp (· • v)
    exact ⟨E.symm ⟨_, this.comp_continuous continuous_subtype_val⟩, ex fun a m => (hE _ ⟨a, m.1⟩).symm.trans (by rw [E.apply_symm_apply]; rfl)⟩
  set L := I • (⊤ : Submodule R V)
  have nat (w : ι →₀ V) (a) : Cx.Ind.comb e (Finsupp.mapRange.linearMap L.mkQ w) a = L.mkQ (Cx.Ind.comb e w a) := by
    induction w using Finsupp.induction_linear with
    | add _ _ a b => simp only [map_add, Pi.add_apply, a, b]
    | _ => simp
  replace nat (a) (m : a ∈ C ∩ Z) : Cx.Ind.comb e (Finsupp.mapRange.linearMap L.mkQ (r f)) a = 0 ↔ f.1 a ∈ L := by rw [nat, hr f a m]; simp
  have z : Finsupp.mapRange.linearMap L.mkQ (r f) = 0 ↔ ∀ i, r f i ∈ L := by simp [Finsupp.ext_iff]
  refine (finsupp_smul_top.trans z.symm).trans ⟨fun z g m => ?_, fun k => (bas _).1 _ fun a m => (nat a m).2 (k a m.2)⟩
  obtain ⟨b, rel, c⟩ := meets g
  rw [← f.2.1 _ rel]
  exact L.smul_mem _ (Submodule.smul_top_le_comap_smul_top I _ ((nat _ ⟨c, right g m _ rel⟩).1 (by rw [z, map_zero]; rfl)))

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {T : Set (Pl K)} [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K}

theorem exists_res (fin : T.Finite) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (le : B.V ⊆ T) {V : Rep.{0} R (GA K M)} (h : IsSmoothRep V)
    {Z : Set (GA K N)} (right : ∀ g ∈ Z, ∀ b ∈ parRel X T δ B, g * b.1 ∈ Z) : ∃ (ι : Type) (res : indSub (parRel X T δ B) V →ₗ[R] ι →₀ V), Surjective res ∧
      ∀ (I : Ideal R) f, res f ∈ I • (⊤ : Submodule R (ι →₀ V)) ↔ ∀ g ∈ Z, f.1 g ∈ I • (⊤ : Submodule R V) := by
  obtain ⟨C, s⟩ := Par.exists_sec X fin le
  obtain ⟨E, hE⟩ := s.equiv R δ nil sm V h
  obtain ⟨D, cD, oD, lD⟩ : ∃ D, IsCompact D ∧ IsOpen D ∧ C ⊆ D := open Pointwise in
    ⟨C * (cong p K N : Set (GA K N)), s.compact.mul Lc.isCompact_cong, Lc.isOpen_cong.mul_left, Set.subset_mul_left _ (one_mem _)⟩
  obtain ⟨A, -, -, ex⟩ := Par.exists_rep X fin nil sm le h
  refine exists_res' BorelIwasawa.tower cD oD lD E hE right fun g => ?_
  obtain ⟨b, hb, c⟩ := s.meets g
  exact (ex b hb).elim fun x rel => ⟨(b, x), rel, c⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
