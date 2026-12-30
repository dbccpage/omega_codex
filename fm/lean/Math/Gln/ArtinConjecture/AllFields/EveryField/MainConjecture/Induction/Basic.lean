import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EF.MC.InducedClasses
open ArtinSoluble Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F F' : Fld E} {S T : K.Lev} {e : ℕ} {A B : Type}

abbrev Fix (S : K.Lev) : Prop := ∀ w ∈ S, w.IsFixed
theorem fix_sup (h : Fix S) (k : Fix T) : Fix (S ⊔ T) := fun w m => m.elim (h w) (k w)

theorem map_toCl {T : F.Lev} (l : F ≤ K) (m : S.set ⊆ T.set) (g) : Cl.map l m (T.toCl g) = S.toCl (Fld.res l g) := by
  have := Cl.map_cl (K := K.G) l m g.2
  rwa [cl_coe, cl_of_mem (l g.2)] at this

section
variable [CommRing A] {ψ : K.G → A} (h : ψ ∈ S.homs A)
include h

theorem homs_res (l : F ≤ K) : ψ ∘ Fld.res l ∈ (S.above l).homs A :=
  let ⟨f, e⟩ := S.mem_homs_iff.1 h
  (S.above l).mem_homs_iff.2 ⟨f.comp (Cl.map l le_rfl).toMonoidHom, fun g => (e _).trans (congrArg (fun x => (f x).toAdd) (map_toCl (T := S.above l) l le_rfl g).symm)⟩

theorem homs_unr {w} (hw : w ∉ S) {g : K.G} (hg : ↑g ∈ w.I) : ψ g = 0 := h.2 _ ((QuotientGroup.eq_one_iff _).1 (toCl_inertia hw hg))

theorem homs_pow (g) (k : ℕ) : ψ (g ^ k) = k * ψ g := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  simp [e]
end

theorem homs_surj {ψ} (h : ψ ∈ S.homs (ZMod p)) {g} (n : ψ g ≠ 0) : Surjective ψ := fun a => ⟨g ^ (a / ψ g).val, by simp [homs_pow h, n]⟩

theorem isPGroup_multiplicative_zmod_pow₂ (e : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ e))) := .of_card (n := e) (by simp)
theorem isFiniteZpModule_multiplicative_zmod_pow (e : ℕ) : IsFiniteZpModule p (Multiplicative (ZMod (p ^ e))) := .of_isPGroup (isPGroup_multiplicative_zmod_pow₂ e)

def IsClassTestFunction (φ : K.G → A) : Prop := ∃ S : K.Lev, Fix S ∧ ∃ f : S.LevelClassGroup → A, IsLocallyConstant f ∧ ∀ g, φ g = f (S.toCl g)

theorem IsClassTestFunction.of_homs [CommRing A] [TopologicalSpace A] [DiscreteTopology A] (_ : IsFiniteZpModule p (Multiplicative A)) (hS : Fix S) {ψ} (h : ψ ∈ S.homs A) : IsClassTestFunction ψ :=
  let ⟨f, e⟩ := S.mem_homs_iff.1 h
  ⟨S, hS, _, ((IsLocallyConstant.iff_continuous f).2 (IsFiniteZpModule.continuous (p := p) f)).comp Multiplicative.toAdd, e⟩

theorem IsClassTestFunction.res {φ : K.G → A} (h : IsClassTestFunction φ) (l : F ≤ K) : IsClassTestFunction (φ ∘ Fld.res l) :=
  let ⟨S, hS, f, c, e⟩ := h
  ⟨S.above l, hS, _, c.comp_continuous (Cl.map l le_rfl).continuous, fun g => (e _).trans (congrArg f (map_toCl (T := S.above l) l le_rfl g).symm)⟩

theorem IsClassTestFunction.map₂ {C : Type} {φ : K.G → A} {φ' : K.G → B} (h : IsClassTestFunction φ) (k : IsClassTestFunction φ') (m : A → B → C) : IsClassTestFunction fun g => m (φ g) (φ' g) := by
  obtain ⟨S, hS, f, c, e⟩ := h
  obtain ⟨T, hT, f', c', e'⟩ := k
  have a : S.set ⊆ (S ⊔ T).set := Set.subset_union_left
  have b : T.set ⊆ (S ⊔ T).set := Set.subset_union_right
  exact ⟨S ⊔ T, fix_sup hS hT, _, (c.comp_continuous (Cl.map le_rfl a).continuous).comp₂ (c'.comp_continuous (Cl.map le_rfl b).continuous) m,
    fun g => congrArg₂ m ((e g).trans (congrArg f (map_toCl le_rfl a g).symm)) ((e' g).trans (congrArg f' (map_toCl le_rfl b g).symm))⟩

open Classical in
def galoisExtendByZero (φ : F.G → ℤ) (x : 𝔾 p) : ℤ := if h : x ∈ F.G then φ ⟨x, h⟩ else 0

local instance : Fintype (K.G ⧸ F.G.subgroupOf K.G) := .ofFinite _

theorem ind_eq (φ : F.G → ℤ) (g) : ind K φ g = ∑ q : K.G ⧸ F.G.subgroupOf K.G, galoisExtendByZero φ (q.out⁻¹ * g * q.out).1 := finsum_eq_sum_of_fintype _

theorem ind_reps [Fintype A] {φ : F.G → ℤ} (h : ∀ s g, φ (s⁻¹ * g * s) = φ g) (r : A → K.G)
    (b : Bijective fun a => (r a : K.G ⧸ F.G.subgroupOf K.G)) (g) : ind K φ g = ∑ a, galoisExtendByZero φ ((r a)⁻¹ * g * r a).1 := by
  have H (s) (hs : s ∈ F.G) (x) : galoisExtendByZero φ (s⁻¹ * x * s) = galoisExtendByZero φ x := by
    have : s⁻¹ * x * s ∈ F.G ↔ x ∈ F.G := by rw [mul_mem_cancel_right hs, mul_mem_cancel_left (inv_mem hs)]
    by_cases m : x ∈ F.G
    · rw [galoisExtendByZero, galoisExtendByZero, dif_pos m, dif_pos (this.2 m)]; exact h ⟨s, hs⟩ ⟨x, m⟩
    · rw [galoisExtendByZero, galoisExtendByZero, dif_neg m, dif_neg (mt this.1 m)]
  rw [ind_eq, ← b.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (F.G.subgroupOf K.G) (r a)
  rw [e, eq_comm, ← H s.1.1 s.2]
  simp [mul_assoc]

theorem ind_self {φ : K.G → ℤ} (h : ∀ s g, φ (s⁻¹ * g * s) = φ g) : ind K φ = φ := funext fun g => by
  rw [ind_reps h (fun _ : Unit => 1) ⟨fun _ _ _ => rfl, QuotientGroup.mk_surjective.forall.2 fun x => ⟨(), QuotientGroup.eq.2 (by simp)⟩⟩,
    Fintype.sum_unique, inv_one, one_mul, mul_one]
  exact dif_pos g.2

theorem ind_ind (l : F ≤ K) (l' : F' ≤ F) {φ : F'.G → ℤ} (h : ∀ s g, φ (s⁻¹ * g * s) = φ g) : ind K (ind F φ) = ind K φ := funext fun g => by
  have r (x) : (Fld.res l x).1 = x.1 := rfl
  rw [ind_reps h (fun q : (K.G ⧸ F.G.subgroupOf K.G) × (F.G ⧸ F'.G.subgroupOf F.G) => q.1.out * Fld.res l q.2.out), ind_eq, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [galoisExtendByZero]
    split_ifs with m
    · simp [ind_eq, r, mul_assoc]
    · refine (Finset.sum_eq_zero fun t _ => dif_neg fun k => m ?_).symm
      simpa [r, mul_assoc] using F.G.mul_mem (F.G.mul_mem t.out.2 (l' k)) (inv_mem t.out.2)
  refine ⟨fun ⟨a, b⟩ ⟨c, d⟩ e => ?_, QuotientGroup.mk_surjective.forall.2 fun x => ?_⟩
  · replace e := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
    obtain rfl : a = c := by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' c, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa [r, mul_assoc] using F.G.mul_mem (F.G.mul_mem b.out.2 (l' e)) (inv_mem d.out.2)
    congr 1
    rw [← QuotientGroup.out_eq' b, ← QuotientGroup.out_eq' d, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [r, mul_assoc] using e
  · obtain ⟨⟨s, hs⟩, e⟩ := QuotientGroup.mk_out_eq_mul (F.G.subgroupOf K.G) x
    obtain ⟨t, e'⟩ := QuotientGroup.mk_out_eq_mul (F'.G.subgroupOf F.G) (⟨s, hs⟩⁻¹)
    refine ⟨(x, QuotientGroup.mk ⟨s, hs⟩⁻¹), (QuotientGroup.eq.2 ?_).symm⟩
    rw [e, e', Subgroup.mem_subgroupOf]
    simpa [r, mul_assoc] using Subgroup.mem_subgroupOf.1 t.2

theorem ind_mem {X} {Φ : Fld E → Prop} (l : IsInGaloisPExtension K F) {f} (h : f ∈ induced F X fun F _ => Φ F) : ind K f ∈ induced K X fun F _ => Φ F := by
  let I : (F.G → ℤ) →+ K.G → ℤ := .mk' (ind K) fun a b => funext fun g => by
    simp only [Pi.add_apply, ind_eq, ← Finset.sum_add_distrib, galoisExtendByZero, dite_add_dite, add_zero]
  refine (AddSubgroup.closure_le (AddSubgroup.comap I (induced K X fun F _ => Φ F))).2 ?_ h
  rintro _ ⟨F', k, hΦ, S, U, φ, a, b, rfl⟩
  exact AddSubgroup.subset_closure ⟨F', l.trans k, hΦ, S, U, φ, a, b, ind_ind l.le k.le (by classical simp [virtualCharacter])⟩

theorem ind_ker [CommRing A] [Fintype A] [DecidableEq A] {ψ} (h : ψ ∈ S.homs A) (su : Surjective ψ) (ker : ∀ g : K.G, ↑g ∈ F.G ↔ ψ g = 0)
    (φ : F.G → ℤ) (g : K.G) (c : A → ℤ) (H : ↑g ∈ F.G → ∀ (s : K.G) m, φ ⟨(s⁻¹ * g * s).1, m⟩ = c (ψ s)) :
    ind K φ g = if ψ g = 0 then ∑ a, c a else 0 := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  have k (s : K.G) : (s⁻¹ * g * s).1 ∈ F.G ↔ ψ g = 0 := by rw [ker]; simp [e]
  have q (a b : K.G) : (a : K.G ⧸ F.G.subgroupOf K.G) = b ↔ ψ a = ψ b := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ker]; simp [e, neg_add_eq_zero]
  rw [ind_eq]
  split_ifs with z
  · exact Fintype.sum_bijective (fun q : K.G ⧸ F.G.subgroupOf K.G => ψ q.out) ⟨fun a b e => by simpa using (q _ _).2 e, su.forall.2 fun x => ⟨x, (q _ _).1 (by simp)⟩⟩ _ _
      fun q => (dif_pos ((k _).2 z)).trans (H ((ker g).2 z) _ _)
  · exact Finset.sum_eq_zero fun _ _ => dif_neg (mt (k _).1 z)

def digit (x : ZMod (p ^ (e + 1))) : ZMod p := (x.val / p ^ e : ℕ)

theorem digit_add (x : ZMod (p ^ (e + 1))) (a : ℕ) : digit (x + p ^ e * a : ZMod (p ^ (e + 1))) = digit x + (a : ZMod p) := by
  have k (n : ℕ) : digit (n : ZMod (p ^ (e + 1))) = (n / p ^ e : ℕ) := by rw [digit, ZMod.val_natCast, pow_succ, Nat.mod_mul_right_div_self, ZMod.natCast_mod]
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, k, k, Nat.add_mul_div_left _ _ (Nat.pos_of_neZero _), Nat.cast_add]

@[simp] theorem digit_zero : digit (0 : ZMod (p ^ (e + 1))) = 0 := by simp [digit]

variable (X : Set (Place p)) (Φ : Fld E → Prop)

structure IsClassTrivialAt (S : K.Lev) (β : K.G → ZMod p) : Prop where
  field : IsFixedField K.G
  fix : Fix S
  mem : β ∈ S.homs (ZMod p)
  triv : ∀ w ∈ X, ∀ g : K.G, ↑g ∈ w.D → β g = 0

def IsInductionSolvable (β : K.G → ZMod p) : Prop := ∀ φ : K.G → ℤ, IsClassTestFunction φ → (fun g => if β g = 0 then 0 else p * φ g) ∈ induced K X fun F _ => Φ F

variable {X Φ} {β : K.G → ZMod p}

theorem pExt_refl (h : IsFixedField K.G) : IsInGaloisPExtension K K := ⟨le_rfl, h, 0, fun _ h => pow_mem h _⟩

namespace IsClassTrivialAt
variable (b : IsClassTrivialAt X S β)
include b

theorem res (l : IsInGaloisPExtension K F) : IsClassTrivialAt X (S.above l.le) (β ∘ Fld.res l.le) := ⟨l.fixed, b.fix, homs_res b.mem _, fun w hw _ hg => b.triv w hw _ hg⟩

theorem wlog (H : Surjective β → IsInductionSolvable X Φ β) : IsInductionSolvable X Φ β := by
  by_cases! h : ∀ g, β g = 0
  · intro φ _; simp only [h, if_true]; exact zero_mem _
  · exact H (homs_surj b.mem h.choose_spec)

theorem done (h : Φ K) : IsInductionSolvable X Φ β := b.wlog fun su φ ⟨T, hT, f, c, e⟩ => by
  obtain ⟨χ, hχ⟩ := (S ⊔ T).mem_homs_iff.1 (S.homs_mono le_sup_left b.mem)
  have m : T.set ⊆ (S ⊔ T).set := Set.subset_union_right
  have := Fld.zpFinite_zmod (p := p)
  let U : OpenSubgroup (S ⊔ T).LevelClassGroup := ⟨χ.ker, (isOpen_discrete {1}).preimage (IsFiniteZpModule.continuous (p := p) χ)⟩
  have hU (g) : (S ⊔ T).toCl g ∈ U ↔ β g = 0 := by rw [hχ]; rfl
  have q := QuotientGroup.quotientKerEquivOfSurjective χ fun a => let ⟨g, e⟩ := su a.toAdd; ⟨_, (hχ g).symm.trans e⟩
  have ix : U.index = p := (Nat.card_congr q.toEquiv).trans (by simp)
  obtain ⟨f, e⟩ : ∃ f : LocallyConstant (S ⊔ T).LevelClassGroup ℤ, ∀ g, f ((S ⊔ T).toCl g) = φ g :=
    ⟨⟨_, c.comp_continuous (Cl.map le_rfl m).continuous⟩, fun g => (congrArg f (map_toCl le_rfl m g)).trans (e g).symm⟩
  refine AddSubgroup.subset_closure ⟨K, pExt_refl b.field, h, S ⊔ T, U, -f, ⟨le_rfl, fix_sup b.fix hT⟩,
    ⟨q.isCyclic.2 inferInstance, fun w hw g hg => (QuotientGroup.eq_one_iff _).2 ((hU g).2 (b.triv w hw g hg)), nofun⟩, ?_⟩
  rw [ind_self (by classical simp [virtualCharacter])]
  simp [virtualCharacter, hU, ix, e, mul_comm]

theorem step (hT : Fix T) {ψ} (hψ : ψ ∈ T.homs (ZMod p)) {g₁} (g0 : β g₁ = 0) (g1 : ψ g₁ ≠ 0)
    (H : ∀ (j : ZMod p) F (l : IsInGaloisPExtension K F), (∀ g : K.G, ↑g ∈ F.G ↔ (ψ - j • β) g = 0) → IsInductionSolvable X Φ (β ∘ Fld.res l.le)) : IsInductionSolvable X Φ β := fun φ hφ => by
  suffices k : ∀ j : ZMod p, (fun g => if (ψ - j • β) g = 0 then if β g = 0 then 0 else p * φ g else 0) ∈ induced K X fun F _ => Φ F by
    convert AddSubgroup.sum_mem _ (t := .univ) fun j _ => k j with g
    by_cases z : β g = 0
    · simp [z]
    · simp [z, sub_eq_zero, ← div_eq_iff z]
  intro j
  have m : ψ - j • β ∈ (S ⊔ T).homs (ZMod p) := sub_mem (T.homs_mono le_sup_right hψ) (Submodule.smul_mem _ _ (S.homs_mono le_sup_left b.mem))
  have ex := fun ψ => exists_field b.field (fix_sup b.fix hT) (e := 1) (ψ := ψ)
  rw [pow_one] at ex
  obtain ⟨F, l, ker⟩ := ex _ m
  obtain ⟨V, e, hV, ω, hω, cj⟩ := exists_omega b.field (fix_sup b.fix hT) m (S.homs_mono le_sup_left b.mem) l.le ker
  convert ind_mem l (H j F l ker _ ((hφ.res l.le).map₂ (.of_homs (isFiniteZpModule_multiplicative_zmod_pow _) hV.fixed hω) fun a x => if digit x = 0 then a else 0)) with g
  have su := homs_surj m (g := g₁) (by simpa [g0])
  by_cases hg : ↑g ∈ F.G
  swap
  · rw [ind_ker m su ker _ g 0 (absurd · hg), if_neg (mt (ker g).2 hg)]; simp
  rw [ind_ker m su ker _ g fun a => if β g = 0 then 0 else p * if digit (ω ⟨g, hg⟩) + a * β g = 0 then φ g else 0]
  · by_cases z : β g = 0
    · simp [z]
    · simp [z, add_eq_zero_iff_neg_eq, ← div_eq_iff z]
  · intro _ s hs
    have inv {A : Type} {f : K.G → A} : IsClassTestFunction f → (f ∘ Fld.res l.le) ⟨_, hs⟩ = f g := fun ⟨_, _, _, _, e⟩ => by
      change f (s⁻¹ * g * s) = _; simp [e]
    rw [inv hφ, inv (.of_homs Fld.zpFinite_zmod b.fix b.mem), cj s ⟨g, hg⟩ ⟨_, hs⟩ rfl, digit_add, ZMod.natCast_zmod_val]; rfl

theorem solvable_of_purges (hX : pPlaces p ⊆ X) {keep N Ψ} (h : Purges keep N Ψ K) (unr : ∀ w ∈ N, ∀ g : K.G, ↑g ∈ w.I → β g = 0)
    (H : ∀ F (l : IsInGaloisPExtension K F), Ψ F → IsInductionSolvable X Φ (β ∘ Fld.res l.le)) : IsInductionSolvable X Φ β := by
  induction h with
  | done h => exact H _ (pExt_refl b.field) h
  | @step K T Z ψ₀ hZ hN h0 _ _ ih =>
    obtain ⟨V, hV, ψ, hψ, ram, tr, g, ⟨w, hw, hg⟩, ne⟩ := exists_class b.field (fix_sup b.fix hZ.fixed)
      (N := {w ∈ tames T | ∀ g : K.G, ↑g ∈ w.I → ψ₀ g = 0}) (fun s hs w h => ⟨⟨T.isLevel.stable s hs w h.1.1, by simpa using h.1.2⟩, fun g hg => by
        obtain ⟨f, e⟩ := Z.mem_homs_iff.1 h0
        simpa [e] using h.2 (⟨s, hs⟩⁻¹ * g * ⟨s, hs⟩) (Place.mem_I_smul.1 hg)⟩) fun w h => ⟨.inr (hZ.le h.1.1), h.1.2⟩
    obtain ⟨l1, l2⟩ := sup_le_iff.1 hV.le
    have m := add_mem hψ (Z.homs_mono l2 h0)
    have z1 := homs_unr b.mem (fun h => hw (.inl h)) hg
    have z2 := homs_unr h0 (fun h => hw (.inr h)) hg
    refine b.step hV.fixed m z1 (by simpa [z2]) fun j F l ker => ih F _ ⟨l.le, ker,
      ⟨V, ⟨l2, hV.fixed⟩, sub_mem m (Submodule.smul_mem _ _ (S.homs_mono l1 b.mem))⟩, fun w hw g hg => ?_, fun w hw => ?_,
      g, ⟨w, fun h => hw (.inr h), hg⟩, by simpa [z1, z2]⟩ (b.res l) (fun w hw _ hg => unr w hw _ hg) fun F' l' => H F' (l.trans l')
    · simp [b.triv w (hX hw) g hg, tr w ⟨.inl (S.isLevel.2 hw), fun h => h.1.2 hw⟩ g hg]
    by_cases! c : ∀ g : K.G, ↑g ∈ w.I → ψ₀ g = 0
    · exact (ram w ⟨hw, c⟩).imp fun g h => ⟨h.1, by simpa [c g h.1, unr w (hN hw) g h.1] using h.2⟩
    · exact c.imp fun g h => ⟨h.1, by
        simpa [tr w ⟨.inr (hZ.le hw.1), fun k => h.2 (k.2 g h.1)⟩ g (w.I_le_D h.1), unr w (hN hw) g h.1] using h.2⟩

end IsClassTrivialAt

theorem indicator_pow_mem_induced (hK : IsFixedField K.G) (hS : Fix S) {N : Set (Place p)}
    (H : ∀ F, IsInGaloisPExtension K F → (∀ w ∈ X, w.Split K.G F.G) → ∀ (T : F.Lev) β, IsClassTrivialAt X T β → (∀ w ∈ N, ∀ g : F.G, ↑g ∈ w.I → β g = 0) → IsInductionSolvable X Φ β)
    {ξ} (h : ξ ∈ S.homs (ZMod (p ^ e))) (su : Surjective ξ) (tr : ∀ w ∈ X, ∀ g : K.G, ↑g ∈ w.D → ξ g = 0) (unr : ∀ w ∈ N, ∀ g : K.G, ↑g ∈ w.I → ξ g = 0) :
    (fun g => if ξ g = 0 then 0 else (p : ℤ) ^ e) ∈ induced K X fun F _ => Φ F := by
  induction e with
  | zero =>
    have z (g) : ξ g = 0 := Subsingleton.elim (α := ZMod 1) _ _
    simp only [z, if_true]; exact zero_mem _
  | succ e ih =>
    have c := ZMod.castHom (pow_dvd_pow p (e.le_add_right 1)) (ZMod (p ^ e))
    have D (x) (z : c x = 0) : (digit x = 0 ↔ x = 0) ∧ ∀ y, digit (y + x) = digit y + digit x := by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
      obtain ⟨a, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 ((map_natCast c n).symm.trans z)
      have := digit_add (0 : ZMod (p ^ (e + 1))) a
      rw [zero_add, digit_zero, zero_add] at this
      rw [ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, this, ZMod.natCast_eq_zero_iff]
      exact ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_neZero (p ^ e))).symm, fun y => digit_add y a⟩
    have m : c ∘ ξ ∈ S.homs _ := ⟨by simp [h.1], fun g k => by simp [h.2 g k]⟩
    have su' := (ZMod.ringHom_surjective c).comp su
    obtain ⟨F, l, ker⟩ := exists_field hK hS m
    have r := homs_res h l.le
    have W := H F l (fun w hw g hg => (ker ⟨g, hg.2⟩).2 (by simp [tr w hw ⟨g, hg.2⟩ hg.1])) (S.above l.le) (fun g => digit ((ξ ∘ Fld.res l.le) g))
      ⟨l.fixed, hS, ⟨fun a b => (congrArg digit (r.1 a b)).trans ((D _ ((ker (Fld.res l.le b)).1 b.2)).2 _), fun g k => (congrArg digit (r.2 g k)).trans digit_zero⟩,
        fun w hw g hg => by simp [tr w hw (Fld.res l.le g) hg]⟩ (fun w hw g hg => by simp [unr w hw (Fld.res l.le g) hg])
      (fun _ => 1) ⟨S.above l.le, hS, _, .const 1, fun _ => rfl⟩
    convert add_mem (ind_mem l W) (nsmul_mem (ih m su' (fun w hw g hg => by simp [tr w hw g hg]) fun w hw g hg => by simp [unr w hw g hg]) p) with g
    rw [Pi.add_apply, ind_ker m su' ker _ g fun _ => if digit (ξ g) = 0 then 0 else p]
    · by_cases z : c (ξ g) = 0
      · simp [z, (D _ z).1, pow_succ (p : ℤ)]
      · simp [z, show ξ g ≠ 0 from fun e => z (by simp [e]), pow_succ' (p : ℤ)]
    · intro _ s hs
      obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
      beta_reduce
      rw [show (ξ ∘ Fld.res l.le) ⟨_, hs⟩ = ξ g by change ξ (s⁻¹ * g * s) = _; simp [e], mul_one]

end ArtinAllFields.EF.MC.InducedClasses
