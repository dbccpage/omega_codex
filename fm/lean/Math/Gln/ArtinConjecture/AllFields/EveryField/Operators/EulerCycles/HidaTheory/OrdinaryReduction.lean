import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.ControlTheorem
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
variable {p N : ℕ} [Fact p.Prime] {K O C M M' M'' : Type} [Field K] [NumberField K] [CommRing O] [Field C] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup M''] [Module O M''] {T : Set (Pl K)} (X : Side p K) {a : GA K N}
  (D : Dat p N O C T) {f : GA K N → O} {S : Set (Pl K)}

theorem Dat.eqv (m : f ∈ D.ps) (a) (b : standardFlagStabilizer p N T) : f (a * b) = D.χ b * f a := m.1 a b

theorem Dat.mul_mem (m : f ∈ D.ps) {g : GA K N → O} (lc : IsLocallyConstant g) (inv : ∀ a (b : standardFlagStabilizer p N T), g (a * b) = g a) : g * f ∈ D.ps :=
  ⟨fun a b => by simp [inv, D.eqv m, mul_left_comm], fun a => (m.2.1 a).map (g · • .id) fun _ => (lc.eventually_eq a).mono (by simp +contextual),
    m.2.2.imp fun _ k => ⟨k.1, fun a n => k.2 a (right_ne_zero_of_mul n)⟩⟩

theorem Dat.radius (m : f ∈ D.ps) : ∃ V ∈ 𝓝 (1 : GA K N), ∀ y, ∃ α ∈ D.𝔄, ∀ u ∈ V, D.e (f (u * y)) = α (u * y) := by
  obtain ⟨Y, c, su⟩ := m.2.2
  obtain ⟨V, n, k⟩ := LA.radius (f := f) (fun a => (m.2.1 a).al .id) ((isCompact_cong (p := p)).mul c) (m := fun x => x.2 * x.1) (by fun_prop)
  refine ⟨_, inter_mem n ((isOpen_cong (p := p)).mem_nhds (one_mem _)), fun y => ?_⟩
  by_cases! z : ∀ u ∈ cong p K N, f (u * y) = 0
  · exact ⟨0, zero_mem _, fun u m => by simp [z u m.2]⟩
  obtain ⟨u, mu, z⟩ := z
  obtain ⟨b, mb⟩ := su _ z
  obtain ⟨α, h, e⟩ := k (y * b) ⟨u⁻¹, inv_mem mu, _, mb, by simp [mul_assoc]⟩
  refine ⟨_, D.𝔄.smul_mem (D.e (D.χ b)⁻¹.val * D.ψ b) h, fun u o => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← D.eig α h, mul_assoc, ← e u o.1, ← mul_assoc, D.eqv m, ← map_mul, Units.inv_mul_cancel_left]

theorem stabilizer_mem_off (le : T ⊆ S) (b : standardFlagStabilizer p N T) : b.1 ∈ Tr.off S (cong p K N) := by
  have := part_mem_cong Sᶜ (mem_stb_iff_part_mem.1 b.2).2
  rwa [part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 le)] at this

theorem Dat.compact (le : T ⊆ S) (m : f ∈ D.ps) : ∃ Y, IsCompact Y ∧ ∀ a, part Sᶜ a ∉ Y → f a = 0 :=
  let ⟨_, c, k⟩ := m.2.2
  ⟨_, (c.image (continuous_part Sᶜ)).mul (isCompact_cong (p := p)), fun a => not_imp_comm.1 fun n => (k a n).elim fun b m =>
    ⟨_, ⟨_, m, rfl⟩, part Sᶜ b⁻¹.1, stabilizer_mem_off le _, by simp⟩⟩

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem coeff_mem {Y Z : Type} {e : O →+* C} (inj : Injective e) {𝔅 : Submodule C (Y → C)} (fg : 𝔅.FG) {𝒮 : Submodule O (Z → O)} (Φ : Y → 𝒮) (l : 𝒮 →ₗ[O] O)
    (h : ∀ z, (fun y => e ((Φ y).1 z)) ∈ 𝔅) : (fun y => e (l (Φ y))) ∈ 𝔅 := by
  let := e.toAlgebra
  obtain ⟨k, g, sp⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (fg_comap inj fg (S := (𝔅.restrictScalars O).comap ((Algebra.linearMap O C).compLeft Y)) fun _ => id)
  choose c hc using fun z => (Submodule.mem_span_range_iff_exists_fun O).1 (sp.ge (x := fun y => (Φ y).1 z) (h z))
  obtain ⟨u, hu⟩ := extend (div_field inj) 𝒮.subtype (Algebra.linearMap O C ∘ₗ l) fun x e => by rw [show x = 0 from Subtype.ext e, map_zero]
  convert 𝔅.sum_mem (t := .univ) fun i _ => 𝔅.smul_mem (u (c · i)) (x := e ∘ g i) (sp.le (Submodule.subset_span ⟨i, rfl⟩)) with y
  refine (hu (Φ y)).symm.trans ?_
  rw [show 𝒮.subtype (Φ y) = ∑ i, g i y • (c · i) from funext fun z => by simpa [mul_comm] using (congrFun (hc z) y).symm, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (u.map_smul ..).trans (mul_comm (e _) _)

theorem Dat.div_mem {c : O} (z : c ≠ 0) (m : c • f ∈ D.ps) : f ∈ D.ps := by
  refine ⟨fun a b => mul_left_cancel₀ z ((D.eqv m a b).trans (mul_left_comm _ c _)), fun a => ?_, m.2.2.imp fun _ k => ⟨k.1, fun a n => k.2 a (mul_ne_zero z n)⟩⟩
  obtain ⟨α, h, e⟩ := (m.2.1 a).al .id
  exact (LA.base (f := f) (1 : O) ⟨_, D.𝔄.smul_mem (D.e c)⁻¹ h, e.mono fun _ e => by simp [← e, (map_ne_zero_iff _ D.inj).2 z]⟩).congr (by simp)

variable [Algebra ℤ_[p] O] [NeZero N] {δ : Fin N → (Af K)ˣ →* Oˣ}

variable (δ) in
structure Dat.For : Prop where
  lev : IsLev p T
  chi : D.χ = chi X T δ
  lc : ∀ I : Ideal O, I ≠ ⊥ → ∀ f ∈ D.ps, IsLocallyConstant (Ideal.Quotient.mk I ∘ f)

variable (δ) in
abbrev characterModIdeal (I : Ideal O) (i : Fin N) : (Af K)ˣ →* (O ⧸ I)ˣ := (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (δ i)

namespace Dat.For
variable {X D} (h : D.For X δ) {I : Ideal O}
include h

theorem inv (le : T ⊆ S) (m : f ∈ D.ps) {u} (k : part Sᶜ u ∈ cong p K N) (a) : f (a * part Sᶜ u) = f a := by
  have e : part T (part Sᶜ u) = 1 := by rw [part_part, ← Set.diff_eq, Set.diff_eq_empty.2 le, part_empty]
  refine (D.eqv m a ⟨_, mem_stb_iff_part_mem.2 ⟨e ▸ one_mem _, part_mem_cong _ k⟩⟩).trans ?_
  rw [h.chi, chi_eq X (t := 1) (by simp [e, Side.IsTri])]; simp

theorem carry (le : T ⊆ S) (m : f ∈ D.ps) (x a) : Tr.carry S (cong p K N) f x a ∈ D.ps := by
  have o := Tr.isOpen_off (S := S) (isLv_congruence_group (p := p) (K := K) (N := N))
  have o : IsClopen _ := ⟨Subgroup.isClosed_of_isOpen _ o, o⟩
  convert D.left_I _ (D.mul_mem (D.left_I f m x) (LocallyConstant.charFn O o).2 fun a b => by
    simp [LocallyConstant.coe_charFn, Set.indicator_apply, Subgroup.mul_mem_cancel_right _ (stabilizer_mem_off le b)]) a⁻¹ with y
  unfold Tr.carry; split_ifs with k
  · rw [← h.inv le m k, mul_assoc, part_mul_compl]; simp [LocallyConstant.coe_charFn, k]
  · simp [LocallyConstant.coe_charFn, k]

theorem chi_mod (b) : (BorelIwasawa.chi X T (characterModIdeal δ I) b).val = Ideal.Quotient.mk I (D.χ b) := by
  have e (t) : X.wt T (characterModIdeal δ I) t = Units.map (Ideal.Quotient.mk I).toMonoidHom (X.wt T δ t) := by simp only [wt_apply, map_prod, map_inv, map_mul, map_pow]; rfl
  rw [h.chi]; exact congrArg Units.val (e _)

theorem exists_unit {Y : Set (GA K N)} (c : IsCompact Y) : ∃ u ∈ D.ps, ∀ y ∈ Y, residue O (u y) ≠ 0 := by
  have lc : ∀ f ∈ D.ps, IsLocallyConstant (residue O ∘ f) := h.lc _ (IsDiscreteValuationRing.not_a_field O)
  refine c.induction_on ⟨0, zero_mem _, by simp⟩ (fun _ _ le ⟨u, m, k⟩ => ⟨u, m, fun y o => k y (le o)⟩) (fun _ _ ⟨u, m, k⟩ ⟨u', m', k'⟩ => ?_) fun y _ => ?_
  · refine ⟨_, add_mem m (D.mul_mem m' ((lc u m).comp (if · = 0 then 1 else 0)) fun a b => by simp [D.eqv m]), fun y o => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, comp_apply]; split_ifs with z
    · rw [map_add, z, zero_add, one_mul]; exact k' y (o.resolve_left (k y · z))
    · rwa [zero_mul, add_zero]
  · obtain ⟨u, m, e⟩ := D.exists_one h.lev
    have m := D.left_I u m y⁻¹
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((lc _ m).eventually_eq y), _, m, fun x k => Eq.trans_ne k (by simp [e])⟩

variable (ne : I ≠ ⊥)
include ne

theorem mem (m : f ∈ D.ps) : Ideal.Quotient.mk I ∘ f ∈ X.ps (O ⧸ I) T (characterModIdeal δ I) := (mem_ps X).2
  ⟨fun a b => by simp only [comp_apply, D.eqv m, map_mul, Units.smul_def, h.chi_mod, smul_eq_mul], h.lc I ne f m,
    m.2.2.imp fun _ k => ⟨k.1, fun a n => k.2 a fun z => n (by simp [z])⟩⟩

theorem isChange : IsChange (Ideal.Quotient.mk I).toSemilinearMap (X.sys D.ps ∅) (X.ord T (characterModIdeal δ I) ∅ (O ⧸ I)) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => h.mem ne, fun _ f z => null_of X (f := f) z fun e => by simp [e]⟩

theorem lift {g} (m : g ∈ X.ps (O ⧸ I) T (characterModIdeal δ I)) : ∃ f ∈ D.ps, Ideal.Quotient.mk I ∘ f = g := by
  obtain ⟨eqv, lc, Y, c, su⟩ := (mem_ps X).1 m
  obtain ⟨u, mu, un⟩ := h.exists_unit c
  choose s hs using Ideal.Quotient.mk_surjective (I := I)
  refine ⟨_, D.mul_mem mu ((lc.mul ((h.lc I ne u mu).comp Ring.inverse)).comp s) fun a b => congrArg s ?_, funext fun a => ?_⟩
  · simp only [Pi.mul_apply, comp_apply, eqv, D.eqv mu, map_mul, ← h.chi_mod, Ring.mul_inverse_rev, Ring.inverse_unit, Units.smul_def, smul_eq_mul]
    rw [mul_comm (Ring.inverse _), mul_mul_mul_comm, Units.mul_inv, one_mul]
  · simp only [Pi.mul_apply, comp_apply, map_mul, hs]
    by_cases z : g a = 0
    · simp [z]
    obtain ⟨b, m⟩ := su a z
    exact Ring.inverse_mul_cancel_right _ _ (.map _ (by simpa [D.eqv mu] using un _ m))

theorem isRed : IsRed (change (Ideal.Quotient.mk I).toSemilinearMap (X.sys D.ps ∅) (X.ord T (characterModIdeal δ I) ∅ (O ⧸ I))) := by
  have ch := h.isChange ne
  obtain ⟨c, hc⟩ : ∃ c : O, ∀ x, x ∈ I ↔ c ∣ x := ⟨_, fun _ => Submodule.IsPrincipal.mem_iff_generator_dvd I⟩
  have c0 : c ≠ 0 := fun e => ne (Ideal.ext fun x => by rw [hc, e, zero_dvd_iff, Ideal.mem_bot])
  have this (g) : ∃ f ∈ D.ps, (g = 0 → f = 0) ∧ (g ∈ X.ps (O ⧸ I) T (characterModIdeal δ I) → Ideal.Quotient.mk I ∘ f = g) := by
    by_cases! k : g ∈ X.ps (O ⧸ I) T (characterModIdeal δ I) → g = 0
    · exact ⟨0, zero_mem _, fun _ => rfl, fun m => by simp [k m]⟩
    · exact (h.lift ne k.1).imp fun _ e => ⟨e.1, fun z => (k.2 z).elim, fun _ => e.2⟩
  choose l ml l0 hl using this
  refine ⟨X.valid_sys.isDifferentialGraded₂, ch.isHom (D.left_I.valid X) X.valid_sys, fun x => ?_, Ideal.Quotient.mk_surjective, c, c0,
    Ideal.Quotient.eq_zero_iff_mem.2 ((hc c).2 dvd_rfl), fun x z => ?_⟩
  · exact Sys.Ch.ind (fun s g m => ⟨_, (ch.of (ml g)).trans (congrArg _ (hl g m))⟩) (fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by rw [map_add, a, b]⟩) x
  let B := (LinearMap.lsmul O (X.sys D.ps ∅).Ch c).range
  have lin := (X.sys D.ps ∅).isCo_of.lin
  have key (s) {f} (m : f ∈ D.ps) : B.mkQ (Sys.of _ s (l (Ideal.Quotient.mk I ∘ f))) = B.mkQ (Sys.of _ s f) := by
    choose g e using fun a => (hc _).1 (Ideal.Quotient.eq.1 (congrFun (hl _ (h.mem ne m)) a))
    have e : l (Ideal.Quotient.mk I ∘ f) - f = c • g := funext e
    rw [eq_add_of_sub_eq e, (lin s).comb c (D.div_mem c0 (e ▸ sub_mem (ml _) m)) m]
    exact (Submodule.Quotient.eq B).2 ⟨_, (add_sub_cancel_right ..).symm⟩
  obtain ⟨F, hF⟩ := Sh.ExactFreeChains.exists_addHom (Φ := X.ord T (characterModIdeal δ I) ∅ (O ⧸ I)) X.valid_sys (fun s g => B.mkQ (Sys.of _ s (l g))) (by simp)
    (fun s a x b y => by
      rw [← map_add, ← (lin s).add _ (ml a) _ (ml b), ← key s (add_mem (ml a) (ml b)), map_comp_add, hl a x, hl b y])
    (fun s g z => by rw [Sys.of_null (by exact null_of X (f := g) z (l0 g)), map_zero]) fun γ s g m => by
      obtain ⟨f, k, rfl⟩ := h.lift ne m
      rw [key s k, ← (D.left_I.valid X).of_act γ k]; exact key _ (D.left_I f k _)
  have this (x) : B.mkQ x = F (change (Ideal.Quotient.mk I).toSemilinearMap _ _ x) :=
    Sys.Ch.ind (fun s f m => by rw [ch.of m, hF s _ (ch.sub s f m)]; exact (key s m).symm) (fun _ _ a b => by simp only [map_add, a, b]) x
  exact (Submodule.Quotient.mk_eq_zero B).1 ((this x).trans (by rw [z, map_zero]))

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Dat.For
