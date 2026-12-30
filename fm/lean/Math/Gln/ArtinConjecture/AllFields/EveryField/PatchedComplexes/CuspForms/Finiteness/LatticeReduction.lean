import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.OrdinaryReduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness.FiniteHomology
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Both
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
variable {p N : ℕ} [Fact p.Prime] {K O C : Type} [Field K] [NumberField K] [CommRing O] [Field C] {T : Set (Pl K)} {X : Side p K} {D : Dat p N O C T} [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [NeZero N] {δ : Fin N → (Af K)ˣ →* Oˣ} (h : D.For X δ) {v : Pl K} {f : GA K N → O}
include h

theorem sph (hv : v ∉ T) (m : f ∈ D.ps) : HeckeOperators.Sph v f := HeckeOperators.sph_of h.lev hv fun _ u => h.inv subset_rfl m (part_mem_cong _ u)

theorem sum_mem_ps (m : f ∈ D.ps) {ι : Type} (s : Finset ι) (y : ι → GA K N) (cm : ∀ i a, y i * part T a = part T a * y i)
    (inv : ∀ u ∈ cong p K N, ∀ a, ∑ i ∈ s, f (a * part Tᶜ u * y i) = ∑ i ∈ s, f (a * y i)) : (fun a => ∑ i ∈ s, f (a * y i)) ∈ D.ps := by
  have key (a) {u} (k : part Tᶜ u ∈ cong p K N) : ∑ i ∈ s, f (a * u * y i) = ∑ i ∈ s, f (a * y i * part T u) := by
    have := inv _ k (a * part T u)
    rw [part_part, Set.inter_self, mul_assoc a, part_mul_compl] at this
    rw [this]; simp only [mul_assoc, cm]
  obtain ⟨Y, c, su⟩ := m.2.2
  refine ⟨fun a b => ?_, fun a => ?_, _, s.isCompact_biUnion fun i _ => c.mul ((isCompact_cong (p := p)).image (f := fun u => u⁻¹ * (y i)⁻¹ * u)
    ((continuous_inv.mul_const _).mul continuous_id)), fun a n => ?_⟩
  · refine (key a (mem_stb_iff_part_mem.1 b.2).2).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (Finset.mul_sum ..).symm)
    rw [← h.inv subset_rfl m (mem_stb_iff_part_mem.1 b.2).2, mul_assoc, part_mul_compl, D.eqv m]
  · refine ((D.ps.sum_mem (t := s) fun i _ => h.carry subset_rfl m (a * y i) a).2.1 a).congr ?_
    filter_upwards [(continuous_const_mul a⁻¹).tendsto' a 1 (inv_mul_cancel a) ((Tr.isOpen_off (S := T) (isLv_congruence_group (p := p))).mem_nhds (one_mem _))] with x k
    have := key a (u := a⁻¹ * x) k
    rw [mul_inv_cancel_left] at this
    rw [this, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => if_pos k
  · obtain ⟨i, mi, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨b, k⟩ := su _ n
    refine ⟨b, Set.mem_biUnion mi ⟨_, k, _, ⟨_, (mem_stb_iff_part_mem.1 b.2).2, rfl⟩, ?_⟩⟩
    have this (t u : GA K N) (e : y i * t = t * y i) : a * y i * (t * u) * (u⁻¹ * (y i)⁻¹ * u) = a * (t * u) := by
      rw [mul_assoc a, ← mul_assoc (y i), e]; simp [mul_assoc]
    simpa only [part_mul_compl] using this _ (part Tᶜ b.1) (cm i b)

theorem heckeT_mem (hv : v ∉ T) (i) (m : f ∈ D.ps) : heckeT v i f ∈ D.ps := by
  rw [funext (sph h hv m).heckeT]
  exact sum_mem_ps h m _ _ (fun _ a => by rw [HeckeOperators.mul_singleAt_comm (v := v) (a := part T a) (by simp [hv])]) fun u k =>
    (HeckeOperators.isMax_lev h.lev hv).sum_left (by rintro _ ⟨u, k, rfl⟩; exact h.inv subset_rfl m (part_mem_cong _ k)) ⟨u, k, rfl⟩

variable {𝔞 : Set (Pos K)} (two : 𝔞 = ∅ ∨ 𝔞 = .univ) {I : Ideal O} (ne : I ≠ ⊥)
include two ne

theorem isChange : IsChange (Ideal.Quotient.mk I).toSemilinearMap (X.sys D.ps 𝔞) (X.ord T (characterModIdeal δ I) 𝔞 (O ⧸ I)) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => h.mem ne, fun _ f z => null_of X two (f := f) z fun e => by simp [e]⟩

theorem isRed : IsRed (change (Ideal.Quotient.mk I).toSemilinearMap (X.sys D.ps 𝔞) (X.ord T (characterModIdeal δ I) 𝔞 (O ⧸ I))) := by
  have ch := isChange h two ne
  obtain ⟨c, hc⟩ : ∃ c : O, ∀ x, x ∈ I ↔ c ∣ x := ⟨_, fun _ => Submodule.IsPrincipal.mem_iff_generator_dvd I⟩
  have c0 : c ≠ 0 := fun e => ne (Ideal.ext fun x => by rw [hc, e, zero_dvd_iff, Ideal.mem_bot])
  have this (g) : ∃ f ∈ D.ps, (g = 0 → f = 0) ∧ (g ∈ X.ps (O ⧸ I) T (characterModIdeal δ I) → Ideal.Quotient.mk I ∘ f = g) := by
    by_cases! k : g ∈ X.ps (O ⧸ I) T (characterModIdeal δ I) → g = 0
    · exact ⟨0, zero_mem _, fun _ => rfl, fun m => by simp [k m]⟩
    · exact (h.lift ne k.1).imp fun _ e => ⟨e.1, fun z => (k.2 z).elim, fun _ => e.2⟩
  choose l ml l0 hl using this
  refine ⟨X.valid_sys.isDifferentialGraded₂, ch.isHom (valid X 𝔞 D.left_I) X.valid_sys, fun x => ?_, Ideal.Quotient.mk_surjective, c, c0,
    Ideal.Quotient.eq_zero_iff_mem.2 ((hc c).2 dvd_rfl), fun x z => ?_⟩
  · exact Sys.Ch.ind (fun s g m => ⟨_, (ch.of (ml g)).trans (congrArg _ (hl g m))⟩) (fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by rw [map_add, a, b]⟩) x
  let B := (LinearMap.lsmul O (X.sys D.ps 𝔞).Ch c).range
  have lin := (X.sys D.ps 𝔞).isCo_of.lin
  have key (s) {f} (m : f ∈ D.ps) : B.mkQ (Sys.of _ s (l (Ideal.Quotient.mk I ∘ f))) = B.mkQ (Sys.of _ s f) := by
    choose g e using fun a => (hc _).1 (Ideal.Quotient.eq.1 (congrFun (hl _ (h.mem ne m)) a))
    have e : l (Ideal.Quotient.mk I ∘ f) - f = c • g := funext e
    rw [eq_add_of_sub_eq e, (lin s).comb c (D.div_mem c0 (e ▸ sub_mem (ml _) m)) m]
    exact (Submodule.Quotient.eq B).2 ⟨_, (add_sub_cancel_right ..).symm⟩
  obtain ⟨F, hF⟩ := Sh.ExactFreeChains.exists_addHom (Φ := X.ord T (characterModIdeal δ I) 𝔞 (O ⧸ I)) X.valid_sys (fun s g => B.mkQ (Sys.of _ s (l g))) (by simp)
    (fun s a x b y => by
      rw [← map_add, ← (lin s).add _ (ml a) _ (ml b), ← key s (add_mem (ml a) (ml b)), map_comp_add, hl a x, hl b y])
    (fun s g z => by rw [Sys.of_null (by exact null_of X two (f := g) z (l0 g)), map_zero]) fun γ s g m => by
      obtain ⟨f, k, rfl⟩ := h.lift ne m
      rw [key s k, ← (valid X 𝔞 D.left_I).of_act γ k]; exact key _ (D.left_I f k _)
  have this (x) : B.mkQ x = F (change (Ideal.Quotient.mk I).toSemilinearMap _ _ x) :=
    Sys.Ch.ind (fun s f m => by rw [ch.of m, hF s _ (ch.sub s f m)]; exact (key s m).symm) (fun _ _ a b => by simp only [map_add, a, b]) x
  exact (Submodule.Quotient.mk_eq_zero B).1 ((this x).trans (by rw [z, map_zero]))

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Both
