import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.OrbitHomotopy
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.DegreeShift
noncomputable section
open scoped Classical Pointwise
open Filter Function
namespace ArtinAllFields.EF.Sh.HomologyFiniteGeneration
open ArtinAllFields.Ch ArtinAllFields.Ch.PD
open ArtinSoluble.Z.K (map_cob cob_map)
open ArtinSoluble.L.Op.FiniteDomination (map_ex ex_bd extend_delta)
variable {K R A Y I M : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M] {N : ℕ} [MulAction (GeneralLinearOver K N) Y]
  {ρ : Representation R (GeneralLinearOver K N) A} {S : Submodule R A} {P : Y → A →ₗ[R] A}

theorem ex_in {L : Submodule R M} {c : List I → M} {z} (h : ∀ u, z u ≠ 0 → c u ∈ L) : ex c z ∈ L :=
  L.sum_mem fun u m => zsmul_mem (h u (Finsupp.mem_support_iff.1 m)) _

theorem lin_sum {f : A → M} (l : LinOn S f) {a : Y → A} (m : ∀ y, a y ∈ S) (T : Finset Y) : f (∑ y ∈ T, a y) = ∑ y ∈ T, f (a y) := by
  induction T using Finset.cons_induction with
  | empty => exact l.zero
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, l.add _ (m _) _ (sum_mem fun y _ => m y), ih]

theorem cob_sum (T : Finset Y) (c : Y → List I → M) (s) : cob (fun t => ∑ y ∈ T, c y t) s = ∑ y ∈ T, cob (c y) s := by
  induction s generalizing c <;> simp [ArtinSoluble.Z.K.cob_cons, *]

variable [BoundaryQuotientChoice] [NumberField.IsTotallyComplex K] [IsNoetherianRing R] (h : IsInd ρ S P)
include h

theorem one_orbit (n : ℕ) (y : Y) (nt : IsNeat (MulAction.stabilizer (GeneralLinearOver K N) y)) : ∃ (L : Submodule R (sys ρ S).Ch) (θ : ℕ → List (SubspaceFlagVertex K N) → A → (sys ρ S).Ch), L.FG ∧
    (∀ t a, θ t [] a = 0) ∧ (∀ t s, LinOn S (θ t s)) ∧ (∀ γ : GeneralLinearOver K N, γ • y = y → ∀ t s, ∀ a ∈ S, θ t (s.map (γ • ·)) (ρ γ a) = θ t s a) ∧
    (∀ s a, a ∈ (sys ρ S).null s → ∀ᶠ t in atTop, θ t s a = 0) ∧
    ∀ t s, s.length = n + 1 → ∀ a ∈ S, P y a = a → (sys ρ S).of s a - d (θ t s a) - cob (θ t · a) s ∈ L := by
  obtain ⟨H, U, e, rim, fin⟩ := exists_htpy nt n
  have v := h.stable.valid
  let F (u) := ((S.map (P y)).comap S.subtype).map (LinOn.lm (S := S) ((sys ρ S).isCo_of.lin u))
  refine ⟨U.sup F, fun t s a => ex ((sys ρ S).of · a) (H t s), Submodule.fg_finset_sup _ _ fun _ _ =>
    (Submodule.fg_of_fg_map_injective S.subtype S.injective_subtype ((h.fg y).of_le (Submodule.map_comap_le ..))).map _,
    fun t a => by simp [(e t).2], fun t s => .of_comb fun r a ha b hb => ?_, fun γ m t s a ha => ?_, fun s a m => ?_, fun t s l a m fix => ?_⟩
  · simp only [fun u => ((sys ρ S).isCo_of.lin u).comb r ha hb, ex, Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add, Finsupp.smul_sum, smul_comm r]
  · refine (congrArg _ ((e t).1 ⟨γ, m⟩ s)).trans ((map_ex ..).trans ?_)
    simp only [extend_delta]; exact congrArg (ex · _) (funext fun _ => v.of_act γ ha)
  · obtain b | rfl := mem_null.1 m
    · exact (rim s b).mono fun t k => ex_in (R := R) (L := ⊥) fun u ne => Sys.of_null (mem_null.2 (.inl (k u ne)))
    · exact .of_forall fun t => ex_in (R := R) (L := ⊥) fun _ _ => Sys.of_zero
  have : ex ((sys ρ S).of · a) (dl s - bd (H t s) - cob (H t) s) ∈ U.sup F := ex_in fun u ne => by
    by_cases b : boundary₂ u
    · rw [Sys.of_null (mem_null.2 (.inl b))]; exact zero_mem _
    obtain ⟨γ, (st : γ • y = y), k⟩ := fin t s u l ne b
    have m' := h.stable γ a m
    exact Finset.le_sup (f := F) k ⟨⟨_, m'⟩, ⟨_, m', by simpa only [st, fix, Submodule.subtype_apply] using h.eqv γ y a⟩, v.of_act γ m⟩
  have e (z) : d (ex ((sys ρ S).of · a) z) = ex (cob ((sys ρ S).of · a)) z :=
    (map_ex (d (M := (sys ρ S).Ch)).toIntLinearMap ..).trans (congrArg (ex · z) (funext fun _ => v.d_of m))
  rwa [map_sub, map_sub, extend_delta, ex_bd, map_cob, ← e] at this

theorem few_sys_of_isNeat_stabilizer [Finite (MulAction.orbitRel.Quotient (GeneralLinearOver K N) Y)] (nt : ∀ y : Y, IsNeat (MulAction.stabilizer (GeneralLinearOver K N) y)) (n : ℕ) : HasFiniteHomology₂ (sys ρ S) n := by
  choose L θ fg nil lin inv null fin using fun q : MulAction.orbitRel.Quotient (GeneralLinearOver K N) Y => one_orbit h n q.out (nt _)
  obtain ⟨fr, hfr⟩ : ∃ fr : Y → GeneralLinearOver K N, ∀ y, fr y • y = (⟦y⟧ : MulAction.orbitRel.Quotient (GeneralLinearOver K N) Y).out :=
    Classical.skolem.1 (Quotient.mk_out (s := MulAction.orbitRel (GeneralLinearOver K N) Y))
  have v := h.stable.valid
  let Φ := (sys ρ S).const S ⊥
  have w : Φ.Valid := { v with null_anti := fun _ _ _ _ => le_rfl, null_act := fun γ _ _ (e : _ = 0) => e ▸ (ρ γ).map_zero }
  have pr : Φ.IsMap (sys ρ S) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ e => mem_null.2 (.inr e)⟩
  let κ (t) (s : List (SubspaceFlagVertex K N)) (a y) := θ ⟦y⟧ t (s.map (fr y • ·)) (ρ (fr y) (P y a))
  have mem {a} (m : a ∈ S) (y) := h.stable (fr y) _ (h.mem y a m)
  have sum {a} (m : a ∈ S) : ∃ T : Finset Y, ∑ y ∈ T, P y a = a ∧ ∀ t s, support (κ t s a) ⊆ T := (h.sum a m).imp fun T e => ⟨e, fun t s => support_subset_iff'.2 fun y (k : y ∉ T) => by
    have : P y a = 0 := by rw [← e]; simp [h.orth, k]
    simp only [κ, this, map_zero, (lin ..).zero]⟩
  have fs {a} (m : a ∈ S) (t s) : (support (κ t s a)).Finite := let ⟨T, _, l⟩ := sum m; T.finite_toSet.subset (l t s)
  have co (t) : Φ.IsCo fun s a => ∑ᶠ y, κ t s a y := by
    refine ⟨by simp [κ, nil], fun s => ⟨fun a m b k => ?_, fun r a m => ?_⟩, fun s a _ (e : a = 0) => by simp [κ, e, (lin ..).zero], fun γ s a m _ => ?_⟩
    · rw [← finsum_add_distrib (fs m t s) (fs k t s)]; exact finsum_congr fun y => by simpa only [κ, map_add] using (lin ..).add _ (mem m y) _ (mem k y)
    · rw [smul_finsum' r (fs m t s)]; exact finsum_congr fun y => by simpa only [κ, map_smul] using (lin ..).smul r _ (mem m y)
    refine (finsum_eq_of_bijective (γ • ·) (MulAction.bijective γ) fun y => ?_).symm
    have e : (⟦γ • y⟧ : MulAction.orbitRel.Quotient (GeneralLinearOver K N) Y) = ⟦y⟧ := Quotient.sound ⟨γ, rfl⟩
    refine (inv _ (fr (γ • y) * γ * (fr y)⁻¹) (by rw [← hfr, smul_smul, inv_mul_cancel_right, mul_smul, hfr, hfr, e]) t _ _ (mem m y)).symm.trans ?_
    show _ = κ t (s.map (γ • ·)) (ρ γ a) (γ • y)
    simp only [κ, e, h.eqv]; simp [comp_def, mul_smul]
  have van : ∀ x ∈ (Φ.map (sys ρ S) id id).ker, ∀ᶠ t in atTop, Φ.desc (fun s a => ∑ᶠ y, κ t s a y) x = 0 := fun x m => by
    rw [pr.ker w v] at m
    induction m using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => filter_upwards [a, b] with t a b; rw [map_add, a, b, add_zero]
    | smul _ _ _ a => filter_upwards [a] with t a; rw [map_smul, a, smul_zero]
    | mem _ k =>
      obtain ⟨s, a, m, z, rfl⟩ := k
      obtain ⟨T, -, l⟩ := sum m
      filter_upwards [T.eventually_all.2 fun y _ => null ⟦y⟧ _ _ (v.null_act (fr y) s (P y a) (mem_null.2 ((mem_null.1 z).imp_right fun (e : a = 0) => by simp [e])))] with t k
      rw [(co t).desc_of m, finsum_eq_sum_of_support_subset _ (l t s)]; exact Finset.sum_eq_zero k
  refine ⟨_, Submodule.fg_iSup _ fg, fun z m c => ?_⟩
  obtain ⟨x, mx, rfl⟩ := lift pr (fun _ a m => ⟨a, m, rfl⟩) m
  obtain ⟨t, z⟩ := (van (d x) (((pr.isHom w v).comm x).symm.trans c)).exists
  let H := Φ.desc fun s a => ∑ᶠ y, κ t s a y
  use H x
  rw [← sub_zero (_ - _), ← z]
  refine Sys.mem_of_deg (Φ.map (sys ρ S) id id - Sys.D _ ∘ₗ H - H ∘ₗ Φ.D) (S := (iSup L).toAddSubgroup) (fun s a m len => ?_) mx
  obtain ⟨T, e, l⟩ := sum m
  have : (sys ρ S).of s a = ∑ y ∈ T, (sys ρ S).of s (P y a) :=
    (congrArg _ e.symm).trans (lin_sum ((sys ρ S).isCo_of.lin s) (fun y => h.mem y a m) T)
  show Φ.map (sys ρ S) id id (Φ.of s a) - d (Φ.desc _ (Φ.of s a)) - Φ.desc _ (d (Φ.of s a)) ∈ iSup L
  rw [pr.map_of m, (co t).desc_of m, (co t).desc_d w m, List.map_id, id, this]
  simp only [fun s => finsum_eq_sum_of_support_subset _ (l t s), cob_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun y _ => le_iSup L ⟦y⟧ ?_
  have := fin ⟦y⟧ t (s.map (fr y • ·)) (by rw [List.length_map]; omega) _ (mem m y) (by rw [← hfr, h.eqv, h.orth, if_pos rfl])
  rw [cob_map] at this
  rw [← v.of_act (fr y) (s := s) (h.mem y a m)]; exact this

end ArtinAllFields.EF.Sh.HomologyFiniteGeneration
