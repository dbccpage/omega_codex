import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.KoszulHomology
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.StrictModels

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Infinity.True.Inverse.Down HomologicalComplex
open CochainComplex (mappingCone)
open scoped ENNReal NNReal

attribute [local instance] HasDerivedCategory.standard

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [BigLength R] {φ : V →ₗ[R] W}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R
local notation "𝐱" => all (plain r)

namespace Keeps

variable {ρ : B →+* Module.End R V} {ρ' : B →+* Module.End R W} {N N' : G → Submodule R V}

theorem top : Keeps 𝒜 ρ ⊤ := fun _ _ _ _ _ _ => trivial

theorem of_map (h : ∀ ⦃a b x⦄, x ∈ 𝒜 (b - a) → (N a).map (ρ x) ≤ N b) : Keeps 𝒜 ρ N := fun _ _ _ m v k => h m ⟨v, k, rfl⟩

theorem range {M} (ψ : M ⟶ amb 𝒜 ρ) : Keeps 𝒜 ρ fun a => (ψ.app a).hom.range := by
  rintro a b x m _ ⟨v, rfl⟩
  have := ψ.comm a b x
  rw [GrMod.mk'_act m] at this
  exact ⟨_, congr($this v)⟩

variable (h : Keeps 𝒜 ρ N)
include h

theorem map_le {a b x} (m : x ∈ 𝒜 (b - a)) : (N a).map (ρ x) ≤ N b := Submodule.map_le_iff_le_comap.2 (h m)

theorem sup (k : Keeps 𝒜 ρ N') : Keeps 𝒜 ρ (N ⊔ N') := .of_map fun _ _ _ m => (Submodule.map_sup ..).trans_le (sup_le_sup (h.map_le m) (k.map_le m))

theorem ker (c : Commutes ρ ρ' φ) : Keeps 𝒜 ρ (N · ⊓ φ.ker) := fun _ _ x m v k => ⟨h m v k.1, (c x v).trans ((congrArg _ k.2).trans (map_zero _))⟩

theorem map (c : Commutes ρ ρ' φ) : Keeps 𝒜 ρ' fun a => (N a).map φ := fun _ _ x m _ ⟨v, k, e⟩ => ⟨_, h m v k, e ▸ c x v⟩

def hom {L} (k : Keeps 𝒜 ρ' L) (c : Commutes ρ ρ' φ) (l : ∀ a, ∀ v ∈ N a, φ v ∈ L a) : h.mod ⟶ k.mod :=
  GrMod.homMk (fun a => ModuleCat.ofHom (φ.restrict (l a))) fun _ _ x m => by rw [GrMod.mk'_act m, GrMod.mk'_act m]; ext v; exact c x v

end Keeps

theorem Gives.exists_map {ρ : B →+* Module.End R V} {K v} {X : 𝔸.Large R} {f : X ⟶ (𝔸.of R).obj (amb 𝒜 ρ)} (h : Gives K v f) :
    ∃ ψ : K.homology 0 ⟶ amb 𝒜 ρ, ∀ a, (cyc K 0 a).map (v.app a).hom = (ψ.app a).hom.range := by
  refine ⟨K.homologyι 0 ≫ K.descOpcycles v (-1) (by simp) h.zero, fun a => ?_⟩
  have i := ((GrMod.exact_iff _).1 (ShortComplex.exact_of_f_is_kernel (.mk _ _ (K.iCycles_d 0 1)) (K.cyclesIsKernel 0 _ (by simp))) a).moduleCat_range_eq_ker
  have e : K.iCycles 0 ≫ v = K.homologyπ 0 ≫ K.homologyι 0 ≫ K.descOpcycles v (-1) (by simp) h.zero := by simp
  rw [← LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi ((K.homologyπ 0).app a))]
  exact ((LinearMap.range_comp ..).trans (congrArg _ i)).symm.trans congr((($e).app a).hom.range)

variable {ρ : MvPolynomial (Fin (r + 1)) ℤ →+* Module.End R V} {ρ' : MvPolynomial (Fin (r + 1)) ℤ →+* Module.End R W} {N N' : ℤ → Submodule R V} {a : ℤ} {c : ℝ≥0∞}
  {K L : GradedComplex (spaceDeg r) R}

variable (ρ N) in
def koszulIrregularity (a : ℤ) : ℝ≥0∞ := ⨅ k : Keeps (spaceDeg r) ρ N, total 𝐱 (one.obj k.mod) a

theorem Keeps.koszulIrregularity_eq_total (k : Keeps (spaceDeg r) ρ N) : koszulIrregularity ρ N a = total 𝐱 (one.obj k.mod) a := iInf_pos k

theorem total_small {M : GrMod (spaceDeg r) (ModuleCat.{0} R)} (h : ∀ b, a - (r + 1) ≤ b → b ≤ a → elen (M.obj b) ≤ c) : total 𝐱 (one.obj M) a ≤ 2 ^ (r + 1) * c :=
  (total_le fun b p q => total_one.trans_le (h b (by rwa [length_all] at p) q)).trans_eq (by rw [length_all])

namespace Keeps

theorem of_vars (h : ∀ i a, (N a).map (ρ (.X i)) ≤ N (a + 1)) : Keeps (spaceDeg r) ρ N := fun a b x m v k =>
  by_monomials (p := (ρ · v ∈ N b)) m (by simp) (fun _ _ p q => by simpa using add_mem p q) fun μ c e => by
    obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective μ
    clear m
    induction s using Multiset.induction generalizing b with
    | empty => obtain rfl : b = a := sub_eq_zero.1 (by simpa using e.symm); simpa using zsmul_mem k c
    | cons i s ih =>
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton] at e ⊢
      simpa [MvPolynomial.monomial_single_add] using h i (b - 1) ⟨_, ih _ (by simp [Finsupp.weight_single] at e; omega), rfl⟩

variable (h : Keeps (spaceDeg r) ρ N) (k : Keeps (spaceDeg r) ρ N')

theorem exists_quot (l : N ≤ N') : ∃ C, IsExt (DerivedCategory.Q.obj (one.obj h.mod)) (DerivedCategory.Q.obj (one.obj k.mod)) (DerivedCategory.Q.obj (one.obj C)) ∧
    ∀ a, elen (C.obj a) = 𝔤 (N' a) (N a) :=
  (exists_quotient (h.hom (φ := .id) k (fun _ _ => rfl) l) fun a => Submodule.inclusion_injective (l a)).imp fun _ => .imp_right fun e a =>
    (e a).trans ((congrArg _ (Submodule.range_inclusion _ _ (l a))).trans ((𝔤).top_comap_subtype ..))

include h k in
theorem koszulIrregularity_le_add (l : ∀ b, a - (r + 1) ≤ b → b ≤ a → 𝔤 (N b) (N' b) ≤ c ∧ 𝔤 (N' b) (N b) ≤ c) : koszulIrregularity ρ N a ≤ koszulIrregularity ρ N' a + 2 ^ (r + 2) * c := by
  obtain ⟨⟨C, s, e⟩, D, t, f⟩ := And.intro (h.exists_quot (h.sup k) le_sup_left) (k.exists_quot (h.sup k) le_sup_right)
  grw [h.koszulIrregularity_eq_total, k.koszulIrregularity_eq_total, (total_ext s _ a).2.2, (total_ext t _ a).1, total_small (M := C) (c := c) fun b p q => by simpa [e] using (l b p q).2,
    total_small (M := D) (c := c) fun b p q => by simpa [f] using (l b p q).1]
  exact le_of_eq (by ring)

include h in
theorem flaw_le_two_pow_mul (l : ∀ b, a - (r + 1) ≤ b → b ≤ a → 𝔤 (N b) ⊥ ≤ c) : koszulIrregularity ρ N a ≤ 2 ^ (r + 1) * c :=
  h.koszulIrregularity_eq_total.trans_le (total_small fun b p q => (Grand.ParametrisedFamilies.gauge_bot _).ge.trans (l b p q))

include h in
theorem koszulIrregularity_map_ker (o : Commutes ρ ρ' φ) (a) : koszulIrregularity ρ N a ≤ koszulIrregularity ρ (N · ⊓ φ.ker) a + koszulIrregularity ρ' (fun a => (N a).map φ) a ∧
    koszulIrregularity ρ' (fun a => (N a).map φ) a ≤ koszulIrregularity ρ N a + koszulIrregularity ρ (N · ⊓ φ.ker) a := by
  rw [h.koszulIrregularity_eq_total, (h.ker o).koszulIrregularity_eq_total, (h.map o).koszulIrregularity_eq_total]
  refine (total_ext (ext_one (S := .mk ((h.ker o).hom (φ := .id) h (fun _ _ => rfl) fun _ _ => And.left) (h.hom (h.map o) o fun _ v m => ⟨v, m, rfl⟩)
    (by ext _ v; exact v.2.2)) ((GrMod.shortExact_iff _).2 fun a => .mk' ?_ ?_ ?_)) _ a).imp_right And.left
  exacts [(ShortComplex.moduleCat_exact_iff _).2 fun v e => ⟨⟨v.1, v.2, congr(($e).1)⟩, rfl⟩, (ModuleCat.mono_iff_injective _).2 (Submodule.inclusion_injective inf_le_left),
    (ModuleCat.epi_iff_surjective _).2 fun ⟨_, v, m, e⟩ => ⟨⟨v, m⟩, Subtype.ext e⟩]

include h k in
theorem gap_le (i : IsAmbient (space r) ρ) {b : ℕ} (z : 𝔤 (N' b) (N b) = 0) (small : ∀ a : ℤ, r < a → a ≤ b + r → koszulIrregularity ρ N a ≤ c) {n : ℕ} (l : n ≤ b) :
    𝔤 (N' n) (N n) ≤ (2 ^ (r + 1) + 1) ^ b * c := by
  let M (a : ℤ) := if a < b then N a ⊔ N' a else (𝔤).closure (N a)
  have closed {a b x} (m : x ∈ spaceDeg r (b - a)) : ((𝔤).closure (N a)).map (ρ x) ≤ (𝔤).closure (N b) :=
    Submodule.map_le_iff_le_comap.2 (((𝔤).closure_mono (h m)).trans ((𝔤).closure_comap ..).le)
  have m : Keeps (spaceDeg r) ρ M := .of_vars fun j a => by
    have x : MvPolynomial.X j ∈ spaceDeg r (a + 1 - a) := by simpa using! (space r).mem j
    obtain p | e | p := lt_trichotomy (a + 1) b
    · simpa only [M, p, show a < b by omega, ite_true] using! (h.sup k).map_le x
    · simp only [M, e.not_lt, show a < b by omega, ite_true, ite_false]
      exact ((h.sup k).map_le x).trans (sup_le ((𝔤).le_closure _) ((𝔤).le_closure_iff.2 (e ▸ z)))
    · simpa only [M, p.not_gt, show ¬a < b by omega, ite_false] using closed x
  obtain ⟨⟨C, s, e⟩, D, t, -⟩ := And.intro (h.exists_quot m fun a => by unfold M; split_ifs; exacts [le_sup_left, (𝔤).le_closure _])
    (exists_quotient m.ι fun _ => Subtype.val_injective)
  suffices ∀ j ≤ b, ∀ a : ℤ, b ≤ a + j → elen (C.obj a) ≤ (2 ^ (r + 1) + 1) ^ j * c by
    obtain rfl | l := l.eq_or_lt
    exacts [by simp [z], by simpa [e, M, l] using this b le_rfl n (by simp)]
  intro j
  induction j with
  | zero => exact fun _ a l => by simp [e, M, show ¬a < b by omega]
  | succ j ih =>
    intro l a p
    obtain o | o := le_or_gt (b : ℤ) a
    · simp [e, M, o.not_gt]
    have x := le_self_add.trans (rl_add_le_kl_add (l := 𝐱) (K := one.obj C) (a := a) (j := 0) fun u q _ => ((le_total (l := []) _).trans total_one.le).trans (ih (by omega) u (by omega)))
    have y := (kl_ext t 𝐱 (a + (r + 1 : ℕ)) (0 - (r + 1 : ℕ) - 1)).2.2
    rw [sub_add_cancel, kl_one (M := D) (by omega), kl_saturated (plain r) i.good, add_zero] at y
    rw [rl_one_obj_eq_ite, ite_eq_left rfl, length_all] at x
    grw [x, (kl_ext s ..).2.1, y, le_total, ← h.koszulIrregularity_eq_total, small _ (by omega) (by omega), zero_add]
    exact (add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (n := j) (a := 2 ^ (r + 1) + 1) le_add_self)) le_rfl).trans_eq (by ring)

end Keeps

def other (K : GradedComplex (spaceDeg r) R) (a : ℤ) : ℝ≥0∞ := ∑' j, Set.indicator {0}ᶜ (rl K a) j

theorem total_cone (f : K ⟶ L) (i : IsIso (homologyMap f 0)) : total [] (mappingCone f) a ≤ other L a + other K a := by
  rw [other, other, ← (Equiv.addRight 1).tsum_eq (Set.indicator _ (rl K a)), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  obtain ⟨g, δ, _, _, _, u, v, w⟩ := cone_exact f j
  obtain rfl | p := eq_or_ne j 0
  · have : Mono δ := v.mono_g (u.epi_f_iff.1 (IsIso.epi_of_iso (homologyMap f 0)))
    simpa using! objectLength_le_of_mono (δ.app a)
  obtain rfl | q := eq_or_ne j (-1)
  · have : Epi g := v.epi_f (w.mono_g_iff.1 (IsIso.mono_of_iso (homologyMap f 0)))
    simpa using! objectLength_le_of_epi (g.app a)
  simpa [p, show j + 1 ≠ 0 by omega] using! ((tri_cone f).le [] a j).2.1

theorem total_homology (s : ∀ a, (space r).Saturated K a) (h : ∀ b, a - (r + 1) ≤ b → b ≤ a → other K b ≤ c) :
    total 𝐱 (one.obj (K.homology 0)) a ≤ 2 ^ (r + 1) * (3 * c) := by
  let ι := K.ιTruncLE 0
  have z : ι.f 0 ≫ K.d 0 1 = 0 := by rw [ι.comm, ((K.truncLE 0).isZero_of_isStrictlyLE 0 1 one_pos).eq_of_src (ι.f 1) 0, comp_zero]
  let w : K.truncLE 0 ⟶ one.obj (K.homology 0) := mkHomToSingle (K.liftCycles (ι.f 0) 1 (by simp) z ≫ K.homologyπ 0) fun j _ => by
    rw [comp_liftCycles_assoc]; exact K.liftCycles_homologyπ_eq_zero_of_boundary _ _ _ (ι.f j) (ι.comm ..).symm
  have iso j (l : j ≤ 0) : IsIso (homologyMap ι j) := (quasiIsoAt_iff_isIso_homologyMap ..).1 (K.quasiIsoAt_ιTruncLE 0 j l)
  have e : homologyMap w 0 ≫ (singleObjHomologySelfIso ..).hom = homologyMap ι 0 := (cancel_epi (homologyπ ..)).1 <| by
    have : (K.truncLE 0).iCycles 0 ≫ K.liftCycles (ι.f 0) 1 (by simp) z = cyclesMap ι 0 := (cancel_mono (K.iCycles 0)).1 (by simp)
    simp [w, singleObjCyclesSelfIso_hom, mkHomToSingle_f, reassoc_of% this]
  have le b : other (K.truncLE 0) b ≤ other K b := ENNReal.tsum_le_tsum fun j => Set.indicator_le_indicator <| by
    obtain l | l := le_or_gt j 0
    exacts [have := iso j l; objectLength_le_of_mono ((homologyMap ι j).app b), (elength_zero (GrMod.isZero_iff.1 ((K.truncLE 0).isZero_of_isLE 0 j l) b)).trans_le zero_le]
  have := iso 0 le_rfl
  grw [(total_ext (Serre.isTri_cone w).isExt _ a).1, (total_ext (Serre.isTri_cone ι).isExt _ a).2.2, show total 𝐱 K a = 0 by simp [total, kl_saturated (plain r) s],
    total_le (K := mappingCone ι) (c := c + c) fun b p q => ?_, total_le (K := mappingCone w) (c := c) fun b p q => ?_, length_all]
  · exact le_of_eq (by ring)
  all_goals rw [length_all] at p
  · grw [total_cone w (.of_isIso_fac_right e), le, h b p q]; simp +contextual [other, Set.indicator, rl_one_obj_eq_ite]
  · grw [total_cone ι this, le, h b p q]

theorem koszulIrregularity_range_le {M} (ψ : M ⟶ amb (spaceDeg r) ρ) (h : ∀ b, a - (r + 1) ≤ b → b ≤ a → elen (M.obj b) ≠ ∞ ∧ elen (M.obj b) ≤ 𝔤 (ψ.app b).hom.range ⊥) :
    koszulIrregularity ρ (fun a => (ψ.app a).hom.range) a ≤ total 𝐱 (one.obj M) a := by
  obtain ⟨π, _⟩ : ∃ π : M ⟶ (Keeps.range ψ).mod, Epi π := ⟨GrMod.homMk (fun a => ModuleCat.ofHom (ψ.app a).hom.rangeRestrict) fun a b x m => by
    have := ψ.comm a b x
    rw [GrMod.mk'_act m] at this ⊢; ext v; exact congr($this v),
    (GrMod.epi_iff _).2 fun a => (ModuleCat.epi_iff_surjective _).2 (ψ.app a).hom.surjective_rangeRestrict⟩
  have t : (ShortComplex.mk (kernel.ι π) π (by simp)).ShortExact := { exact := ShortComplex.exact_kernel _ }
  grw [(Keeps.range ψ).koszulIrregularity_eq_total, (total_ext (ext_one t) _ a).2.1, total_small (M := kernel π) (c := 0) fun b p q => ?_, mul_zero, add_zero]
  obtain ⟨f, l⟩ := h b p q
  have e := elength_add _ ((GrMod.shortExact_iff _).1 t b)
  exact ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top f (le_add_self.trans e.ge)) (e.ge.trans (l.trans_eq ((Grand.ParametrisedFamilies.gauge_bot _).trans (zero_add _).symm)))

theorem Rounds.koszulIrregularity_le_of_rounds {b η E f} (h : Rounds (𝔸 := space r) (ρ := ρ) b N η E f) (k : Keeps (spaceDeg r) ρ N) (p : r < a) (l : a ≤ b) :
    koszulIrregularity ρ N a ≤ 2 ^ (r + 1) * (3 * r + 5) * η := by
  obtain ⟨K, v, s, o⟩ := h.1.exists_gives f
  obtain ⟨ψ, e⟩ := o.exists_map
  have row {P : ℤ → Prop} (x : ∀ n ≤ b, P (n • (space r).h)) (n) (u : a - (r + 1) ≤ n) (v : n ≤ a) : P n := by
    lift n to ℕ using by omega
    exact nsmul_one (A := ℤ) n ▸ x n (by omega)
  have same n : rl K n = E.obj.hl n := funext fun j => gradedHomologyLength_eq_elength_part.trans ((elen_HP_eq_cyc_bdy ..).trans (o.hl ..).symm)
  grw [k.koszulIrregularity_le_add (.range ψ) (c := η) (row fun n l => by simpa only [o.le, o.ge, e] using And.intro (h.ge l) (h.le l)),
    koszulIrregularity_range_le ψ (row fun n l => by rw [← rl, same, ← e, ← o.hrank]; exact ⟨cohomologyLength_ne_top₂ E.2 _ _, h.inj l⟩),
    total_homology s (c := (r + 1) * η) (row fun n l => by rw [other, same, ← tsum_subtype]; exact h.tsum_le l (by simp))]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
