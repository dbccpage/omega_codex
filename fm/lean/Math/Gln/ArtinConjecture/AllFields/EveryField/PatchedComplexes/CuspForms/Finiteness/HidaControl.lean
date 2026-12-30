import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.ControlTheorem
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness.FiniteHomology
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Both
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
variable {p N : ℕ} [Fact p.Prime] {K O C M : Type} [Field K] [NumberField K] [CommRing O] [Field C] [AddCommGroup M] [Module O M] {T : Set (Pl K)} (X : Side p K)
  (D : Dat p N O C T) {J : Subgroup (GA K N)} {L : Set (GA K N)} {τ : standardFlagStabilizer p N T} [IsDomain O] [IsDiscreteValuationRing O] [NeZero N] {𝔞 : Set (Pos K)} (two : 𝔞 = ∅ ∨ 𝔞 = .univ)
include two

theorem arith (op : IsOpen (J : Set (GA K N))) (le : J ≤ cong p K N) {𝒮 : Submodule O (GA K N → O)} (left : Left 𝒮) (cut : ∀ f ∈ 𝒮, (J : Set (GA K N)).indicator f ∈ 𝒮)
    (cpt : ∀ f ∈ 𝒮, HasCompactSupport f) (fg : (𝒮.map (LinearMap.funLeft O O (Subtype.val : J → _))).FG) (n : ℤ) : HasFiniteHomology O (X.sys 𝒮 𝔞).Ch n :=
  Sh.HomologyFiniteGeneration.few_sys_of_compact_cosets X op (isCompact_cong.of_isClosed_subset (J.isClosed_of_isOpen op) le) left cut fg two
    (fun f m => ⟨_, cpt f m, fun a ne => ⟨a, subset_tsupport f ne, by simp⟩⟩) n

theorem devissage {A : Type} [CommRing A] [Algebra O A] (κ : standardFlagStabilizer p N T →* A)
    [IsNoetherianRing A] [Module.Free O A] (lc : IsLocallyConstant κ) (h : ∀ n, HasFiniteHomology O (X.sys (D.I (via O A κ)) 𝔞).Ch n) (n : ℤ)
    [Module A M] [IsScalarTower O A M] [Module.Finite A M] [Module.Projective O M] : HasFiniteHomology O (X.sys (D.I (via O M κ)) 𝔞).Ch n := by
  obtain ⟨k, lt⟩ := exists_nat_gt n
  induction k generalizing M n with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun z m _ => ⟨0, by rw [(valid X 𝔞 D.left_I).isDifferentialGraded₂.neg n lt] at m; simpa using m⟩⟩
  | succ k ih =>
  obtain ⟨r, q, su⟩ := Module.Finite.exists_fin' A M
  let i := q.ker.subtype.restrictScalars O
  have sp := spl_of (w := i) (q := q.restrictScalars O) Subtype.val_injective q.exact_subtype_ker_map su
  have : Module.Projective O q.ker := sp.1.elim fun s e => .of_split i s (LinearMap.ext fun x => Subtype.ext (e x))
  have a (b x) : i (via O _ κ b x) = via O _ κ b (i x) := rfl
  have b (b x) : q.restrictScalars O (via O _ κ b x) = via O _ κ b (q.restrictScalars O x) := q.map_smul ..
  refine fin_coker X two (D.mp a) (D.mp b) Subtype.val_injective (·.2)
    (fun g m z => D.lift (fun x => lc.comp (· • x)) (fun x => lc.comp (· • x)) a sp.1 m fun a => ⟨⟨_, congrFun z a⟩, rfl⟩)
    (fun g m => D.lift (fun x => lc.comp (· • x)) (fun x => lc.comp (· • x)) b sp.2 m fun a => su _) (ih _ (by omega)) ?_
  exact fin_retract X two (u := fun i : Fin r => LinearMap.proj (φ := fun _ => A) i) (w := LinearMap.single O fun _ => A) (fun _ => D.mp (by exact fun _ _ => rfl))
    (fun i => D.mp (by exact fun b x => Pi.single_smul' i (κ b) x)) Finset.univ_sum_single (h n)

theorem control (c : Contr J L τ) (near : ∀ b : standardFlagStabilizer p N T, b.1 ∈ J → D.ψ b = D.e (D.χ b))
    [Module.Projective O M] {ρ : Representation O (standardFlagStabilizer p N T) M} (sm' : ∀ x, IsLocallyConstant (ρ · x)) {q : (Cos p T J →₀ O) →ₗ[O] M}
    (hq : ∀ b x, q (pm J b x) = ρ b (q x)) (ex : Exact ⇑(1 - c.U (O := O)) q) (su : Surjective q) (n) : HasFiniteHomology O (X.sys (D.I ρ) 𝔞).Ch n := by
  choose Jr op mem using fun r : ℕ => exists_conj c.isOpen (τ.1 ^ r)
  have sb (F : GA K N → Cos p T J →₀ O) : ⇑(1 - c.U (O := O)) ∘ F = F - c.U ∘ F := funext fun _ => by simp
  have t (r) : Thin p T J (Jr r) := ⟨op r, fun _ m => ((mem ..).1 m).1, fun b m => (mem ..).2 ⟨m, c.up r b m⟩⟩
  have j0 : Jr 0 = J := by ext; simp [mem]
  let S (r) := D.I (pm J) ⊓ (D.ci (Jr r)).comap (ev1.compLeft _)
  have mono (r) : D.ci (Jr 0) ≤ D.ci (Jr r) := j0.symm ▸ fun f m => ⟨fun a b k => m.1 a b ((t r).le k), m.2.1, fun x => (m.2.2 x).imp fun _ h => ⟨h.1, fun _ k => h.2 ((t r).le k)⟩⟩
  have imp (r) := D.improve c near (t r) (t (r + 1)) fun l lo m => (mem ..).2 ⟨c.down l lo ((t r).le m), by
    simpa [pow_succ, mul_assoc] using ((mem ..).1 m).2⟩
  have step {r F} (m : F ∈ S (r + 1)) : c.U ∘ F ∈ S r := by
    obtain ⟨G, k, e⟩ := imp r m.2
    obtain rfl := D.ev_inj k.1 m.1 e
    exact ⟨(D.mp c.heckeU_permute).mem _ m.1, k.2⟩
  have all {F} (m : F ∈ D.I (pm J)) : ∃ r, F ∈ S r := by
    obtain ⟨V, nV, k⟩ := LA.radius (fun a => (m.2.1 a).al ev1) (D.ev_cpt c.le m) continuous_mul
    exact (c.small V nV).imp fun r h => ⟨m, D.mem_ci c near (t r) m fun a n => ⟨1, one_mem _, (k (a * 1) (by rw [mul_one]; exact subset_tsupport _ n)).imp fun _ e =>
      ⟨e.1, fun l lo m => e.2 l (h l lo ((mem ..).1 m).2)⟩⟩⟩
  have fin (n) : HasFiniteHomology O (X.sys (S 0) 𝔞).Ch n ∧ Left (S 0) := by
    have l : Left (S 0) := fun F m g => ⟨D.left_I F m.1 g, D.left_ci _ m.2 g⟩
    refine ⟨fin_of_bij X two (w := ev1) ⟨l, D.left_ci (J := Jr 0), fun _ m => m.2⟩ (fun F m e => D.ev_inj m.1 (zero_mem _) e) (fun f m => ?_)
      (arith X two (t 0).isOpen (j0.le.trans c.le) D.left_ci (fun f m => by simpa using D.cut m 1) (fun _ m => m.2.1)
        (fg_comap D.inj (D.fg.map (LinearMap.funLeft C C Subtype.val)) ?_) n), l⟩
    · obtain ⟨G, k, rfl⟩ := imp 0 (mono 1 m); exact ⟨G, ⟨k.1, m⟩, rfl⟩
    · rintro _ ⟨f, m, rfl⟩
      exact (m.2.2 1).imp fun α h => ⟨h.1, funext fun j => Eq.symm (@h.2 j (by simp))⟩
  have sm (x : Cos p T J →₀ O) : IsLocallyConstant (pm J · x) := by
    have := QuotientGroup.discreteTopology (N := J.subgroupOf (standardFlagStabilizer p N T)) (c.isOpen.preimage continuous_subtype_val)
    refine cos_ind (fun b r => ?_) (fun _ _ x y => by simp only [map_add]; exact x.add y) x
    simp only [permute_single]
    exact (IsLocallyConstant.of_discrete fun i : Cos p T J => Finsupp.single i r).comp_continuous (QuotientGroup.continuous_mk.comp (continuous_mul_const b))
  have sp := spl_of c.U_inj ex su
  refine fin_coker X two (w := 1 - c.U) ⟨(fin 0).2, (fin 0).2, fun F m => by rw [sb]; exact (S 0).sub_mem m (step ⟨m.1, mono 1 m.2⟩)⟩ ⟨(fin 0).2, D.left_I, fun F m => (D.mp hq).mem F m.1⟩
    c.U_inj ex.apply_apply_eq_zero (fun G m z => ?_) (fun G m => ?_) (fin _).1 (fin _).1
  · obtain ⟨F, k, e⟩ := D.lift sm sm (fun _ _ => by simp [c.heckeU_permute]) sp.1 m.1 fun a => (ex _).1 (congrFun z a)
    obtain ⟨r, k⟩ := all k
    induction r with
    | zero => exact ⟨F, k, e⟩
    | succ r ih => rw [← e, sb] at m; exact ih (((S r).sub_mem_iff_left (step k)).1 ⟨m.1, mono r m.2⟩)
  · obtain ⟨F, o, e⟩ := D.lift sm sm' hq sp.2 m fun a => su _
    obtain ⟨r, k⟩ := all o
    induction r generalizing F with
    | zero => exact ⟨F, k, e⟩
    | succ r ih => exact ih _ (step k).1 (.trans (funext fun a => (sub_eq_zero.1 (by simpa using ex.apply_apply_eq_zero (F a))).symm) e) (step k)

theorem finite (lev : IsLev p T) (n) : HasFiniteHomology O (X.sys D.ps 𝔞).Ch n := by
  obtain ⟨V, nV, near⟩ := D.near
  obtain ⟨J, L, τ, c, sub⟩ := exists_contr lev nV
  obtain ⟨Λ, _, fg, κ, su, ker⟩ := c.exists_quot lev.finite
  have := Group.fg_iff_monoid_fg.1 fg
  have := Algebra.FiniteType.isNoetherianRing O (MonoidAlgebra O Λ)
  have := QuotientGroup.discreteTopology (N := J.subgroupOf (standardFlagStabilizer p N T)) (c.isOpen.preimage continuous_subtype_val)
  have one (b) (m : b = τ ∨ b.1 ∈ J) : κ b = 1 := ker.ge (Subgroup.subset_closure m)
  have o (b : standardFlagStabilizer p N T) : κ (b : Cos p T J).out = κ b := by
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf _) b
    rw [e, map_mul, one j (.inr j.2), mul_one]
  let k := (MonoidAlgebra.of O Λ).comp κ
  have lc : IsLocallyConstant k := by
    convert (IsLocallyConstant.of_discrete fun i : Cos p T J => k i.out).comp_continuous QuotientGroup.continuous_mk
    exact funext (by simp only [k, comp_apply, MonoidHom.comp_apply, o, implies_true])
  obtain ⟨q, hq⟩ : ∃ q : (Cos p T J →₀ O) →ₗ[O] MonoidAlgebra O Λ, ∀ (b : standardFlagStabilizer p N T) r, q (.single ↑b r) = r • k b :=
    ⟨Finsupp.linearCombination O (k ·.out), fun b r => by simp [k, o]⟩
  obtain ⟨Q, _, _, π, hπ⟩ := exists_coker (1 - c.U (O := O))
  have inv (h) (m : h ∈ κ.ker) (b r) : π (.single ↑(b * h) r) = π (.single ↑b r) := by
    rw [ker] at m
    induction m using Subgroup.closure_induction generalizing b with
    | mem x m =>
      rcases m with rfl | m
      · exact sub_eq_zero.1 ((π.map_sub ..).symm.trans ((hπ _).2 ⟨.single ↑(b * x) r, by simp [c.U_single]⟩))
      · rw [QuotientGroup.mk_mul_of_mem b (s := J.subgroupOf _) m]
    | one => rw [mul_one]
    | mul x y _ _ u v => rw [← mul_assoc, v, u]
    | inv x _ u => rw [← u, inv_mul_cancel_right]
  have back (x) : (MonoidAlgebra.basis Λ O).constr O (fun l => π (.single ↑(surjInv su l) 1)) (q x) = π x := by
    refine cos_ind (fun b r => ?_) (fun _ _ x y => by simp only [map_add, x, y]) x
    rw [hq, map_smul, show k b = MonoidAlgebra.basis Λ O (κ b) by simp [k], Module.Basis.constr_basis, ← map_smul, Finsupp.smul_single_one,
      ← inv (b⁻¹ * surjInv su (κ b)) (by simp [surjInv_eq]) b, mul_inv_cancel_left]
  have h := control X D two c (fun b m => near b (sub _ m)) (ρ := via O (MonoidAlgebra O Λ) k) (fun x => lc.comp (· • x)) (q := q)
    (fun b x => cos_ind (fun _ _ => by rw [permute_single, hq, hq, map_smul, map_mul]; rfl) (by simp +contextual) x)
    (fun x => ⟨fun z => (hπ x).1 ((back x).symm.trans (by rw [z, map_zero])), by
      rintro ⟨x, rfl⟩
      exact cos_ind (fun _ _ => by simp [c.U_single, hq, k, one τ (.inl rfl)]) (fun _ _ x y => by simp only [map_add, x, y, add_zero]) x⟩)
    (LinearMap.range_eq_top.1 (top_unique ((MonoidAlgebra.basis Λ O).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2
      (su.forall.2 fun b => ⟨.single ↑b 1, by simp [hq, k]⟩))))))
  let ε := MonoidAlgebra.lift O O Λ 1
  let := ε.toRingHom.toAlgebra
  have : IsScalarTower O (MonoidAlgebra O Λ) O := .of_algebraMap_eq fun x => (ε.commutes x).symm
  have := Module.Finite.of_restrictScalars_finite O (MonoidAlgebra O Λ) O
  have := devissage (M := O) X D two k lc h n
  rwa [show via O O k = 1 from MonoidHom.ext fun b => LinearMap.ext fun x => show ε (k b) * x = x by simp [ε, k]] at this

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Both
