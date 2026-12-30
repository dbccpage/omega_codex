import Gln.GaussianModel.Arakelov.Currents.CycleModels.IdealPowerTorsion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Hodge (Form basic charge closed res fn AmbientAffineSpace)
open Fintype (card)
variable {F R E X : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T T' : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Nonempty T'.ι]

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E) [Theta.Multipliers R] {J : Set (S.Poly ℂ)}

variable {𝔓} in
theorem Killed.model {m T} (h : 𝔓.Killed J m T) (j) : 𝔓.Killed J m ((𝔓.test S.locus).round.model T j) := by
  have twist {T} (h : 𝔓.Killed J m T) c : 𝔓.Killed J m (T.twist c) := fun f i n l _ _ v d => h f i n l _ _ v (Graded.cast d (add_sub_add_left_eq_sub ..).symm)
  have sub {T} (h : 𝔓.Killed J m T) (I : T.Sub) : 𝔓.Killed J m I.mod := fun f i n l a b v d => Subtype.ext (h f i n l a b v.1 d)
  have pi {κ : Type} {T : κ → _} (h : ∀ k, 𝔓.Killed J m (T k)) : 𝔓.Killed J m (.pi T) := fun f i n l a b v d => funext fun k => h k f i n l a b (v k) d
  have copy c : 𝔓.Killed J m (T.comap (𝔓.tensorScalarPowerAction S.locus).room.map (· + c)) := fun f i n l a b v d => by
    have t : (𝔓.tensorScalarPowerAction S.locus).ring (fun i => S.locus.reduce f ^ (τ.N i / n)) ∈ ((S.locus.singles τ).tensor R).deg (b - a) := Graded.tmul_mem d 1
    have z := h f i n l (a + c) (b + c) v (Graded.cast d (add_sub_add_right_eq_sub ..).symm)
    simp [-Blocks.locus_reduce, t, (𝔓.tensorScalarPowerAction S.locus).copy, z]
  exact twist (sub (pi fun _ => copy _) _) _

section
variable {𝔓} {H : 𝔓.Host S.locus} {A B : Sheaf H} (le : A.obj ≤ B.obj) {K : (S.ι → ℚ) → Submodule (𝒪 E)ᵐᵒᵖ H.M} (sat : ∀ a, Saturated (K a)) (eq : ∀ D, A.obj D = B.obj D ⊓ K D.1)

abbrev quotient := (Hom.incl le).mod.range.quot

theorem proj_eq_zero {D} {v : B.mod D} : (Hom.incl le).mod.range.proj D v = 0 ↔ v.1 ∈ A.obj D :=
  (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨u, e⟩ => e ▸ u.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

theorem act_eq_zero {a b f} (h : f ∈ (S.locus.singles τ).deg (b - a)) {v : B.mod a} :
    (quotient le).act a b (f ⊗ₜ 1) ((Hom.incl le).mod.range.proj a v) = 0 ↔ H.space.form ⟨f, h.1⟩ v.1 ∈ A.obj b := by
  rw [← Graded.Mod.Hom.comm, proj_eq_zero, B.stable.mod_act _ h, op_one, map_one, one_smul]

include sat eq

theorem quotient_lattice : (𝔓.tensorScalarPowerAction S.locus).IsLattice (quotient le) := ⟨fun D _ l => (Submodule.mkQ_surjective _).forall.2 fun v =>
  congrArg ((Hom.incl le).mod.range.proj D) (B.isLattice.scalar D l v), fun D m => (B.embeds D m).quotient (by
    convert (sat D.1).comap (B.obj D).subtype
    exact Submodule.ext fun v => (Submodule.Quotient.mk_eq_zero _).symm.trans ((proj_eq_zero le).trans (by rw [eq]; exact and_iff_right v.2)))⟩

theorem mem_of_axes {D v} (z : A.defect D.1 = 0) (m : D ∈ S.locus.bounded) (h : ∀ j, H.space.axis j v ∈ A.obj (D + .unit)) : v ∈ K D.1 := by
  obtain ⟨t, b, pos⟩ := (eventually_below m (degree_mem D.1) rfl).exists
  have s := ((small_varpi (τ := τ) t).mono (E := (D.1, 0) - D) (by simpa using b.le)).mem (sub_mem (degree_mem _) m)
  have null := (Rk.anti_right ((eq (D.1, 0)).trans_le inf_le_right)).trans ((le_koszulHomologySize Rk (z := H.space.axis) (fun _ _ => H.space.commute ..) H.space.faithful).trans z.le)
  refine Levels.mem_of_smul (sat _) ((𝔓.tensorScalarPowerAction S.locus).within pos).unit (sat _ (bot_unique null) ((Submodule.mem_iInf _).2 fun j => ?_))
  rw [Submodule.mem_comap, LinearMap.map_smul]; erw [← H.space.varpi s.1 _ pos]
  exact (congrArg A.obj (by abel)).le (A.stable.mem s _ _ (h j))

theorem quotient_free (p : A.Good (0 - (𝔓.test S.locus).n)) :
    Theta.TorsionFree ((S.locus.frame τ).tensor R) (quotient le) (((S.locus.frame τ).tensor R).ball (𝔓.test S.locus).round.N) := fun D m => (Submodule.mkQ_surjective _).forall.2 fun v z => by
  replace m := ball_le (((𝔓.tensorScalarPowerAction S.locus).ball_eq _).le m) (b := (𝔓.test S.locus).n) (by have := (𝔓.test S.locus).reach; omega)
  refine (proj_eq_zero le).2 ((eq _).ge ⟨v.2, mem_of_axes sat eq (p _ fun k => ?_) ⟨_, m⟩ fun j => (act_eq_zero le ((S.locus.frame τ).maps j rfl)).1 (z j)⟩)
  have := m.1.nonneg k; simp at this ⊢; linarith

theorem mean_quotient (p : A.Good (0 - (𝔓.test S.locus).n)) (q : B.Good (0 - (𝔓.test S.locus).n)) (P : S.locus.Probe) :
    P.sum ((𝔓.test S.locus).round.mean B.mod) - P.sum ((𝔓.test S.locus).round.mean A.mod) = P.sum ((𝔓.test S.locus).round.mean (quotient le)) := by
  obtain ⟨C, add⟩ := (𝔓.test S.locus).additive P
  have inj D : Injective ((Hom.incl le).mod D) := fun _ _ e => Subtype.ext congr(($e).1)
  rw [← sub_eq_zero, ← abs_nonpos_iff, ← mul_zero C]
  refine ge_of_tendsto (x := 𝓝[>] 0) (continuous_const_mul C).continuousWithinAt (eventually_nhdsWithin_of_forall fun δ pos => ?_)
  refine add (Hom.incl le).mod (Hom.incl le).mod.range.proj δ pos B.isLattice (quotient_lattice le sat eq) inj (fun _ v => (proj_eq_zero le).2 v.2) (B.stable.torsionFree _ _)
    (quotient_free le sat eq p) fun k l => le_trans ?_ bot_le
  have e (T : Sheaf H) (h : T.Good (0 - (𝔓.test S.locus).n)) : T.mod.koszulDefect Rk ((S.locus.frame τ).tensor R) (k • .unit) ≤ 0 :=
    ((T.stable.koszulHomologySize_mod ..).trans ((koszulHomologySize_congr _ fun _ _ => congrArg T.obj (by bundles)).trans (h _ (sub_le_add (k := k) (mod_cast l))))).le
  refine sup_le (sup_le (sup_le (sup_le (e A p) (e B q)) ?_) (Rk.eq_zero (Submodule.range_mkQ _).ge).le) (Rk.eq_zero (Submodule.ker_mkQ _).le).le
  exact (Graded.Mod.homology_le Rk (φ := (Hom.incl le).mod) (ψ := (Hom.incl le).mod.range.proj) (Graded.Mod.koszul_sq _) fun _ =>
    ⟨inj _, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩).2.2.trans (add_nonpos (e A p) (e B q))

omit sat eq in
theorem len_quotient (a) : (quotient le).len Rk (a, 0) ≤ B.rank a - A.rank a := by
  rw [← ENNReal.toReal_ofReal (sub_nonneg.2 (rank_mono le a)), ← rk_eq le]
  exact ENNReal.toReal_mono (B.rk_ne_top le_rfl _) ((Graded.Mod.Sub.length_quot ..).trans_le (Rk.le_of_map (B.obj _).subtype (fun m _ => m.2) fun _ _ h => ⟨⟨_, h⟩, rfl⟩))

end

variable (J) in
theorem exists_thin {H : 𝔓.Host S.locus} {A B : Sheaf H} (le : A.obj ≤ B.obj) {a : S.ι → ℚ} {m ε} (p : A.Good (a - (𝔓.test S.locus).n)) (q : B.Good (a - (𝔓.test S.locus).n))
    (K : _ → Submodule (𝒪 E)ᵐᵒᵖ H.M) (sat : ∀ a, Saturated (K a)) (eq : ∀ D, A.obj D = B.obj D ⊓ K D.1)
    (kill : ∀ f ∈ J, ∀ n ∈ Set.Ioc 0 m, ∀ D E (h : ↑(fun i : τ => S.locus.reduce f ^ (τ.N i / n)) ∈ (S.locus.singles τ).deg E), ∀ v ∈ B.obj D, H.space.form ⟨_, h.1⟩ v ∈ K (D + E).1)
    (small : ∀ k : ℤ, |k| ≤ (𝔓.test S.locus).n → B.rank (a + k) - A.rank (a + k) ≤ ε) : ∃ T : _ → 𝔓.Thin J m,
      (∀ j, Locus.rank (T j).T 0 ≤ (exists_bound (Y := S.locus) 𝔓).choose * ε) ∧ ∀ p, mean p B a - mean p A a = ∑ j, (𝔓.test S.locus).round.κ j * p.sum (volume (T j).T) := by
  have le : (A.shift a).obj ≤ (B.shift a).obj := fun _ => le _
  have eq D : (A.shift a).obj D = (B.shift a).obj D ⊓ (K <| · + a) D.1 := eq _
  have sat b : Saturated ((K <| · + a) b) := sat _
  have good {T : Sheaf H} (h : T.Good (a - (𝔓.test S.locus).n)) : (T.shift a).Good (0 - (𝔓.test S.locus).n) := .shift (h.mono (le_of_eq (by abel)))
  have lat := quotient_lattice le sat eq
  have killed : 𝔓.Killed J m (quotient le) := fun f h n l b c => (Submodule.mkQ_surjective _).forall.2 fun v d => (act_eq_zero le d).2 <| (eq _).ge
    ⟨(congrArg (B.shift a).obj (add_sub_cancel ..)).le ((B.shift a).stable.mem d _ _ v.2), (congrArg K (by simp; abel)).le (kill f h n l _ _ d _ v.2)⟩
  refine ⟨fun j => ⟨_, (𝔓.test _).round.model_lattice lat j, fun l => (𝔓.test _).round.model_regular (quotient_free le sat eq (good p)) l j, killed.model j⟩,
    (exists_bound 𝔓).choose_spec.2 lat fun k l => le_trans ?_ (small k l), fun P => (mean_quotient le sat eq (good p) (good q) P).trans (ScalarPowerAction.Round.sum_eq _ _ lat)⟩
  rw [add_comm a, ← adds_rank.shift B, ← adds_rank.shift A, show (k • .unit : MetrisedLineBundle S.Var S.ι) = ((k : S.ι → ℚ), 0) by bundles]; exact len_quotient le _

end Infinite
end Arakelov.Current
