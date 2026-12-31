import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MonomialSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.DivisorInequalitiesCertificate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.AmbientModule

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Diagonal Diagonal.Seeds Finset
open Diagonal.LatticeTranslates (spanned_le mem_spanned spanned_keeps sec_le)
open Wide (AreScalars acting)
open Second (native cover)
open Fibres.Finer (sec_congr)

variable {P E ι : Type} [Divisors P] [AddCommGroup E] {d : ℕ} [NeZero d] {X : Summit.Model P d} {h : (Summit.convex P).Convex} {μ : Torus E X} {θ ρ : ℝ} {A : Native X}
  {Γ : (P → ℝ) → A.Sub} {a b D Q W : P → ℝ}

theorem convex_steps (q : IsConvex Q) (w : IsConvex W) (n : ℕ) : IsConvex (Q + n • W) := (Summit.convex P).Convex.add_mem q (nsmul_mem (show W ∈ (Summit.convex P).Convex from w) n)

theorem free_generated (free : Boxes.IsFree A Γ ρ) (q : IsConvex Q) (w : IsConvex W) (n : ℕ) :
    Γ (Q + d • W + n • W) ≤ ⨆ s ∈ X.self.all.sec (n • W), (Γ (Q + d • W)).map (acting A s) := by
  induction n with
  | zero => exact le_iSup₂_of_le 1 (X.self.all.one (by simp)) (by simp [Module.End.one_eq_id])
  | succ n ih =>
    obtain ⟨x, m, le⟩ := free.spans (convex_steps q w n) w
    rw [add_right_comm Q _ (d • W)] at le
    refine (congrArg Γ (by module)).trans_le (le.trans (Finset.sup_le fun i _ => Submodule.map_le_iff_le_comap.2 (ih.trans (iSup₂_le fun s k => Submodule.map_le_iff_le_comap.1 ?_))))
    exact le_iSup₂_of_le (x i * s) (sec_congr (X.self.all.mul (m i) k)) (Wide.map_mul_eq (y := acting A) ..).ge

theorem exists_split_free [Module ℚ E] {Ω : Submodule ℚ E} {g : Deg h} (poly : μ.IsPolytope g Ω) (up : 0 ≤ g.1) (pos : 0 < θ) : ∃ S ⊆ monomial μ '' Ω, AreScalars S g ∧
    ∀ ⦃A : Native X⦄ ⦃Γ ρ⦄, Boxes.IsFree A Γ ρ → ∀ ⦃a⦄, IsConvex (a - θ • h.1) → Γ (a + g.1) ≤ ⨆ s ∈ S, (Γ a).map (acting A s) := by
  have cv := poly.convex
  obtain ⟨ι, _, _, φ, eq⟩ := poly
  have c0 : (0 : ℝ) < Fintype.card ι * (1 + d) + d := by positivity
  obtain ⟨N, z, dom⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos pos c0)).eventually
    ((Transport.IsAmple.polar (A := X.self.all.rich h)).eventually g))).exists
  have z' : (0 : ℝ) < N := mod_cast z
  let W i : P → ℝ := -μ.ord ((N : ℚ)⁻¹ • (φ i).1)
  have sup : univ.sup' univ_nonempty W = (N : ℝ)⁻¹ • g.1 := by ext p; simp [W, ← eq, map_rat_smul, Rat.smul_def, mul₀_sup' (inv_pos.2 z').le]
  let ψ (f : Fin N → ι) : E := ∑ k, (N : ℚ)⁻¹ • (φ (f k)).1
  have deg f : ∑ k, W (f k) = -μ.ord (ψ f) := by simp [W, ψ]
  have one : monomial μ 0 = 1 := by unfold monomial Transport.fixed; rw [AddChar.map_zero_eq_one, map_one, map_one]; rfl
  refine ⟨insert 1 (.range (monomial μ <| ψ ·)), Set.insert_subset ⟨0, Ω.zero_mem, one⟩ (Set.range_subset_iff.2 fun f => ⟨_, Ω.sum_mem fun _ _ => Ω.smul_mem _ (φ _).2, rfl⟩),
    ⟨(Set.finite_range _).insert _, .inl rfl, Set.insert_subset (Wide.one_scalars up) (Set.range_subset_iff.2 fun f =>
      ⟨(monomial_spec μ _).1, sec_le (F := X.self.all) ?_ (monomial_spec μ _).2.1⟩), up⟩, fun A Γ ρ free a room => ?_⟩
  · refine (deg f).ge.trans ((sum_le_card_nsmul _ _ _ fun k _ => (le_sup' W (mem_univ (f k))).trans sup.le).trans_eq ?_)
    rw [card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z'.ne']
  have steps := Wild.Base.skoda_power X.self (V := W) (fun _ => Divisors.unit_mem (neg_mem (μ.unit _))) univ_nonempty (Summit.convex P).Convex.zero_mem N
  rw [sup, card_univ] at steps
  have less : IsConvex ((N * (θ / (Fintype.card ι * (1 + d) + d))) • h.1 - g.1) := dom.2
  have q : IsConvex (a - (Fintype.card ι * (1 + d) + d) • (N : ℝ)⁻¹ • g.1) :=
    (congrArg IsConvex (by match_scalars <;> field_simp <;> ring)).mp (Divisors.add_mem room (Divisors.smul_mem (div_pos c0 z').le less))
  refine (congrArg Γ (by match_scalars <;> field_simp <;> ring)).trans_le ((free_generated free q (Divisors.smul_mem (inv_pos.2 z').le cv) (N + Fintype.card ι * (1 + d))).trans
    (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 fun v k => ?_))
  obtain ⟨t, rfl⟩ := Cone.exists_parts (steps (sec_congr m))
  rw [Submodule.mem_comap, map_sum, LinearMap.sum_apply]
  refine sum_mem fun f _ => Submodule.mem_iSup_of_mem (monomial μ (ψ f)) (Submodule.mem_iSup_of_mem (.inr ⟨f, rfl⟩)
    ⟨acting A (monomial μ (-ψ f) * t f) v, (congrArg Γ (by rw [deg, map_neg]; module)).le (free.maps (X.self.all.mul (monomial_spec μ (-ψ f)).2.1 (t f).2) k), ?_⟩)
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, show monomial μ (ψ f) * monomial μ (-ψ f) = 1 from .trans ?_ one, one_mul]
  unfold monomial Transport.fixed; rw [← add_neg_cancel (ψ f), AddChar.map_add_eq_mul, map_mul, map_mul]; rfl

variable (L : A.Limit) {U V : A.Sub} {s : X.self.Ring}

theorem hull_sup : L.hull (U ⊔ V) D = L.hull U D ⊔ L.hull V D := by simp only [Native.Limit.hull, LatticeTranslates.spanned, L.sup, Submodule.map_sup, iSup_sup_eq]

theorem hull_bot : L.hull ⊥ D = ⊥ := by simp only [Native.Limit.hull, LatticeTranslates.spanned, L.bot, Submodule.map_bot, iSup_bot]

theorem map_monomial (φ : E) : (L.hull V D).map (L.w (termwise X (X.self.fn (monomial μ φ)))) = L.hull (V.map (acting A (monomial μ φ))) D :=
  L.map_hull (fun _ => (Apart.commute (.of_fixed fun g => show g • termwise X (X.self.embed (μ.x φ)) = _ by rw [← map_smul, ← map_smul, μ.fixed])).map L.w) fun Z =>
    (congrArg (fun s => (L.lim Z).map (L.w s)) (termwise_fixed (μ.x φ))).trans (L.map ..)

theorem hull_monomial (φ : E) : L.hull (V.map (acting A (monomial μ φ))) D = L.hull V (D - μ.ord φ) := by
  rw [← map_monomial]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (spanned_keeps (sec_congr (F := X.self.wide) (monomial_spec μ φ).2.2))) fun v m =>
    ⟨_, spanned_keeps (sec_congr (F := X.self.wide) (monomial_spec μ (-φ)).2.2 (by simp)) m, ?_⟩
  change (L.w (termwise X (X.self.embed (μ.x φ))) * L.w (termwise X (X.self.embed (μ.x (-φ))))) v = v
  simp only [← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, Module.End.one_apply]

variable {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ}
  (f : Subquotient₃.ScaledKernel κ t)

abbrev Agrees (s : X.self.Ring) : Prop := Wide.Over (f.scene L.host) (L.w (termwise X (X.self.fn s))) (acting (native f L.host) s)

theorem cover_sup {A : MatrixSequenceModule X} (U V : A.Sub) : cover f A D (U ⊔ V) = cover f A D U ⊔ cover f A D V := Wide.prod_sup (f.scene A) _

theorem cover_bot {A : MatrixSequenceModule X} : cover f A D ⊥ = ⊥ := bot_unique (iSup₂_le fun _ _ => (Submodule.map_bot _).le)

variable {L f} (M : (native f L.host).Limit)

theorem second_monomial {φ : E} (same : Agrees L f (monomial μ φ)) :
    M.hull (cover f L.host D (L.hull (V.map (acting A (monomial μ φ))) b)) a = M.hull (cover f L.host D (L.hull V b)) (a - μ.ord φ) := by
  rw [← hull_monomial M, ← map_monomial L]; exact congrArg (M.hull · a) (same.map (κ.S.lat D) (L.hull V b)).symm

theorem second_le {S} {g : Deg h} (k : AreScalars S g) (cv : IsConvex g.1) (same : S ⊆ monomial μ '' {φ | Agrees L f (monomial μ φ)}) (le : V ≤ ⨆ s ∈ S, U.map (acting A s)) :
    M.hull (cover f L.host D (L.hull V b)) a ≤ M.hull (cover f L.host D (L.hull U b)) (a + g.1) := by
  obtain ⟨S, rfl⟩ := k.finite.exists_finset_coe
  refine (M.hull_mono (Second.cover_mono f le_rfl (L.hull_mono (le.trans (S.sup_eq_iSup _).ge)))).trans ?_
  refine Finset.sup_induction (p := fun V => M.hull (cover f L.host D (L.hull V b)) a ≤ _) ?_ (fun _ x _ y => ?_) fun s m => ?_
  · rw [hull_bot, cover_bot, hull_bot]; exact bot_le
  · rw [hull_sup, cover_sup, hull_sup]; exact sup_le x y
  obtain ⟨φ, x, rfl⟩ := same m
  rw [second_monomial M x, ← hull_monomial, ← map_monomial]
  exact Submodule.map_le_iff_le_comap.2 (spanned_keeps (by rw [add_sub_cancel_left]; exact mem_secs_of_mem_self_secs cv ⟨_, (k.le m).2, rfl⟩))

end FormsAsCovers.Summit.Far.Double
